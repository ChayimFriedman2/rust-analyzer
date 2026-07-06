//! Interface with `rustc_pattern_analysis`.

use std::{cell::LazyCell, fmt};

use base_db::Crate;
use hir_def::{
    AdtId, EnumId, EnumVariantId, HasModule, LocalFieldId, ModuleId, VariantId, attrs::AttrFlags,
    lang_item::LangItems, signatures::VariantFields, unstable_features::UnstableFeatures,
};
use rustc_abi::{Size, TargetDataLayout};
use rustc_ast_ir::{IntTy, UintTy};
use rustc_pattern_analysis::{
    IndexVec, PatCx, PrivateUninhabitedField,
    constructor::{
        Constructor, ConstructorSet, IntRange, MaybeInfiniteInt, RangeEnd, Slice, SliceKind,
        VariantVisibility,
    },
    usefulness::{PlaceValidity, UsefulnessReport, compute_match_usefulness},
};
use rustc_type_ir::inherent::IntoKind;
use smallvec::{SmallVec, smallvec};
use stdx::never;

use crate::{
    consteval,
    db::HirDatabase,
    inhabitedness::{is_enum_variant_uninhabited_from, is_ty_uninhabited_from},
    next_solver::{
        ParamEnv, Ty, TyKind, Tys,
        infer::{InferCtxt, traits::ObligationCause},
    },
};

use super::{FieldPat, Pat, PatKind};

// Re-export r-a-specific versions of all these types.
pub(crate) type DeconstructedPat<'a, 'db> =
    rustc_pattern_analysis::pat::DeconstructedPat<MatchCheckCtx<'a, 'db>>;
pub(crate) type MatchArm<'a, 'b, 'db> =
    rustc_pattern_analysis::MatchArm<'b, MatchCheckCtx<'a, 'db>>;
pub(crate) type WitnessPat<'a, 'db> =
    rustc_pattern_analysis::pat::WitnessPat<MatchCheckCtx<'a, 'db>>;

/// [Constructor] uses this in unimplemented variants.
/// It allows porting match expressions from upstream algorithm without losing semantics.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum Void {}

/// An index type for enum variants. This ranges from 0 to `variants.len()`, whereas `EnumVariantId`
/// can take arbitrary large values (and hence mustn't be used with `IndexVec`/`BitSet`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct EnumVariantContiguousIndex(usize);

impl EnumVariantContiguousIndex {
    fn from_enum_variant_id(
        db: &dyn HirDatabase,
        target_evid: EnumVariantId,
        option_enum: Option<EnumId>,
    ) -> Self {
        // Find the index of this variant in the list of variants.
        use hir_def::Lookup;
        let loc = target_evid.lookup(db);
        let mut i = loc.index(db);
        if Some(loc.parent) == option_enum {
            // HACK: We swap the variants of `Option`. See `ctors_for_ty()`.
            i = 1 - i;
        }
        EnumVariantContiguousIndex(i)
    }

    fn to_enum_variant_id(
        mut self,
        db: &dyn HirDatabase,
        eid: EnumId,
        option_enum: Option<EnumId>,
    ) -> EnumVariantId {
        if option_enum == Some(eid) {
            self.0 = 1 - self.0;
        }
        eid.enum_variants(db).variants[self.0].0
    }
}

impl rustc_pattern_analysis::Idx for EnumVariantContiguousIndex {
    fn new(idx: usize) -> Self {
        EnumVariantContiguousIndex(idx)
    }

    fn index(self) -> usize {
        self.0
    }
}

#[derive(Clone)]
pub(crate) struct MatchCheckCtx<'a, 'db> {
    module: ModuleId,
    krate: Crate,
    pub(crate) db: &'db dyn HirDatabase,
    exhaustive_patterns: bool,
    env: ParamEnv<'db>,
    infcx: &'a InferCtxt<'db>,
    data_layout: &'db TargetDataLayout,
    /// The quickfix for "missing match arms" diagnostics adds the missing match arms.
    ///
    /// For that, we want the witness information to be as precise as possible, but this
    /// makes the search slower.
    ///
    /// Therefore, only if the exhaustiveness checking fails, we repeat the check but this
    /// time request precise witness information.
    compute_precise_witnesses: bool,
}

impl<'a, 'db> MatchCheckCtx<'a, 'db> {
    pub(crate) fn new(
        module: ModuleId,
        infcx: &'a InferCtxt<'db>,
        env: ParamEnv<'db>,
        data_layout: &'db TargetDataLayout,
    ) -> Self {
        let db = infcx.interner.db;
        let exhaustive_patterns = UnstableFeatures::query(db, module.krate(db)).exhaustive_patterns;
        Self {
            module,
            krate: module.krate(db),
            db,
            exhaustive_patterns,
            env,
            infcx,
            data_layout,
            compute_precise_witnesses: false,
        }
    }

    fn lang_items(&self) -> &'db LangItems {
        self.infcx.interner.lang_items()
    }

    pub(crate) fn compute_match_usefulness<'b>(
        &self,
        arms: &[MatchArm<'a, 'b, 'db>],
        scrut_ty: Ty<'db>,
        known_valid_scrutinee: Option<bool>,
    ) -> Result<UsefulnessReport<'b, Self>, ()> {
        if scrut_ty.references_non_lt_error() {
            return Err(());
        }
        for arm in arms {
            if arm.pat.ty().references_non_lt_error() {
                return Err(());
            }
        }

        let place_validity = PlaceValidity::from_bool(known_valid_scrutinee.unwrap_or(true));
        // Measured to take ~100ms on modern hardware.
        let complexity_limit = 500000;
        compute_match_usefulness(self, arms, scrut_ty, place_validity, complexity_limit)
    }

    /// When given a tuple of e.g. enums, rustc_pattern_analysis completes it to `(_, _, ...)`
    /// which isn't helpful. So we need to help it by filling a fake arm.
    pub(crate) fn fake_arm_for_tuple(
        &self,
        tuple: Ty<'db>,
        tys: Tys<'db>,
    ) -> (DeconstructedPat<'a, 'db>, Pat<'db>) {
        let (pat_items, witness_items) = tys
            .iter()
            .enumerate()
            .map(|(idx, ty)| {
                let (pat, witness) = self.first_constructor(ty);
                let witness = FieldPat {
                    field: la_arena::Idx::from_raw(la_arena::RawIdx::from_u32(idx as u32)),
                    pattern: witness,
                };
                (pat.at_index(idx), witness)
            })
            .unzip();
        let pat = DeconstructedPat::new(Constructor::Struct, pat_items, tys.len(), tuple, ());
        let witness =
            Pat { ty: tuple, kind: Box::new(PatKind::Leaf { subpatterns: witness_items }) };
        (pat, witness)
    }

    /// Similar to `fake_arm_for_tuple()`, but for arrays
    pub(crate) fn fake_arm_for_array(
        &self,
        array: Ty<'db>,
        inner_ty: Ty<'db>,
        len: usize,
    ) -> (DeconstructedPat<'a, 'db>, Pat<'db>) {
        let (pat_items, witness_items) = (0..len)
            .map(|idx| {
                let (pat, witness) = self.first_constructor(inner_ty);
                (pat.at_index(idx), witness)
            })
            .unzip();
        let constructor = Constructor::Slice(Slice::new(Some(len), SliceKind::FixedLen(len)));
        let pat = DeconstructedPat::new(constructor, pat_items, len, array, ());
        let witness = Pat {
            ty: array,
            kind: Box::new(PatKind::Slice {
                array_len: Some(len),
                kind: SliceKind::FixedLen(len),
                subpatterns: witness_items,
            }),
        };
        (pat, witness)
    }

    fn first_constructor(&self, ty: Ty<'db>) -> (DeconstructedPat<'a, 'db>, Pat<'db>) {
        match ty.kind() {
            TyKind::Adt(adt_def, args) if adt_def.is_enum() => {
                let AdtId::EnumId(enum_) = adt_def.def_id() else { unreachable!() };
                let variants = enum_.enum_variants(self.db);
                let variant = if Some(enum_) == self.lang_items().Option {
                    variants.variants.get_index(1)
                } else {
                    variants.variants.first()
                };
                if let Some((_, &(variant, _))) = variant {
                    let fields = self
                        .list_variant_fields(ty, variant.into())
                        .map(|(field_id, ty)| FieldPat {
                            field: field_id,
                            pattern: Pat { ty, kind: Box::new(PatKind::Wild) },
                        })
                        .collect::<Vec<_>>();
                    let arity = fields.len();
                    let pat = DeconstructedPat::new(
                        Constructor::Variant(EnumVariantContiguousIndex(0)),
                        fields
                            .iter()
                            .enumerate()
                            .map(|(idx, field)| {
                                DeconstructedPat::new(
                                    Constructor::Wildcard,
                                    Vec::new(),
                                    0,
                                    field.pattern.ty,
                                    (),
                                )
                                .at_index(idx)
                            })
                            .collect(),
                        arity,
                        ty,
                        (),
                    );
                    let witness = Pat {
                        ty,
                        kind: Box::new(PatKind::Variant {
                            substs: args,
                            enum_variant: variant,
                            subpatterns: fields,
                        }),
                    };
                    return (pat, witness);
                }
            }
            TyKind::Bool => {
                return (
                    DeconstructedPat::new(Constructor::Bool(true), Vec::new(), 0, ty, ()),
                    Pat { ty, kind: Box::new(PatKind::LiteralBool { value: true }) },
                );
            }
            TyKind::Ref(_, inner_ty, _) => {
                let (pat, witness) = self.first_constructor(inner_ty);
                return (
                    DeconstructedPat::new(Constructor::Ref, vec![pat.at_index(0)], 1, ty, ()),
                    Pat { ty, kind: Box::new(PatKind::Deref { subpattern: witness }) },
                );
            }
            _ => (),
        }
        let pat = DeconstructedPat::new(Constructor::Wildcard, Vec::new(), 0, ty, ());
        let witness = Pat { ty, kind: Box::new(PatKind::Wild) };
        (pat, witness)
    }

    pub(crate) fn compute_precise_witnesses(
        &mut self,
        arms: &[MatchArm<'a, '_, 'db>],
        scrut_ty: Ty<'db>,
        known_valid_scrutinee: Option<bool>,
    ) -> Result<Vec<WitnessPat<'a, 'db>>, ()> {
        self.compute_precise_witnesses = true;
        let result = self
            .compute_match_usefulness(arms, scrut_ty, known_valid_scrutinee)
            .map(|it| it.non_exhaustiveness_witnesses);
        self.compute_precise_witnesses = false;
        result
    }

    fn is_uninhabited(&self, ty: Ty<'db>) -> bool {
        is_ty_uninhabited_from(self.infcx, ty, self.module, self.env)
    }

    fn variant_id_for_adt(
        &self,
        ctor: &Constructor<Self>,
        adt: hir_def::AdtId,
    ) -> Option<VariantId> {
        match ctor {
            Constructor::Variant(id) => {
                let hir_def::AdtId::EnumId(eid) = adt else {
                    panic!("bad constructor {ctor:?} for adt {adt:?}")
                };
                Some(id.to_enum_variant_id(self.db, eid, self.lang_items().Option).into())
            }
            Constructor::Struct | Constructor::UnionField => match adt {
                hir_def::AdtId::EnumId(_) => None,
                hir_def::AdtId::StructId(id) => Some(id.into()),
                hir_def::AdtId::UnionId(id) => Some(id.into()),
            },
            _ => panic!("bad constructor {ctor:?} for adt {adt:?}"),
        }
    }

    // This lists the fields of a variant along with their types.
    fn list_variant_fields(
        &self,
        ty: Ty<'db>,
        variant: VariantId,
    ) -> impl Iterator<Item = (LocalFieldId, Ty<'db>)> {
        let (_, substs) = ty.as_adt().unwrap();

        let field_tys = self.db.field_types(variant);
        let fields_len = variant.fields(self.db).fields().len() as u32;

        (0..fields_len).map(|idx| LocalFieldId::from_raw(idx.into())).map(move |fid| {
            let ty = field_tys[fid].ty().instantiate(self.infcx.interner, substs).skip_norm_wip();
            let ty = self
                .infcx
                .at(&ObligationCause::dummy(), self.env)
                .deeply_normalize(ty)
                .unwrap_or(ty);
            (fid, ty)
        })
    }

    pub(crate) fn lower_pat(&self, pat: &Pat<'db>) -> DeconstructedPat<'a, 'db> {
        let singleton = |pat: DeconstructedPat<'a, 'db>| vec![pat.at_index(0)];
        let ctor;
        let mut fields: Vec<_>;
        let arity;

        match pat.kind.as_ref() {
            PatKind::Binding { subpattern: Some(subpat), .. } => return self.lower_pat(subpat),
            PatKind::Binding { subpattern: None, .. } | PatKind::Wild => {
                ctor = Constructor::Wildcard;
                fields = Vec::new();
                arity = 0;
            }
            PatKind::Deref { subpattern } => {
                ctor = match pat.ty.kind() {
                    TyKind::Ref(..) => Constructor::Ref,
                    _ => {
                        never!("pattern has unexpected type: pat: {:?}, ty: {:?}", pat, &pat.ty);
                        Constructor::Wildcard
                    }
                };
                fields = singleton(self.lower_pat(subpattern));
                arity = 1;
            }
            PatKind::Leaf { subpatterns } | PatKind::Variant { subpatterns, .. } => {
                fields = subpatterns
                    .iter()
                    .map(|pat| {
                        let idx: u32 = pat.field.into_raw().into();
                        self.lower_pat(&pat.pattern).at_index(idx as usize)
                    })
                    .collect();
                match pat.ty.kind() {
                    TyKind::Tuple(substs) => {
                        ctor = Constructor::Struct;
                        arity = substs.len();
                    }
                    TyKind::Adt(adt_def, _) => {
                        let adt = adt_def.def_id();
                        ctor = match pat.kind.as_ref() {
                            PatKind::Leaf { .. } if matches!(adt, hir_def::AdtId::UnionId(_)) => {
                                Constructor::UnionField
                            }
                            PatKind::Leaf { .. } => Constructor::Struct,
                            PatKind::Variant { enum_variant, .. } => Constructor::Variant(
                                EnumVariantContiguousIndex::from_enum_variant_id(
                                    self.db,
                                    *enum_variant,
                                    self.lang_items().Option,
                                ),
                            ),
                            _ => {
                                never!();
                                Constructor::Wildcard
                            }
                        };
                        let variant = self.variant_id_for_adt(&ctor, adt).unwrap();
                        arity = variant.fields(self.db).fields().len();
                    }
                    _ => {
                        never!("pattern has unexpected type: pat: {:?}, ty: {:?}", pat, &pat.ty);
                        ctor = Constructor::Wildcard;
                        fields.clear();
                        arity = 0;
                    }
                }
            }
            &PatKind::LiteralBool { value } => {
                ctor = Constructor::Bool(value);
                fields = Vec::new();
                arity = 0;
            }
            &PatKind::CharRange { start, end } => {
                ctor = Constructor::IntRange(value);
                fields = Vec::new();
                arity = 0;
            }
            PatKind::Never => {
                ctor = Constructor::Never;
                fields = Vec::new();
                arity = 0;
            }
            PatKind::Or { pats } => {
                ctor = Constructor::Or;
                fields = pats
                    .iter()
                    .enumerate()
                    .map(|(i, pat)| self.lower_pat(pat).at_index(i))
                    .collect();
                arity = pats.len();
            }
            PatKind::Slice { array_len, kind, subpatterns } => {
                let slice = Slice::new(*array_len, *kind);
                ctor = Constructor::Slice(slice);
                arity = slice.arity();
                assert_eq!(subpatterns.len(), arity);
                fields = subpatterns
                    .iter()
                    .enumerate()
                    .map(|(i, pat)| self.lower_pat(pat).at_index(i))
                    .collect();
            }
        }
        DeconstructedPat::new(ctor, fields, arity, pat.ty, ())
    }

    pub(crate) fn hoist_witness_pat(&self, pat: &WitnessPat<'a, 'db>) -> Pat<'db> {
        let mut subpatterns = pat.iter_fields().map(|p| self.hoist_witness_pat(p));
        let kind = match pat.ctor() {
            &Constructor::Bool(value) => PatKind::LiteralBool { value },
            Constructor::IntRange(_) => unimplemented!(),
            Constructor::Struct | Constructor::Variant(_) | Constructor::UnionField => {
                match pat.ty().kind() {
                    TyKind::Tuple(..) => PatKind::Leaf {
                        subpatterns: subpatterns
                            .zip(0u32..)
                            .map(|(p, i)| FieldPat {
                                field: LocalFieldId::from_raw(i.into()),
                                pattern: p,
                            })
                            .collect(),
                    },
                    TyKind::Adt(adt, substs) => {
                        let variant = self.variant_id_for_adt(pat.ctor(), adt.def_id()).unwrap();
                        let subpatterns = self
                            .list_variant_fields(*pat.ty(), variant)
                            .zip(subpatterns)
                            .map(|((field, _ty), pattern)| FieldPat { field, pattern })
                            .collect();

                        if let VariantId::EnumVariantId(enum_variant) = variant {
                            PatKind::Variant { substs, enum_variant, subpatterns }
                        } else {
                            PatKind::Leaf { subpatterns }
                        }
                    }
                    _ => {
                        never!("unexpected ctor for type {:?} {:?}", pat.ctor(), pat.ty());
                        PatKind::Wild
                    }
                }
            }
            // Note: given the expansion of `&str` patterns done in `expand_pattern`, we should
            // be careful to reconstruct the correct constant pattern here. However a string
            // literal pattern will never be reported as a non-exhaustiveness witness, so we
            // ignore this issue.
            Constructor::Ref => PatKind::Deref { subpattern: subpatterns.next().unwrap() },
            Constructor::Slice(slice) => PatKind::Slice {
                array_len: slice.array_len(),
                kind: slice.kind(),
                subpatterns: subpatterns.collect(),
            },
            Constructor::DerefPattern(_) => unimplemented!(),
            &Constructor::Str(void) => match void {},
            Constructor::Wildcard
            | Constructor::NonExhaustive
            | Constructor::Hidden
            | Constructor::PrivateUninhabited => PatKind::Wild,
            Constructor::Never => PatKind::Never,
            Constructor::Missing
            | Constructor::F16Range(..)
            | Constructor::F32Range(..)
            | Constructor::F64Range(..)
            | Constructor::F128Range(..)
            | Constructor::Opaque(..)
            | Constructor::Or => {
                never!("can't convert to pattern: {:?}", pat.ctor());
                PatKind::Wild
            }
        };
        Pat { ty: *pat.ty(), kind: Box::new(kind) }
    }
}

impl<'a, 'db> PatCx for MatchCheckCtx<'a, 'db> {
    type Error = ();
    type Ty = Ty<'db>;
    type VariantIdx = EnumVariantContiguousIndex;
    type StrLit = Void;
    type ArmData = ();
    type PatData = ();

    fn is_exhaustive_patterns_feature_on(&self) -> bool {
        self.exhaustive_patterns
    }

    fn ctor_arity(
        &self,
        ctor: &rustc_pattern_analysis::constructor::Constructor<Self>,
        ty: &Self::Ty,
    ) -> usize {
        match ctor {
            Constructor::Struct | Constructor::Variant(_) | Constructor::UnionField => {
                match ty.kind() {
                    TyKind::Tuple(tys) => tys.len(),
                    TyKind::Adt(adt_def, ..) => {
                        let variant = self.variant_id_for_adt(ctor, adt_def.def_id()).unwrap();
                        variant.fields(self.db).fields().len()
                    }
                    _ => {
                        never!("Unexpected type for `Single` constructor: {:?}", ty);
                        0
                    }
                }
            }
            Constructor::Ref => 1,
            Constructor::Slice(slice) => slice.arity(),
            Constructor::DerefPattern(..) => 1,
            Constructor::Never
            | Constructor::Bool(..)
            | Constructor::IntRange(..)
            | Constructor::F16Range(..)
            | Constructor::F32Range(..)
            | Constructor::F64Range(..)
            | Constructor::F128Range(..)
            | Constructor::Str(..)
            | Constructor::Opaque(..)
            | Constructor::NonExhaustive
            | Constructor::PrivateUninhabited
            | Constructor::Hidden
            | Constructor::Missing
            | Constructor::Wildcard => 0,
            Constructor::Or => {
                never!("The `Or` constructor doesn't have a fixed arity");
                0
            }
        }
    }

    fn ctor_sub_tys(
        &self,
        ctor: &rustc_pattern_analysis::constructor::Constructor<Self>,
        ty: &Self::Ty,
    ) -> impl ExactSizeIterator<Item = (Self::Ty, PrivateUninhabitedField)> {
        let single = |ty| smallvec![(ty, PrivateUninhabitedField(false))];
        let tys: SmallVec<[_; 2]> = match ctor {
            Constructor::Struct | Constructor::Variant(_) | Constructor::UnionField => {
                match ty.kind() {
                    TyKind::Tuple(substs) => {
                        substs.iter().map(|ty| (ty, PrivateUninhabitedField(false))).collect()
                    }
                    TyKind::Ref(_, rty, _) => single(rty),
                    TyKind::Adt(adt_def, ..) => {
                        let adt = adt_def.def_id();
                        let variant = self.variant_id_for_adt(ctor, adt).unwrap();

                        let visibilities =
                            LazyCell::new(|| VariantFields::field_visibilities(self.db, variant));

                        self.list_variant_fields(*ty, variant)
                            .map(move |(fid, ty)| {
                                let is_visible = || {
                                    matches!(adt, hir_def::AdtId::EnumId(..))
                                        || visibilities[fid].is_visible_from(self.db, self.module)
                                };
                                let is_uninhabited = self.is_uninhabited(ty);
                                let private_uninhabited = is_uninhabited && !is_visible();
                                (ty, PrivateUninhabitedField(private_uninhabited))
                            })
                            .collect()
                    }
                    ty_kind => {
                        never!("Unexpected type for `{:?}` constructor: {:?}", ctor, ty_kind);
                        single(*ty)
                    }
                }
            }
            Constructor::Ref => match ty.kind() {
                TyKind::Ref(_, rty, _) => single(rty),
                ty_kind => {
                    never!("Unexpected type for `{:?}` constructor: {:?}", ctor, ty_kind);
                    single(*ty)
                }
            },
            Constructor::Slice(slice) => match ty.kind() {
                TyKind::Slice(inner_ty) | TyKind::Array(inner_ty, _) => {
                    smallvec![(inner_ty, PrivateUninhabitedField(false)); slice.arity()]
                }
                ty_kind => {
                    never!("Unexpected type for `{:?}` constructor: {:?}", ctor, ty_kind);
                    single(*ty)
                }
            },
            Constructor::DerefPattern(_) => {
                unreachable!("Found a `Constructor::DerefPattern` constructor in match checking")
            }
            Constructor::Never
            | Constructor::Bool(..)
            | Constructor::IntRange(..)
            | Constructor::F16Range(..)
            | Constructor::F32Range(..)
            | Constructor::F64Range(..)
            | Constructor::F128Range(..)
            | Constructor::Str(..)
            | Constructor::Opaque(..)
            | Constructor::NonExhaustive
            | Constructor::PrivateUninhabited
            | Constructor::Hidden
            | Constructor::Missing
            | Constructor::Wildcard => {
                smallvec![]
            }
            Constructor::Or => {
                never!("called `Fields::wildcards` on an `Or` ctor");
                smallvec![]
            }
        };
        tys.into_iter()
    }

    fn ctors_for_ty(
        &self,
        ty: &Self::Ty,
    ) -> Result<rustc_pattern_analysis::constructor::ConstructorSet<Self>, Self::Error> {
        let cx = self;

        let make_uint_range = |start, end| {
            IntRange::from_range(
                MaybeInfiniteInt::new_finite_uint(start),
                MaybeInfiniteInt::new_finite_uint(end),
                RangeEnd::Included,
            )
        };
        // This determines the set of all possible constructors for the type `ty`. For numbers,
        // arrays and slices we use ranges and variable-length slices when appropriate.
        //
        // If the `exhaustive_patterns` feature is enabled, we make sure to omit constructors that
        // are statically impossible. E.g., for `Option<!>`, we do not include `Some(_)` in the
        // returned list of constructors.
        // Invariant: this is empty if and only if the type is uninhabited (as determined by
        // `cx.is_uninhabited()`).
        Ok(match ty.kind() {
            TyKind::Bool => ConstructorSet::Bool,
            TyKind::Char => {
                // The valid Unicode Scalar Value ranges.
                ConstructorSet::Integers {
                    range_1: make_uint_range('\u{0000}' as u128, '\u{D7FF}' as u128),
                    range_2: Some(make_uint_range('\u{E000}' as u128, '\u{10FFFF}' as u128)),
                }
            }
            TyKind::Int(ity) => {
                let range = if matches!(ity, IntTy::Isize) {
                    // The min/max values of `isize` are not allowed to be observed.
                    IntRange {
                        lo: MaybeInfiniteInt::NegInfinity,
                        hi: MaybeInfiniteInt::PosInfinity,
                    }
                } else {
                    let size =
                        ity.bit_width().unwrap_or_else(|| self.data_layout.pointer_size().bits());
                    let min = 1u128 << (size - 1);
                    let max = min - 1;
                    let min = MaybeInfiniteInt::new_finite_int(min, size);
                    let max = MaybeInfiniteInt::new_finite_int(max, size);
                    IntRange::from_range(min, max, RangeEnd::Included)
                };
                ConstructorSet::Integers { range_1: range, range_2: None }
            }
            TyKind::Uint(uty) => {
                let range = if matches!(uty, UintTy::Usize) {
                    // The max value of `usize` is not allowed to be observed.
                    let lo = MaybeInfiniteInt::new_finite_uint(0);
                    IntRange { lo, hi: MaybeInfiniteInt::PosInfinity }
                } else {
                    let size = uty
                        .bit_width()
                        .map(Size::from_bits)
                        .unwrap_or_else(|| self.data_layout.pointer_size());
                    let max = size.truncate(u128::MAX);
                    make_uint_range(0, max)
                };
                ConstructorSet::Integers { range_1: range, range_2: None }
            }
            TyKind::Slice(sub_ty) => ConstructorSet::Slice {
                array_len: None,
                subtype_is_empty: cx.is_uninhabited(sub_ty),
            },
            TyKind::Array(sub_ty, len) => {
                // We treat arrays of a constant but unknown length like slices.
                ConstructorSet::Slice {
                    array_len: consteval::try_const_usize(cx.db, len).map(|l| l as usize),
                    subtype_is_empty: cx.is_uninhabited(sub_ty),
                }
            }
            TyKind::Adt(adt_def, subst) => {
                let adt = adt_def.def_id();
                match adt {
                    hir_def::AdtId::EnumId(enum_id) => {
                        let enum_crate = enum_id.krate(self.db);
                        let enum_data = enum_id.enum_variants(cx.db);
                        let is_foreign = enum_crate != self.krate;
                        let is_declared_nonexhaustive = is_foreign
                            && AttrFlags::query(self.db, enum_id.into())
                                .contains(AttrFlags::NON_EXHAUSTIVE);

                        if enum_data.variants.is_empty() && !is_declared_nonexhaustive {
                            ConstructorSet::NoConstructors
                        } else {
                            let mut variants = IndexVec::with_capacity(enum_data.variants.len());
                            for &(variant, _) in enum_data.variants.values() {
                                let is_uninhabited = is_enum_variant_uninhabited_from(
                                    cx.infcx, variant, subst, cx.module, self.env,
                                );
                                let is_doc_hidden = is_foreign
                                    && AttrFlags::query(self.db, variant.into())
                                        .contains(AttrFlags::IS_DOC_HIDDEN);
                                let visibility = if is_uninhabited {
                                    VariantVisibility::Empty
                                } else if is_doc_hidden {
                                    VariantVisibility::Hidden
                                } else {
                                    VariantVisibility::Visible
                                };
                                variants.push(visibility);
                            }

                            if Some(enum_id) == self.lang_items().Option && variants.len() == 2 {
                                // See `EnumVariantContiguousIndex::from_enum_variant_id()`.
                                variants.swap(
                                    EnumVariantContiguousIndex(0),
                                    EnumVariantContiguousIndex(1),
                                );
                            }

                            ConstructorSet::Variants {
                                variants,
                                non_exhaustive: is_declared_nonexhaustive,
                            }
                        }
                    }
                    hir_def::AdtId::UnionId(_) => ConstructorSet::Union,
                    hir_def::AdtId::StructId(_) => {
                        ConstructorSet::Struct { empty: cx.is_uninhabited(*ty) }
                    }
                }
            }
            TyKind::Tuple(..) => ConstructorSet::Struct { empty: cx.is_uninhabited(*ty) },
            TyKind::Ref(..) => ConstructorSet::Ref,
            TyKind::Never => ConstructorSet::NoConstructors,
            // This type is one for which we cannot list constructors, like `str` or `f64`.
            _ => ConstructorSet::Unlistable,
        })
    }

    fn write_variant_name(
        f: &mut fmt::Formatter<'_>,
        _ctor: &Constructor<Self>,
        _ty: &Self::Ty,
    ) -> fmt::Result {
        write!(f, "<write_variant_name unsupported>")
        // We lack the database here ...
        // let variant = ty.as_adt().and_then(|(adt, _)| Self::variant_id_for_adt(db, ctor, adt));

        // if let Some(variant) = variant {
        //     match variant {
        //         VariantId::EnumVariantId(v) => {
        //             write!(f, "{}", db.enum_variant_data(v).name.display(db))?;
        //         }
        //         VariantId::StructId(s) => {
        //             write!(f, "{}", db.struct_data(s).name.display(db))?
        //         }
        //         VariantId::UnionId(u) => {
        //             write!(f, "{}", db.union_data(u).name.display(db))?
        //         }
        //     }
        // }
        // Ok(())
    }

    fn bug(&self, fmt: fmt::Arguments<'_>) {
        never!("{}", fmt)
    }

    fn complexity_exceeded(&self) -> Result<(), Self::Error> {
        Err(())
    }

    fn report_mixed_deref_pat_ctors(
        &self,
        _deref_pat: &DeconstructedPat<'a, 'db>,
        _normal_pat: &DeconstructedPat<'a, 'db>,
    ) {
        // FIXME(deref_patterns): This could report an error comparable to the one in rustc.
    }

    fn exhaustive_witnesses(&self) -> bool {
        self.compute_precise_witnesses
    }
}

impl fmt::Debug for MatchCheckCtx<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MatchCheckCtx").finish()
    }
}
