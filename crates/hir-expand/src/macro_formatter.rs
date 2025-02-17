use std::hash::{Hash, Hasher};

use parser::{SyntaxKind, T};
use rustc_hash::FxHashMap;
use span::{Edition, MacroFileId, TextSize};
use syntax::{NodeOrToken, SmolStr, SyntaxNode};
use triomphe::Arc;
use tt::TextRange;

use crate::db::ExpandDatabase;

#[derive(Debug, Clone)]
pub struct FormattedMacroFile {
    pub formatted: Box<str>,
    /// A list of `(original_token_end, formatted_range)`, sorted by `original_token_offset`.
    token_ends: Box<[(TextSize, TextRange)]>,
    /// A list of `(formatted_offset, original_offset)` sorted by `formatted_offset`.
    token_starts_back: Box<[(TextSize, TextSize)]>,
    original_len: TextSize,
}

impl FormattedMacroFile {
    #[inline]
    pub fn original_to_formatted(&self, offset: TextSize) -> TextSize {
        let entry = self.token_ends.partition_point(|&(it, _)| it <= offset);
        if entry >= self.token_ends.len() {
            return TextSize::of(&*self.formatted);
        }
        let (original_end, formatted_range) = self.token_ends[entry];
        let original_distance_from_end = original_end - offset;
        // If the formatted range is smaller, we go to 1 and not 0 because we want to be in the middle, not close
        // to other tokens.
        let formatted_distance_from_start = formatted_range
            .len()
            .checked_sub(original_distance_from_end)
            .unwrap_or(TextSize::new(1));
        formatted_range.start() + formatted_distance_from_start
    }

    #[inline]
    pub fn formatted_to_original(&self, offset: TextSize) -> TextSize {
        let mut entry = self.token_starts_back.partition_point(|&(it, _)| it <= offset);
        if entry >= self.token_starts_back.len() {
            return self.original_len;
        }
        if entry > 0 {
            entry -= 1;
        }
        let (formatted_offset, original_offset) = self.token_starts_back[entry];
        let next_original_offset =
            self.token_starts_back.get(entry + 1).map(|&(_, it)| it).unwrap_or(self.original_len);
        let distance_from_start = offset - formatted_offset;
        let max_distance_from_start = next_original_offset - original_offset;
        let distance_from_start = std::cmp::min(max_distance_from_start, distance_from_start);
        original_offset + distance_from_start
    }
}

impl PartialEq for FormattedMacroFile {
    fn eq(&self, other: &Self) -> bool {
        self.formatted == other.formatted
    }
}

impl Eq for FormattedMacroFile {}

impl Hash for FormattedMacroFile {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.formatted.hash(state);
    }
}

fn compute_formatted_offsets(
    mut formatted: String,
    fallback: String,
    original_syntax: SyntaxNode,
    replacements: Vec<(TextRange, TextSize)>,
) -> Arc<FormattedMacroFile> {
    // Normalize line endings.
    stdx::replace(&mut formatted, '\r', "");

    let mut token_ends = Vec::new();
    let mut token_starts_back = Vec::new();

    // Follow the syntax tree in conjunction with the formatted string. The only change that can happen is additional
    // whitespaces in the formatted string. All we should do is just ignore them (but track their location). Also,
    // we ignore whitespace tokens (they should not matter much, and this simplifies the implementation).
    let mut replacements_iter = replacements.iter().peekable();
    let mut formatted_offset = 0;
    let mut tokens = itertools::peek_nth(original_syntax.preorder_with_tokens().filter_map(
        |event| match event {
            syntax::WalkEvent::Enter(NodeOrToken::Token(token)) => {
                (token.kind() != SyntaxKind::WHITESPACE).then_some(token)
            }
            _ => None,
        },
    ));
    while let Some(token) = tokens.next() {
        if formatted_offset >= formatted.len() {
            // Skip trailing `},`.
            if std::iter::once(token)
                .chain(tokens)
                .all(|token| matches!(token.kind(), T!['}'] | T![,]))
            {
                break;
            }

            tracing::error!(
                ?formatted_offset,
                "rustfmt formatted string doesn't contain its whole input"
            );
            return compute_formatted_offsets(
                fallback.clone(),
                fallback,
                original_syntax,
                replacements,
            );
        }

        let mut chars = formatted[formatted_offset..].chars();
        while let Some(ch) = chars.next() {
            if ch.is_whitespace()
                || (ch == '{' && token.kind() != T!['{'])
                || (ch == ',' && token.kind() != T![,])
                || (ch == ';' && token.kind() != T![;])
                || (ch == '"' && chars.as_str().starts_with("C\""))
                || (ch == '}' && token.kind() != T!['}'])
            {
                // `{};,`, "C" in `extern` are characters rustfmt might insert.
                formatted_offset += ch.len_utf8();
            } else {
                break;
            }
        }

        let formatted_token_start = TextSize::new(formatted_offset as u32);
        let formatted_token_len =
            if replacements_iter.peek().is_some_and(|&&(range, _)| range == token.text_range()) {
                let (_, formatted_token_len) = *replacements_iter.next().unwrap();
                formatted_offset += usize::from(formatted_token_len);
                formatted_token_len
            } else {
                let formatted_from = &formatted[formatted_offset..];
                if !formatted_from.starts_with(token.text()) {
                    if (matches!(token.kind(), T!['('] | T!['{'])
                        && formatted_from.starts_with('['))
                        || (matches!(token.kind(), T![')'] | T!['}'])
                            && formatted_from.starts_with(']'))
                    {
                        // rustfmt replaces `vec!()`/`vec!{}` with `vec![]`. This `if` needs to come first.
                        // Do nothing.
                    } else if matches!(
                        token.kind(),
                        T![,]
                            | T!['{']
                            | T!['}']
                            | T![|]
                            | T![for]
                            | T![<]
                            | T![>]
                            | T![:]
                            | T![::]
                            | T![where]
                    ) {
                        // rustfmt might remove `|,{}for<>::where`.
                        continue;
                    } else {
                        tracing::error!(
                            ?formatted_offset,
                            "rustfmt formatted string doesn't contain its whole input"
                        );
                        // dbg!(&formatted[formatted_offset..], &token);
                        return compute_formatted_offsets(
                            fallback.clone(),
                            fallback,
                            original_syntax,
                            replacements,
                        );
                    }
                }
                formatted_offset += usize::from(token.text_range().len());
                token.text_range().len()
            };
        let formatted_token_range = TextRange::at(formatted_token_start, formatted_token_len);
        token_ends.push((token.text_range().end(), formatted_token_range));
        token_starts_back.push((formatted_token_start, token.text_range().start()));
    }

    let result = FormattedMacroFile {
        formatted: formatted.into_boxed_str(),
        token_ends: token_ends.into_boxed_slice(),
        token_starts_back: token_starts_back.into_boxed_slice(),
        original_len: original_syntax.text_range().len(),
    };
    Arc::new(result)
}

pub(crate) fn format_macro_file(
    db: &dyn ExpandDatabase,
    file: MacroFileId,
) -> Arc<FormattedMacroFile> {
    let target_crate_id = db.lookup_intern_macro_call(file.macro_call_id).krate;

    let (original_syntax, span_map) = db.parse_macro_expansion(file).value;

    let original_syntax = original_syntax.syntax_node();

    let mut rustfmt_input =
        String::with_capacity(usize::from(original_syntax.text_range().len()) * 80 / 64);
    let mut replacements = Vec::new();

    let crate_graph = db.crate_graph();
    let target_crate = &crate_graph[target_crate_id];
    let mut syntax_ctx_id_to_dollar_crate_replacement = FxHashMap::default();
    // let mut last_token_kind = SyntaxKind::EOF;
    for event in original_syntax.preorder_with_tokens() {
        let token = match event {
            syntax::WalkEvent::Enter(NodeOrToken::Token(token)) => token,
            _ => continue,
        };

        // if (last_token_kind.is_any_identifier() || last_token_kind == SyntaxKind::LIFETIME) && token.kind().is_any_identifier() {
        rustfmt_input.push(' ');
        // }

        if token.kind() == SyntaxKind::IDENT && token.text() == "$crate" {
            let ctx = span_map.span_at(token.text_range().start()).ctx;
            let replacement =
                syntax_ctx_id_to_dollar_crate_replacement.entry(ctx).or_insert_with(|| {
                    let ctx_data = db.lookup_intern_syntax_context(ctx);
                    let macro_call_id = ctx_data
                        .outer_expn
                        .expect("`$crate` cannot come from `SyntaxContextId::ROOT`");
                    let macro_call = db.lookup_intern_macro_call(macro_call_id);
                    let macro_def_crate = macro_call.def.krate;
                    // First, if this is the same crate as the macro, nothing will work but `crate`.
                    // If not, if the target trait has the macro's crate as a dependency, using the dependency name
                    // will work in inserted code and match the user's expectation.
                    // If not, the crate's display name is what the dependency name is likely to be once such dependency
                    // is inserted, and also understandable to the user.
                    // Lastly, if nothing else found, resort to leaving `$crate`.
                    if target_crate_id == macro_def_crate {
                        SmolStr::new_static("crate")
                    } else if let Some(dep) =
                        target_crate.dependencies.iter().find(|dep| dep.crate_id == macro_def_crate)
                    {
                        SmolStr::new(dep.name.as_str())
                    } else if let Some(crate_name) = &crate_graph[macro_def_crate].display_name {
                        SmolStr::new(crate_name.crate_name().as_str())
                    } else {
                        return SmolStr::new_static("unknown_crate");
                    }
                });
            rustfmt_input.push_str(replacement);
            replacements.push((token.text_range(), TextSize::of(&**replacement)));
        } else {
            rustfmt_input.push_str(token.text());
        }

        // last_token_kind = token.kind();
    }

    let formatted = db.run_rustfmt_on_macro_file(&rustfmt_input, target_crate.edition);
    // dbg!(&formatted, &original_syntax);
    compute_formatted_offsets(formatted, rustfmt_input, original_syntax, replacements)
}

pub trait MacroFormatterLoader {
    fn run_rustfmt_on_macro_file(&self, rustfmt_input: &str, edition: Edition) -> String;
}

#[cfg(test)]
mod tests {
    use expect_test::{expect, Expect};
    use itertools::Itertools;
    use span::Edition;
    use syntax::ast;
    use tt::{TextRange, TextSize};

    use crate::macro_formatter::{compute_formatted_offsets, FormattedMacroFile};

    #[track_caller]
    fn check_offsets(
        #[rust_analyzer::rust_fixture] original: &str,
        #[rust_analyzer::rust_fixture] formatted: &str,
        replacements: Vec<(TextRange, TextSize)>,
        expected_token_starts: Expect,
        expected_token_starts_back: Expect,
    ) {
        let original_syntax =
            ast::SourceFile::parse(original.trim(), Edition::CURRENT).syntax_node();
        let FormattedMacroFile {
            formatted: _,
            token_ends: token_starts,
            token_starts_back,
            original_len: _,
        } = &*compute_formatted_offsets(
            formatted.trim().to_owned(),
            formatted.trim().to_owned(),
            original_syntax,
            replacements,
        );
        expected_token_starts.assert_eq(
            &token_starts
                .iter()
                .sorted_unstable_by_key(|it| it.0)
                .format_with("\n", |(a, b), format| format(&format_args!("{a:?} -> {b:?}")))
                .to_string(),
        );
        expected_token_starts_back.assert_eq(
            &token_starts_back
                .iter()
                .format_with("\n", |(a, b), format| format(&format_args!("{a:?} -> {b:?}")))
                .to_string(),
        );
    }

    #[test]
    fn offsets() {
        check_offsets(
            r#"
fn foo(){let x=3;}
        "#,
            r#"
fn foo() {
    let x = 3;
}
        "#,
            Vec::new(),
            expect![[r#"
                0 -> 0..2
                3 -> 3..6
                6 -> 6..7
                7 -> 7..8
                8 -> 9..10
                9 -> 15..18
                13 -> 19..20
                14 -> 21..22
                15 -> 23..24
                16 -> 24..25
                17 -> 26..27"#]],
            expect![[r#"
                0 -> 0
                3 -> 3
                6 -> 6
                7 -> 7
                9 -> 8
                15 -> 9
                19 -> 13
                21 -> 14
                23 -> 15
                24 -> 16
                26 -> 17"#]],
        );
    }
}
