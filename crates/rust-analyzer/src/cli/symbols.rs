//! Read Rust code on stdin, print syntax tree on stdout.
use ide::Analysis;
use ide_db::inert_macro_formatter_loader;

use crate::cli::{flags, read_stdin};

impl flags::Symbols {
    pub fn run(self) -> anyhow::Result<()> {
        let text = read_stdin()?;
        let (analysis, file_id) = Analysis::from_single_file(text, inert_macro_formatter_loader());
        let structure = analysis.file_structure(file_id.into()).unwrap();
        for s in structure {
            println!("{s:?}");
        }
        Ok(())
    }
}
