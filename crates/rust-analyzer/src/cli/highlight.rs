//! Read Rust code on stdin, print HTML highlighted version to stdout.

use ide::Analysis;
use ide_db::inert_macro_formatter_loader;

use crate::cli::{flags, read_stdin};

impl flags::Highlight {
    pub fn run(self) -> anyhow::Result<()> {
        let (analysis, file_id) =
            Analysis::from_single_file(read_stdin()?, inert_macro_formatter_loader());
        let html = analysis.highlight_as_html(file_id.into(), self.rainbow).unwrap();
        println!("{html}");
        Ok(())
    }
}
