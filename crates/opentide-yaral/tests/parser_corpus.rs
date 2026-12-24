//! The parser over every YARA-L file of the corpora: the tree is lossless
//! (`opentide-analysis`'s `parser_baseline` keeps each file's verdict). That a
//! valid file's tree conforms to `yaral.ungram` is `ast_conformance.rs`'s.

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_yaral::parse_facts::{parse_error_count, parse_is_lossless};
use std::path::PathBuf;

/// Every `.yaral` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    corpus_files::corpus("yaral", 200)
}

#[test]
fn every_corpus_file_parses_losslessly() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    let files = corpus();
    assert!(files.len() > 200, "{} files", files.len());
    let (mut valid, mut broken) = (0, 0);
    for path in files {
        let source = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            parse_is_lossless(&source),
            "{} is not lossless",
            path.display()
        );
        if parse_error_count(&source) == 0 {
            valid += 1;
        } else {
            broken += 1;
        }
    }
    assert!(valid > 150 && broken > 50, "{valid} valid, {broken} broken");
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}
