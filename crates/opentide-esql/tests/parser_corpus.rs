//! The parser over every ES|QL file of the corpora: a lossless tree.

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_esql::{parser, syntax};

use std::path::PathBuf;

/// Every `.esql` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    corpus_files::corpus("esql", 150)
}

#[test]
fn every_corpus_file_parses_losslessly() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    let files = corpus();
    assert!(files.len() > 150, "{} files", files.len());
    for path in files {
        let source = std::fs::read_to_string(&path).unwrap_or_default();
        let parse = parser::parse(&source);
        let tree = rowan::SyntaxNode::<syntax::Lang>::new_root(parse.green);
        assert_eq!(
            tree.to_string(),
            source,
            "{} is not lossless",
            path.display()
        );
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}
