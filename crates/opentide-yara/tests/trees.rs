//! The trees the engine reads as snapshots: `yara-x-parser`'s CST (YARA-X is the language,
//! ADR 0012 §7.3) of each file of the small corpus, valid and invalid alike, with its syntax
//! errors. A `yara-x-parser` upgrade that changes a tree the highlight, the folding or the
//! corpus gate read shows here.

use opentide_yara::debug_parse;

#[test]
fn corpus_trees() {
    insta::glob!("../../testdata/corpus/yara", "*.yar", |path| {
        let source = std::fs::read_to_string(path).expect("a corpus file");
        insta::assert_snapshot!(debug_parse(&source));
    });
}
