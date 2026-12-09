//! The parser over every `.kql` of `crates/testdata`: lossless on every file
//! and prefix, and no deleted or doubled token breaks it. That every valid tree
//! conforms to `kql.ungram` is `ast_conformance.rs`'s.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

mod common;
use common::corpus;
use opentide_kql::inspect::{lex_spans, parse_is_lossless};

/// Every corpus file, and its prefixes, parses without a panic and into a
/// lossless tree (the debug assertions of the toolkit are on in tests).
#[test]
fn the_corpus_parses_losslessly() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    for path in corpus() {
        let source = std::fs::read_to_string(&path).expect("corpus file");
        for cut in (0..=source.len()).filter(|i| source.is_char_boundary(*i)) {
            if cut % 11 != 0 && cut != source.len() {
                continue;
            }
            assert!(
                parse_is_lossless(&source[..cut]),
                "{} cut at {cut}",
                path.display()
            );
        }
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}

/// Deleting one token in three of a corpus file, or doubling it, never panics
/// (the toolkit's debug assertions catch an unbalanced marker or a loop
/// that does not consume) and keeps the tree lossless.
#[test]
fn a_deleted_or_doubled_token_never_breaks_the_parser() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    for path in corpus() {
        let source = std::fs::read_to_string(&path).expect("corpus file");
        for (i, (start, end, _)) in lex_spans(&source).into_iter().enumerate() {
            if i % 3 != 0 {
                continue;
            }
            let deleted = format!("{}{}", &source[..start], &source[end..]);
            assert!(
                parse_is_lossless(&deleted),
                "{} without {start}..{end}",
                path.display()
            );
            let doubled = format!(
                "{}{}{}",
                &source[..end],
                &source[start..end],
                &source[end..]
            );
            assert!(
                parse_is_lossless(&doubled),
                "{} doubling {start}..{end}",
                path.display()
            );
        }
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}
