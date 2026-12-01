//! A tree snapshot per KQL corpus file and external rule: the tree and the
//! errors of the pure-Rust parser, one `insta` snapshot each
//! (`tests/snapshots/`). A change to the grammar shows as a reviewed snapshot
//! diff. The parser's own unit snapshots (`src/parser/snapshots/`) hold one
//! form each; these hold whole queries.

use opentide_kql::inspect::debug_parse;

#[test]
fn trees_of_the_corpus() {
    insta::glob!("../../testdata", "corpus/kql/*.kql", |path| {
        let source = std::fs::read_to_string(path).unwrap_or_default();
        insta::assert_snapshot!(debug_parse(&source));
    });
}

#[test]
fn trees_of_the_external_rules() {
    insta::glob!("../../testdata", "conformance/external/kql/*.kql", |path| {
        let source = std::fs::read_to_string(path).unwrap_or_default();
        insta::assert_snapshot!(debug_parse(&source));
    });
}

/// Broken queries: where the parser reports, what it wraps, how it goes on.
#[test]
fn recovery() {
    for (name, source) in [
        ("missing_predicate", "T | where | take 1"),
        ("unclosed_paren", "T | where (a == 1 | take 1"),
        ("stray_close", "T | where a == 1) | take 1"),
        ("empty_pipe", "T | | take 1"),
        ("double_operator", "T | extend x = 1 + * 2"),
        ("unclosed_call", "T | extend x = f(1, 2 | take 1"),
        ("trailing_comma", "T | project a, b,"),
        ("unclosed_string", "T | where a == \"abc"),
        ("unknown_operator", "T | wehre a == 1 | take 1"),
        ("let_without_semicolon", "let x = 1\nT | take x"),
    ] {
        insta::assert_snapshot!(name, format!("{source}\n{}", debug_parse(source)));
    }
}
