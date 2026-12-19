//! Unit tests of the crate's API: the dialect, the parse and the one syntax diagnostic.

use opentide_core::{Severity, codes};

use crate::{Dialect, SyntaxKind as K, parse, parses, syntax_diagnostics};

const RULE: &str = "title: t\nlogsource:\n  category: process_creation\ndetection:\n  selection:\n    Image|endswith: '\\cmd.exe'\n  condition: selection\n";

#[test]
fn only_harfanglab_is_a_dialect_of_its_own() {
    assert_eq!(Dialect::for_platform("harfanglab"), Dialect::HarfangLab);
    for other in ["sentinel", "splunk", "elastic", "", "HarfangLab", "sigma"] {
        assert_eq!(Dialect::for_platform(other), Dialect::Standard, "{other}");
    }
    assert_eq!(Dialect::default(), Dialect::Standard);
}

#[test]
fn a_rule_parses_to_a_tree_of_its_text() {
    let parsed = parse(RULE);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert_eq!(parsed.root.kind(), K::SOURCE_FILE);
    assert_eq!(parsed.root.to_string(), RULE);
    assert!(parses(RULE));
    assert!(syntax_diagnostics(RULE).is_empty());
}

#[test]
fn an_empty_file_parses() {
    for source in ["", "\n", "# a comment\n", "---\n", "---\n...\n"] {
        assert!(parses(source), "{source:?}");
    }
}

#[test]
fn the_first_syntax_error_is_the_one_diagnostic() {
    let source =
        "title: t\ndetection:\n  selection:\n    a: b\n  condition: selection and\nx: 'open\n";
    let found = syntax_diagnostics(source);
    assert_eq!(found.len(), 1, "{found:?}");
    let d = &found[0];
    assert_eq!(d.code, codes::SIGMA_PARSE_ERROR);
    assert_eq!(d.severity, Severity::Error);
    assert!(d.message.starts_with("Sigma syntax error"), "{}", d.message);
    assert!(d.message.contains("after `and`"), "{}", d.message);
    // The condition is on line 5 (index 4), and the error is at its end.
    assert_eq!(d.range.start.line, 4);
}

#[test]
fn a_nesting_error_names_no_token() {
    let source = format!("a: {}", "[".repeat(5_000));
    let found = syntax_diagnostics(&source);
    assert_eq!(found.len(), 1);
    assert!(
        found[0].message.contains("nesting deeper than"),
        "{}",
        found[0].message
    );
}

#[test]
fn every_document_of_a_file_is_a_node() {
    let source = "title: a\n---\ntitle: b\n---\ntitle: c\n";
    let parsed = parse(source);
    assert!(parsed.errors.is_empty());
    let documents = parsed
        .root
        .children()
        .filter(|n| n.kind() == K::DOCUMENT)
        .count();
    assert_eq!(documents, 3);
}

#[test]
fn a_key_is_a_field_key_only_in_a_search() {
    let source = "title: a|b\ndetection:\n  s:\n    a|b: c\n  condition: s\n";
    let parsed = parse(source);
    let fields: Vec<String> = parsed
        .root
        .descendants()
        .filter(|n| n.kind() == K::FIELD_KEY)
        .map(|n| n.text().to_string())
        .collect();
    assert_eq!(fields, ["a|b"]);
    assert!(parsed.errors.is_empty());
}
