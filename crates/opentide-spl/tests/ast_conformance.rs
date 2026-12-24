//! Every tree of the parser conforms to `spl.ungram`: wherever it accepts a
//! file, the children of each node match the rule the grammar documents
//! (`cargo xtask codegen` writes the rules as data).

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_parse::conformance::{Visits, assert_accessors, check};
use opentide_spl::ast::{RULES, exercise};
use opentide_spl::syntax::{GRAMMAR, parse};
use std::path::Path;

#[expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]
fn body(path: &Path) -> String {
    let text = std::fs::read_to_string(path).expect("read");
    if path.components().any(|c| c.as_os_str() == "corpus") {
        text.lines().skip(1).collect::<Vec<_>>().join("\n")
    } else {
        text
    }
}

#[test]
fn every_accepted_file_conforms_to_the_ungram() {
    let files = corpus_files::corpus("spl", 250);
    let (mut checked, mut failures) = (0, Vec::new());
    for path in files {
        let source = body(&path);
        let (tree, parse) = parse(&source);
        if !parse.errors.is_empty() {
            continue;
        }
        checked += 1;
        for mismatch in check(&tree, RULES, GRAMMAR).iter().take(2) {
            failures.push(format!("{}: {mismatch}", path.display()));
        }
    }
    assert!(checked > 200, "{checked} files");
    assert!(
        failures.is_empty(),
        "{} mismatches:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// Node kinds of `spl.ungram` no tree can have, each with the reason.
const UNREACHABLE: &[(&str, &str)] = &[];

/// Queries for the kinds the corpus has no file for: `ParenExpr` (a parenthesised expression).
const EXTRA: &[&str] = &["search a=1 | where (a > 1) AND (b < 2)"];

/// Every accessor of every node of the corpus trees returns what the grammar declares for it,
/// a child of the node it came from, in order, and the accessors together account for every
/// child node; and the corpus has a node of every kind of the grammar bar `UNREACHABLE`.
#[test]
fn every_accessor_agrees_with_the_grammar_on_the_corpus_trees() {
    let files = corpus_files::corpus("spl", 250);
    let mut visits = Visits::default();
    for path in files {
        let (tree, parse) = parse(&body(&path));
        if parse.errors.is_empty() {
            visits.merge(exercise(&tree, GRAMMAR));
        }
    }
    for source in EXTRA {
        let (tree, parse) = parse(source);
        assert!(parse.errors.is_empty(), "{source}");
        visits.merge(exercise(&tree, GRAMMAR));
    }
    assert_accessors(&visits, RULES, UNREACHABLE);
}
