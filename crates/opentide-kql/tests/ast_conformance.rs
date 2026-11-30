//! The typed AST of `kql.ungram` (`src/generated/ast.rs`, written by `cargo xtask codegen`) and
//! its conformance: every tree of the corpus that parses without an error has the shape the
//! `.ungram` states, node by node. What each accessor of the typed AST returns is
//! `ast_accessors.rs`'s.

mod common;
use common::corpus;
use opentide_kql::inspect::{conformance, parse_error_count};

/// Every tree of a corpus file that parses without error has the shape
/// `kql.ungram` says: the typed AST reads it as the grammar spells it.
#[test]
fn every_valid_tree_conforms_to_the_ungram() {
    let mut checked = 0;
    let mut failures = Vec::new();
    for path in corpus() {
        let source = std::fs::read_to_string(&path).expect("corpus file");
        if parse_error_count(&source) > 0 {
            continue;
        }
        checked += 1;
        for problem in conformance(&source) {
            failures.push(format!("{}: {problem}", path.display()));
        }
    }
    assert!(checked > 140, "{checked} files");
    assert!(
        failures.is_empty(),
        "{} problems:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
