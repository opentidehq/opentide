//! The typed AST of `leql.ungram` (`src/generated/ast.rs`, written by `cargo xtask codegen`) and
//! its conformance: every corpus tree that parses without an error has the shape the `.ungram`
//! states, node by node.

mod support;

use opentide_leql::ast::{self, RULES};
use opentide_parse::conformance::{Visits, assert_accessors, check};

#[test]
fn every_tree_that_parses_conforms_to_the_ungram() {
    let (mut checked, mut bad) = (0, Vec::new());
    for query in support::queries() {
        let (root, errors) = opentide_leql::debug_syntax(&query);
        if errors > 0 {
            continue;
        }
        checked += 1;
        let mismatches = check(&root, RULES, opentide_leql::debug_grammar());
        if !mismatches.is_empty() {
            bad.push(format!("{query:?}: {mismatches:?}"));
        }
    }
    assert!(checked > 60, "{checked} trees checked");
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
fn every_accessor_agrees_with_the_grammar_on_the_corpus_trees() {
    let mut visits = Visits::default();
    for query in support::queries() {
        let (root, errors) = opentide_leql::debug_syntax(&query);
        if errors == 0 {
            visits.merge(ast::exercise(&root, opentide_leql::debug_grammar()));
        }
    }
    assert_accessors(&visits, RULES, &[]);
}
