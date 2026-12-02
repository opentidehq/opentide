//! The tree against `exabeam.ungram`, the grammar its typed AST
//! (`src/generated/ast.rs`, `cargo xtask codegen`) is written from: every tree
//! without an error, of the corpus and of `reference.json`'s queries with their
//! prefixes, conforms to it, and every accessor returns what the grammar
//! declares on them.

mod common;

use opentide_exabeam::{debug_accessor_visits, debug_conformance, debug_parse};
use opentide_parse::conformance::{Visits, assert_accessors};

/// Every text whose tree has no error node: no syntax error, and not a query
/// that starts with `/`, which the grammar does not read.
fn clean_texts() -> Vec<String> {
    let mut texts: Vec<String> = common::queries()
        .iter()
        .flat_map(|q| {
            q.char_indices()
                .map(|(i, _)| q.get(..i).unwrap_or_default().to_owned())
                .chain([q.clone()])
                .collect::<Vec<_>>()
        })
        .collect();
    texts.sort();
    texts.dedup();
    texts.retain(|t| !debug_parse(t).contains("ERROR@"));
    texts
}

#[test]
fn every_tree_without_an_error_conforms_to_the_grammar() {
    let texts = clean_texts();
    assert!(texts.len() > 3_000, "{}", texts.len());
    let misfits: Vec<String> = texts
        .iter()
        .flat_map(|t| {
            debug_conformance(t)
                .into_iter()
                .map(move |m| format!("{t:?}: {m}"))
        })
        .collect();
    assert!(
        misfits.is_empty(),
        "{} misfits:\n{}",
        misfits.len(),
        misfits[..misfits.len().min(20)].join("\n")
    );
}

/// Node kinds of `exabeam.ungram` no tree can have, each with the reason.
const UNREACHABLE: &[(&str, &str)] = &[];

/// Every accessor of every node of those trees returns what the grammar
/// declares for it, a child of the node, in order, and the accessors
/// together account for every child node; and the trees have a node of every
/// kind of the grammar.
#[test]
fn every_accessor_agrees_with_the_grammar() {
    let mut visits = Visits::default();
    for text in clean_texts() {
        visits.merge(debug_accessor_visits(&text));
    }
    assert_accessors(&visits, opentide_exabeam::ast::RULES, UNREACHABLE);
}
