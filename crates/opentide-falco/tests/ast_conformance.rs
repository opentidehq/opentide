//! The tree against `falco.ungram`, the grammar its typed AST
//! (`src/generated/ast.rs`, `cargo xtask codegen`) is written from: every tree
//! without an error, of the corpus, the public Falco rules and libs' parser
//! and compiler tests, conforms to it, and every accessor returns what the
//! grammar declares on them.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_falco::{debug_accessor_visits, debug_conformance, tree_has_error};
use opentide_parse::conformance::{Visits, assert_accessors};
use serde_json::Value;
use std::path::{Path, PathBuf};

fn testdata() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata")
}

fn falco_files(dir: &Path, out: &mut Vec<String>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            falco_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "falco") {
            let text = std::fs::read_to_string(&path).unwrap();
            out.push(match text.strip_prefix("# prod:") {
                Some(rest) => rest.split_once('\n').map_or("", |(_, t)| t).to_owned(),
                None => text,
            });
        }
    }
}

/// Every text without a syntax error in the tree.
fn clean_texts() -> Vec<String> {
    let mut texts = Vec::new();
    falco_files(&testdata().join("corpus/falco"), &mut texts);
    falco_files(&testdata().join("conformance/external/falco"), &mut texts);
    let conformance = testdata().join("conformance/libsinsp");
    for (file, key) in [("parser.json", "input"), ("compiler.json", "filter")] {
        let doc: Value =
            serde_json::from_str(&std::fs::read_to_string(conformance.join(file)).unwrap())
                .unwrap();
        for fx in doc["fixtures"].as_array().unwrap() {
            texts.push(fx[key].as_str().unwrap().to_owned());
        }
    }
    texts.retain(|t| !tree_has_error(t));
    texts
}

#[test]
fn every_tree_without_an_error_conforms_to_the_grammar() {
    let texts = clean_texts();
    assert!(texts.len() > 700, "{}", texts.len());
    let misfits: Vec<String> = texts
        .iter()
        .flat_map(|t| {
            debug_conformance(t)
                .into_iter()
                .map(move |m| format!("{t:?}: {m}"))
        })
        .collect();
    assert!(misfits.is_empty(), "{}", misfits.join("\n"));
}

/// Node kinds of `falco.ungram` no tree can have, each with the reason.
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
    assert_accessors(&visits, opentide_falco::ast::RULES, UNREACHABLE);
}
