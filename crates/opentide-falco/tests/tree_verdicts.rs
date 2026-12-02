//! The tree's verdict is libsinsp's (#1612): a text has an error in the tree
//! exactly when `parser::parse` refuses it. Held over libs' parser and
//! compiler tests, the corpus and the public Falco rules, each text with every
//! prefix and every one-character deletion and insertion (more than 550,000 texts).
//! An empty condition and a tuning's fragment are decided before the parser
//! (`check.rs`) and are left out.
//!
//! What agrees here is the verdict. The error's message and offset are
//! libsinsp's alone for now.

mod common;

use common::all_texts;
use opentide_falco::{parser::parse, tree_has_error};

/// Whether `check.rs` reads `text` as a tuning's fragment (`leading_bool_op`):
/// `and` or `or` first, then a blank or a `(`.
fn is_fragment(text: &str) -> bool {
    let head = text.trim_start();
    ["and", "or"].iter().any(|kw| {
        head.strip_prefix(kw)
            .is_some_and(|rest| rest.starts_with([' ', '\t', '\n', '\r', '(']))
    })
}

/// The texts `texts` the tree and the parser disagree on.
fn disagreements(texts: &[String]) -> Vec<String> {
    texts
        .iter()
        .filter(|text| !(text.trim().is_empty() || is_fragment(text)))
        .filter(|text| parse(text).is_err() != tree_has_error(text))
        .cloned()
        .collect()
}

#[test]
fn the_tree_refuses_what_libsinsp_refuses() {
    let texts = all_texts();
    assert!(texts.len() > 500_000, "{}", texts.len());
    let chunk = texts.len().div_ceil(4);
    let wrong: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = texts
            .chunks(chunk)
            .map(|c| s.spawn(|| disagreements(c)))
            .collect();
        runs.into_iter()
            // A worker that panicked fails the test.
            .flat_map(|r| r.join().unwrap())
            .collect()
    });
    assert!(
        wrong.is_empty(),
        "{} texts: {:?}",
        wrong.len(),
        &wrong[..wrong.len().min(10)]
    );
}
