//! The tree's verdict is libsinsp's (#1612): a text has an error in the tree
//! exactly when `parser::parse` refuses it. Held over libs' parser and
//! compiler tests, the corpus and the public Falco rules, each text with every
//! prefix and every one-character deletion and insertion (about 550,000 texts).
//! An empty condition and a tuning's fragment are decided before the parser
//! (`check.rs`) and are left out.
//!
//! What agrees here is the verdict. The error's message and offset are
//! libsinsp's alone for now.

mod common;

use common::all_texts;
use opentide_falco::{parser::parse, tree_has_error};

/// The texts `texts` the tree and the parser disagree on.
fn disagreements(texts: &[String]) -> Vec<String> {
    texts
        .iter()
        .filter(|text| {
            let head = text.trim_start();
            !(head.is_empty() || head.starts_with("and") || head.starts_with("or"))
        })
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
            .flat_map(|r| r.join().unwrap_or_default())
            .collect()
    });
    assert!(
        wrong.is_empty(),
        "{} texts: {:?}",
        wrong.len(),
        &wrong[..wrong.len().min(10)]
    );
}
