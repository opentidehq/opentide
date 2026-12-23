//! The fixtures of the specification: the proof says that a module is read as
//! the formal definition reads it, and these say that the definition reads
//! what the specification does.

#![expect(
    clippy::unwrap_used,
    reason = "a fixture that does not load fails the test"
)]

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use opentide_mir::{Problem, read_form};
use serde_json::Value;

/// Each fixture's name, its module as a text, and what is said of it.
fn fixtures(kind: &str) -> BTreeMap<String, (String, Option<String>)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-mir")
        .join(kind);
    fs::read_dir(dir)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let fixture: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
            let name = path.file_stem().unwrap().to_str().unwrap().to_owned();
            let says = fixture["says"].as_str().map(str::to_owned);
            (name, (fixture["module"].to_string(), says))
        })
        .collect()
}

/// A problem in one line, with the text from where it is.
fn told(text: &str, problem: Problem) -> String {
    let near: String = text.chars().skip(problem.at).take(24).collect();
    let key = problem.key.map(|k| format!(" `{k}`")).unwrap_or_default();
    format!("{}{key}: {near}", problem.says)
}

#[test]
fn every_valid_module_is_read() {
    let all = fixtures("valid");
    assert!(all.len() >= 132, "{} fixtures", all.len());
    for (name, (text, _)) in all {
        if let Err(problem) = read_form(&text) {
            panic!("{name}: {}", told(&text, problem));
        }
    }
}

/// The invalid modules that have the form of one: what is wrong with them is
/// in what refers to what, which `read_form` does not look at.
const FORMED: [&str; 12] = [
    "cycle",
    "edge",
    "fill-on-empty",
    "missing-key",
    "no-such-plan",
    "on-empty",
    "once-reads-a-parameter",
    "open-lengths",
    "parameter-of-nothing",
    "pending-any-order",
    "side-outside-a-join",
    "tokenizer",
];

#[test]
fn a_module_without_the_form_of_one_is_refused_where_it_is_wrong() {
    let mut formed = Vec::new();
    let mut refused = Vec::new();
    for (name, (text, _)) in fixtures("invalid") {
        match read_form(&text) {
            Ok(_) => formed.push(name),
            Err(problem) => refused.push(format!("{name}: {}", told(&text, problem))),
        }
    }
    assert_eq!(formed, FORMED);
    insta::assert_snapshot!(refused.join("\n"));
}
