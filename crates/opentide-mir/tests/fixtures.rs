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

use opentide_mir::{Problem, read};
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

/// The problems of a module, one in a line, with the text from where each is.
fn told(text: &str, problems: &[Problem]) -> String {
    let lines: Vec<String> = problems
        .iter()
        .map(|problem| {
            let near: String = text.chars().skip(problem.at).take(24).collect();
            let about = problem.name.as_ref().map(|n| format!(" `{n}`"));
            format!("{}{}: {near}", problem.says, about.unwrap_or_default())
        })
        .collect();
    lines.join("; ")
}

#[test]
fn every_valid_module_is_read() {
    let all = fixtures("valid");
    assert!(all.len() >= 159, "{} fixtures", all.len());
    for (name, (text, _)) in all {
        if let Err(problems) = read(&text) {
            panic!("{name}: {}", told(&text, &problems));
        }
    }
}

#[test]
fn every_invalid_module_is_refused_where_it_is_wrong() {
    let all = fixtures("invalid");
    assert!(all.len() >= 35, "{} fixtures", all.len());
    let refused: Vec<String> = all
        .into_iter()
        .map(|(name, (text, _))| match read(&text) {
            Ok(_) => panic!("{name} is read"),
            Err(problems) => format!("{name}: {}", told(&text, &problems)),
        })
        .collect();
    insta::assert_snapshot!(refused.join("\n"));
}

/// Every node of a module with keys, as a pointer and its kind.
fn keyed(at: &str, of: &Value, found: &mut Vec<(String, String)>) {
    const KEYED: [&str; 7] = [
        "group", "join", "keep", "scan", "sequence", "session", "window",
    ];
    match of {
        Value::Object(members) => {
            if let Some(node) = of["node"].as_str().filter(|node| KEYED.contains(node)) {
                found.push((at.to_owned(), node.to_owned()));
            }
            for (name, value) in members {
                keyed(&format!("{at}/{name}"), value, found);
            }
        }
        Value::Array(items) => {
            for (i, value) in items.iter().enumerate() {
                keyed(&format!("{at}/{i}"), value, found);
            }
        }
        _ => {}
    }
}

#[test]
fn a_key_that_repeats_a_value_is_for_a_group_alone() {
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    for (name, (text, _)) in fixtures("valid") {
        let module: Value = serde_json::from_str(&text).unwrap();
        let mut nodes = Vec::new();
        keyed("", &module, &mut nodes);
        for (at, node) in nodes {
            let reads = |list: Value| {
                let mut module = module.clone();
                module.pointer_mut(&at).unwrap()["list_key"] = list;
                read(&module.to_string()).is_ok()
            };
            // The node may hold the option at all, so `every` is what is refused.
            assert!(reads("whole".into()), "{name}{at}");
            let one_of = serde_json::json!(
                {"open": ["whole", "every"], "id": "repeats", "reason": "test"}
            );
            for list in ["every".into(), one_of] {
                assert_eq!(reads(list), node == "group", "{name}{at}: a {node}");
            }
            *kinds.entry(node).or_default() += 1;
        }
    }
    assert_eq!(kinds.len(), 7, "{kinds:?}");
}
