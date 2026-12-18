//! The editor's signal library against the specification's expected results
//! (`fixtures/cross-object/signal-reuse`, vendored in
//! `tests/fixtures/specifications/signal-reuse`, RFC 0011): the signals an
//! objective owns are its effective signals that its own file defines.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a panic is a failed test"
)]

use opentide_analysis::tide::{IndexedObject, SignalLibrary, index_object};
use opentide_core::tree::Node;
use serde_json::Value;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/specifications/signal-reuse")
}

fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            files(&path, out);
        } else if path.extension().is_some_and(|e| e == "yaml") {
            out.push(path);
        }
    }
}

fn workspace(name: &str) -> Vec<IndexedObject> {
    let mut paths = Vec::new();
    files(&root().join(name), &mut paths);
    paths.sort();
    paths
        .iter()
        .filter_map(|path| {
            let source = std::fs::read_to_string(path).unwrap();
            index_object(&path.display().to_string(), &source)
        })
        .collect()
}

/// The lower-cased UUIDs of the definition entries (a `uuid`, no `reuse`) of
/// an objective's file, read from its body independently of the library.
fn defined_in(object: &IndexedObject) -> BTreeSet<String> {
    let items = object
        .body
        .node()
        .get("objective")
        .and_then(|objective| objective.get("signals"))
        .and_then(Node::items);
    items
        .iter()
        .flat_map(|items| items.iter())
        .filter(|item| item.get("reuse").is_none())
        .filter_map(|item| item.get("uuid")?.as_str().map(str::to_ascii_lowercase))
        .collect()
}

#[test]
fn the_library_owns_the_effective_signals_each_objectives_file_defines() {
    let expected: Value =
        serde_json::from_str(&std::fs::read_to_string(root().join("expected.json")).unwrap())
            .unwrap();
    for name in ["valid", "invalid"] {
        let workspace = workspace(name);
        assert!(!workspace.is_empty(), "{name}");
        let library = SignalLibrary::new(&workspace);
        let effective = expected[name]["effective_signals"].as_object().unwrap();
        let mut checked = 0;
        for object in workspace.iter().filter(|o| o.object_type == "objective") {
            let Some(list) = effective.get(&object.uuid.to_ascii_lowercase()) else {
                continue;
            };
            let defined = defined_in(object);
            let want: BTreeSet<String> = list
                .as_array()
                .unwrap()
                .iter()
                .map(|uuid| uuid.as_str().unwrap().to_owned())
                .filter(|uuid| defined.contains(uuid))
                .filter(|uuid| {
                    // A UUID an object or an earlier definition has first is
                    // not this file's to own.
                    library
                        .signal(uuid)
                        .is_some_and(|def| std::ptr::eq(def.owner, object))
                })
                .collect();
            let owned: BTreeSet<String> = library
                .signals()
                .iter()
                .filter(|def| std::ptr::eq(def.owner, object))
                .map(|def| def.uuid.to_ascii_lowercase())
                .collect();
            // Everything the library gives the objective is in its effective
            // signals, and nothing it defines first is missing.
            let all: BTreeSet<&str> = list
                .as_array()
                .unwrap()
                .iter()
                .filter_map(Value::as_str)
                .collect();
            assert!(
                owned.iter().all(|uuid| all.contains(uuid.as_str())),
                "{name}: {}",
                object.path
            );
            assert_eq!(owned, want, "{name}: {}", object.path);
            checked += 1;
        }
        assert!(checked > 0, "{name}: no objective was compared");
    }
}
