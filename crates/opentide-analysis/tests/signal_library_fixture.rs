//! The editor's signal library against the specification's expected results
//! (`fixtures/cross-object/signal-reuse`, vendored in
//! `tests/fixtures/specifications/signal-reuse`, RFC 0011): the signals an
//! objective owns are its effective signals that its own file defines.

#![expect(clippy::unwrap_used, reason = "a test: a panic is a failed test")]

use opentide_analysis::tide::{IndexedObject, SignalLibrary, index_object};
use opentide_core::tree::Node;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap};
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

/// Who claims each UUID first, derived from the files alone and the rule of
/// RFC 0011, not from the library: the families in the order threats,
/// objectives, rules (the folder a file is in), the files of a family by
/// path in byte order, and in a file its own `metadata.uuid` before the
/// definitions of its `objective.signals` in list order (an entry with a
/// `uuid` and no `reuse`). The first claim of a UUID, compared in lower case,
/// owns it: the path of its file and the entry's position, none for the
/// object's own.
fn first_claims(name: &str) -> HashMap<String, (String, Option<usize>)> {
    let base = root().join(name);
    let mut paths = Vec::new();
    files(&base, &mut paths);
    let family = |path: &Path| {
        let first = path
            .strip_prefix(&base)
            .unwrap()
            .components()
            .next()
            .unwrap();
        match first.as_os_str().to_str().unwrap() {
            "threats" => 0,
            "objectives" => 1,
            "rules" => 2,
            other => panic!("a folder outside the families: {other}"),
        }
    };
    paths.sort_by(|a, b| {
        family(a).cmp(&family(b)).then_with(|| {
            a.display()
                .to_string()
                .as_bytes()
                .cmp(b.display().to_string().as_bytes())
        })
    });
    let mut claims = HashMap::new();
    for path in &paths {
        let shown = path.display().to_string();
        let source = std::fs::read_to_string(path).unwrap();
        let Some(object) = index_object(&shown, &source) else {
            continue;
        };
        let root = object.body.node();
        if let Some(own) = root
            .get("metadata")
            .and_then(|m| m.get("uuid"))
            .and_then(Node::as_str)
        {
            claims
                .entry(own.to_ascii_lowercase())
                .or_insert((shown.clone(), None));
        }
        if family(path) != 1 {
            continue;
        }
        let items = root
            .get("objective")
            .and_then(|objective| objective.get("signals"))
            .and_then(Node::items);
        for (position, item) in items.iter().flat_map(|items| items.iter()).enumerate() {
            if item.get("reuse").is_some() {
                continue;
            }
            if let Some(uuid) = item.get("uuid").and_then(Node::as_str) {
                claims
                    .entry(uuid.to_ascii_lowercase())
                    .or_insert((shown.clone(), Some(position)));
            }
        }
    }
    claims
}

#[test]
fn the_library_gives_each_uuid_to_its_first_claim_in_index_order() {
    for name in ["valid", "invalid"] {
        let workspace = workspace(name);
        let library = SignalLibrary::new(&workspace);
        let claims = first_claims(name);
        let mut signals = 0;
        for (uuid, (path, position)) in &claims {
            match position {
                Some(position) => {
                    signals += 1;
                    let def = library
                        .signal(uuid)
                        .unwrap_or_else(|| panic!("{name}: {uuid} is {path}'s signal"));
                    assert_eq!(&def.owner.path, path, "{name}: {uuid}");
                    assert_eq!(def.position, *position, "{name}: {uuid}");
                }
                None => assert!(
                    library.signal(uuid).is_none(),
                    "{name}: {uuid} is an object's"
                ),
            }
        }
        // Nothing but the first claims is in the library.
        assert_eq!(library.signals().len(), signals, "{name}");
        assert!(signals > 0, "{name}: no signal was compared");
    }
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
        let claims = first_claims(name);
        let effective = expected[name]["effective_signals"].as_object().unwrap();
        let mut checked = 0;
        for object in workspace.iter().filter(|o| o.object_type == "objective") {
            let Some(list) = effective.get(&object.uuid.to_ascii_lowercase()) else {
                continue;
            };
            let defined = defined_in(object);
            // What the file owns: the effective signals it defines, and no
            // object or earlier definition has first.
            let want: BTreeSet<String> = list
                .as_array()
                .unwrap()
                .iter()
                .map(|uuid| uuid.as_str().unwrap().to_owned())
                .filter(|uuid| defined.contains(uuid))
                .filter(|uuid| {
                    claims
                        .get(uuid)
                        .is_some_and(|(path, position)| *path == object.path && position.is_some())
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
