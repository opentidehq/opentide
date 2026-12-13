//! The `opentide-relation` values of every object of the signal-reuse conformance workspaces
//! (RFC 0011, opentidehq/specifications 3bcee5f, vendored under
//! `tests/fixtures/specifications/signal-reuse/`), against `expected.json`'s `misp_relations`: an
//! objective's threats and the owners of the signals it binds, never itself, lower case,
//! ascending; a rule's `detection_model`, lower case.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]
#![expect(clippy::indexing_slicing, reason = "a test: a panic fails it")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_connectors::share::document::catalogue;
use opentide_connectors::share::event::build;
use opentide_workspace::{Options, OsFs, RootOptions, Workspace};
use serde_json::Value;

fn directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/specifications/signal-reuse")
}

/// One workspace of the fixture, copied to disk (sharing reads each object's file).
fn open(name: &str) -> (tempfile::TempDir, Workspace) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let ws = std::fs::canonicalize(dir.path())
        .expect("it exists")
        .join("ws");
    std::fs::create_dir_all(ws.join(".opentide/configurations")).expect("creates");
    for family in ["threats", "objectives", "rules"] {
        let target = ws.join("objects").join(family);
        std::fs::create_dir_all(&target).expect("creates");
        for entry in std::fs::read_dir(directory().join(name).join(family)).expect("a folder") {
            let path = entry.expect("an entry").path();
            std::fs::copy(&path, target.join(path.file_name().expect("a name"))).expect("copies");
        }
    }
    let workspace = Workspace::open(
        Arc::new(OsFs),
        Options {
            roots: RootOptions {
                repo: Some(ws.clone()),
                repo_root_env: Some(ws.clone()),
                tide_workspace_env: Some(ws.clone()),
                cwd: ws,
                ..RootOptions::default()
            },
        },
    )
    .expect("the workspace opens");
    (dir, workspace)
}

#[test]
fn every_objects_relations_are_the_specs_in_both_workspaces() {
    let text = std::fs::read_to_string(directory().join("expected.json")).expect("expected.json");
    let expected: Value = serde_json::from_str(&text).expect("it parses");
    for name in ["valid", "invalid"] {
        let (_dir, workspace) = open(name);
        let documents = catalogue(&workspace);
        let want = expected[name]["misp_relations"]
            .as_object()
            .expect("a mapping");
        let mut seen = 0;
        for document in &documents {
            let Some(uuid) = document.uuid() else {
                continue;
            };
            let Some(want) = want.get(&uuid.to_lowercase()) else {
                continue;
            };
            let built = build(document, &[]);
            assert_eq!(built.reason, None, "{name} {uuid}");
            let want: Vec<&str> = want
                .as_array()
                .expect("a list")
                .iter()
                .map(|item| item.as_str().expect("a string"))
                .collect();
            assert_eq!(built.relations, want, "{name} {uuid}");
            seen += 1;
        }
        assert_eq!(seen, want.len(), "{name}: every listed object was built");
    }
}
