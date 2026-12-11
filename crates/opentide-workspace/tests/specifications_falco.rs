//! The falco definition fixtures of the opentide specifications
//! (`crates/testdata/conformance/specifications-falco`, `falco::1.0`):
//! each valid one validates without an error, and each invalid one gives
//! exactly the codes its header names, as `opentide validate` reports them.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every fixture and workspace resolves"
)]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::validate::Options;
use opentide_workspace::{FileSystem, MemoryFs, RootOptions, Workspace};

const FIXTURES: &str = "../testdata/conformance/specifications-falco";

fn fixtures() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
    let mut found: Vec<(String, String)> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "yaml"))
        .map(|path| {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read_to_string(&path).unwrap())
        })
        .collect();
    found.sort();
    found
}

/// The codes a fixture's header names (`# Expected constraint codes: a, b.`).
fn expected(text: &str) -> BTreeSet<String> {
    text.lines()
        .find_map(|line| line.strip_prefix("# Expected constraint codes:"))
        .map(|codes| {
            codes
                .trim()
                .trim_end_matches('.')
                .split(',')
                .map(|code| code.trim().to_owned())
                .collect()
        })
        .unwrap_or_default()
}

/// The error codes `validate` reports on one definition, alone in a
/// workspace, with the field path of each.
fn validated(name: &str, text: &str) -> Vec<(String, String)> {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations");
    fs.create_dir("/ws/objects/falco-definitions");
    fs.write(format!("/ws/objects/falco-definitions/{name}"), text);
    let workspace = Workspace::open(
        Arc::clone(&fs) as Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let validation = workspace.validate(&Options::default());
    validation
        .report
        .issues
        .iter()
        .map(|issue| {
            assert_eq!(
                issue.file_path.as_deref().and_then(Path::file_name),
                Some(std::ffi::OsStr::new(name)),
                "{issue:?}"
            );
            (issue.code.clone(), issue.field_path.join("."))
        })
        .collect()
}

#[test]
fn each_spec_fixture_gives_exactly_its_codes() {
    let fixtures = fixtures();
    assert_eq!(fixtures.len(), 8, "the spec's eight falco fixtures");
    for (name, text) in fixtures {
        let found = validated(&name, &text);
        let codes: BTreeSet<String> = found.iter().map(|(code, _)| code.clone()).collect();
        assert_eq!(codes, expected(&text), "{name}: {found:?}");
    }
}

#[test]
fn the_platform_fixtures_are_at_the_key_they_add() {
    let fixtures = fixtures();
    let at = |name: &str| {
        let (_, text) = fixtures.iter().find(|(n, _)| n == name).unwrap();
        validated(name, text)
    };
    assert_eq!(
        at("falco-platform-key.yaml"),
        [(
            "falco_definition_platform".to_owned(),
            "configurations.sysdig.policies".to_owned()
        )]
    );
    assert_eq!(
        at("falco-platform-other.yaml"),
        [(
            "falco_definition_platform".to_owned(),
            "configurations.elastic".to_owned()
        )]
    );
}
