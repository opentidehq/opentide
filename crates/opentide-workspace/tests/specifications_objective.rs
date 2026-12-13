//! The fixtures of `specs/objects/objective-1.1.md` and `rfcs/0011-signal-reuse.md`
//! (opentidehq/specifications, e91f62d), vendored under
//! `tests/fixtures/specifications/objective/`, validated one file at a time: each valid one
//! raises nothing about its signals, each invalid one raises the code its name says, at the
//! path it says. A binding's resolution against the other objectives (`unresolved_signal`, ...)
//! is not this check's: `objective-reuses-signal.yaml` is held to its shape alone.
//!
//! The fixtures write the objective's `composition` at the root as well as under `objective:`.
//! The models read it under `objective:` only (a root `composition` is an unknown key since
//! 0.21), so each test removes the root copy first, and
//! [`the_root_composition_the_fixtures_write_is_an_unknown_key`] holds that difference.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::validate::Options;
use opentide_workspace::{Diagnostic, FileSystem, MemoryFs, RootOptions, Workspace};

fn fixture(path: &str) -> String {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/specifications/objective")
        .join(path);
    std::fs::read_to_string(&file).unwrap_or_else(|error| panic!("{}: {error}", file.display()))
}

/// The fixture without its root `composition:` block (the key and the lines indented under it).
fn without_root_composition(text: &str) -> String {
    let mut out = String::new();
    let mut skipping = false;
    for line in text.split_inclusive('\n') {
        if line.starts_with("composition:") {
            skipping = true;
            continue;
        }
        if skipping && (line.starts_with(' ') || line.trim().is_empty()) {
            continue;
        }
        skipping = false;
        out.push_str(line);
    }
    out
}

/// The errors `opentide validate` finds in `text`, the one object of a workspace.
fn errors(text: &str) -> Vec<Diagnostic> {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations");
    fs.create_dir("/ws/objects/objectives");
    fs.write("/ws/objects/objectives/fixture.yaml", text);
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
    .expect("the workspace opens");
    workspace.validate(&Options::default()).report.issues
}

fn found(issues: &[Diagnostic]) -> Vec<(&str, Vec<&str>)> {
    issues
        .iter()
        .map(|issue| {
            (
                issue.code.as_str(),
                issue.field_path.iter().map(String::as_str).collect(),
            )
        })
        .collect()
}

#[test]
fn the_valid_fixtures_have_no_error() {
    for name in ["valid/objective-1.0.yaml", "valid/objective-1.1.yaml"] {
        let issues = errors(&without_root_composition(&fixture(name)));
        assert_eq!(found(&issues), Vec::<(&str, Vec<&str>)>::new(), "{name}");
    }
}

#[test]
fn the_root_composition_the_fixtures_write_is_an_unknown_key() {
    for name in ["valid/objective-1.0.yaml", "valid/objective-1.1.yaml"] {
        let issues = errors(&fixture(name));
        assert_eq!(
            found(&issues),
            [("schema_validation", vec!["composition"])],
            "{name}"
        );
    }
}

#[test]
fn the_binding_fixture_is_valid_in_shape() {
    // Its threat is in no workspace here, and its `reuse` names a signal of the other fixture:
    // the references are the cross-object checks'.
    let issues = errors(&without_root_composition(&fixture(
        "cross-object/objective-reuses-signal.yaml",
    )));
    assert_eq!(
        found(&issues),
        [("invalid_ref", vec!["objective", "threats", "0"])]
    );
}

#[test]
fn a_binding_on_objective_1_0_is_binding_requires_1_1_at_its_reuse() {
    let issues = errors(&without_root_composition(&fixture(
        "invalid/objective-1.0-signal-binding.yaml",
    )));
    assert_eq!(
        found(&issues),
        [(
            "binding_requires_1_1",
            vec!["objective", "signals", "0", "reuse"]
        )]
    );
    let issue = &issues[0];
    assert_eq!(issue.object_type, "objective");
    assert_eq!(issue.object_uuid, "00000000-0000-4000-8002-000000000023");
    assert_eq!(
        issue.message,
        "`reuse` binds a signal another objective defines, which only `objective::1.1` allows; \
         this objective is `objective::1.0`"
    );
    // The line of `reuse`, from 0, and 1-based in the frame.
    assert_eq!(issue.yaml_line, Some(14));
    assert_eq!(issue.line, Some(15));
    assert_eq!(
        issue.help.as_deref(),
        Some(
            "set metadata.schema to objective::1.1, which takes bindings, or write the signal \
             out as a definition"
        )
    );
}

#[test]
fn a_binding_beside_a_definition_field_is_signal_entry_mixed_at_the_entry() {
    let issues = errors(&without_root_composition(&fixture(
        "invalid/objective-signal-entry-mixed.yaml",
    )));
    assert_eq!(
        found(&issues),
        [("signal_entry_mixed", vec!["objective", "signals", "0"])]
    );
    assert!(issues[0].message.ends_with("combined with `name`"));
}

#[test]
fn a_reuse_that_is_not_a_uuid_v4_is_invalid_uuid_at_its_value() {
    let issues = errors(&without_root_composition(&fixture(
        "invalid/objective-signal-bad-uuid.yaml",
    )));
    assert_eq!(
        found(&issues),
        [("invalid_uuid", vec!["objective", "signals", "0", "reuse"])]
    );
    assert_eq!(issues[0].message, "UUID \"not-a-uuid\" is not a valid UUIDv4");
}

#[test]
fn each_invalid_fixture_also_carries_the_root_composition() {
    for (name, code) in [
        ("invalid/objective-1.0-signal-binding.yaml", "binding_requires_1_1"),
        ("invalid/objective-signal-entry-mixed.yaml", "signal_entry_mixed"),
        ("invalid/objective-signal-bad-uuid.yaml", "invalid_uuid"),
    ] {
        let issues = errors(&fixture(name));
        let codes: Vec<&str> = issues.iter().map(|issue| issue.code.as_str()).collect();
        assert_eq!(codes.len(), 2, "{name}: {codes:?}");
        assert!(codes.contains(&code), "{name}: {codes:?}");
        assert!(codes.contains(&"schema_validation"), "{name}: {codes:?}");
    }
}

#[test]
fn the_rule_fixture_covers_the_signal_the_valid_objective_defines() {
    let rule = fixture("cross-object/rule-references-signal.yaml");
    let objective = fixture("valid/objective-1.0.yaml");
    let signal = rule
        .lines()
        .find_map(|line| line.strip_prefix("detection_model: "))
        .expect("the rule's detection_model");
    assert_eq!(signal, "00000000-0000-4000-8099-000000000001");
    assert!(objective.contains(&format!("uuid: {signal}")));
}
