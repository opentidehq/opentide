//! The fixtures of `specs/objects/objective-1.1.md` and `rfcs/0011-signal-reuse.md`
//! (opentidehq/specifications, PR #180, merged as c85aff6), vendored verbatim under
//! `tests/fixtures/specifications/objective/`, validated one file at a time: each valid one
//! raises nothing, each invalid one raises the code its name says, at the path it says, and
//! nothing else. A binding's resolution against the other objectives (`invalid_ref`,
//! `self_signal`, ...) is not this check's: `objective-reuses-signal.yaml` is held to its shape
//! alone.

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

/// The errors of `text` but the vocabulary and reference findings every fixture earns: they write
/// `composition.strategy: synergetic` and `methodology: analytics`, which the bundled
/// vocabularies do not hold, and threats and signals that no workspace here defines. Those are
/// the vocabulary and reference checks', not the shape's;
/// [`the_fixtures_vocabulary_values_are_not_in_the_bundled_vocabularies`] holds the difference.
fn shape_errors(text: &str) -> Vec<Diagnostic> {
    errors(text)
        .into_iter()
        .filter(|issue| !matches!(issue.code.as_str(), "vocab_unknown" | "invalid_ref"))
        .collect()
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
fn the_fixtures_vocabulary_values_are_not_in_the_bundled_vocabularies() {
    let issues = errors(&fixture("valid/objective-1.1.yaml"));
    let vocab: Vec<Vec<&str>> = issues
        .iter()
        .filter(|issue| issue.code == "vocab_unknown")
        .map(|issue| issue.field_path.iter().map(String::as_str).collect())
        .collect();
    assert!(
        vocab.contains(&vec!["objective", "composition", "strategy"]),
        "{vocab:?}"
    );
    assert_eq!(
        issues
            .iter()
            .filter(|issue| issue.code != "vocab_unknown")
            .count(),
        1
    );
}

#[test]
fn the_valid_fixtures_have_no_error() {
    for name in ["valid/objective-1.0.yaml", "valid/objective-1.1.yaml"] {
        let issues = shape_errors(&fixture(name));
        assert_eq!(found(&issues), Vec::<(&str, Vec<&str>)>::new(), "{name}");
    }
}

#[test]
fn the_binding_fixture_is_valid_in_shape() {
    // Its threat is in no workspace here, and its `reuse` names a signal of the other fixture:
    // the references are the cross-object checks'.
    let issues = shape_errors(&fixture("cross-object/objective-reuses-signal.yaml"));
    assert_eq!(found(&issues), Vec::<(&str, Vec<&str>)>::new());
}

#[test]
fn a_binding_on_objective_1_0_is_binding_requires_1_1_at_its_reuse() {
    let issues = shape_errors(&fixture("invalid/objective-1.0-signal-binding.yaml"));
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
    assert_eq!(issue.yaml_line, Some(18));
    assert_eq!(issue.line, Some(19));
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
    let issues = shape_errors(&fixture("invalid/objective-signal-entry-mixed.yaml"));
    assert_eq!(
        found(&issues),
        [("signal_entry_mixed", vec!["objective", "signals", "0"])]
    );
    assert!(issues[0].message.ends_with("combined with `name`"));
}

#[test]
fn a_reuse_that_is_not_a_uuid_v4_is_invalid_uuid_at_its_value() {
    let issues = shape_errors(&fixture("invalid/objective-signal-bad-uuid.yaml"));
    assert_eq!(
        found(&issues),
        [("invalid_uuid", vec!["objective", "signals", "0", "reuse"])]
    );
    assert_eq!(
        issues[0].message,
        "UUID \"not-a-uuid\" is not a valid UUIDv4"
    );
}

#[test]
fn a_root_composition_is_an_unknown_key() {
    let issues = shape_errors(&fixture("invalid/objective-root-composition.yaml"));
    assert_eq!(found(&issues), [("schema_validation", vec!["composition"])]);
}

#[test]
fn an_unknown_key_on_a_binding_is_the_models_unknown_key_only() {
    let issues = shape_errors(&fixture("invalid/objective-signal-unknown-key.yaml"));
    let found = found(&issues);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, "schema_validation");
    assert_eq!(&found[0].1[..3], ["objective", "signals", "0"]);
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
