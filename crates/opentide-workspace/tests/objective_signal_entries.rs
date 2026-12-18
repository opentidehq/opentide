//! The shape of an `objective.signals` entry (`objective::1.1`, opentide#587): a definition or
//! a binding, never both, and a binding only on `objective::1.1`. One finding per offending
//! entry, never the cascade of missing and unknown keys the entry also makes.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_workspace::validate::{Check, Options, Validation};
use opentide_workspace::{FileSystem, MemoryFs, RootOptions, Workspace};

const A: &str = "00000000-0000-4000-8000-0000000000a1";
const B: &str = "00000000-0000-4000-8000-0000000000b2";
const DEFINED: &str = "00000000-0000-4000-8000-0000000000d4";

fn objective(schema: &str, signals: &str) -> String {
    format!(
        "name: Objective\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: {schema}\n  \
         version: 1\n  created: '2026-01-01'\n  modified: '2026-01-02'\n  tlp: clear\n\
         objective:\n  priority: High\n  type: Threat\n  description: obj\n  composition:\n    \
         strategy: Combined\n    description: compose\n  signals:{signals}\n"
    )
}

fn definition(uuid: &str) -> String {
    format!(
        "\n    - name: Defined\n      uuid: {uuid}\n      description: sig\n      severity: Medium\n      \
         methodology: Artifacts\n      entities: [Host::Process]\n      data:\n        \
         availability: Complete\n        requirements: logs"
    )
}

fn validate(text: &str) -> Validation {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations");
    fs.create_dir("/ws/objects/objectives");
    fs.write("/ws/objects/objectives/o.yaml", text);
    Workspace::open(
        Arc::clone(&fs) as Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .expect("the workspace opens")
    .validate(&Options::default())
}

/// `(code, field_path)` of each error, in the order the report sorts them, but for a binding that
/// names no signal of the workspace (`invalid_ref` at `reuse`): these entries' UUIDs name
/// nothing, and what a binding resolves to is `signal_bindings.rs`'s.
fn errors(text: &str) -> Vec<(String, String)> {
    validate(text)
        .report
        .issues
        .iter()
        .filter(|issue| {
            !(issue.code == "invalid_ref"
                && issue.field_path.last().is_some_and(|key| key == "reuse"))
        })
        .map(|issue| (issue.code.clone(), issue.field_path.join(".")))
        .collect()
}

fn pair(code: &str, path: &str) -> (String, String) {
    (code.to_owned(), path.to_owned())
}

#[test]
fn definitions_alone_are_valid_on_both_revisions() {
    for schema in ["objective::1.0", "objective::1.1"] {
        assert_eq!(
            errors(&objective(schema, &definition(DEFINED))),
            [],
            "{schema}"
        );
    }
}

#[test]
fn a_binding_alone_is_valid_on_1_1() {
    assert_eq!(
        errors(&objective("objective::1.1", &format!("\n    - reuse: {A}"))),
        []
    );
}

#[test]
fn bindings_and_definitions_interleave_on_1_1() {
    let signals = format!(
        "\n    - reuse: {A}{}\n    - reuse: {B}",
        definition(DEFINED)
    );
    assert_eq!(errors(&objective("objective::1.1", &signals)), []);
}

#[test]
fn an_uppercase_reuse_is_a_uuid_v4() {
    let signals = format!("\n    - reuse: {}", A.to_uppercase());
    assert_eq!(errors(&objective("objective::1.1", &signals)), []);
}

#[test]
fn a_definition_beside_a_binding_keeps_its_own_findings_on_1_1() {
    let signals = format!("\n    - reuse: {A}\n    - name: only a name\n    - reuse: {B}");
    let found = errors(&objective("objective::1.1", &signals));
    let paths: Vec<&str> = found.iter().map(|(_, path)| path.as_str()).collect();
    assert_eq!(found.len(), 6, "{found:?}");
    assert!(
        found.iter().all(|(code, _)| code == "schema_validation"),
        "{found:?}"
    );
    for field in [
        "uuid",
        "description",
        "severity",
        "data",
        "methodology",
        "entities",
    ] {
        assert!(
            paths.contains(&format!("objective.signals.1.{field}").as_str()),
            "{field}: {paths:?}"
        );
    }
}

#[test]
fn a_binding_on_1_0_is_one_finding_at_its_reuse_and_no_cascade() {
    let signals = format!("\n    - reuse: {A}");
    assert_eq!(
        errors(&objective("objective::1.0", &signals)),
        [pair("binding_requires_1_1", "objective.signals.0.reuse")]
    );
}

#[test]
fn each_binding_on_1_0_is_its_own_finding_and_the_definitions_between_are_read() {
    let signals = format!(
        "\n    - reuse: {A}{}\n    - reuse: {B}\n    - name: only a name",
        definition(DEFINED)
    );
    let found = errors(&objective("objective::1.0", &signals));
    let (bindings, rest): (Vec<_>, Vec<_>) = found
        .iter()
        .partition(|(code, _)| code == "binding_requires_1_1");
    let paths: Vec<&str> = bindings.iter().map(|(_, path)| path.as_str()).collect();
    assert_eq!(
        paths,
        ["objective.signals.0.reuse", "objective.signals.2.reuse"]
    );
    // The definition at 3 is still read as the old model reads it.
    assert_eq!(rest.len(), 6, "{found:?}");
    assert!(
        rest.iter()
            .all(|(code, path)| code == "schema_validation"
                && path.starts_with("objective.signals.3.")),
        "{found:?}"
    );
}

#[test]
fn a_binding_on_1_0_with_definition_fields_is_still_one_finding() {
    let signals = format!("\n    - reuse: {A}\n      name: n\n      severity: High");
    assert_eq!(
        errors(&objective("objective::1.0", &signals)),
        [pair("binding_requires_1_1", "objective.signals.0.reuse")]
    );
}

#[test]
fn a_bad_reuse_on_1_0_is_binding_requires_1_1_only() {
    assert_eq!(
        errors(&objective("objective::1.0", "\n    - reuse: not-a-uuid")),
        [pair("binding_requires_1_1", "objective.signals.0.reuse")]
    );
}

#[test]
fn a_binding_beside_each_definition_field_is_signal_entry_mixed_and_nothing_else() {
    for field in [
        "name",
        "uuid",
        "description",
        "severity",
        "methodology",
        "entities",
        "data",
        "effort",
        "detectors",
        "examples",
        "parent",
    ] {
        let signals = format!(
            "{}\n    - reuse: {A}\n      {field}: x",
            definition(DEFINED)
        );
        assert_eq!(
            errors(&objective("objective::1.1", &signals)),
            [pair("signal_entry_mixed", "objective.signals.1")],
            "{field}"
        );
    }
}

#[test]
fn a_reuse_that_is_not_a_uuid_v4_is_invalid_uuid_at_each_entry() {
    for bad in [
        "not-a-uuid",
        "'00000000-0000-1000-8000-0000000000a1'",
        "'00000000-0000-4000-8000-0000000000a'",
        "''",
    ] {
        let signals = format!("{}\n    - reuse: {bad}", definition(DEFINED));
        assert_eq!(
            errors(&objective("objective::1.1", &signals)),
            [pair("invalid_uuid", "objective.signals.1.reuse")],
            "{bad}"
        );
    }
    let signals = format!("\n    - reuse: nope\n    - reuse: {A}\n    - reuse: '1234'");
    assert_eq!(
        errors(&objective("objective::1.1", &signals)),
        [
            pair("invalid_uuid", "objective.signals.0.reuse"),
            pair("invalid_uuid", "objective.signals.2.reuse"),
        ]
    );
}

#[test]
fn a_reuse_that_is_not_a_string_is_a_type_error_at_its_value() {
    assert_eq!(
        errors(&objective("objective::1.1", "\n    - reuse: [a]")),
        [pair("schema_validation", "objective.signals.0.reuse")]
    );
}

#[test]
fn an_empty_signals_list_reports_what_it_reported_before() {
    // 1.1 reads an empty list as 1.0 does: the entry count is not this check's.
    assert_eq!(
        errors(&objective("objective::1.1", " []")),
        errors(&objective("objective::1.0", " []"))
    );
}

#[test]
fn a_definition_on_1_1_is_checked_against_the_vocabularies() {
    let bad = definition(DEFINED).replace("severity: Medium", "severity: Medum");
    let signals = format!("\n    - reuse: {A}{bad}");
    assert_eq!(
        errors(&objective("objective::1.1", &signals)),
        [pair("vocab_unknown", "objective.signals.1.severity")]
    );
    let old = bad;
    assert_eq!(
        errors(&objective("objective::1.0", &old)),
        [pair("vocab_unknown", "objective.signals.0.severity")]
    );
}

#[test]
fn the_new_codes_fail_the_schema_check_and_a_bad_reuse_the_uuid_check() {
    let mixed = validate(&objective(
        "objective::1.1",
        &format!("\n    - reuse: {A}\n      name: n"),
    ));
    let status = |validation: &Validation, check: Check| {
        validation
            .checks
            .iter()
            .find(|(c, _)| *c == check)
            .map(|(_, s)| *s)
    };
    assert_eq!(status(&mixed, Check::Schema), Some("failed"));
    assert_eq!(status(&mixed, Check::UuidFormat), Some("passed"));
    let old = validate(&objective("objective::1.0", &format!("\n    - reuse: {A}")));
    assert_eq!(status(&old, Check::Schema), Some("failed"));
    let bad = validate(&objective("objective::1.1", "\n    - reuse: nope"));
    assert_eq!(status(&bad, Check::UuidFormat), Some("failed"));
}

#[test]
fn a_mixed_entry_with_a_bad_reuse_is_signal_entry_mixed_only() {
    // objective-1.1.md: a binding gets the first code that applies; `invalid_uuid` is not reported
    // on the `reuse` of an entry with an earlier code.
    let signals = format!(
        "{}\n    - reuse: not-a-uuid\n      name: n",
        definition(DEFINED)
    );
    assert_eq!(
        errors(&objective("objective::1.1", &signals)),
        [pair("signal_entry_mixed", "objective.signals.1")]
    );
}

#[test]
fn an_entry_with_neither_reuse_nor_a_definition_field_is_signal_entry_mixed() {
    assert_eq!(
        errors(&objective(
            "objective::1.1",
            &format!("{}\n    - {{}}", definition(DEFINED))
        )),
        [pair("signal_entry_mixed", "objective.signals.1")]
    );
}

#[test]
fn when_every_entry_fails_only_the_entries_codes_are_reported() {
    // validation.md, "Signal bindings": a failing binding still counts toward the minimum of one
    // signal, so the list is not also "empty".
    let signals = format!("\n    - reuse: nope\n    - reuse: {A}\n      name: n\n    - {{}}");
    assert_eq!(
        errors(&objective("objective::1.1", &signals)),
        [
            pair("invalid_uuid", "objective.signals.0.reuse"),
            pair("signal_entry_mixed", "objective.signals.1"),
            pair("signal_entry_mixed", "objective.signals.2"),
        ]
    );
}

#[test]
fn a_definition_uuid_must_be_a_uuid_v4_on_1_1_only() {
    let v1 = "00000000-0000-1000-8000-0000000000d4";
    assert_eq!(
        errors(&objective("objective::1.1", &definition(v1))),
        [pair("invalid_uuid", "objective.signals.0.uuid")]
    );
    // `objective::1.0` does not check a definition's `uuid`.
    assert_eq!(errors(&objective("objective::1.0", &definition(v1))), []);
    // The case of a v4 is not its validity.
    let upper = DEFINED.to_uppercase();
    assert_eq!(
        errors(&objective("objective::1.1", &definition(&upper))),
        []
    );
}

#[test]
fn a_definitions_uuid_finding_is_independent_of_its_other_findings() {
    let bad = definition("not-a-uuid").replace("severity: Medium", "severity: Medum");
    assert_eq!(
        errors(&objective("objective::1.1", &bad)),
        [
            pair("invalid_uuid", "objective.signals.0.uuid"),
            pair("vocab_unknown", "objective.signals.0.severity"),
        ]
    );
}
