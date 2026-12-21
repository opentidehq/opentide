//! The signal library and the binding codes of `objective::1.1` (RFC 0011, opentide#587):
//! the two workspaces of `specifications`' `fixtures/cross-object/signal-reuse/` (vendored under
//! `tests/fixtures/specifications/signal-reuse/`) held to its `expected.json`, then each rule of
//! the RFC on a workspace of its own: a dangling binding, a self binding, a signal listed twice,
//! two definitions with one UUID, TLP laundering, mutual bindings, a narrow run, the order of the
//! codes and what `--check` leaves out.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::diagnostic::ContextValue;
use opentide_workspace::validate::{Check, Options, Selection, Validation};
use opentide_workspace::{FileSystem, MemoryFs, RootOptions, Workspace, effective_signals};

/// The codes of the RFC's table: the fixtures' other findings (vocabularies their hand-written
/// values are not in) are not this test's.
const CODES: [&str; 8] = [
    "binding_requires_1_1",
    "signal_entry_mixed",
    "invalid_uuid",
    "invalid_ref",
    "self_signal",
    "duplicate_signal",
    "signal_tlp",
    "duplicate_id",
];

fn open(fs: &Arc<MemoryFs>) -> Workspace {
    Workspace::open(
        Arc::clone(fs) as Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .expect("the workspace opens")
}

fn empty() -> Arc<MemoryFs> {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations");
    for folder in ["threats", "objectives", "rules"] {
        fs.create_dir(format!("/ws/objects/{folder}"));
    }
    fs
}

/// `objective.signals[0].reuse`, as the spec writes a path.
fn spec_path(path: &[String]) -> String {
    let mut out = String::new();
    for part in path {
        if part.bytes().all(|byte| byte.is_ascii_digit()) {
            out.push_str(&format!("[{part}]"));
        } else {
            if !out.is_empty() {
                out.push('.');
            }
            out.push_str(part);
        }
    }
    out
}

/// `(file name, spec path, code)` of each finding of the RFC's codes, sorted.
fn found(validation: &Validation) -> Vec<(String, String, String)> {
    let mut found: Vec<_> = validation
        .report
        .issues
        .iter()
        .filter(|issue| CODES.contains(&issue.code.as_str()))
        .map(|issue| {
            let file = issue.file_path.as_deref().unwrap_or(Path::new(""));
            (
                file.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned(),
                spec_path(&issue.field_path),
                issue.code.clone(),
            )
        })
        .collect();
    found.sort();
    found
}

fn codes(validation: &Validation) -> Vec<(String, String)> {
    validation
        .report
        .issues
        .iter()
        .filter(|issue| CODES.contains(&issue.code.as_str()))
        .map(|issue| (issue.code.clone(), spec_path(&issue.field_path)))
        .collect()
}

fn fixture_dir(which: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/specifications/signal-reuse")
        .join(which)
}

/// A fixture workspace in memory: `threats/`, `objectives/` and `rules/` under `objects/`.
fn fixture_workspace(which: &str) -> Arc<MemoryFs> {
    let fs = empty();
    for folder in ["threats", "objectives", "rules"] {
        let dir = fixture_dir(which).join(folder);
        for entry in std::fs::read_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
            let path = entry.expect("an entry").path();
            let name = path
                .file_name()
                .expect("a name")
                .to_string_lossy()
                .into_owned();
            fs.write(
                format!("/ws/objects/{folder}/{name}"),
                std::fs::read_to_string(&path).expect("a fixture"),
            );
        }
    }
    fs
}

fn expected() -> serde_json::Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/specifications/signal-reuse/expected.json");
    serde_json::from_str(&std::fs::read_to_string(path).expect("expected.json"))
        .expect("expected.json parses")
}

fn expected_diagnostics(which: &str) -> Vec<(String, String, String)> {
    let mut out: Vec<_> = expected()[which]["diagnostics"]
        .as_array()
        .expect("a list")
        .iter()
        .map(|d| {
            let text = |key: &str| d[key].as_str().expect("a string").to_owned();
            let file = text("file");
            (
                file.rsplit('/').next().unwrap_or_default().to_owned(),
                text("path"),
                text("code"),
            )
        })
        .collect();
    out.sort();
    out
}

/// Each objective's effective signals, as the workspace computes them, by UUID in lower case.
fn effective(ws: &Workspace) -> std::collections::BTreeMap<String, Vec<String>> {
    let index = ws.index();
    index
        .objects
        .get("objective")
        .into_iter()
        .flat_map(|objects| objects.values())
        .map(|object| {
            (
                object.uuid.to_lowercase(),
                effective_signals(object.root().expect("a root"), index),
            )
        })
        .collect()
}

fn expected_effective(which: &str) -> std::collections::BTreeMap<String, Vec<String>> {
    expected()[which]["effective_signals"]
        .as_object()
        .expect("a map")
        .iter()
        .map(|(uuid, list)| {
            (
                uuid.clone(),
                list.as_array()
                    .expect("a list")
                    .iter()
                    .map(|signal| signal.as_str().expect("a string").to_owned())
                    .collect(),
            )
        })
        .collect()
}

#[test]
fn the_valid_workspace_raises_none_of_the_codes_and_has_the_expected_effective_signals() {
    let ws = open(&fixture_workspace("valid"));
    let validation = ws.validate(&Options::default());
    assert_eq!(found(&validation), expected_diagnostics("valid"));
    assert!(found(&validation).is_empty());
    assert_eq!(effective(&ws), expected_effective("valid"));
    // The retired draft codes never appear.
    assert!(validation.report.issues.iter().all(|issue| {
        !matches!(
            issue.code.as_str(),
            "unresolved_signal" | "duplicate_signal_uuid"
        )
    }));
}

#[test]
fn the_invalid_workspace_raises_each_expected_code_at_its_path_and_no_other() {
    let ws = open(&fixture_workspace("invalid"));
    let validation = ws.validate(&Options::default());
    assert_eq!(found(&validation), expected_diagnostics("invalid"));
    assert_eq!(effective(&ws), expected_effective("invalid"));
}

#[test]
fn a_narrow_run_resolves_against_the_whole_workspace_and_reports_on_the_consumer() {
    let ws = open(&fixture_workspace("invalid"));
    for (file, expected_codes) in [
        (
            "objects/objectives/dangling.yaml",
            vec![
                "duplicate_signal",
                "invalid_ref",
                "invalid_ref",
                "invalid_ref",
                "invalid_ref",
            ],
        ),
        (
            "objects/objectives/too-open.yaml",
            vec!["duplicate_signal", "signal_tlp"],
        ),
        ("objects/objectives/uppercase.yaml", vec![]),
    ] {
        let selection = Selection {
            files: vec![file.to_owned()],
            ..Selection::default()
        };
        let validation = ws.validate(&Options {
            selection: Some(&selection),
            ..Options::default()
        });
        let mut got: Vec<String> = validation
            .report
            .issues
            .iter()
            .filter(|issue| CODES.contains(&issue.code.as_str()))
            .map(|issue| issue.code.clone())
            .collect();
        got.sort();
        assert_eq!(got, expected_codes, "{file}");
    }
    // By UUID, and by type: the objective alone, or the objectives.
    let selection = Selection {
        uuids: vec!["00000000-0000-4000-8002-000000000202".to_owned()],
        ..Selection::default()
    };
    let validation = ws.validate(&Options {
        selection: Some(&selection),
        ..Options::default()
    });
    assert_eq!(
        found(&validation),
        [
            ("too-open.yaml", "objective.signals[0].reuse", "signal_tlp"),
            (
                "too-open.yaml",
                "objective.signals[1].reuse",
                "duplicate_signal"
            ),
        ]
        .map(|(a, b, c)| (a.to_owned(), b.to_owned(), c.to_owned()))
    );
    // By type: no objective is checked, so no binding code is reported (a `duplicate_id` is
    // reported on each use after the first, in scope when either use is).
    let selection = Selection {
        types: vec!["rule".to_owned()],
        ..Selection::default()
    };
    let validation = ws.validate(&Options {
        selection: Some(&selection),
        ..Options::default()
    });
    let got = found(&validation);
    assert!(got.contains(&(
        "collision.yaml".to_owned(),
        "metadata.uuid".to_owned(),
        "duplicate_id".to_owned()
    )));
    assert!(
        got.iter().all(|(_, _, code)| code == "duplicate_id"),
        "{got:?}"
    );
}

const OWNER: &str = "00000000-0000-4000-8002-000000000001";
const CONSUMER: &str = "00000000-0000-4000-8002-000000000002";
const SIGNAL: &str = "00000000-0000-4000-8099-000000000001";
const OTHER: &str = "00000000-0000-4000-8099-000000000002";

fn definition(uuid: &str, name: &str) -> String {
    format!(
        "    - name: {name}\n      uuid: {uuid}\n      description: d\n      severity: Medium\n      \
         methodology: analytics\n      entities: [Host::Hostname]\n      data:\n        \
         availability: Complete\n        requirements: logs\n"
    )
}

fn binding(uuid: &str) -> String {
    format!("    - reuse: {uuid}\n")
}

fn objective(uuid: &str, schema: &str, tlp: &str, signals: &[String]) -> String {
    format!(
        "name: Objective {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: {schema}\n  version: 1\n  \
         created: '2026-01-01'\n  modified: '2026-01-02'\n  tlp: {tlp}\nobjective:\n  \
         priority: High\n  type: Threat\n  description: d\n  composition:\n    strategy: Combined\n    \
         description: c\n  signals:\n{}",
        signals.concat()
    )
}

fn rule(uuid: &str, model: &str) -> String {
    format!(
        "name: Rule {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  tlp: clear\n\
         description: d\nstatus: STAGING\nseverity: High\ndetection_model: {model}\n\
         configurations:\n  sentinel:\n    enabled: true\n    name: R\n    query: SecurityEvent | take 1\n    \
         scheduling:\n      frequency: PT1H\n      lookback: PT2H\n    alert:\n      title: R\n"
    )
}

/// The finding with `code`: there is one.
fn issue<'v>(validation: &'v Validation, code: &str) -> &'v opentide_workspace::Diagnostic {
    let mut found = validation
        .report
        .issues
        .iter()
        .filter(|issue| issue.code == code);
    let first = found.next().unwrap_or_else(|| panic!("no {code}"));
    assert!(found.next().is_none(), "two {code}");
    first
}

fn run(fs: &Arc<MemoryFs>) -> Validation {
    open(fs).validate(&Options::default())
}

fn owner_and(consumer: &[String]) -> Arc<MemoryFs> {
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "green",
            &[definition(SIGNAL, "Alpha")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(CONSUMER, "objective::1.1", "green", consumer),
    );
    fs
}

#[test]
fn a_binding_to_a_definition_of_another_objective_is_valid_and_counts() {
    let fs = owner_and(&[binding(SIGNAL)]);
    let validation = run(&fs);
    assert_eq!(codes(&validation), []);
    let ws = open(&fs);
    let consumer = ws.index().get("objective", CONSUMER).expect("the consumer");
    assert_eq!(
        effective_signals(consumer.root().expect("a root"), ws.index()),
        [SIGNAL]
    );
}

#[test]
fn a_dangling_binding_is_invalid_ref_and_does_not_count_toward_the_minimum() {
    let fs = owner_and(&[binding(OTHER)]);
    let validation = run(&fs);
    // Only the binding's code: the one-signal minimum counts the entry, and nothing else is said.
    assert_eq!(
        codes(&validation),
        [(
            "invalid_ref".to_owned(),
            "objective.signals[0].reuse".to_owned()
        )]
    );
    let issue = issue(&validation, "invalid_ref");
    assert_eq!(
        issue.context.get("family").and_then(|v| v.as_str()),
        Some("signal")
    );
    assert_eq!(
        issue.context.get("value").and_then(|v| v.as_str()),
        Some(OTHER)
    );
    let ws = open(&fs);
    let consumer = ws.index().get("objective", CONSUMER).expect("the consumer");
    assert!(effective_signals(consumer.root().expect("a root"), ws.index()).is_empty());
}

#[test]
fn a_binding_to_an_objectives_own_uuid_is_invalid_ref() {
    // The target is an objective's UUID: an object, and no signal.
    let fs = owner_and(&[binding(OWNER)]);
    assert_eq!(
        codes(&run(&fs)),
        [(
            "invalid_ref".to_owned(),
            "objective.signals[0].reuse".to_owned()
        )]
    );
}

#[test]
fn a_binding_of_a_signal_the_objective_defines_is_self_signal() {
    let fs = owner_and(&[definition(OTHER, "Own"), binding(OTHER)]);
    let validation = run(&fs);
    assert_eq!(
        codes(&validation),
        [(
            "self_signal".to_owned(),
            "objective.signals[1].reuse".to_owned()
        )]
    );
    let issue = issue(&validation, "self_signal");
    assert_eq!(
        issue.message,
        "Own is defined in this objective; list it once"
    );
    assert_eq!(
        issue.context.get("entry"),
        Some(&ContextValue::Number(0.into()))
    );
}

#[test]
fn a_signal_listed_twice_in_one_objective_is_duplicate_signal_on_the_second() {
    let fs = owner_and(&[
        binding(SIGNAL),
        definition(OTHER, "Own"),
        binding(&SIGNAL.to_uppercase()),
    ]);
    let validation = run(&fs);
    assert_eq!(
        codes(&validation),
        [(
            "duplicate_signal".to_owned(),
            "objective.signals[2].reuse".to_owned()
        )]
    );
    assert_eq!(
        issue(&validation, "duplicate_signal").message,
        "Alpha is already entry 0 of this objective"
    );
    // The signal counts once.
    let ws = open(&fs);
    let consumer = ws.index().get("objective", CONSUMER).expect("the consumer");
    assert_eq!(
        effective_signals(consumer.root().expect("a root"), ws.index()),
        [SIGNAL, OTHER]
    );
}

/// Each signal bound is remembered by its first binding: a second signal bound after the
/// first, then again, is duplicate_signal naming its own first entry.
#[test]
fn a_second_signal_listed_twice_is_duplicate_signal_on_its_own_repeat() {
    const THIRD: &str = "00000000-0000-4000-8099-000000000003";
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "green",
            &[definition(SIGNAL, "Alpha"), definition(THIRD, "Gamma")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(
            CONSUMER,
            "objective::1.1",
            "green",
            &[binding(SIGNAL), binding(THIRD), binding(THIRD)],
        ),
    );
    let validation = run(&fs);
    assert_eq!(
        codes(&validation),
        [(
            "duplicate_signal".to_owned(),
            "objective.signals[2].reuse".to_owned()
        )]
    );
    assert_eq!(
        issue(&validation, "duplicate_signal").message,
        "Gamma is already entry 1 of this objective"
    );
}

#[test]
fn two_definitions_with_one_uuid_are_duplicate_id_on_the_later_and_only_the_first_is_in_the_library()
 {
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "green",
            &[definition(SIGNAL, "Alpha")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(
            CONSUMER,
            "objective::1.1",
            "green",
            &[
                definition(&SIGNAL.to_uppercase(), "Again"),
                definition(OTHER, "Own"),
            ],
        ),
    );
    let validation = run(&fs);
    assert_eq!(
        codes(&validation),
        [(
            "duplicate_id".to_owned(),
            "objective.signals[0].uuid".to_owned()
        )]
    );
    let ws = open(&fs);
    let index = ws.index();
    assert_eq!(index.signal(SIGNAL).expect("in the library").owner, OWNER);
    let later = index
        .get("objective", CONSUMER)
        .expect("the second objective");
    // The later definition adds nothing to its objective.
    assert_eq!(
        effective_signals(later.root().expect("a root"), index),
        [OTHER]
    );
    let first = index.get("objective", OWNER).expect("the first objective");
    assert_eq!(
        effective_signals(first.root().expect("a root"), index),
        [SIGNAL]
    );
}

#[test]
fn a_definition_that_repeats_an_objectives_uuid_is_duplicate_id_and_no_signal() {
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "green",
            &[definition(OWNER, "Odd")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(CONSUMER, "objective::1.1", "green", &[binding(OWNER)]),
    );
    let validation = run(&fs);
    assert_eq!(
        codes(&validation),
        [
            (
                "duplicate_id".to_owned(),
                "objective.signals[0].uuid".to_owned()
            ),
            (
                "invalid_ref".to_owned(),
                "objective.signals[0].reuse".to_owned()
            ),
        ]
    );
    assert!(open(&fs).index().signals.is_empty());
}

#[test]
fn a_binding_may_not_widen_distribution_and_a_chain_of_objectives_does_not_launder_it() {
    // red owner, amber middle (bound to it: signal_tlp), clear last binding the owner's signal.
    let middle = "00000000-0000-4000-8002-000000000003";
    let last = "00000000-0000-4000-8002-000000000004";
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "red",
            &[definition(SIGNAL, "Alpha")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(middle, "objective::1.1", "amber", &[binding(SIGNAL)]),
    );
    fs.write(
        "/ws/objects/objectives/c.yaml",
        objective(last, "objective::1.1", "clear", &[binding(SIGNAL)]),
    );
    fs.write(
        "/ws/objects/objectives/d.yaml",
        objective(
            "00000000-0000-4000-8002-000000000005",
            "objective::1.1",
            "red",
            &[binding(SIGNAL)],
        ),
    );
    let validation = run(&fs);
    assert_eq!(
        found(&validation),
        [
            ("b.yaml", "objective.signals[0].reuse", "signal_tlp"),
            ("c.yaml", "objective.signals[0].reuse", "signal_tlp"),
        ]
        .map(|(a, b, c)| (a.to_owned(), b.to_owned(), c.to_owned()))
    );
    let issue = validation
        .report
        .issues
        .iter()
        .find(|issue| {
            issue.code == "signal_tlp"
                && issue
                    .file_path
                    .as_deref()
                    .is_some_and(|p| p.ends_with("b.yaml"))
        })
        .expect("b's signal_tlp");
    assert_eq!(
        issue.message,
        "this objective is `TLP:AMBER`; Objective 00000000-0000-4000-8002-000000000001 is `TLP:RED`: \
         a binding may not widen distribution"
    );
    assert_eq!(
        issue.context.get("tlp").and_then(|v| v.as_str()),
        Some("amber")
    );
    assert_eq!(
        issue.context.get("owner_tlp").and_then(|v| v.as_str()),
        Some("red")
    );
    assert_eq!(
        issue.context.get("owner").and_then(|v| v.as_str()),
        Some(OWNER)
    );
}

#[test]
fn a_tlp_outside_the_vocabulary_is_the_vocabularys_error_not_signal_tlp() {
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "purple",
            &[definition(SIGNAL, "Alpha")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(CONSUMER, "objective::1.1", "clear", &[binding(SIGNAL)]),
    );
    let validation = run(&fs);
    assert_eq!(codes(&validation), []);
    assert!(
        validation
            .report
            .issues
            .iter()
            .any(|issue| issue.code == "vocab_unknown")
    );
}

#[test]
fn mutual_bindings_are_valid_and_each_objective_includes_both_signals() {
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.1",
            "green",
            &[definition(SIGNAL, "Alpha"), binding(OTHER)],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(
            CONSUMER,
            "objective::1.1",
            "green",
            &[definition(OTHER, "Beta"), binding(SIGNAL)],
        ),
    );
    let validation = run(&fs);
    assert_eq!(codes(&validation), []);
    let ws = open(&fs);
    assert_eq!(
        effective(&ws),
        [
            (OWNER.to_owned(), vec![SIGNAL.to_owned(), OTHER.to_owned()]),
            (
                CONSUMER.to_owned(),
                vec![OTHER.to_owned(), SIGNAL.to_owned()]
            ),
        ]
        .into_iter()
        .collect()
    );
}

#[test]
fn a_definitions_parent_must_be_in_the_library_on_1_1_only() {
    let with_parent = |schema: &str| {
        let fs = empty();
        fs.write(
            "/ws/objects/objectives/a.yaml",
            objective(
                OWNER,
                "objective::1.0",
                "green",
                &[definition(SIGNAL, "Alpha")],
            ),
        );
        let child = format!(
            "{}      parent: {}\n",
            definition(OTHER, "Child"),
            "00000000-0000-4000-8099-000000000999"
        );
        let known = format!(
            "{}      parent: {SIGNAL}\n",
            definition("00000000-0000-4000-8099-000000000003", "Known")
        );
        fs.write(
            "/ws/objects/objectives/b.yaml",
            objective(CONSUMER, schema, "green", &[child, known]),
        );
        run(&fs)
    };
    assert_eq!(
        codes(&with_parent("objective::1.1")),
        [(
            "invalid_ref".to_owned(),
            "objective.signals[0].parent".to_owned()
        )]
    );
    // `objective::1.0` does not check `parent`.
    assert_eq!(codes(&with_parent("objective::1.0")), []);
}

#[test]
fn a_rule_whose_detection_model_is_a_signal_uuid_still_validates_in_any_case() {
    let fs = owner_and(&[binding(SIGNAL)]);
    fs.write(
        "/ws/objects/rules/r.yaml",
        rule("00000000-0000-4000-8003-000000000001", SIGNAL),
    );
    fs.write(
        "/ws/objects/rules/s.yaml",
        rule(
            "00000000-0000-4000-8003-000000000002",
            &SIGNAL.to_uppercase(),
        ),
    );
    let validation = run(&fs);
    assert!(
        validation
            .report
            .issues
            .iter()
            .all(|issue| issue.code != "invalid_ref"),
        "{:#?}",
        validation.report.issues
    );
    // A rule model that is no signal and no objective is still dangling.
    fs.write(
        "/ws/objects/rules/t.yaml",
        rule(
            "00000000-0000-4000-8003-000000000003",
            "00000000-0000-4000-8099-000000000777",
        ),
    );
    let validation = run(&fs);
    let dangling: Vec<_> = validation
        .report
        .issues
        .iter()
        .filter(|issue| issue.code == "invalid_ref")
        .map(|issue| issue.object_uuid.as_str())
        .collect();
    assert_eq!(dangling, ["00000000-0000-4000-8003-000000000003"]);
}

#[test]
fn the_codes_are_the_same_whichever_checks_run_and_an_entry_with_an_earlier_code_gets_no_later_one()
{
    // Entries: a bad UUID (invalid_uuid, from the model), a mixed one, another key beside
    // `reuse`: none gets `invalid_ref`, with every check or with `schema` alone.
    let fs = owner_and(&[
        binding("not-a-uuid"),
        format!("    - reuse: {OTHER}\n      name: Mixed\n"),
        format!("    - reuse: {OTHER}\n      extra: 1\n"),
        binding(OTHER),
    ]);
    let all = run(&fs);
    let schema_only = open(&fs).validate(&Options {
        check: Some(Check::Schema),
        ..Options::default()
    });
    for validation in [&all, &schema_only] {
        let refs: Vec<_> = validation
            .report
            .issues
            .iter()
            .filter(|issue| issue.code == "invalid_ref")
            .map(|issue| spec_path(&issue.field_path))
            .collect();
        assert_eq!(refs, ["objective.signals[3].reuse"]);
    }
    // The id-uniqueness check alone reports no binding code.
    let ids = open(&fs).validate(&Options {
        check: Some(Check::IdUniqueness),
        ..Options::default()
    });
    assert_eq!(codes(&ids), []);
}

#[test]
fn a_binding_on_objective_1_0_gets_binding_requires_1_1_and_no_resolution_codes() {
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(CONSUMER, "objective::1.0", "green", &[binding(OTHER)]),
    );
    assert_eq!(
        codes(&run(&fs)),
        [(
            "binding_requires_1_1".to_owned(),
            "objective.signals[0].reuse".to_owned()
        )]
    );
}

#[test]
fn the_library_is_the_first_occurrence_in_index_order_and_follows_an_edit() {
    // The threat comes first in index order, so its UUID is no signal: the definition is
    // duplicate_id and a binding of it is dangling.
    let fs = empty();
    let threat = format!(
        "name: T\ncriticality: High\nmetadata:\n  uuid: {}\n  schema: threat::1.0\n  version: 1\n  tlp: clear\nthreat:\n  severity: Significant incident\n  impact: [Data Breach]\n  leverage: [Elevation of privilege]\n  viability: Likely\n  terrain: t\n  surface: [OS::Windows::Desktop]\n  mitre_attack: [T1059]\n",
        SIGNAL.to_uppercase()
    );
    fs.write("/ws/objects/threats/t.yaml", threat);
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "green",
            &[definition(SIGNAL, "Alpha")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(CONSUMER, "objective::1.1", "green", &[binding(SIGNAL)]),
    );
    let validation = run(&fs);
    assert_eq!(
        found(&validation),
        [
            ("a.yaml", "objective.signals[0].uuid", "duplicate_id"),
            ("b.yaml", "objective.signals[0].reuse", "invalid_ref"),
        ]
        .map(|(a, b, c)| (a.to_owned(), b.to_owned(), c.to_owned()))
    );
    // Delete the threat and invalidate: the definition is the library's again.
    let mut ws = open(&fs);
    fs.remove("/ws/objects/threats/t.yaml");
    ws.invalidate(&[opentide_workspace::Change::deleted(
        "/ws/objects/threats/t.yaml",
    )])
    .expect("invalidates");
    assert_eq!(found(&ws.validate(&Options::default())), []);
    assert!(ws.index().signal(SIGNAL).is_some());
    let flags: BTreeSet<&str> = ws
        .index()
        .signals
        .values()
        .map(|s| s.owner.as_str())
        .collect();
    assert_eq!(flags, BTreeSet::from([OWNER]));
}

/// A threat file with `uuid`, for a UUID another object uses first.
fn threat_file(uuid: &str) -> String {
    format!(
        "name: T\ncriticality: High\nmetadata:\n  uuid: {uuid}\n  schema: threat::1.0\n  version: 1\n  tlp: clear\nthreat:\n  severity: Significant incident\n  impact: [Data Breach]\n  leverage: [Elevation of privilege]\n  viability: Likely\n  terrain: t\n  surface: [OS::Windows::Desktop]\n  mitre_attack: [T1059]\n"
    )
}

/// The root of the document read from `file` (a name under `objects/objectives/`).
fn root_of<'i>(
    index: &'i opentide_workspace::Index,
    file: &str,
) -> opentide_schema::tree::Node<'i> {
    index
        .sources
        .iter()
        .find(|source| source.path.ends_with(file))
        .and_then(|source| source.document.root_node())
        .unwrap_or_else(|| panic!("no source {file}"))
}

#[test]
fn the_library_and_duplicate_id_read_the_same_walk_when_two_files_share_an_objective() {
    // a.yaml and b.yaml are both objective OWNER: the later is `duplicate_id` on its
    // `metadata.uuid`, and neither definition is shadowed, so s1 (a.yaml) and s2 (b.yaml) are both
    // in the library, whichever file the index keeps for OWNER. c.yaml repeats s1: that is
    // `duplicate_id` and it is no library signal. d.yaml binds all three UUIDs' definitions.
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "red",
            &[definition(SIGNAL, "Alpha")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "clear",
            &[definition(OTHER, "Beta")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/c.yaml",
        objective(
            "00000000-0000-4000-8002-000000000003",
            "objective::1.1",
            "clear",
            &[definition(SIGNAL, "Again"), binding(OTHER)],
        ),
    );
    fs.write(
        "/ws/objects/objectives/d.yaml",
        objective(
            CONSUMER,
            "objective::1.1",
            "clear",
            &[binding(SIGNAL), binding(OTHER)],
        ),
    );
    let ws = open(&fs);
    let validation = ws.validate(&Options::default());
    let reported = found(&validation);
    // The library has every definition that `duplicate_id` does not name, and no other.
    let named: BTreeSet<(String, String)> = reported
        .iter()
        .filter(|(_, _, code)| code == "duplicate_id")
        .map(|(file, path, _)| (file.clone(), path.clone()))
        .collect();
    assert_eq!(
        named,
        BTreeSet::from([
            ("b.yaml".to_owned(), "metadata.uuid".to_owned()),
            ("c.yaml".to_owned(), "objective.signals[0].uuid".to_owned()),
        ])
    );
    let index = ws.index();
    let library: Vec<&str> = index.signals.keys().map(String::as_str).collect();
    assert_eq!(library, [SIGNAL, OTHER]);
    assert!(index.signal(SIGNAL).is_some() && index.signal(OTHER).is_some());
    // s1 is a.yaml's, the first use: bound by d.yaml, so it resolves (no `invalid_ref`) and it is
    // `signal_tlp`, because its owner is the red a.yaml and not the clear b.yaml the index keeps
    // for OWNER. s2 is b.yaml's: clear, so the same binding is valid.
    assert_eq!(
        reported
            .iter()
            .filter(|(_, _, code)| code != "duplicate_id")
            .cloned()
            .collect::<Vec<_>>(),
        [("d.yaml", "objective.signals[0].reuse", "signal_tlp")].map(|(a, b, c)| (
            a.to_owned(),
            b.to_owned(),
            c.to_owned()
        ))
    );
    let tlp = issue(&validation, "signal_tlp");
    assert_eq!(
        tlp.context.get("owner").and_then(ContextValue::as_str),
        Some(OWNER)
    );
    assert_eq!(
        tlp.context.get("owner_tlp").and_then(ContextValue::as_str),
        Some("red")
    );
    // What each document includes: its own library definitions, and what it binds.
    assert_eq!(effective_signals(root_of(index, "a.yaml"), index), [SIGNAL]);
    assert_eq!(effective_signals(root_of(index, "b.yaml"), index), [OTHER]);
    assert_eq!(effective_signals(root_of(index, "c.yaml"), index), [OTHER]);
    assert_eq!(
        effective_signals(root_of(index, "d.yaml"), index),
        [SIGNAL, OTHER]
    );
}

#[test]
fn an_object_claims_its_metadata_uuid_not_a_top_level_uuid() {
    // The reference reads `metadata.uuid`. A file with a top-level `uuid` too is indexed under
    // that one, but it is `metadata.uuid` that claims a UUID: a signal defined with the
    // top-level value is not shadowed, one with `metadata.uuid` is.
    let fs = empty();
    let mut text = objective(
        OWNER,
        "objective::1.0",
        "green",
        &[definition(SIGNAL, "Alpha"), definition(OTHER, "Beta")],
    );
    text.insert_str(0, &format!("uuid: {SIGNAL}\n"));
    // `OTHER` is this objective's `metadata.uuid`'s twin in the file below.
    fs.write("/ws/objects/objectives/a.yaml", text);
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(OTHER, "objective::1.0", "green", &[definition("x", "X")]),
    );
    let ws = open(&fs);
    let validation = ws.validate(&Options::default());
    // b.yaml's `metadata.uuid` is OTHER, which a.yaml's definition used first.
    assert!(
        found(&validation).contains(&(
            "b.yaml".to_owned(),
            "metadata.uuid".to_owned(),
            "duplicate_id".to_owned()
        )),
        "{:?}",
        found(&validation)
    );
    // The top-level `uuid` is not a claim: a.yaml's first definition is in the library.
    let index = ws.index();
    assert!(index.signal(SIGNAL).is_some());
    assert_eq!(index.signal(SIGNAL).expect("a signal").owner, OWNER);
    assert!(index.signal(OTHER).is_some());
}

#[test]
fn effective_signals_counts_a_binding_on_objective_1_1_only() {
    let owner = || {
        objective(
            OWNER,
            "objective::1.0",
            "green",
            &[definition(SIGNAL, "Alpha")],
        )
    };
    for (schema, counts) in [
        ("objective::1.1", true),
        ("objective::1.0", false),
        ("objective::2.0", false),
        ("objective::1.2", false),
    ] {
        let fs = empty();
        fs.write("/ws/objects/objectives/a.yaml", owner());
        fs.write(
            "/ws/objects/objectives/b.yaml",
            objective(CONSUMER, schema, "green", &[binding(SIGNAL)]),
        );
        let ws = open(&fs);
        let index = ws.index();
        let want: &[&str] = if counts { &[SIGNAL] } else { &[] };
        assert_eq!(
            effective_signals(root_of(index, "b.yaml"), index),
            want,
            "{schema}"
        );
    }
}

/// The finding of `code` on `file`, with its context text at `key`.
fn context_of(validation: &Validation, code: &str, file: &str, key: &str) -> Option<String> {
    validation
        .report
        .issues
        .iter()
        .find(|issue| {
            issue.code == code
                && issue
                    .file_path
                    .as_deref()
                    .is_some_and(|path| path.ends_with(file))
        })
        .and_then(|issue| issue.context.get(key))
        .and_then(ContextValue::as_str)
        .map(str::to_owned)
}

#[test]
fn every_uuid_in_a_binding_findings_context_is_lower_case() {
    // Owner and signal UUIDs with letters, written upper case in the files.
    let owner = "0000000A-0000-4000-8002-00000000000B";
    let signal = "0000000C-0000-4000-8099-00000000000D";
    let absent = "0000000E-0000-4000-8099-00000000000F";
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            owner,
            "objective::1.0",
            "red",
            &[definition(signal, "Alpha")],
        ),
    );
    fs.write(
        "/ws/objects/objectives/dangling.yaml",
        objective(
            "00000000-0000-4000-8002-000000000011",
            "objective::1.1",
            "red",
            &[binding(absent), binding(&signal.to_uppercase())],
        ),
    );
    fs.write(
        "/ws/objects/objectives/twice.yaml",
        objective(
            "00000000-0000-4000-8002-000000000012",
            "objective::1.1",
            "red",
            &[binding(signal), binding(&signal.to_uppercase())],
        ),
    );
    fs.write(
        "/ws/objects/objectives/self.yaml",
        objective(
            "00000000-0000-4000-8002-000000000013",
            "objective::1.1",
            "red",
            &[
                definition("0000000A-0000-4000-8099-000000000014", "Own"),
                binding("0000000A-0000-4000-8099-000000000014"),
            ],
        ),
    );
    fs.write(
        "/ws/objects/objectives/open.yaml",
        objective(
            "00000000-0000-4000-8002-000000000015",
            "objective::1.1",
            "green",
            &[binding(&signal.to_uppercase())],
        ),
    );
    let validation = run(&fs);
    let text = |code: &str, file: &str, key: &str| {
        context_of(&validation, code, file, key).unwrap_or_else(|| panic!("{code} {file} {key}"))
    };
    assert_eq!(
        text("invalid_ref", "dangling.yaml", "value"),
        absent.to_lowercase()
    );
    assert_eq!(
        text("duplicate_signal", "twice.yaml", "value"),
        signal.to_lowercase()
    );
    assert_eq!(
        text("self_signal", "self.yaml", "value"),
        "0000000a-0000-4000-8099-000000000014"
    );
    assert_eq!(
        text("signal_tlp", "open.yaml", "value"),
        signal.to_lowercase()
    );
    assert_eq!(
        text("signal_tlp", "open.yaml", "owner"),
        owner.to_lowercase()
    );
    // Nothing else of the context holds an upper-case UUID.
    for issue in &validation.report.issues {
        if ![
            "invalid_ref",
            "self_signal",
            "duplicate_signal",
            "signal_tlp",
        ]
        .contains(&issue.code.as_str())
        {
            continue;
        }
        for (key, value) in &issue.context {
            if let Some(text) = value.as_str()
                && matches!(key.as_str(), "value" | "owner")
            {
                assert_eq!(text, text.to_lowercase(), "{} {key}", issue.code);
            }
        }
        if let Some(suggestion) = &issue.suggestion {
            assert_eq!(suggestion, &suggestion.to_lowercase(), "{}", issue.code);
        }
    }
}

#[test]
fn object_references_and_signal_bindings_resolve_in_any_case() {
    // On an object reference (`detection_model`, `objective.threats`, a chaining `vector`) a UUID
    // in another case is found, as a binding and `duplicate_id` are (RFC 0011: every UUID
    // comparison ignores case, #4071); one that names nothing, in any case, is still `invalid_ref`.
    let fs = empty();
    let threat = "0000000a-0000-4000-8001-00000000000b";
    let other = "0000000a-0000-4000-8001-0000000000cc";
    let model = "0000000c-0000-4000-8002-00000000000d";
    let missing = "0000000a-0000-4000-8001-0000000000ee";
    fs.write("/ws/objects/threats/t.yaml", threat_file(threat));
    fs.write("/ws/objects/threats/u.yaml", threat_file(other));
    let with_threats = |uuid: &str, threats: &str, signals: &[String]| {
        objective(uuid, "objective::1.0", "green", signals).replace(
            "  priority: High\n",
            &format!("  priority: High\n  threats: [{threats}]\n"),
        )
    };
    // The same threat and objective, named in the case they are written in and in the other.
    fs.write(
        "/ws/objects/objectives/a.yaml",
        with_threats(OWNER, threat, &[definition(SIGNAL, "Alpha")]),
    );
    fs.write(
        "/ws/objects/objectives/m.yaml",
        with_threats(model, &threat.to_uppercase(), &[definition(OTHER, "Beta")]),
    );
    fs.write(
        "/ws/objects/objectives/b.yaml",
        objective(
            CONSUMER,
            "objective::1.1",
            "green",
            &[binding(&SIGNAL.to_uppercase())],
        ),
    );
    fs.write(
        "/ws/objects/rules/r.yaml",
        rule("00000000-0000-4000-8003-000000000001", model),
    );
    fs.write(
        "/ws/objects/rules/s.yaml",
        rule(
            "00000000-0000-4000-8003-000000000002",
            &model.to_uppercase(),
        ),
    );
    // A chaining vector in upper case names the other threat.
    let chained = threat_file(threat).replace(
        "  mitre_attack: [T1059]\n",
        &format!(
            "  mitre_attack: [T1059]\n  chaining:\n    - vector: {}\n      relation: sequence::preceeds\n",
            other.to_uppercase()
        ),
    );
    fs.write("/ws/objects/threats/t.yaml", chained);
    let validation = run(&fs);
    let refs: Vec<(String, String)> = validation
        .report
        .issues
        .iter()
        .filter(|issue| issue.code == "invalid_ref")
        .map(|issue| (issue.object_uuid.clone(), issue.field_path.join(".")))
        .collect();
    assert_eq!(refs, [], "{:#?}", validation.report.issues);
    // The binding in upper case resolved: nothing is said of b.yaml.
    assert!(
        found(&validation)
            .iter()
            .all(|(file, _, _)| file != "b.yaml")
    );
    // A UUID no object has is still `invalid_ref`, in either case.
    fs.write(
        "/ws/objects/rules/s.yaml",
        rule(
            "00000000-0000-4000-8003-000000000002",
            &missing.to_uppercase(),
        ),
    );
    let validation = run(&fs);
    let refs: Vec<&str> = validation
        .report
        .issues
        .iter()
        .filter(|issue| issue.code == "invalid_ref")
        .map(|issue| issue.object_uuid.as_str())
        .collect();
    assert_eq!(refs, ["00000000-0000-4000-8003-000000000002"]);
}

#[test]
fn an_edit_of_the_owners_tlp_or_a_bound_definition_changes_what_others_read() {
    let fs = owner_and(&[binding(SIGNAL)]);
    let mut ws = open(&fs);
    assert_eq!(found(&ws.validate(&Options::default())), []);
    let a = "/ws/objects/objectives/a.yaml";
    let rewrite = |ws: &mut Workspace, tlp: &str, signals: &[String]| {
        fs.write(a, objective(OWNER, "objective::1.0", tlp, signals));
        ws.invalidate(&[opentide_workspace::Change::changed(a)])
            .expect("invalidates")
    };
    let alpha = [definition(SIGNAL, "Alpha")];

    // A change that no binding reads is no change of identity (the control).
    let described = {
        fs.write(
            a,
            objective(OWNER, "objective::1.0", "green", &alpha).replace(
                "  description: d\n  composition",
                "  description: e\n  composition",
            ),
        );
        ws.invalidate(&[opentide_workspace::Change::changed(a)])
            .expect("invalidates")
    };
    assert!(!described.identity_changed, "{described:?}");

    // The owner's TLP alone: the consumer's `signal_tlp` depends on it.
    let raised = rewrite(&mut ws, "red", &alpha);
    assert!(raised.identity_changed, "{raised:?}");
    assert!(raised.affected.contains(CONSUMER), "{:?}", raised.affected);
    assert_eq!(
        found(&ws.validate(&Options::default())),
        [("b.yaml", "objective.signals[0].reuse", "signal_tlp")].map(|(a, b, c)| (
            a.to_owned(),
            b.to_owned(),
            c.to_owned()
        ))
    );
    let lowered = rewrite(&mut ws, "green", &alpha);
    assert!(lowered.identity_changed, "{lowered:?}");
    assert_eq!(found(&ws.validate(&Options::default())), []);

    // The definition someone binds, removed.
    let removed = rewrite(&mut ws, "green", &[definition(OTHER, "Beta")]);
    assert!(removed.identity_changed, "{removed:?}");
    assert!(
        removed.affected.contains(CONSUMER),
        "{:?}",
        removed.affected
    );
    assert_eq!(
        found(&ws.validate(&Options::default())),
        [("b.yaml", "objective.signals[0].reuse", "invalid_ref")].map(|(a, b, c)| (
            a.to_owned(),
            b.to_owned(),
            c.to_owned()
        ))
    );
}

#[test]
fn a_lookup_in_another_case_finds_the_library_signal_after_every_rebuild() {
    let fs = empty();
    fs.write(
        "/ws/objects/objectives/a.yaml",
        objective(
            OWNER,
            "objective::1.0",
            "green",
            &[definition("0000000C-0000-4000-8099-00000000000D", "Alpha")],
        ),
    );
    let ws = open(&fs);
    let mut index = opentide_workspace::Index::clone(ws.index());
    for needle in [
        "0000000C-0000-4000-8099-00000000000D",
        "0000000c-0000-4000-8099-00000000000d",
        "0000000c-0000-4000-8099-00000000000D",
    ] {
        let signal = index.signal(needle).expect("found in any case");
        assert_eq!(signal.uuid, "0000000C-0000-4000-8099-00000000000D");
    }
    // Never trimmed: a value with blanks around it is no UUID of the library (#4071).
    assert!(
        index
            .signal(" 0000000c-0000-4000-8099-00000000000D ")
            .is_none()
    );
    assert!(
        index
            .signal("0000000c-0000-4000-8099-00000000000e")
            .is_none()
    );
    index.rebuild_signals();
    assert!(
        index
            .signal("0000000c-0000-4000-8099-00000000000d")
            .is_some()
    );
}

#[test]
fn a_padded_reuse_names_nothing_and_counts_for_nothing() {
    // RFC 0011: a UUID reference is compared by its exact text, ASCII case folded, and never
    // trimmed. Only a quoted YAML scalar can hold blanks around a UUID, and that value is no
    // UUID of the library: the binding is `invalid_uuid` (its format is checked on the text as
    // written, as it always was), and it is no effective signal, owner or coverage, where the
    // lookup used to trim it and count it (#4071).
    for padded in [format!("' {SIGNAL} '"), format!("\"{SIGNAL}\\t\"")] {
        let fs = owner_and(&[binding(&padded)]);
        let validation = run(&fs);
        assert_eq!(
            codes(&validation),
            [(
                "invalid_uuid".to_owned(),
                "objective.signals[0].reuse".to_owned()
            )],
            "{padded}"
        );
        let ws = open(&fs);
        let index = ws.index();
        let consumer = index.get("objective", CONSUMER).expect("the consumer");
        let root = consumer.root().expect("a root");
        assert!(effective_signals(root, index).is_empty(), "{padded}");
        assert!(
            opentide_workspace::coverage::bound_signals(root, index).is_empty(),
            "{padded}"
        );
        assert!(
            opentide_workspace::coverage::bound_owners(root, index).is_empty(),
            "{padded}"
        );
        // The same text without its blanks is the binding that resolves.
        let fs = owner_and(&[binding(SIGNAL)]);
        let ws = open(&fs);
        let consumer = ws.index().get("objective", CONSUMER).expect("the consumer");
        assert_eq!(
            effective_signals(consumer.root().expect("a root"), ws.index()),
            [SIGNAL]
        );
    }
}

#[test]
fn a_padded_signal_is_no_lookup_and_a_padded_definition_is_its_own_name() {
    let fs = owner_and(&[]);
    let ws = open(&fs);
    let index = ws.index();
    assert!(index.signal(SIGNAL).is_some());
    assert!(index.signal(&SIGNAL.to_uppercase()).is_some());
    for padded in [
        format!(" {SIGNAL} "),
        format!("{SIGNAL} "),
        format!(" {SIGNAL}"),
        format!("\t{}\n", SIGNAL.to_uppercase()),
    ] {
        assert!(index.signal(&padded).is_none(), "{padded:?}");
        assert!(index.canonical(&padded).is_none(), "{padded:?}");
    }
    // A definition that is written with blanks is found by that text, and by no other.
    let fs = owner_and(&[]);
    fs.write(
        "/ws/objects/objectives/c.yaml",
        objective(
            "00000000-0000-4000-8002-000000000003",
            "objective::1.0",
            "green",
            &[definition(&format!("' {OTHER} '"), "Padded")],
        ),
    );
    let ws = open(&fs);
    let index = ws.index();
    assert_eq!(
        index.signal(&format!(" {OTHER} ")).unwrap().uuid,
        format!(" {OTHER} ")
    );
    assert!(index.signal(OTHER).is_none());
}

#[test]
fn a_padded_detection_model_does_not_resolve_to_a_signal_or_an_object() {
    // The same rule for both families: `detection_model: ' <uuid> '` is `invalid_ref` for an
    // objective, as it always was, and now for a signal, which used to be trimmed (#4071).
    for target in [SIGNAL, OWNER] {
        let fs = owner_and(&[binding(SIGNAL)]);
        fs.write(
            "/ws/objects/rules/r.yaml",
            rule("00000000-0000-4000-8003-000000000001", target),
        );
        fs.write(
            "/ws/objects/rules/p.yaml",
            rule(
                "00000000-0000-4000-8003-000000000002",
                &format!("' {target} '"),
            ),
        );
        let validation = run(&fs);
        let dangling: Vec<&str> = validation
            .report
            .issues
            .iter()
            .filter(|issue| issue.code == "invalid_ref")
            .map(|issue| issue.object_uuid.as_str())
            .collect();
        assert_eq!(
            dangling,
            ["00000000-0000-4000-8003-000000000002"],
            "{target}"
        );
        // And the padded rule covers nothing: only the plain one is in the coverage.
        let ws = open(&fs);
        let covered: Vec<String> = opentide_workspace::coverage::rule_coverage_index(ws.index())
            .into_keys()
            .collect();
        assert_eq!(
            covered,
            ["00000000-0000-4000-8003-000000000001"],
            "{target}"
        );
        let by_signal = opentide_workspace::coverage::rules_by_signal(ws.index());
        assert_eq!(
            by_signal.get(SIGNAL).map(Vec::as_slice),
            Some(["00000000-0000-4000-8003-000000000001".to_owned()].as_slice()),
            "{target}"
        );
    }
}
