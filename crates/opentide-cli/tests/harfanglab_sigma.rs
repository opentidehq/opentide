//! HarfangLab Sigma through the console script (harfanglab-1.0, #1703):
//! `validate` fails a `condition` that names a selection the block does not
//! define (`harfanglab_sigma_condition`), `validate` and `lint` warn of a
//! modifier outside the Sigma specification (`harfanglab_sigma_modifier`),
//! and a set of valid rules is flagged by neither.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use serde_json::Value;

/// The fixture's rule: one selection, `selection`, an `endswith` modifier,
/// and the condition `selection`.
fn fixture() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/harfanglab/harfanglab-sigma.yaml");
    std::fs::read_to_string(path).unwrap()
}

const FIRST: &str = "          value: cmd.exe\n          modifiers:\n            - endswith\n";
const CONDITION: &str = "      condition: selection\n";

/// The fixture with `selections` after its first one, `condition` instead
/// of its own, and the first selection's modifier line `first`.
fn variant(n: u8, first: &str, selections: &str, condition: &str) -> String {
    let text = fixture();
    assert!(text.contains(FIRST) && text.contains(CONDITION));
    text.replace(
        FIRST,
        &format!("          value: cmd.exe\n{first}{selections}"),
    )
    .replace(CONDITION, &format!("      condition: {condition}\n"))
    .replace(
        "00000000-0000-4000-8003-000000000017",
        &format!("00000000-0000-4000-8003-0000000001{n:02}"),
    )
}

const ENDSWITH: &str = "          modifiers:\n            - endswith\n";

/// A second selection, `filter`, and a third, `selection_two`, with the
/// modifiers a rule uses.
const MORE: &str = "        - name: filter\n          field: ParentImage\n          value: explorer.exe\n        - name: selection_two\n          field: CommandLine\n          value: [a, b]\n          modifiers:\n            - contains\n            - all\n        - name: selection_two\n          field: CommandLine\n          value: x\n          modifiers:\n            - re\n            - i\n";

/// `(file name, text)`: each rule is its own file, named after its use.
fn rules() -> Vec<(&'static str, String)> {
    vec![
        // Valid: HarfangLab takes each of these.
        ("v-plain.yaml", variant(1, ENDSWITH, "", "selection")),
        (
            "v-filter.yaml",
            variant(2, ENDSWITH, MORE, "selection and not filter"),
        ),
        (
            "v-of-pattern.yaml",
            variant(3, ENDSWITH, MORE, "1 of selection* and not 1 of filter*"),
        ),
        (
            "v-all-of-them.yaml",
            variant(4, ENDSWITH, MORE, "(selection or filter) and all of them"),
        ),
        (
            "v-aggregation.yaml",
            variant(5, ENDSWITH, MORE, "selection | count() by Image > 5"),
        ),
        // Faults.
        (
            "x-undefined.yaml",
            variant(6, ENDSWITH, "", "selection and not filter"),
        ),
        (
            "x-pattern.yaml",
            variant(7, ENDSWITH, "", "selection and not 1 of filter_*"),
        ),
        (
            "w-modifier.yaml",
            variant(
                8,
                "          modifiers:\n            - endswtih\n",
                "",
                "selection",
            ),
        ),
    ]
}

fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations")).unwrap();
    let folder = dir.path().join("objects/rules");
    std::fs::create_dir_all(&folder).unwrap();
    for (name, text) in rules() {
        std::fs::write(folder.join(name), text).unwrap();
    }
    dir
}

fn run(dir: &Path, command: &str) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_opentide-cli"))
        .args(["--json", command])
        .current_dir(dir)
        .env_clear()
        .envs(isolate::env())
        .env("OPENTIDE_OUTPUT", "plain")
        .output()
        .unwrap();
    serde_json::from_slice(&out.stdout).unwrap()
}

fn file(path: &Value) -> String {
    path.as_str()
        .unwrap()
        .rsplit(['/', '\\'])
        .next()
        .unwrap()
        .to_owned()
}

/// `(code, file, field path)` of each finding in `findings`.
fn found(findings: &Value) -> BTreeSet<(String, String, String)> {
    findings
        .as_array()
        .unwrap()
        .iter()
        .filter(|finding| {
            finding["code"]
                .as_str()
                .is_some_and(|code| code.starts_with("harfanglab_sigma_"))
        })
        .map(|finding| {
            let path: Vec<&str> = finding["field_path"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(Value::as_str)
                .collect();
            (
                finding["code"].as_str().unwrap().to_owned(),
                file(&finding["path"]),
                path.join("."),
            )
        })
        .collect()
}

fn row(code: &str, file: &str, path: &str) -> (String, String, String) {
    (code.to_owned(), file.to_owned(), path.to_owned())
}

#[test]
fn validate_fails_an_undefined_selection_and_warns_of_a_modifier() {
    let dir = workspace();
    let validate = run(dir.path(), "validate");
    let report = &validate["report"];
    let errors = found(&report["issues"]);
    assert_eq!(
        errors,
        BTreeSet::from([
            row(
                "harfanglab_sigma_condition",
                "x-undefined.yaml",
                "configurations.harfanglab.sigma.condition"
            ),
            row(
                "harfanglab_sigma_condition",
                "x-pattern.yaml",
                "configurations.harfanglab.sigma.condition"
            ),
        ]),
        "{report:#}"
    );
    // The `schema` check fails on them, and no other check does.
    assert_eq!(validate["checks"]["schema"]["status"], "failed");
    assert_eq!(validate["ok"], false);
    for issue in report["issues"].as_array().unwrap() {
        assert_eq!(issue["severity"], "error");
        assert!(
            ["x-undefined.yaml", "x-pattern.yaml"].contains(&file(&issue["file_path"]).as_str()),
            "{issue:#}"
        );
    }
    let messages: Vec<&str> = report["issues"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|issue| issue["message"].as_str())
        .collect();
    assert!(
        messages
            .iter()
            .any(|m| m.contains("the selection \"filter\"")),
        "{messages:?}"
    );
    assert!(
        messages.iter().any(|m| m.contains("pattern \"filter_*\"")),
        "{messages:?}"
    );
    // The modifier is a warning: `validate` reports it and does not fail on it.
    assert_eq!(
        found(&report["warnings"]),
        BTreeSet::from([row(
            "harfanglab_sigma_modifier",
            "w-modifier.yaml",
            "configurations.harfanglab.sigma.selections.0.modifiers.0"
        )]),
        "{report:#}"
    );
    assert_eq!(report["warnings"][0]["severity"], "warning");
}

#[test]
fn valid_rules_are_not_flagged_by_validate_or_lint() {
    let dir = workspace();
    let validate = run(dir.path(), "validate");
    let lint = run(dir.path(), "lint");
    let valid: Vec<String> = rules()
        .into_iter()
        .map(|(name, _)| name.to_owned())
        .filter(|name| name.starts_with("v-"))
        .collect();
    assert_eq!(valid.len(), 5);
    let mut flagged = found(&validate["report"]["issues"]);
    flagged.extend(found(&validate["report"]["warnings"]));
    flagged.extend(found(&lint["findings"]));
    for (code, name, path) in &flagged {
        assert!(!valid.contains(name), "{code} {name} {path}");
    }
    // Every valid rule was read: they all passed the schema check.
    let all: Vec<&Value> = validate["report"]["issues"]
        .as_array()
        .unwrap()
        .iter()
        .collect();
    for issue in all {
        assert!(!valid.contains(&file(&issue["file_path"])), "{issue:#}");
    }
}

#[test]
fn lint_warns_of_the_modifier_alone() {
    let dir = workspace();
    let lint = run(dir.path(), "lint");
    assert_eq!(
        found(&lint["findings"]),
        BTreeSet::from([row(
            "harfanglab_sigma_modifier",
            "w-modifier.yaml",
            "configurations.harfanglab.sigma.selections.0.modifiers.0"
        )]),
        "{lint:#}"
    );
    let finding = lint["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|finding| finding["code"] == "harfanglab_sigma_modifier")
        .unwrap();
    assert_eq!(finding["severity"], "warning");
    assert_eq!(finding["check"], "queries");
    assert!(
        finding["message"]
            .as_str()
            .unwrap()
            .contains("did you mean \"endswith\""),
        "{finding:#}"
    );
}
