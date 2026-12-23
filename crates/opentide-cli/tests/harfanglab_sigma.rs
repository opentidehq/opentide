//! HarfangLab Sigma through the console script (harfanglab-1.0, #1561):
//! the Sigma engine checks the block in the `queries` check. `validate` fails
//! a `condition` that names a selection the block does not define
//! (`sigma_unknown_identifier`, `sigma_pattern_matches_none`), a modifier
//! outside the Sigma specification (`sigma_unknown_modifier`), and what the
//! tenant refuses: a modifier outside HarfangLab's list
//! (`sigma_modifier_unsupported`) and `count()` (`sigma_aggregation`, #4196);
//! `lint` adds the advisories (another aggregation, `all of them`, ...); a set
//! of valid rules is failed by neither. The #1703 schema codes
//! (`harfanglab_sigma_*`) are retired.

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
const MORE: &str = "        - name: filter\n          field: ParentImage\n          value: explorer.exe\n        - name: selection_two\n          field: CommandLine\n          value: [a, b]\n          modifiers:\n            - contains\n            - all\n        - name: selection_two\n          field: CommandLine\n          value: x\n          modifiers:\n            - re\n";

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
            variant(5, ENDSWITH, MORE, "selection | max(Size) > 5"),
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
        // What HarfangLab's tenant refuses (#4196).
        (
            "x-unsupported.yaml",
            variant(
                9,
                "          modifiers:\n            - re\n            - i\n",
                "",
                "selection",
            ),
        ),
        (
            "x-count.yaml",
            variant(10, ENDSWITH, "", "selection | count() by Image > 5"),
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
                .is_some_and(|code| code.starts_with("sigma_"))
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
fn validate_fails_an_undefined_selection_and_a_misspelt_modifier() {
    let dir = workspace();
    let validate = run(dir.path(), "validate");
    let report = &validate["report"];
    assert_eq!(
        found(&report["issues"]),
        BTreeSet::from([
            row(
                "sigma_unknown_identifier",
                "x-undefined.yaml",
                "configurations.harfanglab.sigma.condition"
            ),
            row(
                "sigma_pattern_matches_none",
                "x-pattern.yaml",
                "configurations.harfanglab.sigma.condition"
            ),
            row(
                "sigma_unknown_modifier",
                "w-modifier.yaml",
                "configurations.harfanglab.sigma.selections.0.modifiers.0"
            ),
            row(
                "sigma_modifier_unsupported",
                "x-unsupported.yaml",
                "configurations.harfanglab.sigma.selections.0.modifiers.1"
            ),
            row(
                "sigma_aggregation",
                "x-count.yaml",
                "configurations.harfanglab.sigma.condition"
            ),
        ]),
        "{report:#}"
    );
    // The `queries` check fails on them (the Sigma engine's), `schema` passes:
    // the model no longer reads the condition (#1561).
    assert_eq!(validate["checks"]["queries"]["status"], "failed");
    assert_eq!(validate["checks"]["schema"]["status"], "passed");
    assert_eq!(validate["ok"], false);
    for issue in report["issues"].as_array().unwrap() {
        assert_eq!(issue["severity"], "error");
        assert_eq!(issue["context"]["language"], "sigma");
        assert_eq!(issue["context"]["platform"], "harfanglab");
        assert!(
            [
                "x-undefined.yaml",
                "x-pattern.yaml",
                "w-modifier.yaml",
                "x-unsupported.yaml",
                "x-count.yaml"
            ]
            .contains(&file(&issue["file_path"]).as_str()),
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
        messages.iter().any(|m| m.contains("`filter`")),
        "{messages:?}"
    );
    assert!(
        messages.iter().any(|m| m.contains("`filter_*`")),
        "{messages:?}"
    );
    // An advisory is not a failure: `validate` leaves it to `lint`.
    assert!(
        found(&report["warnings"]).is_empty(),
        "{:#}",
        report["warnings"]
    );
}

/// What the engine says of the rules that are valid for HarfangLab, apart from
/// advisories: nothing that fails `validate`.
#[test]
fn valid_rules_are_not_failed_by_validate() {
    let dir = workspace();
    let validate = run(dir.path(), "validate");
    let valid: Vec<String> = rules()
        .into_iter()
        .map(|(name, _)| name.to_owned())
        .filter(|name| name.starts_with("v-"))
        .collect();
    assert_eq!(valid.len(), 5);
    for issue in validate["report"]["issues"].as_array().unwrap() {
        assert!(!valid.contains(&file(&issue["file_path"])), "{issue:#}");
    }
    // They are read: the lint's advisories name them.
    let lint = run(dir.path(), "lint");
    let advisories = found(&lint["findings"]);
    let codes: BTreeSet<&str> = advisories
        .iter()
        .filter(|(_, name, _)| valid.contains(name))
        .map(|(code, _, _)| code.as_str())
        .collect();
    assert_eq!(
        codes,
        BTreeSet::from([
            "sigma_aggregation",
            "sigma_all_of_them",
            "sigma_unused_identifier",
        ])
    );
    for finding in lint["findings"].as_array().unwrap() {
        let sigma = finding["code"].as_str().unwrap().starts_with("sigma_");
        if sigma && valid.contains(&file(&finding["path"])) {
            assert_ne!(finding["severity"], "error", "{finding:#}");
        }
    }
}

#[test]
fn lint_reports_the_engines_advisories_on_the_rules_own_text() {
    let dir = workspace();
    let lint = run(dir.path(), "lint");
    let advisories = found(&lint["findings"]);
    // The aggregation is the condition's, the unused `filter` the entry's name.
    assert!(advisories.contains(&row(
        "sigma_aggregation",
        "v-aggregation.yaml",
        "configurations.harfanglab.sigma.condition"
    )));
    assert!(advisories.contains(&row(
        "sigma_unused_identifier",
        "v-filter.yaml",
        "configurations.harfanglab.sigma.selections.2.name"
    )));
    let finding = lint["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|finding| finding["code"] == "sigma_aggregation")
        .unwrap();
    assert_eq!(finding["severity"], "warning");
    assert_eq!(finding["check"], "queries");
    // The retired schema-level codes are gone.
    for finding in lint["findings"].as_array().unwrap() {
        assert!(
            !finding["code"]
                .as_str()
                .unwrap()
                .starts_with("harfanglab_sigma_"),
            "{finding:#}"
        );
    }
}

/// #4202: HarfangLab's `re` values are Rust `regex` syntax, through the console script:
/// `(?x)` (which RE2 refuses) leaves the rule clean, and `\Q.*\E` (which RE2 takes) is one
/// `sigma_invalid_regex` error on the selection's value.
#[test]
fn a_harfanglab_regular_expression_is_read_as_rust_regex() {
    let regexp = |value: &str| {
        format!(
            "        - name: regexp\n          field: CommandLine\n          value: '{value}'\n          modifiers:\n            - re\n"
        )
    };
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations")).unwrap();
    let folder = dir.path().join("objects/rules");
    std::fs::create_dir_all(&folder).unwrap();
    for (n, name, value) in [
        (21, "v-extended.yaml", "(?x)a b"),
        (22, "x-quoted.yaml", r"\Q.*\E"),
    ] {
        let text = variant(n, ENDSWITH, &regexp(value), "selection and regexp");
        std::fs::write(folder.join(name), text).unwrap();
    }
    let validate = run(dir.path(), "validate");
    let report = &validate["report"];
    assert_eq!(
        found(&report["issues"]),
        BTreeSet::from([row(
            "sigma_invalid_regex",
            "x-quoted.yaml",
            "configurations.harfanglab.sigma.selections.1.value"
        )]),
        "{report:#}"
    );
    assert_eq!(validate["ok"], false);
    let lint = run(dir.path(), "lint");
    assert!(
        found(&lint["findings"])
            .iter()
            .all(|(code, name, _)| name != "v-extended.yaml" || code != "sigma_invalid_regex"),
        "{:#}",
        lint["findings"]
    );
}

/// #4219: `validate` fails a Sigma rule whose name is over the 100 characters a HarfangLab tenant
/// stores (deploy got an HTTP 500 page), with one `schema_validation` finding that names
/// `harfanglab_sigma_name`, and passes a name of exactly 100.
#[test]
fn validate_fails_a_sigma_rule_name_over_100_characters() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations")).unwrap();
    let folder = dir.path().join("objects/rules");
    std::fs::create_dir_all(&folder).unwrap();
    let named = |n: u8, length: usize| {
        let text = variant(n, ENDSWITH, "", "selection");
        assert!(text.starts_with("name: HarfangLab Sigma platform block\n"));
        text.replacen(
            "name: HarfangLab Sigma platform block",
            &format!("name: {}", "N".repeat(length)),
            1,
        )
    };
    std::fs::write(folder.join("n-100.yaml"), named(41, 100)).unwrap();
    std::fs::write(folder.join("n-101.yaml"), named(42, 101)).unwrap();
    let report = &run(dir.path(), "validate")["report"];
    let issues: Vec<(String, String, String)> = report["issues"]
        .as_array()
        .unwrap()
        .iter()
        .map(|issue| {
            (
                issue["code"].as_str().unwrap().to_owned(),
                file(&issue["file_path"]),
                issue["message"].as_str().unwrap_or_default().to_owned(),
            )
        })
        .collect();
    assert_eq!(issues.len(), 1, "{issues:?}");
    let (code, file, message) = &issues[0];
    assert_eq!(code, "schema_validation");
    assert_eq!(file, "n-101.yaml");
    assert!(
        message.contains("harfanglab_sigma_name")
            && message.contains("at most 100 characters, and this one has 101"),
        "{message}"
    );
}

/// #4224: `validate` warns `harfanglab_rule_name_duplicate` on the later of two Sigma rules with
/// one `name`, at `name`, naming the earlier rule's file; a run narrowed to the later rule's file
/// still finds its namesake outside the run, and the run passes: a warning fails nothing.
#[test]
fn validate_warns_on_the_later_of_two_sigma_rules_with_one_name() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations")).unwrap();
    let folder = dir.path().join("objects/rules");
    std::fs::create_dir_all(&folder).unwrap();
    let named = |n: u8, name: &str| {
        variant(n, ENDSWITH, "", "selection").replacen(
            "name: HarfangLab Sigma platform block",
            &format!("name: {name}"),
            1,
        )
    };
    std::fs::write(folder.join("a.yaml"), named(51, "Command shell started")).unwrap();
    std::fs::write(folder.join("b.yaml"), named(52, "Command shell started")).unwrap();
    std::fs::write(folder.join("c.yaml"), named(53, "command shell started")).unwrap();
    let duplicates = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_opentide-cli"))
            .args(args)
            .current_dir(dir.path())
            .env_clear()
            .envs(isolate::env())
            .env("OPENTIDE_OUTPUT", "plain")
            .output()
            .unwrap();
        let json: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(json["ok"], true, "{json}");
        assert_eq!(out.status.code(), Some(0));
        json["report"]["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|warning| warning["code"] == "harfanglab_rule_name_duplicate")
            .map(|warning| {
                (
                    file(&warning["file_path"]),
                    warning["field_path"].clone(),
                    warning["message"].as_str().unwrap().to_owned(),
                )
            })
            .collect::<Vec<_>>()
    };
    let expected = vec![(
        "b.yaml".to_owned(),
        serde_json::json!(["name"]),
        "HarfangLab: the sigma rule name \"Command shell started\" is already the name of \
         objects/rules/a.yaml's sigma rule; the tenant keeps both and nothing tells them apart"
            .to_owned(),
    )];
    assert_eq!(duplicates(&["--json", "validate"]), expected);
    assert_eq!(
        duplicates(&["--json", "validate", "--file", "objects/rules/b.yaml"]),
        expected
    );
    assert!(duplicates(&["--json", "validate", "--file", "objects/rules/a.yaml"]).is_empty());
}

/// Deploy writes a block's date in quotes, which makes it text: `validate` finds nothing in it,
/// not even in one the calendar does not have, that no Sigma file may hold unquoted (#4529).
#[test]
fn an_unquoted_date_in_a_block_is_not_failed_by_validate() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations")).unwrap();
    let folder = dir.path().join("objects/rules");
    std::fs::create_dir_all(&folder).unwrap();
    let dates = [
        "2024-01-31",
        "2024-13-45",
        "2024-01-31T10:00:00Z",
        "2024-1-3 10:00:00",
        "[2024-01-31, cmd.exe]",
    ];
    for (n, date) in (30..).zip(dates) {
        let text = variant(n, "", "", "selection")
            .replace("value: cmd.exe", &format!("value: {date}"))
            // One name each: a shared one has a finding of its own.
            .replace("name: HarfangLab", &format!("name: Rule {n} HarfangLab"));
        assert!(text.contains(date));
        std::fs::write(folder.join(format!("d-{n}.yaml")), text).unwrap();
    }
    let document = run(dir.path(), "validate");
    assert_eq!(document["status"], "passed", "{document:#}");
    // Each block is a query the Sigma engine read, and none has a finding.
    assert_eq!(document["summary"]["queries"], 5, "{document:#}");
    assert_eq!(document["summary"]["errors"], 0, "{document:#}");
    let text = document.to_string();
    assert!(!text.contains("sigma_"), "{document:#}");
}
