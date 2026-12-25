//! `opentide info --json` against the published output schema: the
//! `backtest` capability of each platform is `{state, fidelity}`, and
//! `fidelity` is null exactly where `state` is `unsupported`.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

#[path = "common/isolate.rs"]
mod isolate;

use std::process::Command;

fn validator() -> jsonschema::Validator {
    let schemas = opentide_cli::schemas::Schemas::load();
    let mut schema: serde_json::Value =
        serde_json::from_str(&schemas.output_schema("info").to_pretty(2)).unwrap();
    schema["$defs"] = serde_json::from_str(&schemas.defs().to_pretty(2)).unwrap();
    jsonschema::validator_for(&schema).expect("a valid schema")
}

#[test]
fn info_json_validates_against_the_published_output_schema() {
    let dir = tempfile::tempdir().unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_opentide-cli"));
    isolate::command(&mut command);
    let out = command
        .args(["--json", "info"])
        .current_dir(dir.path())
        .output()
        .unwrap();
    let document: serde_json::Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stdout)));
    let validator = validator();
    let errors: Vec<_> = validator
        .iter_errors(&document)
        .map(|e| e.to_string())
        .collect();
    assert!(errors.is_empty(), "{errors:?}\n{document}");
    let platforms = document["platforms"].as_array().expect("platforms");
    assert_eq!(platforms.len(), opentide_schema::platforms::COUNT);
    let sentinel = platforms.iter().find(|p| p["name"] == "sentinel").unwrap();
    assert_eq!(
        sentinel["backtest"],
        serde_json::json!({"state": "available", "fidelity": "replayed"})
    );
    // The three states of a platform's exclusions, beside each other.
    for (name, mode, state) in [
        ("sentinel", "inline", "available"),
        ("sysdig", "native", "available"),
        ("crowdstrike", "inline", "pending"),
        ("bitdefender", "unsupported", "unsupported"),
    ] {
        let row = platforms.iter().find(|p| p["name"] == name).unwrap();
        assert_eq!(
            row["exclusions"],
            serde_json::json!({"mode": mode, "state": state}),
            "{name}"
        );
    }
}

#[test]
fn the_schema_ties_fidelity_to_state() {
    let schemas = opentide_cli::schemas::Schemas::load();
    let mut schema = serde_json::json!({"$ref": "#/$defs/BacktestInfo"});
    schema["$defs"] = serde_json::from_str(&schemas.defs().to_pretty(2)).unwrap();
    let validator = jsonschema::validator_for(&schema).expect("a valid schema");
    let valid = |state: &str, fidelity: serde_json::Value| {
        validator.is_valid(&serde_json::json!({"state": state, "fidelity": fidelity}))
    };
    // Known-good beside known-bad, one per branch of the rule.
    assert!(valid("unsupported", serde_json::Value::Null));
    assert!(valid("pending", "native".into()));
    assert!(valid("available", "estimated".into()));
    assert!(!valid("unsupported", "native".into()));
    assert!(!valid("pending", serde_json::Value::Null));
    assert!(!valid("available", serde_json::Value::Null));
    assert!(!valid("soon", "native".into()));
    assert!(!valid("pending", "exact".into()));
}
