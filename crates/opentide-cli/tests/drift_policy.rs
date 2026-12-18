//! `opentide validate` and the drift policy (`.opentide/configurations/drift.toml`,
//! `drift.policy::1.0`, specifications `specs/drift.md`): a policy that does not
//! read, or is ambiguous, is `drift_policy_invalid` in the `configuration` check,
//! with the file and the cause; no file is the default policy.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::env::Env;
use opentide_cli::logging::Sink;
use opentide_cli::{Host, run};
use serde_json::Value;

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// `opentide --json validate --check configuration` in `ws`: the exit code
/// and the parsed report.
fn validate(ws: &Path) -> (i32, Value) {
    run_json(ws, &["--json", "validate", "--check", "configuration"])
}

/// `opentide <argv>` in `ws`: the exit code and the JSON it printed.
fn run_json(ws: &Path, argv: &[&str]) -> (i32, Value) {
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = argv.iter().map(|arg| (*arg).to_owned()).collect();
    let mut out = Vec::new();
    let mut err = stderr;
    let env = Env::from_pairs(isolate::env());
    let code = run(&argv, &env, &host, &mut out, &mut err);
    let text = String::from_utf8(out).unwrap();
    let json = serde_json::from_str(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
    (code, json)
}

fn workspace(drift: Option<&str>) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let configurations = dir.path().join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    if let Some(text) = drift {
        std::fs::write(configurations.join("drift.toml"), text).unwrap();
    }
    dir
}

/// The findings of a run whose code is `drift_policy_invalid`.
fn findings(report: &Value) -> Vec<&Value> {
    let mut found = Vec::new();
    collect(report, &mut found);
    found
}

fn collect<'a>(value: &'a Value, found: &mut Vec<&'a Value>) {
    match value {
        Value::Object(map) => {
            if map.get("code").and_then(Value::as_str) == Some("drift_policy_invalid") {
                found.push(value);
            }
            for child in map.values() {
                collect(child, found);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect(child, found);
            }
        }
        _ => {}
    }
}

#[test]
fn no_drift_toml_is_the_default_policy_and_no_finding() {
    let ws = workspace(None);
    let (code, report) = validate(ws.path());
    assert!(findings(&report).is_empty(), "{report}");
    assert_eq!(code, 0, "{report}");
}

#[test]
fn a_valid_policy_is_no_finding() {
    let ws = workspace(Some(
        "default = \"report\"\n[[policy]]\nkind = \"rule\"\ndirection = \"tenant\"\n",
    ));
    let (code, report) = validate(ws.path());
    assert!(findings(&report).is_empty(), "{report}");
    assert_eq!(code, 0, "{report}");
}

#[test]
fn every_invalid_policy_of_the_specification_fails_validate_with_the_cause() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../opentide-connectors/tests/fixtures/drift/policy/invalid");
    let mut seen = 0;
    for entry in std::fs::read_dir(fixtures).unwrap() {
        let path = entry.unwrap().path();
        let ws = workspace(Some(&std::fs::read_to_string(&path).unwrap()));
        let (code, report) = validate(ws.path());
        assert_eq!(code, 1, "{}: {report}", path.display());
        let found = findings(&report);
        assert!(!found.is_empty(), "{}: {report}", path.display());
        for finding in found {
            let message = finding["message"].as_str().unwrap();
            assert!(message.starts_with("drift.toml: "), "{message}");
            assert!(
                finding["file_path"]
                    .as_str()
                    .unwrap()
                    .ends_with("drift.toml"),
                "{finding}"
            );
        }
        seen += 1;
    }
    assert!(seen >= 6);
}

#[test]
fn the_finding_names_the_file_and_the_cause() {
    let ws = workspace(Some("default = \"both\"\n"));
    let (code, report) = validate(ws.path());
    assert_eq!(code, 1, "{report}");
    let found = findings(&report);
    assert_eq!(found.len(), 1, "{report}");
    let finding = found[0];
    assert_eq!(
        finding["message"],
        "drift.toml: default must be report, tenant or repository, not \"both\""
    );
    // The file's own path, in the OS's form (`\` on Windows): compared by
    // its components.
    assert!(
        std::path::Path::new(finding["file_path"].as_str().unwrap())
            .ends_with(".opentide/configurations/drift.toml"),
        "{finding}"
    );
    assert_eq!(finding["path"], ".opentide/configurations/drift.toml");
    assert_eq!(finding["severity"], "error");
    // At the value at fault: `default = "both"`.
    assert_eq!(
        (finding["line"].as_u64(), finding["column"].as_u64()),
        (Some(1), Some(11))
    );
}

/// The file that cannot be read, in `validate`, `drift` and `drift fix` alike:
/// `drift_policy_invalid` (not the `config_parse` of the other files), with the
/// file, line and column.
fn assert_unreadable(argv: &[&str], ws: &Path, line: Option<u64>, what: &str) {
    let (_, report) = run_json(ws, argv);
    assert_eq!(
        report["failure"]["code"], "drift_policy_invalid",
        "{argv:?}: {report}"
    );
    let diagnostic = &report["diagnostics"][0];
    assert_eq!(diagnostic["code"], "drift_policy_invalid", "{report}");
    assert!(
        diagnostic["file_path"]
            .as_str()
            .unwrap()
            .ends_with("drift.toml"),
        "{report}"
    );
    assert_eq!(
        diagnostic["line"].as_u64(),
        line,
        "{argv:?} {what}: {report}"
    );
    assert!(
        report["failure"]["message"]
            .as_str()
            .unwrap()
            .contains(what),
        "{report}"
    );
}

const SYNTAX: &str = "default = \"report\"\n\n[[policy]\n";

#[test]
fn a_toml_syntax_error_is_drift_policy_invalid_at_its_line_everywhere() {
    let ws = workspace(Some(SYNTAX));
    for argv in [
        &["--json", "validate", "--check", "configuration"][..],
        &["--json", "validate"][..],
        &["--json", "drift"][..],
        &["--json", "drift", "fix"][..],
    ] {
        assert_unreadable(argv, ws.path(), Some(3), "drift.toml:3:");
    }
    let (code, _) = run_json(ws.path(), &["--json", "drift"]);
    assert_eq!(code, 2);
    let (code, _) = run_json(ws.path(), &["--json", "drift", "fix"]);
    assert_eq!(code, 2);
    let (code, _) = run_json(ws.path(), &["--json", "validate"]);
    assert_eq!(code, 1);
}

#[test]
fn a_drift_toml_that_is_not_utf8_is_drift_policy_invalid_everywhere() {
    let ws = workspace(None);
    std::fs::write(
        ws.path().join(".opentide/configurations/drift.toml"),
        [0xff, 0xfe, b'x'],
    )
    .unwrap();
    for argv in [
        &["--json", "validate", "--check", "configuration"][..],
        &["--json", "drift"][..],
        &["--json", "drift", "fix"][..],
    ] {
        assert_unreadable(argv, ws.path(), None, "cannot be read");
    }
    let (code, _) = run_json(ws.path(), &["--json", "drift", "fix"]);
    assert_eq!(code, 2);
}

/// Another configuration file that does not parse is still `config_parse`.
#[test]
fn another_file_that_does_not_parse_is_still_config_parse() {
    let ws = workspace(None);
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "x = = 1\n",
    )
    .unwrap();
    let (_, report) = run_json(ws.path(), &["--json", "drift"]);
    assert_eq!(report["failure"]["code"], "config_parse", "{report}");
}

/// A fault of the file's meaning points at its key or value.
#[test]
fn a_fault_of_the_files_meaning_points_at_its_key() {
    let ws = workspace(Some("# a comment\nmode = 1\n"));
    let (_, report) = validate(ws.path());
    let found = findings(&report);
    assert_eq!(found.len(), 1, "{report}");
    assert_eq!(
        (found[0]["line"].as_u64(), found[0]["column"].as_u64()),
        (Some(2), Some(1))
    );
    assert_eq!(found[0]["end_column"], 5);
    assert!(found[0]["message"].as_str().unwrap().contains("`mode`"));
}

/// A platform the registry does not have, in the wrong case, is invalid.
#[test]
fn an_unknown_platform_fails_validate() {
    for bad in ["Splunk", "splunkk"] {
        let ws = workspace(Some(&format!(
            "[[policy]]\nkind = \"rule\"\nplatform = \"{bad}\"\ndirection = \"tenant\"\n"
        )));
        let (code, report) = validate(ws.path());
        assert_eq!(code, 1, "{report}");
        let found = findings(&report);
        assert_eq!(found.len(), 1, "{report}");
        assert!(
            found[0]["message"]
                .as_str()
                .unwrap()
                .contains(&format!("unknown platform `{bad}`")),
            "{report}"
        );
        assert_eq!(found[0]["line"], 3);
    }
}

/// `opentide drift` stops on a policy that does not read, before it reads a
/// tenant: `drift_policy_invalid`, exit 2.
#[test]
fn drift_stops_on_an_invalid_policy_with_exit_2() {
    let ws = workspace(Some(
        "[[policy]]\nkind = \"sysdig_policy_name\"\ndirection = \"tenant\"\n",
    ));
    let (code, report) = run_json(ws.path(), &["--json", "drift"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(
        report["failure"]["code"], "drift_policy_invalid",
        "{report}"
    );
    assert_eq!(
        report["failure"]["message"],
        ".opentide/configurations/drift.toml:3:13: policy 1: kind `sysdig_policy_name` \
         supports only the direction `repository`, not `tenant`"
    );
}

/// A valid policy, or none, does not stop it.
#[test]
fn drift_runs_with_a_valid_policy_or_none() {
    for text in [None, Some("default = \"report\"\n")] {
        let ws = workspace(text);
        let (_, report) = run_json(ws.path(), &["--json", "drift"]);
        assert_ne!(
            report["failure"]["code"], "drift_policy_invalid",
            "{report}"
        );
    }
}
