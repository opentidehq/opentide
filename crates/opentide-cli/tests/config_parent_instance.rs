//! A parent instance's configuration (`../.opentide/configurations/`) is the
//! last layer of a nested workspace, as specifications `specs/configuration.md`
//! says (#3683): the command line reads it, an invalid file of it stops the run
//! as one of the workspace's own does, and a workspace with no parent, or one
//! `OPENTIDE_TIDE_WORKSPACE` places (#1614), is read as before.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::path::{Path, PathBuf};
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

/// `opentide <argv>` in `cwd` with `extra` added to the isolated environment:
/// the exit code and the JSON it printed.
fn run_json(cwd: &Path, extra: &[(&str, &str)], argv: &[&str]) -> (i32, Value) {
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(cwd.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = argv.iter().map(|arg| (*arg).to_owned()).collect();
    let mut out = Vec::new();
    let mut err = stderr;
    let mut pairs = isolate::env().to_vec();
    pairs.extend(
        extra
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
    );
    let env = Env::from_pairs(pairs);
    let code = run(&argv, &env, &host, &mut out, &mut err);
    let text = String::from_utf8(out).unwrap();
    let json = serde_json::from_str(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
    (code, json)
}

/// An instance `inst` with a workspace `inst/ws` nested in it. Each argument
/// is a file of that layer's `.opentide/configurations/`, or none.
struct Nested {
    dir: tempfile::TempDir,
}

impl Nested {
    fn new(parent: &[(&str, &str)], workspace: &[(&str, &str)]) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let inst = dir.path().join("inst");
        let ws = inst.join("ws");
        std::fs::create_dir_all(ws.join("objects/rules")).unwrap();
        for (root, files) in [(&inst, parent), (&ws, workspace)] {
            let folder = root.join(".opentide/configurations");
            std::fs::create_dir_all(&folder).unwrap();
            for (name, text) in files {
                let path = folder.join(name);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
        }
        Self { dir }
    }

    fn inst(&self) -> PathBuf {
        self.dir.path().join("inst")
    }

    fn ws(&self) -> PathBuf {
        self.inst().join("ws")
    }
}

const NOT_TOML: &str = "x = = 1\n";

/// A parent's file that would stop a run, were it read, in the file that
/// reads it: `drift.toml` is `drift_policy_invalid`, another is `config_parse`.
#[test]
fn an_invalid_parent_drift_policy_stops_the_run_naming_the_parent_file() {
    let nested = Nested::new(&[("drift.toml", "default = \"both\"\n")], &[]);
    let (code, report) = run_json(&nested.ws(), &[], &["--json", "drift"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(
        report["failure"]["code"], "drift_policy_invalid",
        "{report}"
    );
    let message = report["failure"]["message"].as_str().unwrap();
    assert!(message.contains("drift.toml"), "{message}");
    assert!(
        message.contains("default must be report, tenant or repository"),
        "{message}"
    );
}

#[test]
fn an_invalid_parent_configuration_file_stops_validate_and_drift() {
    let nested = Nested::new(&[("deployment.toml", NOT_TOML)], &[]);
    for argv in [
        &["--json", "validate", "--check", "configuration"][..],
        &["--json", "drift"][..],
    ] {
        let (code, report) = run_json(&nested.ws(), &[], argv);
        assert_ne!(code, 0, "{argv:?}: {report}");
        // The parent's file is outside the workspace, so it is named by its
        // whole path: on Windows the folder's part has `\` (`\\` in JSON),
        // the configuration's own part `/`. Read with either.
        let text = report.to_string().replace("\\\\", "/");
        assert!(text.contains("config_parse"), "{argv:?}: {text}");
        assert!(
            text.contains("inst/.opentide/configurations/deployment.toml"),
            "{argv:?}: {text}"
        );
    }
}

/// The parent is last and wins: its `platforms/` file enables a platform the
/// workspace's own configuration does not.
#[test]
fn a_parent_instances_platform_file_is_layered_into_the_workspace() {
    let parent = [("platforms/sentinel.toml", "[platform]\nenabled = true\n")];
    let without = Nested::new(&[], &[]);
    let nested = Nested::new(&parent, &[]);
    let enabled = |ws: &Path| {
        let (code, report) = run_json(ws, &[], &["--json", "info"]);
        assert_eq!(code, 0, "{report}");
        report["platforms"]
            .as_array()
            .unwrap()
            .iter()
            .any(|platform| platform["name"] == "sentinel" && platform["enabled"] == true)
    };
    assert!(enabled(&nested.ws()));
    assert!(!enabled(&without.ws()));
}

/// `--repo` places the workspace by hand and replaces `OPENTIDE_TIDE_WORKSPACE`;
/// it is nested all the same.
#[test]
fn a_repo_flag_does_not_hide_the_parent_instance() {
    let nested = Nested::new(&[("deployment.toml", NOT_TOML)], &[]);
    let ws = nested.ws();
    let elsewhere = tempfile::tempdir().unwrap();
    let (code, report) = run_json(
        elsewhere.path(),
        &[("OPENTIDE_TIDE_WORKSPACE", ws.to_str().unwrap())],
        &[
            "--json",
            "--repo",
            ws.to_str().unwrap(),
            "validate",
            "--check",
            "configuration",
        ],
    );
    assert_ne!(code, 0, "{report}");
    assert!(report.to_string().contains("config_parse"), "{report}");
}

/// A workspace with no parent instance is read as before: a stray file in
/// the folder above, which is not an instance, changes nothing.
#[test]
fn a_workspace_with_no_parent_instance_is_unchanged() {
    let nested = Nested::new(&[], &[]);
    std::fs::remove_dir_all(nested.inst().join(".opentide")).unwrap();
    let (code, report) = run_json(
        &nested.ws(),
        &[],
        &["--json", "validate", "--check", "configuration"],
    );
    assert_eq!(code, 0, "{report}");
}

/// #1614: the workspace `OPENTIDE_TIDE_WORKSPACE` places never reads its
/// parent, valid or not.
#[test]
fn a_tide_workspace_placed_by_the_environment_skips_the_parent() {
    let nested = Nested::new(&[("deployment.toml", NOT_TOML)], &[]);
    let ws = nested.ws();
    let (code, report) = run_json(
        &ws,
        &[("OPENTIDE_TIDE_WORKSPACE", ws.to_str().unwrap())],
        &["--json", "validate", "--check", "configuration"],
    );
    assert_eq!(code, 0, "{report}");
}
