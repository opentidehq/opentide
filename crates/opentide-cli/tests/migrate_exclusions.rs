//! `opentide migrate` through the CLI (#4468): the old Sentinel and Defender
//! exclusions, which `validate` refuses, rewritten into entries it takes.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::env::Env;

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

/// Runs `opentide <argv>` in `ws`: the exit code and stdout.
fn cli(ws: &Path, argv: &[&str]) -> (i32, String) {
    use opentide_cli::logging::Sink;
    use opentide_cli::{Host, run as run_cli};
    let mut err = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(err.clone()));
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
    let env = Env::from_pairs(isolate::env());
    let code = run_cli(&argv, &env, &host, &mut out, &mut err);
    (code, String::from_utf8(out).unwrap())
}

const RULE: &str = r#"name: Suspicious LSASS Access
metadata:
  uuid: ff8bf67e-64dc-460d-b5df-48db643f3560
  schema: rule::1.1
  tlp: amber
detection_model: 04149254-2a5b-4c1e-9f0e-3c1d2b5a6e7f
configurations:
  sentinel:
    query: |
      DeviceProcessEvents
      | where FileName =~ "procdump.exe"
    exclusions:
      # The build agents dump on purpose.
      - query: '| where DeviceName != build'
        reason: Build agents.
        tenant: lab
        let:
          build: build-01
      - query: |
          | where AccountName != "svc"
        reason: The service account.
"#;

fn workspace() -> tempfile::TempDir {
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/vscode-workspace");
    let dir = tempfile::tempdir().unwrap();
    for entry in walkdir::WalkDir::new(&fixtures) {
        let entry = entry.unwrap();
        let to = dir
            .path()
            .join(entry.path().strip_prefix(&fixtures).unwrap());
        if entry.file_type().is_dir() {
            std::fs::create_dir_all(to).unwrap();
        } else {
            std::fs::copy(entry.path(), to).unwrap();
        }
    }
    std::fs::remove_file(dir.path().join("detections/rules/misspelled-tlp.yaml")).unwrap();
    std::fs::write(
        dir.path().join("detections/rules/custom-folder-rule.yaml"),
        RULE,
    )
    .unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\ndeployment = \"MANUAL\"\n",
    )
    .unwrap();
    dir
}

#[test]
fn the_migrated_entries_validate() {
    let dir = workspace();
    let (_, before) = cli(dir.path(), &["--json", "validate"]);
    assert!(before.contains("exclusion_invalid"), "{before}");

    let argv = [
        "--json",
        "migrate",
        "--exclusions-owner",
        "soc",
        "--exclusions-expire-in",
        "90d",
        "--apply",
    ];
    let (code, out) = cli(dir.path(), &argv);
    assert_eq!(code, 0, "{out}");

    let (_, after) = cli(dir.path(), &["--json", "validate"]);
    assert!(!after.contains("\"exclusion_"), "{after}");
}

#[test]
fn an_option_of_migrate_before_a_command_is_refused() {
    let dir = workspace();
    for argv in [
        &["--json", "migrate", "--apply", "vocab-scope"][..],
        &[
            "--json",
            "migrate",
            "--exclusions-owner",
            "soc",
            "vocab-scope",
        ],
        &[
            "--json",
            "migrate",
            "--exclusions-expire-in",
            "3d",
            "carbon-black-report",
        ],
    ] {
        let (code, out) = cli(dir.path(), argv);
        assert_eq!(code, 2, "{out}");
        assert!(out.contains(argv[2]), "{out}");
    }
}
