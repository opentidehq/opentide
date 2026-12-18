//! `cargo xtask bench` end to end: a measured run, its JSON, and the budget
//! check on it. An injected slowdown (`XTASK_BENCH_INJECT_SLEEP_MS`, a sleep
//! inside every measured run's timed window) must make the check fail, and
//! the same run without it must pass: issue #806's acceptance criterion.
//!
//! The command measured is `explain`, on a stand-in `opentide` (a shell
//! script that prints what `opentide --json explain vocab_unknown` prints), so
//! that the test needs neither the oracle nor the heavy workspace.

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "test helpers outside #[test] functions"
)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("xtask-bench-{name}-{}", std::process::id()));
    if dir.exists() {
        std::fs::remove_dir_all(&dir).unwrap();
    }
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn fake_opentide(dir: &Path) -> PathBuf {
    let path = dir.join("opentide");
    xtask::script::write_executable(
        &path,
        // 64 MiB of ballast (dd's buffer): a real command peaks above
        // xtask's own RSS, and the bench refuses one that does not.
        "#!/bin/sh\n\
         dd if=/dev/zero of=/dev/null bs=64M count=1 2>/dev/null\n\
         printf '%s\\n' '{\"code\":\"vocab_unknown\",\"ok\":true,\"exit_code\":0}'\n",
    )
    .unwrap();
    path
}

fn xtask(args: &[&str], inject_ms: Option<u64>) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_xtask"));
    command
        .args(args)
        .env_remove("XTASK_BENCH_INJECT_SLEEP_MS")
        .env_remove("XTASK_BENCH_TEST_BALLAST_MIB")
        .env_remove("BASE_BRANCH");
    if let Some(ms) = inject_ms {
        command.env("XTASK_BENCH_INJECT_SLEEP_MS", ms.to_string());
    }
    command.output().expect("run xtask")
}

/// `xtask` holding 64 MiB of ballast (`XTASK_BENCH_TEST_BALLAST_MIB`): its
/// own resident memory, the floor the RSS guard enforces, is then above any
/// small stand-in's peak on every runner.
#[cfg(target_os = "linux")]
fn xtask_with_ballast(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(args)
        .env_remove("XTASK_BENCH_INJECT_SLEEP_MS")
        .env("XTASK_BENCH_TEST_BALLAST_MIB", "64")
        .output()
        .expect("run xtask")
}

fn bench(opentide: &Path, out: &Path, inject_ms: Option<u64>) -> serde_json::Value {
    let output = xtask(
        &[
            "bench",
            "--only",
            "explain",
            "--opentide",
            opentide.to_str().unwrap(),
            "--runs",
            "3",
            "--warmup",
            "0",
            "--json",
            "--out",
            out.to_str().unwrap(),
        ],
        inject_ms,
    );
    assert!(
        output.status.success(),
        "bench failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let printed: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let written: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(out).unwrap()).unwrap();
    assert_eq!(printed, written, "--json and --out disagree");
    written
}

/// Budgets whose only command is `explain`, with the given run as the
/// oracle baseline.
fn budgets_from(report: &serde_json::Value, path: &Path) {
    let explain = &report["results"][0];
    assert_eq!(explain["id"], "explain");
    assert_eq!(explain["status"], "measured");
    let median = explain["median_s"].as_f64().unwrap();
    let oracle = report["oracle"].as_str().unwrap();
    let digest = report["workspace_digest"]
        .as_str()
        .expect("a workspace digest");
    // Where the CPU model is unknown, the baseline's CPU is another one: the
    // slowdown must still fail, against the cross-CPU ceiling.
    let cpu = report["host"]["cpu_model"]
        .as_str()
        .unwrap_or("an unknown CPU");
    #[expect(clippy::cast_precision_loss, reason = "a test RSS")]
    let rss_mib = explain["peak_rss_bytes"].as_u64().unwrap() as f64 / (1024.0 * 1024.0);
    let platforms = xtask::bench::oracle::ORACLE_PLATFORMS;
    std::fs::write(
        path,
        format!(
            "schema_version = 1\n\n\
             [policy]\nregression = 0.10\nnoise_floor_s = 0.03\nnoise_floor_rss_mib = 2.0\ncross_cpu_regression = 0.5\n\n\
             [baseline]\nengine = \"python\"\noracle = \"{oracle}\"\nscale = 1\nseed = 20261107\n\
             runs = 3\nwarmup = 0\ndigest = \"{digest}\"\nplatforms = {platforms:?}\n\
             runner = \"this machine\"\ncpu_model = \"{cpu}\"\nsource = \"tests/bench.rs\"\n\n\
             [commands.explain]\nlabel = \"explain\"\nbaseline_s = {median}\n\
             baseline_rss_mib = {rss_mib}\ntarget_s = 0.03\n"
        ),
    )
    .unwrap();
}

#[test]
fn an_injected_slowdown_fails_the_budget_check_and_the_same_run_without_it_passes() {
    let dir = scratch("slowdown");
    let opentide = fake_opentide(&dir);

    let normal = dir.join("normal.json");
    let report = bench(&opentide, &normal, None);
    assert_eq!(report["engine"], "python");
    assert_eq!(report["runs"], 3);
    assert_eq!(
        report["results"][0]["samples_s"].as_array().unwrap().len(),
        3
    );
    assert!(report["results"][0]["peak_rss_bytes"].as_u64().unwrap() > 0);
    let budgets = dir.join("budgets.toml");
    budgets_from(&report, &budgets);

    // The run the budgets were taken from passes them.
    let output = xtask(
        &[
            "bench",
            "--check",
            budgets.to_str().unwrap(),
            normal.to_str().unwrap(),
        ],
        None,
    );
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // The slowdown is a function of the baseline, not a constant: the
    // baseline is this machine's own measurement, so on a loaded one it can
    // be seconds, and a fixed 300 ms on top of a run that happened to be
    // fast would pass the check. Twice the baseline median plus 300 ms puts
    // the slowed median over `baseline + max(10% of baseline, noise floor)`
    // whatever the baseline was and however fast the slowed run's own work
    // is, because the sleep alone is inside the timed window.
    let baseline_median = report["results"][0]["median_s"].as_f64().unwrap();
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "a test duration of seconds, in whole milliseconds"
    )]
    let slowdown_ms = (baseline_median * 2000.0).ceil() as u64 + 300;
    let slowed = dir.join("slowed.json");
    let report = bench(&opentide, &slowed, Some(slowdown_ms));
    let median = report["results"][0]["median_s"].as_f64().unwrap();
    #[expect(clippy::cast_precision_loss, reason = "a test duration")]
    let slept = slowdown_ms as f64 / 1000.0;
    assert!(
        median >= slept,
        "the injected sleep is not in the timed window: {median}"
    );
    assert!(
        report["results"][0]["note"]
            .as_str()
            .unwrap()
            .contains("XTASK_BENCH_INJECT_SLEEP_MS"),
        "{report}"
    );

    let summary = dir.join("summary.md");
    let output = xtask(
        &[
            "bench",
            "--check",
            budgets.to_str().unwrap(),
            slowed.to_str().unwrap(),
            "--previous",
            normal.to_str().unwrap(),
            "--summary",
            summary.to_str().unwrap(),
        ],
        None,
    );
    assert_eq!(
        output.status.code(),
        Some(1),
        "the slowdown passed the check"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("explain: median"), "{stderr}");
    assert!(stderr.contains("against the oracle baseline"), "{stderr}");
    let summary = std::fs::read_to_string(summary).unwrap();
    // One previous result alone is advice: the table names it, stderr does not.
    assert!(
        summary.contains("advisory, not failed")
            && summary.contains("against the last base-branch result"),
        "{summary}"
    );
    assert!(summary.contains("FAILED"), "{summary}");
    assert!(summary.contains("| explain (`explain`) |"), "{summary}");

    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_command_that_fails_is_not_measured() {
    // A stand-in that exits 1: a benchmark of a command that failed early
    // would measure nothing, so the run stops with exit status 2.
    let dir = scratch("failure");
    let opentide = dir.join("opentide");
    xtask::script::write_executable(&opentide, "#!/bin/sh\necho '{\"exit_code\":1}'\nexit 1\n")
        .unwrap();
    let output = xtask(
        &[
            "bench",
            "--only",
            "explain",
            "--opentide",
            opentide.to_str().unwrap(),
            "--runs",
            "1",
            "--warmup",
            "0",
        ],
        None,
    );
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("exited 1, not [0]"), "{stderr}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_relative_opentide_path_is_resolved_against_the_working_directory() {
    // The commands run in a copy of the workspace; `--opentide ./opentide`
    // must still name the file next to where xtask was started.
    let dir = scratch("relative");
    fake_opentide(&dir);
    let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .current_dir(&dir)
        .env("CARGO_MANIFEST_DIR", env!("CARGO_MANIFEST_DIR"))
        .env_remove("XTASK_BENCH_INJECT_SLEEP_MS")
        .args([
            "bench",
            "--only",
            "explain",
            "--opentide",
            "./opentide",
            "--runs",
            "1",
            "--warmup",
            "0",
            "--json",
        ])
        .output()
        .expect("run xtask");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::remove_dir_all(dir).unwrap();
}

// The floor and its guard read /proc (VmHWM, clear_refs): Linux only.
#[cfg(target_os = "linux")]
#[test]
fn a_command_whose_peak_rss_cannot_be_told_from_xtasks_is_refused() {
    // A stand-in `opentide` without ballast peaks below xtask's own RSS
    // (64 MiB of test ballast): what wait4 reports may be xtask's, so the
    // run stops (exit 2).
    let dir = scratch("floor-cli");
    let opentide = dir.join("opentide");
    xtask::script::write_executable(
        &opentide,
        "#!/bin/sh\nprintf '%s\\n' '{\"code\":\"vocab_unknown\",\"ok\":true,\"exit_code\":0}'\n",
    )
    .unwrap();
    let output = xtask_with_ballast(&[
        "bench",
        "--only",
        "explain",
        "--opentide",
        opentide.to_str().unwrap(),
        "--runs",
        "1",
        "--warmup",
        "0",
    ]);
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("does not exceed xtask's own"), "{stderr}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// A language server in `sh` that answers just enough: `initialize`, the
/// first diagnostics for the opened document, `shutdown` and `exit`. A shell
/// (with its `dd`, `tr` and `sed` children) peaks far below xtask's own RSS.
#[cfg(target_os = "linux")]
const STUB_SERVER: &str = r#"#!/bin/sh
send() { printf 'Content-Length: %d\r\n\r\n%s' "${#1}" "$1"; }
while :; do
  len=
  while IFS= read -r line; do
    line=$(printf '%s' "$line" | tr -d '\r')
    [ -z "$line" ] && break
    case $line in Content-Length:*) len=${line#Content-Length: } ;; esac
  done
  [ -z "$len" ] && exit 0
  body=$(dd bs=1 count="$len" 2>/dev/null)
  case $body in
    *'"method":"initialize"'*) send '{"jsonrpc":"2.0","id":1,"result":{"capabilities":{}}}' ;;
    *'"method":"textDocument/didOpen"'*)
      uri=$(printf '%s' "$body" | sed 's/.*"uri":"\([^"]*\)".*/\1/')
      send "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{\"uri\":\"$uri\",\"diagnostics\":[]}}" ;;
    *'"method":"shutdown"'*) send '{"jsonrpc":"2.0","id":2,"result":null}' ;;
    *'"method":"exit"'*) exit 0 ;;
  esac
done
"#;

// The floor and its guard read /proc (VmHWM, clear_refs): Linux only.
#[cfg(target_os = "linux")]
#[test]
fn a_language_server_whose_peak_rss_cannot_be_told_from_xtasks_is_refused() {
    // The stub completes the session (first diagnostics, shutdown, exit 0)
    // and peaks below xtask's 64 MiB of test ballast, so the only thing that
    // can stop the run is the RSS guard.
    let dir = scratch("floor-lsp");
    let server = dir.join("server");
    xtask::script::write_executable(&server, STUB_SERVER).unwrap();
    let workspace = dir.join("workspace");
    std::fs::create_dir_all(workspace.join("objects/rules")).unwrap();
    std::fs::write(workspace.join("objects/rules/a.yaml"), "name: a\n").unwrap();
    let output = xtask_with_ballast(&[
        "bench",
        "--engine",
        "rust",
        "--only",
        "lsp_first_diagnostics",
        "--lsp",
        server.to_str().unwrap(),
        "--workspace",
        workspace.to_str().unwrap(),
        "--runs",
        "1",
        "--warmup",
        "0",
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("does not exceed xtask's own"), "{stderr}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// A relative miss names the branch it was measured against: bench.yml's
/// `BASE_BRANCH`, whatever it is set to, never a branch written into the
/// message.
#[test]
fn a_regression_names_the_base_branch() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cmd/bench.in");
    let check = |base: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_xtask"));
        command
            .current_dir(&fixtures)
            .args([
                "bench",
                "--check",
                "budgets.toml",
                "slow.json",
                "--previous",
                "development.json",
            ])
            .env_remove("BASE_BRANCH");
        if let Some(base) = base {
            command.env("BASE_BRANCH", base);
        }
        let output = command.output().expect("run xtask");
        assert_eq!(output.status.code(), Some(1));
        // The failures are the oracle baseline's; the last result alone is
        // advisory (#3733), named in the table.
        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    let named = check(Some("train/1.1"));
    assert!(
        named.contains("against the last train/1.1 result"),
        "{named}"
    );
    assert!(!named.contains("development result"), "{named}");
    let unnamed = check(None);
    assert!(
        unnamed.contains("against the last base-branch result"),
        "{unnamed}"
    );
}
