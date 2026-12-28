//! `cargo xtask bench` end to end: a measured run, its JSON, and the budget
//! check on it. An injected slowdown (`XTASK_BENCH_INJECT_SLEEP_MS`, a sleep
//! inside every measured run's timed window) must make the check fail, and
//! the same run without it must pass: issue #806's acceptance criterion.
//!
//! The command measured is `explain`, on a stand-in `opentide` (a shell
//! script that prints what `opentide --json explain vocab_unknown` prints), so
//! that the test needs neither a release build nor the heavy workspace.
//! `explain` runs through the console script, so the stand-in is `--launcher`.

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
            "--launcher",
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

/// Budgets whose only command is `explain`, with the given run's median as
/// its target.
fn budgets_from(report: &serde_json::Value, path: &Path) {
    let explain = &report["results"][0];
    assert_eq!(explain["id"], "explain");
    assert_eq!(explain["status"], "measured");
    let median = explain["median_s"].as_f64().unwrap();
    let digest = report["workspace_digest"]
        .as_str()
        .expect("a workspace digest");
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
             [baseline]\nengine = \"python\"\noracle = \"opentide 0.23.0\"\nscale = 1\nseed = 20261107\n\
             runs = 3\nwarmup = 0\ndigest = \"{digest}\"\nplatforms = {platforms:?}\n\
             runner = \"this machine\"\ncpu_model = \"{cpu}\"\nsource = \"tests/bench.rs\"\n\n\
             [commands.explain]\nlabel = \"explain\"\ntarget_s = {median}\n\
             target_rss_mib = {rss_mib}\n"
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
    assert_eq!(report["engine"], "rust");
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

    // The slowdown is a function of the target, not a constant: the
    // target is this machine's own measurement, so on a loaded one it can
    // be seconds, and a fixed 300 ms on top of a run that happened to be
    // fast would pass the check. Twice the target plus 300 ms puts the
    // slowed median over `target + 10%` whatever the target was and however
    // fast the slowed run's own work is, because the sleep alone is inside
    // the timed window.
    let target = report["results"][0]["median_s"].as_f64().unwrap();
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "a test duration of seconds, in whole milliseconds"
    )]
    let slowdown_ms = (target * 2000.0).ceil() as u64 + 300;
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
    assert!(stderr.contains("is over the target"), "{stderr}");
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
            "--launcher",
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
fn a_relative_launcher_path_is_resolved_against_the_working_directory() {
    // The commands run in a copy of the workspace; `--launcher ./opentide`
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
            "--launcher",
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
        "--launcher",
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

// Reads /proc (VmHWM): Linux only.
#[cfg(target_os = "linux")]
#[test]
fn a_language_server_that_peaks_below_xtask_is_measured() {
    // #5081: the stub completes the session and peaks below xtask's 64 MiB of
    // test ballast, which a child's `ru_maxrss` would report in its place.
    let dir = scratch("small-lsp");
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
        "--json",
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let peak = report["results"][0]["peak_rss_bytes"]
        .as_u64()
        .unwrap_or_else(|| panic!("no peak RSS: {report}"));
    assert!((1..32 << 20).contains(&peak), "{peak} bytes: {report}");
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

/// `--over` and `--beside`, as bench.yml's two jobs pass a slow time from one
/// machine to another: the exit codes and the file of the first.
#[test]
fn a_time_over_the_last_results_is_compared_on_a_second_machine() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cmd/bench.in");
    let dir = scratch("second-machine");
    let run: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(fixtures.join("pass.json")).unwrap())
            .unwrap();
    // Three results as this run's, but `validate` took 2.5 s and not 3.1 s.
    let mut faster = run.clone();
    faster["results"][0]["median_s"] = 2.5.into();
    let (fast, same) = (dir.join("fast.json"), dir.join("same.json"));
    std::fs::write(
        &fast,
        serde_json::json!([faster, faster, faster]).to_string(),
    )
    .unwrap();
    std::fs::write(&same, serde_json::json!([run, run, run]).to_string()).unwrap();
    let outputs = dir.join("outputs");
    std::fs::write(&outputs, "earlier=1\n").unwrap();
    let bench = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
            .current_dir(&fixtures)
            .arg("bench")
            .args(args)
            .output()
            .expect("run xtask");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (
            output.status.code(),
            text(&output.stdout),
            text(&output.stderr),
        )
    };
    let check = |previous: &Path, more: &[&str]| {
        let previous = previous.to_str().unwrap();
        let args = [
            "--check",
            "budgets.toml",
            "pass.json",
            "--previous",
            previous,
        ];
        bench(&[&args, more].concat())
    };
    let first = ["--over", outputs.to_str().unwrap()];

    assert_eq!(check(&fast, &[]).0, Some(1));
    let (code, _, stderr) = check(&fast, &first);
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stderr.contains("a second machine decides: validate_clean"),
        "{stderr}"
    );
    let written = format!(
        "earlier=1\nover=validate_clean\nbase={}\n",
        run["git_sha"].as_str().unwrap()
    );
    assert_eq!(std::fs::read_to_string(&outputs).unwrap(), written);
    // Nothing over: nothing written.
    assert_eq!(check(&same, &first).0, Some(0));
    assert_eq!(std::fs::read_to_string(&outputs).unwrap(), written);

    // The base commit was as slow there, was faster there, or has no such command.
    let base = |name: &str, report: &serde_json::Value| {
        let path = dir.join(name);
        std::fs::write(&path, report.to_string()).unwrap();
        path.to_str().unwrap().to_owned()
    };
    let beside = |base: &str| bench(&["--beside", "budgets.toml", base, "pass.json"]);
    assert_eq!(beside(&base("as-slow.json", &run)).0, Some(0));
    let (code, stdout, stderr) = beside(&base("faster.json", &faster));
    assert_eq!(code, Some(1), "{stderr}");
    assert!(
        stdout.contains("| validate_clean | 2.500 s | 3.100 s |"),
        "{stdout}"
    );
    assert!(stderr.contains("error: validate_clean took"), "{stderr}");
    let mut fewer = run.clone();
    fewer["results"].as_array_mut().unwrap().pop();
    let (code, _, stderr) = beside(&base("fewer.json", &fewer));
    assert_eq!(code, Some(2), "{stderr}");
    assert!(stderr.contains("same commands"), "{stderr}");
    std::fs::remove_dir_all(dir).unwrap();
}
