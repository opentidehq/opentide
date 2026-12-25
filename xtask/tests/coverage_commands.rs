//! `cargo xtask check-toml-values`, `check-languages` and `coverage` end to end, on scratch repositories and a stand-in for `cargo llvm-cov`: what each prints, what it writes
//! and its exit status (0 passed, 1 failed, 2 could not run).

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "test helpers outside #[test] functions")]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("xtask-cov-{name}-{}", std::process::id()));
    if dir.exists() {
        std::fs::remove_dir_all(&dir).unwrap();
    }
    std::fs::create_dir_all(dir.join("xtask")).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn text(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// `xtask <args>` as `cargo xtask` runs it in the repository `repo` (its `xtask` directory is
/// `CARGO_MANIFEST_DIR`, from which the repository is found).
fn xtask(repo: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_xtask"));
    command
        .args(args)
        .current_dir(repo)
        .env("CARGO_MANIFEST_DIR", repo.join("xtask"));
    command
}

fn real_xtask(args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_xtask"));
    command
        .args(args)
        .env("CARGO_MANIFEST_DIR", env!("CARGO_MANIFEST_DIR"));
    command.output().unwrap()
}

#[test]
fn the_toml_value_check_passes_on_this_repository() {
    let output = real_xtask(&["check-toml-values"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(
        String::from_utf8_lossy(&output.stdout).starts_with("check-toml-values: "),
        "{}",
        text(&output)
    );
}

#[test]
fn the_toml_value_check_fails_on_a_use_outside_the_listed_modules() {
    let repo = scratch("toml-bad");
    write(
        &repo.join("crates/x/src/lib.rs"),
        "pub fn f(v: &toml::Value) -> bool { v.is_table() }\n",
    );
    let output = xtask(&repo, &["check-toml-values"]).output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(text(&output).contains("error: "), "{}", text(&output));
    assert!(
        text(&output).contains("check-toml-values: "),
        "{}",
        text(&output)
    );
}

#[test]
fn the_toml_value_check_cannot_run_outside_a_repository() {
    let repo = scratch("toml-none");
    let output = xtask(&repo, &["check-toml-values"]).output().unwrap();
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("run it from the repository"),
        "{}",
        text(&output)
    );
}

#[test]
fn the_language_check_passes_on_this_repository() {
    let output = real_xtask(&["check-languages"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(
        String::from_utf8_lossy(&output.stdout).starts_with("check-languages: "),
        "{}",
        text(&output)
    );
}

#[test]
fn the_language_check_fails_on_a_repository_missing_every_artefact() {
    let repo = scratch("lang-bad");
    write(&repo.join("crates/opentide-core/src/lib.rs"), "");
    let output = xtask(&repo, &["check-languages"]).output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("check-languages: "),
        "{}",
        text(&output)
    );
    assert!(text(&output).contains("violation(s)"), "{}", text(&output));
}

#[test]
fn the_language_check_cannot_run_outside_a_repository() {
    let repo = scratch("lang-none");
    let output = xtask(&repo, &["check-languages"]).output().unwrap();
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("no crates/opentide-core/src/lib.rs under"),
        "{}",
        text(&output)
    );
}

const LCOV: &str =
    "SF:{root}/crates/kql/src/lib.rs\nDA:3,2\nDA:4,2\nDA:5,0\nDA:6,1\nDA:9,7\nend_of_record\n";

/// A scratch workspace with `kql` and the harness, and a `cargo` that answers `metadata` and
/// `llvm-cov` (logging each call, writing what `report` is asked to).
struct Workspace {
    dir: PathBuf,
}

impl Workspace {
    fn new(name: &str) -> Self {
        let dir = scratch(name);
        let root = dir.join("root");
        let here = dir.display();
        let lcov = LCOV.replace("{root}", &root.display().to_string());
        write(&dir.join("lcov.txt"), &lcov);
        write(
            &dir.join("summary.json"),
            &format!(
                r#"{{"type":"llvm.coverage.json.export","version":"2.0.1","data":[{{"files":[{{"filename":"{}/crates/kql/src/lib.rs","summary":{{"lines":{{"count":5,"covered":4,"percent":80.0}}}}}}],"totals":{{}}}}]}}"#,
                root.display()
            ),
        );
        write(
            &dir.join("metadata.json"),
            &format!(
                r#"{{"packages":[{{"id":"kql 0.1.0","name":"kql","manifest_path":"{r}/crates/kql/Cargo.toml","dependencies":[]}},{{"id":"opentide-fuzz 0.1.0","name":"opentide-fuzz","manifest_path":"{r}/crates/opentide-fuzz/Cargo.toml","dependencies":[]}}],"workspace_members":["kql 0.1.0","opentide-fuzz 0.1.0"],"workspace_root":"{r}"}}"#,
                r = root.display()
            ),
        );
        std::fs::create_dir_all(root.join("xtask")).unwrap();
        let script = dir.join("cargo");
        let body = format!(
            "#!/bin/sh\n\
             if [ \"$1\" = metadata ]; then cat '{here}/metadata.json'; exit 0; fi\n\
             echo \"$* target=$OPENTIDE_FUZZ_TARGET corpus=$OPENTIDE_FUZZ_CORPUS pwd=$(pwd)\" >> '{here}/llvm-cov.log'\n\
             [ \"$1\" = llvm-cov ] || exit 9\n\
             [ \"$2\" = nextest ] && [ -e '{here}/replay-fails' ] && exit 1\n\
             if [ \"$2\" = report ]; then\n\
               out=\n\
               prev=\n\
               for a in \"$@\"; do [ \"$prev\" = --output-path ] && out=$a; prev=$a; done\n\
               case \"$3\" in\n\
                 --lcov) cp '{here}/lcov.txt' \"$out\";;\n\
                 --json) cp '{here}/summary.json' \"$out\";;\n\
               esac\n\
             fi\n\
             exit 0\n"
        );
        let mut child = Command::new("/bin/sh")
            .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh"])
            .arg(&script)
            .stdin(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        std::io::Write::write_all(&mut child.stdin.take().unwrap(), body.as_bytes()).unwrap();
        assert!(child.wait().unwrap().success());
        Self { dir }
    }

    fn fuzz(&self, extra: &[&str]) -> Output {
        let out = self.dir.join("out");
        let mut command = xtask(&self.dir.join("root"), &["coverage", "fuzz", "--out"]);
        command
            .arg(&out)
            .args(extra)
            .env("CARGO", self.dir.join("cargo"));
        command.output().unwrap()
    }

    fn log(&self) -> String {
        std::fs::read_to_string(self.dir.join("llvm-cov.log")).unwrap_or_default()
    }
}

#[test]
fn coverage_fuzz_replays_each_target_then_every_target_and_writes_the_reach() {
    let ws = Workspace::new("fuzz");
    let out = ws.dir.join("out");
    // A map of a target since removed, and a run before this one, must not sit beside this run's.
    write(&out.join("reach-by-target/gone.json"), "{}");
    let output = ws.fuzz(&["--target", "kql"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        stdout.contains(&format!(
            "coverage fuzz: wrote {}/reach.json and 1 per-target maps under {}/reach-by-target",
            out.display(),
            out.display()
        )),
        "{stdout}"
    );
    assert!(stdout.contains("  kql: 4 / 5 lines"), "{stdout}");
    assert!(!out.join("reach-by-target/gone.json").exists());
    assert!(out.join("reach-by-target/kql.json").is_file());
    let reach = std::fs::read_to_string(out.join("reach.json")).unwrap();
    assert!(reach.contains("\"reached\": 4"), "{reach}");
    assert!(reach.contains("crates/kql/src/lib.rs"), "{reach}");
    let log = ws.log();
    let calls: Vec<&str> = log
        .lines()
        .map(|line| line.split(" target=").next().unwrap())
        .collect();
    let nextest = "llvm-cov nextest --no-report --package opentide-fuzz --test replay";
    // The target's replay keeps its own two tests only (#3096); the all-target replay runs the whole binary.
    let nextest_kql = format!("{nextest} -E test(=kql_saved) | test(=kql_random)");
    assert_eq!(
        calls,
        [
            "llvm-cov clean --workspace",
            &nextest_kql,
            &format!(
                "llvm-cov report --lcov --output-path {}/replay.lcov",
                out.display()
            ),
            "llvm-cov clean --profraw-only",
            nextest,
            &format!(
                "llvm-cov report --json --summary-only --output-path {}/replay-summary.json",
                out.display()
            ),
            &format!(
                "llvm-cov report --lcov --output-path {}/replay.lcov",
                out.display()
            ),
        ],
        "{log}"
    );
    let targets: Vec<&str> = log
        .lines()
        .filter(|line| line.contains(" nextest "))
        .map(|line| {
            line.split("target=")
                .nth(1)
                .unwrap()
                .split(' ')
                .next()
                .unwrap()
        })
        .collect();
    assert_eq!(targets, ["kql", ""], "one target, then every target");
    assert!(
        log.lines()
            .all(|l| l.contains(&format!("pwd={}/root", ws.dir.display()))),
        "run in the workspace root: {log}"
    );
}

#[test]
fn coverage_fuzz_without_a_previous_run_creates_its_folders() {
    let ws = Workspace::new("fuzz-fresh");
    let output = ws.fuzz(&["--target", "kql"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(ws.dir.join("out/reach-by-target/kql.json").is_file());
}

#[test]
fn coverage_fuzz_takes_a_grown_corpus_that_exists_and_refuses_one_that_does_not() {
    let ws = Workspace::new("fuzz-corpus");
    let corpus = ws.dir.join("grown");
    std::fs::create_dir_all(&corpus).unwrap();
    let output = ws.fuzz(&["--target", "kql", "--corpus", corpus.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let canonical = std::fs::canonicalize(&corpus).unwrap();
    assert!(
        ws.log()
            .contains(&format!("corpus={}", canonical.display())),
        "{}",
        ws.log()
    );
    let output = ws.fuzz(&["--corpus", ws.dir.join("typo").to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("which is not a directory"),
        "{}",
        text(&output)
    );
}

#[test]
fn coverage_fuzz_refuses_a_target_that_does_not_exist() {
    let ws = Workspace::new("fuzz-unknown");
    let output = ws.fuzz(&["--target", "no_such_target"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("no fuzz target called `no_such_target`"),
        "{}",
        text(&output)
    );
    assert!(ws.log().is_empty(), "nothing ran: {}", ws.log());
}

#[test]
fn coverage_fuzz_stops_when_a_replay_fails() {
    let ws = Workspace::new("fuzz-fails");
    write(&ws.dir.join("replay-fails"), "");
    let output = ws.fuzz(&["--target", "kql"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains(
            "`cargo llvm-cov nextest --no-report --package opentide-fuzz --test replay -E test(=kql_saved) | test(=kql_random)` failed"
        ),
        "{}",
        text(&output)
    );
    assert!(!ws.dir.join("out/reach.json").exists());
}

#[test]
fn coverage_gaps_lists_what_the_suite_reaches_and_the_replay_does_not() {
    let ws = Workspace::new("gaps");
    let output = ws.fuzz(&["--target", "kql"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let root = ws.dir.join("root");
    // The suite runs lines 3 to 6 and 9 of lib.rs, and all of b.rs; the replay reached 3, 4, 6 and 9.
    let suite = ws.dir.join("suite.lcov");
    write(
        &suite,
        &format!(
            "SF:{r}/crates/kql/src/lib.rs\nDA:3,1\nDA:4,1\nDA:5,1\nDA:6,1\nDA:9,1\nend_of_record\n\
             SF:{r}/crates/kql/src/b.rs\nDA:1,1\nDA:2,1\nDA:3,1\nend_of_record\n",
            r = root.display()
        ),
    );
    let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(["coverage", "gaps", "--reach"])
        .arg(ws.dir.join("out/reach.json"))
        .arg("--suite")
        .arg(&suite)
        .args(["--metadata"])
        .arg(ws.dir.join("metadata.json"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("`kql`"), "{stdout}");
    assert!(
        stdout.contains("| `crates/kql/src/b.rs` | 3 | 3 | 0 |"),
        "{stdout}"
    );
    assert!(
        stdout.contains("| `crates/kql/src/lib.rs` | 1 | 5 | 4 |"),
        "{stdout}"
    );
}

/// `src/lib.rs` of the measured crate: line 3 is behind a reason, line 5 is not.
const MEASURED: &str = "pub fn f(x: u8) -> u8 {
    // uncovered(unreachable): the caller refuses all but 1
    if x == 0 { return 9; }
    if x == 2 {
        return 8;
    }
    x
}
";

/// A git repository with the one crate `measured`, at its first commit, and its LCOV report.
fn measured_repository(name: &str) -> PathBuf {
    let repo = scratch(name);
    write(
        &repo.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/measured\"]\nresolver = \"3\"\n",
    );
    write(
        &repo.join("crates/measured/Cargo.toml"),
        "[package]\nname = \"measured\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
    );
    write(&repo.join("crates/measured/src/lib.rs"), "");
    write(&repo.join("src/opentide/__init__.py"), "x = 1\n");
    write(
        &repo.join("xtask/coverage.toml"),
        "[floor]\nmeasured = 80\n\n[reasons]\nmeasured = 1\n",
    );
    git(&repo, &["init", "-q"]);
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "base"]);
    write(&repo.join("crates/measured/src/lib.rs"), MEASURED);
    write(
        &repo.join("lcov.info"),
        "SF:/ci/crates/measured/src/lib.rs\nDA:1,1\nDA:3,0\nDA:4,1\nDA:5,0\nDA:6,1\nDA:7,1\nend_of_record\n",
    );
    repo
}

fn git(repo: &Path, args: &[&str]) {
    let output = Command::new("git")
        .arg("-C")
        .arg(repo)
        .args(["-c", "user.name=t", "-c", "user.email=t@t"])
        .args(["-c", "commit.gpgsign=false"])
        .args(args)
        // A git hook running the tests exports these: they win over `-C`.
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .output()
        .unwrap();
    assert!(output.status.success(), "git {args:?}: {}", text(&output));
}

const COUNTS: [&str; 4] = ["--lcov", "lcov.info", "--measured-in", "/ci"];

#[test]
fn coverage_gate_holds_a_crate_to_its_floor() {
    let repo = measured_repository("gate");
    let gate = || {
        let mut command = xtask(&repo, &["coverage", "gate"]);
        command.args(COUNTS).output().unwrap()
    };
    let output = gate();
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let row = "| `measured` | 5 | 3 | 1 | 1 | 80.00% | 80% | pass |";
    assert!(text(&output).contains(row), "{}", text(&output));
    assert!(
        !text(&output).contains("that no test runs"),
        "{}",
        text(&output)
    );

    let list = |name: &str| {
        let mut command = xtask(&repo, &["coverage", "gate", "--list", name]);
        command.args(COUNTS).output().unwrap()
    };
    let output = list("measured");
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(
        String::from_utf8_lossy(&output.stdout).ends_with(
            "\n## Lines of `measured` that no test runs\n\n- crates/measured/src/lib.rs: 5\n"
        ),
        "{}",
        text(&output)
    );
    let output = list("gone");
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));

    write(
        &repo.join("xtask/coverage.toml"),
        "[floor]\nmeasured = 81\n",
    );
    let output = gate();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let error = "error: `measured` is below its floor of 81%: 1 of its lines";
    assert!(text(&output).contains(error), "{}", text(&output));

    write(&repo.join("xtask/coverage.toml"), "[floor]\ngone = 81\n");
    let output = gate();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("coverage: 1 error(s) in the policy"),
        "{}",
        text(&output)
    );
}

#[test]
fn coverage_new_fails_on_an_added_line_no_test_runs() {
    let repo = measured_repository("new");
    let new = |base: &str| {
        let mut command = xtask(&repo, &["coverage", "new", "--base", base]);
        command.args(COUNTS).output().unwrap()
    };
    let output = new("HEAD");
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let said = text(&output);
    assert!(
        said.contains(
            "coverage new: 5 added lines of code: 3 ran in a test, 1 have a reason, 1 have \
             neither\nerror: crates/measured/src/lib.rs: no test runs line 5\n"
        ),
        "{said}"
    );

    // Committed, and only indented and moved since: nothing is new.
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "measured"]);
    write(
        &repo.join("crates/measured/src/lib.rs"),
        &MEASURED.replace("        return 8", "            return 8"),
    );
    let output = new("HEAD");
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(text(&output).contains("0 added lines"), "{}", text(&output));

    // A file git does not track yet is new in whole, and so is one that no `mod` declares.
    let orphan = repo.join("crates/measured/src/é more.rs");
    write(&orphan, "struct A;\n");
    let output = new("HEAD");
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(
        text(&output).contains("note: no line of crates/measured/src/é more.rs was measured"),
        "{}",
        text(&output)
    );
    write(&orphan, "fn f() {}\n");
    let output = new("HEAD");
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("error: crates/measured/src/é more.rs has functions"),
        "{}",
        text(&output)
    );
    std::fs::remove_file(&orphan).unwrap();

    let output = new("no-such-revision");
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("git diff no-such-revision: "),
        "{}",
        text(&output)
    );
}

#[test]
fn coverage_new_finds_each_files_lines_whatever_git_is_set_to() {
    let repo = measured_repository("git-settings");
    // Two hunks a line apart in the first file, a NUL byte and a move in the second.
    let first = repo.join("crates/measured/src/a.rs");
    write(&first, "a\nb\nc\n");
    write(&repo.join("crates/measured/src/old.rs"), "x\ny\nz\nv\nw\n");
    write(
        &repo.join(".gitattributes"),
        "crates/measured/src/lib.rs -diff\n",
    );
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "measured"]);
    write(&first, "a1\nb\nc1\n");
    std::fs::rename(
        repo.join("crates/measured/src/old.rs"),
        repo.join("crates/measured/src/new.rs"),
    )
    .unwrap();
    git(&repo, &["add", "."]);
    write(
        &repo.join("crates/measured/src/lib.rs"),
        &MEASURED.replace("return 8", "return \"\0\".len() as u8"),
    );
    git(&repo, &["config", "diff.interHunkContext", "5"]);
    git(&repo, &["config", "diff.noprefix", "true"]);
    git(&repo, &["config", "diff.renames", "false"]);
    git(&repo, &["config", "diff.external", "false"]);
    let mut command = xtask(&repo, &["coverage", "new", "--base", "HEAD"]);
    command.args(COUNTS).env("GIT_DIFF_OPTS", "-u3");
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let said = text(&output);
    assert!(
        said.contains(
            "coverage new: 1 added lines of code: 0 ran in a test, 0 have a reason, 1 have \
             neither\nnote: no line of crates/measured/src/a.rs was measured: it has no function, \
             or none compiled here\nerror: crates/measured/src/lib.rs: no test runs line 5\n"
        ),
        "{said}"
    );
}

#[test]
fn coverage_new_names_a_crate_the_counts_leave_out_and_does_not_judge_it() {
    let repo = measured_repository("left-out");
    let new = |name: &str| {
        let mut command = xtask(&repo, &["coverage", "new", "--base", "HEAD"]);
        command
            .args(COUNTS)
            .args(["--not-measured", name])
            .output()
            .unwrap()
    };
    let output = new("measured");
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let said = text(&output);
    assert!(said.contains("coverage new: 0 added lines"), "{said}");
    assert!(
        said.contains("note: measured: these counts leave its tests out"),
        "{said}"
    );

    // Named for the crate that adds a line only.
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "measured"]);
    let output = new("measured");
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(!text(&output).contains("note:"), "{}", text(&output));

    // A crate that was renamed would be judged again, or never.
    let output = new("mesured");
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("--not-measured mesured: no such crate in the workspace"),
        "{}",
        text(&output)
    );
}

#[test]
fn coverage_new_refuses_counts_older_than_the_code() {
    let repo = measured_repository("stale");
    let lcov = repo.join("lcov.info");
    let here = std::fs::read_to_string(&lcov)
        .unwrap()
        .replace("/ci", &repo.canonicalize().unwrap().to_string_lossy());
    write(&lcov, &here);
    let source = std::fs::File::options()
        .append(true)
        .open(repo.join("crates/measured/src/lib.rs"))
        .unwrap();
    let counted = std::fs::metadata(&lcov).unwrap().modified().unwrap();
    let second = std::time::Duration::from_secs(1);
    let new = || {
        let mut command = xtask(&repo, &["coverage", "new", "--base", "HEAD"]);
        command.args(["--lcov", "lcov.info"]).output().unwrap()
    };
    source.set_modified(counted + second).unwrap();
    let output = new();
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("lcov.info: run the tests again"),
        "{}",
        text(&output)
    );
    source.set_modified(counted - second).unwrap();
    let output = new();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("no test runs line 5"),
        "{}",
        text(&output)
    );
}

#[test]
fn coverage_new_and_reasons_judge_nothing_by_a_policy_with_a_mistake() {
    let repo = measured_repository("policy");
    write(&repo.join("xtask/coverage.toml"), "[floor]\ngone = 81\n");
    let mut new = xtask(&repo, &["coverage", "new", "--base", "HEAD"]);
    new.args(COUNTS);
    for mut command in [new, xtask(&repo, &["coverage", "reasons"])] {
        let output = command.output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{}", text(&output));
        assert!(output.stdout.is_empty(), "{}", text(&output));
        assert!(
            text(&output).contains("coverage: 1 error(s) in the policy"),
            "{}",
            text(&output)
        );
    }
}

#[test]
fn coverage_reasons_holds_the_number_and_lowers_it_on_request() {
    let repo = measured_repository("reasons");
    let policy = repo.join("xtask/coverage.toml");
    let reasons = |more: &[&str]| {
        let mut command = xtask(&repo, &["coverage", "reasons"]);
        command.args(more).output().unwrap()
    };
    let output = reasons(&[]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "coverage reasons: 1 reasons why code cannot run (1 unreachable)\n"
    );

    write(
        &policy,
        "[floor]\nmeasured = 80\n\n[reasons]\nmeasured = 3\n",
    );
    let output = reasons(&[]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(text(&output).contains("lower it"), "{}", text(&output));
    let output = reasons(&["--lower"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(
        std::fs::read_to_string(&policy).unwrap(),
        "[floor]\nmeasured = 80\n\n[reasons]\nmeasured = 1\n"
    );

    // It never raises one.
    write(&policy, "");
    let output = reasons(&["--lower"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert_eq!(std::fs::read_to_string(&policy).unwrap(), "");
}
