//! `cargo run -p xtask-verus` end to end, on a copy of this workspace's pin, manifest and lock
//! and a stand-in `cargo` (`metadata` and `verus focus`): the exit status is the verdict (0 every
//! proof holds, 1 one failed, the pin disagrees or a crate is past its budget, 2 it could not run)
//! and what the run prints says which.

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "test helpers outside #[test] functions"
)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Writes an executable from a `/bin/sh` child, so that no fork of this process holds the file
/// open for writing when it is run (the "text file busy" of a script written and run at once).
fn write_executable(path: &Path, text: &str) {
    use std::io::Write as _;
    let mut child = Command::new("/bin/sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(path)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}

struct Fake {
    dir: PathBuf,
}

impl Fake {
    fn new(name: &str) -> Self {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("xtask-verus-{name}-{}", std::process::id()));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        let root = dir.join("root");
        std::fs::create_dir_all(root.join("xtask")).unwrap();
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        let real = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        for file in ["xtask/verus.toml", "Cargo.toml", "Cargo.lock"] {
            std::fs::copy(real.join(file), root.join(file)).unwrap();
        }
        let pin = xtask_verus::Pin::read(&root).unwrap();
        // The crates the pin splits in parts: the run reads their modules.
        std::fs::create_dir_all(root.join("crates")).unwrap();
        for name in pin.parts.keys() {
            std::os::unix::fs::symlink(
                real.join("crates").join(name),
                root.join("crates").join(name),
            )
            .unwrap();
        }
        let packages: Vec<_> = pin
            .crates
            .verified
            .iter()
            .map(|name| serde_json::json!({"name": name, "metadata": {"verus": {"verify": true}}}))
            .collect();
        let metadata = serde_json::json!({
            "workspace_root": root.display().to_string(),
            "packages": packages,
        });
        std::fs::write(dir.join("metadata.json"), metadata.to_string()).unwrap();
        let here = dir.display();
        // `metadata` prints the workspace (and fails after printing it when `metadata-fails`
        // exists); `verus` logs its arguments and environment, writes a timing report under its
        // `--target-dir` (every crate takes `seconds` seconds), prints `reports.json` on its
        // standard output and `verus-says` on the other, and exits with `verus-status`.
        write_executable(
            &dir.join("bin/cargo"),
            &format!(
                "#!/bin/sh\n\
                 case \"$1\" in\n\
                 metadata) cat '{here}/metadata.json'\n\
                   [ -e '{here}/metadata-fails' ] && exit 1\n\
                   exit 0;;\n\
                 verus)\n\
                   echo \"$*\" >> '{here}/verus.log'\n\
                   echo \"RUSTUP_TOOLCHAIN=$RUSTUP_TOOLCHAIN CARGO=${{CARGO-unset}}\" >> '{here}/verus.log'\n\
                   pwd >> '{here}/verus.log'\n\
                   prev=\n\
                   for a in \"$@\"; do [ \"$prev\" = --target-dir ] && target=$a; prev=$a; done\n\
                   mkdir -p \"$target/cargo-timings\"\n\
                   cp '{here}/report.html' \"$target/cargo-timings/cargo-timing.html\"\n\
                   cat '{here}/reports.json' 2>/dev/null\n\
                   cat verification 2>/dev/null\n\
                   cat '{here}/verus-says' >&2 2>/dev/null\n\
                   exit \"$(cat '{here}/verus-status' 2>/dev/null || echo 0)\";;\n\
                 esac\n"
            ),
        );
        let fake = Self { dir };
        fake.report(&[]);
        fake
    }

    /// The timing report: each `(crate, seconds)`.
    fn report(&self, times: &[(&str, f64)]) {
        let units: Vec<String> = times
            .iter()
            .map(|(name, seconds)| {
                format!(r#"{{"i":1,"name":"{name}","target":" (check)","duration":{seconds}}}"#)
            })
            .collect();
        std::fs::write(
            self.dir.join("report.html"),
            format!(
                "<script>\nconst UNIT_DATA = [{}];\n</script>",
                units.join(",")
            ),
        )
        .unwrap();
    }

    /// What Verus prints of each `(crate, units)` it proves with `--output-json`.
    fn counts(&self, work: &[(&str, u64)]) {
        let reports: Vec<String> = work
            .iter()
            .map(|(name, units)| {
                let function = format!("{}::lemma_costly", name.replace('-', "_"));
                let report = serde_json::json!({
                    "verification-results": {"success": true, "verified": 7, "errors": 0},
                    "times-ms": {"smt": {
                        "rlimit-run": units,
                        "smt-run-module-times": [
                            {"function-breakdown": [{"function": function, "rlimit": units}]},
                        ],
                    }},
                });
                serde_json::to_string_pretty(&report).unwrap() + "\n"
            })
            .collect();
        self.set("reports.json", &reports.concat());
    }

    /// Commits the copied workspace with what a proof of it prints, for `--compare`.
    fn commit(&self, verification: &str) {
        self.verification(verification);
        for args in [
            &["init", "--quiet"][..],
            &["add", "--all"],
            &["commit", "--quiet", "--message=x"],
        ] {
            let status = Command::new("git")
                .current_dir(self.dir.join("root"))
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
                .args(args)
                .status()
                .unwrap();
            assert!(status.success(), "git {args:?}");
        }
    }

    /// The `verification results::` line of a proof of the tree it stands in.
    fn verification(&self, text: &str) {
        std::fs::write(self.dir.join("root/verification"), text).unwrap();
    }

    fn set(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).unwrap();
    }

    fn log(&self, name: &str) -> String {
        std::fs::read_to_string(self.dir.join(name)).unwrap_or_default()
    }

    fn run(&self, args: &[&str]) -> Output {
        let path = format!(
            "{}:{}",
            self.dir.join("bin").display(),
            std::env::var("PATH").unwrap_or_default()
        );
        Command::new(env!("CARGO_BIN_EXE_xtask-verus"))
            .args(args)
            .current_dir(&self.dir)
            .env("PATH", path)
            .env("CARGO", self.dir.join("bin/cargo"))
            .env("CARGO_TARGET_DIR", self.dir.join("target"))
            .output()
            .expect("run xtask-verus")
    }
}

fn text(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

const BUDGETS: &str = "[policy]\nfactor = 2.0\nslack = 1.0\n\n[budget]\nopentide-spec = 10.0\n";

#[test]
fn check_says_the_pin_agrees_and_exits_0() {
    let fake = Fake::new("check");
    let output = fake.run(&["--check"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(
        text(&output).contains("verify: xtask/verus.toml agrees with the workspace (Verus 0."),
        "{}",
        text(&output)
    );
    assert!(fake.log("verus.log").is_empty(), "--check runs no Verus");
}

#[test]
fn a_lock_that_disagrees_with_the_pin_exits_1_before_any_proof() {
    let fake = Fake::new("disagree");
    let lock = fake.dir.join("root/Cargo.lock");
    let text_of = std::fs::read_to_string(&lock).unwrap();
    std::fs::write(
        &lock,
        text_of.replace("name = \"vstd\"", "name = \"vstd-gone\""),
    )
    .unwrap();
    let output = fake.run(&[]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(text(&output).contains("verify: "), "{}", text(&output));
    assert!(fake.log("verus.log").is_empty(), "no proof ran");
}

#[test]
fn a_run_proves_the_selected_crates_on_the_pinned_rust_and_exits_0() {
    let fake = Fake::new("prove");
    fake.report(&[("opentide-spec", 2.5), ("opentide-core", 7.0)]);
    fake.counts(&[("opentide-spec", 1_200_000), ("opentide-core", 90_000_000)]);
    let output = fake.run(&["-p", "opentide-spec", "-p", "opentide-core"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let printed = text(&output);
    assert!(
        printed.contains("verify: opentide-core, opentide-spec proved in ")
            || printed.contains("verify: opentide-spec, opentide-core proved in "),
        "{printed}"
    );
    assert!(
        printed.contains("each crate's proving time and the solver's work for it"),
        "{printed}"
    );
    assert!(
        printed.contains(
            "  opentide-core      7.0 s      90.0 M      7 proved\n  \
             opentide-spec      2.5 s       1.2 M      7 proved\n"
        ),
        "{printed}"
    );
    assert!(
        !printed.contains("rlimit-run"),
        "the crates' reports are read, not shown: {printed}"
    );
    let log = fake.log("verus.log");
    let pin = xtask_verus::Pin::read(&fake.dir.join("root")).unwrap();
    assert!(log.contains("verus focus --locked -p "), "{log}");
    assert!(log.contains("--target-dir "), "{log}");
    assert!(
        log.contains(" --timings -- --output-json --time-expanded"),
        "{log}"
    );
    assert!(
        log.contains(&format!("RUSTUP_TOOLCHAIN={} CARGO=unset", pin.verus.rust)),
        "{log}"
    );
    assert!(
        log.contains(&format!("{}/root", fake.dir.display())),
        "run in the root: {log}"
    );
    assert!(!printed.contains("past its budget"), "{printed}");
    assert!(!log.contains("--rlimit"), "Verus' own limit: {log}");
}

/// What `cargo verus focus` 0.2026.11.29 prints last for each way to fail, and the exit status
/// that says whether it is a verdict on the crate (1) or none (2). The nightly's spec gaps count
/// a verdict as a caught mutant.
#[test]
fn only_a_crate_verus_refuses_exits_1() {
    let cases = [
        (
            "a proof that does not hold",
            "error: could not compile `opentide-spec` (lib) due to 1 previous error",
            1,
        ),
        (
            "the same in colour, with warnings",
            "\u{1b}[1m\u{1b}[91merror\u{1b}[0m: could not compile `opentide-spec` (lib) due to 2 previous errors; 1 warning emitted",
            1,
        ),
        ("no Verus", "error: no such command: `verus`", 2),
        (
            "a solver that died",
            "error: could not compile `opentide-spec` (lib)\n\nCaused by:\n  process didn't exit successfully: `verus` (exit status: 101)",
            2,
        ),
        (
            "another crate",
            "error: could not compile `vstd` (lib) due to 1 previous error",
            2,
        ),
        (
            "a full disk",
            "error: failed to write `x.rmeta`: No space left on device (os error 28)\n\nerror: could not compile `opentide-spec` (lib) due to 1 previous error",
            2,
        ),
        ("nothing said", "", 2),
    ];
    let fake = Fake::new("fail");
    fake.set("verus-status", "101");
    for (what, says, code) in cases {
        fake.set("verus-says", says);
        let output = fake.run(&["-p", "opentide-spec"]);
        let printed = text(&output);
        assert_eq!(output.status.code(), Some(code), "{what}: {printed}");
        let verdict = printed.contains("verify: opentide-spec: FAILED in ");
        assert_eq!(verdict, code == 1, "{what}: {printed}");
        let none = printed.contains("xtask verify: opentide-spec: Verus could not finish (");
        assert_eq!(none, code == 2, "{what}: {printed}");
        assert!(
            printed.contains(says.lines().next().unwrap_or_default()),
            "{what}: what Verus printed is shown: {printed}"
        );
    }
}

#[test]
fn a_crate_past_its_budget_fails_the_run_and_one_within_it_does_not() {
    let fake = Fake::new("budget");
    let budget = fake.dir.join("budgets.toml");
    std::fs::write(&budget, BUDGETS).unwrap();
    let budget = budget.to_str().unwrap();
    // However long it takes: the machine may be busy.
    fake.report(&[("opentide-spec", 3_000.0)]);
    fake.counts(&[("opentide-spec", 21_000_000)]);
    let output = fake.run(&["-p", "opentide-spec", "--budget", budget]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(text(&output).contains("budget 10.0 M"), "{}", text(&output));
    assert!(
        !text(&output).contains("past its budget"),
        "{}",
        text(&output)
    );
    // limit = 10 * 2 + 1 = 21
    fake.counts(&[("opentide-spec", 21_100_000)]);
    let output = fake.run(&["-p", "opentide-spec", "--budget", budget]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains(
            "OVER: budget 10.0 M, limit 21.0 M\n        21.1 M  opentide_spec::lemma_costly"
        ),
        "{}",
        text(&output)
    );
    assert!(
        text(&output).contains("the solver's work for a crate is past its budget's limit"),
        "{}",
        text(&output)
    );
}

#[test]
fn a_budgeted_crate_verus_counted_no_work_for_is_a_run_that_could_not_happen() {
    let fake = Fake::new("no-count");
    let budget = fake.dir.join("budgets.toml");
    std::fs::write(&budget, BUDGETS).unwrap();
    fake.report(&[("opentide-spec", 3.0)]);
    let output = fake.run(&["-p", "opentide-spec", "--budget", budget.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
}

#[test]
fn record_writes_the_work_into_the_budget_file() {
    let fake = Fake::new("record");
    let budget = fake.dir.join("budgets.toml");
    std::fs::write(&budget, BUDGETS).unwrap();
    fake.report(&[("opentide-spec", 99.0)]);
    fake.counts(&[("opentide-spec", 12_340_000)]);
    let output = fake.run(&["-p", "opentide-spec", "--record", budget.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let written = std::fs::read_to_string(&budget).unwrap();
    assert!(written.contains("opentide-spec = 12.3\n"), "{written}");
    assert!(
        text(&output).contains("verify: recorded the solver's work for 1 crates in "),
        "{}",
        text(&output)
    );
}

#[test]
fn a_failed_cargo_metadata_is_a_run_that_could_not_happen() {
    let fake = Fake::new("metadata");
    std::fs::write(fake.dir.join("metadata-fails"), "").unwrap();
    let output = fake.run(&["--check"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("xtask verify: cargo metadata failed"),
        "{}",
        text(&output)
    );
}

#[test]
fn a_compare_exits_0_on_the_same_proofs_and_1_on_others() {
    let fake = Fake::new("compare");
    fake.commit("verification results:: 3 verified, 0 errors\n");
    let compare = ["-p", "opentide-core", "--compare", "HEAD"];
    let output = fake.run(&compare);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(
        text(&output).contains("compare: the same proofs\n"),
        "{}",
        text(&output)
    );

    fake.verification("verification results:: 2 verified, 0 errors\n");
    let output = fake.run(&compare);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains(
            "compare: opentide-core: 3 verified, 0 errors before; 2 verified, 0 errors after\n"
        ),
        "{}",
        text(&output)
    );

    // Verus fails: no count of it is compared.
    fake.set("verus-status", "1");
    let output = fake.run(&compare);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("xtask verify: opentide-core: Verus failed in "),
        "{}",
        text(&output)
    );
}

#[test]
fn a_run_with_no_timing_report_exits_2() {
    let fake = Fake::new("no-report");
    std::fs::remove_file(fake.dir.join("report.html")).unwrap();
    std::fs::write(fake.dir.join("report.html"), "<html></html>").unwrap();
    let output = fake.run(&["-p", "opentide-spec"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
}

/// What Verus says of a quantifier in `krate` whose trigger it chose itself, as it prints it.
fn chosen(krate: &str) -> String {
    format!(
        "note: automatically chose triggers for this expression:\n   \
         --> crates/{krate}/src/a.rs:912:9\n    |\n912 |  forall|m: int| ok(v[m])\n    |  \
         ^^^^^^\n\n"
    )
}

/// Gives the copied pin's `[warnings.left]` the one crate `name` at `left`, and `enforce`.
fn warnings_left(fake: &Fake, enforce: bool, name: &str, left: usize) {
    let path = fake.dir.join("root/xtask/verus.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut table: toml::Table = toml::from_str(&text).unwrap();
    let mut warnings = toml::Table::new();
    warnings.insert("enforce".to_owned(), enforce.into());
    let left = i64::try_from(left).unwrap();
    warnings.insert(
        "left".to_owned(),
        toml::Table::from_iter([(name.to_owned(), left.into())]).into(),
    );
    table.insert("warnings".to_owned(), warnings.into());
    std::fs::write(&path, toml::to_string(&table).unwrap()).unwrap();
}

#[test]
fn a_warning_in_a_crate_that_has_none_fails_the_run_and_is_printed_once() {
    let fake = Fake::new("warned");
    fake.report(&[("opentide-spec", 2.5)]);
    fake.counts(&[("opentide-spec", 1_200_000)]);
    let said = chosen("opentide-spec");
    fake.set("verus-says", &format!("{said}{said}"));
    let output = fake.run(&["-p", "opentide-spec"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains(
            "verify: opentide-spec has 1 place with a warning, and may have none: change the code \
             rather than allow it (.agents/skills/verus/SKILL.md, section 3)\n  \
             crates/opentide-spec/src/a.rs:912:9: automatically chose triggers"
        ),
        "{}",
        text(&output)
    );
    let shown = String::from_utf8_lossy(&output.stderr);
    assert_eq!(shown.matches("912 |  forall").count(), 1, "{shown}");
    assert!(shown.contains(&said), "as Verus printed it: {shown}");

    // A mutant's proof is asked only whether it holds.
    let output = fake.run(&["-p", "opentide-spec", "--allow-warnings"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(text(&output).contains("has 1 place with a warning"));

    // A proof that fails is the verdict, whatever else is said.
    fake.set("verus-status", "101");
    let error = "error: could not compile `opentide-spec` (lib) due to 1 previous error\n";
    fake.set("verus-says", &format!("{said}{error}"));
    for args in [
        &["-p", "opentide-spec"][..],
        &["-p", "opentide-spec", "--allow-warnings"],
    ] {
        let output = fake.run(args);
        assert_eq!(output.status.code(), Some(1), "{}", text(&output));
        assert!(text(&output).contains("verify: opentide-spec: FAILED in "));
    }
}

#[test]
fn a_crate_with_a_number_of_warnings_is_held_to_it_once_that_is_enforced() {
    let fake = Fake::new("warnings-left");
    fake.report(&[(SPLIT, 2.5)]);
    fake.counts(&[(SPLIT, 1_200_000)]);
    fake.set("verus-says", &chosen(SPLIT));
    // (enforced, its number, the arguments, the exit status): a part prints only some of them.
    let whole = &["-p", SPLIT][..];
    let part = &["-p", SPLIT, "--part", "1"][..];
    for (enforce, left, args, code) in [
        (true, 1, whole, 0),
        (true, 2, whole, 1),
        (true, 2, part, 0),
        (false, 2, whole, 0),
    ] {
        warnings_left(&fake, enforce, SPLIT, left);
        let output = fake.run(args);
        let printed = text(&output);
        assert_eq!(output.status.code(), Some(code), "{left}: {printed}");
        assert!(
            printed.contains(&format!("[warnings.left] has {left}")),
            "{printed}"
        );
    }
    warnings_left(&fake, false, SPLIT, 0);
    let output = fake.run(&["--check"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(text(&output).contains("gives opentide-lower 0: remove the line"));
}

/// A crate that xtask/verus.toml splits, and what `--part 1` of it proves (this workspace's own).
const SPLIT: &str = "opentide-lower";

#[test]
fn a_part_proves_its_modules_alone_and_is_held_to_its_own_budget() {
    let fake = Fake::new("part");
    let budget = fake.dir.join("budgets.toml");
    std::fs::write(
        &budget,
        "[policy]\nfactor = 2.0\nslack = 1.0\n\n[budget]\n\"opentide-lower:1\" = 10.0\n\
         \"opentide-lower:2\" = 20.0\n",
    )
    .unwrap();
    let budget = budget.to_str().unwrap();
    fake.report(&[(SPLIT, 321.0)]);
    fake.counts(&[(SPLIT, 21_000_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "1", "--budget", budget]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let printed = text(&output);
    assert!(
        printed.contains("verify: opentide-lower:1 proved in "),
        "{printed}"
    );
    assert!(
        printed
            .contains("  opentide-lower:1    321.0 s      21.0 M      7 proved  budget 10.0 M\n"),
        "{printed}"
    );
    // The part's modules, one by one, after the arguments that make the report.
    let log = fake.log("verus.log");
    assert!(
        log.contains(" --timings -- --output-json --time-expanded --verify-only-module "),
        "{log}"
    );
    assert!(log.contains("--verify-only-module esql::lists "), "{log}");
    assert!(
        !log.contains("--verify-only-module esql::condition "),
        "a module of `esql` that another part lists: {log}"
    );
    // A split crate is large: each of its proofs has more room than Verus gives.
    assert!(log.contains(" --rlimit 30"), "{log}");
    assert!(
        !log.contains("--verify-only-module eql"),
        "the other part's: {log}"
    );
    assert!(
        !log.contains("--verify-only-module exabeam"),
        "the other part's: {log}"
    );
    assert!(
        !log.contains("--verify-only-module sigma"),
        "the other part's: {log}"
    );
    assert!(
        !log.contains("--verify-root"),
        "the last part proves the root: {log}"
    );
    // limit = 10 * 2 + 1 = 21
    fake.counts(&[(SPLIT, 21_100_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "1", "--budget", budget]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("OVER: budget 10.0 M, limit 21.0 M"),
        "{}",
        text(&output)
    );
}

#[test]
fn the_last_part_proves_the_modules_no_other_part_names() {
    let fake = Fake::new("last-part");
    fake.report(&[(SPLIT, 1.0)]);
    fake.counts(&[(SPLIT, 1_000_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "22"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("verus.log");
    assert!(log.contains("--verify-only-module sigma::value"), "{log}");
    assert!(
        log.contains("--verify-only-module exabeam::grouped"),
        "{log}"
    );
    assert!(
        !log.contains("--verify-only-module esql"),
        "the first part's: {log}"
    );
    assert!(
        !log.contains("--verify-only-module eql"),
        "the second part's: {log}"
    );
    for named in ["cql", "kql", "spl", "told", "yaral"] {
        assert!(
            !log.contains(&format!("--verify-only-module {named}")),
            "a part of its own: {log}"
        );
    }
    // The part before it has the evaluator's steps, and nothing else.
    let fake = Fake::new("part-before-last");
    fake.report(&[(SPLIT, 1.0)]);
    fake.counts(&[(SPLIT, 1_000_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "20"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("verus.log");
    assert!(log.contains("--verify-only-module told::many"), "{log}");
    for (_, named) in log
        .split_whitespace()
        .zip(log.split_whitespace().skip(1))
        .filter(|(flag, _)| *flag == "--verify-only-module")
    {
        assert!(named.starts_with("told"), "{named}: {log}");
    }
}

#[test]
fn a_part_proves_modules_inside_one_that_another_part_lists() {
    let fake = Fake::new("inside-part");
    fake.report(&[(SPLIT, 1.0)]);
    fake.counts(&[(SPLIT, 1_000_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "7"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("verus.log");
    assert!(log.contains("--verify-only-module esql::dates "), "{log}");
    for other in ["esql::lists ", "esql::stats_whole ", "eql", "sigma"] {
        assert!(
            !log.contains(&format!("--verify-only-module {other}")),
            "{other} is another part's: {log}"
        );
    }
    // An entry takes the modules below it.
    let fake = Fake::new("inside-part-below");
    fake.report(&[(SPLIT, 1.0)]);
    fake.counts(&[(SPLIT, 1_000_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "8"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("verus.log");
    assert!(
        log.contains("--verify-only-module spl::expression::"),
        "{log}"
    );
    for other in ["spl::stages ", "spl::compared ", "esql", "sigma"] {
        assert!(
            !log.contains(&format!("--verify-only-module {other}")),
            "{other} is another part's: {log}"
        );
    }
}

#[test]
fn a_part_between_the_first_and_the_last_proves_what_it_names() {
    let fake = Fake::new("middle-part");
    fake.report(&[(SPLIT, 1.0)]);
    fake.counts(&[(SPLIT, 1_000_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "3"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("verus.log");
    assert!(log.contains("--verify-only-module cql"), "{log}");
    for other in [
        "esql", "eql", "kql", "spl", "yaral", "sigma", "exabeam", "told",
    ] {
        assert!(
            !log.contains(&format!("--verify-only-module {other}")),
            "{other} is another part's: {log}"
        );
    }
    assert!(
        !log.contains("--verify-root"),
        "the last part proves the root: {log}"
    );
}

#[test]
fn a_whole_split_crate_is_held_to_the_sum_of_its_parts_budgets() {
    let fake = Fake::new("whole-split");
    let budget = fake.dir.join("budgets.toml");
    std::fs::write(
        &budget,
        "[policy]\nfactor = 2.0\nslack = 1.0\n\n[budget]\n\"opentide-lower:1\" = 10.0\n\
         \"opentide-lower:2\" = 20.0\n",
    )
    .unwrap();
    let budget = budget.to_str().unwrap();
    fake.report(&[(SPLIT, 1.0)]);
    // limit = (10 + 20) * 2 + 1 = 61
    fake.counts(&[(SPLIT, 61_000_000)]);
    let output = fake.run(&["-p", SPLIT, "--budget", budget]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(text(&output).contains("budget 30.0 M"), "{}", text(&output));
    assert!(
        !fake.log("verus.log").contains("--verify-only-module"),
        "the whole crate: {}",
        fake.log("verus.log")
    );
    fake.counts(&[(SPLIT, 61_100_000)]);
    let output = fake.run(&["-p", SPLIT, "--budget", budget]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
}

#[test]
fn a_part_is_recorded_under_its_own_name_and_a_whole_split_crate_is_not_recorded() {
    let fake = Fake::new("record-part");
    let budget = fake.dir.join("budgets.toml");
    std::fs::write(&budget, BUDGETS).unwrap();
    let budget = budget.to_str().unwrap();
    fake.report(&[(SPLIT, 9.0)]);
    fake.counts(&[(SPLIT, 12_340_000)]);
    let output = fake.run(&["-p", SPLIT, "--part", "2", "--record", budget]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let written = std::fs::read_to_string(budget).unwrap();
    assert!(
        written.contains("\"opentide-lower:2\" = 12.3\n"),
        "{written}"
    );
    assert!(written.contains("opentide-spec = 10.0\n"), "{written}");
    let output = fake.run(&["-p", SPLIT, "--record", budget]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("records each part"),
        "{}",
        text(&output)
    );
}

#[test]
fn a_part_is_refused_where_there_is_no_one_split_crate_or_no_such_part() {
    let fake = Fake::new("part-refused");
    for (args, says) in [
        (&["--part", "1"][..], "required arguments"),
        (&["-p", "opentide-spec", "--part", "1"], "is proved whole"),
        (
            &["-p", SPLIT, "-p", "opentide-spec", "--part", "1"],
            "give one -p",
        ),
        (&["-p", SPLIT, "--part", "0"], "none of them"),
        (&["-p", SPLIT, "--part", "23"], "has 22 parts"),
        (&["-p", SPLIT, "--part", "1", "--check"], "cannot be used"),
    ] {
        let output = fake.run(args);
        assert_eq!(output.status.code(), Some(2), "{args:?}: {}", text(&output));
        assert!(text(&output).contains(says), "{args:?}: {}", text(&output));
    }
    assert!(fake.log("verus.log").is_empty(), "no proof ran");
}

/// The nightly's mutants prove the file they change, of a crate that takes hours (#6232).
#[test]
fn a_file_proves_the_modules_written_in_it_alone() {
    let fake = Fake::new("file");
    fake.report(&[(SPLIT, 3.0)]);
    fake.counts(&[(SPLIT, 1_000_000)]);
    let lucene = "crates/opentide-lower/src/lucene/mod.rs";
    let output = fake.run(&["-p", SPLIT, "--allow-warnings", "--file", lucene]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("verus.log");
    assert_eq!(log.matches("--verify-only-module").count(), 1, "{log}");
    assert!(log.contains("--verify-only-module lucene "), "{log}");
    assert!(!log.contains("--verify-root"), "{log}");
}

/// `spl/counted_tests.rs` counts SPL's tests (`count(eval(..))`) and is no test of ours: the parts
/// left it out by its name, and no job of CI proved it.
#[test]
fn a_proof_in_a_file_named_as_a_test_is_proved_too() {
    let fake = Fake::new("file-tests");
    fake.report(&[(SPLIT, 3.0)]);
    fake.counts(&[(SPLIT, 1_000_000)]);
    for args in [
        &["--file", "crates/opentide-lower/src/spl/counted_tests.rs"][..],
        &["--part", "5"],
    ] {
        let output = fake.run(&[&["-p", SPLIT][..], args].concat());
        assert_eq!(output.status.code(), Some(0), "{args:?}: {}", text(&output));
        let log = fake.log("verus.log");
        assert!(
            log.contains("--verify-only-module spl::counted_tests "),
            "{args:?}: {log}"
        );
        std::fs::remove_file(fake.dir.join("verus.log")).unwrap();
    }
}

#[test]
fn a_file_is_refused_where_it_is_none_of_the_one_crate() {
    let fake = Fake::new("file-refused");
    let lucene = "crates/opentide-lower/src/lucene/mod.rs";
    for (args, says) in [
        (&["--file", lucene][..], "required arguments"),
        (
            &["-p", SPLIT, "-p", "opentide-spec", "--file", lucene],
            "give one -p",
        ),
        (
            &["-p", "opentide-spec", "--file", lucene],
            "is no source of",
        ),
        (&["-p", SPLIT, "--file", "src/none.rs"], "is no source of"),
        (
            &[
                "-p",
                SPLIT,
                "--file",
                "crates/opentide-lower/src/explain.rs",
            ],
            "holds no proof",
        ),
        (
            &["-p", SPLIT, "--part", "1", "--file", lucene],
            "cannot be used",
        ),
        (
            &["-p", SPLIT, "--budget", "b.toml", "--file", lucene],
            "cannot be used",
        ),
    ] {
        let output = fake.run(args);
        assert_eq!(output.status.code(), Some(2), "{args:?}: {}", text(&output));
        assert!(text(&output).contains(says), "{args:?}: {}", text(&output));
    }
    assert!(fake.log("verus.log").is_empty(), "no proof ran");
}

#[test]
fn the_parts_of_the_pin_are_checked_with_the_pin() {
    let fake = Fake::new("parts-pin");
    let pin = fake.dir.join("root/xtask/verus.toml");
    let text_of = std::fs::read_to_string(&pin).unwrap();
    assert!(text_of.contains("[\"eql\"]"));
    std::fs::write(&pin, text_of.replace("[\"eql\"]", "[\"nowhere\"]")).unwrap();
    let output = fake.run(&["--check"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains(
            "opentide-lower: part 2 lists `nowhere`, which src/lib.rs declares no module of"
        ),
        "{}",
        text(&output)
    );
}
