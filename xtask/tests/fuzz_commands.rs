//! `cargo xtask fuzz`'s commands end to end, on stand-ins for `cargo`, `rustc` and the engine
//! (shell scripts the commands reach through `CARGO`, `RUSTC` and the path they build to), so
//! that what the commands do with each exit status, each missing file and each argument is
//! held without a build: the exit codes, the folders and the arguments the engine gets.

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "test helpers outside #[test] functions"
)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const TRIPLE: &str = "fake-unknown-triple";

/// A scratch workspace and the scripts that stand for cargo, rustc and the engine.
struct Fake {
    dir: PathBuf,
}

impl Fake {
    fn new(name: &str) -> Self {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("xtask-fuzz-{name}-{}", std::process::id()));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        std::fs::create_dir_all(dir.join("root/target")).unwrap();
        let script = |file: &str, text: String| {
            xtask::script::write_executable(&dir.join(file), &text).unwrap();
        };
        let here = dir.display();
        // `cargo metadata` prints the workspace (and fails when `metadata-fails` exists, still
        // printing it); `cargo build` places the engine where the build says it did, unless
        // `no-binary` exists; `cargo nextest` is the replay.
        script(
            "cargo",
            format!(
                "#!/bin/sh\n\
                 echo \"$*\" >> '{here}/cargo.log'\n\
                 case \"$1\" in\n\
                 metadata)\n\
                   printf '%s' '{{\"workspace_root\":\"{here}/root\",\"target_directory\":\"{here}/root/target\",\"packages\":[{{\"manifest_path\":\"{here}/root/a/Cargo.toml\"}}]}}'\n\
                   [ -e '{here}/metadata-fails' ] && exit 1\n\
                   exit 0;;\n\
                 build)\n\
                   echo \"$CARGO_TARGET_DIR\" > '{here}/target-dir'\n\
                   env | grep '^OPENTIDE_FUZZ_WRAPPER=' > '{here}/wrapper-env'\n\
                   env | grep '^RUSTC_W\\|^RUSTC_WRAPPER=\\|^OPENTIDE_FUZZ_CACHE=' | sort > '{here}/build-env'\n\
                   [ -e '{here}/build-fails' ] && exit 1\n\
                   [ -e '{here}/no-binary' ] && exit 0\n\
                   mkdir -p \"$CARGO_TARGET_DIR/{TRIPLE}/fuzz\"\n\
                   cp '{here}/engine' \"$CARGO_TARGET_DIR/{TRIPLE}/fuzz/opentide-fuzz-engine\"\n\
                   exit 0;;\n\
                 nextest)\n\
                   env | grep '^OPENTIDE_FUZZ_' > '{here}/replay-env'\n\
                   pwd > '{here}/replay-dir'\n\
                   exit \"$(cat '{here}/nextest-status' 2>/dev/null || echo 0)\";;\n\
                 esac\n"
            ),
        );
        script(
            "rustc",
            format!(
                "#!/bin/sh\necho 'rustc 1.0.0'\necho 'host: {TRIPLE}'\necho 'release: 1.0.0'\n"
            ),
        );
        // The engine logs its arguments, writes a crash for `magic` (an input that begins with
        // the two constants) unless `magic-unsolved` exists, and exits with its target's
        // status: `<target>-status`, else 0.
        script(
            "engine",
            format!(
                "#!/bin/sh\n\
                 echo \"$*\" >> '{here}/engine.log'\n\
                 target=$2\n\
                 out=\n\
                 prev=\n\
                 for a in \"$@\"; do [ \"$prev\" = --out ] && out=$a; prev=$a; done\n\
                 if [ \"$1\" = worker ] && [ \"$target\" = magic ] && [ ! -e '{here}/magic-unsolved' ]; then\n\
                   mkdir -p \"$out/crashes\"\n\
                   printf '\\041LQK\\210wfUD3\"\\021tail' > \"$out/crashes/solved\"\n\
                 fi\n\
                 if [ \"$1\" = worker ] && [ \"$target\" = kql ] && [ -e '{here}/kql-crashes' ]; then\n\
                   mkdir -p \"$out/crashes\"\n\
                   printf 'boom' > \"$out/crashes/found\"\n\
                 fi\n\
                 exit \"$(cat '{here}/'\"$target\"'-status' 2>/dev/null || echo 0)\"\n"
            ),
        );
        Self { dir }
    }

    fn flag(&self, name: &str) {
        std::fs::write(self.dir.join(name), "").unwrap();
    }

    fn set(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).unwrap();
    }

    fn log(&self, name: &str) -> String {
        std::fs::read_to_string(self.dir.join(name)).unwrap_or_default()
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_xtask"));
        command
            .args(["fuzz"])
            .args(args)
            .current_dir(self.dir.join("root"))
            .env("CARGO", self.dir.join("cargo"))
            .env("RUSTC", self.dir.join("rustc"))
            .env_remove("RUSTC_WRAPPER")
            .env_remove("OPENTIDE_FUZZ_INSTRUMENT")
            .env_remove("OPENTIDE_FUZZ_WRAPPER")
            .env_remove("OPENTIDE_FUZZ_TARGET")
            .env_remove("CARGO_TARGET_DIR");
        command
    }

    fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().expect("run xtask")
    }

    fn code(&self, args: &[&str]) -> Option<i32> {
        self.run(args).status.code()
    }

    fn built_engine(&self) -> PathBuf {
        self.dir
            .join(format!("root/target/{TRIPLE}/fuzz/opentide-fuzz-engine"))
    }
}

fn text(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn build_puts_the_engine_under_the_hosts_triple_and_asks_cargo_for_the_fuzz_profile() {
    let fake = Fake::new("build");
    let output = fake.run(&["build"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(fake.built_engine().is_file());
    let log = fake.log("cargo.log");
    assert!(
        log.contains(&format!(
            "build --locked --profile fuzz -p opentide-fuzz-engine --target {TRIPLE}"
        )),
        "{log}"
    );
    assert_eq!(fake.log("wrapper-env").trim(), "OPENTIDE_FUZZ_WRAPPER=1");
    assert_eq!(
        fake.log("target-dir").trim(),
        fake.dir.join("root/target").display().to_string(),
        "the default instrument list builds in the usual directory"
    );
}

#[test]
fn a_failed_build_or_a_missing_binary_is_a_run_that_could_not_happen() {
    let fake = Fake::new("build-fails");
    fake.flag("build-fails");
    let output = fake.run(&["build"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(text(&output).contains("cargo build of opentide-fuzz-engine failed"));

    let fake = Fake::new("no-binary");
    fake.flag("no-binary");
    let output = fake.run(&["build"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(text(&output).contains("was not built"), "{}", text(&output));
}

#[test]
fn a_failed_cargo_metadata_stops_the_command_even_when_it_printed_the_workspace() {
    let fake = Fake::new("metadata-fails");
    fake.flag("metadata-fails");
    let output = fake.run(&["build"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("cargo metadata failed"),
        "{}",
        text(&output)
    );
    assert!(
        !fake.log("cargo.log").contains("build "),
        "nothing was built: {}",
        fake.log("cargo.log")
    );
}

#[test]
fn an_instrument_list_builds_in_a_directory_of_its_own() {
    let fake = Fake::new("instrument");
    let output = fake
        .command(&["build"])
        .env("OPENTIDE_FUZZ_INSTRUMENT", "opentide-kql")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let target = fake.log("target-dir");
    assert!(
        target.trim().contains("/fuzz-instrument/opentide_kql-"),
        "{target}"
    );
}

#[test]
fn list_runs_the_engines_list_and_fails_when_it_does() {
    let fake = Fake::new("list");
    assert_eq!(fake.code(&["list"]), Some(0));
    assert_eq!(fake.log("engine.log").trim(), "list");
    std::fs::remove_file(fake.dir.join("engine.log")).unwrap();
    fake.set("list-status", "");
    // The fake reads `<target>-status` with the first argument's `$2` (none for `list`).
    fake.set("-status", "3");
    let output = fake.run(&["list"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("the engine failed"),
        "{}",
        text(&output)
    );
}

#[test]
fn run_exits_with_the_verdict_of_the_engine_and_the_crashes_it_kept() {
    let fake = Fake::new("run");
    let out = fake.dir.join("out");
    let out = out.to_str().unwrap();
    let output = fake.run(&["run", "kql", "--minutes", "2", "--cores", "3", "--out", out]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("engine.log");
    assert!(
        log.starts_with(&format!(
            "run kql --seconds 120 --cores 3 --max-restarts 100 --rss-limit-mb 4096 --out {out}"
        )),
        "{log}"
    );
    // A crash kept, the time ran out: 1.
    std::fs::create_dir_all(fake.dir.join("out/crashes")).unwrap();
    std::fs::write(fake.dir.join("out/crashes/c1"), "x").unwrap();
    let output = fake.run(&["run", "kql", "--out", out]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("the target failed on"),
        "{}",
        text(&output)
    );
    // The restarts were used up: 2.
    fake.set("kql-status", "2");
    let output = fake.run(&["run", "kql", "--out", out]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("the run did not complete"),
        "{}",
        text(&output)
    );
}

#[test]
fn replay_runs_the_saved_inputs_and_exits_1_when_a_test_fails() {
    let fake = Fake::new("replay");
    assert_eq!(fake.code(&["replay", "kql", "--dir", "somewhere"]), Some(0));
    let env = fake.log("replay-env");
    assert!(env.contains("OPENTIDE_FUZZ_TARGET=kql"), "{env}");
    assert!(
        env.contains(&format!(
            "OPENTIDE_FUZZ_CORPUS={}",
            fake.dir.join("root/somewhere").display()
        )),
        "{env}"
    );
    let log = fake.log("cargo.log");
    assert!(
        log.contains("nextest run --locked -p opentide-fuzz -E test(/_saved$/) --no-fail-fast"),
        "{log}"
    );
    fake.set("nextest-status", "100");
    assert_eq!(
        fake.code(&["replay", "--all", "--dir", "somewhere"]),
        Some(1)
    );
    assert!(
        !fake.log("replay-env").contains("OPENTIDE_FUZZ_TARGET"),
        "--all names no target"
    );
}

#[test]
fn cmin_and_triage_start_the_engine_with_the_folders_and_exit_2_when_it_fails() {
    let fake = Fake::new("cmin");
    assert_eq!(
        fake.code(&["cmin", "kql", "--dir", "d", "--out", "o"]),
        Some(0)
    );
    assert_eq!(fake.log("engine.log").trim(), "cmin kql --dir d --out o");
    assert_eq!(
        fake.code(&["triage", "crashes", "--target", "kql", "--json"]),
        Some(0)
    );
    let log = fake.log("engine.log");
    let triage = log.lines().last().unwrap();
    assert!(
        triage.starts_with("triage crashes --out ")
            && triage.ends_with("--max-probes 2000 --seconds 60 --target kql --json"),
        "{triage}"
    );
    // The engine fails: neither command says 0.
    fake.set("kql-status", "3");
    assert_eq!(fake.code(&["cmin", "kql", "--dir", "d"]), Some(2));
    fake.set("-status", "0");
    // `triage` takes its target from `$2`, the folder: the fake's status file is `crashes-status`.
    fake.set("crashes-status", "3");
    assert_eq!(fake.code(&["triage", "crashes"]), Some(2));
}

/// Both of smoke's checks pass: `magic` is solved (a crash beginning with the constants) and
/// `kql` runs clean.
#[test]
fn smoke_passes_when_magic_is_solved_and_kql_runs_clean() {
    let fake = Fake::new("smoke-ok");
    fake.set("magic-status", "134");
    let output = fake.run(&["smoke", "--seed", "7"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let log = fake.log("engine.log");
    assert!(
        log.contains("worker magic --seconds 60 --out ") && log.contains("--seed 7"),
        "{log}"
    );
    assert!(log.contains("worker kql --seconds 30 --out "), "{log}");
    let stderr = text(&output);
    assert!(stderr.contains("smoke: magic solved"), "{stderr}");
    assert!(stderr.contains("smoke: kql ran clean"), "{stderr}");
    assert!(
        !fake.dir.join("root/target/fuzz-smoke-crashes").exists(),
        "a clean run keeps nothing"
    );
}

#[test]
fn smoke_fails_when_magic_is_not_solved() {
    let fake = Fake::new("smoke-magic");
    fake.flag("magic-unsolved");
    fake.set("magic-status", "134");
    let output = fake.run(&["smoke"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let stderr = text(&output);
    assert!(stderr.contains("smoke: magic NOT solved"), "{stderr}");
    // No `--seed`: every one of the four seeds gets a quarter of the minute.
    let log = fake.log("engine.log");
    let workers: Vec<_> = log
        .lines()
        .filter(|line| line.starts_with("worker magic "))
        .collect();
    assert_eq!(workers.len(), 4, "{log}");
    assert!(
        workers.iter().all(|line| line.contains("--seconds 15 ")),
        "{log}"
    );
    assert!(stderr.contains("smoke: kql ran clean"), "{stderr}");
}

#[test]
fn smoke_fails_and_keeps_the_crashes_when_kql_does_not_run_clean() {
    let fake = Fake::new("smoke-kql");
    fake.set("magic-status", "134");
    fake.flag("kql-crashes");
    fake.set("kql-status", "134");
    let output = fake.run(&["smoke"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("smoke: kql FAILED"),
        "{}",
        text(&output)
    );
    let kept = fake.dir.join("root/target/fuzz-smoke-crashes/found");
    assert_eq!(std::fs::read(kept).unwrap(), b"boom");
    assert!(text(&output).contains("smoke: crashes kept in target/fuzz-smoke-crashes"));
}

/// The wrapper: a compiler call from cargo gets the flags the environment's policy decides.
fn wrapped(fake: &Fake, env: &[(&str, &str)], arguments: &[&str]) -> String {
    let log = fake.dir.join("wrapped.log");
    let _ = std::fs::remove_file(&log);
    std::fs::create_dir_all(fake.dir.join("bin")).unwrap();
    let rustc = fake.dir.join("bin/rustc");
    xtask::script::write_executable(
        &rustc,
        &format!("#!/bin/sh\necho \"$*\" > '{}'\n", log.display()),
    )
    .unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_xtask"));
    command
        .arg(&rustc)
        .args(arguments)
        .env("OPENTIDE_FUZZ_WRAPPER", "1")
        .env_remove("OPENTIDE_FUZZ_INSTRUMENT")
        .env_remove("OPENTIDE_FUZZ_CACHE")
        .env_remove("OPENTIDE_FUZZ_MEMBERS")
        .env_remove("CARGO_MANIFEST_DIR");
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    std::fs::read_to_string(log).unwrap().trim().to_owned()
}

#[test]
fn the_wrapper_reads_its_policy_from_the_environment() {
    let fake = Fake::new("wrapper");
    let call = ["--crate-name", "opentide_spl", "--target", "t"];
    let all = wrapped(&fake, &[], &call);
    assert!(
        all.starts_with("--crate-name opentide_spl --target t --cfg fuzzing"),
        "{all}"
    );
    assert!(all.contains("-Cpasses=sancov-module"), "{all}");
    // The instrument list narrows the coverage flags (the cfg stays).
    let narrowed = wrapped(
        &fake,
        &[("OPENTIDE_FUZZ_INSTRUMENT", "opentide-kql")],
        &call,
    );
    assert!(narrowed.ends_with("--cfg fuzzing"), "{narrowed}");
    // The member list and the manifest directory say whether the crate is one.
    let members = format!(
        "{}:{}",
        fake.dir.join("a").display(),
        fake.dir.join("b").display()
    );
    let member = wrapped(
        &fake,
        &[
            ("OPENTIDE_FUZZ_MEMBERS", &members),
            ("CARGO_MANIFEST_DIR", fake.dir.join("b").to_str().unwrap()),
        ],
        &call,
    );
    assert!(member.contains("--cfg fuzzing"), "{member}");
    let outsider = wrapped(
        &fake,
        &[
            ("OPENTIDE_FUZZ_MEMBERS", &members),
            ("CARGO_MANIFEST_DIR", fake.dir.join("c").to_str().unwrap()),
        ],
        &call,
    );
    assert_eq!(outsider, "--crate-name opentide_spl --target t");
}

#[test]
fn an_empty_cache_variable_runs_the_compiler_itself() {
    let fake = Fake::new("wrapper-cache");
    let call = ["--crate-name", "opentide_spl"];
    let out = wrapped(&fake, &[("OPENTIDE_FUZZ_CACHE", "")], &call);
    assert!(out.starts_with("--crate-name opentide_spl"), "{out}");
}

#[test]
fn a_compiler_cache_in_rustc_wrapper_is_run_by_xtask_and_an_empty_one_is_no_cache() {
    let fake = Fake::new("cache");
    assert_eq!(fake.code(&["build"]), Some(0));
    let plain = fake.log("build-env");
    assert!(plain.contains("RUSTC_WORKSPACE_WRAPPER="), "{plain}");
    assert!(!plain.contains("OPENTIDE_FUZZ_CACHE"), "{plain}");
    let mut empty = fake.command(&["build"]);
    assert_eq!(
        empty.env("RUSTC_WRAPPER", "").status().unwrap().code(),
        Some(0)
    );
    let empty = fake.log("build-env");
    assert!(empty.contains("RUSTC_WORKSPACE_WRAPPER="), "{empty}");
    assert!(!empty.contains("OPENTIDE_FUZZ_CACHE"), "{empty}");
    let mut cached = fake.command(&["build"]);
    assert_eq!(
        cached
            .env("RUSTC_WRAPPER", "sccache")
            .status()
            .unwrap()
            .code(),
        Some(0)
    );
    let cached = fake.log("build-env");
    assert!(cached.contains("OPENTIDE_FUZZ_CACHE=sccache"), "{cached}");
    assert!(!cached.contains("RUSTC_WORKSPACE_WRAPPER="), "{cached}");
}

#[test]
fn replay_and_cmin_default_to_the_runs_folder_under_the_target_directory() {
    let fake = Fake::new("default-out");
    let out = fake.dir.join("root/target/fuzz-out");
    std::fs::create_dir_all(&out).unwrap();
    assert_eq!(fake.code(&["replay", "kql"]), Some(0));
    let env = fake.log("replay-env");
    assert!(
        env.contains(&format!("OPENTIDE_FUZZ_CORPUS={}", out.display())),
        "{env}"
    );
    assert_eq!(fake.code(&["cmin", "kql"]), Some(0));
    assert_eq!(
        fake.log("engine.log").trim(),
        format!("cmin kql --dir {}/kql/corpus", out.display())
    );
}
