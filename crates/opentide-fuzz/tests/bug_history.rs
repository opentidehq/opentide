//! The bug-history check (#2769): the engine finds a bug that was fixed, put
//! back, in a minute.
//!
//! `history/<issue>.patch` puts one fixed bug back, and `history/<issue>.inputs`
//! lists the saved inputs that reproduce it (the engine starts from `regressions/`:
//! a fuzzer that was given the bug's own input would find it at once). The test
//! applies the patch in a copy of the workspace (a `git worktree`, so the real
//! tree is never touched), removes those inputs there, builds the engine once, and
//! runs `cargo xtask fuzz run <target> --cores N --seed S --minutes 1` for several
//! seeds, after the copy's own `<target>_saved` replay has passed with the bug back
//! (no saved input that is left reproduces it). `fuzz run` goes on after a crash until the time is up, so each run is
//! timed to its **first crash file**, which must come within 60 s of its start.
//!
//! It builds a second instrumented workspace, which takes minutes, so it is
//! `#[ignore]`: `cargo test -p opentide-fuzz --test bug_history -- --ignored
//! --nocapture`. #2782 times every patch each week (`scripts/ci/fuzz_history.py`,
//! `engine-fuzz.yml`'s `history` jobs): the first crash, in 30 minutes at most. `OPENTIDE_HISTORY_TARGET` names the
//! Cargo target directory of the copy, to keep it from build to build.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// The seeds a run reports: 1 to 10, every one, whether it found the bug or not.
const SEEDS: std::ops::RangeInclusive<u64> = 1..=10;

/// The seeds that must find the bug: the first five, fixed before any run (the
/// criterion is five out of five, not five of the seeds that did).
const REQUIRED: u64 = 5;

/// How long a run may take to find the bug.
const LIMIT: Duration = Duration::from_secs(60);

fn cargo() -> String {
    std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned())
}

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A copy of the workspace as committed, removed when dropped.
struct Copy {
    root: PathBuf,
    repository: PathBuf,
}

impl Copy {
    fn make(parent: &Path) -> Self {
        let repository = repository();
        let root = parent.join("workspace");
        let made = Command::new("git")
            .current_dir(&repository)
            .args(["worktree", "add", "--detach"])
            .arg(&root)
            .arg("HEAD")
            .status()
            .unwrap_or_else(|error| panic!("git runs: {error}"));
        assert!(made.success(), "git worktree add failed");
        Self { root, repository }
    }

    /// Removes the files `list` names, one a line (`#` starts a comment).
    fn remove(&self, list: &Path) {
        let text = std::fs::read_to_string(list)
            .unwrap_or_else(|error| panic!("{}: {error}", list.display()));
        for path in text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
        {
            std::fs::remove_file(self.root.join(path))
                .unwrap_or_else(|error| panic!("{path}: {error}"));
        }
    }

    fn apply(&self, patch: &Path) {
        let applied = Command::new("git")
            .current_dir(&self.root)
            .arg("apply")
            .arg(patch)
            .status()
            .unwrap_or_else(|error| panic!("git runs: {error}"));
        assert!(applied.success(), "{} does not apply", patch.display());
    }

    /// `cargo <args>` in the copy.
    fn cargo(&self, target_dir: &Path, args: &[&str]) -> Command {
        let mut command = Command::new(cargo());
        command
            .current_dir(&self.root)
            .env("CARGO_TARGET_DIR", target_dir)
            .env("CARGO_INCREMENTAL", "0")
            .env_remove("CARGO_MAKEFLAGS")
            .args(args);
        command
    }

    fn xtask(&self, target_dir: &Path, args: &[&str]) -> Command {
        let mut command = Command::new(cargo());
        command
            .current_dir(&self.root)
            .env("CARGO_TARGET_DIR", target_dir)
            .env("CARGO_INCREMENTAL", "0")
            .env_remove("CARGO_MAKEFLAGS")
            .args(["xtask", "fuzz"])
            .args(args);
        command
    }
}

impl Drop for Copy {
    fn drop(&mut self) {
        let _ = Command::new("git")
            .current_dir(&self.repository)
            .args(["worktree", "remove", "--force"])
            .arg(&self.root)
            .status();
    }
}

/// Puts the bug of `history/<issue>.patch` back and checks that the engine finds
/// it with `target` in under a minute, for every seed.
fn finds(issue: u32, target: &str) {
    let parent = tempfile::tempdir().unwrap_or_else(|error| panic!("a scratch folder: {error}"));
    let copy = Copy::make(parent.path());
    let history = repository().join("crates/opentide-fuzz/history");
    copy.apply(&history.join(format!("{issue}.patch")));
    copy.remove(&history.join(format!("{issue}.inputs")));
    let target_dir = std::env::var_os("OPENTIDE_HISTORY_TARGET")
        .map_or_else(|| parent.path().join("target"), PathBuf::from);

    // The engine starts from `seeds/` and `regressions/`: if a saved input that
    // is left reproduces the bug, a run finds it at start-up, which proves
    // nothing about the search. So the copy's own replay of the target's saved
    // inputs must pass with the bug back (nothing is deleted to make it).
    let replay = format!("{target}_saved");
    let saved = copy
        .cargo(
            &target_dir,
            &[
                "test",
                "--locked",
                "-p",
                "opentide-fuzz",
                "--test",
                "replay",
                &replay,
            ],
        )
        .status()
        .unwrap_or_else(|error| panic!("cargo runs: {error}"));
    assert!(
        saved.success(),
        "a saved input of {target} still reproduces #{issue} (see the failing input above): \
         remove it from history/{issue}.inputs if it is the bug's own, or replace it"
    );

    let built = copy
        .xtask(&target_dir, &["build"])
        .status()
        .unwrap_or_else(|error| panic!("cargo runs: {error}"));
    assert!(
        built.success(),
        "the engine does not build with #{issue} put back"
    );

    let cores = cores();
    let mut table = Vec::new();
    for seed in SEEDS {
        let out = parent.path().join(format!("out-{seed}"));
        let started = std::time::SystemTime::now();
        let status = copy
            .xtask(
                &target_dir,
                &[
                    "run",
                    target,
                    "--cores",
                    &cores.to_string(),
                    "--seed",
                    &seed.to_string(),
                    "--minutes",
                    "1",
                    "--out",
                    &out.to_string_lossy(),
                ],
            )
            .status()
            .unwrap_or_else(|error| panic!("cargo runs: {error}"));
        let first = first_crash(&out.join("crashes"), started).filter(|took| *took < LIMIT);
        let result = first.map_or_else(
            || format!("not found in {LIMIT:?} (exit {status})"),
            |took| format!("found after {took:.1?}"),
        );
        eprintln!("#{issue} on {target}, seed {seed}, {cores} cores: {result}");
        table.push((seed, first));
    }
    // Every seed is reported; the first five must have found it.
    eprintln!("#{issue} on {target}, {cores} cores, seed: first crash");
    for (seed, first) in &table {
        eprintln!("  {seed:>2}: {first:.1?}");
    }
    let found = table.iter().filter(|(_, first)| first.is_some()).count();
    eprintln!(
        "#{issue}: {found} of {} seeds found it in {LIMIT:?}",
        table.len()
    );
    for (seed, first) in table.iter().filter(|(seed, _)| *seed <= REQUIRED) {
        assert!(
            first.is_some(),
            "seed {seed} (of the {REQUIRED} that must) did not find #{issue} in {LIMIT:?}"
        );
    }
}

/// The cores a run uses: `OPENTIDE_HISTORY_CORES`, else what the machine has (at
/// most 8).
fn cores() -> usize {
    std::env::var("OPENTIDE_HISTORY_CORES")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, std::num::NonZero::get))
        .clamp(1, 8)
}

/// How long after `started` the first input in `crashes` was written: the
/// earliest modification time of a file that is not a `.json` report.
fn first_crash(crashes: &Path, started: std::time::SystemTime) -> Option<Duration> {
    std::fs::read_dir(crashes)
        .ok()?
        .filter_map(Result::ok)
        .filter(|entry| entry.path().extension().is_none_or(|e| e != "json"))
        .filter_map(|entry| entry.metadata().ok()?.modified().ok())
        .filter_map(|written| written.duration_since(started).ok())
        .min()
}

#[test]
#[ignore = "builds the engine in a copy of the workspace, which takes minutes (#2782 runs it weekly)"]
fn the_engine_finds_2272_on_kql_within_the_limit() {
    finds(2272, "kql");
}

#[test]
#[ignore = "builds the engine in a copy of the workspace, which takes minutes"]
fn the_engine_finds_1926_on_semantic_within_the_limit() {
    finds(1926, "semantic");
}

#[test]
#[ignore = "builds the engine in a copy of the workspace, which takes minutes"]
fn the_engine_finds_1927_on_semantic_within_the_limit() {
    finds(1927, "semantic");
}

#[test]
fn every_history_patch_has_its_inputs_and_a_target() {
    let history = repository().join("crates/opentide-fuzz/history");
    let table: toml::Table = std::fs::read_to_string(history.join("targets.toml"))
        .unwrap_or_else(|error| panic!("history/targets.toml: {error}"))
        .parse()
        .unwrap_or_else(|error| panic!("history/targets.toml is TOML: {error}"));
    let mut patches = Vec::new();
    for entry in
        std::fs::read_dir(&history).unwrap_or_else(|error| panic!("the history folder: {error}"))
    {
        let path = entry
            .unwrap_or_else(|error| panic!("an entry: {error}"))
            .path();
        if path.extension().is_some_and(|e| e == "patch") {
            let issue = path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            patches.push(issue.to_owned());
        }
    }
    patches.sort();
    // A patch may be kept without being run (no entry in targets.toml); an entry needs its patch.
    for issue in table.keys() {
        assert!(
            patches.contains(issue),
            "history/targets.toml: no {issue}.patch"
        );
    }
    for issue in &patches {
        let text = std::fs::read_to_string(history.join(format!("{issue}.inputs")))
            .unwrap_or_else(|error| panic!("history/{issue}.inputs: {error}"));
        for path in text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
        {
            assert!(
                repository().join(path).is_file(),
                "history/{issue}.inputs names {path}, which is not a file"
            );
        }
        if !table.contains_key(issue) {
            continue;
        }
        let target = table[issue].as_str().unwrap_or_default();
        assert!(
            opentide_fuzz::find(target).is_some(),
            "#{issue}: {target} is no fuzz target"
        );
    }
}

#[test]
fn every_history_patch_applies_to_the_workspace() {
    let history = repository().join("crates/opentide-fuzz/history");
    let mut seen = 0;
    for entry in
        std::fs::read_dir(&history).unwrap_or_else(|error| panic!("the history folder: {error}"))
    {
        let path = entry
            .unwrap_or_else(|error| panic!("an entry: {error}"))
            .path();
        if path.extension().is_none_or(|e| e != "patch") {
            continue;
        }
        let checked = Command::new("git")
            .current_dir(repository())
            .args(["apply", "--check", "--reverse"])
            .arg(&path)
            .status()
            .unwrap_or_else(|error| panic!("git runs: {error}"));
        // A patch puts a fixed bug back: it applies to the tree as it is, and
        // would not apply in reverse (the bug is not in the tree).
        let forward = Command::new("git")
            .current_dir(repository())
            .args(["apply", "--check"])
            .arg(&path)
            .status()
            .unwrap_or_else(|error| panic!("git runs: {error}"));
        assert!(
            forward.success() && !checked.success(),
            "{}: the patch does not put a fixed bug back into this tree",
            path.display()
        );
        seen += 1;
    }
    assert!(seen > 0, "no history patch in {}", history.display());
}
