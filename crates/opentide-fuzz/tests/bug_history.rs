//! The bug-history check (#2769): the engine finds a bug that was fixed, put
//! back, in a minute.
//!
//! `history/<issue>.patch` puts one fixed bug back. The test applies it in a
//! copy of the workspace (a `git worktree`, so the real tree is never touched),
//! builds the engine there once, and runs `cargo xtask fuzz run <target> --seed S
//! --minutes 1` for several seeds. Each run must end on a crash (exit status 1)
//! within 60 s, and its crashing input must be in the run's `crashes` folder.
//!
//! It builds a second instrumented workspace, which takes minutes, so it is
//! `#[ignore]`: `cargo test -p opentide-fuzz --test bug_history -- --ignored
//! --nocapture`. #2782 runs it every week. `OPENTIDE_HISTORY_TARGET` names the
//! Cargo target directory of the copy, to keep it from build to build.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// The seeds: five different ones.
const SEEDS: [u64; 5] = [1, 2, 3, 5, 8];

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

    fn apply(&self, patch: &Path) {
        let applied = Command::new("git")
            .current_dir(&self.root)
            .arg("apply")
            .arg(patch)
            .status()
            .unwrap_or_else(|error| panic!("git runs: {error}"));
        assert!(applied.success(), "{} does not apply", patch.display());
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
    copy.apply(&repository().join(format!("crates/opentide-fuzz/history/{issue}.patch")));
    let target_dir = std::env::var_os("OPENTIDE_HISTORY_TARGET")
        .map_or_else(|| parent.path().join("target"), PathBuf::from);

    let built = copy
        .xtask(&target_dir, &["build"])
        .status()
        .unwrap_or_else(|error| panic!("cargo runs: {error}"));
    assert!(
        built.success(),
        "the engine does not build with #{issue} put back"
    );

    let mut times = Vec::new();
    for seed in SEEDS {
        let out = parent.path().join(format!("out-{seed}"));
        let started = Instant::now();
        let status = copy
            .xtask(
                &target_dir,
                &[
                    "run",
                    target,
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
        let took = started.elapsed();
        eprintln!("#{issue} on {target}, seed {seed}: exit {status}, {took:.1?}");
        assert_eq!(
            status.code(),
            Some(1),
            "seed {seed}: the run did not end on a crash (exit {status})"
        );
        let crashes = std::fs::read_dir(out.join("crashes"))
            .map(|entries| entries.count())
            .unwrap_or(0);
        assert!(crashes > 0, "seed {seed}: a crash and no input saved");
        assert!(
            took < LIMIT,
            "seed {seed}: found in {took:.1?}, not under {LIMIT:?}"
        );
        times.push(took);
    }
    eprintln!("#{issue} found on {target} for every seed: {times:.1?}");
}

#[test]
#[ignore = "builds the engine in a copy of the workspace, which takes minutes (#2782 runs it weekly)"]
fn the_engine_finds_2272_on_kql_in_a_minute() {
    finds(2272, "kql");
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
