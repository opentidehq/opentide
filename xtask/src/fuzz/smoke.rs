//! `cargo xtask fuzz smoke`: the engine finds what it should, and a real target
//! survives a short run.

use super::{build, run_engine};
use anyhow::{Context, Result};
use clap::Args;
use std::path::Path;

/// The seed, fixed, from which `magic` is solved well inside its budget (see ADR 0020).
pub const MAGIC_SEED: u64 = 1;
/// How long `magic` may take to be solved.
pub const MAGIC_SECONDS: u64 = 60;
/// How long `kql` runs.
pub const KQL_SECONDS: u64 = 30;

/// `cargo xtask fuzz smoke`'s arguments.
#[derive(Debug, Args)]
pub struct SmokeArgs {
    /// The seed `magic` starts from
    #[arg(long, default_value_t = MAGIC_SEED)]
    pub seed: u64,
}

/// Whether a run of `magic` solved it: the engine ended on a crash it saved.
#[must_use]
pub fn magic_solved(code: Option<i32>, crashes: usize) -> bool {
    crashes > 0 && code != Some(0)
}

/// Whether a run of `kql` was clean: it ran out its time and found nothing.
#[must_use]
pub fn kql_clean(code: Option<i32>, crashes: usize) -> bool {
    crashes == 0 && code == Some(0)
}

/// Runs the two checks: the exit code.
///
/// # Errors
/// When the engine cannot be built or started.
pub fn run(args: &SmokeArgs) -> Result<u8> {
    let binary = build()?;
    let scratch = tempfile::tempdir().context("make a scratch directory")?;
    let mut failed = false;

    let out = scratch.path().join("magic");
    eprintln!("smoke: magic, seed {}, up to {MAGIC_SECONDS} s", args.seed);
    let started = std::time::Instant::now();
    let outcome = run_engine(&binary, "magic", MAGIC_SECONDS, Some(args.seed), &out)?;
    let solved = magic_solved(outcome.code, outcome.crashes.len());
    eprintln!(
        "smoke: magic {} in {:.1} s",
        if solved { "solved" } else { "NOT solved" },
        started.elapsed().as_secs_f64()
    );
    failed |= !solved;

    let out = scratch.path().join("kql");
    eprintln!("smoke: kql, {KQL_SECONDS} s");
    let outcome = run_engine(&binary, "kql", KQL_SECONDS, None, &out)?;
    let clean = kql_clean(outcome.code, outcome.crashes.len());
    eprintln!("smoke: kql {}", if clean { "ran clean" } else { "FAILED" });
    if !clean {
        keep(&outcome.crashes);
    }
    failed |= !clean;
    Ok(u8::from(failed))
}

/// Copies the crashes out of the scratch directory, which goes away with this run.
fn keep(crashes: &[std::path::PathBuf]) {
    let Some(first) = crashes.first() else { return };
    let kept = Path::new("target/fuzz-smoke-crashes");
    if std::fs::create_dir_all(kept).is_ok() {
        for file in crashes {
            if let Some(name) = file.file_name() {
                let _ = std::fs::copy(file, kept.join(name));
            }
        }
        eprintln!(
            "smoke: crashes kept in {} (first {})",
            kept.display(),
            first.display()
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn magic_is_solved_by_a_saved_crash_and_not_by_a_quiet_run() {
        assert!(magic_solved(Some(55), 1));
        assert!(magic_solved(None, 2));
        assert!(!magic_solved(Some(0), 0));
        assert!(
            !magic_solved(Some(55), 0),
            "an exit with no input saved is not a finding"
        );
        assert!(!magic_solved(Some(0), 1));
    }

    #[test]
    fn kql_is_clean_when_it_runs_out_its_time() {
        assert!(kql_clean(Some(0), 0));
        assert!(!kql_clean(Some(55), 1));
        assert!(!kql_clean(Some(0), 1));
        assert!(!kql_clean(Some(2), 0));
        assert!(!kql_clean(None, 0));
    }
}
