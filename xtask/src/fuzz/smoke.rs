//! `cargo xtask fuzz smoke`: the engine finds what it should, and a real target
//! survives a short run.

use super::{build, run_engine, run_engine_with};
use anyhow::{Context, Result};
use clap::Args;
use std::path::Path;

/// The seeds, fixed, `magic` is tried from, in this order, until one solves it (see ADR 0020).
///
/// CmpLog is incomplete, so whether a seed solves `magic` depends on the instrumented binary's
/// layout, which any change to the crate moves (#3059: seed 1 solved it in 0.2 s on one commit
/// and not in 60 s on the next). A check that passes when any of a few seeds solves it fails on
/// what it is for, a change that breaks the tracing (every seed fails, and `--no-cmplog` shows
/// it), and not on code that has nothing to do with it.
pub const MAGIC_SEEDS: [u64; 4] = [1, 2, 3, 4];
/// How long `magic` may take to be solved, over all the seeds.
pub const MAGIC_SECONDS: u64 = 60;
/// How long each seed gets: a seed that solves it does so within a second, so the budget is
/// split, not stretched.
pub const MAGIC_SECONDS_PER_SEED: u64 = MAGIC_SECONDS / MAGIC_SEEDS.len() as u64;
/// How long `kql` runs.
pub const KQL_SECONDS: u64 = 30;

/// `cargo xtask fuzz smoke`'s arguments.
#[derive(Debug, Args)]
pub struct SmokeArgs {
    /// Try `magic` from this one seed instead of [`MAGIC_SEEDS`]
    #[arg(long)]
    pub seed: Option<u64>,
    /// Run the engine without comparison tracing: `magic` must then stay unsolved and the
    /// smoke run fails, which shows that the check is not satisfied by luck
    #[arg(long)]
    pub no_cmplog: bool,
}

/// The seeds `magic` is tried from: the one asked for, else [`MAGIC_SEEDS`].
#[must_use]
pub fn magic_seeds(asked: Option<u64>) -> Vec<u64> {
    asked.map_or_else(|| MAGIC_SEEDS.to_vec(), |seed| vec![seed])
}

/// The two constants `magic` (`crates/opentide-fuzz/src/targets/builtin.rs`) compares against,
/// little-endian, in the order it draws them: what a solving input begins with.
pub const MAGIC_INPUT: [u8; 12] = [
    0x21, 0x4c, 0x51, 0x4b, // 0x4b51_4c21
    0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, // 0x1122_3344_5566_7788
];

/// The seed file `magic` starts from, so that the run does not rest on one lucky random seed:
/// twelve zero bytes, which hold room for both draws.
pub const MAGIC_SEED_FILE: &str = "crates/opentide-fuzz/seeds/magic/zeros";

/// Whether a run of `magic` solved it: the engine ended on a crash, and a saved input is one
/// that begins with the two constants (an unrelated crash does not pass).
#[must_use]
pub fn magic_solved(code: Option<i32>, crashes: &[Vec<u8>]) -> bool {
    code != Some(0) && crashes.iter().any(|input| input.starts_with(&MAGIC_INPUT))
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
    let root = super::workspace()?.root;
    let scratch = tempfile::tempdir().context("make a scratch directory")?;
    let mut failed = false;

    let seeds = magic_seeds(args.seed);
    let each = if args.seed.is_some() {
        MAGIC_SECONDS
    } else {
        MAGIC_SECONDS_PER_SEED
    };
    let extra: &[&str] = if args.no_cmplog {
        &["--no-cmplog"]
    } else {
        &[]
    };
    let seed_file = root.join(MAGIC_SEED_FILE);
    let started = std::time::Instant::now();
    let mut solved = false;
    for (attempt, seed) in seeds.iter().enumerate() {
        let out = scratch.path().join(format!("magic-{attempt}"));
        eprintln!("smoke: magic, seed {seed}, up to {each} s");
        let outcome = run_engine_with(
            &binary,
            "magic",
            each,
            Some(*seed),
            &out,
            std::slice::from_ref(&seed_file),
            extra,
        )?;
        let inputs: Vec<Vec<u8>> = outcome
            .crashes
            .iter()
            .filter_map(|file| std::fs::read(file).ok())
            .collect();
        solved = magic_solved(outcome.code, &inputs);
        if solved {
            eprintln!(
                "smoke: magic solved from seed {seed} (try {} of {}) in {:.1} s",
                attempt + 1,
                seeds.len(),
                started.elapsed().as_secs_f64()
            );
            break;
        }
        eprintln!("smoke: magic not solved from seed {seed} in {each} s");
    }
    if !solved {
        eprintln!(
            "smoke: magic NOT solved from any of {} seed(s) in {:.1} s",
            seeds.len(),
            started.elapsed().as_secs_f64()
        );
    }
    failed |= !solved;

    let out = scratch.path().join("kql");
    eprintln!("smoke: kql, {KQL_SECONDS} s");
    let outcome = run_engine(&binary, "kql", KQL_SECONDS, None, &out, &[])?;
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
    // The runner goes away with its files: the log holds each input, to replay
    // with `cargo xtask fuzz replay` as the issue's recipe says (#3051).
    for file in crashes {
        if let Ok(input) = std::fs::read(file) {
            eprint!("{}", crash_report(file, &input));
        }
    }
}

/// A crash input as the log shows it: its name, its size and the bytes in
/// base64, which `base64 -d` turns back into the file.
fn crash_report(file: &Path, input: &[u8]) -> String {
    use base64::Engine as _;
    let name = file.file_name().map_or_else(
        || file.display().to_string(),
        |name| name.to_string_lossy().into_owned(),
    );
    format!(
        "smoke: crash input {name} ({} bytes), base64:\n{}\n",
        input.len(),
        base64::engine::general_purpose::STANDARD.encode(input)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn magic_is_solved_by_a_crash_input_that_holds_the_constants() {
        let mut solving = MAGIC_INPUT.to_vec();
        solving.extend_from_slice(b"tail");
        assert!(magic_solved(Some(134), &[solving.clone()]));
        assert!(magic_solved(None, &[vec![1, 2, 3], solving.clone()]));
        assert!(!magic_solved(Some(0), &[]));
        assert!(
            !magic_solved(Some(134), &[]),
            "an exit with no input saved is not a finding"
        );
        assert!(!magic_solved(Some(0), &[solving]));
        assert!(
            !magic_solved(Some(134), &[vec![0; 12], MAGIC_INPUT[..11].to_vec()]),
            "an unrelated crash, or one constant, is not magic"
        );
    }

    /// #3051: a failed smoke run left no input to replay. The log shows each
    /// one in base64, and the text decodes to the file.
    #[test]
    fn a_crash_input_is_printed_in_base64() {
        use base64::Engine as _;
        let report = crash_report(Path::new("/tmp/x/kql/crashes/abc"), &[0, 255, b'a']);
        assert_eq!(report, "smoke: crash input abc (3 bytes), base64:\nAP9h\n");
        let text = report.lines().last().unwrap_or_default();
        let bytes = base64::engine::general_purpose::STANDARD.decode(text);
        assert_eq!(bytes.ok(), Some(vec![0, 255, b'a']));
    }

    #[test]
    fn magic_is_tried_from_several_seeds_unless_one_is_asked_for() {
        assert_eq!(magic_seeds(None), MAGIC_SEEDS.to_vec());
        assert!(
            MAGIC_SEEDS.len() > 1,
            "one seed is the layout lottery of #3059"
        );
        assert_eq!(magic_seeds(Some(9)), vec![9]);
        // The seeds share the budget the one seed had.
        assert!(MAGIC_SECONDS_PER_SEED * MAGIC_SEEDS.len() as u64 <= MAGIC_SECONDS);
        let mut distinct = MAGIC_SEEDS.to_vec();
        distinct.dedup();
        assert_eq!(distinct.len(), MAGIC_SEEDS.len());
    }

    #[test]
    fn kql_is_clean_when_it_runs_out_its_time() {
        assert!(kql_clean(Some(0), 0));
        assert!(!kql_clean(Some(134), 1));
        assert!(!kql_clean(Some(0), 1));
        assert!(!kql_clean(Some(2), 0));
        assert!(!kql_clean(None, 0));
    }
}
