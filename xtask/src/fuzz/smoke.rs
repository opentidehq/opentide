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

    let out = scratch.path().join("magic");
    eprintln!("smoke: magic, seed {}, up to {MAGIC_SECONDS} s", args.seed);
    let started = std::time::Instant::now();
    let seed_file = root.join(MAGIC_SEED_FILE);
    let outcome = run_engine(
        &binary,
        "magic",
        MAGIC_SECONDS,
        Some(args.seed),
        &out,
        &[seed_file],
    )?;
    let inputs: Vec<Vec<u8>> = outcome
        .crashes
        .iter()
        .filter_map(|file| std::fs::read(file).ok())
        .collect();
    let solved = magic_solved(outcome.code, &inputs);
    eprintln!(
        "smoke: magic {} in {:.1} s",
        if solved { "solved" } else { "NOT solved" },
        started.elapsed().as_secs_f64()
    );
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
    fn kql_is_clean_when_it_runs_out_its_time() {
        assert!(kql_clean(Some(0), 0));
        assert!(!kql_clean(Some(134), 1));
        assert!(!kql_clean(Some(0), 1));
        assert!(!kql_clean(Some(2), 0));
        assert!(!kql_clean(None, 0));
    }
}
