//! Running one input in a process of its own, and shrinking an input that fails (#2762).
//!
//! A failing target ends its process (the fuzz profile aborts on a panic), so the commands that
//! must go on after a failure, `triage` and the supervisor's handling of an unsigned crash, run
//! each input through `opentide-fuzz-engine probe`: the same panic hook, time limit and memory cap as
//! a fuzzing run, one input, a signature file when it fails.

use crate::guard::{self, Failure, Kind};
use anyhow::{Context, Result};
use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Runs the input in `path` on `target` in a process of its own: `None` when it passes, the
/// failure's signature when it does not.
///
/// # Errors
/// When the engine cannot be started or the input cannot be read.
pub fn probe(exe: &Path, target: &str, path: &Path, rss_limit_mb: u64) -> Result<Option<Failure>> {
    let bytes = std::fs::read(path).with_context(|| path.display().to_string())?;
    let scratch = tempfile::tempdir().context("make a scratch directory")?;
    let sidecar = scratch.path().join("signature.json");
    let output = Command::new(exe)
        .args(["probe", target])
        .arg(path)
        .arg("--sidecar")
        .arg(&sidecar)
        .args(["--rss-limit-mb", &rss_limit_mb.to_string()])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .output()
        .context("run the engine's probe")?;
    if output.status.success() {
        return Ok(None);
    }
    if let Some(signature) = guard::read(&sidecar) {
        return Ok(Some(signature));
    }
    // No panic and no limit: a stack overflow (the runtime prints it, then aborts) or a signal.
    let stderr = String::from_utf8_lossy(&output.stderr);
    let what = if stderr.contains("has overflowed its stack") {
        "stack overflow".to_string()
    } else if let Some(signal) = output.status.signal() {
        format!("signal {signal}")
    } else {
        format!("exit status {:?}", output.status.code())
    };
    Ok(Some(Failure::new(
        Kind::Crash,
        &what,
        None,
        None,
        target,
        &bytes,
    )))
}

/// How hard [`shrink`] may try.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// The most runs.
    pub probes: usize,
    /// The most time.
    pub time: Duration,
}

/// What [`shrink`] did.
#[derive(Debug, PartialEq, Eq)]
pub struct Shrunk {
    /// The smallest input found that still fails with the signature.
    pub bytes: Vec<u8>,
    /// Runs made.
    pub probes: usize,
}

/// Removes chunks of `bytes`, from half of it down to one byte, for as long as `fails` says the
/// rest still fails the same way, and again until a pass removes nothing (the `ddmin` of Zeller and
/// Hildebrandt, without the complements). `fails` gets the candidate and says whether it keeps the
/// signature.
pub fn shrink(bytes: &[u8], budget: Budget, fails: &mut dyn FnMut(&[u8]) -> bool) -> Shrunk {
    let started = Instant::now();
    let mut current = bytes.to_vec();
    let mut probes = 0;
    let spent = |probes: usize| probes >= budget.probes || started.elapsed() >= budget.time;
    'passes: loop {
        let before = current.len();
        let mut chunk = (current.len() / 2).max(1);
        loop {
            let mut at = 0;
            while at < current.len() {
                if spent(probes) {
                    break 'passes;
                }
                let end = (at + chunk).min(current.len());
                let mut candidate = Vec::with_capacity(current.len() - (end - at));
                candidate.extend_from_slice(&current[..at]);
                candidate.extend_from_slice(&current[end..]);
                probes += 1;
                if fails(&candidate) {
                    current = candidate;
                } else {
                    at = end;
                }
            }
            if chunk == 1 {
                break;
            }
            chunk = (chunk / 2).max(1);
        }
        if current.len() == before {
            break;
        }
    }
    Shrunk {
        bytes: current,
        probes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const BUDGET: Budget = Budget {
        probes: 10_000,
        time: Duration::from_secs(60),
    };

    #[test]
    fn an_input_shrinks_to_the_bytes_the_failure_needs() {
        let input = b"prefix....BOOM....suffix and more bytes after it";
        let mut fails = |bytes: &[u8]| bytes.windows(4).any(|w| w == b"BOOM");
        let shrunk = shrink(input, BUDGET, &mut fails);
        assert_eq!(shrunk.bytes, b"BOOM");
        assert!(shrunk.probes > 0);
    }

    #[test]
    fn two_separate_bytes_the_failure_needs_both_stay() {
        let mut fails = |bytes: &[u8]| bytes.contains(&b'a') && bytes.contains(&b'z');
        let shrunk = shrink(b"..a......z..", BUDGET, &mut fails);
        assert_eq!(shrunk.bytes, b"az");
    }

    #[test]
    fn an_input_that_always_fails_shrinks_to_nothing_and_one_that_never_does_stays() {
        let mut always = |_: &[u8]| true;
        assert!(shrink(b"abc", BUDGET, &mut always).bytes.is_empty());
        let mut never = |_: &[u8]| false;
        assert_eq!(shrink(b"abc", BUDGET, &mut never).bytes, b"abc");
        assert!(shrink(b"", BUDGET, &mut never).bytes.is_empty());
    }

    #[test]
    fn the_budget_stops_the_search() {
        let mut fails = |bytes: &[u8]| bytes.windows(4).any(|w| w == b"BOOM");
        let input = format!("{}BOOM{}", "x".repeat(200), "y".repeat(200));
        let tight = Budget {
            probes: 3,
            time: Duration::from_secs(60),
        };
        let shrunk = shrink(input.as_bytes(), tight, &mut fails);
        assert_eq!(shrunk.probes, 3);
        assert!(shrunk.bytes.len() > 4, "stopped early");
        assert!(fails(&shrunk.bytes), "what is left still fails");
    }

    #[test]
    fn chunks_start_at_half_and_halve_to_one_byte() {
        let mut lengths = Vec::new();
        let mut never = |bytes: &[u8]| {
            lengths.push(bytes.len());
            false
        };
        let shrunk = shrink(b"abcdefgh", BUDGET, &mut never);
        assert_eq!(shrunk.bytes, b"abcdefgh");
        // Chunks of 4 (two), of 2 (four), of 1 (eight), each cut from a whole input of 8.
        let mut wanted = vec![4; 2];
        wanted.extend([6; 4]);
        wanted.extend([7; 8]);
        assert_eq!(lengths, wanted);
        assert_eq!(shrunk.probes, 14);
    }

    #[test]
    fn a_three_byte_input_is_cut_one_byte_at_a_time() {
        let mut seen = Vec::new();
        let mut fails = |bytes: &[u8]| {
            seen.push(bytes.to_vec());
            false
        };
        assert_eq!(shrink(b"xyz", BUDGET, &mut fails).probes, 3);
        // 3 bytes: a chunk of 1 (3 / 2) only, so each byte is cut once.
        assert_eq!(seen, [b"yz".to_vec(), b"xz".to_vec(), b"xy".to_vec()]);
    }
}
