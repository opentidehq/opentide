//! `cargo xtask bench --beside BUDGETS BASE.json BENCH.json`: whether a commit
//! is slower than a base commit, both measured on one machine.
//!
//! A time over the base branch's last results may be the machine's, or a change
//! merged since. Results of another day or CPU model cannot tell; the two
//! commits side by side can. Like [`super::check`], this module is pure: it
//! reads two reports.

use super::check::{self, Policy};
use super::report::Report;
use anyhow::{Context, Result, ensure};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// One command at both commits.
#[derive(Clone, Debug, PartialEq)]
pub struct Beside {
    /// The command's id ([`super::Scenario::id`]).
    pub id: String,
    /// Its median time at the base commit, in seconds.
    pub base_s: f64,
    /// Its median time at this commit.
    pub head_s: f64,
    /// Whether this commit is slower by more than the policy allows.
    pub slower: bool,
}

/// Every command's time in `head` against the same one in `base`, by the
/// tolerance and noise floor of `policy`. A peak RSS does not depend on the
/// machine's speed, so no second machine is asked about one.
///
/// # Errors
///
/// The two reports cannot be compared, do not hold the same commands, or one
/// of them has a command without a time.
pub fn beside(base: &Report, head: &Report, policy: &Policy) -> Result<Vec<Beside>> {
    ensure!(
        !base.results.is_empty() && !head.results.is_empty(),
        "a report has no command"
    );
    if let Some(why) = check::incomparable(head, base) {
        anyhow::bail!("the two reports cannot be compared: {why}");
    }
    let ids = |report: &Report| -> BTreeSet<String> {
        report.results.iter().map(|r| r.id.clone()).collect()
    };
    ensure!(
        ids(base) == ids(head),
        "the two reports do not hold the same commands"
    );
    let median = |report: &Report, id: &str, which: &str| {
        report
            .results
            .iter()
            .find(|result| result.id == id)
            .and_then(|result| result.median_s)
            .with_context(|| format!("{id} was not measured at {which}"))
    };
    head.results
        .iter()
        .map(|result| {
            let base_s = median(base, &result.id, "the base commit")?;
            let head_s = median(head, &result.id, "this commit")?;
            Ok(Beside {
                id: result.id.clone(),
                base_s,
                head_s,
                slower: check::regressed(head_s, base_s, policy.regression, policy.noise_floor_s),
            })
        })
        .collect()
}

/// The job summary: a table with a row per command.
pub fn table(base: &Report, rows: &[Beside]) -> String {
    let sha = base.git_sha.as_deref().unwrap_or("unknown");
    let mut out = format!(
        "### Beside the base commit\n\nTimes alone: a peak RSS never goes to a second machine.\n\n\
         | Command | Base (`{}`) | This commit | Δ | Result |\n|---|---:|---:|---:|---|\n",
        sha.get(..12).unwrap_or(sha)
    );
    for row in rows {
        let _ = writeln!(
            out,
            "| {} | {:.3} s | {:.3} s | {:+.1}% | {} |",
            row.id,
            row.base_s,
            row.head_s,
            (row.head_s / row.base_s - 1.0) * 100.0,
            if row.slower {
                "❌ slower than the base commit"
            } else {
                "✅ pass"
            }
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bench::report::{CommandResult, Host, SCHEMA_VERSION, Sample};

    const POLICY: Policy = Policy {
        regression: 0.10,
        noise_floor_s: 0.02,
        noise_floor_rss_mib: 2.0,
        cross_cpu_regression: 0.20,
        reference_unix: None,
        reference_run: None,
    };

    /// A report of commands with these times.
    fn report(times: &[(&str, f64)]) -> Report {
        Report {
            schema_version: SCHEMA_VERSION,
            engine: "rust".into(),
            scale: 1,
            seed: Some(20_261_107),
            runs: 5,
            warmup: 1,
            oracle: None,
            host: Host::default(),
            workspace_digest: None,
            git_sha: Some("0123456789abcdef".into()),
            created_unix: 0,
            results: times
                .iter()
                .map(|&(id, wall_s)| {
                    let sample = Sample {
                        wall_s,
                        peak_rss_bytes: 1,
                    };
                    CommandResult::measured(id, id, &[sample], None)
                })
                .collect(),
        }
    }

    /// Whether each command of `head` is slower than in `base`.
    fn slower(base: &[(&str, f64)], head: &[(&str, f64)]) -> Vec<bool> {
        let rows = beside(&report(base), &report(head), &POLICY).unwrap();
        rows.iter().map(|row| row.slower).collect()
    }

    #[test]
    fn more_than_a_tenth_over_the_base_and_the_noise_floor_fails() {
        // 0.5 s is exactly a tenth over 5.0 s.
        assert_eq!(slower(&[("lint", 5.0)], &[("lint", 5.5)]), [false]);
        assert_eq!(slower(&[("lint", 5.0)], &[("lint", 5.501)]), [true]);
        // 15% of 0.1 s is under the 20 ms floor.
        assert_eq!(slower(&[("lint", 0.1)], &[("lint", 0.115)]), [false]);
        // Each command on its own, whatever the order.
        assert_eq!(
            slower(
                &[("info", 1.0), ("lint", 1.0)],
                &[("lint", 2.0), ("info", 1.0)]
            ),
            [true, false]
        );
        let base = report(&[("lint", 1.0)]);
        let rows = beside(&base, &report(&[("lint", 2.0)]), &POLICY).unwrap();
        let shown = table(&base, &rows);
        assert!(shown.contains("Base (`0123456789ab`)"), "{shown}");
        assert!(
            shown.contains("| lint | 1.000 s | 2.000 s | +100.0% | ❌"),
            "{shown}"
        );
    }

    #[test]
    fn nothing_that_cannot_be_compared_passes() {
        let one = report(&[("lint", 1.0)]);
        let refused =
            |base: &Report, head: &Report| beside(base, head, &POLICY).unwrap_err().to_string();
        let none = report(&[]);
        for (base, head) in [(&none, &one), (&one, &none), (&none, &none)] {
            assert!(refused(base, head).contains("no command"));
        }
        for other in [
            report(&[("info", 1.0)]),
            report(&[("lint", 1.0), ("info", 1.0)]),
        ] {
            assert!(refused(&one, &other).contains("same commands"));
            assert!(refused(&other, &one).contains("same commands"));
        }
        let mut unmeasured = one.clone();
        unmeasured.results[0].median_s = None;
        assert!(refused(&unmeasured, &one).contains("lint was not measured at the base commit"));
        assert!(refused(&one, &unmeasured).contains("lint was not measured at this commit"));
        let elsewhere = Report {
            runs: 1,
            ..one.clone()
        };
        assert!(refused(&one, &elsewhere).contains("cannot be compared"));
    }
}
