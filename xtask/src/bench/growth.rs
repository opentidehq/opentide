//! `cargo xtask bench --growth SMALL.json LARGE.json`: whether a command's
//! time grows with the workspace, or faster.
//!
//! The budgets hold a command to a time on a workspace of 500 rules, where a
//! walk of every object for each object is still cheap: `opentide generate
//! docs` took 0.9 s there and 126 s on 5,000 rules (1.4.0). Two reports of one
//! binary on one machine need no budget: ten times the objects may cost ten
//! times the time, and something more (`slack`). Like [`super::check`], this
//! module is pure: it reads two reports.

use super::report::Report;
use anyhow::{Context, Result, ensure};
use std::fmt::Write as _;

/// How far over the workspaces' ratio a command may grow: 1.5 is 15 times the
/// time for 10 times the objects. Each is a fifth or more over the most that the
/// command measured, on busy machines too, and under what 1.4.0's scan made of
/// it on a quiet one (`lint` aside, which that scan did not slow).
///
/// | Command | Measured | With the scan |
/// |---|---|---|
/// | `validate` | 6 to 9 times | 13 to 16 |
/// | `lint` | 6 to 8 | 7 |
/// | `deploy --dry-run` | 7 to 12 | 14 to 17 |
/// | `generate exports navigator` | 7 to 9 | 31 to 45 |
/// | `generate docs` | 12 to 21 | 65 to 81 |
fn slack(id: &str) -> f64 {
    match id {
        "validate_clean" | "lint" => 1.2,
        // Its pages grow 35 times: a technique's lists every rule that covers it.
        "generate_docs" => 4.0,
        _ => 1.5,
    }
}

/// One command at both sizes.
#[derive(Clone, Debug, PartialEq)]
pub struct Growth {
    /// The command's id ([`super::Scenario::id`]).
    pub id: String,
    /// Its median time on the small workspace, in seconds.
    pub small_s: f64,
    /// Its median time on the large one.
    pub large_s: f64,
    /// The largest `large_s` that passes.
    pub limit_s: f64,
}

impl Growth {
    /// Whether the command grew no faster than its workspace, within its
    /// `slack`.
    pub fn passed(&self) -> bool {
        self.large_s <= self.limit_s
    }
}

/// Every command of `large` against the same one of `small`.
///
/// # Errors
///
/// The two are not one binary's runs on one machine at two sizes, or a command
/// of `large` was not measured in both.
pub fn growth(small: &Report, large: &Report) -> Result<Vec<Growth>> {
    ensure!(
        small.scale < large.scale,
        "the first report's workspace (scale {}) is not smaller than the second's (scale {})",
        small.scale,
        large.scale
    );
    ensure!(
        (&small.host, &small.oracle, &small.git_sha)
            == (&large.host, &large.oracle, &large.git_sha),
        "the two reports are not of one binary on one machine"
    );
    ensure!(
        !large.results.is_empty(),
        "the second report has no command"
    );
    let ratio = f64::from(large.scale) / f64::from(small.scale);
    let median = |report: &Report, id: &str| {
        report
            .results
            .iter()
            .find(|result| result.id == id)
            .and_then(|result| result.median_s)
            .with_context(|| format!("{id} was not measured at scale {}", report.scale))
    };
    large
        .results
        .iter()
        .map(|result| {
            let small_s = median(small, &result.id)?;
            Ok(Growth {
                id: result.id.clone(),
                small_s,
                large_s: median(large, &result.id)?,
                limit_s: small_s * ratio * slack(&result.id),
            })
        })
        .collect()
}

/// The job summary: a table with a row per command.
pub fn table(growths: &[Growth]) -> String {
    let mut out = String::from(
        "### Growth with the workspace\n\n| Command | Small | Large | Growth | Limit | Result |\n\
         |---|---:|---:|---:|---:|---|\n",
    );
    for growth in growths {
        let _ = writeln!(
            out,
            "| {} | {:.3} s | {:.3} s | {:.1}x | {:.1}x | {} |",
            growth.id,
            growth.small_s,
            growth.large_s,
            growth.large_s / growth.small_s,
            growth.limit_s / growth.small_s,
            if growth.passed() {
                "✅ pass"
            } else {
                "❌ grows faster than the workspace"
            }
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bench::report::{CommandResult, Host, SCHEMA_VERSION, Sample};

    /// A report at `scale` of commands with these times.
    fn report(scale: u32, times: &[(&str, f64)]) -> Report {
        Report {
            schema_version: SCHEMA_VERSION,
            engine: "rust".into(),
            scale,
            seed: Some(20_261_107),
            runs: 1,
            warmup: 0,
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

    /// The times of 1.4.1 and of the fix: a scan of the family for each link
    /// passes every budget at scale 1 and fails here.
    #[test]
    fn a_command_that_grows_with_the_square_of_the_workspace_fails() {
        let held = |[validate, dry_run, docs, navigator]: [f64; 4]| {
            [
                ("validate_clean", validate),
                ("deploy_dry_run", dry_run),
                ("generate_docs", docs),
                ("generate_exports_navigator", navigator),
            ]
        };
        let small = report(1, &held([0.140, 0.202, 0.379, 0.052]));
        let fixed = report(10, &held([1.15, 1.85, 6.26, 0.406]));
        let small_scanning = report(1, &held([0.195, 0.227, 0.806, 0.073]));
        let scanning = report(10, &held([3.03, 3.89, 65.1, 3.30]));
        let passed = |small: &Report, large: &Report| -> Vec<bool> {
            let growths = growth(small, large).unwrap();
            growths.iter().map(Growth::passed).collect()
        };
        assert_eq!(passed(&small, &fixed), [true; 4]);
        assert_eq!(passed(&small_scanning, &scanning), [false; 4]);
        let shown = table(&growth(&small_scanning, &scanning).unwrap());
        for row in [
            "| validate_clean | 0.195 s | 3.030 s | 15.5x | 12.0x | ❌",
            "| generate_docs | 0.806 s | 65.100 s | 80.8x | 40.0x | ❌",
        ] {
            assert!(shown.contains(row), "{shown}");
        }
    }

    /// The limit follows the two sizes, and only the commands of the large
    /// report are compared.
    #[test]
    fn a_command_may_cost_half_as_much_again_as_its_workspace_grew() {
        let small = report(2, &[("info", 1.0), ("generate_docs", 1.0)]);
        let grew = |seconds: f64| growth(&small, &report(6, &[("info", seconds)])).unwrap();
        assert_eq!(grew(4.4).len(), 1);
        assert!(grew(4.4)[0].passed());
        assert!(!grew(4.6)[0].passed());
    }

    #[test]
    fn reports_that_cannot_be_compared_are_refused() {
        let small = report(1, &[("lint", 1.0)]);
        let large = report(10, &[("lint", 1.0)]);
        let refused =
            |small: &Report, large: &Report| growth(small, large).unwrap_err().to_string();
        assert!(refused(&large, &small).contains("not smaller"));
        assert!(refused(&small, &small).contains("not smaller"));
        let other = Report {
            oracle: Some("/other/opentide".into()),
            ..large.clone()
        };
        assert!(refused(&small, &other).contains("one binary"));
        assert!(refused(&small, &report(10, &[])).contains("no command"));
        assert!(
            refused(&small, &report(10, &[("load", 1.0)]))
                .contains("load was not measured at scale 1")
        );
    }
}
