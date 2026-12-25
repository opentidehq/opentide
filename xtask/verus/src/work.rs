//! Each crate's proving work, read from the report Verus prints for it
//! (`--output-json --time-expanded`).
//!
//! Z3 counts what it does in units of its own (`rlimit-count`, the count behind
//! `#[verifier::rlimit(..)]`). For one release of Verus on one platform the count
//! of a proof is the same on every run, however fast the machine and whatever
//! proves beside it, which no time is: so it is what a crate's budget holds
//! ([`crate::budgets`]).
//!
//! `cargo verus` passes each crate's report on, a JSON document of many lines,
//! between the lines `{` and `}`. Cargo forwards it line by line, so the reports
//! of two crates that finish at the same instant can come out mixed. Which line
//! is whose is then lost, and [`split`] counts such reports instead of reading
//! them.

use anyhow::{Context, Result};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

/// What Verus's options must hold for [`read`] to have a report to read.
pub const REPORT_ARGS: [&str; 2] = ["--output-json", "--time-expanded"];

/// What `cargo verus` printed on its standard output.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Printed {
    /// Each whole report.
    pub reports: Vec<String>,
    /// The reports that came out mixed, or cut short.
    pub mixed: usize,
    /// Everything outside a report, for the log.
    pub rest: String,
}

/// Splits `cargo verus`'s standard output into the crates' reports and the rest.
pub fn split(stdout: &str) -> Printed {
    let mut printed = Printed::default();
    let mut open = 0_usize;
    let mut begun = 0_usize;
    let mut report = String::new();
    for line in stdout.lines() {
        if line == "{" {
            open += 1;
            begun += 1;
        }
        if open == 0 {
            printed.rest.push_str(line);
            printed.rest.push('\n');
            continue;
        }
        report.push_str(line);
        report.push('\n');
        if line == "}" {
            open -= 1;
        }
        if open == 0 {
            let whole = std::mem::take(&mut report);
            if begun == 1 {
                printed.reports.push(whole);
            } else {
                printed.mixed += begun;
            }
            begun = 0;
        }
    }
    printed.mixed += begun;
    printed
}

/// What the solver did for one crate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Work {
    /// The proof obligations that hold (Verus's `N verified`).
    pub verified: u64,
    /// The solver's work, in Z3's resource units.
    pub units: u64,
    /// Each function the solver worked for and its part of `units`, the most first.
    pub functions: Vec<(String, u64)>,
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
struct Report {
    verification_results: Results,
    times_ms: Times,
}

#[derive(Deserialize)]
struct Results {
    verified: u64,
}

#[derive(Deserialize)]
struct Times {
    smt: Smt,
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
struct Smt {
    rlimit_run: u64,
    smt_run_module_times: Vec<Module>,
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
struct Module {
    function_breakdown: Vec<Function>,
}

#[derive(Deserialize)]
struct Function {
    function: String,
    rlimit: u64,
}

/// The work of each crate in `reports`, under its package's name. A report names no crate but in
/// the paths of its functions, so one with nothing to prove is left out. A crate that a build
/// script uses too is compiled, and so proved, twice (`opentide-core`, for `opentide-schema`'s):
/// the greater of the two counts is its work, as the longer of the two is its time.
pub fn read(reports: &[String]) -> Result<BTreeMap<String, Work>> {
    let mut crates = BTreeMap::new();
    for text in reports {
        let report: Report = serde_json::from_str(text)
            .context("parse a crate's report (did Verus change its --output-json?)")?;
        let mut functions: Vec<(String, u64)> = report
            .times_ms
            .smt
            .smt_run_module_times
            .into_iter()
            .flat_map(|module| module.function_breakdown)
            .map(|function| (function.function, function.rlimit))
            .collect();
        functions.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let Some((first, _)) = functions.first() else {
            continue;
        };
        let name = package(first);
        let work = Work {
            verified: report.verification_results.verified,
            units: report.times_ms.smt.rlimit_run,
            functions,
        };
        match crates.entry(name) {
            Entry::Vacant(entry) => {
                entry.insert(work);
            }
            Entry::Occupied(mut entry) if entry.get().units < work.units => {
                entry.insert(work);
            }
            Entry::Occupied(_) => {}
        }
    }
    Ok(crates)
}

/// The package of the function at `path`: `opentide-ecs` for `opentide_ecs::check::merge`.
fn package(path: &str) -> String {
    path.split("::").next().unwrap_or(path).replace('_', "-")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A report as Verus 0.2026.11.29 prints it, with the fields read here and a few beside them.
    fn report(krate: &str, functions: &[(&str, u64)]) -> String {
        let breakdown: Vec<_> = functions
            .iter()
            .map(|(name, units)| {
                serde_json::json!({
                    "function": format!("{krate}::{name}"), "mode:": "proof", "time": 1,
                    "rlimit": units, "success": true,
                })
            })
            .collect();
        let units: u64 = functions.iter().map(|(_, units)| units).sum();
        let report = serde_json::json!({
            "func-details": {"vstd::view::View::view": {"obligation_proof_notes": []}},
            "verification-results": {"success": true, "verified": functions.len(), "errors": 0},
            "times-ms": {
                "num-threads": 2,
                "smt": {
                    "rlimit-init": 7, "smt-run": 6062, "rlimit-run": units,
                    "smt-run-module-times": [{"module": "m", "function-breakdown": breakdown}],
                },
            },
        });
        serde_json::to_string_pretty(&report).unwrap() + "\n"
    }

    #[test]
    fn each_report_is_its_crates_work_with_the_costliest_function_first() {
        let a = report(
            "opentide_ecs",
            &[("check::a", 5), ("check::b", 90), ("c", 5)],
        );
        let b = report("opentide_core", &[("tree::read", 1_000_000)]);
        let printed = split(&format!("{a}{b}"));
        assert_eq!(printed.mixed, 0);
        assert_eq!(printed.rest, "");
        assert_eq!(printed.reports, [a, b]);
        let work = read(&printed.reports).unwrap();
        let ecs = &work["opentide-ecs"];
        assert_eq!((ecs.verified, ecs.units), (3, 100));
        let order: Vec<&str> = ecs
            .functions
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();
        assert_eq!(
            order,
            [
                "opentide_ecs::check::b",
                "opentide_ecs::c",
                "opentide_ecs::check::a"
            ]
        );
        assert_eq!(work["opentide-core"].units, 1_000_000);
        assert_eq!(work.len(), 2);
    }

    #[test]
    fn what_is_printed_outside_a_report_is_kept_for_the_log() {
        let a = report("opentide_ecs", &[("a", 5)]);
        let printed = split(&format!("before\n{a}after\n"));
        assert_eq!(printed.rest, "before\nafter\n");
        assert_eq!(printed.reports, [a]);
    }

    #[test]
    fn mixed_reports_are_counted_and_never_read() {
        let a = report("opentide_ecs", &[("a", 5)]);
        let b = report("opentide_core", &[("b", 6)]);
        let c = report("opentide_spl", &[("c", 7)]);
        let (head, tail) = a.split_at(a.find("  \"times-ms\"").unwrap());
        // `b` came out in the middle of `a`; `c`, after both, is whole.
        let printed = split(&format!("{head}{b}{tail}{c}"));
        assert_eq!(printed.mixed, 2);
        assert_eq!(printed.reports, [c]);
        assert_eq!(printed.rest, "");
        // A report cut short is no report either.
        let printed = split(head);
        assert_eq!((printed.mixed, printed.reports.len()), (1, 0));
    }

    #[test]
    fn a_crate_with_nothing_to_prove_has_no_work() {
        assert!(read(&[report("opentide_real", &[])]).unwrap().is_empty());
    }

    #[test]
    fn a_report_in_another_format_is_an_error() {
        let renamed = report("opentide_ecs", &[("a", 5)]).replace("rlimit-run", "rlimit-ran");
        let error = format!("{:#}", read(&[renamed]).unwrap_err());
        assert!(
            error.contains("did Verus change its --output-json?"),
            "{error}"
        );
    }

    #[test]
    fn of_two_proofs_of_equal_work_the_first_stands() {
        let one = report("opentide_core", &[("a", 8)]);
        let two = report("opentide_core", &[("a", 5), ("markdown", 3)]);
        for (order, verified) in [([one.clone(), two.clone()], 1), ([two, one], 2)] {
            let work = read(&order).unwrap();
            assert_eq!(work["opentide-core"].verified, verified);
        }
    }

    #[test]
    fn a_crate_proved_twice_counts_its_costlier_proof() {
        let less = report("opentide_core", &[("a", 5)]);
        let more = report("opentide_core", &[("a", 5), ("markdown", 3)]);
        for order in [[less.clone(), more.clone()], [more, less]] {
            let work = read(&order).unwrap();
            assert_eq!(work["opentide-core"].units, 8);
            assert_eq!(work["opentide-core"].verified, 2);
        }
    }
}
