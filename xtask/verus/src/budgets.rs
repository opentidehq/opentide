//! The proof budgets (#2718): the solver's work each crate may cost, in
//! `tests/bench/verus.toml`, and the report that holds a run to them.
//!
//! They hold the work, not the time ([`crate::work`]): the crates prove side by
//! side on a shared machine, so the time of the same proofs differs by two
//! thirds from one run to the next, and by more with each crate added.

use crate::work::Work;
use anyhow::{Context, Result, bail};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// `tests/bench/verus.toml`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Budgets {
    /// How far past its budget a crate may go.
    pub policy: Policy,
    /// Each crate's work, in millions of Z3's resource units.
    #[serde(default)]
    pub budget: BTreeMap<String, f64>,
    /// About how long each crate proves on CI's runner, in seconds: what plans machines and
    /// nights, and holds nothing.
    #[serde(default)]
    pub seconds: BTreeMap<String, f64>,
}

/// The `[policy]` table.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    /// A crate fails past `factor` times its budget plus `slack`.
    pub factor: f64,
    /// Millions of units added to every limit, so that a small crate can take a new proof.
    pub slack: f64,
}

impl Budgets {
    /// Reads the budgets' text.
    pub fn parse(text: &str) -> Result<Self> {
        let budgets: Self = toml::from_str(text).context("parse the proof budgets")?;
        if !(budgets.policy.factor >= 1.0 && budgets.policy.slack >= 0.0) {
            bail!("the proof budgets' policy needs factor >= 1 and slack >= 0");
        }
        if let Some((name, _)) = budgets
            .budget
            .iter()
            .chain(&budgets.seconds)
            .find(|&(_, &value)| !(value.is_finite() && value > 0.0))
        {
            bail!("{name}: a proof budget is a positive number");
        }
        Ok(budgets)
    }
}

/// How one crate's work compares with its budget.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Verdict {
    /// Within its limit.
    Within,
    /// Past `factor` × budget + `slack`: the run fails.
    Over {
        /// The limit it went past.
        limit: f64,
    },
    /// Under `budget / factor` by more than `slack`: advisory, record again.
    Less,
    /// No budget yet: advisory, record one.
    Unbudgeted,
}

/// The budget of `name`: its own entry, or for a crate proved in parts ([`crate::parts`]) the sum
/// of its parts' (`name:1`, `name:2`, ...), which is what a run of the whole crate is held to.
pub fn budget_of(budgets: &Budgets, name: &str) -> Option<f64> {
    if let Some(&budget) = budgets.budget.get(name) {
        return Some(budget);
    }
    let parts: Vec<f64> = (1..)
        .map_while(|number| budgets.budget.get(&crate::parts::unit(name, number)))
        .copied()
        .collect();
    (!parts.is_empty()).then(|| parts.iter().sum())
}

/// The verdict on `work`, in millions of units, against `budgets`' entry for `name`.
pub fn judge(budgets: &Budgets, name: &str, work: f64) -> Verdict {
    let Some(budget) = budget_of(budgets, name) else {
        return Verdict::Unbudgeted;
    };
    let policy = &budgets.policy;
    let limit = budget * policy.factor + policy.slack;
    if work > limit {
        Verdict::Over { limit }
    } else if work + policy.slack < budget / policy.factor {
        Verdict::Less
    } else {
        Verdict::Within
    }
}

/// `units` in millions.
#[expect(
    clippy::cast_precision_loss,
    reason = "a count of units is far below 2^53, and is shown to a tenth of a million"
)]
fn millions(units: u64) -> f64 {
    units as f64 / 1e6
}

/// What one run measured.
#[derive(Debug, Default)]
pub struct Measured {
    /// Each crate's proving time, in seconds ([`crate::timings`]).
    pub times: BTreeMap<String, f64>,
    /// Each crate's work.
    pub work: BTreeMap<String, Work>,
    /// The crates' reports whose lines came out mixed ([`crate::work::split`]).
    pub mixed: usize,
}

impl Measured {
    /// What was measured for the crate `from`, under the name `to`: a part of it.
    pub fn rename(&mut self, from: &str, to: &str) {
        if let Some(seconds) = self.times.remove(from) {
            self.times.insert(to.to_owned(), seconds);
        }
        if let Some(work) = self.work.remove(from) {
            self.work.insert(to.to_owned(), work);
        }
    }
}

/// How many of a crate's functions are named when it is over its budget.
const COSTLIEST: usize = 5;

/// The report of the crates proved: each one's time and work, slowest first,
/// with its verdict when `budgets` is given; and whether every crate is within
/// its limit.
///
/// Cargo leaves out of its report a crate it found fresh: its sources and
/// everything below it unchanged since its last proof, so nothing was proved
/// again. Without `budgets` (a local run) such a crate is listed as fresh.
/// With them it is an error: CI's proof job prunes every workspace crate from
/// its cache (scripts/ci/prune-proof-target.sh), so each one it is asked to
/// prove is rebuilt, and a crate missing from the report means the report is
/// not this run's. A budgeted crate with no work is an error too, unless its
/// report may be one of the mixed ones: the next run counts it.
pub fn report(
    measured: &Measured,
    proved: &[&str],
    budgets: Option<&Budgets>,
) -> Result<(String, bool)> {
    let mut rows: Vec<(&str, f64)> = Vec::with_capacity(proved.len());
    let mut fresh: Vec<&str> = Vec::new();
    for &name in proved {
        match measured.times.get(name) {
            Some(&seconds) => rows.push((name, seconds)),
            None if budgets.is_none() => fresh.push(name),
            None => bail!(
                "{name} is not in the timing report: a budgeted run proves every crate it \
                 names (clear the target's workspace crates first)"
            ),
        }
    }
    rows.sort_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(b.0)));
    let mut out = String::new();
    let mut passed = true;
    let width = proved.iter().map(|name| name.len()).max().unwrap_or(0);
    for (name, seconds) in rows {
        let _ = write!(out, "  {name:<width$}  {seconds:>7.1} s");
        let budget = budgets.and_then(|budgets| budget_of(budgets, name));
        let Some(work) = measured.work.get(name) else {
            out.push_str(match budget {
                None => "  no solver work\n",
                Some(_) if measured.mixed > 0 => {
                    "  not counted: its report came out mixed with another crate's\n"
                }
                Some(_) => bail!("Verus reported no solver work for {name}, which has a budget"),
            });
            continue;
        };
        let counted = millions(work.units);
        let _ = write!(out, "  {counted:>8.1} M  {:>5} proved", work.verified);
        match budgets.map(|budgets| (judge(budgets, name, counted), budget)) {
            None => out.push('\n'),
            Some((Verdict::Over { limit }, Some(budget))) => {
                passed = false;
                let _ = writeln!(out, "  OVER: budget {budget:.1} M, limit {limit:.1} M");
                for (function, units) in work.functions.iter().take(COSTLIEST) {
                    let _ = writeln!(out, "    {:>8.1} M  {function}", millions(*units));
                }
            }
            Some((Verdict::Less, Some(budget))) => {
                let _ = writeln!(out, "  budget {budget:.1} M: less, record again (--record)");
            }
            Some((_, Some(budget))) => {
                let _ = writeln!(out, "  budget {budget:.1} M");
            }
            Some((_, None)) => out.push_str("  no budget: record one (--record)\n"),
        }
    }
    for name in fresh {
        let _ = writeln!(
            out,
            "  {name:<width$}  fresh: unchanged since its last proof, not proved again"
        );
    }
    Ok((out, passed))
}

/// `name` as a TOML key: a crate's as it is, a part's (`opentide-lower:1`) quoted.
fn key(name: &str) -> String {
    if name
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
    {
        name.to_owned()
    } else {
        format!("\"{name}\"")
    }
}

/// `text` (the budgets file) with its `[budget]` table, the file's last,
/// replaced by the work of the crates `proved`, keeping the entries of the
/// crates this run did not count, and every line above the table.
pub fn record(text: &str, work: &BTreeMap<String, Work>, proved: &[&str]) -> Result<String> {
    let budgets = Budgets::parse(text)?;
    let head = text
        .split_once("\n[budget]")
        .map_or(text, |(head, _)| head)
        .trim_end_matches('\n');
    let mut merged = budgets.budget;
    for &name in proved {
        if let Some(work) = work.get(name) {
            // To a tenth of a million, and never the zero that a budget may not be.
            merged.insert(name.to_owned(), millions(work.units).max(0.1));
        }
    }
    let mut out = format!("{head}\n\n[budget]\n");
    for (name, work) in &merged {
        let _ = writeln!(out, "{} = {work:.1}", key(name));
    }
    let written = Budgets::parse(&out)?;
    if written.seconds.len() != budgets.seconds.len() {
        bail!("[budget] is not the last table of the proof budgets: move it there");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    const BUDGETS: &str = "# header\n[policy]\nfactor = 2.0\nslack = 10.0\n\n[seconds]\nopentide-core = 8.0\n\n[budget]\nopentide-core = 20.0\nopentide-old = 5.0\n";

    fn budgets(core: &str) -> Budgets {
        Budgets::parse(&BUDGETS.replace("20.0", core)).unwrap()
    }

    fn work(units: u64) -> Work {
        Work {
            verified: 12,
            units,
            functions: vec![
                ("opentide_core::a".to_owned(), units - 1),
                ("opentide_core::b".to_owned(), 1),
            ],
        }
    }

    /// A run that took each crate `seconds` and counted `units` for it.
    fn measured(crates: &[(&str, f64, u64)]) -> Measured {
        Measured {
            times: crates.iter().map(|&(n, s, _)| (n.to_owned(), s)).collect(),
            work: crates
                .iter()
                .filter(|&&(_, _, units)| units > 0)
                .map(|&(n, _, units)| (n.to_owned(), work(units)))
                .collect(),
            mixed: 0,
        }
    }

    #[test]
    fn a_doubled_work_fails_and_a_new_proof_does_not() {
        // limit = 20 * 2 + 10 = 50
        let small = budgets("20.0");
        assert_eq!(judge(&small, "opentide-core", 50.0), Verdict::Within);
        assert_eq!(
            judge(&small, "opentide-core", 50.1),
            Verdict::Over { limit: 50.0 }
        );
        assert_eq!(judge(&small, "opentide-core", 0.5), Verdict::Within);
        assert_eq!(judge(&small, "opentide-new", 1.0), Verdict::Unbudgeted);
        // budget 100: less only below 100 / 2 - 10 = 40.
        let big = budgets("100.0");
        assert_eq!(judge(&big, "opentide-core", 40.0), Verdict::Within);
        assert_eq!(judge(&big, "opentide-core", 39.9), Verdict::Less);
    }

    #[test]
    fn the_report_fails_only_past_a_limit_and_names_the_costliest_functions() {
        let budgets = budgets("20.0");
        // The slowest first, however little its work.
        let run = measured(&[
            ("opentide-core", 3.0, 60_000_000),
            ("opentide-spec", 900.0, 3_000_000),
        ]);
        let (text, passed) =
            report(&run, &["opentide-core", "opentide-spec"], Some(&budgets)).unwrap();
        assert!(!passed);
        assert_eq!(
            text,
            "  opentide-spec    900.0 s       3.0 M     12 proved  no budget: record one (--record)\n  \
             opentide-core      3.0 s      60.0 M     12 proved  OVER: budget 20.0 M, limit 50.0 M\n        \
             60.0 M  opentide_core::a\n         0.0 M  opentide_core::b\n"
        );
        // The same work takes any time, and passes.
        let run = measured(&[("opentide-core", 5_000.0, 50_000_000)]);
        let (text, passed) = report(&run, &["opentide-core"], Some(&budgets)).unwrap();
        assert!(
            passed && text.ends_with("50.0 M     12 proved  budget 20.0 M\n"),
            "{text}"
        );
        let (text, passed) = report(&run, &["opentide-core"], None).unwrap();
        assert!(passed && text.ends_with("50.0 M     12 proved\n"), "{text}");
    }

    #[test]
    fn a_crate_that_was_not_proved_or_not_counted_is_no_silent_pass() {
        let budgets = budgets("20.0");
        // Cargo found it fresh: said locally, an error when budgeted.
        let none = Measured::default();
        let (text, passed) = report(&none, &["opentide-core"], None).unwrap();
        assert!(passed && text.contains("fresh"), "{text}");
        assert!(report(&none, &["opentide-core"], Some(&budgets)).is_err());
        // Proved with no count: an error when it has a budget, unless reports came out mixed.
        let mut run = measured(&[("opentide-core", 3.0, 0)]);
        let error = report(&run, &["opentide-core"], Some(&budgets)).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("no solver work for opentide-core"),
            "{error}"
        );
        run.mixed = 2;
        let (text, passed) = report(&run, &["opentide-core"], Some(&budgets)).unwrap();
        assert!(passed && text.contains("not counted"), "{text}");
        // With no budget there is nothing to hold: a crate may prove nothing.
        let run = measured(&[("opentide-real", 3.0, 0)]);
        let (text, passed) = report(&run, &["opentide-real"], Some(&budgets)).unwrap();
        assert!(passed && text.ends_with("no solver work\n"), "{text}");
    }

    #[test]
    fn recording_keeps_everything_but_the_counted_crates_budgets() {
        let run = measured(&[
            ("opentide-core", 1.0, 31_260_000),
            ("opentide-real", 1.0, 40),
            ("opentide-spec", 1.0, 2_000_000),
        ]);
        let out = record(BUDGETS, &run.work, &["opentide-core", "opentide-real"]).unwrap();
        let (head, _) = BUDGETS.split_once("[budget]").unwrap();
        assert_eq!(
            out,
            format!(
                "{head}[budget]\nopentide-core = 31.3\nopentide-old = 5.0\nopentide-real = 0.1\n"
            )
        );
        // The table is rewritten to the file's end: one below it would be lost.
        let below =
            "[policy]\nfactor = 2.0\nslack = 1.0\n\n[budget]\na = 1.0\n\n[seconds]\na = 1.0\n";
        assert!(record(below, &run.work, &["opentide-core"]).is_err());
    }

    const SPLIT: &str = "[policy]\nfactor = 2.0\nslack = 10.0\n\n[budget]\nopentide-core = 20.0\n\
                         \"opentide-lower:1\" = 30.0\n\"opentide-lower:2\" = 12.5\n";

    #[test]
    fn a_crate_split_in_parts_is_held_to_the_sum_of_its_parts_budgets() {
        let split = Budgets::parse(SPLIT).unwrap();
        assert_eq!(budget_of(&split, "opentide-lower:1"), Some(30.0));
        assert_eq!(budget_of(&split, "opentide-lower"), Some(42.5));
        assert_eq!(budget_of(&split, "opentide-core"), Some(20.0));
        assert_eq!(budget_of(&split, "opentide-lowest"), None);
        // Parts are counted from 1 without a gap: a part 3 with no part 2 is nobody's.
        let gap = Budgets::parse(&SPLIT.replace("lower:2", "lower:3")).unwrap();
        assert_eq!(budget_of(&gap, "opentide-lower"), Some(30.0));
        // limit = 42.5 * 2 + 10 = 95
        assert_eq!(judge(&split, "opentide-lower", 95.0), Verdict::Within);
        assert_eq!(
            judge(&split, "opentide-lower", 95.1),
            Verdict::Over { limit: 95.0 }
        );
        assert_eq!(
            judge(&split, "opentide-lower:2", 35.1),
            Verdict::Over { limit: 35.0 }
        );
        assert_eq!(judge(&split, "opentide-other", 1.0), Verdict::Unbudgeted);
    }

    #[test]
    fn a_part_is_reported_and_recorded_under_its_own_name() {
        let split = Budgets::parse(SPLIT).unwrap();
        let mut run = measured(&[("opentide-lower", 640.0, 36_000_000)]);
        run.rename("opentide-lower", "opentide-lower:1");
        assert_eq!(run.times.keys().collect::<Vec<_>>(), ["opentide-lower:1"]);
        assert_eq!(run.work.keys().collect::<Vec<_>>(), ["opentide-lower:1"]);
        // Absent from the run, a rename leaves it as it is.
        run.rename("opentide-core", "opentide-core:1");
        assert_eq!(run.times.len(), 1);
        let (text, passed) = report(&run, &["opentide-lower:1"], Some(&split)).unwrap();
        assert!(passed, "{text}");
        assert!(
            text.starts_with(
                "  opentide-lower:1    640.0 s      36.0 M     12 proved  budget 30.0 M"
            ),
            "{text}"
        );
        // 36 M of a 30 M budget is within its limit (70 M); 71 M is not.
        let over = measured(&[("opentide-lower:1", 1.0, 71_000_000)]);
        let (_, passed) = report(&over, &["opentide-lower:1"], Some(&split)).unwrap();
        assert!(!passed);
        let recorded = record(SPLIT, &run.work, &["opentide-lower:1"]).unwrap();
        assert!(
            recorded.ends_with("\"opentide-lower:1\" = 36.0\n\"opentide-lower:2\" = 12.5\n"),
            "{recorded}"
        );
    }

    #[test]
    fn bad_budgets_are_refused() {
        for (from, to) in [
            ("factor = 2.0", "factor = 0.5"),
            ("slack = 10.0", "slack = -1.0"),
            ("= 20.0", "= -1.0"),
            ("= 20.0", "= 0.0"),
            ("= 8.0", "= 0.0"),
        ] {
            assert!(Budgets::parse(&BUDGETS.replace(from, to)).is_err(), "{to}");
        }
        let error = Budgets::parse(&BUDGETS.replace("= 20.0", "= 0.0")).unwrap_err();
        assert_eq!(
            error.to_string(),
            "opentide-core: a proof budget is a positive number"
        );
        assert!(Budgets::parse(&BUDGETS.replace("= 20.0", "= 0.1")).is_ok());
    }

    #[test]
    fn the_workspace_budgets_are_the_verified_crates() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        let text = std::fs::read_to_string(root.join("tests/bench/verus.toml")).unwrap();
        let budgets = Budgets::parse(&text).unwrap();
        let pin = crate::Pin::read(root).unwrap();
        for name in budgets.budget.keys().chain(budgets.seconds.keys()) {
            // `opentide-lower:2` is the second part of a crate the pin splits.
            let (krate, part) = name
                .split_once(':')
                .map_or((name.as_str(), None), |(k, p)| {
                    (k, Some(p.parse::<usize>().unwrap()))
                });
            assert!(
                pin.crates.verified.contains(&krate.to_owned()),
                "{name} has a proof budget but xtask/verus.toml does not list it"
            );
            let parts = crate::parts::count(&pin, krate);
            match part {
                Some(number) => assert!(
                    (1..=parts).contains(&number),
                    "{name}: xtask/verus.toml splits {krate} in {parts} parts"
                ),
                None => assert_eq!(
                    parts, 1,
                    "{name} is split in parts: its budget and time are each part's"
                ),
            }
        }
        // And every part of a split crate has both.
        for (krate, listed) in &pin.parts {
            for number in 1..=listed.len() + 1 {
                let unit = crate::parts::unit(krate, number);
                assert!(budgets.budget.contains_key(&unit), "{unit} has no budget");
                assert!(budgets.seconds.contains_key(&unit), "{unit} has no time");
            }
        }
    }
}
