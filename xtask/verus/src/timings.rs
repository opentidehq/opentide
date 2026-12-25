//! Each crate's proving time (#2718): read from the report `cargo build
//! --timings` writes, and held to the budgets in `tests/bench/verus.toml`.
//!
//! The crates verify in parallel, so Verus's own `verification results::`
//! lines cannot say which crate they belong to. Cargo's timing report can: it
//! records every unit's wall time, and a verified crate's unit is its
//! compilation, Verus included. The report is the HTML page of the Rust
//! release Verus runs on (`xtask/verus.toml`'s `rust`), which embeds the units
//! as a JSON array (`const UNIT_DATA = [...]`); a release that changes the page
//! fails [`read_units`] with the reason, never a silent pass.

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

/// One unit of the timing report, the fields read here.
#[derive(Debug, Deserialize)]
struct Unit {
    name: String,
    duration: f64,
    #[serde(default)]
    target: String,
}

/// The wall time of each crate in the report, in seconds: the longest of its
/// units that is not a build script.
pub fn read_units(html: &str) -> Result<BTreeMap<String, f64>> {
    let (_, rest) = html
        .split_once("const UNIT_DATA = ")
        .context("the timing report has no UNIT_DATA (did the Rust release change its format?)")?;
    let (data, _) = rest
        .split_once("];")
        .context("the timing report's UNIT_DATA is not closed")?;
    let units: Vec<Unit> =
        serde_json::from_str(&format!("{data}]")).context("parse the timing report's UNIT_DATA")?;
    let mut times = BTreeMap::new();
    for unit in units {
        if unit.target.contains("build-script") {
            continue;
        }
        let entry = times.entry(unit.name).or_insert(0.0_f64);
        *entry = entry.max(unit.duration);
    }
    Ok(times)
}

/// `tests/bench/verus.toml`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Budgets {
    /// How far past its budget a crate may go.
    pub policy: Policy,
    /// Each crate's proving time on CI's runner, in seconds.
    #[serde(default)]
    pub budget: BTreeMap<String, f64>,
    /// Each crate's time beside the others, which only `scripts/ci/changes.py`
    /// reads, to plan the proof job's shards.
    #[serde(default)]
    pub seconds: BTreeMap<String, f64>,
}

/// The `[policy]` table.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    /// A crate fails past `factor` times its budget plus `slack_s`.
    pub factor: f64,
    /// Seconds added to every limit, so that a small crate's noise never fails.
    pub slack_s: f64,
}

impl Budgets {
    /// Reads the budgets' text.
    pub fn parse(text: &str) -> Result<Self> {
        let budgets: Self = toml::from_str(text).context("parse the proof budgets")?;
        if !(budgets.policy.factor >= 1.0 && budgets.policy.slack_s >= 0.0) {
            bail!("the proof budgets' policy needs factor >= 1 and slack_s >= 0");
        }
        if let Some((name, _)) = budgets
            .budget
            .iter()
            .find(|&(_, &seconds)| !(seconds.is_finite() && seconds > 0.0))
        {
            bail!("{name}: a proof budget is a positive number of seconds");
        }
        Ok(budgets)
    }
}

/// How one crate's time compares with its budget.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Verdict {
    /// Within its limit.
    Within,
    /// Past `factor` × budget + `slack_s`: the run fails.
    Over {
        /// The limit it went past.
        limit: f64,
    },
    /// Under `budget / factor` by more than `slack_s`: advisory, record again.
    Faster,
    /// No budget yet: advisory, record one.
    Unbudgeted,
}

/// The verdict on `seconds` against `budgets`' entry for `name`.
pub fn judge(budgets: &Budgets, name: &str, seconds: f64) -> Verdict {
    let Some(&budget) = budgets.budget.get(name) else {
        return Verdict::Unbudgeted;
    };
    let policy = &budgets.policy;
    let limit = budget * policy.factor + policy.slack_s;
    if seconds > limit {
        Verdict::Over { limit }
    } else if seconds + policy.slack_s < budget / policy.factor {
        Verdict::Faster
    } else {
        Verdict::Within
    }
}

/// The report of the crates proved: each one's time, slowest first, with its
/// verdict when `budgets` is given; and whether every crate is within its
/// limit.
///
/// Cargo leaves out of its report a crate it found fresh: its sources and
/// everything below it unchanged since its last proof, so nothing was proved
/// again. Without `budgets` (a local run) such a crate is listed as fresh.
/// With them it is an error: CI's proof job prunes every workspace crate from
/// its cache (scripts/ci/prune-proof-target.sh), so each one it is asked to
/// prove is rebuilt, and a crate missing from the report means the report is
/// not this run's.
pub fn report(
    times: &BTreeMap<String, f64>,
    proved: &[&str],
    budgets: Option<&Budgets>,
) -> Result<(String, bool)> {
    let mut rows: Vec<(&str, f64)> = Vec::with_capacity(proved.len());
    let mut fresh: Vec<&str> = Vec::new();
    for &name in proved {
        match times.get(name) {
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
    let width = rows
        .iter()
        .map(|(name, _)| name.len())
        .chain(fresh.iter().map(|name| name.len()))
        .max()
        .unwrap_or(0);
    for (name, seconds) in rows {
        let note = match budgets.map(|b| (judge(b, name, seconds), b.budget.get(name))) {
            None => String::new(),
            Some((Verdict::Within, Some(budget))) => format!("  budget {budget:.1} s"),
            Some((Verdict::Over { limit }, Some(budget))) => {
                passed = false;
                format!("  OVER: budget {budget:.1} s, limit {limit:.1} s")
            }
            Some((Verdict::Faster, Some(budget))) => {
                format!("  budget {budget:.1} s: faster, record again (--record)")
            }
            Some((_, _)) => "  no budget: record one (--record)".to_owned(),
        };
        let _ = writeln!(out, "  {name:<width$}  {seconds:>7.1} s{note}");
    }
    for name in fresh {
        let _ = writeln!(
            out,
            "  {name:<width$}  fresh: unchanged since its last proof, not proved again"
        );
    }
    Ok((out, passed))
}

/// `text` (the budgets file) with its `[budget]` table replaced by `times`
/// for the crates `proved`, keeping the entries of the crates not proved this
/// run, and every line above the table.
pub fn record(text: &str, times: &BTreeMap<String, f64>, proved: &[&str]) -> Result<String> {
    let budgets = Budgets::parse(text)?;
    let head = text
        .split_once("\n[budget]")
        .map_or(text, |(head, _)| head)
        .trim_end_matches('\n');
    let mut merged = budgets.budget;
    for &name in proved {
        if let Some(&seconds) = times.get(name) {
            merged.insert(name.to_owned(), (seconds * 10.0).round() / 10.0);
        }
    }
    let mut out = format!("{head}\n\n[budget]\n");
    for (name, seconds) in &merged {
        let _ = writeln!(out, "{name} = {seconds:.1}");
    }
    Budgets::parse(&out)?;
    Ok(out)
}

/// Reads the timing report the run that started at `since` wrote under
/// `target`: `cargo verus focus` builds in a directory of its own below it
/// (`verus-partial/`), so the newest `cargo-timings/cargo-timing.html` at any
/// depth up to two, and never one older than the run.
pub fn read_report(target: &Path, since: SystemTime) -> Result<BTreeMap<String, f64>> {
    let mut newest: Option<(SystemTime, PathBuf)> = None;
    let mut dirs = vec![target.to_path_buf()];
    if let Ok(entries) = std::fs::read_dir(target) {
        dirs.extend(entries.flatten().map(|e| e.path()).filter(|p| p.is_dir()));
    }
    for dir in dirs {
        let path = dir.join("cargo-timings").join("cargo-timing.html");
        if let Ok(modified) = std::fs::metadata(&path).and_then(|m| m.modified())
            && modified >= since
            && newest.as_ref().is_none_or(|(t, _)| modified > *t)
        {
            newest = Some((modified, path));
        }
    }
    let (_, path) = newest.with_context(|| {
        format!(
            "this run wrote no cargo-timings/cargo-timing.html under {}",
            target.display()
        )
    })?;
    let html =
        std::fs::read_to_string(&path).with_context(|| format!("read {}", path.display()))?;
    read_units(&html).with_context(|| path.display().to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    const HTML: &str = r#"<script>
const UNIT_DATA = [
  {"i": 1, "name": "opentide-core", "version": "1.2.0", "mode": "todo", "target": " (check)", "start": 0.1, "duration": 17.32},
  {"i": 2, "name": "opentide-core", "version": "1.2.0", "mode": "todo", "target": " build-script", "start": 0.0, "duration": 99.0},
  {"i": 3, "name": "opentide-spec", "version": "1.2.0", "mode": "todo", "target": " (check)", "start": 0.1, "duration": 2.66}
];
const CONCURRENCY_DATA = [];
</script>"#;

    const BUDGETS: &str = "# header\n[policy]\nfactor = 2.0\nslack_s = 10.0\n\n[budget]\nopentide-core = 20.0\nopentide-old = 5.0\n";

    #[test]
    fn units_are_read_without_build_scripts() {
        let times = read_units(HTML).unwrap();
        assert_eq!(times.get("opentide-core"), Some(&17.32));
        assert_eq!(times.get("opentide-spec"), Some(&2.66));
    }

    #[test]
    fn a_report_without_units_is_an_error() {
        assert!(read_units("<html></html>").is_err());
        assert!(read_units("const UNIT_DATA = [{").is_err());
    }

    #[test]
    fn a_doubled_time_fails_and_noise_does_not() {
        let budgets = Budgets::parse(BUDGETS).unwrap();
        // limit = 20 * 2 + 10 = 50
        assert_eq!(judge(&budgets, "opentide-core", 50.0), Verdict::Within);
        assert_eq!(
            judge(&budgets, "opentide-core", 50.5),
            Verdict::Over { limit: 50.0 }
        );
        assert_eq!(judge(&budgets, "opentide-core", 0.5), Verdict::Within);
        assert_eq!(judge(&budgets, "opentide-new", 1.0), Verdict::Unbudgeted);
        let big = Budgets::parse(&BUDGETS.replace("20.0", "100.0")).unwrap();
        assert_eq!(judge(&big, "opentide-core", 39.0), Verdict::Faster);
    }

    #[test]
    fn the_report_fails_only_past_a_limit() {
        let budgets = Budgets::parse(BUDGETS).unwrap();
        let mut times = BTreeMap::new();
        times.insert("opentide-core".to_owned(), 60.0);
        times.insert("opentide-spec".to_owned(), 3.0);
        let (text, passed) =
            report(&times, &["opentide-spec", "opentide-core"], Some(&budgets)).unwrap();
        assert!(!passed);
        assert!(
            text.lines().next().unwrap().contains("opentide-core"),
            "{text}"
        );
        assert!(text.contains("OVER"), "{text}");
        assert!(text.contains("no budget"), "{text}");
        times.insert("opentide-core".to_owned(), 30.0);
        assert!(
            report(&times, &["opentide-core"], Some(&budgets))
                .unwrap()
                .1
        );
        assert!(report(&times, &["opentide-core"], None).unwrap().1);
        // A crate cargo found fresh: listed as such locally, an error when
        // budgeted (CI prunes every workspace crate, so it must be rebuilt).
        let (table, within) = report(&times, &["opentide-cli"], None).unwrap();
        assert!(within && table.contains("opentide-cli") && table.contains("fresh"));
        assert!(report(&times, &["opentide-cli"], Some(&budgets)).is_err());
    }

    #[test]
    fn recording_keeps_the_header_and_other_crates() {
        let mut times = BTreeMap::new();
        times.insert("opentide-core".to_owned(), 31.26);
        times.insert("opentide-spec".to_owned(), 2.0);
        let out = record(BUDGETS, &times, &["opentide-core"]).unwrap();
        assert!(out.starts_with("# header\n[policy]"), "{out}");
        assert!(out.contains("opentide-core = 31.3\n"), "{out}");
        assert!(out.contains("opentide-old = 5.0\n"), "{out}");
        assert!(!out.contains("opentide-spec"), "{out}");
    }

    #[test]
    fn the_report_is_the_newest_one_this_run_wrote() {
        let dir = std::env::temp_dir().join(format!("xtask-verus-{}", std::process::id()));
        let write = |sub: &str, body: &str| {
            let at = dir.join(sub).join("cargo-timings");
            std::fs::create_dir_all(&at).unwrap();
            std::fs::write(at.join("cargo-timing.html"), body).unwrap();
        };
        let before = SystemTime::now() - std::time::Duration::from_secs(3600);
        write("verus-partial", HTML);
        let times = read_report(&dir, before).unwrap();
        assert_eq!(times.get("opentide-core"), Some(&17.32));
        // A report older than the run is never read.
        assert!(
            read_report(
                &dir,
                SystemTime::now() + std::time::Duration::from_secs(3600)
            )
            .is_err()
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn bad_budgets_are_refused() {
        assert!(Budgets::parse(&BUDGETS.replace("factor = 2.0", "factor = 0.5")).is_err());
        assert!(Budgets::parse(&BUDGETS.replace("= 20.0", "= -1.0")).is_err());
    }

    #[test]
    fn the_workspace_budgets_parse() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        let text = std::fs::read_to_string(root.join("tests/bench/verus.toml")).unwrap();
        let budgets = Budgets::parse(&text).unwrap();
        let pin = crate::Pin::read(root).unwrap();
        for name in budgets.budget.keys() {
            assert!(
                pin.crates.verified.contains(name),
                "{name} has a proof budget but xtask/verus.toml does not list it"
            );
        }
    }
    #[test]
    fn a_time_exactly_at_the_faster_edge_is_within() {
        // budget 100, factor 2, slack 10: faster only below 100 / 2 - 10 = 40.
        let big = Budgets::parse(&BUDGETS.replace("20.0", "100.0")).unwrap();
        assert_eq!(judge(&big, "opentide-core", 40.0), Verdict::Within);
        assert_eq!(judge(&big, "opentide-core", 39.9), Verdict::Faster);
    }

    #[test]
    fn a_budget_of_zero_seconds_is_refused() {
        let error = Budgets::parse(&BUDGETS.replace("= 20.0", "= 0.0")).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("opentide-core: a proof budget is a positive"),
            "{error}"
        );
        assert!(Budgets::parse(&BUDGETS.replace("= 20.0", "= 0.1")).is_ok());
    }

    #[test]
    fn the_newest_report_wins_and_the_first_of_equals_stays() {
        let dir = std::env::temp_dir().join(format!("xtask-verus-newest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let now = SystemTime::now();
        let write = |sub: &str, name: &str, age: u64| {
            let at = if sub.is_empty() {
                dir.join("cargo-timings")
            } else {
                dir.join(sub).join("cargo-timings")
            };
            std::fs::create_dir_all(&at).unwrap();
            let file = at.join("cargo-timing.html");
            let html = HTML.replace("opentide-spec", name);
            std::fs::write(&file, html).unwrap();
            std::fs::File::options()
                .write(true)
                .open(&file)
                .unwrap()
                .set_modified(now - std::time::Duration::from_secs(age))
                .unwrap();
        };
        let since = now - std::time::Duration::from_secs(3600);
        // The target's own report is older than the one a folder below it holds: the newer wins.
        write("", "in-target", 100);
        write("sub", "in-sub", 10);
        let times = read_report(&dir, since).unwrap();
        assert!(
            times.contains_key("in-sub") && !times.contains_key("in-target"),
            "{times:?}"
        );
        // The other way round, the target's own is the newer and stays.
        write("", "in-target", 10);
        write("sub", "in-sub", 100);
        let times = read_report(&dir, since).unwrap();
        assert!(
            times.contains_key("in-target") && !times.contains_key("in-sub"),
            "{times:?}"
        );
        // Equal times: the one found first, the target's own, stays.
        write("", "in-target", 50);
        write("sub", "in-sub", 50);
        let times = read_report(&dir, since).unwrap();
        assert!(
            times.contains_key("in-target") && !times.contains_key("in-sub"),
            "{times:?}"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
