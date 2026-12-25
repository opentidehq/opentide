//! Each crate's proving time (#2718), read from the report `cargo build
//! --timings` writes.
//!
//! Cargo records every unit's wall time, and a verified crate's unit is its
//! compilation, Verus included. The crates prove side by side, so a time says
//! how long a run took and not how much there was to prove: the budgets hold
//! the solver's work ([`crate::work`]), and the times are printed beside it.
//! The report is the HTML page of the Rust release Verus runs on
//! (`xtask/verus.toml`'s `rust`), which embeds the units as a JSON array
//! (`const UNIT_DATA = [...]`); a release that changes the page fails
//! [`read_units`] with the reason, never a silent pass.

use anyhow::{Context, Result};
use serde::Deserialize;
use std::collections::BTreeMap;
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
