//! `xtask/fuzz.toml` gives every fuzz target a class (#2764): the nightly's planner
//! (`scripts/ci/nightly_fuzz.py`) fails on a target without one, so the two are held to each other
//! here, in the PR gate, not on the night.

#![expect(
    clippy::expect_used,
    reason = "helpers of a test file: a missing key or a malformed file fails the test"
)]

use std::collections::BTreeSet;
use std::path::Path;

use opentide_fuzz::all;

/// The engine's own check, `cargo xtask fuzz smoke`: a target the nightly does not fuzz.
const NOT_FUZZED: &[&str] = &["magic"];

fn config() -> toml::Table {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../xtask/fuzz.toml");
    std::fs::read_to_string(&path)
        .expect("xtask/fuzz.toml")
        .parse()
        .expect("xtask/fuzz.toml is TOML")
}

#[test]
fn every_target_has_a_class_and_every_class_entry_a_target() {
    let config = config();
    let classes = config["class"].as_table().expect("[class.*]");
    let entries = config["target"].as_table().expect("[target]");
    let listed: BTreeSet<&str> = entries.keys().map(String::as_str).collect();
    let real: BTreeSet<&str> = all()
        .iter()
        .map(|target| target.name)
        .filter(|name| !NOT_FUZZED.contains(name))
        .collect();
    let missing: Vec<_> = real.difference(&listed).collect();
    let stale: Vec<_> = listed.difference(&real).collect();
    assert!(
        missing.is_empty(),
        "targets with no class in xtask/fuzz.toml (add each under [target]): {missing:?}"
    );
    assert!(
        stale.is_empty(),
        "entries of xtask/fuzz.toml for no target: {stale:?}"
    );
    for (name, entry) in entries {
        let class = entry["class"].as_str().expect("a class name");
        assert!(classes.contains_key(class), "{name}: no class {class}");
    }
}

/// A TOML number (`30` or `1.5`) as minutes.
fn number(value: &toml::Value) -> f64 {
    value
        .as_float()
        .or_else(|| {
            value
                .as_integer()
                .and_then(|whole| i32::try_from(whole).ok())
                .map(f64::from)
        })
        .expect("a number")
}

#[test]
fn a_class_fits_a_runner_and_a_shard() {
    let config = config();
    for (name, class) in config["class"].as_table().expect("[class.*]") {
        let cores = class["cores"].as_integer().expect("cores");
        assert!((1..=4).contains(&cores), "{name}: a runner has 4 cores");
        let minutes = number(&class["minutes"]);
        // One target must fit the planner's 75-minute shard.
        assert!(
            minutes > 0.0 && minutes <= 75.0,
            "{name}: {minutes} minutes"
        );
        if let Some(plateau) = class.get("plateau_minutes") {
            let plateau = number(plateau);
            assert!(
                plateau > 0.0 && plateau < minutes,
                "{name}: plateau {plateau}"
            );
        }
    }
}

/// The weekly rotation's rows (`[weekly] rotation`), as target names.
fn rotation(config: &toml::Table) -> Vec<Vec<String>> {
    config["weekly"]["rotation"]
        .as_array()
        .expect("weekly.rotation")
        .iter()
        .map(|row| {
            row.as_array()
                .expect("a row of target names")
                .iter()
                .map(|name| name.as_str().expect("a target name").to_owned())
                .collect()
        })
        .collect()
}

fn class_of<'a>(config: &'a toml::Table, target: &str) -> &'a str {
    config["target"][target]["class"]
        .as_str()
        .unwrap_or_else(|| panic!("{target}: no class"))
}

#[test]
fn the_weekly_rotation_runs_six_deep_targets_a_week_and_every_deep_target_in_three() {
    let config = config();
    let rows = rotation(&config);
    assert_eq!(rows.len(), 3, "every deep target comes round every 3 weeks");
    let mut seen = BTreeSet::new();
    for (week, row) in rows.iter().enumerate() {
        assert_eq!(row.len(), 6, "week {week}: six deep targets");
        let distinct: BTreeSet<&String> = row.iter().collect();
        assert_eq!(distinct.len(), row.len(), "week {week}: a target twice");
        for target in row {
            assert!(
                config["target"]
                    .as_table()
                    .expect("[target]")
                    .contains_key(target),
                "week {week}: {target} is no target of xtask/fuzz.toml"
            );
            assert_eq!(class_of(&config, target), "deep", "week {week}: {target}");
            seen.insert(target.as_str());
        }
    }
    let deep: BTreeSet<&str> = config["target"]
        .as_table()
        .expect("[target]")
        .keys()
        .map(String::as_str)
        .filter(|name| class_of(&config, name) == "deep")
        .collect();
    let missing: Vec<_> = deep.difference(&seen).collect();
    assert!(missing.is_empty(), "deep targets in no week: {missing:?}");
}

#[test]
fn the_weekly_runs_fit_a_runner() {
    let config = config();
    let weekly = config["weekly"].as_table().expect("[weekly]");
    for name in ["deep", "long"] {
        let entry = weekly[name].as_table().expect("a weekly table");
        let cores = entry["cores"].as_integer().expect("cores");
        assert!((1..=4).contains(&cores), "{name}: a runner has 4 cores");
        // A job's limit is 6 hours; the engine's build and `cmin` take the rest.
        let minutes = number(&entry["minutes"]);
        assert!(minutes > 0.0 && minutes <= 300.0, "{name}: {minutes}");
    }
    for target in weekly["long"]["targets"].as_array().expect("long.targets") {
        let target = target.as_str().expect("a target name");
        assert!(
            config["target"]
                .as_table()
                .expect("[target]")
                .contains_key(target),
            "weekly.long: {target} is no target of xtask/fuzz.toml"
        );
    }
}
