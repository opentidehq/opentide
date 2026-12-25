//! The alert level of every platform's rules (`specs/mir.md`, "The alert level";
//! #4523): each block fixture of the backtest's extraction is a module that the
//! checker takes, and its alert level is the one recorded in
//! `tests/fixtures/alert_level/<directory>.json`, with what it does not say.
//!
//! `ALERT_LEVEL_BLESS=1 cargo nextest run -p opentide-compile --test alert_level`
//! writes the files that differ, for the reviewer to read in the diff.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use opentide_compile::Json;
use opentide_compile::backtest::{extract, level::Level};
use opentide_lower::form::{Plan, Term};
use opentide_lower::profile::Profile;
use opentide_lower::session::Session;
use opentide_schema::platforms::{PLATFORMS, PlatformId};
use serde_json::{Map, Value, json};

const UUID: &str = "11111111-2222-4333-8444-555555555555";

static PROFILE: LazyLock<Profile> =
    LazyLock::new(|| Profile::read(&["profile = \"toy/1\"\nlanguage = \"toy\"\n"]).unwrap());

/// The platforms with an alert level, by the directory of their fixtures.
const LEVELS: [(&str, PlatformId); 11] = [
    ("carbon_black", PlatformId::CarbonBlackCloud),
    ("crowdstrike", PlatformId::Crowdstrike),
    ("datadog", PlatformId::Datadog),
    ("elastic", PlatformId::Elastic),
    ("exabeam", PlatformId::Exabeam),
    ("google_secops", PlatformId::GoogleSecops),
    ("graylog", PlatformId::Graylog),
    ("microsoft_defender", PlatformId::MicrosoftDefender),
    ("sentinel", PlatformId::Sentinel),
    ("sentinel_one", PlatformId::SentinelOne),
    ("splunk", PlatformId::Splunk),
];

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures")
}

/// The alert level of a rule as its module has it. Its query is a stand-in that
/// gives the columns the level reads.
fn module(level: Level) -> Value {
    let Level { alert, missing, .. } = level;
    let mut query = Session::new(&PROFILE, "rows");
    let columns: Vec<(String, Term)> = alert
        .columns()
        .into_iter()
        .map(|name| (name.to_owned(), Term::field(name, None)))
        .collect();
    query.alert(alert);
    let rows = Plan::source(&["rows".to_owned()]);
    let lowered = query
        .finish(if columns.is_empty() {
            rows
        } else {
            rows.map(columns)
        })
        .unwrap();
    assert_eq!(lowered.gave_up, None, "the checker refuses the level");
    let module: Value = serde_json::from_str(&lowered.module.write()).unwrap();
    json!({ "alert": module["alert"], "missing": missing })
}

/// Every case of a directory that has a level, by name.
fn levels(directory: &str, platform: PlatformId) -> Value {
    let mut all = Map::new();
    let mut paths: Vec<PathBuf> = fs::read_dir(fixtures().join("backtest/extract").join(directory))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|of| of == "yaml"))
        .collect();
    paths.sort();
    for path in paths {
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        let text = fs::read_to_string(&path).unwrap();
        let loaded = opentide_schema::node::load_bytes(text.as_bytes())
            .unwrap_or_else(|_| panic!("{directory}/{name}: not YAML"));
        let document = Json::from_node(loaded.root_node().expect("a document"));
        let block = document.get("block").expect("a `block`");
        let setup = document.get("setup").cloned().unwrap_or(Json::Null);
        if let Ok(level) = extract::level(platform, UUID, block, &setup) {
            all.insert(name, module(level));
        }
    }
    Value::Object(all)
}

#[test]
fn every_rule_has_the_alert_level_recorded_for_it() {
    let bless = std::env::var_os("ALERT_LEVEL_BLESS").is_some_and(|value| value == "1");
    for (directory, platform) in LEVELS {
        let actual = levels(directory, platform);
        assert!(!actual.as_object().unwrap().is_empty(), "{directory}");
        let path = fixtures().join(format!("alert_level/{directory}.json"));
        let expected: Option<Value> = fs::read_to_string(&path)
            .ok()
            .map(|text| serde_json::from_str(&text).unwrap());
        if bless && expected.as_ref() != Some(&actual) {
            let mut text = serde_json::to_string_pretty(&actual).unwrap();
            text.push('\n');
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, text).unwrap();
        } else {
            assert_eq!(
                Some(actual),
                expected,
                "{directory}: the recorded levels differ (ALERT_LEVEL_BLESS=1 rewrites them)"
            );
        }
    }
}

/// The three platforms with no backtest: a rule that an agent holds each event to
/// has a level, and a YARA rule none.
#[test]
fn a_rule_on_an_agent_alerts_for_each_event() {
    let block = |text: &str| {
        let loaded = opentide_schema::node::load_bytes(text.as_bytes()).unwrap();
        Json::from_node(loaded.root_node().unwrap())
    };
    let level = |platform, text: &str| extract::level(platform, UUID, &block(text), &Json::Null);
    for (platform, text) in [
        (PlatformId::Sysdig, "condition: evt.type = open"),
        (PlatformId::Harfanglab, "sigma: {condition: a}"),
    ] {
        let alert = &module(level(platform, text).ok().unwrap())["alert"];
        assert_eq!(
            alert,
            &json!({ "schedule": { "stream": true }, "unit": "event" })
        );
    }
    for (platform, text) in [
        (PlatformId::Bitdefender, "yara: {}"),
        (PlatformId::Harfanglab, "yara: {}"),
    ] {
        let said = level(platform, text).err().unwrap().to_string();
        assert!(said.contains("YARA"), "{said}");
    }
}

/// A platform that is added is in one of the two lists.
#[test]
fn every_platform_is_held_to_its_alert_level() {
    let mut have: BTreeSet<&str> = LEVELS.iter().map(|(_, id)| id.as_str()).collect();
    // Rapid7 has no backtest yet, so no level to record (#5161).
    have.extend(["bitdefender", "harfanglab", "rapid7", "sysdig"]);
    let all: BTreeSet<&str> = PLATFORMS.iter().map(|of| of.id).collect();
    assert_eq!(have, all);
}
