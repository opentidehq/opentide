//! Schedule and alert-model extraction for Datadog, SentinelOne and Carbon Black,
//! and the rules and platforms with no backtest (`specs/backtest.md`; epic
//! #3632, issue 04c): each block fixture under
//! `tests/fixtures/backtest/extract/<directory>/` runs as a case, and its
//! expected `.json` is the schedule, the alert model, and what the plan prints
//! (or the reason it is `unsupported`).
//!
//! The harness is the one of `backtest_extract_a`. The `unsupported` directory
//! holds cases across platforms, each naming its `platform` beside its `block`.
//! `BACKTEST_BLESS=1 cargo nextest run -p opentide-compile --test
//! backtest_extract_c` writes the expected files that are missing or differ,
//! for the reviewer to read in the diff.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

use std::fs;
use std::path::{Path, PathBuf};

use opentide_compile::Json;
use opentide_compile::backtest::extract::unsupported;
use opentide_compile::backtest::extract::{Extracted, Unsupported, extract};
use opentide_compile::backtest::schedule::Schedule;
use opentide_schema::platforms::PlatformId;
use serde_json::{Value, json};

/// The fixtures of one platform, by directory name.
const PLATFORMS: [(&str, PlatformId); 3] = [
    ("datadog", PlatformId::Datadog),
    ("sentinel_one", PlatformId::SentinelOne),
    ("carbon_black", PlatformId::CarbonBlackCloud),
];

/// The directory of cases that name their platform.
const MIXED: &str = "unsupported";

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/backtest/extract")
}

/// A span, in seconds (every duration here is whole seconds).
fn secs(duration: std::time::Duration) -> Value {
    assert_eq!(duration.subsec_nanos(), 0, "{duration:?}");
    json!(duration.as_secs())
}

fn schedule(schedule: &Schedule) -> Value {
    match schedule {
        Schedule::Interval {
            every,
            lookback,
            delay,
            clock,
            active,
            mask,
        } => {
            assert_eq!((active, mask), (&None, &None), "no platform here has them");
            json!({
                "kind": "interval",
                "every_seconds": secs(*every),
                "lookback_seconds": secs(*lookback),
                "delay_seconds": secs(*delay),
                "clock": clock.name(),
            })
        }
        Schedule::Cron {
            expression,
            zone,
            lookback,
            delay,
            clock,
        } => json!({
            "kind": "cron",
            "expression": expression,
            "zone": zone,
            "lookback_seconds": secs(*lookback),
            "delay_seconds": secs(*delay),
            "clock": clock.name(),
        }),
        Schedule::Recurrence {
            rrule,
            zone,
            start,
            lookback,
            delay,
            clock,
        } => json!({
            "kind": "recurrence",
            "rrule": rrule,
            "zone": zone,
            "start": start.map(|start| start.to_string()),
            "lookback_seconds": secs(*lookback),
            "delay_seconds": secs(*delay),
            "clock": clock.name(),
        }),
        Schedule::Streaming { delay, clock } => json!({
            "kind": "streaming",
            "delay_seconds": secs(*delay),
            "clock": clock.name(),
        }),
    }
}

/// What a fixture's expected file holds for a result.
fn render(result: &Result<Extracted, Unsupported>) -> Value {
    match result {
        Ok(extracted) => json!({
            "schedule": schedule(&extracted.schedule),
            "model": serde_json::to_value(&extracted.model).unwrap(),
            "retention_seconds": extracted.retention.map(secs),
            "source_note": extracted.source_note,
            "unverified": extracted.unverified,
            "not_counted": extracted.not_counted,
            "append_search": extracted.append_search,
        }),
        Err(unsupported) => json!({ "unsupported": unsupported.to_string() }),
    }
}

/// The yaml files of a platform's directory, sorted.
fn cases(directory: &str) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = fs::read_dir(root().join(directory))
        .unwrap_or_else(|error| panic!("{directory}: {error}"))
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.sort();
    paths
}

fn blessing() -> bool {
    std::env::var_os("BACKTEST_BLESS").is_some_and(|value| value == "1")
}

/// Runs every fixture of `directory` as a case: the header names a source, the
/// body extracts to the expected file, and no expected file is without a case.
fn run_directory(directory: &str, fixed: Option<PlatformId>) -> usize {
    let mut count = 0;
    let mut expected_files = Vec::new();
    for path in cases(directory) {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if path
            .extension()
            .is_some_and(|extension| extension == "json")
        {
            expected_files.push(path);
            continue;
        }
        assert!(
            path.extension()
                .is_some_and(|extension| extension == "yaml"),
            "{directory}/{name} is neither a case nor an expected file"
        );
        let text = fs::read_to_string(&path).unwrap();
        // The header: comment lines that name a vendor source and a behaviour.
        let header: Vec<&str> = text
            .lines()
            .take_while(|line| line.starts_with('#'))
            .collect();
        assert!(
            header.iter().any(|line| line.starts_with("# Source: ")
                && (line.contains("http://")
                    || line.contains("https://")
                    || line.contains("run_rule_preview.ts")
                    || line.contains("RFC 0023")
                    || line.contains(".rs"))),
            "{directory}/{name}: the header names no source"
        );
        assert!(
            header.iter().any(|line| line.starts_with("# Behaviour: ")),
            "{directory}/{name}: the header names no behaviour"
        );
        assert!(
            header.iter().any(|line| line.starts_with("# Source: http")),
            "{directory}/{name}: no source is a URL"
        );

        // The workspace's own YAML reader, the one `generate` and `validate` use.
        let loaded = opentide_schema::node::load_bytes(text.as_bytes())
            .unwrap_or_else(|_| panic!("{directory}/{name}: not YAML"));
        let document = loaded
            .root_node()
            .map(Json::from_node)
            .unwrap_or_else(|| panic!("{directory}/{name}: empty"));
        let block = document.get("block").expect("a `block`").clone();
        let setup = document.get("setup").cloned().unwrap_or(Json::Null);
        let platform = fixed.unwrap_or_else(|| {
            let name = document
                .get("platform")
                .and_then(Json::as_str)
                .unwrap_or_else(|| panic!("{directory}/{name}: no `platform`"));
            *PlatformId::ALL
                .iter()
                .find(|platform| platform.to_string() == name)
                .unwrap_or_else(|| panic!("{directory}/{name}: {name} is not a platform"))
        });
        let actual = render(&extract(platform, &block, &setup));

        let expected_path = path.with_extension("json");
        let expected: Option<Value> = fs::read_to_string(&expected_path)
            .ok()
            .map(|text| serde_json::from_str(&text).unwrap());
        if blessing() && expected.as_ref() != Some(&actual) {
            let mut text = serde_json::to_string_pretty(&actual).unwrap();
            text.push('\n');
            fs::write(&expected_path, text).unwrap();
        } else {
            assert_eq!(
                Some(&actual),
                expected.as_ref(),
                "{directory}/{name}: the expected file differs (BACKTEST_BLESS=1 rewrites it)"
            );
        }
        count += 1;
    }
    for expected in expected_files {
        assert!(
            expected.with_extension("yaml").exists(),
            "{} has no case",
            expected.display()
        );
    }
    count
}

/// Yaml text as the block `extract` reads.
fn yaml(text: &str) -> Json {
    let loaded = opentide_schema::node::load_bytes(text.as_bytes()).unwrap();
    Json::from_node(loaded.root_node().unwrap())
}

fn run(platform: PlatformId, block: &str) -> Result<Extracted, Unsupported> {
    extract(platform, &yaml(block), &Json::Null)
}

fn fixture(directory: &str, name: &str) -> Result<Extracted, Unsupported> {
    let path = root().join(directory).join(format!("{name}.yaml"));
    let text = fs::read_to_string(&path).unwrap();
    let document = yaml(&text);
    let platform = PLATFORMS
        .iter()
        .find(|(known, _)| *known == directory)
        .map(|(_, platform)| *platform)
        .unwrap();
    extract(platform, document.get("block").unwrap(), &Json::Null)
}

#[test]
fn every_datadog_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("datadog", Some(PlatformId::Datadog)), 34);
}

#[test]
fn every_sentinel_one_fixture_extracts_to_its_expected_file() {
    assert_eq!(
        run_directory("sentinel_one", Some(PlatformId::SentinelOne)),
        14
    );
}

#[test]
fn every_carbon_black_fixture_extracts_to_its_expected_file() {
    assert_eq!(
        run_directory("carbon_black", Some(PlatformId::CarbonBlackCloud)),
        4
    );
}

#[test]
fn every_unsupported_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory(MIXED, None), 19);
}

/// The directories are exactly the ones this issue fills.
#[test]
fn the_fixture_directories_are_the_platforms_and_the_mixed_cases() {
    let mut found: Vec<String> = fs::read_dir(root())
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    found.sort();
    let mut known: Vec<&str> = PLATFORMS.iter().map(|(name, _)| *name).collect();
    known.push(MIXED);
    for directory in known {
        assert!(found.iter().any(|name| name == directory), "{directory}");
    }
}

/// Each URL source is a host the platform's vendor, or the spec, owns.
#[test]
fn every_url_source_is_the_vendors() {
    let hosts = [
        (
            "datadog",
            ["docs.datadoghq.com", "github.com/opentidehq/specifications"].as_slice(),
        ),
        ("sentinel_one", ["www.sentinelone.com"].as_slice()),
        ("carbon_black", ["developer.carbonblack.com"].as_slice()),
        (
            MIXED,
            [
                "help.splunk.com",
                "docs.sysdig.com",
                "www.bitdefender.com",
                "github.com/opentidehq/specifications",
            ]
            .as_slice(),
        ),
    ];
    for (directory, allowed) in hosts {
        for path in cases(directory) {
            if path.extension().is_none_or(|extension| extension != "yaml") {
                continue;
            }
            let text = fs::read_to_string(&path).unwrap();
            for line in text.lines().take_while(|line| line.starts_with('#')) {
                if let Some(url) = line.strip_prefix("# Source: https://") {
                    assert!(
                        allowed.iter().any(|host| url.starts_with(host)),
                        "{}: {url}",
                        path.display()
                    );
                }
            }
        }
    }
}

/// The reason each unsupported fixture gives is the table's, word for word.
#[test]
fn the_unsupported_fixtures_give_the_reasons_of_the_table() {
    let reasons = [
        (
            "datadog",
            "from_signals_is_unsupported",
            unsupported::DATADOG_SIGNALS.to_owned(),
        ),
        (
            "datadog",
            "third_party_is_unsupported",
            unsupported::DATADOG_THIRD_PARTY.to_owned(),
        ),
        (
            "datadog",
            "anomaly_is_unsupported",
            unsupported::DATADOG_ANOMALY.to_owned(),
        ),
        (
            "datadog",
            "impossible_travel_is_unsupported",
            unsupported::DATADOG_IMPOSSIBLE_TRAVEL.to_owned(),
        ),
        (
            MIXED,
            "splunk_risk_data_model",
            unsupported::SPLUNK_RISK.to_owned(),
        ),
        (
            MIXED,
            "splunk_risk_index",
            unsupported::SPLUNK_RISK.to_owned(),
        ),
    ];
    for (directory, name, reason) in reasons {
        let path = root().join(directory).join(format!("{name}.json"));
        let value: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        assert_eq!(
            value,
            json!({ "unsupported": reason }),
            "{directory}/{name}"
        );
    }
}

/// Every reason `unsupported::kind` gives is a row of the table in
/// `docs/internal/backtest.md`, so a rewording is a change to the table.
#[test]
fn the_reasons_are_listed_in_the_internal_docs() {
    let docs = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/internal/backtest.md"),
    )
    .unwrap();
    for reason in [
        unsupported::ELASTIC_MACHINE_LEARNING.to_owned(),
        unsupported::SPLUNK_RISK.to_owned(),
        unsupported::SPLUNK_RISK_UNRESOLVED.to_owned(),
        unsupported::DATADOG_SIGNALS.to_owned(),
        unsupported::DATADOG_THIRD_PARTY.to_owned(),
        unsupported::DATADOG_ANOMALY.to_owned(),
        unsupported::DATADOG_IMPOSSIBLE_TRAVEL.to_owned(),
        unsupported::DATADOG_SCHEDULE_ZONE.to_owned(),
        unsupported::SENTINEL_ONE_MATCH_COUNTS.to_owned(),
    ] {
        assert!(docs.contains(&reason), "{reason}");
    }
}

/// Every fixture that does not extract, with its exact reason: a rewording or
/// a rule that stops being refused is a change here.
#[test]
fn the_unsupported_fixtures_say_exactly_why() {
    let mut found = Vec::new();
    for directory in ["datadog", "sentinel_one", "carbon_black", MIXED] {
        for path in cases(directory) {
            if path.extension().is_none_or(|extension| extension != "json") {
                continue;
            }
            let value: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
            if let Some(reason) = value.get("unsupported") {
                let name = path.file_stem().unwrap().to_string_lossy();
                found.push((
                    format!("{directory}/{name}"),
                    reason.as_str().unwrap().to_owned(),
                ));
            }
        }
    }
    found.sort();
    let expected: Vec<(String, String)> = [
        ("datadog/anomaly_is_unsupported", unsupported::DATADOG_ANOMALY.to_owned()),
        ("datadog/from_signals_is_unsupported", unsupported::DATADOG_SIGNALS.to_owned()),
        ("datadog/impossible_travel_is_unsupported", unsupported::DATADOG_IMPOSSIBLE_TRAVEL.to_owned()),
        ("datadog/scheduled_new_value_has_no_window", "a scheduled new_value rule has no detection.window to read".to_owned()),
        ("datadog/scheduled_rrule_in_another_zone", unsupported::DATADOG_SCHEDULE_ZONE.to_owned()),
        ("datadog/scheduled_rrule_that_is_not_one", "schedule.rrule is not valid: a recurrence rule has a FREQ: SECONDLY, MINUTELY, HOURLY, DAILY, WEEKLY, MONTHLY, YEARLY".to_owned()),
        ("datadog/scheduled_window_zero_reads_nothing", "a scheduled rule with detection.window 0 reads no events".to_owned()),
        ("datadog/scheduled_zone_that_is_not_one", "schedule.timezone \"Mars/Phobos\" is not a time zone".to_owned()),
        ("datadog/sequence_step_without_within_is_unsupported", "detection.steps[1].within is required".to_owned()),
        ("datadog/third_party_is_unsupported", unsupported::DATADOG_THIRD_PARTY.to_owned()),
        ("datadog/window_is_not_a_datadog_window", "detection.window \"7m\" is not a Datadog window".to_owned()),
        ("datadog/window_that_is_a_number_says_its_value", "detection.window \"5\" is not a Datadog window".to_owned()),
        ("sentinel_one/cool_off_that_is_not_minutes_or_hours", "condition.cool_off \"30s\" is not a duration in minutes (30m) or hours (2h), or is too long".to_owned()),
        ("sentinel_one/correlation_unordered_with_different_counts", unsupported::SENTINEL_ONE_MATCH_COUNTS.to_owned()),
        ("sentinel_one/correlation_without_sub_queries", "condition.correlation.sub_queries is required".to_owned()),
        ("sentinel_one/time_window_past_the_bound_is_unsupported", "condition.correlation.time_window \"99999999999999999m\" is not a duration in minutes (30m) or hours (2h), or is too long".to_owned()),
        ("sentinel_one/unknown_condition_type", "condition.type \"Behavioral\" is not Single Event or Correlation".to_owned()),
        ("unsupported/bitdefender_has_no_backtest", "bitdefender has no backtest".to_owned()),
        ("unsupported/harfanglab_has_no_backtest", "harfanglab has no backtest".to_owned()),
        ("unsupported/splunk_index_built_by_eval_is_unresolved", unsupported::SPLUNK_RISK_UNRESOLVED.to_owned()),
        ("unsupported/splunk_index_from_a_subsearch_is_unresolved", unsupported::SPLUNK_RISK_UNRESOLVED.to_owned()),
        ("unsupported/splunk_risk_glob_reads_the_index", unsupported::SPLUNK_RISK.to_owned()),
        ("unsupported/splunk_risk_macro_with_a_name_is_unresolved", unsupported::SPLUNK_RISK_UNRESOLVED.to_owned()),
        ("unsupported/splunk_risk_after_multi_byte_text", unsupported::SPLUNK_RISK.to_owned()),
        ("unsupported/splunk_risk_data_model", unsupported::SPLUNK_RISK.to_owned()),
        ("unsupported/splunk_risk_data_model_with_a_space", unsupported::SPLUNK_RISK.to_owned()),
        ("unsupported/splunk_risk_index", unsupported::SPLUNK_RISK.to_owned()),
        ("unsupported/splunk_risk_index_in_a_list", unsupported::SPLUNK_RISK.to_owned()),
        ("unsupported/splunk_risk_index_with_spaces", unsupported::SPLUNK_RISK.to_owned()),
        ("unsupported/splunk_risk_macro", unsupported::SPLUNK_RISK_UNRESOLVED.to_owned()),
        ("unsupported/sysdig_has_no_backtest", "sysdig has no backtest".to_owned()),
    ]
    .into_iter()
    .map(|(name, reason)| (name.to_owned(), reason))
    .collect();
    let mut expected = expected;
    expected.sort();
    assert_eq!(found, expected);
}

// ---------------------------------------------------------------------------
// What the fixtures hold beside their expected files.
// ---------------------------------------------------------------------------

/// `signal.downgrade_non_production` changes severity, not count: the model and
/// the plan's text are the ones of the same rule without it.
#[test]
fn downgrading_non_production_signals_changes_no_model() {
    let with = fixture("datadog", "downgrade_non_production_changes_no_count").unwrap();
    let without = fixture("datadog", "keep_alive_and_max_duration").unwrap();
    assert_eq!(with, without);
}

/// The vendor's members (`coolOffSetting`, `coolOffSettings`) are not the
/// block's key: a block that has only them has no cool-off.
#[test]
fn the_vendors_cool_off_members_are_not_read() {
    let extracted = fixture("sentinel_one", "the_vendors_cool_off_member_is_not_read").unwrap();
    assert_eq!(extracted.model.suppression, None);
    assert!(
        extracted.unverified.is_empty(),
        "{:?}",
        extracted.unverified
    );
}

/// Only `from: signals` of the model's `SOURCES` is unsupported: the other
/// three are replayed.
#[test]
fn only_a_signals_query_is_unsupported() {
    use opentide_schema::objects::platform::datadog::SOURCES;
    for source in SOURCES {
        let block = format!(
            "queries:\n  - query: \"x\"\n    from: {source}\ncases:\n  - condition: \"a > 1\"\n"
        );
        let result = run(PlatformId::Datadog, &block);
        if source == "signals" {
            assert_eq!(
                result,
                Err(Unsupported::Kind(unsupported::DATADOG_SIGNALS.to_owned())),
                "{source}"
            );
        } else {
            assert!(result.is_ok(), "{source}: {result:?}");
        }
    }
}

/// Each method of the model: `third_party`, `anomaly` and `impossible_travel`
/// are unsupported, `threshold`, `new_value` and `sequence` are replayed.
#[test]
fn only_the_learned_and_third_party_methods_are_unsupported() {
    let steps = "  steps:\n    - name: s1\n      condition: \"a > 1\"\n      window: 5m\n    - name: s2\n      condition: \"b > 1\"\n      window: 5m\n      within: 5m\n";
    for (method, extra, unsupported) in [
        ("threshold", "", false),
        ("new_value", "", false),
        ("sequence", steps, false),
        ("anomaly", "", true),
        ("impossible_travel", "", true),
        ("third_party", "", true),
    ] {
        let block = format!(
            "queries:\n  - query: \"x\"\ncases:\n  - condition: \"a > 1\"\ndetection:\n  method: {method}\n{extra}"
        );
        let result = run(PlatformId::Datadog, &block);
        assert_eq!(
            matches!(result, Err(Unsupported::Kind(ref why)) if why.contains("rule")),
            unsupported,
            "{method}: {result:?}"
        );
        if !unsupported {
            assert!(result.is_ok(), "{method}: {result:?}");
        }
    }
}

/// What each search says of the risk index: a literal read is
/// [`unsupported::SPLUNK_RISK`], a read the tree cannot resolve is
/// [`unsupported::SPLUNK_RISK_UNRESOLVED`], and the rest are replayed. The false
/// alarms of the text match (a string, a comment) and the decided edges
/// (`risk*`, `risky`, `index=*`) are each a case.
#[test]
fn splunk_risk_is_read_from_the_syntax_tree() {
    let risk = Some(unsupported::SPLUNK_RISK);
    let unresolved = Some(unsupported::SPLUNK_RISK_UNRESOLVED);
    let cases: [(&str, Option<&str>); 65] = [
        // The risk index and data model, read from the tree.
        ("index=risk | stats count", risk),
        ("index = risk | stats count", risk),
        ("INDEX  =  Risk", risk),
        ("index=\"risk\" | stats count", risk),
        ("search index=risk | stats count", risk),
        ("index=main | append [search index=risk]", risk),
        ("index IN (main, risk) | stats count", risk),
        ("index IN (\"risk\")", risk),
        ("| tstats count from datamodel=Risk.All_Risk", risk),
        ("| from datamodel:Risk.All_Risk | stats count", risk),
        ("| from datamodel:\"Risk.All_Risk\" | stats count", risk),
        ("| from datamodel Risk.All_Risk", risk),
        ("| datamodel Risk All_Risk search", risk),
        ("| metadata type=hosts index=risk", risk),
        ("é東京😀 index=risk", risk),
        ("é東京😀\nindex = risk", risk),
        // A glob that starts with `risk` reads it; the others are not read as risk.
        ("index=risk* | stats count", risk),
        ("index=ris* | stats count", None),
        ("index=* | stats count", None),
        // A name that only looks like it.
        ("index=risky | stats count", None),
        ("index=risk_notes | stats count", None),
        ("index=risk-archive | stats count", None),
        ("index=riské | stats count", None),
        ("éindex=risk | stats count", None),
        ("index IN (main, risky) | stats count", None),
        ("index IN (main) | stats count", None),
        ("| datamodel Riskless", None),
        ("| from datamodel:Network_Traffic.All_Traffic", None),
        ("index=main risk=1 | stats count", None),
        ("index=main | eval risk=1", None),
        // The false alarms of the text match are not reads: a string, a comment.
        ("eval x=\"index=risk\" | stats count", None),
        ("index=main | eval x=\"é index=risk 東京\"", None),
        ("```index=risk``` | stats count", None),
        ("index=main ```index = risk``` | stats count", None),
        // A quoted glob is read as an unquoted one is.
        ("index=\"risk*\" | stats count", risk),
        ("index IN (\"risk*\") | stats count", risk),
        ("index IN (main, \"risk*\") | stats count", risk),
        ("index=\"ris*\" | stats count", None),
        ("index IN (main, \"ris*\") | stats count", None),
        // A glob that can match `risk` is unresolved only beside risk events.
        ("index=* | stats sum(risk_score) by risk_object", unresolved),
        ("index=r* sourcetype=stash | stats count", unresolved),
        ("index=\"*k\" | where risk_message!=\"\"", unresolved),
        ("index IN (main, *) risk_object=x | stats count", unresolved),
        ("index=?isk | stats count by risk_object_type", unresolved),
        ("index=ris* sourcetype=\"stash\" | stats count", unresolved),
        ("index=* | stats count", None),
        ("index=r* | stats count", None),
        ("index=* risk=1 | stats count", None),
        ("index=* sourcetype=stashed | stats count", None),
        ("index=ma* risk_object=x | stats count", None),
        ("index=risk? | stats count", risk),
        // What the tree cannot resolve is not replayed.
        ("| tstats count from datamodel=`my_dm`", unresolved),
        ("| tstats count from datamodel=$dm$", unresolved),
        (
            "| tstats count from datamodel=Risk.All_Risk where x=1",
            risk,
        ),
        (
            "| tstats count from datamodel=Network_Traffic.All_Traffic",
            None,
        ),
        ("`get_risk_data` | stats count", unresolved),
        ("`risk_rule_base(1)` | stats count", unresolved),
        ("index=main | `RISK_filter`", unresolved),
        ("index=$idx$ | stats count", unresolved),
        ("index=`my_index` | stats count", unresolved),
        ("index=main | eval index=\"risk\" | stats count", unresolved),
        (
            "index=main [ | inputlookup idx | fields index ]",
            unresolved,
        ),
        // A search that does not parse is read as text: the safe side.
        ("index=risk | stats count by (", risk),
        (
            "index=[ | inputlookup idx | fields index ] | stats count",
            unresolved,
        ),
        ("`get_risk_data` | stats count by (", unresolved),
    ];
    assert_eq!(cases.len(), 65);
    for (query, expected) in cases {
        let block = Json::Object(
            [("query".to_owned(), Json::str(query))]
                .into_iter()
                .collect(),
        );
        assert_eq!(
            unsupported::kind(PlatformId::Splunk, &block),
            expected.map(|reason| Unsupported::Kind(reason.to_owned())),
            "{query}"
        );
    }
}

/// An Elastic `machine_learning` rule is unsupported where the platform
/// answers for it, beside a `query` rule that is not.
#[test]
fn elastic_machine_learning_is_unsupported_and_a_query_rule_is_not() {
    assert_eq!(
        run(
            PlatformId::Elastic,
            "type: machine_learning\nmachine_learning:\n  job_id: j\n"
        ),
        Err(Unsupported::Kind(
            unsupported::ELASTIC_MACHINE_LEARNING.to_owned()
        ))
    );
    assert!(run(PlatformId::Elastic, "type: query\nquery: \"x\"\n").is_ok());
}

/// The rules that are unsupported by kind are only on their platform: a block
/// of Datadog's shape on another platform is not read by `unsupported::kind`.
#[test]
fn a_kind_is_unsupported_on_its_own_platform_only() {
    let signals = yaml("queries:\n  - from: signals\n");
    let machine_learning = yaml("type: machine_learning\n");
    let risk = yaml("query: \"index=risk\"\n");
    for platform in PlatformId::ALL {
        assert_eq!(
            unsupported::kind(platform, &signals).is_some(),
            platform == PlatformId::Datadog,
            "{platform}"
        );
        assert_eq!(
            unsupported::kind(platform, &machine_learning).is_some(),
            platform == PlatformId::Elastic,
            "{platform}"
        );
        assert_eq!(
            unsupported::kind(platform, &risk).is_some(),
            platform == PlatformId::Splunk,
            "{platform}"
        );
    }
}

/// The three platforms with no backtest answer for the platform whatever their
/// block holds.
#[test]
fn the_platforms_without_a_backtest_answer_for_the_platform() {
    for platform in [
        PlatformId::Harfanglab,
        PlatformId::Sysdig,
        PlatformId::Bitdefender,
    ] {
        assert_eq!(
            extract(platform, &Json::Null, &Json::Null),
            Err(Unsupported::Platform(platform))
        );
        assert_eq!(
            extract(platform, &yaml("query: \"index=risk\"\n"), &Json::Null),
            Err(Unsupported::Platform(platform))
        );
    }
}

/// [`unsupported::kind`] and [`unsupported::native_candidate`] agree on every
/// platform and every method or rule type they cover: the learned ones
/// (Datadog `anomaly` and `impossible_travel`, Elastic `machine_learning`) are
/// native candidates and `kind` answers the same reason for them; Datadog
/// `third_party` is unsupported and no candidate; every other method and type,
/// and every other platform, is neither.
#[test]
fn native_candidates_and_kind_agree_on_every_platform_and_method() {
    use opentide_schema::objects::platform::datadog::METHOD_KEYS;
    // The model's own list of rule types, not a copy of it.
    let schema = serde_json::to_value(schemars::schema_for!(
        opentide_schema::objects::platform::elastic::RuleType
    ))
    .unwrap();
    let elastic_types: Vec<String> = schema["enum"]
        .as_array()
        .unwrap()
        .iter()
        .map(|name| name.as_str().unwrap().to_owned())
        .collect();
    assert!(elastic_types.contains(&"machine_learning".to_owned()));
    assert_eq!(
        METHOD_KEYS.len(),
        6,
        "a method of the model is covered below"
    );
    let mut blocks: Vec<(String, PlatformId, Option<&str>, bool)> = Vec::new();
    for (method, _) in METHOD_KEYS {
        let native = match method {
            "anomaly" => Some(unsupported::DATADOG_ANOMALY),
            "impossible_travel" => Some(unsupported::DATADOG_IMPOSSIBLE_TRAVEL),
            _ => None,
        };
        blocks.push((
            format!("detection:\n  method: {method}\n"),
            PlatformId::Datadog,
            native,
            method == "third_party",
        ));
    }
    for kind in &elastic_types {
        let native = (kind == "machine_learning").then_some(unsupported::ELASTIC_MACHINE_LEARNING);
        blocks.push((
            format!("type: {kind}\n"),
            PlatformId::Elastic,
            native,
            false,
        ));
    }
    blocks.push((
        "queries:\n  - from: signals\n".to_owned(),
        PlatformId::Datadog,
        None,
        true,
    ));
    blocks.push(("query: x\n".to_owned(), PlatformId::Splunk, None, false));
    for (text, owner, native, unsupported_only) in &blocks {
        let block = yaml(text);
        for platform in PlatformId::ALL {
            let candidate = unsupported::native_candidate(platform, &block);
            let kind = unsupported::kind(platform, &block);
            if platform == *owner {
                assert_eq!(candidate, *native, "{platform}: {text}");
                match (native, unsupported_only) {
                    (Some(reason), _) => assert_eq!(
                        kind,
                        Some(Unsupported::Kind((*reason).to_owned())),
                        "{platform}: {text}"
                    ),
                    (None, true) => assert!(kind.is_some(), "{platform}: {text}"),
                    (None, false) => assert_eq!(kind, None, "{platform}: {text}"),
                }
            } else {
                assert_eq!((candidate, &kind), (None, &None), "{platform}: {text}");
            }
        }
    }
}
