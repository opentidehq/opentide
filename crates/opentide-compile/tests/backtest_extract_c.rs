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
    assert_eq!(run_directory("datadog", Some(PlatformId::Datadog)), 23);
}

#[test]
fn every_sentinel_one_fixture_extracts_to_its_expected_file() {
    assert_eq!(
        run_directory("sentinel_one", Some(PlatformId::SentinelOne)),
        10
    );
}

#[test]
fn every_carbon_black_fixture_extracts_to_its_expected_file() {
    assert_eq!(
        run_directory("carbon_black", Some(PlatformId::CarbonBlackCloud)),
        2
    );
}

#[test]
fn every_unsupported_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory(MIXED, None), 7);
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
        ("datadog", "anomaly_is_unsupported", anomaly("anomaly")),
        (
            "datadog",
            "impossible_travel_is_unsupported",
            anomaly("impossible_travel"),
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

fn anomaly(method: &str) -> String {
    format!(
        "a Datadog {method} rule depends on a learned baseline, which only the vendor's engine \
         replays (RFC 0023 A.13)"
    )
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
        unsupported::DATADOG_SIGNALS.to_owned(),
        unsupported::DATADOG_THIRD_PARTY.to_owned(),
        anomaly("anomaly"),
        anomaly("impossible_travel"),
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
        ("datadog/anomaly_is_unsupported", anomaly("anomaly")),
        (
            "datadog/from_signals_is_unsupported",
            unsupported::DATADOG_SIGNALS.to_owned(),
        ),
        (
            "datadog/impossible_travel_is_unsupported",
            anomaly("impossible_travel"),
        ),
        (
            "datadog/scheduled_new_value_has_no_window",
            "a scheduled new_value rule has no detection.window to read".to_owned(),
        ),
        (
            "datadog/third_party_is_unsupported",
            unsupported::DATADOG_THIRD_PARTY.to_owned(),
        ),
        (
            "datadog/window_is_not_a_datadog_window",
            "detection.window \"7m\" is not a Datadog window".to_owned(),
        ),
        (
            "sentinel_one/cool_off_that_is_not_minutes_or_hours",
            "condition.cool_off \"30s\" is not a duration in minutes (30m) or hours (2h)"
                .to_owned(),
        ),
        (
            "sentinel_one/correlation_without_sub_queries",
            "condition.correlation.sub_queries is required".to_owned(),
        ),
        (
            "sentinel_one/unknown_condition_type",
            "condition.type \"Behavioral\" is not Single Event or Correlation".to_owned(),
        ),
        (
            "unsupported/bitdefender_has_no_backtest",
            "bitdefender has no backtest".to_owned(),
        ),
        (
            "unsupported/harfanglab_has_no_backtest",
            "harfanglab has no backtest".to_owned(),
        ),
        (
            "unsupported/splunk_risk_data_model",
            unsupported::SPLUNK_RISK.to_owned(),
        ),
        (
            "unsupported/splunk_risk_index",
            unsupported::SPLUNK_RISK.to_owned(),
        ),
        (
            "unsupported/sysdig_has_no_backtest",
            "sysdig has no backtest".to_owned(),
        ),
    ]
    .into_iter()
    .map(|(name, reason)| (name.to_owned(), reason))
    .collect();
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

/// A Splunk block that only mentions risk is not finding-based; each way of
/// reading the risk index or its data model is.
#[test]
fn splunk_risk_is_read_at_a_word_boundary() {
    let unsupported = [
        "index=risk | stats count",
        "index=\"risk\" | stats count",
        "INDEX=RISK | stats count",
        "| from datamodel:Risk.All_Risk | stats count",
        "| from datamodel:\"Risk.All_Risk\" | stats count",
        "| tstats count from datamodel=Risk.All_Risk",
        "index=main | append [search index=risk]",
        "index=risk",
    ];
    let supported = [
        "index=risky | stats count",
        "index=risk_notes | stats count",
        "index=risk-archive | stats count",
        "index=myindex=risk | stats count",
        "index=main risk=1 | stats count",
        "| from datamodel:Riskless | stats count",
        "index=main",
    ];
    for query in unsupported {
        let block = Json::Object(
            [("query".to_owned(), Json::str(query))]
                .into_iter()
                .collect(),
        );
        assert_eq!(
            unsupported::kind(PlatformId::Splunk, &block),
            Some(Unsupported::Kind(unsupported::SPLUNK_RISK.to_owned())),
            "{query}"
        );
    }
    for query in supported {
        let block = Json::Object(
            [("query".to_owned(), Json::str(query))]
                .into_iter()
                .collect(),
        );
        assert_eq!(
            unsupported::kind(PlatformId::Splunk, &block),
            None,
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
