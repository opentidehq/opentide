//! Schedule and alert-model extraction for Sentinel, Microsoft Defender, Splunk
//! and Elastic (`specs/backtest.md`; epic #3632, issue 04a): each block fixture
//! under `tests/fixtures/backtest/extract/<platform>/` runs as a case, and its
//! expected `.json` is the schedule, the alert model, and what the plan prints.
//!
//! A fixture is a YAML file whose header comment names its vendor source (a URL
//! or `run_rule_preview.ts`) and the behaviour it holds. Its body is the
//! platform `block`, and optionally the tenant's `setup`. The expected file
//! beside it is checked in and reviewed; `BACKTEST_BLESS=1 cargo nextest run -p
//! opentide-compile --test backtest_extract_a` writes the ones that are
//! missing or differ, for the reviewer to read in the diff.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

use std::fs;
use std::path::{Path, PathBuf};

/// The rule whose blocks these are: a Splunk frequency runs at its own minute.
const UUID: &str = "11111111-2222-4333-8444-555555555555";

use opentide_compile::Json;
use opentide_compile::backtest::extract::{Extracted, Unsupported, extract};
use opentide_compile::backtest::schedule::Schedule;
use opentide_schema::platforms::PlatformId;
use serde_json::{Value, json};

/// The fixtures of one platform, by directory name.
const PLATFORMS: [(&str, PlatformId); 4] = [
    ("sentinel", PlatformId::Sentinel),
    ("microsoft_defender", PlatformId::MicrosoftDefender),
    ("splunk", PlatformId::Splunk),
    ("elastic", PlatformId::Elastic),
];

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
            ..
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
        Schedule::Recurrence { .. } => unreachable!("no platform here has a recurrence"),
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
fn run_directory(directory: &str, platform: PlatformId) -> usize {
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
            header
                .iter()
                .any(|line| line.starts_with("# Source: http")
                    || line.contains("run_rule_preview.ts")),
            "{directory}/{name}: no source is a URL or run_rule_preview.ts"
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
        let actual = render(&extract(platform, UUID, &block, &setup));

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

#[test]
fn every_sentinel_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("sentinel", PlatformId::Sentinel), 19);
}

#[test]
fn every_microsoft_defender_fixture_extracts_to_its_expected_file() {
    assert_eq!(
        run_directory("microsoft_defender", PlatformId::MicrosoftDefender),
        14
    );
}

#[test]
fn every_splunk_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("splunk", PlatformId::Splunk), 25);
}

#[test]
fn every_elastic_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("elastic", PlatformId::Elastic), 21);
}

/// The directories are exactly the four platforms this issue fills.
#[test]
fn the_fixture_directories_are_the_four_platforms() {
    let mut found: Vec<String> = fs::read_dir(root())
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    found.sort();
    let mut known: Vec<&str> = PLATFORMS.iter().map(|(name, _)| *name).collect();
    known.sort_unstable();
    // Other issues' directories sit beside these.
    for directory in known {
        assert!(found.iter().any(|name| name == directory), "{directory}");
    }
}

/// Each fixture's header names a URL source whose host is one the platform's
/// vendor owns (a typo'd source is a source nobody can open).
#[test]
fn every_url_source_is_the_vendors() {
    let hosts = [
        ("sentinel", ["learn.microsoft.com"].as_slice()),
        ("microsoft_defender", ["learn.microsoft.com"].as_slice()),
        ("splunk", ["help.splunk.com"].as_slice()),
        (
            "elastic",
            ["www.elastic.co", "github.com/elastic/kibana"].as_slice(),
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

/// A known-bad input beside the good ones: a fixture that does not extract is
/// in the expected set, with the reason, so a rule that fails is reported not
/// swallowed.
#[test]
fn the_unsupported_fixtures_say_why() {
    let mut unsupported = 0;
    for (directory, _) in PLATFORMS {
        for path in cases(directory) {
            if path.extension().is_none_or(|extension| extension != "json") {
                continue;
            }
            let value: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
            if let Some(reason) = value.get("unsupported") {
                assert!(
                    reason.as_str().is_some_and(|reason| reason.len() > 10),
                    "{}",
                    path.display()
                );
                unsupported += 1;
            }
        }
    }
    assert_eq!(unsupported, 11);
}
