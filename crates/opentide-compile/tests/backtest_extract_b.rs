//! Schedule and alert-model extraction for CrowdStrike, Graylog, Exabeam and
//! Google SecOps (`specs/backtest.md`; epic #3632, issue 04b): each block
//! fixture under `tests/fixtures/backtest/extract/<platform>/` runs as a case,
//! and its expected `.json` is the schedule, the alert model, and what the plan
//! prints.
//!
//! A fixture is a YAML file whose header comments name its vendor source (a
//! URL) and the behaviour it holds. Its body is the platform `block`, and
//! optionally the tenant's `setup`. The expected file beside it is checked in
//! and reviewed; `BACKTEST_BLESS=1 cargo nextest run -p opentide-compile --test
//! backtest_extract_b` writes the ones that are missing or differ, for the
//! reviewer to read in the diff.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

use std::fs;
use std::path::{Path, PathBuf};

use opentide_compile::Json;
use opentide_compile::backtest::extract::{Extracted, Unsupported, extract};
use opentide_compile::backtest::schedule::Schedule;
use opentide_schema::platforms::PlatformId;
use serde_json::{Value, json};

/// The fixtures of one platform, by directory name, and the hosts the vendor's
/// sources are on.
const PLATFORMS: [(&str, PlatformId, &[&str]); 4] = [
    (
        "crowdstrike",
        PlatformId::Crowdstrike,
        &["developer.crowdstrike.com"],
    ),
    (
        "graylog",
        PlatformId::Graylog,
        &["go2docs.graylog.org", "github.com/Graylog2/graylog2-server"],
    ),
    (
        "exabeam",
        PlatformId::Exabeam,
        &["docs.exabeam.com", "developers.exabeam.com"],
    ),
    (
        "google_secops",
        PlatformId::GoogleSecops,
        &["docs.cloud.google.com"],
    ),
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
        } => json!({
            "kind": "interval",
            "every_seconds": secs(*every),
            "lookback_seconds": secs(*lookback),
            "delay_seconds": secs(*delay),
            "clock": clock.name(),
            "active": active.map(|active| json!({
                "from": active.from.map(|at| at.to_string()),
                "to": active.to.map(|at| at.to_string()),
            })),
            "mask": mask.as_ref().map(|mask| json!({
                "expressions": mask.expressions,
                "zone": mask.zone,
            })),
        }),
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

/// The files of a platform's directory, sorted.
fn cases(directory: &str) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = fs::read_dir(root().join(directory))
        .unwrap_or_else(|error| panic!("{directory}: {error}"))
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.sort();
    paths
}

fn has_extension(path: &Path, extension: &str) -> bool {
    path.extension().is_some_and(|found| found == extension)
}

fn blessing() -> bool {
    std::env::var_os("BACKTEST_BLESS").is_some_and(|value| value == "1")
}

/// The header comments of a fixture: the lines before its body.
fn header(text: &str) -> Vec<&str> {
    text.lines()
        .take_while(|line| line.starts_with('#'))
        .collect()
}

/// Runs every fixture of `directory` as a case: the header names a vendor
/// source and a behaviour, the body extracts to the expected file, and no
/// expected file is without a case. Returns the number of cases.
fn run_directory(directory: &str, platform: PlatformId) -> usize {
    let mut count = 0;
    let mut expected_files = Vec::new();
    for path in cases(directory) {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if has_extension(&path, "json") {
            expected_files.push(path);
            continue;
        }
        assert!(
            has_extension(&path, "yaml"),
            "{directory}/{name} is neither a case nor an expected file"
        );
        let text = fs::read_to_string(&path).unwrap();
        let header = header(&text);
        assert!(
            header
                .iter()
                .any(|line| line.starts_with("# Source: https://")),
            "{directory}/{name}: the header names no source URL"
        );
        assert!(
            header.iter().any(|line| line.starts_with("# Behaviour: ")),
            "{directory}/{name}: the header names no behaviour"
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

#[test]
fn every_crowdstrike_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("crowdstrike", PlatformId::Crowdstrike), 13);
}

#[test]
fn every_graylog_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("graylog", PlatformId::Graylog), 15);
}

#[test]
fn every_exabeam_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("exabeam", PlatformId::Exabeam), 18);
}

#[test]
fn every_google_secops_fixture_extracts_to_its_expected_file() {
    assert_eq!(run_directory("google_secops", PlatformId::GoogleSecops), 13);
}

/// The directories include exactly the four platforms this issue fills (other
/// issues' directories sit beside them).
#[test]
fn the_fixture_directories_are_there_for_the_four_platforms() {
    let found: Vec<String> = fs::read_dir(root())
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    for (directory, _, _) in PLATFORMS {
        assert!(found.iter().any(|name| name == directory), "{directory}");
    }
}

/// Each fixture's header names only sources on a host the platform's vendor
/// owns (a typo'd source is a source nobody can open), and a platform's
/// fixtures name at least one.
#[test]
fn every_url_source_is_the_vendors() {
    for (directory, _, allowed) in PLATFORMS {
        for path in cases(directory) {
            if !has_extension(&path, "yaml") {
                continue;
            }
            let text = fs::read_to_string(&path).unwrap();
            let mut sources = 0;
            for line in header(&text) {
                if let Some(url) = line.strip_prefix("# Source: https://") {
                    sources += 1;
                    assert!(
                        allowed.iter().any(|host| url.starts_with(host)),
                        "{}: {url}",
                        path.display()
                    );
                }
            }
            assert!(sources >= 1, "{}: no source", path.display());
        }
    }
}

/// A known-bad input beside the good ones: a fixture that does not extract is
/// in the expected set, with the reason, so a rule that fails is reported, not
/// swallowed. Counted per platform.
#[test]
fn the_unsupported_fixtures_say_why() {
    let expected = [
        ("crowdstrike", 3),
        ("graylog", 2),
        ("exabeam", 2),
        ("google_secops", 2),
    ];
    for (directory, count) in expected {
        let mut unsupported = 0;
        for path in cases(directory) {
            if !has_extension(&path, "json") {
                continue;
            }
            let value: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
            if let Some(reason) = value.get("unsupported") {
                assert!(
                    reason.as_str().is_some_and(|reason| reason.len() > 10),
                    "{}",
                    path.display()
                );
                assert!(
                    path.file_name()
                        .unwrap()
                        .to_string_lossy()
                        .contains("unsupported")
                        || path
                            .file_name()
                            .unwrap()
                            .to_string_lossy()
                            .contains("required"),
                    "{}: an unsupported case is named for it",
                    path.display()
                );
                unsupported += 1;
            }
        }
        assert_eq!(unsupported, count, "{directory}");
    }
}

/// Every guardrail extraction carries is unverified except SecOps's, and the
/// gate must not read an unverified one as `would_deactivate`: the expected
/// files say so for each platform.
#[test]
fn only_the_secops_guardrail_is_verified() {
    for (directory, _, _) in PLATFORMS {
        for path in cases(directory) {
            if !has_extension(&path, "json") {
                continue;
            }
            let value: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
            let Some(model) = value.get("model") else {
                continue;
            };
            let guardrail = &model["guardrail"];
            if guardrail.is_null() {
                // Graylog has none.
                assert_eq!(directory, "graylog", "{}", path.display());
                continue;
            }
            assert_eq!(
                guardrail["verified"],
                json!(directory == "google_secops"),
                "{}",
                path.display()
            );
        }
    }
}
