//! `backtest.toml` (`specs/backtest.md`, The budget file): the model, the
//! layering by name, the JSON Schema and every validation code that a file
//! decides on its own, against the specifications repository's fixtures
//! (`tests/fixtures/backtest/{valid,invalid,warning}/`, copied verbatim: a
//! new file there is a new case).
//!
//! Today is pinned to 2026-12-13, the day the fixtures say (`# Pinned today
//! is 2026-12-13`), and handed to the check as an argument.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a fixture that does not parse fails the test"
)]

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Duration;

use jiff::civil::{Date, date};
use opentide_schema::configuration::backtest::{
    BUDGET_KEYS, BacktestConfig, BacktestConfiguration, Budget, Conditions, ExceptionDays, Level,
    MaxQueries, Read, Settings, Timeout, parse_duration, read_layers,
};
use opentide_schema::configuration::checks::{self, Layers};
use opentide_schema::configuration::resolve::{Folder, Instance, resolve};
use opentide_schema::configuration::{Severity, bundled, codes, toml as config_toml};
use opentide_schema::from_node::Context;
use opentide_schema::generate::configuration::{configuration_router, configuration_schema};
use opentide_schema::{ErrorKind, FromNode, ValueRule};
use serde_json::json;

/// An override's name, mean and severity condition.
type Placed<'a> = (&'a str, Option<f64>, Option<Vec<String>>);

const TODAY: Date = date(2026, 12, 13);
const PATH: &str = "/w/.opentide/configurations/backtest.toml";

/// The codes whose check needs the catalogue or the configuration's tenants,
/// which are the next issue's (#3632, 02): the file alone reports none of them.
const CATALOGUE_CODES: [&str; 4] = [
    "backtest_unknown_selector",
    "backtest_peak_below_mean",
    "backtest_exception_overlap",
    "backtest_exception_stale",
];

fn read(files: &[&str]) -> Read {
    read_on(files, TODAY)
}

/// `files` read as the layers after the bundled default.
fn read_on(files: &[&str], today: Date) -> Read {
    let bundled = config_toml::parse(bundled::text("backtest.toml").unwrap()).unwrap();
    let documents: Vec<_> = files
        .iter()
        .map(|text| config_toml::parse(text).unwrap())
        .collect();
    let mut nodes = vec![bundled.node()];
    nodes.extend(documents.iter().map(|document| document.node()));
    read_layers(&nodes, today)
}

fn config(files: &[&str]) -> BacktestConfig {
    let read = read(files);
    assert_eq!(read.issues, [], "{files:?}");
    read.config.unwrap()
}

/// `(code, severity, layer, field path)` of each finding.
fn found(read: &Read) -> Vec<(&'static str, Severity, usize, Vec<String>)> {
    read.issues
        .iter()
        .map(|issue| {
            (
                issue.code,
                issue.severity,
                issue.layer,
                issue.field_path.clone(),
            )
        })
        .collect()
}

fn codes_of(read: &Read) -> Vec<&'static str> {
    read.issues.iter().map(|issue| issue.code).collect()
}

fn path(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

fn fixtures(directory: &str) -> Vec<(String, String)> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/backtest");
    let mut files: Vec<(String, String)> = std::fs::read_dir(root.join(directory))
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let name = format!(
                "{directory}/{}",
                path.file_name().unwrap().to_str().unwrap()
            );
            (name, std::fs::read_to_string(path).unwrap())
        })
        .collect();
    files.sort();
    files
}

fn expected_code(text: &str) -> String {
    text.lines()
        .next()
        .and_then(|line| line.strip_prefix("# expect: "))
        .unwrap_or_else(|| panic!("a fixture starts with `# expect: <code>`: {text}"))
        .trim()
        .to_owned()
}

// --- the specifications repository's fixtures, every file a case -----------------------------

#[test]
fn every_valid_fixture_reads_clean() {
    let files = fixtures("valid");
    assert_eq!(files.len(), 6, "a fixture added to valid/ is a case here");
    for (name, text) in files {
        let read = read(&[&text]);
        assert_eq!(read.issues, [], "{name}");
        assert!(read.config.is_some(), "{name}");
    }
}

#[test]
fn every_invalid_and_warning_fixture_reports_its_code_and_only_that() {
    let mut walked = 0;
    let mut checked_here = BTreeSet::new();
    for (name, text) in fixtures("invalid").into_iter().chain(fixtures("warning")) {
        walked += 1;
        let expected = expected_code(&text);
        let read = read(&[&text]);
        if CATALOGUE_CODES.contains(&expected.as_str()) {
            // Known bad for the next issue: this one's check sees a sound file.
            assert_eq!(read.issues, [], "{name}: needs the catalogue");
            assert!(read.config.is_some(), "{name}");
            continue;
        }
        let distinct: BTreeSet<&str> = codes_of(&read).into_iter().collect();
        assert_eq!(distinct, BTreeSet::from([expected.as_str()]), "{name}");
        checked_here.insert(expected);
    }
    assert_eq!(walked, 15, "a fixture added is a case: classify its code");
    assert_eq!(
        checked_here,
        BTreeSet::from(
            [
                "backtest_unknown_key",
                "backtest_invalid_value",
                "backtest_missing_key",
                "backtest_empty_conditions",
                "backtest_duplicate_name",
                "backtest_exception_incomplete",
                "backtest_exception_too_long",
                "backtest_exception_expired",
            ]
            .map(str::to_owned)
        )
    );
}

#[test]
fn an_error_fixture_has_no_config_and_the_expired_warning_keeps_it() {
    let invalid = fixtures("invalid");
    let (_, text) = invalid
        .iter()
        .find(|(name, _)| name == "invalid/unknown_key.toml")
        .unwrap();
    let failed = read(&[text]);
    assert_eq!(failed.config, None);
    assert!(failed.failed());
    assert!(!read(&[]).failed());
    let warning = fixtures("warning");
    let (_, text) = warning
        .iter()
        .find(|(name, _)| name == "warning/exception_expired.toml")
        .unwrap();
    let read = read(&[text]);
    assert_eq!(read.issues.len(), 1);
    assert_eq!(read.issues[0].severity, Severity::Warning);
    assert!(!read.failed());
    assert_eq!(read.config.unwrap().exceptions.len(), 1);
}

// --- the keys and their defaults -------------------------------------------------------------

#[test]
fn the_bundled_file_is_the_bundled_default() {
    let read = read(&[]);
    assert_eq!(read.issues, []);
    assert_eq!(read.config, Some(BacktestConfig::bundled()));
}

#[test]
fn the_minimal_file_resolves_to_the_defaults_with_breach_error() {
    let resolved = config(&["[budget]\nbreach = \"error\"\n"]);
    assert_eq!(resolved.backtest, Settings::default());
    assert_eq!(
        resolved.budget,
        Budget {
            daily_mean: Some(5.0),
            daily_peak: Some(25),
            max_increase: None,
            breach: Some(Level::Error),
            // Absent means "as breach", resolved later: not a stored default.
            unmeasured: None,
            estimated_breach: None,
            grandfather: Some(true),
        }
    );
    assert_eq!(resolved.overrides, []);
    assert_eq!(resolved.exceptions, []);
}

#[test]
fn the_complete_file_reads_every_key() {
    let (_, text) = fixtures("valid")
        .into_iter()
        .find(|(name, _)| name == "valid/complete.toml")
        .unwrap();
    let resolved = config(&[&text]);
    assert_eq!(
        resolved.backtest,
        Settings {
            window_days: 14,
            max_queries_per_rule: 200,
            timeout: Duration::from_mins(30),
            max_exception_days: 90,
        }
    );
    assert_eq!(
        resolved.budget,
        Budget {
            daily_mean: Some(5.0),
            daily_peak: Some(25),
            max_increase: Some(2.0),
            breach: Some(Level::Error),
            unmeasured: None,
            estimated_breach: Some(Level::Warning),
            grandfather: Some(true),
        }
    );
    let names: Vec<&str> = resolved
        .overrides
        .iter()
        .map(|entry| entry.name.as_str())
        .collect();
    assert_eq!(names, ["precise-high", "emea-splunk", "informational"]);
    assert_eq!(
        resolved.overrides[0].conditions,
        Conditions {
            severity: Some(vec!["High".into(), "Critical".into()]),
            ..Conditions::default()
        }
    );
    assert_eq!(
        resolved.overrides[0].budget,
        Budget {
            daily_mean: Some(2.0),
            daily_peak: Some(10),
            ..Budget::default()
        }
    );
    assert_eq!(
        resolved.overrides[1].conditions,
        Conditions {
            platforms: Some(vec!["splunk".into()]),
            tenants: Some(vec!["splunk-soc-emea".into()]),
            ..Conditions::default()
        }
    );
    assert_eq!(
        resolved.overrides[2].budget,
        Budget {
            breach: Some(Level::Off),
            ..Budget::default()
        }
    );
    let exception = &resolved.exceptions[0];
    assert_eq!(exception.name, "DET-1432");
    assert_eq!(exception.rule, "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40");
    assert_eq!(exception.tenants, Some(vec!["sentinel-prod".to_owned()]));
    assert_eq!(exception.budget.daily_mean, Some(60.0));
    assert_eq!(exception.budget.daily_peak, Some(150));
    assert_eq!(exception.owner, "soc-detection");
    assert_eq!(exception.expires, date(2027, 1, 15));
    assert!(exception.reason.starts_with("Noisy by design"));
}

/// The settings a `[backtest]` table leaves, or the finding code of its error.
fn backtest_value(key: &str, value: &str) -> Result<Settings, Vec<&'static str>> {
    let text = format!("[backtest]\n{key} = {value}\n");
    let read = read(&[&text]);
    match read.config {
        Some(config) => Ok(config.backtest),
        None => Err(codes_of(&read)),
    }
}

/// The budget a `[budget]` table leaves, or the finding codes of its error.
fn budget_value(key: &str, value: &str) -> Result<Budget, Vec<&'static str>> {
    let text = format!("[budget]\n{key} = {value}\n");
    let read = read(&[&text]);
    match read.config {
        Some(config) => Ok(config.budget),
        None => Err(codes_of(&read)),
    }
}

#[test]
fn window_is_whole_days_from_1_to_90() {
    for (text, days) in [
        ("\"1d\"", 1),
        ("\"14d\"", 14),
        ("\"89d\"", 89),
        ("\"90d\"", 90),
    ] {
        assert_eq!(backtest_value("window", text).unwrap().window_days, days);
    }
    for bad in [
        "\"0d\"", "\"91d\"", "\"100d\"", "\"14h\"", "\"24h\"", "\"30m\"", "\"14\"", "\"d\"",
        "\"-1d\"", "\"+7d\"", "\"07d\"", "\"7 d\"", "\" 7d\"", "\"7D\"", "14", "true",
    ] {
        assert_eq!(
            backtest_value("window", bad).map(|_| ()),
            Err(vec!["backtest_invalid_value"]),
            "{bad}"
        );
    }
}

#[test]
fn timeout_is_a_positive_whole_number_and_m_h_or_d() {
    for (text, seconds) in [
        ("\"1m\"", 60),
        ("\"30m\"", 1800),
        ("\"90m\"", 5400),
        ("\"1h\"", 3600),
        ("\"2h\"", 7200),
        ("\"1d\"", 86_400),
    ] {
        assert_eq!(
            backtest_value("timeout", text).unwrap().timeout,
            Duration::from_secs(seconds),
            "{text}"
        );
    }
    for bad in [
        "\"0m\"",
        "\"0h\"",
        "\"1s\"",
        "\"1w\"",
        "\"1h10m\"",
        "\"PT1H\"",
        "\"-5m\"",
        "\"m\"",
        "\"\"",
        "\" 30m\"",
        "\"30 m\"",
        "\"99999999999999999999m\"",
        "30",
    ] {
        assert_eq!(
            backtest_value("timeout", bad).map(|_| ()),
            Err(vec!["backtest_invalid_value"]),
            "{bad}"
        );
    }
}

#[test]
fn max_queries_per_rule_is_at_least_1() {
    assert_eq!(
        backtest_value("max_queries_per_rule", "1")
            .unwrap()
            .max_queries_per_rule,
        1
    );
    assert_eq!(
        backtest_value("max_queries_per_rule", "2")
            .unwrap()
            .max_queries_per_rule,
        2
    );
    for bad in ["0", "-1", "1.5", "\"200\"", "4294967296"] {
        assert_eq!(
            backtest_value("max_queries_per_rule", bad).map(|_| ()),
            Err(vec!["backtest_invalid_value"]),
            "{bad}"
        );
    }
}

#[test]
fn max_exception_days_is_1_to_365() {
    for (text, days) in [("1", 1), ("2", 2), ("364", 364), ("365", 365)] {
        assert_eq!(
            backtest_value("max_exception_days", text)
                .unwrap()
                .max_exception_days,
            days
        );
    }
    for bad in ["0", "-1", "366", "1000", "90.5", "\"90\""] {
        assert_eq!(
            backtest_value("max_exception_days", bad).map(|_| ()),
            Err(vec!["backtest_invalid_value"]),
            "{bad}"
        );
    }
}

/// The error kinds of `[backtest]`'s whole numbers, as the model reports them
/// to any reader of its `FromNode` conversion: `below_minimum` under the
/// least value, `invalid_value` over the greatest or past `u32`.
#[test]
fn a_whole_number_under_its_minimum_is_below_minimum_and_over_its_maximum_invalid() {
    let kinds = |line: &str| {
        let document = config_toml::parse(&format!("[backtest]\n{line}\n")).unwrap();
        let mut cx = Context::new();
        let model = BacktestConfiguration::from_node(document.node(), &mut cx);
        let kinds: Vec<ErrorKind> = cx.into_errors().iter().map(|error| error.kind).collect();
        (model.is_some(), kinds)
    };
    let below = ErrorKind::InvalidValue(ValueRule::BelowMinimum);
    let invalid = ErrorKind::InvalidValue(ValueRule::Invalid);
    for (line, kind) in [
        ("max_queries_per_rule = 0", below),
        ("max_queries_per_rule = -1", below),
        ("max_queries_per_rule = 4294967296", invalid),
        ("max_exception_days = 0", below),
        ("max_exception_days = -2", below),
        ("max_exception_days = 366", invalid),
        ("max_exception_days = 4294967297", invalid),
    ] {
        assert_eq!(kinds(line), (false, vec![kind]), "{line}");
    }
    for line in [
        "max_queries_per_rule = 1",
        "max_exception_days = 1",
        "max_exception_days = 365",
    ] {
        assert_eq!(kinds(line), (true, vec![]), "{line}");
    }
}

/// A `[backtest]` table written back: `timeout` in the largest unit that
/// divides it, so `"120m"` is `"2h"` and `"2880m"` is `"2d"`.
#[test]
fn a_timeout_is_written_in_the_largest_unit_that_divides_it() {
    let written = |text: &str| {
        let document = config_toml::parse(&format!("[backtest]\ntimeout = {text}\n")).unwrap();
        let mut cx = Context::new();
        let model = BacktestConfiguration::from_node(document.node(), &mut cx).unwrap();
        assert_eq!(cx.into_errors(), [], "{text}");
        serde_json::to_value(&model).unwrap()["backtest"]["timeout"].clone()
    };
    for (text, shown) in [
        ("\"90m\"", "90m"),
        ("\"3h\"", "3h"),
        ("\"180m\"", "3h"),
        ("\"2d\"", "2d"),
        ("\"48h\"", "2d"),
        ("\"2880m\"", "2d"),
        ("\"1500m\"", "25h"),
    ] {
        assert_eq!(written(text), json!(shown), "{text}");
    }
    assert_eq!(
        serde_json::to_value(Timeout(Duration::from_hours(7 * 24))).unwrap(),
        json!("7d")
    );
}

#[test]
/// `specs/backtest.md` 1.3: `daily_mean` and `max_increase` are finite, so
/// `inf`, `-inf` and `nan` are `backtest_invalid_value`.
fn daily_peak_is_an_integer_and_daily_mean_a_number() {
    assert_eq!(
        budget_value("daily_mean", "2.5").unwrap().daily_mean,
        Some(2.5)
    );
    assert_eq!(
        budget_value("daily_mean", "0").unwrap().daily_mean,
        Some(0.0)
    );
    assert_eq!(
        budget_value("daily_mean", "7").unwrap().daily_mean,
        Some(7.0)
    );
    assert_eq!(budget_value("daily_peak", "0").unwrap().daily_peak, Some(0));
    assert_eq!(
        budget_value("daily_peak", "30").unwrap().daily_peak,
        Some(30)
    );
    assert_eq!(
        budget_value("max_increase", "0.5").unwrap().max_increase,
        Some(0.5)
    );
    assert_eq!(
        budget_value("max_increase", "0").unwrap().max_increase,
        Some(0.0)
    );
    for (key, bad) in [
        ("daily_peak", "2.5"),
        ("daily_peak", "-1"),
        ("daily_peak", "\"25\""),
        ("daily_mean", "-0.5"),
        ("daily_mean", "-1"),
        ("daily_mean", "nan"),
        ("daily_mean", "inf"),
        ("daily_mean", "+inf"),
        ("daily_mean", "-inf"),
        ("max_increase", "inf"),
        ("max_increase", "nan"),
        ("daily_mean", "\"5\""),
        ("max_increase", "-2"),
        ("max_increase", "true"),
    ] {
        assert_eq!(
            budget_value(key, bad).map(|_| ()),
            Err(vec!["backtest_invalid_value"]),
            "{key} = {bad}"
        );
    }
}

#[test]
fn a_level_is_one_of_four_lower_case_names() {
    for level in Level::ALL {
        for key in ["breach", "unmeasured", "estimated_breach"] {
            let read = budget_value(key, &format!("\"{}\"", level.name())).unwrap();
            let set = match key {
                "breach" => read.breach,
                "unmeasured" => read.unmeasured,
                _ => read.estimated_breach,
            };
            assert_eq!(set, Some(level), "{key}");
        }
    }
    for bad in [
        "\"fail\"",
        "\"Error\"",
        "\"ERROR\"",
        "\"warn\"",
        "\"\"",
        "1",
        "true",
    ] {
        assert_eq!(
            budget_value("breach", bad).map(|_| ()),
            Err(vec!["backtest_invalid_value"]),
            "{bad}"
        );
    }
}

#[test]
fn grandfather_is_a_boolean() {
    assert_eq!(
        budget_value("grandfather", "false").unwrap().grandfather,
        Some(false)
    );
    assert_eq!(
        budget_value("grandfather", "true").unwrap().grandfather,
        Some(true)
    );
    for bad in ["\"true\"", "1", "\"yes\""] {
        assert_eq!(
            budget_value("grandfather", bad).map(|_| ()),
            Err(vec!["backtest_invalid_value"]),
            "{bad}"
        );
    }
}

#[test]
fn the_duration_grammar_is_one_positive_whole_number_and_a_unit() {
    for (text, seconds) in [
        ("1m", 60),
        ("30m", 1800),
        ("1h", 3600),
        ("14d", 14 * 86_400),
        ("90d", 90 * 86_400),
    ] {
        assert_eq!(
            parse_duration(text),
            Some(Duration::from_secs(seconds)),
            "{text}"
        );
    }
    for bad in [
        "",
        "m",
        "0m",
        "00m",
        "01m",
        "-1m",
        "+1m",
        "1",
        "1s",
        "1M",
        "1 m",
        " 1m",
        "1m ",
        "1.5h",
        "1h10m",
        "PT1H",
        "٣m",
        "99999999999999999999d",
        "18446744073709551615d",
    ] {
        assert_eq!(parse_duration(bad), None, "{bad:?}");
    }
}

// --- names, keys and tables ------------------------------------------------------------------

#[test]
fn an_unknown_key_is_reported_wherever_it_is() {
    for (text, at) in [
        (
            "[budget]\nalerts_per_day = 5\n",
            path(&["budget", "alerts_per_day"]),
        ),
        (
            "[backtest]\nwindows = \"1d\"\n",
            path(&["backtest", "windows"]),
        ),
        ("[extra]\na = 1\n", path(&["extra"])),
        (
            "[[overrides]]\nname = \"a\"\nconditions = { region = [\"eu\"] }\nbreach = \"off\"\n",
            path(&["overrides", "0", "conditions", "region"]),
        ),
        (
            "[[overrides]]\nname = \"a\"\nconditions = { severity = [\"High\"] }\nrule = \"x\"\nbreach = \"off\"\n",
            path(&["overrides", "0", "rule"]),
        ),
        (
            "[[exceptions]]\nname = \"a\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\nbreach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\nticket = 1\n",
            path(&["exceptions", "0", "ticket"]),
        ),
    ] {
        let read = read(&[text]);
        assert_eq!(
            found(&read),
            [("backtest_unknown_key", Severity::Error, 1, at)],
            "{text}"
        );
        assert_eq!(read.config, None);
    }
}

#[test]
fn a_value_of_the_wrong_shape_is_invalid_not_unknown() {
    for text in [
        "backtest = 5\n",
        "budget = [1]\n",
        "overrides = { a = 1 }\n",
        "exceptions = \"x\"\n",
        "[[overrides]]\nname = 5\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"\"\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"   \"\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"a\"\nconditions = \"High\"\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"a\"\nconditions = { severity = \"High\" }\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"a\"\nconditions = { severity = [1] }\nbreach = \"off\"\n",
    ] {
        let read = read(&[text]);
        assert_eq!(
            codes_of(&read),
            ["backtest_invalid_value"],
            "{text}: {:?}",
            read.issues
        );
    }
}

fn exception_with(key_line: &str) -> String {
    let mut text = String::from(
        "[[exceptions]]\nname = \"E\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\n\
         breach = \"off\"\nreason = \"why\"\nowner = \"soc\"\nexpires = 2027-01-15\n",
    );
    text.push_str(key_line);
    text.push('\n');
    text
}

#[test]
fn an_exceptions_text_keys_are_not_blank_and_its_rule_is_a_lower_case_uuid() {
    // A later key of the same name is a TOML error, so each case replaces one.
    let replace = |key: &str, value: &str| -> String {
        exception_with("")
            .lines()
            .map(|line| {
                if line.starts_with(&format!("{key} ")) {
                    format!("{key} = {value}")
                } else {
                    line.to_owned()
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    for (key, bad) in [
        ("reason", "\"\""),
        ("reason", "\" \\t\""),
        ("owner", "\"\""),
        ("owner", "\"  \""),
        ("rule", "\"9F3C2A1E-0D4B-4C6E-8A2F-1B7D5E3C9A40\""),
        ("rule", "\"9f3c2a1e0d4b4c6e8a2f1b7d5e3c9a40\""),
        ("rule", "\"{9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40}\""),
        ("rule", "\"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a4\""),
        ("rule", "\"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a400\""),
        ("rule", "\"not-a-uuid\""),
        ("rule", "5"),
        ("expires", "\"2027-01-15\""),
        ("expires", "2027-01-15T10:00:00Z"),
        ("expires", "2027-01-15T10:00:00"),
        ("expires", "10:00:00"),
        ("expires", "20270115"),
    ] {
        let text = replace(key, bad);
        let read = read(&[&text]);
        assert_eq!(
            found(&read),
            [(
                "backtest_invalid_value",
                Severity::Error,
                1,
                path(&["exceptions", "0", key])
            )],
            "{key} = {bad}"
        );
    }
    let good = read(&[&replace("rule", "\"00000000-0000-4000-8000-000000000000\"")]);
    assert_eq!(good.issues, []);
}

#[test]
fn an_override_needs_a_name_and_conditions_an_exception_a_name_and_a_rule() {
    let read = read(&["[[overrides]]\nbreach = \"off\"\n"]);
    assert_eq!(
        found(&read),
        [
            (
                "backtest_missing_key",
                Severity::Error,
                1,
                path(&["overrides", "0", "name"])
            ),
            (
                "backtest_missing_key",
                Severity::Error,
                1,
                path(&["overrides", "0", "conditions"])
            ),
        ]
    );
    let only_conditions = self::read(&["[[overrides]]\nname = \"a\"\nbreach = \"off\"\n"]);
    assert_eq!(
        found(&only_conditions),
        [(
            "backtest_missing_key",
            Severity::Error,
            1,
            path(&["overrides", "0", "conditions"])
        )]
    );
    let no_name = self::read(&[
        "[[exceptions]]\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\nbreach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n",
    ]);
    assert_eq!(
        found(&no_name),
        [(
            "backtest_missing_key",
            Severity::Error,
            1,
            path(&["exceptions", "0", "name"])
        )]
    );
    let no_rule = self::read(&[
        "[[exceptions]]\nname = \"a\"\nbreach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n",
    ]);
    assert_eq!(
        found(&no_rule),
        [(
            "backtest_missing_key",
            Severity::Error,
            1,
            path(&["exceptions", "0", "rule"])
        )]
    );
}

#[test]
fn an_exception_needs_reason_owner_expires_and_a_budget_key() {
    let base = |without: &str| -> String {
        let mut text = String::from(
            "[[exceptions]]\nname = \"E\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\n",
        );
        for line in [
            "breach = \"off\"",
            "reason = \"why\"",
            "owner = \"soc\"",
            "expires = 2027-01-15",
        ] {
            if !line.starts_with(without) {
                text.push_str(line);
                text.push('\n');
            }
        }
        text
    };
    for (without, at) in [
        ("reason", path(&["exceptions", "0", "reason"])),
        ("owner", path(&["exceptions", "0", "owner"])),
        ("expires", path(&["exceptions", "0", "expires"])),
        ("breach", path(&["exceptions", "0"])),
    ] {
        let read = read(&[&base(without)]);
        assert_eq!(
            found(&read),
            [("backtest_exception_incomplete", Severity::Error, 1, at)],
            "without {without}"
        );
    }
    assert_eq!(read(&[&base("nothing")]).issues, []);
}

#[test]
fn an_override_sets_a_budget_key_and_names_a_condition() {
    let no_key = read(&["[[overrides]]\nname = \"a\"\nconditions = { severity = [\"High\"] }\n"]);
    assert_eq!(
        found(&no_key),
        [(
            "backtest_empty_conditions",
            Severity::Error,
            1,
            path(&["overrides", "0"])
        )]
    );
    let empty = read(&["[[overrides]]\nname = \"a\"\nconditions = {}\nbreach = \"off\"\n"]);
    assert_eq!(
        found(&empty),
        [(
            "backtest_empty_conditions",
            Severity::Error,
            1,
            path(&["overrides", "0", "conditions"])
        )]
    );
    let empty_list =
        read(&["[[overrides]]\nname = \"a\"\nconditions = { tenants = [] }\nbreach = \"off\"\n"]);
    assert_eq!(
        found(&empty_list),
        [(
            "backtest_empty_conditions",
            Severity::Error,
            1,
            path(&["overrides", "0", "conditions", "tenants"])
        )]
    );
    // One key set and one empty: the empty one alone is the error.
    let one_empty = read(&[
        "[[overrides]]\nname = \"a\"\nconditions = { tenants = [\"t\"], flags = [] }\nbreach = \"off\"\n",
    ]);
    assert_eq!(
        found(&one_empty),
        [(
            "backtest_empty_conditions",
            Severity::Error,
            1,
            path(&["overrides", "0", "conditions", "flags"])
        )]
    );
    for key in ["platforms", "tenants", "severity", "status", "flags"] {
        let text = format!(
            "[[overrides]]\nname = \"a\"\nconditions = {{ {key} = [\"x\"] }}\nbreach = \"off\"\n"
        );
        assert_eq!(read(&[&text]).issues, [], "{key}");
    }
}

#[test]
fn an_override_with_one_key_is_complete() {
    for key in BUDGET_KEYS {
        let value = match key {
            "breach" | "unmeasured" | "estimated_breach" => "\"off\"",
            "grandfather" => "false",
            _ => "1",
        };
        let text = format!(
            "[[overrides]]\nname = \"a\"\nconditions = {{ severity = [\"High\"] }}\n{key} = {value}\n"
        );
        assert_eq!(read(&[&text]).issues, [], "{key}");
    }
}

#[test]
fn a_name_used_twice_in_one_file_is_reported_at_each_repeat() {
    let overrides = read(&[concat!(
        "[[overrides]]\nname = \"a\"\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"b\"\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"a\"\nconditions = { severity = [\"Low\"] }\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"a\"\nconditions = { severity = [\"Low\"] }\nbreach = \"off\"\n",
    )]);
    assert_eq!(
        found(&overrides),
        [
            (
                "backtest_duplicate_name",
                Severity::Error,
                1,
                path(&["overrides", "2", "name"])
            ),
            (
                "backtest_duplicate_name",
                Severity::Error,
                1,
                path(&["overrides", "3", "name"])
            ),
        ]
    );
    let exceptions = read(&[concat!(
        "[[exceptions]]\nname = \"a\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\nbreach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n",
        "[[exceptions]]\nname = \"a\"\nrule = \"5b8e1c70-3a64-4f0e-9d21-6c4a7e8b2f13\"\nbreach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n",
    )]);
    assert_eq!(
        found(&exceptions),
        [(
            "backtest_duplicate_name",
            Severity::Error,
            1,
            path(&["exceptions", "1", "name"])
        )]
    );
    // An override and an exception may share a name: they are two arrays.
    let across = read(&[concat!(
        "[[overrides]]\nname = \"a\"\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n",
        "[[exceptions]]\nname = \"a\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\nbreach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n",
    )]);
    assert_eq!(across.issues, []);
}

#[test]
fn every_fault_of_a_file_is_reported_at_once() {
    let read = read(&[concat!(
        "[budget]\nbreach = \"fail\"\nalerts = 1\n",
        "[[overrides]]\nname = \"a\"\nconditions = {}\n",
        "[[overrides]]\nname = \"a\"\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n",
        "[[exceptions]]\nname = \"E\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\nreason = \"r\"\n",
    )]);
    let codes: BTreeSet<&str> = codes_of(&read).into_iter().collect();
    assert_eq!(
        codes,
        BTreeSet::from([
            "backtest_invalid_value",
            "backtest_unknown_key",
            "backtest_empty_conditions",
            "backtest_duplicate_name",
            "backtest_exception_incomplete",
        ])
    );
}

// --- the dates, against an injected today ----------------------------------------------------

fn exception_expiring(expires: &str, extra: &str) -> String {
    format!(
        "{extra}[[exceptions]]\nname = \"E\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\n\
         breach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = {expires}\n"
    )
}

#[test]
fn the_day_an_exception_expires_it_still_applies_and_the_day_after_it_warns() {
    let on_the_day = read_on(&[&exception_expiring("2026-12-13", "")], date(2026, 12, 13));
    assert_eq!(on_the_day.issues, []);
    assert_eq!(on_the_day.config.unwrap().exceptions.len(), 1);

    let day_after = read_on(&[&exception_expiring("2026-12-13", "")], date(2026, 12, 14));
    assert_eq!(
        found(&day_after),
        [(
            "backtest_exception_expired",
            Severity::Warning,
            1,
            path(&["exceptions", "0", "expires"])
        )]
    );
    assert!(day_after.config.is_some(), "a warning keeps the fold");

    // The month and year boundaries of the comparison.
    let last_year = read_on(&[&exception_expiring("2026-12-31", "")], date(2027, 1, 1));
    assert_eq!(codes_of(&last_year), ["backtest_exception_expired"]);
    let same_year = read_on(&[&exception_expiring("2026-12-31", "")], date(2026, 12, 31));
    assert_eq!(same_year.issues, []);
}

#[test]
fn an_exception_may_expire_max_exception_days_from_today_and_not_a_day_later() {
    // 90 days after 2026-12-13 is 2027-03-13.
    let at_90 = read(&[&exception_expiring("2027-03-13", "")]);
    assert_eq!(at_90.issues, []);
    let at_91 = read(&[&exception_expiring("2027-03-14", "")]);
    assert_eq!(
        found(&at_91),
        [(
            "backtest_exception_too_long",
            Severity::Error,
            1,
            path(&["exceptions", "0", "expires"])
        )]
    );
    assert_eq!(at_91.config, None);
    // A shorter bound set in the same file, at and one past it (30 days
    // after today is 2027-01-12).
    let shorter =
        |expires: &str| exception_expiring(expires, "[backtest]\nmax_exception_days = 30\n");
    assert_eq!(read(&[&shorter("2027-01-12")]).issues, []);
    assert_eq!(
        codes_of(&read(&[&shorter("2027-01-13")])),
        ["backtest_exception_too_long"]
    );
    // The bound of a layer that comes later still applies to an earlier
    // layer's exception: the fold's `max_exception_days` is the check's.
    let wide = read(&[
        &exception_expiring("2027-03-14", ""),
        "[backtest]\nmax_exception_days = 91\n",
    ]);
    assert_eq!(wide.issues, []);
    let narrow = read(&[
        &exception_expiring("2027-01-13", ""),
        "[backtest]\nmax_exception_days = 30\n",
    ]);
    assert_eq!(
        found(&narrow),
        [(
            "backtest_exception_too_long",
            Severity::Error,
            1,
            path(&["exceptions", "0", "expires"])
        )]
    );
    // The same file, another today: a past one is within any bound.
    let moved = read_on(&[&exception_expiring("2027-03-14", "")], date(2026, 12, 14));
    assert_eq!(moved.issues, []);
}

#[test]
fn the_date_checks_follow_the_injected_today_not_the_clock() {
    let text = exception_expiring("2027-01-15", "");
    assert_eq!(
        read_on(&[&text], date(2020, 1, 1)).issues.len(),
        1,
        "too far"
    );
    assert_eq!(read_on(&[&text], date(2026, 12, 13)).issues, []);
    assert_eq!(
        read_on(&[&text], date(2099, 1, 1)).issues.len(),
        1,
        "expired"
    );
}

// --- layers ----------------------------------------------------------------------------------

fn named(name: &str, severity: &str, daily_mean: u32) -> String {
    format!(
        "[[overrides]]\nname = \"{name}\"\nconditions = {{ severity = [\"{severity}\"] }}\n\
         daily_mean = {daily_mean}\n"
    )
}

#[test]
fn three_layers_merge_by_name_a_replaced_entry_keeps_its_place_and_a_new_name_goes_last() {
    let bundled_and = [
        // Layer 1: a, b.
        format!("{}{}", named("a", "Low", 1), named("b", "Medium", 2)),
        // Layer 2: c, then b again (replaced in place), then d.
        format!(
            "{}{}{}",
            named("c", "High", 3),
            named("b", "Critical", 20),
            named("d", "Informational", 4)
        ),
        // Layer 3: a again (replaced in place), then e.
        format!("{}{}", named("a", "High", 10), named("e", "Low", 5)),
    ];
    let resolved = config(&[&bundled_and[0], &bundled_and[1], &bundled_and[2]]);
    let order: Vec<Placed<'_>> = resolved
        .overrides
        .iter()
        .map(|entry| {
            (
                entry.name.as_str(),
                entry.budget.daily_mean,
                entry.conditions.severity.clone(),
            )
        })
        .collect();
    assert_eq!(
        order,
        [
            ("a", Some(10.0), Some(vec!["High".to_owned()])),
            ("b", Some(20.0), Some(vec!["Critical".to_owned()])),
            ("c", Some(3.0), Some(vec!["High".to_owned()])),
            ("d", Some(4.0), Some(vec!["Informational".to_owned()])),
            ("e", Some(5.0), Some(vec!["Low".to_owned()])),
        ]
    );
}

#[test]
fn a_replaced_entry_is_replaced_whole_and_inherits_no_key() {
    let earlier = concat!(
        "[[overrides]]\nname = \"a\"\nconditions = { severity = [\"High\"], tenants = [\"t\"] }\n",
        "daily_mean = 2\ndaily_peak = 10\nbreach = \"error\"\n",
        "[[exceptions]]\nname = \"E\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\n",
        "tenants = [\"t\"]\ndaily_mean = 60\nreason = \"old reason\"\nowner = \"old\"\nexpires = 2027-01-15\n",
    );
    let later = concat!(
        "[[overrides]]\nname = \"a\"\nconditions = { platforms = [\"splunk\"] }\nbreach = \"off\"\n",
        "[[exceptions]]\nname = \"E\"\nrule = \"5b8e1c70-3a64-4f0e-9d21-6c4a7e8b2f13\"\n",
        "breach = \"off\"\nreason = \"new reason\"\nowner = \"new\"\nexpires = 2027-02-01\n",
    );
    let resolved = config(&[earlier, later]);
    assert_eq!(resolved.overrides.len(), 1);
    assert_eq!(
        resolved.overrides[0].conditions,
        Conditions {
            platforms: Some(vec!["splunk".into()]),
            ..Conditions::default()
        },
        "no `severity` or `tenants` of the earlier entry"
    );
    assert_eq!(
        resolved.overrides[0].budget,
        Budget {
            breach: Some(Level::Off),
            ..Budget::default()
        },
        "no `daily_mean` or `daily_peak` of the earlier entry"
    );
    assert_eq!(resolved.exceptions.len(), 1);
    let exception = &resolved.exceptions[0];
    assert_eq!(exception.rule, "5b8e1c70-3a64-4f0e-9d21-6c4a7e8b2f13");
    assert_eq!(exception.tenants, None, "no `tenants` of the earlier entry");
    assert_eq!(exception.budget.daily_mean, None);
    assert_eq!(exception.budget.breach, Some(Level::Off));
    assert_eq!(exception.reason, "new reason");
    assert_eq!(exception.owner, "new");
    assert_eq!(exception.expires, date(2027, 2, 1));
}

#[test]
fn tables_merge_key_by_key_across_layers() {
    let resolved = config(&[
        "[backtest]\nwindow = \"30d\"\ntimeout = \"1h\"\n[budget]\ndaily_mean = 8\nmax_increase = 1\n",
        "[backtest]\nwindow = \"7d\"\n[budget]\nbreach = \"error\"\nmax_increase = 3\n",
    ]);
    assert_eq!(
        resolved.backtest,
        Settings {
            window_days: 7,
            max_queries_per_rule: 200,
            timeout: Duration::from_secs(3600),
            max_exception_days: 90,
        }
    );
    assert_eq!(
        resolved.budget,
        Budget {
            daily_mean: Some(8.0),
            daily_peak: Some(25),
            max_increase: Some(3.0),
            breach: Some(Level::Error),
            unmeasured: None,
            estimated_breach: None,
            grandfather: Some(true),
        }
    );
}

#[test]
fn a_findings_layer_is_the_layer_of_the_entry_that_stands() {
    // Layer 2's entry replaces layer 1's `a`, and has a bad value.
    let read = read(&[
        &named("a", "High", 2),
        "[[overrides]]\nname = \"b\"\nconditions = { severity = [\"Low\"] }\nbreach = \"nope\"\n",
    ]);
    assert_eq!(
        found(&read),
        [(
            "backtest_invalid_value",
            Severity::Error,
            2,
            path(&["overrides", "0", "breach"])
        )]
    );
    // A fault in the first file after the bundled one names layer 1.
    let first = self::read(&[
        "[[overrides]]\nname = \"b\"\nconditions = { severity = [\"Low\"] }\nbreach = \"nope\"\n",
        &named("a", "High", 2),
    ]);
    assert_eq!(first.issues[0].layer, 1);
    // A duplicate across layers is a replacement, not a fault.
    assert_eq!(
        self::read(&[&named("a", "High", 2), &named("a", "Low", 3)]).issues,
        []
    );
}

#[test]
fn a_layer_with_a_fault_is_left_out_of_the_fold_and_the_rest_are_still_checked() {
    let read = read(&[
        "[budget]\nbreach = \"nope\"\n",
        "[budget]\nunknown_key = 1\n",
        &exception_expiring("2027-03-14", ""),
    ]);
    let layers: Vec<(&str, usize)> = read
        .issues
        .iter()
        .map(|issue| (issue.code, issue.layer))
        .collect();
    assert_eq!(
        layers,
        [
            ("backtest_invalid_value", 1),
            ("backtest_unknown_key", 2),
            ("backtest_exception_too_long", 3),
        ]
    );
    assert_eq!(read.config, None);
}

// --- the checks as validate and the editor report them ---------------------------------------

fn issues_for(text: &str, layers: &Layers<'_>) -> Vec<opentide_schema::configuration::Finding> {
    checks::text_issues(PATH, text, layers)
}

fn pinned() -> Layers<'static> {
    Layers {
        today: Some(TODAY),
        ..Layers::default()
    }
}

#[test]
fn a_backtest_file_is_a_configuration_file_and_its_findings_carry_code_path_and_severity() {
    assert_eq!(checks::file_key(PATH).as_deref(), Some("backtest.toml"));
    assert_eq!(
        checks::file_key("backtest.toml").as_deref(),
        Some("backtest.toml")
    );
    assert!(checks::FILE_MODELS.contains(&"backtest.toml"));

    let found = issues_for("[budget]\nalerts_per_day = 5\n", &pinned());
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].code, codes::BACKTEST_UNKNOWN_KEY);
    assert_eq!(found[0].severity, Severity::Error);
    assert_eq!(found[0].field_path, ["budget", "alerts_per_day"]);
    assert_eq!(found[0].file_path.as_deref(), Some(PATH));
    assert!(
        found[0].message.contains("alerts_per_day"),
        "{}",
        found[0].message
    );

    let expired = issues_for(&exception_expiring("2026-12-12", ""), &pinned());
    assert_eq!(expired.len(), 1);
    assert_eq!(expired[0].code, codes::BACKTEST_EXCEPTION_EXPIRED);
    assert_eq!(expired[0].severity, Severity::Warning);
    assert_eq!(expired[0].field_path, ["exceptions", "0", "expires"]);

    assert_eq!(issues_for("[budget]\nbreach = \"error\"\n", &pinned()), []);
    assert_eq!(issues_for("", &pinned()), []);
}

#[test]
fn a_file_that_is_not_toml_is_backtest_invalid_value() {
    let found = issues_for("[budget\nbreach = ", &pinned());
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].code, codes::BACKTEST_INVALID_VALUE);
    assert_eq!(found[0].severity, Severity::Error);
    assert!(
        found[0].message.starts_with("Not valid TOML"),
        "{}",
        found[0].message
    );
    // Any other configuration file keeps `config_parse`.
    let other = checks::text_issues(
        "/w/.opentide/configurations/paths.toml",
        "[paths\n",
        &Layers::default(),
    );
    assert_eq!(other[0].code, codes::CONFIG_PARSE);
}

#[test]
fn the_editors_buffer_check_reports_what_validate_reports() {
    use checks::{BufferContext, buffer_issues};
    // The editor reads the clock itself, so the file's faults that do not
    // depend on today are the comparison.
    for text in [
        "[budget]\nalerts_per_day = 5\n",
        "[budget]\nbreach = \"fail\"\n",
        "[[overrides]]\nname = \"a\"\nconditions = {}\nbreach = \"off\"\n",
        "[[overrides]]\nname = \"a\"\nconditions = { tenants = [\"t\"] }\nbreach = \"off\"\n[[overrides]]\nname = \"a\"\nconditions = { tenants = [\"t\"] }\nbreach = \"off\"\n",
        "[budget\n",
        "[budget]\nbreach = \"error\"\n",
    ] {
        let buffer = buffer_issues(PATH, text, &BufferContext::default());
        let validate = issues_for(text, &pinned());
        assert_eq!(buffer, validate, "{text}");
    }
    // A parent instance's file is the last layer.
    let context = BufferContext {
        parent: Some("[budget]\nbreach = \"nope\"\n".to_owned()),
        ..BufferContext::default()
    };
    let buffer = buffer_issues(PATH, "[budget]\nbreach = \"error\"\n", &context);
    assert_eq!(buffer.len(), 1);
    assert_eq!(buffer[0].code, codes::BACKTEST_INVALID_VALUE);
    assert_eq!(
        buffer[0].field_path,
        Vec::<String>::new(),
        "a fault in another layer has no key path in this file"
    );
}

#[test]
fn a_layered_files_findings_name_the_layers_file() {
    let layers = vec![
        (
            "<bundled>/backtest.toml".to_owned(),
            Some(bundled::text("backtest.toml").unwrap().to_owned()),
        ),
        (
            "/parent/.opentide/configurations/backtest.toml".to_owned(),
            Some("[budget]\nbreach = \"nope\"\n".to_owned()),
        ),
        (
            "/ws/.opentide/configurations/backtest.toml".to_owned(),
            None,
        ),
        (
            "/other/.opentide/configurations/backtest.toml".to_owned(),
            Some("[budget\n".to_owned()),
        ),
        (
            "/last/.opentide/configurations/backtest.toml".to_owned(),
            Some(exception_expiring("2026-12-12", "")),
        ),
    ];
    let found = checks::backtest_config_issues(&layers, TODAY);
    let summary: Vec<(&str, Option<&str>, Vec<String>)> = found
        .iter()
        .map(|finding| {
            (
                finding.code.as_str(),
                finding.file_path.as_deref(),
                finding.field_path.clone(),
            )
        })
        .collect();
    assert_eq!(
        summary,
        [
            (
                "backtest_invalid_value",
                Some("/other/.opentide/configurations/backtest.toml"),
                vec![]
            ),
            (
                "backtest_invalid_value",
                Some("/parent/.opentide/configurations/backtest.toml"),
                path(&["budget", "breach"])
            ),
            (
                "backtest_exception_expired",
                Some("/last/.opentide/configurations/backtest.toml"),
                path(&["exceptions", "0", "expires"])
            ),
        ]
    );
    assert!(
        found
            .iter()
            .all(|finding| finding.context["file"] == "backtest.toml")
    );
    assert_eq!(
        checks::backtest_config_issues(&layers[..1], TODAY),
        [],
        "the bundled file alone is clean"
    );
    assert_eq!(checks::backtest_config_issues(&[], TODAY), []);
}

// --- deploy does not read it, and the schema lists it ----------------------------------------

#[test]
fn the_resolved_configuration_does_not_hold_backtest_toml() {
    let workspace = Folder {
        path: "/ws/.opentide/configurations".to_owned(),
        files: vec![
            (
                "backtest.toml".to_owned(),
                "[budget]\nbreach = \"error\"\n".to_owned(),
            ),
            ("paths.toml".to_owned(), String::new()),
        ],
        folders: Vec::new(),
    };
    let resolved = resolve(&Instance {
        workspace: Some(&workspace),
        parent: None,
        skip_parent: false,
    })
    .unwrap();
    assert!(
        resolved.get("backtest").is_none(),
        "deploy reads the resolved tree, and never `backtest.toml`"
    );
    assert!(resolved.get("paths").is_some());
    // Nor the bundled one.
    let bundled_only = resolve(&Instance::default()).unwrap();
    assert!(bundled_only.get("backtest").is_none());
    assert_eq!(bundled_only.issues(), []);
}

#[test]
fn the_configuration_schemas_list_backtest_toml_with_a_by_name_merge() {
    let router = configuration_router();
    let entry = &router["files"]["backtest.toml"];
    assert_eq!(entry["schema"], "backtest.schema.json");
    assert_eq!(entry["merge"], "by-name");
    assert_eq!(entry["by_name"], json!(["overrides", "exceptions"]));
    assert_eq!(entry["by_name_replaces"], "whole");
    assert_eq!(router["files"]["sharing.toml"]["merge"], "by-name");
    assert_eq!(router["files"]["deployment.toml"]["merge"], "deep");
    assert!(router["files"]["deployment.toml"].get("by_name").is_none());

    let schema = configuration_schema("backtest.toml").unwrap();
    assert_eq!(schema["title"], "backtest.toml");
    let keys: Vec<&str> = schema["properties"]
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    let mut sorted = keys.clone();
    sorted.sort_unstable();
    assert_eq!(sorted, ["backtest", "budget", "exceptions", "overrides"]);
    assert_eq!(schema["additionalProperties"], false);
}

/// The properties of the schema's `$defs` entry `name`, sorted.
fn properties(schema: &serde_json::Value, name: &str) -> Vec<String> {
    let mut keys: Vec<String> = schema["$defs"][name]["properties"]
        .as_object()
        .unwrap_or_else(|| panic!("{name}: {schema}"))
        .keys()
        .cloned()
        .collect();
    keys.sort();
    keys
}

#[test]
fn the_three_tables_carry_the_same_budget_keys_the_schema_requires_the_right_ones() {
    let schema = configuration_schema("backtest.toml").unwrap();
    let mut budget_keys: Vec<String> = BUDGET_KEYS.map(str::to_owned).to_vec();
    budget_keys.sort();
    assert_eq!(properties(&schema, "BudgetTable"), budget_keys);

    let mut override_keys = budget_keys.clone();
    override_keys.extend(["conditions", "name"].map(str::to_owned));
    override_keys.sort();
    assert_eq!(properties(&schema, "OverrideEntry"), override_keys);

    let mut exception_keys = budget_keys;
    exception_keys
        .extend(["name", "rule", "tenants", "reason", "owner", "expires"].map(str::to_owned));
    exception_keys.sort();
    assert_eq!(properties(&schema, "ExceptionEntry"), exception_keys);

    assert_eq!(
        properties(&schema, "BacktestTable"),
        [
            "max_exception_days",
            "max_queries_per_rule",
            "timeout",
            "window"
        ]
    );
    assert_eq!(
        properties(&schema, "ConditionsTable"),
        ["flags", "platforms", "severity", "status", "tenants"]
    );
    let required = |name: &str| -> BTreeSet<String> {
        schema["$defs"][name]["required"]
            .as_array()
            .map(|names| {
                names
                    .iter()
                    .map(|name| name.as_str().unwrap().to_owned())
                    .collect()
            })
            .unwrap_or_default()
    };
    assert_eq!(
        required("OverrideEntry"),
        BTreeSet::from(["name".to_owned(), "conditions".to_owned()])
    );
    assert_eq!(
        required("ExceptionEntry"),
        ["name", "rule", "reason", "owner", "expires"]
            .map(str::to_owned)
            .into()
    );
    assert_eq!(required("BudgetTable"), BTreeSet::new());
    // The schema states the bounds the check enforces.
    let table = &schema["$defs"]["BacktestTable"]["properties"];
    assert_eq!(table["window"]["pattern"], "^([1-9]|[1-8][0-9]|90)d$");
    assert_eq!(table["timeout"]["pattern"], "^[1-9][0-9]*[mhd]$");
    assert_eq!(table["max_exception_days"]["minimum"], 1);
    assert_eq!(table["max_exception_days"]["maximum"], 365);
    assert_eq!(table["max_queries_per_rule"]["minimum"], 1);
}

#[test]
fn the_window_pattern_agrees_with_the_check_on_every_whole_day_count() {
    let schema = configuration_schema("backtest.toml").unwrap();
    let pattern = schema["$defs"]["BacktestTable"]["properties"]["window"]["pattern"]
        .as_str()
        .unwrap();
    let regex = regex::Regex::new(pattern).unwrap();
    for days in 0..=120 {
        let text = format!("{days}d");
        let by_pattern = regex.is_match(&text);
        let by_check = backtest_value("window", &format!("\"{text}\"")).is_ok();
        assert_eq!(by_pattern, by_check, "{text}");
        assert_eq!(by_check, (1..=90).contains(&days), "{text}");
    }
}

// --- review: every fault at once, messages, finite limits, the schema --------------------------

#[test]
fn a_layers_date_findings_are_reported_beside_its_other_faults() {
    // `breach = "fail"` drops the layer from the fold; its exception that
    // expires too far ahead is still reported, as the reference does.
    let read = read(&[&exception_expiring(
        "2028-01-01",
        "[budget]\nbreach = \"fail\"\n",
    )]);
    assert_eq!(
        found(&read),
        [
            (
                "backtest_invalid_value",
                Severity::Error,
                1,
                path(&["budget", "breach"])
            ),
            (
                "backtest_exception_too_long",
                Severity::Error,
                1,
                path(&["exceptions", "0", "expires"])
            ),
        ]
    );
    assert_eq!(read.config, None);
    // An expired exception beside a fault warns too.
    let expired = self::read(&[&exception_expiring(
        "2026-12-12",
        "[budget]\nbreach = \"fail\"\n",
    )]);
    assert_eq!(
        codes_of(&expired),
        ["backtest_invalid_value", "backtest_exception_expired"]
    );
    assert_eq!(expired.issues[1].severity, Severity::Warning);
}

#[test]
fn a_faulty_layers_max_exception_days_still_bounds_a_later_layers_exceptions() {
    // Layer 1 sets 30 days and has a fault; layer 2's exception, 31 days
    // out, is too long under 30 and not under the bundled 90.
    let layers = [
        "[backtest]\nmax_exception_days = 30\n[budget]\nbreach = \"fail\"\n",
        &exception_expiring("2027-01-13", ""),
    ];
    let read = read(&layers);
    assert_eq!(
        found(&read),
        [
            (
                "backtest_invalid_value",
                Severity::Error,
                1,
                path(&["budget", "breach"])
            ),
            (
                "backtest_exception_too_long",
                Severity::Error,
                2,
                path(&["exceptions", "0", "expires"])
            ),
        ]
    );
    // A bound that is itself invalid is ignored: the bundled 90 stands, and
    // the bad value is the model's finding.
    let ignored = self::read(&[
        "[backtest]\nmax_exception_days = 0\n",
        &exception_expiring("2027-03-13", ""),
    ]);
    assert_eq!(found(&ignored).len(), 1);
    assert_eq!(ignored.issues[0].code, "backtest_invalid_value");
    // A skipped layer's own bound does not leak: a later layer's value wins.
    let later = self::read(&[
        "[backtest]\nmax_exception_days = 30\n[budget]\nbreach = \"fail\"\n",
        "[backtest]\nmax_exception_days = 120\n",
        &exception_expiring("2027-04-12", ""),
    ]);
    assert_eq!(codes_of(&later), ["backtest_invalid_value"]);
}

#[test]
fn a_replaced_exceptions_dates_are_not_reported_only_the_one_that_stands() {
    // Layer 1's DET expired; layer 2 replaces it with one that has not.
    let expired = exception_expiring("2026-12-01", "");
    let renewed = exception_expiring("2027-02-01", "");
    assert_eq!(read(&[&expired, &renewed]).issues, []);
    // The other way round, the earlier one stands as the replacement and the
    // expired later one is the one reported, in its own layer.
    let swapped = read(&[&renewed, &expired]);
    assert_eq!(
        found(&swapped),
        [(
            "backtest_exception_expired",
            Severity::Warning,
            2,
            path(&["exceptions", "0", "expires"])
        )]
    );
    // A different name is not a replacement: both are reported.
    let other = expired.replace("name = \"E\"", "name = \"F\"");
    let both = read(&[&expired, &other]);
    assert_eq!(codes_of(&both), ["backtest_exception_expired"; 2]);
}

#[test]
fn every_fault_of_a_file_includes_the_date_codes() {
    let read = read(&[concat!(
        "[budget]\nbreach = \"fail\"\nalerts = 1\n",
        "[[overrides]]\nname = \"a\"\nconditions = {}\n",
        "[[exceptions]]\nname = \"E\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\n",
        "reason = \"r\"\nexpires = 2028-01-01\n",
        "[[exceptions]]\nname = \"F\"\nrule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"\n",
        "breach = \"off\"\nreason = \"r\"\nowner = \"o\"\nexpires = 2026-01-01\n",
    )]);
    let codes: BTreeSet<&str> = codes_of(&read).into_iter().collect();
    assert_eq!(
        codes,
        BTreeSet::from([
            "backtest_invalid_value",
            "backtest_unknown_key",
            "backtest_empty_conditions",
            "backtest_exception_incomplete",
            "backtest_exception_too_long",
            "backtest_exception_expired",
        ])
    );
}

/// The message of the only finding of `text`.
fn only_message(text: &str) -> String {
    let read = read(&[text]);
    assert_eq!(read.issues.len(), 1, "{:?}", read.issues);
    read.issues[0].message.clone()
}

#[test]
fn a_model_error_names_the_key_and_shows_the_value() {
    assert_eq!(
        only_message("[budget]\nbreach = \"fail\"\n"),
        "[budget] breach = \"fail\": expected one of \"error\", \"warning\", \"info\" or \"off\"."
    );
    assert_eq!(
        only_message("[backtest]\nmax_queries_per_rule = 0\n"),
        "[backtest] max_queries_per_rule = 0: must be a whole number from 1 to 4294967295."
    );
    assert_eq!(
        only_message("[backtest]\nmax_exception_days = 0\n"),
        "[backtest] max_exception_days = 0: must be a whole number from 1 to 365."
    );
    assert_eq!(
        only_message("[backtest]\nwindow = \"91d\"\n"),
        "[backtest] window = \"91d\": expected whole days from \"1d\" to \"90d\"."
    );
    assert_eq!(
        only_message("[budget]\ndaily_peak = 2.5\n"),
        "[budget] daily_peak = 2.5: expected an integer."
    );
    for (written, shown) in [
        ("inf", "inf"),
        ("+inf", "inf"),
        ("-inf", "-inf"),
        ("nan", "nan"),
    ] {
        assert_eq!(
            only_message(&format!("[budget]\ndaily_mean = {written}\n")),
            format!("[budget] daily_mean = {shown}: must be a finite number from 0.")
        );
    }
    assert_eq!(
        only_message("[budget]\ngrandfather = \"true\"\n"),
        "[budget] grandfather = \"true\": expected a boolean."
    );
    assert_eq!(
        only_message("[budget]\nalerts_per_day = 5\n"),
        "[budget]: unknown key \"alerts_per_day\"."
    );
    assert_eq!(
        only_message(
            "[[overrides]]\nname = \"a\"\nconditions = { severity = [1] }\nbreach = \"off\"\n"
        ),
        "[[overrides]] #1 conditions.severity[0] = 1: expected a string."
    );
    assert_eq!(
        only_message("[[overrides]]\nconditions = { severity = [\"High\"] }\nbreach = \"off\"\n"),
        "[[overrides]] #1: missing name."
    );
    // Two keys of one table never read alike.
    assert_ne!(
        only_message("[backtest]\nmax_queries_per_rule = 0\n"),
        only_message("[backtest]\nmax_exception_days = 0\n")
    );
    // A long value is cut.
    let long = "x".repeat(100);
    let message = only_message(&format!("[budget]\nbreach = \"{long}\"\n"));
    assert!(
        message.starts_with("[budget] breach = \"xxxxxxxx"),
        "{message}"
    );
    assert!(message.contains("...: expected one of"), "{message}");
    assert!(message.len() < 140, "{message}");
    // Sixty characters are shown whole, quotes included; sixty-one are cut
    // to fifty-seven and `...`.
    let at_most = format!("\"{}\"", "y".repeat(58));
    assert_eq!(
        only_message(&format!("[budget]\nbreach = {at_most}\n")),
        format!(
            "[budget] breach = {at_most}: expected one of \"error\", \"warning\", \"info\" or \"off\"."
        )
    );
    let over = format!("\"{}\"", "y".repeat(59));
    assert_eq!(
        only_message(&format!("[budget]\nbreach = {over}\n")),
        format!(
            "[budget] breach = \"{}...: expected one of \"error\", \"warning\", \"info\" or \"off\".",
            "y".repeat(56)
        )
    );
    // A finite float is shown as the file writes it, not as Rust prints it.
    assert_eq!(
        only_message("[budget]\ndaily_mean = -1.0\n"),
        "[budget] daily_mean = -1.0: must be a finite number from 0."
    );
}

#[test]
fn the_schema_says_a_condition_and_a_budget_key_are_needed() {
    let schema = configuration_schema("backtest.toml").unwrap();
    assert_eq!(schema["$defs"]["ConditionsTable"]["minProperties"], 1);
    for entry in ["OverrideEntry", "ExceptionEntry"] {
        let any_of: Vec<String> = schema["$defs"][entry]["anyOf"]
            .as_array()
            .unwrap_or_else(|| panic!("{entry}: {schema}"))
            .iter()
            .map(|branch| branch["required"][0].as_str().unwrap().to_owned())
            .collect();
        assert_eq!(any_of, BUDGET_KEYS, "{entry}");
    }
    assert!(schema["$defs"]["BudgetTable"].get("anyOf").is_none());
}

// --- the value types' schemas ----------------------------------------------------------------

#[test]
fn the_value_types_name_their_schemas_and_inline_them() {
    use opentide_schema::configuration::backtest::{
        ConditionList, ExpiryDate, NonBlank, NonNegativeNumber, RuleUuid, Window,
    };
    use schemars::JsonSchema;

    assert_eq!(Level::schema_name(), "BacktestLevel");
    assert!(Level::inline_schema());
    assert_eq!(Window::schema_name(), "BacktestWindow");
    assert!(Window::inline_schema());
    assert_eq!(Timeout::schema_name(), "BacktestTimeout");
    assert!(Timeout::inline_schema());
    assert_eq!(NonNegativeNumber::schema_name(), "NonNegativeNumber");
    assert!(NonNegativeNumber::inline_schema());
    assert_eq!(RuleUuid::schema_name(), "RuleUuid");
    assert!(RuleUuid::inline_schema());
    assert_eq!(NonBlank::schema_name(), "NonBlankString");
    assert!(NonBlank::inline_schema());
    assert_eq!(ExpiryDate::schema_name(), "BacktestDate");
    assert!(ExpiryDate::inline_schema());
    assert_eq!(ConditionList::schema_name(), "BacktestConditionList");
    assert!(ConditionList::inline_schema());
    // One name per range: two ranges never share a definition.
    assert_eq!(MaxQueries::schema_name(), "BacktestInteger_1_4294967295");
    assert!(MaxQueries::inline_schema());
    assert_eq!(ExceptionDays::schema_name(), "BacktestInteger_1_365");
    assert!(ExceptionDays::inline_schema());
}

#[test]
fn the_value_types_schemas_are_inlined_where_they_are_used() {
    let schema = configuration_schema("backtest.toml").unwrap();
    let exception = &schema["$defs"]["ExceptionEntry"]["properties"];
    assert_eq!(exception["expires"]["type"], "string");
    assert_eq!(exception["expires"]["format"], "date");
    for key in ["name", "reason", "owner"] {
        assert_eq!(exception[key]["type"], "string", "{key}");
        assert_eq!(exception[key]["pattern"], "\\S", "{key}");
    }
    let conditions = &schema["$defs"]["ConditionsTable"]["properties"];
    for key in ["platforms", "tenants", "severity", "status", "flags"] {
        assert_eq!(conditions[key]["type"], json!(["array", "null"]), "{key}");
        assert_eq!(conditions[key]["items"]["type"], "string", "{key}");
        assert_eq!(conditions[key]["minItems"], 1, "{key}");
    }
    // Inlined: no definition of their own.
    for name in ["NonBlankString", "BacktestDate", "BacktestConditionList"] {
        assert!(schema["$defs"].get(name).is_none(), "{name}");
    }
    // A level is one of its four names, wherever a table sets one; a limit is
    // a number from 0; an exception's rule is a lower-case UUID.
    for table in ["BudgetTable", "OverrideEntry", "ExceptionEntry"] {
        let properties = &schema["$defs"][table]["properties"];
        for key in ["breach", "unmeasured", "estimated_breach"] {
            assert_eq!(
                properties[key]["enum"],
                json!(["off", "info", "warning", "error", null]),
                "{table}.{key}"
            );
            assert_eq!(
                properties[key]["type"],
                json!(["string", "null"]),
                "{table}.{key}"
            );
        }
        for key in ["daily_mean", "max_increase"] {
            assert_eq!(
                properties[key]["type"],
                json!(["number", "null"]),
                "{table}.{key}"
            );
            assert_eq!(properties[key]["minimum"], 0, "{table}.{key}");
        }
    }
    assert_eq!(
        exception["rule"]["pattern"],
        "^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$"
    );
    for name in ["BacktestLevel", "NonNegativeNumber", "RuleUuid"] {
        assert!(schema["$defs"].get(name).is_none(), "{name}");
    }
}

#[test]
fn a_layer_with_no_fault_is_folded_in_and_one_with_a_fault_is_not() {
    let config = config(&["[backtest]\nmax_queries_per_rule = 7\n"]);
    assert_eq!(config.backtest.max_queries_per_rule, 7);
    let read = read(&[
        "[backtest]\nmax_queries_per_rule = 7\n",
        "[budget]\nunknown_key = 1\n",
    ]);
    assert_eq!(read.config, None);
    assert_eq!(codes_of(&read), ["backtest_unknown_key"]);
}
