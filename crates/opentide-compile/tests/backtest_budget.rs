//! Which budget applies (`specs/backtest.md`, Which budget applies), and the
//! catalogue checks of `backtest.toml` (Validation), against the
//! specifications repository's fixtures (`tests/fixtures/backtest/`, copied
//! verbatim: a new file there is a new case).
//!
//! Every file of `resolution/` is run: its configuration (inline under
//! `[config]`, or the file `config_file` names), the day it pins, and each
//! case's rule, tenant, expected budget and the source of every key. The
//! rules and tenants are `catalogue.toml`'s.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a fixture that does not parse fails the test"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use jiff::civil::{Date, date};
use opentide_compile::backtest::budget::resolve;
use opentide_compile::backtest::catalogue::{Catalogue, check};
use opentide_compile::backtest::{Key, Level, ResolvedBudget, RuleFacts};
use opentide_schema::configuration::backtest::{BacktestConfig, read_layers};
use opentide_schema::configuration::{bundled, toml as config_toml};
use proptest::prelude::*;

const TODAY: Date = date(2026, 12, 13);

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/backtest")
}

fn catalogue_text() -> String {
    std::fs::read_to_string(fixtures().join("catalogue.toml")).unwrap()
}

fn catalogue() -> Catalogue {
    Catalogue::from_toml(&catalogue_text()).unwrap()
}

/// `text` read as the layer after the bundled default, on `today`.
fn read_on(text: &str, today: Date) -> opentide_schema::configuration::backtest::Read {
    let bundled = config_toml::parse(bundled::text("backtest.toml").unwrap()).unwrap();
    let file = config_toml::parse(text).unwrap();
    read_layers(&[bundled.node(), file.node()], today)
}

fn config_on(text: &str, today: Date) -> BacktestConfig {
    let read = read_on(text, today);
    assert!(!read.failed(), "{text}\n{:?}", read.issues);
    read.config.unwrap()
}

/// A resolution fixture: its configuration, the day it pins and its cases.
struct Resolution {
    config: BacktestConfig,
    today: Date,
    cases: Vec<toml::Table>,
}

fn resolution_files() -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(fixtures().join("resolution"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.file_name()
                .is_some_and(|name| name != "catalogue.toml")
        })
        .collect();
    files.sort();
    files
}

fn load(path: &Path) -> Resolution {
    let table: toml::Table = std::fs::read_to_string(path).unwrap().parse().unwrap();
    let today = table.get("today").map_or(TODAY, |value| {
        value.as_datetime().unwrap().to_string().parse().unwrap()
    });
    let text = match table.get("config_file") {
        Some(file) => {
            std::fs::read_to_string(path.parent().unwrap().join(file.as_str().unwrap())).unwrap()
        }
        None => toml::to_string(table.get("config").unwrap()).unwrap(),
    };
    let cases = table
        .get("case")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|case| case.as_table().unwrap().clone())
        .collect();
    Resolution {
        config: config_on(&text, today),
        today,
        cases,
    }
}

fn facts_of(catalogue: &Catalogue, uuid: &str, platform: &str, tenant: &str) -> RuleFacts {
    let rule = catalogue
        .rules
        .iter()
        .find(|rule| rule.facts.uuid == uuid)
        .unwrap();
    assert_eq!(rule.facts.platform.as_str(), platform);
    assert!(rule.tenants.iter().any(|name| name == tenant), "{tenant}");
    RuleFacts {
        tenant: tenant.to_owned(),
        ..rule.facts.clone()
    }
}

fn number(value: &toml::Value) -> f64 {
    value
        .as_float()
        .or_else(|| {
            value
                .as_integer()
                .map(|int| f64::from(i32::try_from(int).unwrap()))
        })
        .unwrap()
}

fn level(text: &str) -> Level {
    Level::parse(text).unwrap()
}

/// The level of an over-budget result of `fidelity`: `estimated_breach` for an
/// estimate, `breach` otherwise.
fn level_if_over(budget: &ResolvedBudget, fidelity: Option<&str>) -> Level {
    if fidelity == Some("estimated") {
        budget.estimated_breach
    } else {
        budget.breach
    }
}

#[test]
fn every_resolution_fixture_case_resolves_as_it_expects() {
    let catalogue = catalogue();
    let files = resolution_files();
    assert!(files.len() >= 10, "{files:?}");
    let mut cases = 0;
    let mut kinds = BTreeSet::new();
    for path in &files {
        let fixture = load(path);
        for case in &fixture.cases {
            cases += 1;
            let name = format!(
                "{}: {}",
                path.file_name().unwrap().to_string_lossy(),
                case["name"].as_str().unwrap()
            );
            let text = |key: &str| case[key].as_str().unwrap();
            let facts = facts_of(&catalogue, text("rule"), text("platform"), text("tenant"));
            let budget = resolve(&fixture.config, &facts, fixture.today);
            let expect = case["expect"].as_table().unwrap();
            assert_eq!(budget.daily_mean, number(&expect["daily_mean"]), "{name}");
            assert_eq!(
                budget.daily_peak,
                u64::try_from(expect["daily_peak"].as_integer().unwrap()).unwrap(),
                "{name}"
            );
            assert_eq!(
                budget.max_increase,
                expect.get("max_increase").map(number),
                "{name}"
            );
            assert_eq!(
                budget.breach,
                level(expect["breach"].as_str().unwrap()),
                "{name}"
            );
            assert_eq!(
                budget.unmeasured,
                level(expect["unmeasured"].as_str().unwrap()),
                "{name}"
            );
            assert_eq!(
                budget.estimated_breach,
                level(expect["estimated_breach"].as_str().unwrap()),
                "{name}"
            );
            assert_eq!(
                budget.grandfather,
                expect["grandfather"].as_bool().unwrap(),
                "{name}"
            );
            let from: BTreeMap<String, String> = budget
                .from
                .iter()
                .map(|(key, source)| (key.name().to_owned(), source.text()))
                .collect();
            let expected: BTreeMap<String, String> = expect["from"]
                .as_table()
                .unwrap()
                .iter()
                .map(|(key, source)| (key.clone(), source.as_str().unwrap().to_owned()))
                .collect();
            assert_eq!(from, expected, "{name}");
            kinds.extend(expected.values().map(|source| {
                source
                    .split(' ')
                    .next()
                    .filter(|word| matches!(*word, "override" | "exception"))
                    .unwrap_or(source)
                    .to_owned()
            }));
            let notes: Vec<&str> = budget.notes.iter().map(|note| note.name()).collect();
            let expected_notes: Vec<&str> = expect["notes"]
                .as_array()
                .unwrap()
                .iter()
                .map(|note| note.as_str().unwrap())
                .collect();
            assert_eq!(notes, expected_notes, "{name}");
            assert_eq!(
                level_if_over(&budget, case.get("fidelity").and_then(|f| f.as_str())),
                level(expect["level_if_over"].as_str().unwrap()),
                "{name}"
            );
        }
    }
    assert!(cases >= 30, "{cases} cases");
    assert_eq!(
        kinds,
        ["[budget]", "override", "exception", "as breach"]
            .map(str::to_owned)
            .into()
    );
}

#[test]
fn every_resolution_fixture_is_a_configuration_without_errors() {
    let catalogue = catalogue();
    for path in resolution_files() {
        let fixture = load(&path);
        let checked = check(&fixture.config, &catalogue, fixture.today);
        let errors: Vec<_> = checked
            .findings
            .iter()
            .filter(|found| found.severity == opentide_schema::configuration::Severity::Error)
            .collect();
        assert_eq!(errors, Vec::<&_>::new(), "{}", path.display());
    }
}

// --- the catalogue checks, against the valid, invalid and warning fixtures -------------------

fn fixture_files(kind: &str) -> Vec<(String, String)> {
    let mut files: Vec<_> = std::fs::read_dir(fixtures().join(kind))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .map(|path| {
            (
                format!("{kind}/{}", path.file_name().unwrap().to_string_lossy()),
                std::fs::read_to_string(&path).unwrap(),
            )
        })
        .collect();
    files.sort();
    files
}

/// Every code the file reports: the file's own, then the catalogue's.
fn codes(text: &str) -> BTreeSet<String> {
    let read = read_on(text, TODAY);
    let mut found: BTreeSet<String> = read.issues.iter().map(|i| i.code.to_owned()).collect();
    if let Some(config) = &read.config {
        found.extend(
            check(config, &catalogue(), TODAY)
                .findings
                .into_iter()
                .map(|f| f.code.to_owned()),
        );
    }
    found
}

#[test]
fn every_valid_fixture_has_no_catalogue_finding() {
    let files = fixture_files("valid");
    assert_eq!(files.len(), 6);
    for (name, text) in files {
        assert_eq!(codes(&text), BTreeSet::new(), "{name}");
    }
}

#[test]
fn every_invalid_and_warning_fixture_reports_its_code_and_only_that() {
    let mut walked = 0;
    for (name, text) in fixture_files("invalid")
        .into_iter()
        .chain(fixture_files("warning"))
    {
        walked += 1;
        let expected = text
            .lines()
            .next()
            .and_then(|line| line.strip_prefix("# expect: "))
            .unwrap()
            .trim();
        assert_eq!(
            codes(&text),
            BTreeSet::from([expected.to_owned()]),
            "{name}"
        );
    }
    assert_eq!(walked, 15);
}

// --- order does not matter --------------------------------------------------------------------

#[test]
fn a_result_depends_on_its_arguments_only_never_on_the_order_rules_and_tenants_are_read() {
    let catalogue = catalogue();
    let fixture = load(&fixtures().join("resolution/complete_file.toml"));
    let pairs: Vec<(RuleFacts, Option<ResolvedBudget>)> = catalogue
        .rules
        .iter()
        .flat_map(|rule| {
            rule.tenants.iter().map(|tenant| {
                (
                    RuleFacts {
                        tenant: tenant.clone(),
                        ..rule.facts.clone()
                    },
                    None,
                )
            })
        })
        .collect();
    assert_eq!(pairs.len(), 6);
    let expected: Vec<ResolvedBudget> = pairs
        .iter()
        .map(|(facts, _)| resolve(&fixture.config, facts, fixture.today))
        .collect();
    let mut runner = proptest::test_runner::TestRunner::default();
    runner
        .run(&Just(pairs.clone()).prop_shuffle(), |shuffled| {
            for (facts, _) in &shuffled {
                let at = pairs.iter().position(|(other, _)| other == facts).unwrap();
                prop_assert_eq!(
                    &resolve(&fixture.config, facts, fixture.today),
                    &expected[at]
                );
            }
            Ok(())
        })
        .unwrap();
}

/// RFC 0023 section 4.2's walk: a High-severity Splunk rule on
/// `splunk-soc-emea` gets the tenant's limits because `emea-splunk` comes
/// after `precise-high`; swapped, severity wins.
#[test]
fn swapping_the_two_overrides_of_the_complete_file_makes_severity_win() {
    let catalogue = catalogue();
    let mut fixture = load(&fixtures().join("resolution/complete_file.toml"));
    let facts = facts_of(
        &catalogue,
        "5b8e1c70-3a64-4f0e-9d21-6c4a7e8b2f13",
        "splunk",
        "splunk-soc-emea",
    );
    let before = resolve(&fixture.config, &facts, fixture.today);
    assert_eq!((before.daily_mean, before.daily_peak), (10.0, 40));
    assert_eq!(before.from[&Key::DailyMean].text(), "override emea-splunk");
    let names: Vec<&str> = fixture
        .config
        .overrides
        .iter()
        .map(|o| o.name.as_str())
        .collect();
    assert_eq!(names, ["precise-high", "emea-splunk", "informational"]);
    fixture.config.overrides.swap(0, 1);
    let after = resolve(&fixture.config, &facts, fixture.today);
    assert_eq!((after.daily_mean, after.daily_peak), (2.0, 10));
    assert_eq!(after.from[&Key::DailyMean].text(), "override precise-high");
    assert_eq!(after.from[&Key::DailyPeak].text(), "override precise-high");
}
