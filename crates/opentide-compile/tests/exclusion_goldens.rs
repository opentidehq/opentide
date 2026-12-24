//! The compiled goldens of the exclusions spec (opentidehq/specifications,
//! `fixtures/exclusions/compiled/`, copied to `tests/fixtures/exclusions/`):
//! each case compiles to its text exactly, or is refused with its code. The
//! files are the spec's: change them by copying again, not by editing.

#![expect(
    clippy::unwrap_used,
    reason = "a golden file that does not read fails the test"
)]

use opentide_compile::exclusions::compile_written;
use opentide_compile::json::Json;
use opentide_schema::platforms::PlatformId;

const SENTINEL: &str = include_str!("fixtures/exclusions/sentinel.yaml");
const DEFENDER: &str = include_str!("fixtures/exclusions/microsoft_defender.yaml");
const SPLUNK: &str = include_str!("fixtures/exclusions/splunk.yaml");

fn text<'a>(value: &'a serde_json::Value, key: &str) -> Option<&'a str> {
    value.get(key).and_then(serde_json::Value::as_str)
}

/// The cases that differ from their golden, of `cases` in all.
fn mismatches(file: &str, platform: PlatformId, cases: usize) -> Vec<String> {
    let document = opentide_schema::node::load(file).unwrap();
    let goldens = serde_json::to_value(Json::from_node(document.root_node().unwrap())).unwrap();
    assert_eq!(text(&goldens, "platform"), Some(platform.as_str()));
    let base = text(&goldens, "base").unwrap();
    let written = goldens["cases"].as_array().unwrap();
    assert_eq!(written.len(), cases, "{}", platform.as_str());
    let date = jiff::civil::date(2026, 12, 23);
    written
        .iter()
        .filter_map(|case| {
            let mut entries = case["exclusions"].clone();
            // A golden entry holds what compiles: every entry also has these.
            for entry in entries.as_array_mut().unwrap() {
                entry["reason"] = "r".into();
                entry["owner"] = "o".into();
            }
            let entries = Json::from(&entries);
            let found = compile_written(base, Some(&entries), platform, "contoso", date);
            let expected = match (text(case, "compiled"), text(case, "refused")) {
                (Some(compiled), None) => Ok(compiled.to_owned()),
                (None, Some(code)) => Err(vec![code.to_owned()]),
                _ => panic!("a case has `compiled` or `refused`: {case}"),
            };
            let found = found.map_err(|findings| {
                findings
                    .iter()
                    .map(|finding| finding.code.to_owned())
                    .collect::<Vec<_>>()
            });
            (found != expected).then(|| {
                format!(
                    "{}/{}:\n  expected {expected:?}\n  found    {found:?}",
                    platform.as_str(),
                    case["name"]
                )
            })
        })
        .collect()
}

#[test]
fn sentinel_goldens() {
    let found = mismatches(SENTINEL, PlatformId::Sentinel, 20);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn microsoft_defender_goldens() {
    let found = mismatches(DEFENDER, PlatformId::MicrosoftDefender, 5);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn splunk_goldens() {
    let found = mismatches(SPLUNK, PlatformId::Splunk, 16);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// Each compiled search passes the SPL check (#4459).
#[test]
fn every_compiled_splunk_golden_passes_the_spl_check() {
    let document = opentide_schema::node::load(SPLUNK).unwrap();
    let goldens = Json::from_node(document.root_node().unwrap());
    let Some(Json::Array(cases)) = goldens.get("cases") else {
        panic!("cases")
    };
    for compiled in cases
        .iter()
        .filter_map(|case| case.get("compiled")?.as_str())
    {
        let errors: Vec<String> = opentide_spl::analyze(compiled)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == opentide_core::Severity::Error)
            .map(|d| d.message)
            .collect();
        assert!(errors.is_empty(), "{compiled}: {errors:?}");
    }
}
