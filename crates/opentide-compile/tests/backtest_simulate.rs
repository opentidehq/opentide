//! The simulator's semantics fixtures (`specs/backtest.md`, Platforms; RFC 0023
//! section 10.2 and Appendix A).
//!
//! `tests/fixtures/backtest/simulate/*.json`, one file per alert-model
//! behaviour, laid out so the specifications repository can copy them (see its
//! `README.md`). Every file runs: a file with no case, or without a header
//! naming its vendor source, fails.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};
use std::time::Duration;

use opentide_compile::backtest::simulate::simulate;
use opentide_compile::backtest::{AlertModel, Observation, Run, Window};
use serde_json::Value;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/backtest/simulate")
}

/// `5m`, `1h`, `1d`, `30s`, `0s`.
fn duration(text: &str) -> Duration {
    let (number, unit) = text.split_at(text.len() - 1);
    let n: u64 = number.parse().unwrap();
    Duration::from_secs(
        n * match unit {
            "s" => 1,
            "m" => 60,
            "h" => 3600,
            "d" => 86_400,
            other => panic!("unit {other:?}"),
        },
    )
}

fn ts(value: &Value) -> jiff::Timestamp {
    value.as_str().unwrap().parse().unwrap()
}

/// The fixture's model: the lossless form of `AlertModel`, with durations as
/// text and the units, comparators and caps as the report spells them.
fn model(value: &Value) -> AlertModel {
    let mut value = value.clone();
    fn secs(value: &mut Value) {
        let text = value.as_str().unwrap().to_owned();
        let d = duration(&text);
        *value = serde_json::json!({"secs": d.as_secs(), "nanos": 0});
    }
    let object = value.as_object_mut().unwrap();
    for (key, default) in [
        ("group_by", serde_json::json!([])),
        ("trigger", Value::Null),
        ("cap", Value::Null),
        ("suppression", Value::Null),
        ("guardrail", Value::Null),
        ("correlation", Value::Null),
    ] {
        object.entry(key).or_insert(default);
    }
    let dedup = match object.get("dedup") {
        None => Value::from("None"),
        Some(Value::String(name)) if name == "none" => Value::from("None"),
        Some(Value::String(name)) if name == "by_document" => Value::from("ByDocument"),
        Some(Value::Object(open)) if open.contains_key("open_signal") => {
            let open = &open["open_signal"];
            let secs = |key: &str| {
                let d = duration(open[key].as_str().unwrap());
                serde_json::json!({"secs": d.as_secs(), "nanos": 0})
            };
            serde_json::json!({"OpenSignal": {
                "keep_alive": secs("keep_alive"),
                "max_duration": secs("max_duration"),
            }})
        }
        Some(other) => panic!("dedup {other:?}"),
    };
    object.insert("dedup".into(), dedup);
    if let Some(correlation) = object.get_mut("correlation").filter(|v| !v.is_null()) {
        secs(correlation.get_mut("within").unwrap());
    }
    if let Some(suppression) = value.get_mut("suppression").filter(|v| !v.is_null()) {
        secs(suppression.get_mut("duration").unwrap());
    }
    if let Some(guardrail) = value.get_mut("guardrail").filter(|v| !v.is_null()) {
        secs(guardrail.get_mut("per").unwrap());
    }
    serde_json::from_value(value).unwrap()
}

fn runs(value: &Value, read: &Value) -> Vec<Run> {
    let lookback = duration(read["lookback"].as_str().unwrap());
    let delay = duration(read["delay"].as_str().unwrap());
    let times: Vec<jiff::Timestamp> = match value {
        Value::Array(list) => list.iter().map(ts).collect(),
        object => {
            let first = ts(&object["first"]);
            let every = duration(object["every"].as_str().unwrap());
            (0..object["count"].as_u64().unwrap())
                .map(|k| first + every * u32::try_from(k).unwrap())
                .collect()
        }
    };
    times
        .into_iter()
        .map(|t| Run::at(t, lookback, delay))
        .collect()
}

fn observations(value: &Value) -> Vec<Observation> {
    let mut rows = Vec::new();
    for entry in value.as_array().unwrap() {
        let mut row = Observation::new(ts(&entry["at"]));
        if let Some(group) = entry.get("group") {
            row = row.with_group(
                group
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|v| v.as_str().unwrap()),
            );
        }
        if let Some(id) = entry.get("id") {
            row = row.with_id(id.as_str().unwrap());
        }
        if let Some(label) = entry.get("label") {
            row = row.with_label(label.as_str().unwrap());
        }
        let count = entry.get("count").map_or(1, |n| n.as_u64().unwrap());
        rows.extend((0..count).map(|_| row.clone()));
    }
    rows
}

/// Runs every case of a fixture; the first difference is the error.
fn check(name: &str, fixture: &Value) -> Result<usize, String> {
    let window = Window {
        from: ts(&fixture["window"]["from"]),
        to: ts(&fixture["window"]["to"]),
    };
    let model = model(&fixture["model"]);
    let cases = fixture["cases"].as_array().unwrap();
    for case in cases {
        let label = format!("{name}: {}", case["name"].as_str().unwrap());
        let simulated = simulate(
            &model,
            &runs(&case["runs"], &fixture["read"]),
            &observations(&case["observations"]),
            &window,
        )
        .map_err(|error| format!("{label}: {error}"))?;
        let expected = &case["expected"];
        let daily: Vec<u64> = expected["daily"]
            .as_array()
            .unwrap()
            .iter()
            .map(|n| n.as_u64().unwrap())
            .collect();
        let got: Vec<u64> = simulated
            .daily
            .as_slice()
            .iter()
            .map(|n| u64::from(*n))
            .collect();
        if got != daily {
            return Err(format!("{label}: daily {got:?}, expected {daily:?}"));
        }
        let deactivate = expected
            .get("would_deactivate")
            .is_some_and(|v| v.as_bool().unwrap());
        if simulated.would_deactivate != deactivate {
            return Err(format!(
                "{label}: would_deactivate {}, expected {deactivate}",
                simulated.would_deactivate
            ));
        }
    }
    Ok(cases.len())
}

/// Every `.json` under `dir`, one level of vendor folders deep.
fn json_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            json_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "json") {
            out.push(path);
        }
    }
}

fn files() -> Vec<(String, Value)> {
    let mut names = Vec::new();
    json_files(&root(), &mut names);
    names.sort();
    names
        .into_iter()
        .map(|path| {
            let name = path
                .strip_prefix(root())
                .unwrap()
                .with_extension("")
                .to_string_lossy()
                .into_owned();
            let text = std::fs::read_to_string(&path).unwrap();
            (name, serde_json::from_str(&text).unwrap())
        })
        .collect()
}

#[test]
fn every_fixture_holds() {
    let files = files();
    assert_eq!(files.len(), 26, "a fixture was added or lost: update this");
    let mut cases = 0;
    for (name, fixture) in &files {
        cases += check(name, fixture).unwrap_or_else(|error| panic!("{error}"));
    }
    assert_eq!(cases, 82);
}

#[test]
fn every_fixture_names_its_vendor_source() {
    for (name, fixture) in files() {
        let source = fixture["source"].as_str().unwrap_or_default();
        assert!(source.len() > 40, "{name}: no source in its header");
        assert!(
            source.contains("RFC 0023"),
            "{name}: the header names the RFC's appendix"
        );
        assert!(
            fixture["behaviour"].as_str().is_some(),
            "{name}: no behaviour"
        );
        assert!(fixture["verified"].is_boolean(), "{name}: verified or not");
        assert!(
            !fixture["cases"].as_array().unwrap().is_empty(),
            "{name}: no case"
        );
    }
}

#[test]
fn a_fixture_that_disagrees_is_reported() {
    let (name, mut fixture) = files().into_iter().next().unwrap();
    assert!(check(&name, &fixture).is_ok());
    fixture["cases"][0]["expected"]["daily"][0] = Value::from(7_777);
    let error = check(&name, &fixture).unwrap_err();
    assert!(error.contains("expected [7777"), "{error}");
}

#[test]
fn a_wrong_would_deactivate_is_reported() {
    let (name, mut fixture) = files()
        .into_iter()
        .find(|(name, _)| name == "secops_guardrail")
        .unwrap();
    fixture["cases"][0]["expected"]["would_deactivate"] = Value::Bool(true);
    let error = check(&name, &fixture).unwrap_err();
    assert!(
        error.contains("would_deactivate false, expected true"),
        "{error}"
    );
}
