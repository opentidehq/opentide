//! A Splunk `Real Time` search, from its block to its count (`specs/backtest.md`,
//! Schedules and runs: "streaming: no runs; each matching event is a candidate
//! alert at its own time"; epic #3632). It was extracted with a per-result unit
//! and no runs, which the simulator walks as nothing: 0 alerts, `within`, for a
//! rule that raises one alert per matching event.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::extract::extract;
use opentide_compile::backtest::simulate::simulate;
use opentide_compile::backtest::{Observation, Window};
use opentide_schema::platforms::PlatformId;

const UUID: &str = "11111111-2222-4333-8444-555555555555";

fn at(text: &str) -> Timestamp {
    text.parse().unwrap()
}

/// The count `block` (a Splunk block as JSON) raises for rows at `times`, over
/// 2026-12-01 to 2026-12-03, by day.
fn count(block: &str, times: &[&str], groups: &[&str]) -> Vec<u32> {
    let extracted = extract(
        PlatformId::Splunk,
        UUID,
        &Json::parse(block).unwrap(),
        &Json::parse("{}").unwrap(),
    )
    .unwrap();
    assert!(extracted.schedule.is_streaming());
    let rows: Vec<Observation> = times
        .iter()
        .enumerate()
        .map(|(i, time)| {
            let row = Observation::new(at(time));
            match groups.get(i) {
                Some(group) => row.with_group([*group]),
                None => row,
            }
        })
        .collect();
    let window = Window::new(at("2026-12-01T00:00:00Z"), at("2026-12-03T00:00:00Z")).unwrap();
    // A streaming rule has no runs.
    simulate(&extracted.model, &[], &rows, &window)
        .unwrap()
        .daily
        .as_slice()
        .to_vec()
}

const TIMES: [&str; 5] = [
    "2026-11-30T23:59:59Z", // before the window
    "2026-12-01T00:00:00Z", // the window's first second
    "2026-12-01T23:59:59Z",
    "2026-12-02T12:00:00Z",
    "2026-12-03T00:00:00Z", // the window's end, exclusive
];

#[test]
fn a_real_time_search_raises_one_alert_per_matching_event_on_the_day_of_the_event() {
    let block = r#"{"status":"RELEASE","query":"index=main","scheduling":{"type":"Real Time"}}"#;
    assert_eq!(count(block, &TIMES, &[]), [2, 1]);
}

#[test]
fn a_real_time_search_with_trigger_type_once_still_counts_its_events() {
    let block = r#"{"status":"RELEASE","query":"index=main","scheduling":{"type":"Real Time"},"trigger":{"type":"once"}}"#;
    assert_eq!(count(block, &TIMES, &[]), [2, 1]);
}

#[test]
fn a_real_time_search_is_throttled_per_group() {
    let block = r#"{"status":"RELEASE","query":"index=main","scheduling":{"type":"Real Time"},
        "trigger":{"throttling":{"fields":["host"],"duration":"1d"}}}"#;
    // Group a: 12-01 00:00:00 raises, 12-01 23:59:59 is inside its day; group b
    // raises on its own; a again at 12-02 12:00 is past the window's end (24 h
    // after 12-01 00:00:00 is 12-02 00:00:00).
    let got = count(block, &TIMES[1..4], &["a", "a", "a"]);
    assert_eq!(got, [1, 1]);
    let two = count(block, &TIMES[1..4], &["a", "b", "b"]);
    assert_eq!(two, [2, 0]);
}
