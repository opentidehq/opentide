//! A Splunk block with no `trigger.type`, from its block to its count
//! (`specs/backtest.md` 1.10): a deploy leaves `alert.digest_mode` at Splunk's
//! default of 1, so the search raises one notable per run that returns a
//! result, not one per result.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::extract::extract;
use opentide_compile::backtest::simulate::simulate;
use opentide_compile::backtest::{Observation, Run, Window};
use opentide_schema::platforms::PlatformId;

const UUID: &str = "11111111-2222-4333-8444-555555555555";

fn at(text: &str) -> Timestamp {
    text.parse().unwrap()
}

/// Alerts by day for hourly runs at 01:00 and 02:00 of 2026-12-01, over a window
/// of that day, with `rows` read by the 01:00 run and none by the 02:00 run.
fn count(trigger: &str, rows: usize) -> Vec<u32> {
    let block = format!(
        r#"{{"status":"RELEASE","query":"index=main","scheduling":{{"schedule":{{"cron":"0 * * * *"}},"timerange":{{"lookback":"1h"}}}},"trigger":{trigger}}}"#
    );
    let extracted = extract(
        PlatformId::Splunk,
        UUID,
        &Json::parse(&block).unwrap(),
        &Json::parse("{}").unwrap(),
    )
    .unwrap();
    let hour = Duration::from_hours(1);
    let run = |t: &str| {
        let t = at(t);
        Run {
            t,
            read_from: t.checked_sub(hour).unwrap(),
            read_to: t,
        }
    };
    let runs = [run("2026-12-01T01:00:00Z"), run("2026-12-01T02:00:00Z")];
    let observations: Vec<Observation> = (0..rows)
        .map(|i| {
            Observation::new(
                at("2026-12-01T00:10:00Z")
                    .checked_add(Duration::from_secs(i as u64))
                    .unwrap(),
            )
        })
        .collect();
    let window = Window::new(at("2026-12-01T00:00:00Z"), at("2026-12-02T00:00:00Z")).unwrap();
    simulate(&extracted.model, &runs, &observations, &window)
        .unwrap()
        .daily
        .as_slice()
        .to_vec()
}

#[test]
fn an_unset_type_raises_one_notable_for_a_run_with_three_results() {
    assert_eq!(count("{}", 3), [1]);
}

#[test]
fn an_unset_type_raises_nothing_for_a_run_with_no_result() {
    assert_eq!(count("{}", 0), [0]);
}

#[test]
fn a_type_of_once_and_an_unset_one_count_alike_and_another_type_counts_each_result() {
    assert_eq!(count(r#"{"type":"once"}"#, 3), count("{}", 3));
    assert_eq!(count(r#"{"type":"for_each"}"#, 3), [3]);
}
