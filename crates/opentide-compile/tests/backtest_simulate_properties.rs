//! Properties of the simulator (RFC 0023 section 10.2): a lower threshold never
//! lowers the count; a longer suppression never raises it; for a row-wise query
//! and a stateless model, the folded result equals the run-by-run result;
//! splitting a stateless window at a day boundary sums to the whole.
//!
//! A whole-rule suppression over runs that raise several alerts is not
//! monotone in its duration (a longer window can skip a light run and catch a
//! heavy one), so that property is stated for one alert per run, per group.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::alert_model::{Cap, Comparator, Past, Suppression, Trigger, Unit};
use opentide_compile::backtest::simulate::simulate;
use opentide_compile::backtest::{AlertModel, Observation, Run, Window};
use proptest::prelude::*;

fn ts(text: &str) -> Timestamp {
    text.parse().unwrap()
}

fn window(days: i64) -> Window {
    let from = ts("2026-12-01T00:00:00Z");
    Window::new(
        from,
        from + Duration::from_secs(86_400 * days.unsigned_abs()),
    )
    .unwrap()
}

fn runs(every_min: u64, lookback_min: u64, days: i64) -> Vec<Run> {
    let from = window(days).from;
    let n = 86_400 * days.unsigned_abs() / (every_min * 60);
    (0..n)
        .map(|k| {
            Run::at(
                from + Duration::from_secs(k * every_min * 60),
                Duration::from_mins(lookback_min),
                Duration::ZERO,
            )
        })
        .collect()
}

fn rows(seconds: &[(u32, u8)]) -> Vec<Observation> {
    seconds
        .iter()
        .map(|(s, g)| {
            Observation::new(ts("2026-11-30T23:00:00Z") + Duration::from_secs(u64::from(*s)))
                .with_group([format!("g{g}")])
        })
        .collect()
}

/// Row offsets from an hour before the window to its second day's end (2 days
/// and an hour), with one of three groups.
fn observations() -> impl Strategy<Value = Vec<(u32, u8)>> {
    prop::collection::vec((0u32..176_400, 0u8..3), 0..60)
}

fn count(model: &AlertModel, runs: &[Run], rows: &[Observation], days: i64) -> u64 {
    simulate(model, runs, rows, &window(days))
        .unwrap()
        .daily
        .total()
}

proptest! {
    #[test]
    fn a_lower_threshold_never_lowers_the_count(
        seconds in observations(),
        every in prop::sample::select(vec![5u64, 10, 30]),
        lookback in prop::sample::select(vec![5u64, 15, 60]),
        low in 0u64..6,
        extra in 0u64..6,
        unit in prop::sample::select(vec![Unit::PerRun, Unit::PerResult]),
    ) {
        let model = |threshold| AlertModel {
            trigger: Some(Trigger { comparator: Comparator::Gt, threshold }),
            ..AlertModel::new(unit)
        };
        let (runs, rows) = (runs(every, lookback, 2), rows(&seconds));
        prop_assert!(
            count(&model(low), &runs, &rows, 2) >= count(&model(low + extra), &runs, &rows, 2)
        );
    }

    #[test]
    fn a_longer_suppression_never_raises_the_count(
        seconds in observations(),
        every in prop::sample::select(vec![5u64, 10, 30]),
        short in 1u64..120,
        extra in 0u64..120,
        keyed in any::<bool>(),
    ) {
        let model = |minutes| {
            let group_by = if keyed { vec!["host".to_owned()] } else { Vec::new() };
            AlertModel {
                suppression: Some(Suppression {
                    duration: Duration::from_mins(minutes),
                    group_by,
                }),
                ..AlertModel::new(if keyed { Unit::PerEvent } else { Unit::PerRun })
            }
        };
        let (runs, rows) = (runs(every, 15, 2), rows(&seconds));
        prop_assert!(
            count(&model(short), &runs, &rows, 2) >= count(&model(short + extra), &runs, &rows, 2)
        );
    }

    #[test]
    fn folded_equals_run_by_run_for_a_stateless_model(
        seconds in observations(),
        every in prop::sample::select(vec![5u64, 10, 30]),
        lookback in prop::sample::select(vec![5u64, 15, 60]),
        threshold in 0u64..4,
        cap in 1u32..5,
        unit in prop::sample::select(vec![Unit::PerRun, Unit::PerResult, Unit::PerGroup]),
    ) {
        let model = AlertModel {
            group_by: vec!["host".into()],
            trigger: Some(Trigger { comparator: Comparator::Gt, threshold }),
            cap: Some(Cap { n: cap, past: Past::Summary }),
            ..AlertModel::new(unit)
        };
        let (all_runs, rows) = (runs(every, lookback, 2), rows(&seconds));
        let folded = simulate(&model, &all_runs, &rows, &window(2)).unwrap();
        let mut by_run = vec![0u32; 2];
        let mut alerts = Vec::new();
        for run in &all_runs {
            let inside: Vec<_> = rows
                .iter()
                .filter(|row| run.read_from <= row.at && row.at < run.read_to)
                .cloned()
                .collect();
            let one = simulate(&model, std::slice::from_ref(run), &inside, &window(2)).unwrap();
            for (day, n) in one.daily.as_slice().iter().enumerate() {
                by_run[day] += n;
            }
            alerts.extend(one.alerts);
        }
        prop_assert_eq!(folded.daily.as_slice(), by_run.as_slice());
        prop_assert_eq!(folded.alerts, alerts);
    }

    #[test]
    fn splitting_a_stateless_window_at_midnight_sums_to_the_whole(
        seconds in observations(),
        every in prop::sample::select(vec![5u64, 10, 30]),
        lookback in prop::sample::select(vec![5u64, 15, 60]),
        threshold in 0u64..4,
        unit in prop::sample::select(vec![Unit::PerRun, Unit::PerResult]),
    ) {
        let model = AlertModel {
            trigger: Some(Trigger { comparator: Comparator::Gt, threshold }),
            ..AlertModel::new(unit)
        };
        let (runs, rows) = (runs(every, lookback, 2), rows(&seconds));
        let whole = simulate(&model, &runs, &rows, &window(2)).unwrap();
        let first = simulate(&model, &runs, &rows, &window(1)).unwrap();
        let day_two = Window::new(ts("2026-12-02T00:00:00Z"), ts("2026-12-03T00:00:00Z")).unwrap();
        let second = simulate(&model, &runs, &rows, &day_two).unwrap();
        let mut joined = first.daily.as_slice().to_vec();
        joined.extend_from_slice(second.daily.as_slice());
        prop_assert_eq!(whole.daily.as_slice(), joined.as_slice());
    }
}
