//! The simulator's stateful stages (issue 05b): open signals and correlation.
//!
//! Properties (RFC 0023 section 10.2): a longer `keep_alive` never raises the
//! signal count; a larger `matches_required` never raises the alert count;
//! inputs of disjoint entities sum. And the guardrail rule of the spec
//! (Platforms): a guardrail that is not verified (Exabeam's 50 triggers in 5
//! minutes, SentinelOne's 2,000,000 entities) never sets `would_deactivate`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::alert_model::{Correlation, Dedup, Guardrail, Unit};
use opentide_compile::backtest::simulate::correlate::correlate;
use opentide_compile::backtest::simulate::signal::open_signals;
use opentide_compile::backtest::simulate::simulate;
use opentide_compile::backtest::{Alert, AlertModel, Observation, Window};
use proptest::prelude::*;

fn ts(text: &str) -> Timestamp {
    text.parse().unwrap()
}

fn at(seconds: u32) -> Timestamp {
    ts("2026-12-01T00:00:00Z") + Duration::from_secs(u64::from(seconds))
}

fn signals(keep_alive: u64, max_duration: u64) -> AlertModel {
    AlertModel {
        dedup: Dedup::OpenSignal {
            keep_alive: Duration::from_secs(keep_alive),
            max_duration: Duration::from_secs(max_duration),
        },
        ..AlertModel::default()
    }
}

fn matches(events: &[(u32, u8)]) -> Vec<Alert> {
    events
        .iter()
        .map(|(s, g)| Alert {
            at: at(*s),
            key: vec![format!("g{g}")],
        })
        .collect()
}

/// Offsets within two days, one of three groups.
fn events() -> impl Strategy<Value = Vec<(u32, u8)>> {
    prop::collection::vec((0u32..172_800, 0u8..3), 0..80)
}

fn correlated(labels: &[&str], within: u64, required: u32, ordered: bool) -> AlertModel {
    AlertModel {
        group_by: vec!["host".into()],
        correlation: Some(Correlation {
            labels: labels.iter().map(|label| (*label).to_owned()).collect(),
            within: Duration::from_secs(within),
            matches_required: required,
            ordered,
        }),
        ..AlertModel::new(Unit::PerEvent)
    }
}

fn steps(events: &[(u32, u8, u8)]) -> Vec<Observation> {
    events
        .iter()
        .map(|(s, label, host)| {
            Observation::new(at(*s))
                .with_group([format!("h{host}")])
                .with_label(["a", "b", "c"][usize::from(*label)])
        })
        .collect()
}

/// Offsets within a day, a label of three, a host of two.
fn step_events() -> impl Strategy<Value = Vec<(u32, u8, u8)>> {
    prop::collection::vec((0u32..86_400, 0u8..3, 0u8..2), 0..80)
}

proptest! {
    #[test]
    fn a_longer_keep_alive_never_raises_the_signal_count(
        input in events(),
        short in 0u64..7_200,
        extra in 0u64..7_200,
        max in prop::sample::select(vec![3_600u64, 21_600, 86_400, 172_800]),
    ) {
        let input = matches(&input);
        let few = open_signals(&signals(short + extra, max), &input).unwrap().len();
        let many = open_signals(&signals(short, max), &input).unwrap().len();
        prop_assert!(few <= many, "{few} signals with {} s, {many} with {short} s", short + extra);
    }

    #[test]
    fn a_longer_maximum_never_raises_the_signal_count(
        input in events(),
        keep_alive in 1u64..7_200,
        short in 0u64..43_200,
        extra in 0u64..43_200,
    ) {
        let input = matches(&input);
        let few = open_signals(&signals(keep_alive, short + extra), &input).unwrap().len();
        let many = open_signals(&signals(keep_alive, short), &input).unwrap().len();
        prop_assert!(few <= many);
    }

    #[test]
    fn signals_never_outnumber_matches_and_are_matches_themselves(
        input in events(),
        keep_alive in 0u64..7_200,
    ) {
        let input = matches(&input);
        let opened = open_signals(&signals(keep_alive, 86_400), &input).unwrap();
        prop_assert!(opened.len() <= input.len());
        for signal in &opened {
            prop_assert!(input.contains(signal));
        }
        let at: Vec<_> = opened.iter().map(|alert| alert.at).collect();
        let mut sorted = at.clone();
        sorted.sort();
        prop_assert_eq!(at, sorted);
    }

    #[test]
    fn signals_of_disjoint_groups_sum(
        first in events(),
        second in events(),
        keep_alive in 0u64..7_200,
    ) {
        let model = signals(keep_alive, 86_400);
        let a = matches(&first.iter().map(|(s, _)| (*s, 0)).collect::<Vec<_>>());
        let b = matches(&second.iter().map(|(s, _)| (*s, 1)).collect::<Vec<_>>());
        let both = [a.clone(), b.clone()].concat();
        prop_assert_eq!(
            open_signals(&model, &both).unwrap().len(),
            open_signals(&model, &a).unwrap().len() + open_signals(&model, &b).unwrap().len()
        );
    }

    #[test]
    fn a_larger_matches_required_never_raises_the_alert_count(
        input in step_events(),
        required in 1u32..4,
        within in prop::sample::select(vec![60u64, 600, 3_600]),
        ordered in any::<bool>(),
        labels in prop::sample::select(vec![vec!["a"], vec!["a", "b"], vec!["a", "b", "c"]]),
    ) {
        let rows = steps(&input);
        let fewer = correlate(&correlated(&labels, within, required + 1, ordered), &rows).unwrap().len();
        let more = correlate(&correlated(&labels, within, required, ordered), &rows).unwrap().len();
        prop_assert!(fewer <= more, "{fewer} with {} required, {more} with {required}", required + 1);
    }

    #[test]
    fn with_one_label_and_one_match_required_every_labelled_row_completes_whatever_the_window(
        input in step_events(),
        within in prop::sample::select(vec![0u64, 60, 3_600]),
        ordered in any::<bool>(),
    ) {
        // With one label and one match required every labelled row completes
        // it: the window changes nothing.
        let rows = steps(&input);
        let model = correlated(&["a"], within, 1, ordered);
        let expected = rows.iter().filter(|row| row.label.as_deref() == Some("a")).count();
        prop_assert_eq!(correlate(&model, &rows).unwrap().len(), expected);
    }

    #[test]
    fn correlations_of_disjoint_entities_sum(
        first in step_events(),
        second in step_events(),
        required in 1u32..3,
        ordered in any::<bool>(),
    ) {
        let model = correlated(&["a", "b"], 600, required, ordered);
        let on = |events: &[(u32, u8, u8)], host: u8| -> Vec<Observation> {
            steps(&events.iter().map(|(s, l, _)| (*s, *l, host)).collect::<Vec<_>>())
        };
        let (a, b) = (on(&first, 0), on(&second, 1));
        let both = [a.clone(), b.clone()].concat();
        prop_assert_eq!(
            correlate(&model, &both).unwrap().len(),
            correlate(&model, &a).unwrap().len() + correlate(&model, &b).unwrap().len()
        );
    }
}

fn two_days() -> Window {
    Window::new(ts("2026-12-01T00:00:00Z"), ts("2026-12-03T00:00:00Z")).unwrap()
}

/// A storm of `count` events inside one minute for distinct entities.
fn storm(count: u32) -> Vec<Observation> {
    (0..count)
        .map(|k| {
            Observation::new(at(36_000 + k % 60))
                .with_group([format!("host-{k}")])
                .with_label("a")
        })
        .collect()
}

#[test]
fn an_unverified_guardrail_never_deactivates_exabeam_or_sentinel_one() {
    // Exabeam: more than 50 triggers in 5 minutes. SentinelOne's limit is
    // 2,000,000 entities, which a test cannot feed, so its shape (a per-day
    // count) is checked at 3. Neither is verified (RFC question 16): neither
    // may set `would_deactivate`, and the same model verified does.
    for (outcomes, per) in [(50, Duration::from_mins(5)), (3, Duration::from_hours(24))] {
        let model = |verified| AlertModel {
            group_by: vec!["host".into()],
            guardrail: Some(Guardrail {
                outcomes,
                per,
                verified,
            }),
            correlation: Some(Correlation {
                labels: vec!["a".into()],
                within: Duration::from_mins(10),
                matches_required: 1,
                ordered: false,
            }),
            ..AlertModel::new(Unit::PerEvent)
        };
        let rows = storm(outcomes + 10);
        let would = |model: &AlertModel| {
            simulate(model, &[], &rows, &two_days())
                .unwrap()
                .would_deactivate
        };
        assert!(!would(&model(false)), "{outcomes} per {per:?}, unverified");
        assert!(would(&model(true)), "{outcomes} per {per:?}, verified");
    }
}
