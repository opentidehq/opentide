//! The simulator: the rows a query returned become the alerts the platform
//! would have raised (`specs/backtest.md`, The alert model).
//!
//! A pure function of its arguments: it reads no tenant and no clock. It walks
//! the runs in order and threads suppression, throttling, open signals and
//! cool-offs through them as the platform does. Issue 05a fills the walk;
//! issue 05b fills [`signal::open_signals`] and [`correlate::correlate`].

mod cap;
pub mod correlate;
mod dedup;
pub mod signal;
mod suppress;
mod unit;

use std::time::Duration;

use jiff::Timestamp;

use super::NotModelled;
use super::alert_model::{AlertModel, Dedup, Guardrail, Unit};
use super::observation::{Alert, Daily, Observation};
use super::schedule::Run;
use super::window::Window;

/// What the simulator says the platform would have done.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Simulated {
    /// The alerts, in order of time.
    pub alerts: Vec<Alert>,
    /// The alerts per UTC day of the window.
    pub daily: Daily,
    /// Whether a verified guardrail was crossed.
    pub would_deactivate: bool,
    /// Where a chunked native backtest lost suppression state (empty for a
    /// replay, which keeps it).
    pub state_resets: Vec<Timestamp>,
}

/// Why the simulator gave no answer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum SimError {
    /// The part that would answer is not filled in yet.
    #[error(transparent)]
    NotModelled(#[from] NotModelled),
}

/// The alerts `model` raises on `runs` over `window`, given the rows the
/// query returned (`observations`).
///
/// Per run, in order of run time (a run outside `window` by its run time is not
/// walked): the rows whose time falls in the run's read span `[read_from,
/// read_to)` are its results; the trigger is judged on their count; the unit
/// makes candidates of the rows the deduplication has not seen; suppression and
/// the per-run cap decide which are raised, at the run time. A per-event model
/// has no runs: each row in the window is a run of its own at its own time,
/// without trigger or cap. Alerts are counted in the UTC day of the run time.
///
/// The model must not need stages that are not filled in: a correlation
/// ([`correlate::correlate`]) or an open signal ([`signal::open_signals`])
/// returns [`SimError::NotModelled`] (issue 05b).
///
/// Deterministic: no clock, no randomness; ties keep the input's order.
pub fn simulate(
    model: &AlertModel,
    runs: &[Run],
    observations: &[Observation],
    window: &Window,
) -> Result<Simulated, SimError> {
    let rows: Vec<Observation> = if model.correlation.is_some() {
        correlate::correlate(model, observations)?
    } else {
        observations.to_vec()
    };
    let signals = matches!(model.dedup, Dedup::OpenSignal { .. });
    let mut sorted: Vec<&Observation> = rows.iter().collect();
    sorted.sort_by_key(|row| row.at);

    let columns = model.columns();
    let mut seen = dedup::Seen::new(model, &columns);
    let mut windows = suppress::Windows::default();
    let mut carry: Vec<unit::Candidate> = Vec::new();
    let mut raised: Vec<unit::Candidate> = Vec::new();

    let streaming = model.unit == Unit::PerEvent;
    let walk = plan(streaming, runs, &sorted, window);

    for (run, lo, hi) in walk {
        let results = &sorted[lo..hi];
        let raw = results.len() as u64;
        let trigger_holds = match (&model.trigger, streaming) {
            (_, true) | (None, _) => true,
            (Some(trigger), false) => unit::met(trigger, raw),
        };
        let trigger = model.trigger.as_ref().filter(|_| !streaming);
        let mut candidates = Vec::new();
        if trigger_holds || model.unit == Unit::PerGroup {
            let fresh = if raw == 0 {
                Vec::new()
            } else {
                seen.fresh(model, results)
            };
            let judged = if streaming { fresh.len() as u64 } else { raw };
            candidates = unit::candidates(model, trigger, &columns, run.t, judged, &fresh);
        }
        if signals {
            let alerts: Vec<Alert> = candidates
                .iter()
                .map(|candidate| Alert {
                    at: candidate.at,
                    key: candidate.key.clone(),
                })
                .collect();
            signal::open_signals(model, &alerts)?;
        }
        let mut candidates = windows.filter(model.suppression.as_ref(), run.t, candidates);
        let mut folded = std::mem::take(&mut carry);
        for late in &mut folded {
            late.at = run.t;
        }
        folded.append(&mut candidates);
        let capped = if streaming {
            cap::Capped {
                raised: folded,
                carry: Vec::new(),
            }
        } else {
            cap::apply(model.cap.as_ref(), folded)
        };
        carry = capped.carry;
        raised.extend(capped.raised);
    }

    let alerts: Vec<Alert> = raised
        .into_iter()
        .map(|candidate| Alert {
            at: candidate.at,
            key: candidate.key,
        })
        .collect();
    let daily = bucket(&alerts, window);
    let would_deactivate = model
        .guardrail
        .as_ref()
        .is_some_and(|guardrail| crossed(guardrail, &alerts, &daily));
    Ok(Simulated {
        alerts,
        daily,
        would_deactivate,
        state_resets: Vec::new(),
    })
}

/// The runs to walk and the rows each reads, as `(run, lo, hi)` into `sorted`
/// (by time). A streaming model has a run per row in the window, at the row's
/// time; any other keeps the runs whose time is in `window`, in order of time.
fn plan(
    streaming: bool,
    runs: &[Run],
    sorted: &[&Observation],
    window: &Window,
) -> Vec<(Run, usize, usize)> {
    let mut walk = Vec::new();
    if streaming {
        for (i, row) in sorted.iter().enumerate() {
            if window.contains(row.at) {
                let run = Run {
                    t: row.at,
                    read_from: row.at,
                    read_to: row.at,
                };
                walk.push((run, i, i + 1));
            }
        }
    } else {
        let mut ordered: Vec<Run> = runs
            .iter()
            .copied()
            .filter(|run| window.contains(run.t))
            .collect();
        ordered.sort_by_key(|run| run.t);
        for run in ordered {
            let lo = sorted.partition_point(|row| row.at < run.read_from);
            let hi = sorted.partition_point(|row| row.at < run.read_to);
            walk.push((run, lo, hi.max(lo)));
        }
    }
    walk
}

/// The alerts per UTC day of `window`, from its first day, by the alert's
/// time. An alert outside the window has no day.
fn bucket(alerts: &[Alert], window: &Window) -> Daily {
    let mut days = vec![0u32; window.days() as usize];
    let from = window.from.as_second();
    for alert in alerts {
        let seconds = alert.at.as_second() - from;
        if seconds < 0 {
            continue;
        }
        let day = usize::try_from(seconds / super::window::DAY_SECONDS).unwrap_or(usize::MAX);
        if let Some(count) = days.get_mut(day) {
            *count = count.saturating_add(1);
        }
    }
    Daily::new(days)
}

/// Whether the alerts cross a verified guardrail: more than `outcomes` in a
/// UTC day when `per` is a day (CrowdStrike, SecOps), else in any span of
/// `per` (Exabeam's 5 minutes). A guardrail that is not verified never does
/// (spec, Platforms).
fn crossed(guardrail: &Guardrail, alerts: &[Alert], daily: &Daily) -> bool {
    if !guardrail.verified {
        return false;
    }
    let limit = guardrail.outcomes as usize;
    if guardrail.per == Duration::from_hours(24) {
        return daily.as_slice().iter().any(|count| *count as usize > limit);
    }
    // The (limit + 1)th alert from any alert, within `per` of it.
    alerts.iter().enumerate().any(|(i, first)| {
        alerts.get(i + limit).is_some_and(|last| {
            first
                .at
                .checked_add(guardrail.per)
                .is_ok_and(|end| last.at < end)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn window() -> Window {
        Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 1)
    }

    #[test]
    fn a_model_with_nothing_stateful_is_simulated_now() {
        assert_eq!(
            simulate(&AlertModel::default(), &[], &[], &window()),
            Ok(Simulated {
                daily: Daily::new(vec![0]),
                ..Simulated::default()
            })
        );
    }

    #[test]
    fn a_simulation_starts_empty() {
        let simulated = Simulated::default();
        assert!(simulated.alerts.is_empty());
        assert!(simulated.daily.is_empty());
        assert!(!simulated.would_deactivate);
        assert!(simulated.state_resets.is_empty());
    }

    #[test]
    fn the_error_says_which_part_is_missing() {
        assert_eq!(
            SimError::from(NotModelled::new("simulate::signal")).to_string(),
            "simulate::signal is not modelled yet (backtest epic #3632)"
        );
    }
}

#[cfg(test)]
mod walk_tests {
    use super::*;
    use crate::backtest::alert_model::{
        Cap, Comparator, Guardrail, Past, Suppression, Trigger, Unit,
    };

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn two_days() -> Window {
        Window::new(ts("2026-12-01T00:00:00Z"), ts("2026-12-03T00:00:00Z")).unwrap()
    }

    fn run(t: &str) -> Run {
        Run::at(ts(t), Duration::from_mins(10), Duration::ZERO)
    }

    fn rows_at(t: &str, n: usize) -> Vec<Observation> {
        (0..n).map(|_| Observation::new(ts(t))).collect()
    }

    fn per_result() -> AlertModel {
        AlertModel::new(Unit::PerResult)
    }

    fn total(model: &AlertModel, runs: &[Run], rows: &[Observation]) -> Vec<u32> {
        simulate(model, runs, rows, &two_days())
            .unwrap()
            .daily
            .as_slice()
            .to_vec()
    }

    #[test]
    fn a_trigger_is_judged_at_each_operator_and_its_threshold() {
        // 5 results against a threshold of 5, and 6, and 4.
        for (comparator, below, at, above) in [
            (Comparator::Gt, 0, 0, 1),
            (Comparator::Ge, 0, 1, 1),
            (Comparator::Lt, 1, 0, 0),
            (Comparator::Le, 1, 1, 0),
            (Comparator::Eq, 0, 1, 0),
            (Comparator::Ne, 1, 0, 1),
        ] {
            for (count, expected) in [(4, below), (5, at), (6, above)] {
                let model = AlertModel {
                    trigger: Some(Trigger {
                        comparator,
                        threshold: 5,
                    }),
                    ..AlertModel::new(Unit::PerRun)
                };
                assert_eq!(
                    total(
                        &model,
                        &[run("2026-12-01T10:00:00Z")],
                        &rows_at("2026-12-01T09:55:00Z", count)
                    ),
                    [expected, 0],
                    "{comparator} with {count} results"
                );
            }
        }
    }

    #[test]
    fn a_trigger_met_by_no_result_raises_one_alert_per_run_and_none_per_result() {
        let trigger = Some(Trigger {
            comparator: Comparator::Lt,
            threshold: 3,
        });
        let per_run = AlertModel {
            trigger,
            ..AlertModel::new(Unit::PerRun)
        };
        let per_row = AlertModel {
            trigger,
            ..per_result()
        };
        let runs = [run("2026-12-01T10:00:00Z")];
        assert_eq!(total(&per_run, &runs, &[]), [1, 0]);
        assert_eq!(total(&per_row, &runs, &[]), [0, 0]);
        let no_trigger = AlertModel::new(Unit::PerRun);
        assert_eq!(total(&no_trigger, &runs, &[]), [0, 0]);
    }

    #[test]
    fn a_result_is_read_from_the_start_of_a_span_and_not_at_its_end() {
        let runs = [run("2026-12-01T10:00:00Z")]; // reads [09:50, 10:00)
        for (at, expected) in [
            ("2026-12-01T09:49:59Z", 0),
            ("2026-12-01T09:50:00Z", 1),
            ("2026-12-01T09:59:59Z", 1),
            ("2026-12-01T10:00:00Z", 0),
        ] {
            assert_eq!(
                total(&per_result(), &runs, &rows_at(at, 1)),
                [expected, 0],
                "{at}"
            );
        }
    }

    #[test]
    fn a_run_belongs_to_the_window_by_its_run_time() {
        let rows = rows_at("2026-12-02T23:55:00Z", 2);
        let runs = [
            run("2026-12-02T23:59:59Z"),
            run("2026-12-03T00:00:00Z"),
            run("2026-11-30T23:59:59Z"),
        ];
        // Only the first run is in [Dec 1, Dec 3).
        assert_eq!(total(&per_result(), &runs, &rows), [0, 2]);
    }

    #[test]
    fn runs_either_side_of_midnight_land_on_their_own_day() {
        let rows = [
            Observation::new(ts("2026-12-01T23:55:00Z")),
            Observation::new(ts("2026-12-02T00:05:00Z")),
        ];
        let runs = [run("2026-12-01T23:59:00Z"), run("2026-12-02T00:10:00Z")];
        assert_eq!(total(&per_result(), &runs, &rows), [1, 1]);
    }

    #[test]
    fn a_zero_result_window_gives_zero_days_of_zero() {
        let simulated = simulate(&per_result(), &[], &[], &two_days()).unwrap();
        assert_eq!(simulated.daily.as_slice(), [0, 0]);
        assert_eq!(simulated.alerts, Vec::new());
        assert!(!simulated.would_deactivate);
        assert!(simulated.state_resets.is_empty());
    }

    #[test]
    fn runs_given_out_of_order_are_walked_in_order_of_time() {
        let model = AlertModel {
            suppression: Some(Suppression {
                duration: Duration::from_hours(1),
                group_by: Vec::new(),
            }),
            ..per_result()
        };
        let rows = [
            Observation::new(ts("2026-12-01T10:05:00Z")),
            Observation::new(ts("2026-12-01T10:35:00Z")),
        ];
        let runs = [run("2026-12-01T10:40:00Z"), run("2026-12-01T10:10:00Z")];
        let simulated = simulate(&model, &runs, &rows, &two_days()).unwrap();
        let at: Vec<_> = simulated.alerts.iter().map(|alert| alert.at).collect();
        assert_eq!(at, [ts("2026-12-01T10:10:00Z")]);
    }

    #[test]
    fn the_summary_cap_raises_exactly_n_and_the_last_is_the_summary() {
        let model = |n| AlertModel {
            cap: Some(Cap {
                n,
                past: Past::Summary,
            }),
            group_by: vec!["h".into()],
            ..per_result()
        };
        let rows = |count: usize| -> Vec<Observation> {
            (0..count)
                .map(|i| Observation::new(ts("2026-12-01T09:55:00Z")).with_group([format!("h{i}")]))
                .collect()
        };
        let runs = [run("2026-12-01T10:00:00Z")];
        for (count, expected) in [(148, 148), (149, 149), (150, 150), (151, 150), (1000, 150)] {
            assert_eq!(
                total(&model(150), &runs, &rows(count)),
                [expected, 0],
                "{count}"
            );
        }
        let simulated = simulate(&model(3), &runs, &rows(5), &two_days()).unwrap();
        let keys: Vec<_> = simulated.alerts.iter().map(|a| a.key.clone()).collect();
        assert_eq!(
            keys,
            [vec!["h0".to_owned()], vec!["h1".to_owned()], Vec::new()]
        );
        assert_eq!(total(&model(1), &runs, &rows(5)), [1, 0]);
        assert_eq!(total(&model(0), &runs, &rows(5)), [0, 0]);
    }

    #[test]
    fn a_dropping_cap_keeps_the_first_n_and_a_folding_cap_carries_the_rest() {
        let capped = |past| AlertModel {
            cap: Some(Cap { n: 2, past }),
            ..per_result()
        };
        let runs = [run("2026-12-01T10:00:00Z"), run("2026-12-01T10:10:00Z")];
        let rows = rows_at("2026-12-01T09:55:00Z", 5);
        assert_eq!(total(&capped(Past::Drop), &runs, &rows), [2, 0]);
        // Run one raises 2 and carries 3; run two raises 2 of the carry and
        // carries 1, which the window never sees.
        assert_eq!(total(&capped(Past::Fold), &runs, &rows), [4, 0]);
        let simulated = simulate(&capped(Past::Fold), &runs, &rows, &two_days()).unwrap();
        let at: Vec<_> = simulated.alerts.iter().map(|a| a.at).collect();
        assert_eq!(
            at,
            [
                ts("2026-12-01T10:00:00Z"),
                ts("2026-12-01T10:00:00Z"),
                ts("2026-12-01T10:10:00Z"),
                ts("2026-12-01T10:10:00Z"),
            ]
        );
    }

    #[test]
    fn dedup_by_columns_alerts_once_per_entity_across_runs() {
        use crate::backtest::alert_model::Dedup;
        let model = AlertModel {
            dedup: Dedup::ByColumns(vec!["host".into()]),
            ..per_result()
        };
        let rows = [
            Observation::new(ts("2026-12-01T09:55:00Z")).with_group(["a"]),
            Observation::new(ts("2026-12-01T09:56:00Z")).with_group(["b"]),
            Observation::new(ts("2026-12-01T10:05:00Z")).with_group(["a"]),
        ];
        let runs = [run("2026-12-01T10:00:00Z"), run("2026-12-01T10:10:00Z")];
        assert_eq!(total(&model, &runs, &rows), [2, 0]);
        let none = per_result();
        assert_eq!(total(&none, &runs, &rows), [3, 0]);
    }

    #[test]
    fn a_per_group_unit_raises_one_alert_per_group_that_meets_the_trigger() {
        let model = AlertModel {
            group_by: vec!["host".into()],
            trigger: Some(Trigger {
                comparator: Comparator::Ge,
                threshold: 2,
            }),
            ..AlertModel::new(Unit::PerGroup)
        };
        let rows = [
            Observation::new(ts("2026-12-01T09:55:00Z")).with_group(["a"]),
            Observation::new(ts("2026-12-01T09:56:00Z")).with_group(["b"]),
            Observation::new(ts("2026-12-01T09:57:00Z")).with_group(["a"]),
        ];
        let simulated =
            simulate(&model, &[run("2026-12-01T10:00:00Z")], &rows, &two_days()).unwrap();
        let keys: Vec<_> = simulated.alerts.iter().map(|a| a.key.clone()).collect();
        assert_eq!(keys, [vec!["a".to_owned()]]);
    }

    #[test]
    fn a_guardrail_is_crossed_past_its_outcomes_and_only_when_verified() {
        let model = |outcomes, verified| AlertModel {
            guardrail: Some(Guardrail {
                outcomes,
                per: Duration::from_hours(24),
                verified,
            }),
            ..AlertModel::new(Unit::PerEvent)
        };
        let rows = rows_at("2026-12-01T10:00:00Z", 3);
        let would = |model: &AlertModel| {
            simulate(model, &[], &rows, &two_days())
                .unwrap()
                .would_deactivate
        };
        assert!(!would(&model(3, true)));
        assert!(would(&model(2, true)));
        assert!(!would(&model(2, false)));
        assert!(!would(&model(4, true)));
    }

    #[test]
    fn a_short_guardrail_counts_in_any_span_of_its_length() {
        let model = |outcomes| AlertModel {
            guardrail: Some(Guardrail {
                outcomes,
                per: Duration::from_mins(5),
                verified: true,
            }),
            ..AlertModel::new(Unit::PerEvent)
        };
        let rows = [
            Observation::new(ts("2026-12-01T10:00:00Z")),
            Observation::new(ts("2026-12-01T10:02:00Z")),
            Observation::new(ts("2026-12-01T10:04:59Z")),
            Observation::new(ts("2026-12-01T10:30:00Z")),
        ];
        let would = |outcomes| {
            simulate(&model(outcomes), &[], &rows, &two_days())
                .unwrap()
                .would_deactivate
        };
        assert!(would(2)); // three within 5 minutes
        assert!(!would(3)); // three is not more than 3
        let late = [
            Observation::new(ts("2026-12-01T10:00:00Z")),
            Observation::new(ts("2026-12-01T10:05:00Z")),
            Observation::new(ts("2026-12-01T10:10:00Z")),
        ];
        assert!(
            !simulate(&model(1), &[], &late, &two_days())
                .unwrap()
                .would_deactivate
        );
    }

    #[test]
    fn a_model_that_needs_a_later_stage_says_so() {
        use crate::backtest::alert_model::{Correlation, Dedup};
        let signal = AlertModel {
            dedup: Dedup::OpenSignal {
                keep_alive: Duration::from_hours(1),
                max_duration: Duration::from_hours(24),
            },
            ..per_result()
        };
        let rows = rows_at("2026-12-01T09:55:00Z", 1);
        let runs = [run("2026-12-01T10:00:00Z")];
        assert_eq!(
            simulate(&signal, &runs, &rows, &two_days()),
            Err(SimError::NotModelled(NotModelled::new("simulate::signal")))
        );
        let correlated = AlertModel {
            correlation: Some(Correlation {
                labels: vec!["a".into()],
                within: Duration::from_mins(1),
                matches_required: 1,
                ordered: false,
            }),
            ..per_result()
        };
        assert_eq!(
            simulate(&correlated, &runs, &rows, &two_days()),
            Err(SimError::NotModelled(NotModelled::new(
                "simulate::correlate"
            )))
        );
    }

    #[test]
    fn the_same_input_gives_the_same_output() {
        let rows: Vec<_> = (0..40)
            .map(|i| Observation::new(ts("2026-12-01T09:00:00Z") + Duration::from_secs(i * 61)))
            .collect();
        let runs: Vec<_> = (0..12)
            .map(|k| run("2026-12-01T09:10:00Z").t + Duration::from_mins(5 * k))
            .map(|t| Run::at(t, Duration::from_mins(10), Duration::ZERO))
            .collect();
        let first = simulate(&per_result(), &runs, &rows, &two_days()).unwrap();
        assert_eq!(
            first,
            simulate(&per_result(), &runs, &rows, &two_days()).unwrap()
        );
    }
}
