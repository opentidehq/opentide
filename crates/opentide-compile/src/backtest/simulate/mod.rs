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
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
};
use vstd::prelude::*;

use super::NotModelled;
use super::alert_model::{AlertModel, Dedup, Guardrail, Unit};
use super::observation::{Alert, Daily, Observation};
use super::schedule::Run;
use super::window::Window;
#[cfg(verus_keep_ghost)]
use super::window::{MAX_NANOS, MIN_NANOS};
use super::window::{before_end, calendar_days_of, day_nanos};
#[cfg(verus_keep_ghost)]
use super::window::{day_of, spec_calendar_days};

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
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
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
/// A correlation ([`correlate::correlate`]) first reduces the rows to those
/// that complete it; an open signal ([`signal::open_signals`]) then absorbs the
/// raised alerts of a group that arrive within its keep-alive, so it counts
/// signals, not matches.
///
/// Deterministic: no clock, no randomness; ties keep the input's order.
pub fn simulate(
    model: &AlertModel,
    runs: &[Run],
    observations: &[Observation],
    window: &Window,
) -> Result<Simulated, SimError> {
    // A correlation turns the rows into the rows that complete it, before any
    // walk (issue 05b).
    let correlated;
    let rows: &[Observation] = if model.correlation.is_some() {
        correlated = correlate::correlate(model, observations)?;
        &correlated
    } else {
        observations
    };
    let mut sorted: Vec<&Observation> = rows.iter().collect();
    sorted.sort_by_key(|row| row.at);

    let columns = model.columns();
    let mut seen = dedup::Seen::new(model, &columns);
    let mut windows = suppress::Windows::default();
    let mut carry: Vec<unit::Candidate> = Vec::new();
    let mut raised: Vec<unit::Candidate> = Vec::new();

    let streaming = model.unit == Unit::PerEvent;
    let trigger = model.trigger.as_ref().filter(|_| !streaming);
    for (run, lo, hi) in plan(streaming, runs, &sorted, window) {
        let results = &sorted[lo..hi];
        let fresh = seen.fresh(model, results);
        let mut candidates = std::mem::take(&mut carry);
        for late in &mut candidates {
            late.at = run.t;
        }
        candidates.extend(unit::candidates(
            model, trigger, &columns, run.t, results, &fresh,
        ));
        let candidates = windows.pass(model.suppression.as_ref(), run.t, candidates);
        let capped = if streaming {
            cap::Capped {
                raised: candidates,
                carry: Vec::new(),
            }
        } else {
            cap::apply(model.cap.as_ref(), candidates)
        };
        windows.open(model.suppression.as_ref(), run.t, &capped.raised);
        for alert in &capped.raised {
            seen.mark(&alert.consumed);
        }
        // A folded candidate raises its alert in a later run, so its documents
        // are seen now: an overlapping run must not raise a fresh candidate
        // for the same document beside the carried one.
        for late in &capped.carry {
            seen.mark(&late.consumed);
        }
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
    // An open signal absorbs the alerts that fall within its keep-alive.
    let alerts = if matches!(model.dedup, Dedup::OpenSignal { .. }) {
        signal::open_signals(model, &alerts)?
    } else {
        alerts
    };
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
// unproved(pending #5281)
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
        let keys: Vec<i128> = sorted.iter().map(|row| row.at.as_nanosecond()).collect();
        for run in ordered {
            let (lo, hi) = read_rows(
                &keys,
                run.read_from.as_nanosecond(),
                run.read_to.as_nanosecond(),
            );
            walk.push((run, lo, hi));
        }
    }
    walk
}

/// The rows a run reads, as `[lo, hi)` into `keys` (each row's time, in
/// order). Proved: a row is in it exactly when its time is in `[from, to)`, so
/// no run is given a row it does not read, or misses one it does.
#[verus_spec(r =>
    requires
        in_order(keys@),
    ensures
        r.0 <= r.1 <= keys@.len(),
        forall|i: int|
            0 <= i < keys@.len() ==> (r.0 <= i < r.1 <==> from <= #[trigger] keys@[i] < to),
)]
fn read_rows(keys: &[i128], from: i128, to: i128) -> (usize, usize) {
    let lo = first_from(keys, from);
    let hi = first_from(keys, to);
    // A read that ends before it starts has no rows.
    (lo, if hi < lo { lo } else { hi })
}

/// How many of `keys`, which are in order, are before `edge`.
#[verus_spec(r =>
    requires
        in_order(keys@),
    ensures
        r <= keys@.len(),
        forall|i: int| 0 <= i < keys@.len() ==> (i < r <==> #[trigger] keys@[i] < edge),
)]
fn first_from(keys: &[i128], edge: i128) -> usize {
    let (mut low, mut high) = (0, keys.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= keys@.len(),
            in_order(keys@),
            forall|i: int| 0 <= i < low ==> #[trigger] keys@[i] < edge,
            forall|i: int| high <= i < keys@.len() ==> #[trigger] keys@[i] >= edge,
        decreases high - low,
    ))]
    while low < high {
        let middle = low + (high - low) / 2;
        if keys[middle] < edge {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// Whether more than `limit` of `keys` (the alerts' times, in order) fall
/// within `per` of the first of them. Proved: exactly when some alert and the
/// `limit`th after it are less than `per` apart.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < keys@.len() ==> MIN_NANOS <= #[trigger] keys@[i] <= MAX_NANOS,
    ensures
        r <==> exists|i: int|
            0 <= i && i + limit < keys@.len() && #[trigger] is_burst(keys@, i, limit as int, per as int),
)]
fn bursts(keys: &[i128], limit: usize, per: u128) -> bool {
    let mut first = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first <= keys@.len(),
            forall|i: int| 0 <= i < keys@.len() ==> MIN_NANOS <= #[trigger] keys@[i] <= MAX_NANOS,
            forall|i: int|
                0 <= i < first && i + limit < keys@.len() ==> !#[trigger] is_burst(
                    keys@,
                    i,
                    limit as int,
                    per as int,
                ),
        decreases keys@.len() - first,
    ))]
    while first < keys.len() {
        if limit >= keys.len() - first {
            return false;
        }
        if before_end(keys[first], per, keys[first + limit]) {
            proof! {
                assert(is_burst(keys@, first as int, limit as int, per as int));
            }
            return true;
        }
        first += 1;
    }
    false
}

/// The alerts per UTC day of the window `[from, to)` from its first day: the
/// alert at `key` is counted on day `day(key) - day(from)` when that is one
/// of the window's calendar days, and nowhere else. Proved: the series has
/// `spec_calendar_days` entries, each is the number of alerts on that day
/// (saturating at `u32::MAX`, as before), and every alert inside `[from, to)`
/// is on one of the series' days, so none is dropped.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "Verus reasons about `as`; a day tested below the series' length is a valid index"
)]
#[verus_spec(days =>
    requires
        MIN_NANOS <= from <= MAX_NANOS,
        MIN_NANOS <= to <= MAX_NANOS,
        forall|j: int| 0 <= j < keys.len() ==> MIN_NANOS <= #[trigger] keys[j] <= MAX_NANOS,
    ensures
        days.len() == spec_calendar_days(from as int, to as int),
        forall|i: int|
            0 <= i < days.len() ==> #[trigger] days[i] as int == vstd::math::min(
                count_day(keys@, day_of(from as int), i) as int,
                u32::MAX as int,
            ),
        forall|j: int|
            0 <= j < keys.len() && from <= #[trigger] keys[j] < to ==> 0 <= day_of(keys[j] as int)
                - day_of(from as int) < days.len(),
)]
pub(crate) fn bucket_counts(keys: &[i128], from: i128, to: i128) -> Vec<u32> {
    let n = calendar_days_of(from, to) as usize;
    let first = day_nanos(from);
    let mut days = vec![0u32; n];
    let mut idx = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            idx <= keys.len(),
            days.len() == n,
            first as int == day_of(from as int),
            -4_400_000 <= first <= 3_000_000,
            forall|j: int| 0 <= j < keys.len() ==> MIN_NANOS <= #[trigger] keys[j] <= MAX_NANOS,
            forall|i: int|
                0 <= i < n ==> #[trigger] days[i] as int == vstd::math::min(
                    count_day(keys@.take(idx as int), first as int, i) as int,
                    u32::MAX as int,
                ),
        decreases keys.len() - idx,
    ))]
    while idx < keys.len() {
        let day = day_nanos(keys[idx]) - first;
        proof_decl! { let ghost before = days@; }
        if day >= 0 && (day as usize) < n {
            let slot = day as usize;
            let count = days[slot];
            days.set(slot, if count < u32::MAX { count + 1 } else { count });
        }
        proof! {
            let prefix = keys@.take(idx as int + 1);
            assert(prefix.drop_last() =~= keys@.take(idx as int));
            assert(prefix.last() == keys[idx as int]);
            assert forall|i: int| 0 <= i < n implies #[trigger] days[i] as int == vstd::math::min(
                count_day(prefix, first as int, i) as int,
                u32::MAX as int,
            ) by {
                let hit = day_of(keys[idx as int] as int) - first as int == i;
                assert(day as int == day_of(keys[idx as int] as int) - first as int);
                if day >= 0 && (day as usize) < n {
                    assert(days@ == before.update(day as int, days@[day as int]));
                    if i == day as int {
                        assert(hit);
                    } else {
                        assert(!hit);
                    }
                } else {
                    assert(days@ == before);
                    assert(!hit);
                }
                assert(count_day(prefix, first as int, i) == count_day(
                    keys@.take(idx as int),
                    first as int,
                    i,
                ) + if hit {
                    1nat
                } else {
                    0nat
                });
            }
        }
        idx += 1;
    }
    proof! {
        assert(keys@.take(keys.len() as int) =~= keys@);
        assert forall|j: int| 0 <= j < keys.len() && from <= #[trigger] keys[j] < to implies 0
            <= day_of(keys[j] as int) - day_of(from as int) < days.len() by {
            lemma_div_is_ordered(from as int, keys[j] as int, 86_400_000_000_000);
            lemma_div_is_ordered(keys[j] as int, (to - 1) as int, 86_400_000_000_000);
        }
    }
    days
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `keys` are in order of time.
spec fn in_order(keys: Seq<i128>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < keys.len() ==> keys[i] <= keys[j]
}

/// Whether the alert at `i` and the `limit`th after it are less than `per` apart.
spec fn is_burst(keys: Seq<i128>, i: int, limit: int, per: int) -> bool {
    keys[i + limit] < keys[i] + per
}

/// How many of `keys` (instants, in nanoseconds since the epoch) fall on the
/// day `first + i` (the alerts of one UTC day of the series).
pub(crate) open spec fn count_day(keys: Seq<i128>, first: int, i: int) -> nat
    decreases keys.len(),
{
    if keys.len() == 0 {
        0
    } else {
        count_day(keys.drop_last(), first, i) + if day_of(keys.last() as int) - first == i {
            1nat
        } else {
            0nat
        }
    }
}

} // verus!

/// The UTC calendar days `window` touches: [`Window::days`].
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "`bucket_counts` takes the same count; the tests read it alone"
    )
)]
fn calendar_days(window: &Window) -> usize {
    window.days() as usize
}

/// The alerts per UTC day of `window`, from its first day, by the alert's
/// time: the day is the UTC calendar day, so a window that does not start at
/// midnight (a clipped one) still buckets at midnight, and one that does not
/// end at midnight keeps its last calendar day ([`calendar_days`]). An alert
/// outside the window's days has none. Proved (`bucket_counts`): each day's
/// count is the alerts on it, and every alert inside `[from, to)` is counted.
fn bucket(alerts: &[Alert], window: &Window) -> Daily {
    let keys: Vec<i128> = alerts
        .iter()
        .map(|alert| alert.at.as_nanosecond())
        .collect();
    Daily::new(bucket_counts(
        &keys,
        window.from.as_nanosecond(),
        window.to.as_nanosecond(),
    ))
}

/// Whether the alerts cross a verified guardrail: more than `outcomes` in a
/// UTC day when `per` is a day (CrowdStrike, SecOps), else in any span of
/// `per` (Exabeam's 5 minutes). A guardrail that is not verified never does
/// (spec, Platforms).
// unproved(pending #5281)
fn crossed(guardrail: &Guardrail, alerts: &[Alert], daily: &Daily) -> bool {
    if !guardrail.verified {
        return false;
    }
    let limit = guardrail.outcomes as usize;
    if guardrail.per == Duration::from_hours(24) {
        return daily.as_slice().iter().any(|count| *count as usize > limit);
    }
    let keys: Vec<i128> = alerts
        .iter()
        .map(|alert| alert.at.as_nanosecond())
        .collect();
    bursts(&keys, limit, guardrail.per.as_nanos())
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

    fn correlated(ordered: bool, cool_off_min: Option<u64>) -> AlertModel {
        use crate::backtest::alert_model::Correlation;
        AlertModel {
            group_by: vec!["host".into()],
            correlation: Some(Correlation {
                labels: vec!["a".into(), "b".into()],
                within: Duration::from_mins(10),
                matches_required: 1,
                ordered,
            }),
            suppression: cool_off_min.map(|minutes| Suppression {
                duration: Duration::from_mins(minutes),
                group_by: vec!["host".into()],
            }),
            ..AlertModel::new(Unit::PerEvent)
        }
    }

    fn step(label: &str, host: &str, at: &str) -> Observation {
        Observation::new(ts(at))
            .with_group([host])
            .with_label(label)
    }

    #[test]
    fn a_correlation_alerts_on_the_completing_row_per_entity() {
        let rows = [
            step("a", "h1", "2026-12-01T10:00:00Z"),
            step("a", "h2", "2026-12-01T10:01:00Z"),
            step("b", "h1", "2026-12-01T10:02:00Z"),
            step("b", "h2", "2026-12-01T10:30:00Z"), // h2's a is 29 minutes old
        ];
        let simulated = simulate(&correlated(false, None), &[], &rows, &two_days()).unwrap();
        let at: Vec<_> = simulated.alerts.iter().map(|alert| alert.at).collect();
        assert_eq!(at, [ts("2026-12-01T10:02:00Z")]);
        // Ordered b-then-a does not complete a-then-b.
        let reversed = [
            step("b", "h1", "2026-12-01T10:00:00Z"),
            step("a", "h1", "2026-12-01T10:02:00Z"),
        ];
        assert_eq!(total(&correlated(true, None), &[], &reversed), [0, 0]);
        assert_eq!(total(&correlated(false, None), &[], &reversed), [1, 0]);
    }

    #[test]
    fn a_cool_off_silences_one_entity_after_a_correlation_and_ends_exactly() {
        let pair = |host: &str, minute: u32| {
            [
                step("a", host, &format!("2026-12-01T10:{minute:02}:00Z")),
                step("b", host, &format!("2026-12-01T10:{minute:02}:30Z")),
            ]
        };
        let mut rows = Vec::new();
        rows.extend(pair("h1", 0)); // alerts at 10:00:30
        rows.extend(pair("h1", 20)); // 19.5 minutes later: inside a 30m cool-off
        rows.extend(pair("h2", 21)); // another entity: alerts
        rows.extend(pair("h1", 50)); // 10:50:30, exactly 30m after: alerts
        assert_eq!(total(&correlated(false, Some(30)), &[], &rows), [3, 0]);
        assert_eq!(total(&correlated(false, None), &[], &rows), [4, 0]);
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

#[cfg(test)]
mod state_tests {
    use super::*;
    use crate::backtest::alert_model::{Cap, Comparator, Dedup, Past, Suppression, Trigger};

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn two_days() -> Window {
        Window::new(ts("2026-12-01T00:00:00Z"), ts("2026-12-03T00:00:00Z")).unwrap()
    }

    fn run(t: &str) -> Run {
        Run::at(ts(t), Duration::from_mins(10), Duration::ZERO)
    }

    fn daily(model: &AlertModel, runs: &[Run], rows: &[Observation]) -> Vec<u32> {
        simulate(model, runs, rows, &two_days())
            .unwrap()
            .daily
            .as_slice()
            .to_vec()
    }

    fn doc(at: &str, id: &str) -> Observation {
        Observation::new(ts(at)).with_id(id)
    }

    fn gt(threshold: u64) -> Option<Trigger> {
        Some(Trigger {
            comparator: Comparator::Gt,
            threshold,
        })
    }

    fn whole_rule(minutes: u64) -> Option<Suppression> {
        Some(Suppression {
            duration: Duration::from_mins(minutes),
            group_by: Vec::new(),
        })
    }

    #[test]
    fn a_clipped_window_still_buckets_at_utc_midnight() {
        let model = AlertModel::new(Unit::PerEvent);
        let rows = [
            "2026-12-01T06:00:00Z", // the window's first instant
            "2026-12-01T23:59:59Z",
            "2026-12-02T00:00:00Z",
            "2026-12-02T05:59:59Z", // a day after `from` would still be day 0
            "2026-12-02T06:00:00Z",
        ]
        .map(|at| Observation::new(ts(at)));
        let clipped = Window {
            from: ts("2026-12-01T06:00:00Z"),
            to: ts("2026-12-03T00:00:00Z"),
        };
        let simulated = simulate(&model, &[], &rows, &clipped).unwrap();
        assert_eq!(simulated.daily.as_slice(), [2, 3]);
    }

    #[test]
    fn a_window_that_starts_an_hour_before_midnight_has_its_alerts_just_after_in_day_one() {
        let model = AlertModel::new(Unit::PerEvent);
        let rows = [
            "2026-12-01T23:30:00Z",
            "2026-12-01T23:59:59Z",
            "2026-12-02T00:00:00Z",
            "2026-12-02T00:30:00Z",
        ]
        .map(|at| Observation::new(ts(at)));
        let clipped = Window {
            from: ts("2026-12-01T23:00:00Z"),
            to: ts("2026-12-03T00:00:00Z"),
        };
        let simulated = simulate(&model, &[], &rows, &clipped).unwrap();
        assert_eq!(simulated.daily.as_slice(), [2, 2]);
    }

    #[test]
    fn a_document_the_cap_dropped_is_not_seen_and_alerts_in_a_later_run() {
        let model = AlertModel {
            dedup: Dedup::ByDocument,
            cap: Some(Cap {
                n: 2,
                past: Past::Drop,
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows = [
            doc("2026-12-01T09:58:00Z", "d1"),
            doc("2026-12-01T09:59:00Z", "d2"),
            doc("2026-12-01T10:00:00Z", "d3"),
        ];
        let runs = [run("2026-12-01T10:05:00Z"), run("2026-12-01T10:06:00Z")];
        assert_eq!(daily(&model, &runs, &rows), [3, 0]);
        assert_eq!(daily(&model, &runs[..1], &rows), [2, 0]);
    }

    #[test]
    fn a_summarised_document_is_seen_and_does_not_alert_again() {
        let model = AlertModel {
            dedup: Dedup::ByDocument,
            cap: Some(Cap {
                n: 2,
                past: Past::Summary,
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows = [
            doc("2026-12-01T09:58:00Z", "d1"),
            doc("2026-12-01T09:59:00Z", "d2"),
            doc("2026-12-01T10:00:00Z", "d3"),
        ];
        let runs = [run("2026-12-01T10:05:00Z"), run("2026-12-01T10:06:00Z")];
        assert_eq!(daily(&model, &runs, &rows), [2, 0]);
    }

    #[test]
    fn a_folded_alert_goes_through_the_next_runs_suppression() {
        let fold = |suppression| AlertModel {
            cap: Some(Cap {
                n: 2,
                past: Past::Fold,
            }),
            suppression,
            ..AlertModel::new(Unit::PerResult)
        };
        let rows: Vec<_> = (0..5)
            .map(|_| Observation::new(ts("2026-12-01T09:55:00Z")))
            .collect();
        let runs = [run("2026-12-01T10:00:00Z"), run("2026-12-01T10:10:00Z")];
        // Without suppression the carry of 3 raises 2 in the second run.
        assert_eq!(daily(&fold(None), &runs, &rows), [4, 0]);
        // The first run opened the rule's window: the carry is suppressed.
        assert_eq!(daily(&fold(whole_rule(60)), &runs, &rows), [2, 0]);
        // At the window's exact end the carry is raised.
        let late = [run("2026-12-01T10:00:00Z"), run("2026-12-01T11:00:00Z")];
        assert_eq!(daily(&fold(whole_rule(60)), &late, &rows), [4, 0]);
    }

    #[test]
    fn a_folded_alert_that_no_window_covers_is_raised_and_a_covered_group_is_not() {
        let model = AlertModel {
            group_by: vec!["host".into()],
            cap: Some(Cap {
                n: 1,
                past: Past::Fold,
            }),
            suppression: Some(Suppression {
                duration: Duration::from_hours(1),
                group_by: vec!["host".into()],
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let host = |at: &str, host: &str| Observation::new(ts(at)).with_group([host]);
        let rows = [
            host("2026-12-01T09:55:00Z", "a"),
            host("2026-12-01T09:56:00Z", "b"),
            host("2026-12-01T10:05:00Z", "a"),
        ];
        let runs = [run("2026-12-01T10:00:00Z"), run("2026-12-01T10:10:00Z")];
        let simulated = simulate(&model, &runs, &rows, &two_days()).unwrap();
        // `b` was dropped by the cap, so it opened no window: its fold is raised
        // in the second run; the new `a` is suppressed by the first run's.
        let keys: Vec<_> = simulated.alerts.iter().map(|a| a.key.clone()).collect();
        assert_eq!(keys, [vec!["a".to_owned()], vec!["b".to_owned()]]);
    }

    #[test]
    fn the_trigger_is_judged_on_the_raw_count_before_the_deduplication() {
        let per = |unit| AlertModel {
            trigger: gt(2),
            dedup: Dedup::ByDocument,
            group_by: vec!["host".into()],
            ..AlertModel::new(unit)
        };
        let host = |at: &str, id: &str| Observation::new(ts(at)).with_id(id).with_group(["h"]);
        let rows = [
            host("2026-12-01T09:55:00Z", "d1"),
            host("2026-12-01T09:56:00Z", "d2"),
            host("2026-12-01T09:57:00Z", "d3"),
            host("2026-12-01T10:05:00Z", "d4"),
        ];
        // Run one reads d1 to d3 (3 > 2); run two reads d1 to d4 (4 > 2) and
        // d4 is the only new document; run three reads d4 and d3 (2, not > 2).
        let runs = [
            run("2026-12-01T10:00:00Z"),
            Run::at(
                ts("2026-12-01T10:10:00Z"),
                Duration::from_mins(15),
                Duration::ZERO,
            ),
        ];
        assert_eq!(daily(&per(Unit::PerResult), &runs, &rows), [4, 0]);
        // Per group, the group's raw count is judged: 3 > 2 then 4 > 2.
        let simulated = simulate(&per(Unit::PerGroup), &runs, &rows, &two_days()).unwrap();
        assert_eq!(simulated.daily.as_slice(), [2, 0]);
    }

    #[test]
    fn the_trigger_is_judged_before_the_throttle() {
        let model = AlertModel {
            trigger: gt(2),
            group_by: vec!["host".into()],
            suppression: Some(Suppression {
                duration: Duration::from_hours(1),
                group_by: vec!["host".into()],
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows: Vec<_> = (0..3)
            .map(|i| {
                Observation::new(ts("2026-12-01T09:55:00Z") + Duration::from_secs(i))
                    .with_group(["a"])
            })
            .collect();
        // Three results meet `> 2`; the throttle leaves the first.
        assert_eq!(daily(&model, &[run("2026-12-01T10:00:00Z")], &rows), [1, 0]);
        assert_eq!(
            daily(&model, &[run("2026-12-01T10:00:00Z")], &rows[..2]),
            [0, 0]
        );
    }

    #[test]
    fn a_whole_rule_window_opens_only_when_an_alert_is_raised() {
        let model = AlertModel {
            suppression: whole_rule(60),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows = [Observation::new(ts("2026-12-01T10:15:00Z"))];
        // The first run has no result and opens nothing: the second alerts.
        let runs = [run("2026-12-01T10:10:00Z"), run("2026-12-01T10:20:00Z")];
        assert_eq!(daily(&model, &runs, &rows), [1, 0]);
    }

    #[test]
    fn suppressed_runs_do_not_extend_the_window_and_the_exact_end_alerts() {
        let model = AlertModel {
            suppression: whole_rule(60),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows: Vec<_> = ["10:05", "10:35", "10:59", "11:05", "11:35"]
            .iter()
            .map(|time| Observation::new(ts(&format!("2026-12-01T{time}:00Z"))))
            .collect();
        let runs = [
            run("2026-12-01T10:10:00Z"),
            run("2026-12-01T10:40:00Z"),
            run("2026-12-01T11:09:59Z"),
            run("2026-12-01T11:10:00Z"),
            run("2026-12-01T11:40:00Z"),
        ];
        let simulated = simulate(&model, &runs, &rows, &two_days()).unwrap();
        let at: Vec<_> = simulated.alerts.iter().map(|alert| alert.at).collect();
        // 10:10 alerts; 10:40 and 11:09:59 are inside [10:10, 11:10); 11:10, the
        // exact end, alerts and opens the next window, which holds 11:40.
        assert_eq!(at, [ts("2026-12-01T10:10:00Z"), ts("2026-12-01T11:10:00Z")]);
    }

    #[test]
    fn a_folded_document_is_seen_when_carried_and_no_overlapping_run_raises_it_twice() {
        let model = AlertModel {
            dedup: Dedup::ByDocument,
            cap: Some(Cap {
                n: 1,
                past: Past::Fold,
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows = [
            doc("2026-12-01T09:55:00Z", "d1"),
            doc("2026-12-01T09:56:00Z", "d2"),
            doc("2026-12-01T10:01:00Z", "d3"),
        ];
        // Each run reads 10 minutes. Run one raises d1 and carries d2; run two
        // (d1, d2 and d3 in view) raises the carried d2 and carries d3; run
        // three raises d3. Three documents, three alerts.
        let runs = [
            run("2026-12-01T10:00:00Z"),
            run("2026-12-01T10:05:00Z"),
            run("2026-12-01T10:10:00Z"),
        ];
        assert_eq!(daily(&model, &runs, &rows), [3, 0]);
        let simulated = simulate(&model, &runs, &rows, &two_days()).unwrap();
        let at: Vec<_> = simulated.alerts.iter().map(|alert| alert.at).collect();
        assert_eq!(
            at,
            [
                ts("2026-12-01T10:00:00Z"),
                ts("2026-12-01T10:05:00Z"),
                ts("2026-12-01T10:10:00Z"),
            ]
        );
        // By columns, the entity is seen the same way.
        let by_host = AlertModel {
            dedup: Dedup::ByColumns(vec!["host".into()]),
            ..model.clone()
        };
        let hosts = [
            Observation::new(ts("2026-12-01T09:55:00Z")).with_group(["a"]),
            Observation::new(ts("2026-12-01T09:56:00Z")).with_group(["b"]),
        ];
        assert_eq!(daily(&by_host, &runs, &hosts), [2, 0]);
    }

    #[test]
    fn a_dropped_document_is_still_unseen_beside_a_folded_one() {
        let model = |past| AlertModel {
            dedup: Dedup::ByDocument,
            cap: Some(Cap { n: 1, past }),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows = [
            doc("2026-12-01T09:55:00Z", "d1"),
            doc("2026-12-01T09:56:00Z", "d2"),
        ];
        let runs = [run("2026-12-01T10:00:00Z"), run("2026-12-01T10:05:00Z")];
        // Dropped, d2 raised nothing: the overlapping second run alerts it.
        assert_eq!(daily(&model(Past::Drop), &runs, &rows), [2, 0]);
        // Folded, d2 is carried into the second run and raised there, once.
        assert_eq!(daily(&model(Past::Fold), &runs, &rows), [2, 0]);
        // Folded and read by one run only, the carry never finds a later run.
        assert_eq!(daily(&model(Past::Fold), &runs[..1], &rows), [1, 0]);
    }

    #[test]
    fn a_window_that_ends_mid_day_keeps_its_last_calendar_day() {
        let model = AlertModel::new(Unit::PerEvent);
        let rows = [
            "2026-12-01T07:00:00Z",
            "2026-12-02T12:00:00Z",
            "2026-12-03T03:00:00Z",
            "2026-12-03T05:59:59Z",
            "2026-12-03T06:00:00Z", // `to`: outside
        ]
        .map(|at| Observation::new(ts(at)));
        let window = Window {
            from: ts("2026-12-01T06:00:00Z"),
            to: ts("2026-12-03T06:00:00Z"),
        };
        // Three UTC days touched: `days()` is the length of the series (it
        // read 2, a day short of `daily`, before it counted calendar days).
        assert_eq!(window.days(), 3);
        let simulated = simulate(&model, &[], &rows, &window).unwrap();
        assert_eq!(simulated.daily.as_slice(), [1, 1, 2]);
        assert_eq!(simulated.daily.as_slice().len(), window.days() as usize);
        assert_eq!(simulated.alerts.len(), 4);
    }

    #[test]
    fn the_calendar_days_of_a_window_are_counted_at_their_edges() {
        let days = |from: &str, to: &str| {
            calendar_days(&Window {
                from: ts(from),
                to: ts(to),
            })
        };
        assert_eq!(days("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"), 1);
        assert_eq!(days("2026-12-01T00:00:00Z", "2026-12-02T00:00:01Z"), 2);
        assert_eq!(days("2026-12-01T23:59:59Z", "2026-12-02T00:00:00Z"), 1);
        assert_eq!(days("2026-12-01T23:59:59Z", "2026-12-02T00:00:01Z"), 2);
        assert_eq!(days("2026-12-01T06:00:00Z", "2026-12-03T06:00:00Z"), 3);
        assert_eq!(days("2026-12-01T06:00:00Z", "2026-12-01T06:00:00Z"), 0);
        assert_eq!(days("2026-12-02T00:00:00Z", "2026-12-01T00:00:00Z"), 0);
    }

    #[test]
    fn a_group_the_cap_dropped_opens_no_window_and_alerts_in_the_next_run() {
        // `x` takes the run's one place; `a`'s first candidate is dropped, and
        // its second was suppressed behind it, so the group raises nothing in
        // run one (the doc of `Windows::pass`) and nothing blocks run two.
        let model = AlertModel {
            group_by: vec!["host".into()],
            cap: Some(Cap {
                n: 1,
                past: Past::Drop,
            }),
            suppression: Some(Suppression {
                duration: Duration::from_hours(1),
                group_by: vec!["host".into()],
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let host = |at: &str, host: &str| Observation::new(ts(at)).with_group([host]);
        let rows = [
            host("2026-12-01T09:55:00Z", "x"),
            host("2026-12-01T09:56:00Z", "a"),
            host("2026-12-01T09:57:00Z", "a"),
            host("2026-12-01T10:05:00Z", "a"),
        ];
        let runs = [run("2026-12-01T10:00:00Z"), run("2026-12-01T10:10:00Z")];
        let simulated = simulate(&model, &runs, &rows, &two_days()).unwrap();
        let keys: Vec<_> = simulated.alerts.iter().map(|a| a.key.clone()).collect();
        assert_eq!(keys, [vec!["x".to_owned()], vec!["a".to_owned()]]);
    }

    #[test]
    fn a_carried_alert_meets_the_next_runs_suppression_with_dedup_and_passes_or_not() {
        // Documents d1 (host a), d2 (host b) and d3 (host a, new in run two);
        // cap 1 folds. Run one raises d1 (opens a's window) and carries d2.
        // Run two: d2's group has no window, so the carry is raised; d3 is
        // suppressed behind a's window.
        let host = |at: &str, id: &str, host: &str| {
            Observation::new(ts(at)).with_id(id).with_group([host])
        };
        let carried = AlertModel {
            group_by: vec!["host".into()],
            dedup: Dedup::ByDocument,
            cap: Some(Cap {
                n: 1,
                past: Past::Fold,
            }),
            suppression: Some(Suppression {
                duration: Duration::from_hours(1),
                group_by: vec!["host".into()],
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let rows = [
            host("2026-12-01T09:55:00Z", "d1", "a"),
            host("2026-12-01T09:56:00Z", "d2", "b"),
            host("2026-12-01T10:01:00Z", "d3", "a"),
        ];
        let runs = [run("2026-12-01T10:00:00Z"), run("2026-12-01T10:05:00Z")];
        let simulated = simulate(&carried, &runs, &rows, &two_days()).unwrap();
        let keys: Vec<_> = simulated.alerts.iter().map(|a| a.key.clone()).collect();
        assert_eq!(keys, [vec!["a".to_owned()], vec!["b".to_owned()]]);
        // Both of a's documents are in view of run two: the carried d2 is the
        // only alert there, and a re-read of d2 raises nothing further.
        let later = [runs[0], runs[1], run("2026-12-01T10:08:00Z")];
        assert_eq!(daily(&carried, &later, &rows), [2, 0]);
        // A carried alert whose group a window covers is suppressed: the fold
        // counts as raised for the dedup (seen at carry), and the covered
        // group stays quiet however often it is read again.
        let covered = [
            host("2026-12-01T09:55:00Z", "d1", "a"),
            host("2026-12-01T09:56:00Z", "d2", "a"),
        ];
        assert_eq!(daily(&carried, &later, &covered), [1, 0]);
    }

    #[test]
    fn no_state_crosses_simulate_calls() {
        // Each call starts from nothing: a suppression window, a seen
        // document, an open signal and a carried fold of one call are not
        // there for the next (a chunked or fallback replay loses them, which
        // is `state_reset`).
        let one_day = |from: &str, to: &str| Window::new(ts(from), ts(to)).unwrap();
        let day_one = one_day("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        let day_two = one_day("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z");
        let late = ts("2026-12-01T23:50:00Z");
        let early = ts("2026-12-02T00:10:00Z");
        let rows = [
            Observation::new(late).with_id("d").with_group(["a"]),
            Observation::new(early).with_id("d").with_group(["a"]),
        ];
        let models = [
            AlertModel {
                suppression: whole_rule(60),
                ..AlertModel::new(Unit::PerEvent)
            },
            AlertModel {
                dedup: Dedup::ByDocument,
                ..AlertModel::new(Unit::PerEvent)
            },
            AlertModel {
                group_by: vec!["host".into()],
                dedup: Dedup::OpenSignal {
                    keep_alive: Duration::from_hours(1),
                    max_duration: Duration::from_hours(24),
                },
                ..AlertModel::new(Unit::PerEvent)
            },
        ];
        for model in &models {
            let first = simulate(model, &[], &rows, &day_one).unwrap();
            let second = simulate(model, &[], &rows, &day_two).unwrap();
            let alone = simulate(model, &[], &rows, &day_two).unwrap();
            assert_eq!(first.daily.as_slice(), [1], "{:?}", model.dedup);
            assert_eq!(second, alone, "{:?}", model.dedup);
            assert_eq!(second.daily.as_slice(), [1], "{:?}", model.dedup);
        }
        // A fold's carry is lost with the call that made it.
        let fold = AlertModel {
            cap: Some(Cap {
                n: 1,
                past: Past::Fold,
            }),
            ..AlertModel::new(Unit::PerResult)
        };
        let burst = [late, late].map(Observation::new);
        let runs = [run("2026-12-01T23:55:00Z")];
        let first = simulate(&fold, &runs, &burst, &day_one).unwrap();
        assert_eq!(first.daily.as_slice(), [1]);
        let next = simulate(&fold, &[run("2026-12-02T00:05:00Z")], &[], &day_two).unwrap();
        assert_eq!(next.daily.as_slice(), [0]);
    }

    fn signals(keep_alive_min: u64, max_hours: u64) -> AlertModel {
        AlertModel {
            group_by: vec!["host".into()],
            dedup: Dedup::OpenSignal {
                keep_alive: Duration::from_mins(keep_alive_min),
                max_duration: Duration::from_hours(max_hours),
            },
            ..AlertModel::new(Unit::PerEvent)
        }
    }

    fn on(host: &str, at: &str) -> Observation {
        Observation::new(ts(at)).with_group([host])
    }

    #[test]
    fn an_open_signal_counts_signals_and_not_matches_through_the_walk() {
        let rows = [
            on("a", "2026-12-01T10:00:00Z"),
            on("b", "2026-12-01T10:10:00Z"),
            on("a", "2026-12-01T10:30:00Z"),
            on("a", "2026-12-01T11:20:00Z"), // 50 minutes after 10:30: absorbed
            on("a", "2026-12-01T12:30:00Z"), // 70 minutes after 11:20: a new one
        ];
        let simulated = simulate(&signals(60, 24), &[], &rows, &two_days()).unwrap();
        let got: Vec<_> = simulated
            .alerts
            .iter()
            .map(|alert| (alert.at, alert.key.clone()))
            .collect();
        assert_eq!(
            got,
            [
                (ts("2026-12-01T10:00:00Z"), vec!["a".to_owned()]),
                (ts("2026-12-01T10:10:00Z"), vec!["b".to_owned()]),
                (ts("2026-12-01T12:30:00Z"), vec!["a".to_owned()]),
            ]
        );
        assert_eq!(simulated.daily.as_slice(), [3, 0]);
        // Without the signal each match is an alert.
        let plain = AlertModel {
            dedup: Dedup::None,
            ..signals(60, 24)
        };
        assert_eq!(daily(&plain, &[], &rows), [5, 0]);
    }

    #[test]
    fn a_signal_is_counted_on_the_day_it_opened_whatever_it_absorbs_after_midnight() {
        let rows = [
            on("a", "2026-12-01T23:30:00Z"),
            on("a", "2026-12-02T00:10:00Z"), // absorbed: no alert on day two
            on("a", "2026-12-02T01:30:00Z"), // 80 minutes later: day two's
        ];
        assert_eq!(daily(&signals(60, 24), &[], &rows), [1, 1]);
    }

    #[test]
    fn an_open_signal_with_nothing_to_absorb_raises_nothing() {
        assert_eq!(daily(&signals(60, 24), &[], &[]), [0, 0]);
        let runs = [run("2026-12-01T10:00:00Z")];
        assert_eq!(daily(&signals(60, 24), &runs, &[]), [0, 0]);
    }

    #[test]
    fn a_signal_absorbs_the_alerts_of_successive_runs_of_a_scheduled_rule() {
        // A scheduled rule alerting per group in every run, over a rolling
        // read: one signal while it keeps matching.
        let model = AlertModel {
            dedup: Dedup::OpenSignal {
                keep_alive: Duration::from_mins(30),
                max_duration: Duration::from_hours(24),
            },
            group_by: vec!["host".into()],
            ..AlertModel::new(Unit::PerGroup)
        };
        let rows = [
            on("a", "2026-12-01T09:55:00Z"),
            on("a", "2026-12-01T10:05:00Z"),
            on("a", "2026-12-01T10:15:00Z"),
        ];
        let runs = [
            run("2026-12-01T10:00:00Z"),
            run("2026-12-01T10:10:00Z"),
            run("2026-12-01T10:20:00Z"),
            run("2026-12-01T12:00:00Z"),
        ];
        assert_eq!(daily(&model, &runs, &rows), [1, 0]);
    }
}

/// The day kernels against the bodies they replaced, across the ends of time
/// (the proofs, `cargo xtask verify`, are over integers; these hold what they
/// take from `jiff` and what they changed).
#[cfg(test)]
mod proof_tests {
    use super::*;

    const DAY: i64 = 86_400;

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    /// Instants at the ends of time, around the epoch and around midnights,
    /// whole seconds and not, and fractions of a second before the epoch too
    /// (which take their second's sign).
    fn instants() -> Vec<Timestamp> {
        let mut out = vec![Timestamp::MIN, Timestamp::MAX, Timestamp::UNIX_EPOCH];
        for mark in [
            Timestamp::MIN.as_second(),
            0,
            1_764_806_400, // 2025-12-04T00:00:00Z
            Timestamp::MAX.as_second(),
        ] {
            for offset in [-DAY - 1, -1, 0, DAY] {
                for nanos in [0, 1, 500_000_000, -500_000_000] {
                    if let Ok(t) = Timestamp::new(mark.saturating_add(offset), nanos) {
                        out.push(t);
                    }
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// The body `calendar_days` had: the days through `as_second` (which
    /// truncates toward zero), the last instant read as the second before
    /// `to`'s whole second.
    fn old_calendar_days(window: &Window) -> usize {
        if window.to <= window.from {
            return 0;
        }
        let first = window.from.as_second().div_euclid(DAY);
        let last = (window.to.as_second() - 1).div_euclid(DAY);
        usize::try_from(last - first + 1).unwrap_or(usize::MAX)
    }

    /// The body `bucket` had.
    fn old_bucket(alerts: &[Alert], window: &Window) -> Vec<u32> {
        let mut days = vec![0u32; old_calendar_days(window)];
        let first = window.from.as_second().div_euclid(DAY);
        for alert in alerts {
            let day = alert.at.as_second().div_euclid(DAY) - first;
            let Ok(day) = usize::try_from(day) else {
                continue;
            };
            if let Some(count) = days.get_mut(day) {
                *count = count.saturating_add(1);
            }
        }
        days
    }

    /// The series by the floor of each instant's nanoseconds over a day: the
    /// reference the proved `bucket_counts` is held to, written without it.
    fn floor_series(alerts: &[Alert], window: &Window) -> Vec<u32> {
        let day = |t: Timestamp| t.as_nanosecond().div_euclid(86_400_000_000_000);
        if window.to <= window.from {
            return Vec::new();
        }
        let first = day(window.from);
        let last = (window.to.as_nanosecond() - 1).div_euclid(86_400_000_000_000);
        let mut days = vec![0u32; usize::try_from(last - first + 1).unwrap()];
        for alert in alerts {
            if let Ok(at) = usize::try_from(day(alert.at) - first)
                && let Some(count) = days.get_mut(at)
            {
                *count += 1;
            }
        }
        days
    }

    /// An instant the old bodies read as the proved ones do: a whole second,
    /// or after the epoch (`as_second` truncates toward zero, so a fraction of
    /// a second before it was read as the next second's day).
    fn plain(t: Timestamp) -> bool {
        t.subsec_nanosecond() >= 0
    }

    /// Whether `window` ends a fraction of a second past a midnight: where the
    /// old bodies lost the last day.
    fn ends_just_past_a_midnight(window: &Window) -> bool {
        window.to.subsec_nanosecond() > 0 && window.to.as_second().rem_euclid(DAY) == 0
    }

    #[test]
    fn the_series_is_the_floor_days_and_the_old_bodies_in_every_case_but_the_two_they_got_wrong() {
        let all = instants();
        let alerts: Vec<Alert> = all.iter().map(|at| Alert::new(*at)).collect();
        let plain_alerts: Vec<Alert> = alerts.iter().filter(|a| plain(a.at)).cloned().collect();
        for from in &all {
            for to in &all {
                let window = Window {
                    from: *from,
                    to: *to,
                };
                let want = floor_series(&alerts, &window);
                let (new, new_series) = (calendar_days(&window), bucket(&alerts, &window));
                assert_eq!(new, want.len(), "{from} {to}");
                assert!(new_series.as_slice() == want.as_slice(), "{from} {to}");
                // The old bodies agree wherever they read every instant as the
                // proved ones do: a plain `from`, a plain `to` and plain alerts
                // (the grid's alerts are the instants, so a window with a
                // fractional pre-1970 instant anywhere in the grid is not
                // compared by series, only by its days), and not an end just past
                // a midnight.
                let old = old_calendar_days(&window);
                if plain(*from) && plain(*to) && !ends_just_past_a_midnight(&window) {
                    assert_eq!(new, old, "{from} {to}");
                    assert!(
                        bucket(&plain_alerts, &window).as_slice()
                            == old_bucket(&plain_alerts, &window).as_slice(),
                        "{from} {to}"
                    );
                }
                if ends_just_past_a_midnight(&window) && to > from && plain(*from) {
                    // Only the last day was lost, and its alerts with it.
                    assert_eq!(new, old + 1, "{from} {to}");
                    let (new_plain, old_plain) = (
                        bucket(&plain_alerts, &window),
                        old_bucket(&plain_alerts, &window),
                    );
                    assert!(
                        new_plain.as_slice()[..old].to_vec() == old_plain,
                        "{from} {to}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_fractional_instant_before_the_epoch_is_on_the_day_it_floors_to() {
        // Half a second before 1970 is on 1969-12-31 (it was read as the 1st).
        let window = Window {
            from: ts("1969-12-31T00:00:00Z"),
            to: ts("1970-01-02T00:00:00Z"),
        };
        let before = Timestamp::new(0, 0).unwrap() - Duration::from_millis(500);
        assert_eq!(before.subsec_nanosecond(), -500_000_000);
        let alerts = [Alert::new(before), Alert::new(ts("1970-01-01T00:00:00Z"))];
        assert_eq!(bucket(&alerts, &window).as_slice(), [1, 1]);
        assert_eq!(old_bucket(&alerts, &window), [0, 2]);
        // A `from` just before the epoch starts its series on the day before it.
        let from = Window {
            from: before,
            to: ts("1970-01-02T00:00:00Z"),
        };
        assert_eq!(calendar_days(&from), 3 - 1);
        assert_eq!(old_calendar_days(&from), 2 - 1);
    }

    #[test]
    fn an_alert_in_the_last_fraction_of_a_second_before_a_midnight_end_is_counted() {
        // `to` is half a second past midnight: an alert in `[00:00:00, 00:00:00.5)`
        // is in the window, on its last day, and was dropped.
        let window = Window {
            from: ts("2026-12-01T00:00:00Z"),
            to: ts("2026-12-02T00:00:00.5Z"),
        };
        assert_eq!(calendar_days(&window), 2);
        let alerts = [
            Alert::new(ts("2026-12-01T12:00:00Z")),
            Alert::new(ts("2026-12-02T00:00:00.2Z")),
        ];
        assert_eq!(bucket(&alerts, &window).as_slice(), [1, 1]);
        // A window that is shorter than a second still has its one day.
        let short = Window {
            from: ts("2026-12-02T00:00:00.1Z"),
            to: ts("2026-12-02T00:00:00.9Z"),
        };
        assert_eq!(calendar_days(&short), 1);
    }

    #[test]
    fn every_alert_in_the_window_is_on_a_day_of_the_series() {
        let all = instants();
        let alerts: Vec<Alert> = all.iter().map(|at| Alert::new(*at)).collect();
        for from in &all {
            for to in all.iter().filter(|to| *to > from) {
                let window = Window {
                    from: *from,
                    to: *to,
                };
                if window.days() > 5_000 {
                    // The ends of time are the other test's; a series of millions of
                    // days per pair is slow.
                    continue;
                }
                let series = bucket(&alerts, &window);
                let inside = alerts.iter().filter(|a| window.contains(a.at)).count();
                let counted: u64 = series.as_slice().iter().map(|n| u64::from(*n)).sum();
                // The series counts the alerts on the window's days, which include
                // every alert in `[from, to)`.
                assert!(counted >= inside as u64, "{from} {to}");
            }
        }
    }

    #[test]
    fn a_day_counts_each_alert_on_it() {
        let window = Window {
            from: ts("2026-12-01T00:00:00Z"),
            to: ts("2026-12-02T00:00:00Z"),
        };
        let alerts = vec![Alert::new(ts("2026-12-01T01:00:00Z")); 5];
        assert_eq!(bucket(&alerts, &window).as_slice(), [5]);
    }
}
