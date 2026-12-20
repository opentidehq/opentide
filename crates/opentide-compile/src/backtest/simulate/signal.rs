//! Open signals: deduplication by an open signal with a keep-alive and a
//! maximum duration (`specs/backtest.md`, The alert model: deduplication;
//! Platforms: Datadog `signal.keep_alive`, `signal.max_duration`).
//!
//! A signal is open per group: the alert's `key`, which is the values of the
//! model's `group_by`. For Datadog the extractor (04c, and the backtester 11i)
//! MUST put `signal.group_by` there, not `detection.group_by`: the signal's
//! group is what decides which matches share a signal. A cap's summary alert
//! has an empty key, so it falls in the group of the whole rule. A
//! match opens a signal when none is open for its group; a match that arrives
//! while one is open is absorbed into it and keeps it alive; a match after it
//! closed opens a new one. What is counted is the signals, not the matches.
//!
//! The vendor's rule at the boundaries is not documented, so the model is the
//! same as suppression's (`suppress.rs`): a span ends exactly at its end, and a
//! match **at** the end opens a new signal **(unverified)**: Datadog documents
//! the two durations and not the instant they pass at.

use std::collections::BTreeMap;
use std::time::Duration;

use jiff::Timestamp;
use vstd::prelude::*;

use super::SimError;
use crate::backtest::alert_model::{AlertModel, Dedup};
use crate::backtest::observation::Alert;
use crate::backtest::window::MAX_NANOS;
#[cfg(verus_keep_ghost)]
use crate::backtest::window::MIN_NANOS;

/// The signals `model` opens for `candidates`, one alert each, raised at the
/// time of the first match: the alerts of the groups, in order of time.
///
/// A signal starts at its first match, `start`, and its last absorbed match is
/// `last`. It closes at
///
/// ```text
/// end = min(last + keep_alive, start + max_duration)
/// ```
///
/// so `keep_alive` extends it from the last match, `max_duration` caps it from
/// the first, and a match at `t` is absorbed when `t < end`: at `end` itself it
/// opens a new signal. A `keep_alive` of zero absorbs nothing, one that
/// overflows the clock never closes the signal.
///
/// A model whose deduplication is not [`Dedup::OpenSignal`] has nothing to
/// absorb: `candidates` come back as they are. The input is read in order of
/// time (ties keep their order), whatever order it is given in; groups are
/// independent, and the walk keeps them in a `BTreeMap`, so no hash order
/// reaches the output.
///
/// It cannot fail today; the `Result` is the stub's signature (`simulate`
/// calls it with `?`).
pub fn open_signals(model: &AlertModel, candidates: &[Alert]) -> Result<Vec<Alert>, SimError> {
    let Dedup::OpenSignal {
        keep_alive,
        max_duration,
    } = &model.dedup
    else {
        return Ok(candidates.to_vec());
    };
    let mut ordered: Vec<&Alert> = candidates.iter().collect();
    ordered.sort_by_key(|alert| alert.at);

    let mut open: BTreeMap<&[String], Open> = BTreeMap::new();
    let mut signals = Vec::new();
    for alert in ordered {
        let absorbed = open
            .get_mut(alert.key.as_slice())
            .filter(|signal| signal.absorbs(alert.at, *keep_alive, *max_duration))
            .map(|signal| signal.last = alert.at)
            .is_some();
        if !absorbed {
            open.insert(
                alert.key.as_slice(),
                Open {
                    start: alert.at,
                    last: alert.at,
                },
            );
            signals.push(alert.clone());
        }
    }
    Ok(signals)
}

/// `t` plus `by` nanoseconds, the latest instant when the sum is past it:
/// `min(t + by, MAX)` in exact arithmetic, for any `by`.
#[expect(
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "Verus reasons about `as`; each cast is proved to keep its value"
)]
#[verus_spec(r =>
    requires
        MIN_NANOS <= t <= MAX_NANOS,
    ensures
        r == if t + by as int > MAX_NANOS as int { MAX_NANOS as int } else { t + by as int },
        t <= r <= MAX_NANOS,
)]
pub(crate) fn add_saturating(t: i128, by: u128) -> i128 {
    if by > (MAX_NANOS - t) as u128 {
        MAX_NANOS
    } else {
        t + by as i128
    }
}

/// When an open signal closes, in nanoseconds since the epoch:
/// `min(last + keep_alive, start + max_duration)`, each sum past the clock's
/// end being the end of time. Proved: exactly that, in exact arithmetic with
/// the sums capped at `MAX_NANOS`, for any durations.
#[verus_spec(r =>
    requires
        MIN_NANOS <= start <= MAX_NANOS,
        MIN_NANOS <= last <= MAX_NANOS,
    ensures
        ({
            let alive = vstd::math::min(last + keep_alive as int, MAX_NANOS as int);
            let longest = vstd::math::min(start + max_duration as int, MAX_NANOS as int);
            r == vstd::math::min(alive, longest)
        }),
        r <= MAX_NANOS,
)]
pub(crate) fn end_nanos(start: i128, last: i128, keep_alive: u128, max_duration: u128) -> i128 {
    let alive = add_saturating(last, keep_alive);
    let longest = add_saturating(start, max_duration);
    if alive < longest { alive } else { longest }
}

/// Whether a match at `at` is absorbed by the open signal: iff it is before
/// the signal's end (`at < end`), so a match at the end opens a new one.
#[verus_spec(b =>
    requires
        MIN_NANOS <= start <= MAX_NANOS,
        MIN_NANOS <= last <= MAX_NANOS,
    ensures
        b == (at < vstd::math::min(
            vstd::math::min(last + keep_alive as int, MAX_NANOS as int),
            vstd::math::min(start + max_duration as int, MAX_NANOS as int),
        )),
)]
pub(crate) fn absorbed(
    at: i128,
    start: i128,
    last: i128,
    keep_alive: u128,
    max_duration: u128,
) -> bool {
    at < end_nanos(start, last, keep_alive, max_duration)
}

/// A signal that may still be open.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Open {
    /// Its first match.
    start: Timestamp,
    /// Its latest match.
    last: Timestamp,
}

impl Open {
    /// When it closes: `min(last + keep_alive, start + max_duration)`; a sum
    /// past the clock's end is the end of time.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "`absorbs` decides; the tests read the end itself")
    )]
    fn end(&self, keep_alive: Duration, max_duration: Duration) -> Timestamp {
        // The key is in `jiff`'s range, so `from_nanosecond` always takes it.
        Timestamp::from_nanosecond(end_nanos(
            self.start.as_nanosecond(),
            self.last.as_nanosecond(),
            keep_alive.as_nanos(),
            max_duration.as_nanos(),
        ))
        .unwrap_or(Timestamp::MAX)
    }

    /// Whether a match at `at` is absorbed: it is before [`Open::end`].
    fn absorbs(&self, at: Timestamp, keep_alive: Duration, max_duration: Duration) -> bool {
        absorbed(
            at.as_nanosecond(),
            self.start.as_nanosecond(),
            self.last.as_nanosecond(),
            keep_alive.as_nanos(),
            max_duration.as_nanos(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    const T0: &str = "2026-12-01T00:00:00Z";

    /// `T0` plus `seconds`.
    fn at(seconds: u64) -> Timestamp {
        ts(T0) + Duration::from_secs(seconds)
    }

    const MIN: u64 = 60;
    const HOUR: u64 = 3_600;
    const DAY: u64 = 86_400;

    fn model(keep_alive: u64, max_duration: u64) -> AlertModel {
        AlertModel {
            dedup: Dedup::OpenSignal {
                keep_alive: Duration::from_secs(keep_alive),
                max_duration: Duration::from_secs(max_duration),
            },
            ..AlertModel::default()
        }
    }

    fn matches(seconds: &[u64]) -> Vec<Alert> {
        seconds.iter().map(|s| Alert::new(at(*s))).collect()
    }

    fn keyed(seconds: u64, key: &str) -> Alert {
        Alert {
            at: at(seconds),
            key: vec![key.to_owned()],
        }
    }

    /// When each signal opened.
    fn opened(model: &AlertModel, input: &[Alert]) -> Vec<Timestamp> {
        open_signals(model, input)
            .unwrap()
            .iter()
            .map(|alert| alert.at)
            .collect()
    }

    #[test]
    fn a_model_without_an_open_signal_returns_its_candidates_untouched() {
        let input = matches(&[0, 0, 5]);
        for dedup in [
            Dedup::None,
            Dedup::ByDocument,
            Dedup::ByColumns(vec!["host".into()]),
        ] {
            let model = AlertModel {
                dedup,
                ..AlertModel::default()
            };
            assert_eq!(open_signals(&model, &input), Ok(input.clone()));
        }
    }

    #[test]
    fn no_match_opens_no_signal() {
        assert_eq!(open_signals(&model(HOUR, DAY), &[]), Ok(Vec::new()));
    }

    #[test]
    fn one_match_opens_one_signal_at_its_time() {
        assert_eq!(opened(&model(HOUR, DAY), &matches(&[90])), [at(90)]);
    }

    #[test]
    fn a_signal_ends_at_the_last_match_plus_keep_alive_until_the_maximum() {
        let signal = |last: u64| Open {
            start: at(0),
            last: at(last),
        };
        let (keep_alive, max) = (Duration::from_secs(HOUR), Duration::from_secs(DAY));
        // One match: start + keep_alive.
        assert_eq!(signal(0).end(keep_alive, max), at(HOUR));
        // Two matches, 40 minutes apart: the last one's keep-alive.
        assert_eq!(signal(40 * MIN).end(keep_alive, max), at(100 * MIN));
        // max / keep_alive + 1 = 25 matches, each 59 minutes after the one
        // before: the last at 24 * 59 minutes keeps it alive past the maximum,
        // so the maximum ends it.
        let last = (DAY / HOUR) * 59 * MIN;
        assert_eq!(signal(last).end(keep_alive, max), at(DAY));
        // One second before the keep-alive would reach the maximum, and at it.
        assert_eq!(signal(DAY - HOUR - 1).end(keep_alive, max), at(DAY - 1));
        assert_eq!(signal(DAY - HOUR).end(keep_alive, max), at(DAY));
        assert_eq!(signal(DAY - HOUR + 1).end(keep_alive, max), at(DAY));
    }

    #[test]
    fn a_signal_past_the_clock_never_closes() {
        let signal = Open {
            start: Timestamp::MAX - Duration::from_secs(10),
            last: Timestamp::MAX - Duration::from_secs(10),
        };
        assert_eq!(
            signal.end(Duration::from_secs(60), Duration::from_secs(60)),
            Timestamp::MAX
        );
        let early = Open {
            start: at(0),
            last: at(0),
        };
        assert_eq!(early.end(Duration::MAX, Duration::MAX), Timestamp::MAX);
        assert_eq!(
            early.end(Duration::MAX, Duration::from_secs(HOUR)),
            at(HOUR)
        );
        assert_eq!(
            early.end(Duration::from_secs(HOUR), Duration::MAX),
            at(HOUR)
        );
    }

    #[test]
    fn matches_within_the_keep_alive_extend_one_signal() {
        // 50 minutes apart: each is inside the one before's hour, though the
        // third is 100 minutes after the first.
        let input = matches(&[0, 50 * MIN, 100 * MIN]);
        assert_eq!(opened(&model(HOUR, DAY), &input), [at(0)]);
        // A keep-alive counted from the first match only would open a second.
        assert_eq!(opened(&model(HOUR, DAY), &matches(&[0, 50 * MIN])).len(), 1);
    }

    #[test]
    fn a_match_one_second_inside_the_keep_alive_is_absorbed() {
        assert_eq!(opened(&model(HOUR, DAY), &matches(&[0, HOUR - 1])), [at(0)]);
    }

    #[test]
    fn a_match_exactly_at_the_keep_alive_opens_a_new_signal() {
        assert_eq!(
            opened(&model(HOUR, DAY), &matches(&[0, HOUR])),
            [at(0), at(HOUR)]
        );
    }

    #[test]
    fn a_match_one_second_past_the_keep_alive_opens_a_new_signal() {
        assert_eq!(
            opened(&model(HOUR, DAY), &matches(&[0, HOUR + 1])),
            [at(0), at(HOUR + 1)]
        );
    }

    #[test]
    fn the_keep_alive_runs_from_the_last_absorbed_match_not_the_first() {
        // 0, 30m, 80m: 80m is 50m after the last absorbed match, 80m after the
        // first. Then 140m: 60m after 80m, so a new signal.
        assert_eq!(
            opened(
                &model(HOUR, DAY),
                &matches(&[0, 30 * MIN, 80 * MIN, 140 * MIN])
            ),
            [at(0), at(140 * MIN)]
        );
    }

    #[test]
    fn a_burst_longer_than_the_maximum_is_cut_into_signals() {
        // A match every 30 minutes for 7 hours, keep-alive 1h, maximum 3h:
        // signals at 0h, 3h and 6h (a match exactly at the maximum opens one).
        let burst: Vec<u64> = (0..=14).map(|k| k * 30 * MIN).collect();
        assert_eq!(
            opened(&model(HOUR, 3 * HOUR), &matches(&burst)),
            [at(0), at(3 * HOUR), at(6 * HOUR)]
        );
    }

    #[test]
    fn a_match_one_second_inside_the_maximum_is_absorbed_and_at_it_is_not() {
        // Keep-alive far longer than the maximum, so only the maximum cuts.
        let model = model(2 * DAY, DAY);
        assert_eq!(opened(&model, &matches(&[0, DAY - 1])), [at(0)]);
        assert_eq!(opened(&model, &matches(&[0, DAY])), [at(0), at(DAY)]);
        assert_eq!(
            opened(&model, &matches(&[0, DAY + 1])),
            [at(0), at(DAY + 1)]
        );
    }

    #[test]
    fn the_maximum_runs_from_the_first_match_and_a_later_match_does_not_move_it() {
        // 0, 20h, 40h with a 1d keep-alive and a 1d maximum: 20h is absorbed
        // and keeps it alive to 44h, but the maximum closes it at 24h.
        assert_eq!(
            opened(&model(DAY, DAY), &matches(&[0, 20 * HOUR, 40 * HOUR])),
            [at(0), at(40 * HOUR)]
        );
    }

    #[test]
    fn a_new_signal_after_a_cut_has_its_own_maximum() {
        // Cut at 1h; the signal opened at 1h runs to 2h.
        assert_eq!(
            opened(
                &model(DAY, HOUR),
                &matches(&[0, HOUR, 2 * HOUR - 1, 2 * HOUR])
            ),
            [at(0), at(HOUR), at(2 * HOUR)]
        );
    }

    #[test]
    fn a_zero_keep_alive_absorbs_nothing_not_even_a_match_at_the_same_second() {
        assert_eq!(opened(&model(0, DAY), &matches(&[5, 5, 6])).len(), 3);
    }

    #[test]
    fn a_zero_maximum_absorbs_nothing() {
        assert_eq!(opened(&model(HOUR, 0), &matches(&[5, 5, 6])).len(), 3);
    }

    #[test]
    fn matches_at_one_second_share_a_signal() {
        assert_eq!(opened(&model(HOUR, DAY), &matches(&[5, 5, 5])), [at(5)]);
    }

    #[test]
    fn a_keep_alive_that_overflows_the_clock_never_closes() {
        assert_eq!(
            opened(
                &AlertModel {
                    dedup: Dedup::OpenSignal {
                        keep_alive: Duration::MAX,
                        max_duration: Duration::MAX,
                    },
                    ..AlertModel::default()
                },
                &matches(&[0, 10 * DAY, 400 * DAY])
            ),
            [at(0)]
        );
    }

    #[test]
    fn groups_are_independent_and_interleaved_groups_keep_their_own_state() {
        let input = [
            keyed(0, "a"),
            keyed(10 * MIN, "b"),
            keyed(30 * MIN, "a"),
            keyed(HOUR, "a"),
            keyed(HOUR + 5 * MIN, "b"),
            keyed(2 * HOUR, "a"),
        ];
        // a: 0, 30m, 60m (absorbed: 30m + 1h), then 2h (60m after 60m: new).
        // b: 10m, then 65m (55m after: absorbed).
        let got: Vec<_> = open_signals(&model(HOUR, DAY), &input)
            .unwrap()
            .into_iter()
            .map(|alert| (alert.at, alert.key))
            .collect();
        assert_eq!(
            got,
            [
                (at(0), vec!["a".to_owned()]),
                (at(10 * MIN), vec!["b".to_owned()]),
                (at(2 * HOUR), vec!["a".to_owned()]),
            ]
        );
    }

    #[test]
    fn a_group_never_extends_another_groups_signal() {
        let input = [
            keyed(0, "a"),
            keyed(50 * MIN, "b"),
            keyed(HOUR + 10 * MIN, "a"),
        ];
        assert_eq!(
            opened(&model(HOUR, DAY), &input),
            [at(0), at(50 * MIN), at(HOUR + 10 * MIN)]
        );
    }

    #[test]
    fn the_whole_rule_and_a_group_with_an_empty_value_are_two_groups() {
        let input = [Alert::new(at(0)), keyed(10, ""), Alert::new(at(20))];
        // `[]` and `[""]` are different keys: the whole rule's alerts and a
        // group whose value is empty do not share a signal.
        assert_eq!(opened(&model(HOUR, DAY), &input), [at(0), at(10)]);
    }

    #[test]
    fn input_out_of_order_is_read_in_order_of_time() {
        let forward = matches(&[0, 30 * MIN, HOUR, 3 * HOUR]);
        let mut backward = forward.clone();
        backward.reverse();
        assert_eq!(
            open_signals(&model(HOUR, DAY), &backward),
            open_signals(&model(HOUR, DAY), &forward)
        );
        assert_eq!(opened(&model(HOUR, DAY), &backward), [at(0), at(3 * HOUR)]);
    }

    #[test]
    fn a_signal_is_the_alert_that_opened_it_not_one_that_it_absorbed() {
        let input = [keyed(0, "a"), keyed(10, "a")];
        assert_eq!(
            open_signals(&model(HOUR, DAY), &input),
            Ok(vec![keyed(0, "a")])
        );
    }

    #[test]
    fn counting_signals_not_matches_a_noisy_group_counts_once_per_burst() {
        // 100 matches a minute apart for an hour and 40 minutes, then a gap of
        // an hour, then 5 more: two signals however many matches.
        let mut input: Vec<u64> = (0..100).map(|k| k * MIN).collect();
        input.extend((0..5).map(|k| 99 * MIN + HOUR + k * MIN));
        assert_eq!(opened(&model(HOUR, DAY), &matches(&input)).len(), 2);
    }

    // ---- The end, against the body it had before the proof ----

    /// The body `Open::end` had.
    fn old_end(open: &Open, keep_alive: Duration, max_duration: Duration) -> Timestamp {
        let alive = open.last.checked_add(keep_alive).unwrap_or(Timestamp::MAX);
        let longest = open
            .start
            .checked_add(max_duration)
            .unwrap_or(Timestamp::MAX);
        alive.min(longest)
    }

    fn instants() -> Vec<Timestamp> {
        let mut out = vec![Timestamp::MIN, Timestamp::MAX, Timestamp::UNIX_EPOCH];
        for mark in [
            Timestamp::MIN.as_second(),
            0,
            1_764_806_400,
            Timestamp::MAX.as_second(),
        ] {
            for offset in [-3_601, -1, 0, 1, 3_600] {
                for nanos in [0, 1, 999_999_999] {
                    let second = mark.saturating_add(offset);
                    let nanos = if second < 0 { 0 } else { nanos };
                    if let Ok(t) = Timestamp::new(second, nanos) {
                        out.push(t);
                    }
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    fn durations() -> [Duration; 8] {
        [
            Duration::ZERO,
            Duration::from_nanos(1),
            Duration::from_secs(1),
            Duration::from_hours(1),
            Duration::from_hours(24),
            Duration::from_secs(400_000_000_000),
            Duration::from_secs(u64::MAX),
            Duration::MAX,
        ]
    }

    #[test]
    fn an_end_is_what_it_was_before_the_proof_across_the_ends_of_time() {
        let all = instants();
        for start in &all {
            for last in all.iter().filter(|last| *last >= start) {
                let open = Open {
                    start: *start,
                    last: *last,
                };
                for keep_alive in durations() {
                    for max in durations() {
                        let end = open.end(keep_alive, max);
                        assert_eq!(end, old_end(&open, keep_alive, max), "{start} {last}");
                        // Absorbed exactly when strictly before the end.
                        for at in &all {
                            assert_eq!(open.absorbs(*at, keep_alive, max), *at < end, "{at}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_match_at_the_end_is_not_absorbed_and_one_a_nanosecond_before_is() {
        let open = Open {
            start: at(0),
            last: at(0),
        };
        let (ka, max) = (Duration::from_hours(1), Duration::from_hours(24));
        let end = open.end(ka, max);
        assert_eq!(end, at(HOUR));
        assert!(!open.absorbs(end, ka, max));
        assert!(open.absorbs(end - Duration::from_nanos(1), ka, max));
        assert!(!open.absorbs(end + Duration::from_nanos(1), ka, max));
    }
}
