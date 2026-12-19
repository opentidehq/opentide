//! Tiling a span into the chunks a platform's limits allow.

use std::time::Duration;

use jiff::Timestamp;

use crate::connector::TimeWindow;

/// Nanoseconds in a UTC day.
pub(super) const DAY_NANOS: i128 = 86_400_000_000_000;

/// `nanos` since the epoch as a timestamp, the nearest bound when out of range.
pub(super) fn instant(nanos: i128) -> Timestamp {
    Timestamp::from_nanosecond(nanos).unwrap_or(if nanos.is_negative() {
        Timestamp::MIN
    } else {
        Timestamp::MAX
    })
}

/// `t` moved back by `by`, the earliest instant when that is out of range.
pub(super) fn back(t: Timestamp, by: Duration) -> Timestamp {
    t.checked_sub(by).unwrap_or(Timestamp::MIN)
}

/// `d` in nanoseconds, saturating.
pub(super) fn nanos(d: Duration) -> i128 {
    i128::try_from(d.as_nanos()).unwrap_or(i128::MAX)
}

/// The time from `earlier` to `later`; zero when `later` is not after it.
pub(super) fn since(later: Timestamp, earlier: Timestamp) -> Duration {
    let nanos = later.as_nanosecond() - earlier.as_nanosecond();
    if nanos <= 0 {
        return Duration::ZERO;
    }
    let seconds = u64::try_from(nanos / 1_000_000_000).unwrap_or(u64::MAX);
    let sub = u32::try_from(nanos % 1_000_000_000).unwrap_or(0);
    Duration::new(seconds, sub)
}

/// The most chunks any span is cut into: past it the plan sends none and says
/// so, rather than allocate for a span that a platform's limits cut too fine.
pub(super) const MAX_CHUNKS: usize = 1_000_000;

/// How many chunks of `step` (more than zero) nanoseconds `[from, to)` (a
/// span of more than zero) takes, when none is cut short: the last one
/// included.
fn whole_chunks(from: i128, to: i128, step: i128) -> u128 {
    (to - from).cast_unsigned().div_ceil(step.cast_unsigned())
}

/// `[start, end)` cut into chunks of at most `len`, in order, with no gap and no
/// overlap: the first starts at `start`, each starts where the one before ends,
/// the last ends at `end`. `None` when that takes more than `max` chunks, which
/// is decided before anything is allocated.
///
/// A `len` of a day or more is rounded down to whole days and the cuts fall on
/// UTC midnights (the first chunk is short when `start` is not one), so the
/// cache and `daily` align. A shorter `len` cuts every `len` from `start`, or,
/// with `midnights`, from each UTC midnight (so that no chunk crosses one and a
/// platform's call windows are the same on every day). A zero `len` is one
/// chunk. An empty or reversed span has no chunks.
///
/// The tiling is held by the property tests; Verus rule 1 would apply, but the
/// loop's bound arithmetic on timestamps is not worth a proof here.
pub(super) fn tile(
    start: Timestamp,
    end: Timestamp,
    len: Duration,
    midnights: bool,
    max: usize,
) -> Option<Vec<TimeWindow>> {
    let (from, to) = (start.as_nanosecond(), end.as_nanosecond());
    if from >= to {
        return Some(Vec::new());
    }
    let mut step = nanos(len);
    if step <= 0 {
        step = to - from;
    }
    let by_days = step >= DAY_NANOS;
    if by_days {
        step -= step % DAY_NANOS;
    }
    // More than `max` is refused before one is built.
    if whole_chunks(from, to, step) > u128::try_from(max).unwrap_or(u128::MAX) {
        return None;
    }
    let mut chunks = Vec::new();
    let mut at = from;
    while at < to {
        let next = if by_days {
            if at.rem_euclid(DAY_NANOS) == 0 {
                at.saturating_add(step)
            } else {
                (at.div_euclid(DAY_NANOS) + 1) * DAY_NANOS
            }
        } else if midnights {
            let day = at.div_euclid(DAY_NANOS) * DAY_NANOS;
            let k = (at - day).div_euclid(step);
            (day + (k + 1) * step).min(day + DAY_NANOS)
        } else {
            at.saturating_add(step)
        };
        let next = next.min(to);
        if chunks.len() >= max {
            return None;
        }
        chunks.push(TimeWindow {
            start: instant(at),
            end: instant(next),
        });
        at = next;
    }
    Some(chunks)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `tile` with no midnights and no bound.
    fn tile(start: Timestamp, end: Timestamp, len: Duration) -> Vec<TimeWindow> {
        super::tile(start, end, len, false, usize::MAX).unwrap()
    }

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    #[test]
    fn an_instant_is_the_nanosecond_and_the_nearest_bound_when_out_of_range() {
        assert_eq!(instant(0), Timestamp::UNIX_EPOCH);
        assert_eq!(instant(-1).as_nanosecond(), -1);
        assert_eq!(instant(DAY_NANOS), ts("1970-01-02T00:00:00Z"));
        assert_eq!(instant(i128::MAX), Timestamp::MAX);
        assert_eq!(instant(i128::MIN), Timestamp::MIN);
        // one nanosecond past either bound
        assert_eq!(instant(Timestamp::MAX.as_nanosecond() + 1), Timestamp::MAX);
        assert_eq!(instant(Timestamp::MIN.as_nanosecond() - 1), Timestamp::MIN);
    }

    fn bounds(chunks: &[TimeWindow]) -> Vec<(String, String)> {
        chunks
            .iter()
            .map(|c| (c.start.to_string(), c.end.to_string()))
            .collect()
    }

    fn assert_tiles(chunks: &[TimeWindow], start: Timestamp, end: Timestamp, longest: Duration) {
        assert_eq!(chunks.first().unwrap().start, start);
        assert_eq!(chunks.last().unwrap().end, end);
        for pair in chunks.windows(2) {
            assert_eq!(pair[0].end, pair[1].start, "gap or overlap");
        }
        for chunk in chunks {
            assert!(chunk.start < chunk.end, "empty chunk");
            assert!(since(chunk.end, chunk.start) <= longest, "chunk too long");
        }
    }

    #[test]
    fn a_span_of_whole_days_is_cut_at_midnights() {
        let chunks = tile(
            ts("2026-12-01T00:00:00Z"),
            ts("2026-12-04T00:00:00Z"),
            Duration::from_hours(24),
        );
        assert_eq!(
            bounds(&chunks),
            [
                ("2026-12-01T00:00:00Z".into(), "2026-12-02T00:00:00Z".into()),
                ("2026-12-02T00:00:00Z".into(), "2026-12-03T00:00:00Z".into()),
                ("2026-12-03T00:00:00Z".into(), "2026-12-04T00:00:00Z".into()),
            ]
        );
    }

    #[test]
    fn a_start_inside_a_day_gets_a_short_first_chunk_then_whole_days() {
        let chunks = tile(
            ts("2026-11-30T22:30:00Z"),
            ts("2026-12-03T00:00:00Z"),
            Duration::from_hours(24),
        );
        assert_eq!(
            bounds(&chunks),
            [
                ("2026-11-30T22:30:00Z".into(), "2026-12-01T00:00:00Z".into()),
                ("2026-12-01T00:00:00Z".into(), "2026-12-02T00:00:00Z".into()),
                ("2026-12-02T00:00:00Z".into(), "2026-12-03T00:00:00Z".into()),
            ]
        );
    }

    #[test]
    fn a_length_of_days_is_rounded_down_to_whole_days() {
        let chunks = tile(
            ts("2026-12-01T00:00:00Z"),
            ts("2026-12-06T00:00:00Z"),
            Duration::from_hours(60),
        );
        assert_eq!(chunks.len(), 3);
        assert_eq!(chunks[0].end, ts("2026-12-03T00:00:00Z"));
        assert_eq!(chunks[1].end, ts("2026-12-05T00:00:00Z"));
        assert_eq!(chunks[2].end, ts("2026-12-06T00:00:00Z"));
    }

    #[test]
    fn a_length_under_a_day_cuts_from_the_start_without_alignment() {
        let chunks = tile(
            ts("2026-12-01T00:20:00Z"),
            ts("2026-12-01T03:00:00Z"),
            Duration::from_hours(1),
        );
        assert_eq!(
            bounds(&chunks),
            [
                ("2026-12-01T00:20:00Z".into(), "2026-12-01T01:20:00Z".into()),
                ("2026-12-01T01:20:00Z".into(), "2026-12-01T02:20:00Z".into()),
                ("2026-12-01T02:20:00Z".into(), "2026-12-01T03:00:00Z".into()),
            ]
        );
    }

    #[test]
    fn a_span_of_exactly_one_chunk_is_one_chunk_and_one_more_second_is_two() {
        let start = ts("2026-12-01T00:00:00Z");
        let day = Duration::from_hours(24);
        assert_eq!(tile(start, ts("2026-12-02T00:00:00Z"), day).len(), 1);
        assert_eq!(tile(start, ts("2026-12-02T00:00:01Z"), day).len(), 2);
    }

    #[test]
    fn a_zero_length_is_one_chunk() {
        let chunks = tile(
            ts("2026-12-01T00:00:00Z"),
            ts("2026-12-03T00:00:00Z"),
            Duration::ZERO,
        );
        assert_eq!(chunks.len(), 1);
    }

    #[test]
    fn a_zero_length_is_the_whole_span_even_across_a_midnight_and_a_short_one() {
        // The span is the step: a short span that crosses a midnight is not
        // cut there, as a step of a day or more would be.
        let (start, end) = (ts("2026-12-01T23:00:00Z"), ts("2026-12-02T01:00:00Z"));
        let chunks = tile(start, end, Duration::ZERO);
        assert_eq!(chunks, [TimeWindow { start, end }]);
        // A bound of one chunk holds it.
        assert_eq!(
            super::tile(start, end, Duration::ZERO, false, 1)
                .unwrap()
                .len(),
            1
        );
    }

    #[test]
    fn an_empty_or_reversed_span_has_no_chunks() {
        let t = ts("2026-12-01T00:00:00Z");
        assert!(tile(t, t, Duration::from_hours(1)).is_empty());
        assert!(tile(ts("2026-12-02T00:00:00Z"), t, Duration::from_hours(1)).is_empty());
    }

    #[test]
    fn the_chunks_tile_the_span() {
        let starts = [
            "2026-12-01T00:00:00Z",
            "2026-12-01T00:00:01Z",
            "2026-11-30T23:59:59Z",
            "2026-12-01T13:17:42Z",
        ];
        let lengths = [
            Duration::from_secs(1),
            Duration::from_secs(60),
            Duration::from_secs(3_599),
            Duration::from_hours(1),
            Duration::from_hours(23),
            Duration::from_hours(24),
            Duration::from_hours(25),
            Duration::from_hours(72),
            Duration::from_hours(24 * 100),
        ];
        for start in starts {
            for days in [1_u64, 2, 14, 90] {
                let start = ts(start);
                let end = ts("2026-12-01T00:00:00Z") + Duration::from_hours(24 * days);
                for len in lengths {
                    if len < Duration::from_secs(60) && days > 2 {
                        continue;
                    }
                    let chunks = tile(start, end, len);
                    let longest = if len >= Duration::from_hours(24) {
                        len.max(Duration::from_hours(24))
                    } else {
                        len
                    };
                    assert_tiles(&chunks, start, end, longest);
                }
            }
        }
    }

    #[test]
    fn since_is_zero_when_the_later_instant_is_not_later() {
        let a = ts("2026-12-01T00:00:00Z");
        let b = ts("2026-12-01T00:00:02Z");
        assert_eq!(since(b, a), Duration::from_secs(2));
        assert_eq!(since(a, b), Duration::ZERO);
        assert_eq!(since(a, a), Duration::ZERO);
    }

    #[test]
    fn with_midnights_a_sub_day_length_is_cut_from_each_midnight() {
        let chunks = super::tile(
            ts("2026-12-01T22:00:00Z"),
            ts("2026-12-02T02:00:00Z"),
            Duration::from_hours(5),
            true,
            usize::MAX,
        )
        .unwrap();
        // 5-hour cuts from each midnight: 00, 05, 10, 15, 20, then midnight.
        assert_eq!(
            bounds(&chunks),
            [
                ("2026-12-01T22:00:00Z".into(), "2026-12-02T00:00:00Z".into()),
                ("2026-12-02T00:00:00Z".into(), "2026-12-02T02:00:00Z".into()),
            ]
        );
        let chunks = super::tile(
            ts("2026-12-01T00:00:00Z"),
            ts("2026-12-02T00:00:00Z"),
            Duration::from_hours(5),
            true,
            usize::MAX,
        )
        .unwrap();
        assert_eq!(chunks.len(), 5);
        assert_eq!(chunks[4].start, ts("2026-12-01T20:00:00Z"));
        assert_eq!(chunks[4].end, ts("2026-12-02T00:00:00Z"));
    }

    #[test]
    fn with_midnights_no_chunk_crosses_one_for_any_start() {
        for start in [
            "2026-12-01T00:00:00Z",
            "2026-12-01T03:17:00Z",
            "2026-12-01T23:59:59Z",
        ] {
            let chunks = super::tile(
                ts(start),
                ts("2026-12-04T00:00:00Z"),
                Duration::from_hours(7),
                true,
                usize::MAX,
            )
            .unwrap();
            assert_tiles(
                &chunks,
                ts(start),
                ts("2026-12-04T00:00:00Z"),
                Duration::from_hours(7),
            );
            for chunk in &chunks {
                let last = instant(chunk.end.as_nanosecond() - 1);
                assert_eq!(
                    chunk.start.as_second().div_euclid(86_400),
                    last.as_second().div_euclid(86_400),
                    "{chunk:?} crosses a midnight"
                );
            }
        }
    }

    #[test]
    fn a_span_that_takes_more_than_the_maximum_is_refused_at_the_boundary() {
        let (a, b) = (ts("2026-12-01T00:00:00Z"), ts("2026-12-01T05:00:00Z"));
        assert_eq!(
            super::tile(a, b, Duration::from_hours(1), false, 5)
                .unwrap()
                .len(),
            5
        );
        assert_eq!(super::tile(a, b, Duration::from_hours(1), false, 4), None);
        // One more second needs a sixth chunk.
        let c = ts("2026-12-01T05:00:01Z");
        assert_eq!(super::tile(a, c, Duration::from_hours(1), false, 5), None);
        assert_eq!(
            super::tile(a, c, Duration::from_hours(1), false, 6)
                .unwrap()
                .len(),
            6
        );
        // A length of a nanosecond over a day is refused without allocating.
        assert_eq!(
            super::tile(
                a,
                ts("2026-12-02T00:00:00Z"),
                Duration::from_nanos(1),
                true,
                MAX_CHUNKS
            ),
            None
        );
    }

    mod property {
        use proptest::prelude::*;

        use super::*;

        proptest! {
            /// The chunks tile the span exactly, whatever the start, the length
            /// and the mode, and none is longer than allowed.
            #[test]
            fn the_chunks_tile_any_span(
                start in 0_i64..4_000_000_000,
                span in 1_i64..40_000_000,
                len in 60_u64..400_000,
                midnights in any::<bool>(),
            ) {
                let (a, b) = (Timestamp::from_second(start).unwrap(), Timestamp::from_second(start + span).unwrap());
                let step = if len >= 86_400 { Duration::from_secs(len - len % 86_400) } else { Duration::from_secs(len) };
                let chunks = super::super::tile(a, b, Duration::from_secs(len), midnights, usize::MAX).unwrap();
                prop_assert_eq!(chunks.first().unwrap().start, a);
                prop_assert_eq!(chunks.last().unwrap().end, b);
                for pair in chunks.windows(2) {
                    prop_assert_eq!(pair[0].end, pair[1].start);
                }
                for chunk in &chunks {
                    prop_assert!(chunk.start < chunk.end);
                    prop_assert!(since(chunk.end, chunk.start) <= step);
                }
            }
        }
    }

    #[test]
    fn a_span_takes_as_many_chunks_as_its_steps_rounded_up() {
        assert_eq!(whole_chunks(0, 1, 5), 1);
        assert_eq!(whole_chunks(0, 5, 5), 1);
        assert_eq!(whole_chunks(0, 6, 5), 2);
        assert_eq!(whole_chunks(3, 13, 5), 2);
        assert_eq!(whole_chunks(3, 14, 5), 3);
        assert_eq!(whole_chunks(100, 200, 1), 100);
        assert_eq!(whole_chunks(-4, 6, 5), 2);
    }
}
