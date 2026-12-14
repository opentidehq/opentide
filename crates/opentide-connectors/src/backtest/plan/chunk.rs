//! Tiling a span into the chunks a platform's limits allow.

use std::time::Duration;

use jiff::Timestamp;

use crate::connector::TimeWindow;

/// Nanoseconds in a UTC day.
pub(super) const DAY_NANOS: i128 = 86_400_000_000_000;

/// `nanos` since the epoch as a timestamp, the nearest bound when out of range.
pub(super) fn instant(nanos: i128) -> Timestamp {
    Timestamp::from_nanosecond(nanos).unwrap_or(if nanos < 0 {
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

/// `[start, end)` cut into chunks of at most `len`, in order, with no gap and no
/// overlap: the first starts at `start`, each starts where the one before ends,
/// the last ends at `end`.
///
/// A `len` of a day or more is rounded down to whole days and the cuts fall on
/// UTC midnights (the first chunk is short when `start` is not one), so the
/// cache and `daily` align. A shorter `len` cuts every `len` from `start`. A
/// zero `len` is one chunk. An empty or reversed span has no chunks.
///
/// The property is held by `tests::the_chunks_tile_the_span`; Verus rule 1
/// would apply, but the loop's bound arithmetic on timestamps is not worth a
/// proof here.
pub(super) fn tile(start: Timestamp, end: Timestamp, len: Duration) -> Vec<TimeWindow> {
    let (from, to) = (start.as_nanosecond(), end.as_nanosecond());
    if from >= to {
        return Vec::new();
    }
    let mut step = nanos(len);
    if step <= 0 {
        step = to - from;
    }
    let aligned = step >= DAY_NANOS;
    if aligned {
        step -= step % DAY_NANOS;
    }
    let mut chunks = Vec::new();
    let mut at = from;
    while at < to {
        let mut next = at.saturating_add(step);
        if aligned && at.rem_euclid(DAY_NANOS) != 0 {
            next = (at.div_euclid(DAY_NANOS) + 1) * DAY_NANOS;
        }
        let next = next.min(to);
        chunks.push(TimeWindow {
            start: instant(at),
            end: instant(next),
        });
        at = next;
    }
    chunks
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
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
}
