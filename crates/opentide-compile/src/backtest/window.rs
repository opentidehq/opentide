//! The window a backtest measures (`specs/backtest.md`, The window): whole
//! UTC days, `[from, to)`, so that every run within one UTC day reads the
//! same window and a cache keyed on it stays valid all day.

use jiff::Timestamp;
use std::time::Duration;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
    lemma_mod_multiples_basic,
};
use vstd::prelude::*;

use crate::json::{Json, Object};

/// Seconds in a UTC day.
#[verus_verify]
pub const DAY_SECONDS: i64 = 86_400;
/// How long before now a day must have ended for its late data to have landed.
#[verus_verify]
pub const SETTLE_SECONDS: i64 = 3_600;

/// The earliest instant `jiff` holds, in whole seconds since the epoch
/// (`Timestamp::MIN`, 9999 BC, within a day of its first midnight): pinned to `jiff` by a test.
#[verus_verify]
pub(crate) const MIN_SECONDS: i64 = -377_705_023_201;
/// The latest instant `jiff` holds, in whole seconds (`Timestamp::MAX` is the
/// last nanosecond of it, 9999-12-30T22:00:00.999999999Z).
#[verus_verify]
pub(crate) const MAX_SECONDS: i64 = 253_402_207_200;
/// `Timestamp::MIN` in nanoseconds since the epoch.
#[verus_verify]
pub(crate) const MIN_NANOS: i128 = -377_705_023_201_000_000_000;
/// `Timestamp::MAX` in nanoseconds since the epoch.
#[verus_verify]
pub(crate) const MAX_NANOS: i128 = 253_402_207_200_999_999_999;

/// A multiple of a day above the earliest instant, added so the division
/// below runs on a non-negative number, where Rust's `/` is the floor.
#[verus_verify]
const MIDNIGHT_SHIFT: i64 = 432_000_000_000;

/// The last UTC midnight at least one hour before `now`, in seconds
/// (`Window::ending_before`'s `to`, before it is held to `jiff`'s range).
/// Proved: a midnight, and the last one that is at least `SETTLE_SECONDS`
/// before `now`, for every instant `jiff` holds, read as its whole seconds
/// (`Timestamp::as_second`, truncated toward zero).
#[verus_spec(to =>
    requires
        MIN_SECONDS <= now <= MAX_SECONDS,
    ensures
        is_settled_midnight(now as int, to as int),
)]
pub(crate) fn settled_midnight(now: i64) -> i64 {
    let shifted = now - SETTLE_SECONDS + MIDNIGHT_SHIFT;
    let days = shifted / DAY_SECONDS;
    proof! {
        lemma_fundamental_div_mod(shifted as int, 86_400);
        let whole = days as int - 5_000_000;
        lemma_mod_multiples_basic(whole, 86_400);
        assert(days * 86_400 - MIDNIGHT_SHIFT == whole * 86_400) by (nonlinear_arith)
            requires
                MIDNIGHT_SHIFT == 5_000_000 * 86_400,
                whole == days as int - 5_000_000,
        ;
    }
    days * DAY_SECONDS - MIDNIGHT_SHIFT
}

/// The window `[from, to)` of `days` whole days ending at the settled
/// midnight before `now`, as unsaturated seconds. Proved: `to` is that
/// midnight and `from == to - days * 86400`, with no overflow for any `days`.
#[expect(
    clippy::cast_lossless,
    reason = "Verus reasons about `as`, not `From`; each cast is proved to keep its value"
)]
#[verus_spec(r =>
    requires
        MIN_SECONDS <= now <= MAX_SECONDS,
    ensures
        is_settled_midnight(now as int, r.1 as int),
        r.0 as int == r.1 as int - days as int * 86_400,
)]
pub(crate) fn ending_before_seconds(now: i64, days: u32) -> (i64, i64) {
    let to = settled_midnight(now);
    proof! {
        assert(days as int * 86_400 <= 4_294_967_295 * 86_400) by (nonlinear_arith)
            requires
                days <= 4_294_967_295u32,
        ;
    }
    let span = days as i64 * DAY_SECONDS;
    (to - span, to)
}

/// Where a number of seconds falls against `jiff`'s range.
#[verus_verify]
pub(crate) enum Reach {
    /// Before the earliest instant.
    Early,
    /// Inside the range.
    Within,
    /// After the latest instant.
    Late,
}

/// Where `seconds` falls: what [`at`] saturates on.
#[verus_spec(r =>
    ensures
        r is Early <==> seconds < MIN_SECONDS,
        r is Late <==> seconds > MAX_SECONDS,
        r is Within <==> MIN_SECONDS <= seconds <= MAX_SECONDS,
)]
pub(crate) fn reach(seconds: i64) -> Reach {
    if seconds < MIN_SECONDS {
        Reach::Early
    } else if seconds > MAX_SECONDS {
        Reach::Late
    } else {
        Reach::Within
    }
}

/// `t` moved back by `by` nanoseconds, the earliest instant when that is out
/// of range (`back`). Proved: `max(t - by, MIN)` in exact arithmetic, never
/// after `t`, and inside `jiff`'s range, with no overflow for any `by`.
#[expect(
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "Verus reasons about `as`, not `From`; each cast is proved to keep its value"
)]
#[verus_spec(r =>
    requires
        MIN_NANOS <= t <= MAX_NANOS,
    ensures
        r == if t - (by as int) < MIN_NANOS as int { MIN_NANOS as int } else { t - (by as int) },
        MIN_NANOS <= r <= t,
)]
pub(crate) fn back_nanos(t: i128, by: u128) -> i128 {
    if by > (t - MIN_NANOS) as u128 {
        MIN_NANOS
    } else {
        t - by as i128
    }
}

/// Whether `t` is before the end of a span that starts at `start` and lasts
/// `lasts` nanoseconds. Proved: exactly `t < start + lasts` in exact
/// arithmetic, for any `lasts`: a span that outlasts the clock never ends.
#[expect(
    clippy::cast_sign_loss,
    reason = "Verus reasons about `as`; the cast is proved to keep its value"
)]
#[verus_spec(r =>
    requires
        MIN_NANOS <= start <= MAX_NANOS,
        MIN_NANOS <= t <= MAX_NANOS,
    ensures
        r == (t < start + lasts),
)]
pub(crate) fn before_end(start: i128, lasts: u128, t: i128) -> bool {
    t < start || ((t - start) as u128) < lasts
}

/// Which of three instants [`clamp_pick`] chose.
#[verus_verify]
pub(crate) enum Pick {
    /// The first run with data.
    First,
    /// The window's start.
    From,
    /// The window's end.
    To,
}

/// The instant `Window::effective` keeps: `first` held between `from` and
/// `to` (`first.max(from).min(to)`), each as nanoseconds since the epoch.
/// Proved: it is that clamp, never after `to`, and, for a window that is not
/// backwards, never before `from`.
#[verus_spec(r =>
    ensures
        ({
            let kept = match r {
                Pick::First => first,
                Pick::From => from,
                Pick::To => to,
            };
            &&& kept == if (if first > from { first } else { from }) < to {
                if first > from { first } else { from }
            } else {
                to
            }
            &&& kept <= to
            &&& from <= to ==> from <= kept
            &&& from <= to ==> (first <= from ==> kept == from)
            &&& (from <= first <= to) ==> kept == first
        }),
)]
pub(crate) fn clamp_pick(first: i128, from: i128, to: i128) -> Pick {
    if first > from {
        if first < to { Pick::First } else { Pick::To }
    } else if from < to {
        Pick::From
    } else {
        Pick::To
    }
}

/// Nanoseconds in a UTC day.
#[verus_verify]
pub(crate) const DAY_NANOS: i128 = 86_400_000_000_000;
/// A whole number of days (5 000 000 of them) above the earliest instant, in
/// nanoseconds, added so the division below runs on a non-negative number,
/// where Rust's `/` is the floor.
#[verus_verify]
const DAY_NANOS_SHIFT: i128 = 432_000_000_000_000_000_000;

/// The day of an instant, as the exec code reads it: `day_of`, for every
/// instant `jiff` holds and the one before the earliest.
#[expect(
    clippy::cast_possible_truncation,
    reason = "Verus reasons about `as`; the day is proved to be within 4.4 million of the epoch"
)]
#[verus_spec(day =>
    requires
        MIN_NANOS - 1 <= key <= MAX_NANOS,
    ensures
        day as int == day_of(key as int),
        -4_400_000 <= day <= 3_000_000,
)]
pub(crate) fn day_nanos(key: i128) -> i64 {
    let shifted = key + DAY_NANOS_SHIFT;
    let whole = shifted / DAY_NANOS;
    proof! {
        lemma_fundamental_div_mod(shifted as int, 86_400_000_000_000);
        lemma_fundamental_div_mod(key as int, 86_400_000_000_000);
        lemma_fundamental_div_mod_converse(
            shifted as int,
            86_400_000_000_000,
            key as int / 86_400_000_000_000 + 5_000_000,
            key as int % 86_400_000_000_000,
        );
        assert(-4_400_000 <= whole - 5_000_000 <= 3_000_000) by (nonlinear_arith)
            requires
                whole == shifted / 86_400_000_000_000,
                shifted == key + DAY_NANOS_SHIFT,
                MIN_NANOS - 1 <= key <= MAX_NANOS,
                DAY_NANOS_SHIFT == 432_000_000_000_000_000_000,
        ;
    }
    (whole - 5_000_000) as i64
}

/// `spec_calendar_days` of `[from, to)`, each in nanoseconds since the epoch.
/// Proved: exactly `day(to - 1) - day(from) + 1`, and at least 1 for a window
/// that is not empty, so a clipped window, and one whose end is not a
/// midnight, keep every day they touch.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "Verus reasons about `as`; the day count is proved non-negative and below 2^23"
)]
#[verus_spec(days =>
    requires
        MIN_NANOS <= from <= MAX_NANOS,
        MIN_NANOS <= to <= MAX_NANOS,
    ensures
        days as int == spec_calendar_days(from as int, to as int),
        to > from ==> days >= 1,
)]
pub(crate) fn calendar_days_of(from: i128, to: i128) -> u32 {
    if to <= from {
        0
    } else {
        let first = day_nanos(from);
        let last = day_nanos(to - 1);
        proof! {
            lemma_div_is_ordered(from as int, (to - 1) as int, 86_400_000_000_000);
            assert(last <= 3_000_000 && first >= -4_400_000) by (nonlinear_arith)
                requires
                    last as int == (to - 1) as int / 86_400_000_000_000,
                    first as int == from as int / 86_400_000_000_000,
                    MIN_NANOS <= from,
                    to <= MAX_NANOS,
            ;
        }
        (last - first + 1) as u32
    }
}

/// `to - from` in whole days, rounded down, 0 when `to` is not after `from`
/// (`Window::whole_days`), from the ends in nanoseconds. Proved: the greatest
/// `n` with `n * DAY_NANOS <= to - from`.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "Verus reasons about `as`, not `From`; each cast is proved to keep its value"
)]
#[verus_spec(n =>
    requires
        MIN_NANOS <= from <= MAX_NANOS,
        MIN_NANOS <= to <= MAX_NANOS,
    ensures
        to <= from ==> n == 0,
        to > from ==> n as int * 86_400_000_000_000 <= to - from < (n as int + 1)
            * 86_400_000_000_000,
)]
pub(crate) fn whole_days_between(from: i128, to: i128) -> u32 {
    let span = to - from;
    if span <= 0 {
        0
    } else {
        let n = span / DAY_NANOS;
        proof! {
            lemma_fundamental_div_mod(span as int, 86_400_000_000_000);
            assert(n <= u32::MAX) by (nonlinear_arith)
                requires
                    n == span / 86_400_000_000_000,
                    span <= MAX_NANOS - MIN_NANOS,
            ;
        }
        n as u32
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `t` is the last UTC midnight at least [`SETTLE_SECONDS`] before
/// `now` (all in seconds): a midnight, and in the day's width ending there.
pub(crate) open spec fn is_settled_midnight(now: int, t: int) -> bool {
    &&& t % 86_400 == 0
    &&& now - 3_600 - 86_400 < t
    &&& t <= now - 3_600
}

/// The UTC calendar day, counted from the epoch, an instant falls on: the
/// floor of its nanoseconds over a day's. (Spec `/` on `int` rounds down for
/// a positive divisor.)
pub(crate) open spec fn day_of(key: int) -> int {
    key / 86_400_000_000_000
}

/// The UTC calendar days a window `[from, to)` touches: from the day of
/// `from` to the day of its last instant (`to - 1` ns); 0 when `to` is not
/// after `from`.
pub(crate) open spec fn spec_calendar_days(from: int, to: int) -> int {
    if to <= from {
        0
    } else {
        day_of(to - 1) - day_of(from) + 1
    }
}

} // verus!

/// A UTC interval `[from, to)`. A run belongs to it when its run time falls
/// inside ([`Window::contains`]).
///
/// [`Window::ending_before`] and [`Window::new`] make whole UTC days. The
/// effective window ([`Window::effective`]) starts at the first run that has
/// data, so it need not.
///
/// `Serialize` and `Deserialize` are the lossless form the cache keeps
/// (`{"from", "to"}`); the report prints [`Window::to_json`], which adds `days`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Window {
    /// The first instant, inclusive.
    pub from: Timestamp,
    /// The end, exclusive.
    pub to: Timestamp,
}

/// Why [`Window::new`] refuses a pair of instants.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum WindowError {
    /// An end that is not a UTC midnight: the window is whole days.
    #[error("{0} is not a UTC midnight: a window is whole UTC days")]
    NotMidnight(Timestamp),
    /// `from` is not before `to`.
    #[error("the window [{from}, {to}) is empty")]
    Empty {
        /// The start given.
        from: Timestamp,
        /// The end given.
        to: Timestamp,
    },
}

/// `seconds` since the epoch as a timestamp, the nearest bound when it is out
/// of range (`reach` decides which, and is proved to).
fn at(seconds: i64) -> Timestamp {
    match reach(seconds) {
        Reach::Early => Timestamp::MIN,
        Reach::Late => Timestamp::MAX,
        Reach::Within => Timestamp::from_second(seconds).unwrap_or(Timestamp::MIN),
    }
}

/// `t` moved back by `by`, the earliest instant when that is out of range
/// (`back_nanos` does the arithmetic, and is proved to).
pub(crate) fn back(t: Timestamp, by: Duration) -> Timestamp {
    // A `u128` of nanoseconds is far inside what `back_nanos` holds.
    Timestamp::from_nanosecond(back_nanos(t.as_nanosecond(), by.as_nanos()))
        .unwrap_or(Timestamp::MIN)
}

impl Window {
    /// The window `[from, to)`, both UTC midnights, `from` before `to`.
    pub fn new(from: Timestamp, to: Timestamp) -> Result<Self, WindowError> {
        for end in [from, to] {
            if end.as_second().rem_euclid(DAY_SECONDS) != 0 || end.subsec_nanosecond() != 0 {
                return Err(WindowError::NotMidnight(end));
            }
        }
        if from >= to {
            return Err(WindowError::Empty { from, to });
        }
        Ok(Self { from, to })
    }

    /// The default window: `to` is the last UTC midnight at least one hour
    /// before `now`, so the last day's late data has landed, and `from` is
    /// `to` minus `days` whole days. `days` is not checked here: the file's
    /// `window` is held to 1 to 90 days where it is read (issue 01). A window
    /// that would pass the earliest instant `jiff` holds is saturated there,
    /// and an end saturated at `Timestamp::MIN` is not a midnight.
    pub fn ending_before(now: Timestamp, days: u32) -> Self {
        let (from, to) = ending_before_seconds(now.as_second(), days);
        Self {
            from: at(from),
            to: at(to),
        }
    }

    /// The UTC calendar days the window touches, from the day of `from` to the
    /// day of its last instant: 0 when `to` is not after `from`. For a window of
    /// whole days it is their number, and for one clipped at the start (`to` a
    /// midnight) the days it touches, which is the length of the `daily` series
    /// and what the report prints as `days`. The instants are read in
    /// nanoseconds, so a `to` a fraction of a second past a midnight counts the
    /// day that begins there. Proved (`calendar_days_of`): `day(to - 1) -
    /// day(from) + 1`, the same count `simulate`'s `bucket` makes its series of.
    pub fn days(&self) -> u32 {
        calendar_days_of(self.from.as_nanosecond(), self.to.as_nanosecond())
    }

    /// The whole days from `from` to `to`, rounded down: what "an effective
    /// window under 3 days" reads. Less than [`Window::days`] when `from` is
    /// not a midnight.
    pub fn whole_days(&self) -> u32 {
        whole_days_between(self.from.as_nanosecond(), self.to.as_nanosecond())
    }

    /// Whether `t` falls in `[from, to)`.
    pub fn contains(&self, t: Timestamp) -> bool {
        self.from <= t && t < self.to
    }

    /// The effective window: this one from the first run whose whole read span
    /// has data on the tenant (`first_run_with_data`), when that is later than
    /// `from`. Never before `from` and never after `to`.
    pub fn effective(&self, first_run_with_data: Timestamp) -> Self {
        let from = match clamp_pick(
            first_run_with_data.as_nanosecond(),
            self.from.as_nanosecond(),
            self.to.as_nanosecond(),
        ) {
            Pick::First => first_run_with_data,
            Pick::From => self.from,
            Pick::To => self.to,
        };
        Self { from, to: self.to }
    }

    /// `{"from", "to", "days"}`, the timestamps in RFC 3339.
    pub fn to_json(&self) -> Json {
        let mut object = Object::new();
        object.insert("from".into(), Json::Str(self.from.to_string()));
        object.insert("to".into(), Json::Str(self.to.to_string()));
        object.insert("days".into(), Json::Int(i64::from(self.days())));
        Json::Object(object)
    }
}

/// The window a backtest asks for: a number of days ending before now, or two
/// days, explicitly. One definition for the command (`--window`, `--from` and
/// `--to`), the SDKs and the MCP tool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowSpec {
    /// A number of whole days ending before now; `None` is the caller's
    /// default (`[backtest] window`).
    Days(Option<u32>),
    /// `--from` and `--to`: whole UTC days, explicitly.
    Between(jiff::civil::Date, jiff::civil::Date),
}

impl WindowSpec {
    /// The window, `days` being the default when the spec names none.
    ///
    /// # Errors
    ///
    /// The message of a `from`/`to` that is not a window of whole days (an
    /// empty one, or longer than
    /// [`MAX_WINDOW_DAYS`](opentide_schema::configuration::backtest::MAX_WINDOW_DAYS)).
    pub fn window(self, now: Timestamp, days: u32) -> Result<Window, String> {
        match self {
            Self::Days(own) => Ok(Window::ending_before(now, own.unwrap_or(days))),
            Self::Between(from, to) => {
                let midnight = |date: jiff::civil::Date| {
                    jiff::tz::Offset::UTC
                        .to_timestamp(date.at(0, 0, 0, 0))
                        .map_err(|error| error.to_string())
                };
                let window = Window::new(midnight(from)?, midnight(to)?)
                    .map_err(|error| error.to_string())?;
                if window.days() > opentide_schema::configuration::backtest::MAX_WINDOW_DAYS {
                    return Err(format!(
                        "the window spans {} days; the longest is {}",
                        window.days(),
                        opentide_schema::configuration::backtest::MAX_WINDOW_DAYS
                    ));
                }
                Ok(window)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn day(text: &str) -> jiff::civil::Date {
        text.parse().unwrap()
    }

    #[test]
    fn a_spec_of_days_ends_before_now_and_takes_the_default_when_it_names_none() {
        let now = ts("2026-12-04T01:00:00Z");
        assert_eq!(
            WindowSpec::Days(Some(7)).window(now, 14).unwrap(),
            Window::ending_before(now, 7)
        );
        assert_eq!(
            WindowSpec::Days(None).window(now, 14).unwrap(),
            Window::ending_before(now, 14)
        );
    }

    #[test]
    fn a_spec_between_two_days_is_those_whole_utc_days() {
        let window = WindowSpec::Between(day("2026-11-20"), day("2026-12-04"))
            .window(ts("2026-12-09T00:00:00Z"), 14)
            .unwrap();
        assert_eq!(window.from, ts("2026-11-20T00:00:00Z"));
        assert_eq!(window.to, ts("2026-12-04T00:00:00Z"));
        assert_eq!(window.days(), 14);
    }

    #[test]
    fn a_spec_between_is_refused_empty_reversed_or_longer_than_the_longest_window() {
        let now = ts("2026-12-09T00:00:00Z");
        let max = opentide_schema::configuration::backtest::MAX_WINDOW_DAYS;
        let to = day("2026-12-04");
        let exactly = to
            .checked_sub(jiff::Span::new().days(i64::from(max)))
            .unwrap();
        let over = to
            .checked_sub(jiff::Span::new().days(i64::from(max) + 1))
            .unwrap();
        assert_eq!(
            WindowSpec::Between(exactly, to)
                .window(now, 14)
                .unwrap()
                .days(),
            max
        );
        let refused = WindowSpec::Between(over, to).window(now, 14).unwrap_err();
        assert_eq!(
            refused,
            format!("the window spans {} days; the longest is {max}", max + 1)
        );
        assert!(
            WindowSpec::Between(to, to).window(now, 14).is_err(),
            "empty"
        );
        assert!(
            WindowSpec::Between(to, day("2026-11-20"))
                .window(now, 14)
                .is_err(),
            "reversed"
        );
    }

    fn window_text(window: &Window) -> (String, String) {
        (window.from.to_string(), window.to.to_string())
    }

    #[test]
    fn one_second_before_the_hour_the_last_day_has_not_settled() {
        let window = Window::ending_before(ts("2026-12-04T00:59:59Z"), 14);
        assert_eq!(
            window_text(&window),
            ("2026-11-19T00:00:00Z".into(), "2026-12-03T00:00:00Z".into())
        );
    }

    #[test]
    fn at_the_hour_the_last_day_has_settled() {
        let window = Window::ending_before(ts("2026-12-04T01:00:00Z"), 14);
        assert_eq!(
            window_text(&window),
            ("2026-11-20T00:00:00Z".into(), "2026-12-04T00:00:00Z".into())
        );
    }

    #[test]
    fn a_window_ending_before_noon_or_midnight_ends_at_the_same_midnight() {
        for now in [
            "2026-12-04T01:00:00Z",
            "2026-12-04T12:30:00Z",
            "2026-12-04T23:59:59Z",
        ] {
            assert_eq!(
                Window::ending_before(ts(now), 1).to,
                ts("2026-12-04T00:00:00Z"),
                "{now}"
            );
        }
        assert_eq!(
            Window::ending_before(ts("2026-12-05T00:59:59Z"), 1).to,
            ts("2026-12-04T00:00:00Z")
        );
    }

    #[test]
    fn a_one_day_window_is_the_day_before_the_end() {
        let window = Window::ending_before(ts("2026-12-04T01:00:00Z"), 1);
        assert_eq!(window.from, ts("2026-12-03T00:00:00Z"));
        assert_eq!(window.to, ts("2026-12-04T00:00:00Z"));
        assert_eq!(window.days(), 1);
    }

    #[test]
    fn a_ninety_day_window_crosses_a_year_end() {
        let window = Window::ending_before(ts("2027-01-10T08:00:00Z"), 90);
        assert_eq!(window.to, ts("2027-01-10T00:00:00Z"));
        assert_eq!(window.from, ts("2026-10-12T00:00:00Z"));
        assert_eq!(window.days(), 90);
    }

    #[test]
    fn a_window_ending_before_the_epoch_floors_toward_the_past() {
        let window = Window::ending_before(ts("1969-12-31T12:00:00Z"), 2);
        assert_eq!(window.to, ts("1969-12-31T00:00:00Z"));
        assert_eq!(window.from, ts("1969-12-29T00:00:00Z"));
    }

    #[test]
    fn a_window_at_the_ends_of_time_is_clamped_not_a_panic() {
        let early = Window::ending_before(Timestamp::MIN, 14);
        assert_eq!(early.from, Timestamp::MIN);
        assert_eq!(early.to, Timestamp::MIN);
        assert_eq!(early.days(), 0);
        let late = Window::ending_before(Timestamp::MAX, 14);
        assert_eq!(late.to.as_second() % DAY_SECONDS, 0);
        assert_eq!(late.days(), 14);
    }

    #[test]
    fn a_zero_day_window_is_empty() {
        let window = Window::ending_before(ts("2026-12-04T01:00:00Z"), 0);
        assert_eq!(window.from, window.to);
        assert_eq!(window.days(), 0);
    }

    #[test]
    fn new_accepts_whole_days() {
        let window = Window::new(ts("2026-11-20T00:00:00Z"), ts("2026-12-04T00:00:00Z")).unwrap();
        assert_eq!(window.days(), 14);
    }

    #[test]
    fn new_refuses_an_end_that_is_not_a_midnight() {
        let midnight = ts("2026-12-04T00:00:00Z");
        for odd in [
            "2026-11-20T00:00:01Z",
            "2026-11-20T00:01:00Z",
            "2026-11-20T01:00:00Z",
            "2026-11-20T00:00:00.5Z",
            "2026-11-19T23:59:59Z",
        ] {
            let odd = ts(odd);
            assert_eq!(
                Window::new(odd, midnight),
                Err(WindowError::NotMidnight(odd))
            );
            assert_eq!(
                Window::new(ts("2026-11-20T00:00:00Z"), odd),
                Err(WindowError::NotMidnight(odd))
            );
        }
    }

    #[test]
    fn new_refuses_an_empty_or_backwards_window() {
        let day = ts("2026-12-04T00:00:00Z");
        let earlier = ts("2026-12-03T00:00:00Z");
        assert_eq!(
            Window::new(day, day),
            Err(WindowError::Empty { from: day, to: day })
        );
        assert_eq!(
            Window::new(day, earlier),
            Err(WindowError::Empty {
                from: day,
                to: earlier
            })
        );
        assert!(Window::new(earlier, day).is_ok());
    }

    #[test]
    fn the_errors_say_what_is_wrong() {
        let odd = ts("2026-11-20T01:00:00Z");
        assert_eq!(
            WindowError::NotMidnight(odd).to_string(),
            "2026-11-20T01:00:00Z is not a UTC midnight: a window is whole UTC days"
        );
        let day = ts("2026-12-04T00:00:00Z");
        assert_eq!(
            WindowError::Empty { from: day, to: day }.to_string(),
            "the window [2026-12-04T00:00:00Z, 2026-12-04T00:00:00Z) is empty"
        );
    }

    #[test]
    fn days_counts_a_partial_day_and_whole_days_does_not() {
        let from = ts("2026-12-01T00:00:00Z");
        let window = |text: &str| Window { from, to: ts(text) };
        for (to, days, whole) in [
            ("2026-12-01T00:00:00Z", 0, 0),
            ("2026-12-01T00:00:01Z", 1, 0),
            ("2026-12-01T23:59:59Z", 1, 0),
            ("2026-12-02T00:00:00Z", 1, 1),
            ("2026-12-02T00:00:01Z", 2, 1),
            ("2026-12-03T23:59:59Z", 3, 2),
        ] {
            assert_eq!(window(to).days(), days, "{to}");
            assert_eq!(window(to).whole_days(), whole, "{to}");
        }
    }

    #[test]
    fn a_window_that_ends_before_it_starts_has_no_days() {
        let backwards = Window {
            from: ts("2026-12-03T00:00:00Z"),
            to: ts("2026-12-01T00:00:00Z"),
        };
        assert_eq!((backwards.days(), backwards.whole_days()), (0, 0));
    }

    #[test]
    fn an_effective_window_from_the_middle_of_a_day_counts_that_day() {
        let window = Window::new(ts("2026-12-01T00:00:00Z"), ts("2026-12-08T00:00:00Z")).unwrap();
        let effective = window.effective(ts("2026-12-04T06:00:00Z"));
        // 3.75 days: four UTC days touched, three whole.
        assert_eq!((effective.days(), effective.whole_days()), (4, 3));
    }

    #[test]
    fn a_run_belongs_to_the_window_when_its_time_falls_in_it() {
        let window = Window::new(ts("2026-12-01T00:00:00Z"), ts("2026-12-02T00:00:00Z")).unwrap();
        assert!(window.contains(ts("2026-12-01T00:00:00Z")));
        assert!(window.contains(ts("2026-12-01T23:59:59Z")));
        assert!(!window.contains(ts("2026-12-02T00:00:00Z")));
        assert!(!window.contains(ts("2026-11-30T23:59:59Z")));
    }

    #[test]
    fn the_effective_window_starts_at_the_first_run_with_data() {
        let window = Window::new(ts("2026-12-01T00:00:00Z"), ts("2026-12-08T00:00:00Z")).unwrap();
        let later = window.effective(ts("2026-12-04T06:00:00Z"));
        assert_eq!(later.from, ts("2026-12-04T06:00:00Z"));
        assert_eq!(later.to, window.to);
        assert_eq!(window.effective(ts("2026-12-01T00:00:00Z")), window);
        assert_eq!(window.effective(ts("2026-11-01T00:00:00Z")), window);
        // Data from after the end: nothing is left of it.
        let none = window.effective(ts("2027-01-01T00:00:00Z"));
        assert_eq!(none.from, window.to);
        assert_eq!(none.days(), 0);
    }

    #[test]
    fn it_prints_the_sample_of_the_spec() {
        let window = Window::new(ts("2026-11-20T00:00:00Z"), ts("2026-12-04T00:00:00Z")).unwrap();
        assert_eq!(
            window.to_json().to_compact(),
            r#"{"from":"2026-11-20T00:00:00Z","to":"2026-12-04T00:00:00Z","days":14}"#
        );
    }

    #[test]
    fn the_cache_form_is_lossless_and_has_no_days() {
        let window = Window::new(ts("2026-11-20T00:00:00Z"), ts("2026-12-04T00:00:00Z")).unwrap();
        let text = serde_json::to_string(&window).unwrap();
        assert_eq!(
            text,
            r#"{"from":"2026-11-20T00:00:00Z","to":"2026-12-04T00:00:00Z"}"#
        );
        assert_eq!(serde_json::from_str::<Window>(&text).unwrap(), window);
        let effective = window.effective(ts("2026-11-22T06:30:00Z"));
        let text = serde_json::to_string(&effective).unwrap();
        assert_eq!(serde_json::from_str::<Window>(&text).unwrap(), effective);
    }

    #[test]
    fn back_moves_an_instant_earlier_and_stops_at_the_earliest() {
        assert_eq!(
            back(ts("2026-12-04T01:00:00Z"), Duration::from_hours(1)),
            ts("2026-12-04T00:00:00Z")
        );
        assert_eq!(back(Timestamp::MIN, Duration::from_secs(1)), Timestamp::MIN);
    }

    // ---- What the proofs take from `jiff`, and the bodies they replaced ----
    //
    // The proofs (`cargo xtask verify`) are over integers; these tests pin the
    // two facts they take from `jiff` (its range, and that a timestamp's
    // nanoseconds order as its instant does) and hold each proved kernel equal
    // to the body it replaced, at the ends of time as well as in the middle.

    /// The instants the grid below walks: the ends, the epoch, midnights and
    /// the seconds around them, with and without a fraction.
    fn instants() -> Vec<Timestamp> {
        let mut out = vec![Timestamp::MIN, Timestamp::MAX, Timestamp::UNIX_EPOCH];
        let marks = [
            Timestamp::MIN.as_second(),
            -86_400,
            0,
            1_764_806_400, // 2025-12-04T00:00:00Z
            Timestamp::MAX.as_second(),
        ];
        for mark in marks {
            for offset in [-90_000, -86_401, -86_400, -3_601, -3_600, -3_599, -1, 0, 1] {
                let second = mark.saturating_add(offset);
                // A fraction takes its second's sign, so before the epoch it is negative.
                for nanos in [0, 1, 999_999_999, -1, -500_000_000] {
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

    #[test]
    fn the_proofs_range_is_jiffs() {
        assert_eq!(MIN_SECONDS, Timestamp::MIN.as_second());
        assert_eq!(MAX_SECONDS, Timestamp::MAX.as_second());
        assert_eq!(MIN_NANOS, Timestamp::MIN.as_nanosecond());
        assert_eq!(MAX_NANOS, Timestamp::MAX.as_nanosecond());
        // Every second inside is a timestamp, one outside either end is not.
        assert!(Timestamp::from_second(MIN_SECONDS).is_ok());
        assert!(Timestamp::from_second(MAX_SECONDS).is_ok());
        assert!(Timestamp::from_second(MIN_SECONDS - 1).is_err());
        assert!(Timestamp::from_second(MAX_SECONDS + 1).is_err());
    }

    #[test]
    fn a_timestamps_nanoseconds_order_as_the_timestamp_does() {
        let all = instants();
        for a in &all {
            for b in &all {
                assert_eq!(
                    a.cmp(b),
                    a.as_nanosecond().cmp(&b.as_nanosecond()),
                    "{a} {b}"
                );
            }
        }
    }

    #[test]
    fn at_saturates_on_the_side_it_overshoots() {
        assert_eq!(at(MIN_SECONDS), Timestamp::MIN);
        assert_eq!(at(MIN_SECONDS - 1), Timestamp::MIN);
        assert_eq!(at(i64::MIN), Timestamp::MIN);
        assert_eq!(
            at(MAX_SECONDS),
            Timestamp::from_second(MAX_SECONDS).unwrap()
        );
        assert_eq!(at(MAX_SECONDS + 1), Timestamp::MAX);
        assert_eq!(at(i64::MAX), Timestamp::MAX);
        assert_eq!(at(0), Timestamp::UNIX_EPOCH);
    }

    #[test]
    fn ending_before_is_what_it_was_before_the_proof() {
        // The body it had: `div_euclid` and a saturating `Timestamp::from_second`.
        let reference = |now: Timestamp, days: u32| {
            let settled = now.as_second() - SETTLE_SECONDS;
            let to = settled.div_euclid(DAY_SECONDS) * DAY_SECONDS;
            let at = |seconds: i64| {
                Timestamp::from_second(seconds).unwrap_or(if seconds < 0 {
                    Timestamp::MIN
                } else {
                    Timestamp::MAX
                })
            };
            Window {
                from: at(to - i64::from(days) * DAY_SECONDS),
                to: at(to),
            }
        };
        for now in instants() {
            for days in [0, 1, 2, 90, 3_650, u32::MAX] {
                assert_eq!(
                    Window::ending_before(now, days),
                    reference(now, days),
                    "{now} {days}"
                );
            }
        }
    }

    #[test]
    fn ending_before_keeps_the_proved_shape_of_its_ends() {
        let mut saturated = 0;
        for now in instants() {
            let window = Window::ending_before(now, 90);
            let to = window.to.as_second();
            // Saturated at the earliest instant, which is not a midnight, the
            // end is that instant; anywhere else it is the proved midnight.
            if window.to == Timestamp::MIN {
                // Saturation happened: the earliest instant is not a midnight.
                assert_ne!(to.rem_euclid(DAY_SECONDS), 0);
                assert!(now.as_second() - SETTLE_SECONDS - DAY_SECONDS < MIN_SECONDS);
                saturated += 1;
            } else {
                assert_eq!(to.rem_euclid(DAY_SECONDS), 0, "{now}");
            }
            assert!(
                to <= now.as_second() - SETTLE_SECONDS || window.to == Timestamp::MIN,
                "{now}"
            );
            assert!(
                to > now.as_second() - SETTLE_SECONDS - DAY_SECONDS || window.to == Timestamp::MIN,
                "{now}"
            );
            if window.from != Timestamp::MIN {
                assert_eq!(window.from.as_second(), to - 90 * DAY_SECONDS, "{now}");
            }
        }
        assert!(saturated > 0, "the grid reaches the earliest instant");
    }

    /// The UTC day an instant is on, by the floor of its nanoseconds: the
    /// reference the proofs' `day_of` is held to.
    fn floor_day(nanos: i128) -> i128 {
        nanos.div_euclid(DAY_NANOS)
    }

    #[test]
    fn the_days_are_the_calendar_days_and_the_whole_days_the_floor_of_the_exact_span() {
        let all = instants();
        for from in &all {
            for to in &all {
                let window = Window {
                    from: *from,
                    to: *to,
                };
                let (calendar, whole) = if to > from {
                    (
                        floor_day(to.as_nanosecond() - 1) - floor_day(from.as_nanosecond()) + 1,
                        (to.as_nanosecond() - from.as_nanosecond()).div_euclid(DAY_NANOS),
                    )
                } else {
                    (0, 0)
                };
                assert_eq!(i128::from(window.days()), calendar, "{from} {to}");
                assert_eq!(i128::from(window.whole_days()), whole, "{from} {to}");
            }
        }
    }

    #[test]
    fn the_days_are_what_they_were_before_the_proof_for_whole_second_windows_to_a_midnight() {
        // The bodies they had: `div_ceil` and `div_euclid` of the span in whole
        // seconds, held to `u32`.
        let all = instants();
        for from in all.iter().filter(|t| t.subsec_nanosecond() == 0) {
            for to in all.iter().filter(|t| t.subsec_nanosecond() == 0) {
                let seconds = to.as_second() - from.as_second();
                let window = Window {
                    from: *from,
                    to: *to,
                };
                assert_eq!(
                    window.whole_days(),
                    u32::try_from(seconds.max(0).div_euclid(DAY_SECONDS)).unwrap_or(u32::MAX),
                    "{from} {to}"
                );
                if to.as_second().rem_euclid(DAY_SECONDS) == 0 {
                    assert_eq!(
                        window.days(),
                        u32::try_from(u64::try_from(seconds).unwrap_or(0).div_ceil(86_400))
                            .unwrap_or(u32::MAX),
                        "{from} {to}"
                    );
                }
            }
        }
        // The whole range fits `u32`.
        let widest = Window {
            from: Timestamp::MIN,
            to: Timestamp::MAX,
        };
        assert!(widest.days() < u32::MAX && widest.days() > 7_000_000);
    }

    #[test]
    fn a_window_ending_a_fraction_of_a_second_past_a_midnight_has_that_day() {
        let window = |from: &str, to: &str| Window {
            from: ts(from),
            to: ts(to),
        };
        // It was 1 day: the half second is on the next day, and the series
        // (`simulate::bucket`) has an entry for it.
        let w = window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00.5Z");
        assert_eq!((w.days(), w.whole_days()), (2, 1));
        // Two days on from 06:00 ends at 06:00: three days touched (it read 2).
        let w = window("2026-12-01T06:00:00Z", "2026-12-03T06:00:00Z");
        assert_eq!((w.days(), w.whole_days()), (3, 2));
        // Within one second of a midnight.
        let w = window("2026-12-02T00:00:00.1Z", "2026-12-02T00:00:00.9Z");
        assert_eq!((w.days(), w.whole_days()), (1, 0));
    }

    #[test]
    fn effective_is_the_clamp_it_was_before_the_proof() {
        let all = instants();
        for first in &all {
            for (from, to) in [
                (all[3], all[all.len() - 4]),
                (Timestamp::MIN, Timestamp::MAX),
                (all[10], all[10]),
                (all[20], all[10]), // backwards: still `max` then `min`
            ] {
                let window = Window { from, to };
                let kept = window.effective(*first);
                assert_eq!(
                    kept.from,
                    first.max(&from).min(&to).to_owned(),
                    "{first} {from} {to}"
                );
                assert_eq!(kept.to, to);
                assert!(kept.from <= to);
                if from <= to {
                    assert!(kept.from >= from);
                }
            }
        }
    }

    #[test]
    fn back_is_checked_sub_with_the_earliest_instant_for_an_underflow() {
        let by = [
            Duration::ZERO,
            Duration::from_nanos(1),
            Duration::from_secs(1),
            Duration::from_hours(24),
            Duration::from_secs(400_000_000_000),
            Duration::from_secs(u64::MAX),
            Duration::MAX,
        ];
        for t in instants() {
            for by in by {
                let want = t.checked_sub(by).unwrap_or(Timestamp::MIN);
                assert_eq!(back(t, by), want, "{t} {by:?}");
                assert!(back(t, by) <= t);
            }
        }
    }
}
