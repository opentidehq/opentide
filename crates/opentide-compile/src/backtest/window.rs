//! The window a backtest measures (`specs/backtest.md`, The window): whole
//! UTC days, `[from, to)`, so that every run within one UTC day reads the
//! same window and a cache keyed on it stays valid all day.

use jiff::Timestamp;
use std::time::Duration;

use crate::json::{Json, Object};

/// Seconds in a UTC day.
pub const DAY_SECONDS: i64 = 86_400;
/// How long before now a day must have ended for its late data to have landed.
pub const SETTLE_SECONDS: i64 = 3_600;

/// A UTC interval `[from, to)`. A run belongs to it when its run time falls
/// inside ([`Window::contains`]).
///
/// [`Window::ending_before`] and [`Window::new`] make whole UTC days. The
/// effective window ([`Window::effective`]) starts at the first run that has
/// data, so it need not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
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
/// of range.
fn at(seconds: i64) -> Timestamp {
    Timestamp::from_second(seconds).unwrap_or(if seconds < 0 {
        Timestamp::MIN
    } else {
        Timestamp::MAX
    })
}

/// `t` moved back by `by`, the earliest instant when that is out of range.
pub(crate) fn back(t: Timestamp, by: Duration) -> Timestamp {
    t.checked_sub(by).unwrap_or(Timestamp::MIN)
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
    /// `to` minus `days` whole days.
    pub fn ending_before(now: Timestamp, days: u32) -> Self {
        let settled = now.as_second() - SETTLE_SECONDS;
        let to = settled.div_euclid(DAY_SECONDS) * DAY_SECONDS;
        Self {
            from: at(to - i64::from(days) * DAY_SECONDS),
            to: at(to),
        }
    }

    /// Whole days from `from` to `to`, rounded down; 0 when `to` is not after
    /// `from`.
    pub fn days(&self) -> u32 {
        let seconds = self.to.as_second() - self.from.as_second();
        u32::try_from(seconds.div_euclid(DAY_SECONDS).max(0)).unwrap_or(u32::MAX)
    }

    /// Whether `t` falls in `[from, to)`.
    pub fn contains(&self, t: Timestamp) -> bool {
        self.from <= t && t < self.to
    }

    /// The effective window: this one from the first run whose whole read span
    /// has data on the tenant (`first_run_with_data`), when that is later than
    /// `from`. Never before `from` and never after `to`.
    pub fn effective(&self, first_run_with_data: Timestamp) -> Self {
        Self {
            from: first_run_with_data.max(self.from).min(self.to),
            to: self.to,
        }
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

serialize_as_json!(Window);

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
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
    fn days_rounds_down_and_never_goes_negative() {
        let from = ts("2026-12-01T00:00:00Z");
        let day = |text: &str| Window { from, to: ts(text) };
        assert_eq!(day("2026-12-01T23:59:59Z").days(), 0);
        assert_eq!(day("2026-12-02T00:00:00Z").days(), 1);
        assert_eq!(day("2026-12-03T23:59:59Z").days(), 2);
        assert_eq!(
            Window {
                from: ts("2026-12-03T00:00:00Z"),
                to: from
            }
            .days(),
            0
        );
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
        assert_eq!(
            serde_json::to_string(&window).unwrap(),
            r#"{"from":"2026-11-20T00:00:00Z","to":"2026-12-04T00:00:00Z","days":14}"#
        );
    }

    #[test]
    fn back_moves_an_instant_earlier_and_stops_at_the_earliest() {
        assert_eq!(
            back(ts("2026-12-04T01:00:00Z"), Duration::from_hours(1)),
            ts("2026-12-04T00:00:00Z")
        );
        assert_eq!(back(Timestamp::MIN, Duration::from_secs(1)), Timestamp::MIN);
    }
}
