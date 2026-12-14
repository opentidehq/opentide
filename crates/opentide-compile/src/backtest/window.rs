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
    /// `to` minus `days` whole days. `days` is not checked here: the file's
    /// `window` is held to 1 to 90 days where it is read (issue 01).
    pub fn ending_before(now: Timestamp, days: u32) -> Self {
        let settled = now.as_second() - SETTLE_SECONDS;
        let to = settled.div_euclid(DAY_SECONDS) * DAY_SECONDS;
        Self {
            from: at(to - i64::from(days) * DAY_SECONDS),
            to: at(to),
        }
    }

    /// The length of the window in days, rounded up: 0 when `to` is not after
    /// `from`. For a window of whole days it is their number, and for one
    /// clipped at the start (`to` a midnight) it is the UTC days it touches,
    /// which is the length of the `daily` series and what the report prints as
    /// `days`. A window whose `to` is not a midnight, and falls no later in
    /// the day than its `from` does, touches one calendar day more than this
    /// (06:00 to 06:00 two days on touches three): the simulator's `daily`
    /// then has one more entry than `days()`. No window here is like that (the effective
    /// window keeps `to` at a midnight), so it is stated, not handled.
    pub fn days(&self) -> u32 {
        let seconds = self.to.as_second() - self.from.as_second();
        u32::try_from(u64::try_from(seconds).unwrap_or(0).div_ceil(86_400)).unwrap_or(u32::MAX)
    }

    /// The whole days from `from` to `to`, rounded down: what "an effective
    /// window under 3 days" reads. Less than [`Window::days`] when `from` is
    /// not a midnight.
    pub fn whole_days(&self) -> u32 {
        let seconds = self.to.as_second() - self.from.as_second();
        u32::try_from(seconds.max(0).div_euclid(DAY_SECONDS)).unwrap_or(u32::MAX)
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
                        "--from and --to span {} days; the longest window is {}",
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
            format!(
                "--from and --to span {} days; the longest window is {max}",
                max + 1
            )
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
}
