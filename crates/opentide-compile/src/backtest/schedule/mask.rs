//! Exabeam's recurrences as a mask over the 4-minute runs
//! (`extract/exabeam.rs` writes them, one expression each, all in UTC):
//!
//! | expression | keeps a run time that |
//! |---|---|
//! | `day 08:00Z-17:00Z` | is in the span, any day |
//! | `week monday,friday 08:00Z-17:00Z` | is in the span on one of those weekdays |
//! | `month 1,15,last 08:00Z-17:00Z` | is in the span on one of those days of the month (`last` the last day; a 31st is not in a 30-day month) |
//! | `days monday-friday 08:00Z-17:00Z` | is in the span from the first weekday to the last, counted round the week |
//!
//! A span is `[from, to)`: whether the end is inclusive is not confirmed by a
//! vendor source (**unverified**, as `Extracted::unverified` says). A span whose
//! `from` is later than its `to` is overnight: it runs from `from` to midnight
//! on a day the expression names and from midnight to `to` on the day after, so
//! its days name the day it starts (**unverified** too: the reading is the
//! spec's, no vendor source states it). A span of equal ends is empty.

use super::civil::{DAY, civil_from_days, days_in_month, weekday};
use crate::backtest::NotModelled;

const UNREADABLE: NotModelled =
    NotModelled::new("schedule::runs (a mask expression it cannot read)");

const WEEKDAYS: [&str; 7] = [
    "sunday",
    "monday",
    "tuesday",
    "wednesday",
    "thursday",
    "friday",
    "saturday",
];

/// Which days of a recurrence fire.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Days {
    Every,
    /// Weekdays, Sunday as 0.
    Weekdays(Vec<u32>),
    /// Days of the month, and whether the last day counts.
    Month {
        days: Vec<u32>,
        last: bool,
    },
}

/// One recurrence of a mask.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Recurrence {
    days: Days,
    /// Seconds into the day.
    from: i64,
    to: i64,
}

/// `HH:MMZ` as seconds into the day.
fn time(text: &str) -> Result<i64, NotModelled> {
    let (hour, minute) = text
        .strip_suffix('Z')
        .and_then(|text| text.split_once(':'))
        .ok_or(UNREADABLE)?;
    let hour: i64 = hour.parse().map_err(|_| UNREADABLE)?;
    let minute: i64 = minute.parse().map_err(|_| UNREADABLE)?;
    if !(0..24).contains(&hour) || !(0..60).contains(&minute) {
        return Err(UNREADABLE);
    }
    Ok(hour * 3_600 + minute * 60)
}

fn weekday_named(name: &str) -> Result<u32, NotModelled> {
    WEEKDAYS
        .iter()
        .position(|day| *day == name)
        .and_then(|at| u32::try_from(at).ok())
        .ok_or(UNREADABLE)
}

impl Recurrence {
    /// Reads one expression of the table above.
    pub(super) fn parse(expression: &str) -> Result<Self, NotModelled> {
        let words: Vec<&str> = expression.split_whitespace().collect();
        let (days, span) = match words.as_slice() {
            ["day", span] => (Days::Every, *span),
            ["week", list, span] => (
                Days::Weekdays(
                    list.split(',')
                        .map(weekday_named)
                        .collect::<Result<_, _>>()?,
                ),
                *span,
            ),
            ["month", list, span] => {
                let mut days = Vec::new();
                let mut with_last = false;
                for item in list.split(',') {
                    if *item == *"last" {
                        with_last = true;
                    } else {
                        let day: u32 = item.parse().map_err(|_| UNREADABLE)?;
                        if !(1..=31).contains(&day) {
                            return Err(UNREADABLE);
                        }
                        days.push(day);
                    }
                }
                (
                    Days::Month {
                        days,
                        last: with_last,
                    },
                    *span,
                )
            }
            ["days", range, span] => {
                let (first, last) = range.split_once('-').ok_or(UNREADABLE)?;
                let (first, last) = (weekday_named(first)?, weekday_named(last)?);
                // round the week: friday-monday is friday, saturday, sunday, monday
                let mut days = vec![first];
                let mut day = first;
                while day != last {
                    day = (day + 1) % 7;
                    days.push(day);
                }
                (Days::Weekdays(days), *span)
            }
            _ => return Err(UNREADABLE),
        };
        let (from, to) = span.split_once('-').ok_or(UNREADABLE)?;
        Ok(Self {
            days,
            from: time(from)?,
            to: time(to)?,
        })
    }

    /// Whether the day `days` since the epoch is one the recurrence names.
    fn names(&self, day: i64) -> bool {
        match &self.days {
            Days::Every => true,
            Days::Weekdays(weekdays) => weekdays.contains(&weekday(day)),
            Days::Month { days, last } => {
                let (year, month, of_month) = civil_from_days(day);
                days.contains(&of_month) || (*last && of_month == days_in_month(year, month))
            }
        }
    }

    /// Whether the local time `t` (seconds since the epoch on the zone's clock) is
    /// one the recurrence keeps.
    pub(super) fn keeps(&self, t: i64) -> bool {
        let day = t.div_euclid(DAY);
        let into = t.rem_euclid(DAY);
        if self.from <= self.to {
            self.names(day) && self.from <= into && into < self.to
        } else {
            (self.names(day) && into >= self.from) || (self.names(day - 1) && into < self.to)
        }
    }
}
