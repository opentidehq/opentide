//! A cron expression's fire times, as instants (`specs/backtest.md`, Schedules and
//! runs): Splunk's `cron_schedule` and Graylog's `schedule.cron`, which are two
//! dialects told apart by their fields.
//!
//! - **Five fields** (Splunk, Vixie cron): minute, hour, day of month, month,
//!   day of week (`0` to `7`, `0` and `7` Sunday, or `SUN` to `SAT`). When both
//!   day fields are restricted (neither starts with `*`) a day fires if
//!   *either* matches; otherwise both must.
//! - **Six or seven fields** (Graylog, Quartz): second, minute, hour, day of
//!   month, month, day of week (`1` Sunday to `7`, or names), and an optional
//!   year. Exactly one day field is `?` (an expression that leaves none, or both, is refused: Quartz itself rejects it). Day of month
//!   `L` (last day) and `L-n`, day of week `nL` (last such weekday of the
//!   month) and `n#k` (the kth) are read; `W` (the nearest weekday) is not.
//!
//! Lists, ranges, steps (`*/7`, `a-b/n`, `a/n`) and month and day names are read
//! in both. A step restarts at each field's start: `*/7` over minutes fires at
//! `:00`, `:07`, ... `:56` and then `:00` again, four minutes later.
//!
//! The fire times of a window are listed a day at a time, from the sets of each
//! field, so the work is the number of days plus the number of fire times.

use std::collections::BTreeSet;

use super::capped;
use super::civil::{DAY, civil_from_days, days_in_month, weekday};
use super::zone::Zone;
use crate::backtest::NotModelled;

const UNREADABLE: NotModelled =
    NotModelled::new("schedule::runs (a cron expression it cannot read)");
const WIDTH: NotModelled =
    NotModelled::new("schedule::runs (a cron expression of other than 5, 6 or 7 fields)");
const NEAREST_WEEKDAY: NotModelled =
    NotModelled::new("schedule::runs (a Quartz W day of the month)");
const DAY_FIELDS: NotModelled = NotModelled::new(
    "schedule::runs (a Quartz expression that does not leave exactly one day field to ?)",
);

const MONTHS: [&str; 12] = [
    "JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG", "SEP", "OCT", "NOV", "DEC",
];
const DAYS: [&str; 7] = ["SUN", "MON", "TUE", "WED", "THU", "FRI", "SAT"];

/// One field read: its values and the day-field forms.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per form a cron field can take, read together"
)]
struct Field {
    values: BTreeSet<u32>,
    /// The field starts with `*` (Vixie's rule for the two day fields).
    star: bool,
    /// Some part of the field has a step (`/n`).
    stepped: bool,
    /// The field is `?` (Quartz: no value for this day field).
    any: bool,
    /// Day of month `L`.
    last: bool,
    /// Day of month `L-n`: the offsets from the last day.
    last_offsets: BTreeSet<u32>,
    /// Day of week `nL`: the last such weekday of the month (Sunday as 0).
    last_weekdays: BTreeSet<u32>,
    /// Day of week `n#k`: `(weekday, k)`.
    nth: BTreeSet<(u32, u32)>,
}

/// Which day field a [`Field`] is read as, or neither.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Plain,
    DayOfMonth,
    DayOfWeek,
}

/// A cron expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Cron {
    quartz: bool,
    seconds: BTreeSet<u32>,
    minutes: BTreeSet<u32>,
    hours: BTreeSet<u32>,
    /// The hour field fires several times a day ([`several_times`]): a run is
    /// every real instant of a matching local time, where a fixed hour fires
    /// once (see `zone.rs`).
    hour_wild: bool,
    day_of_month: Field,
    months: BTreeSet<u32>,
    day_of_week: Field,
    years: Option<BTreeSet<u32>>,
}

fn number(text: &str, names: &[&str], names_from: u32) -> Option<u32> {
    if let Some(at) = names
        .iter()
        .position(|name| name.eq_ignore_ascii_case(text))
    {
        return u32::try_from(at).ok().map(|at| at + names_from);
    }
    if text.is_empty() || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

/// A field of `text` over `low..=high`, with `names` counted from `names_from`.
fn field(
    text: &str,
    (low, high): (u32, u32),
    (names, names_from): (&[&str], u32),
    kind: Kind,
    quartz: bool,
) -> Result<Field, NotModelled> {
    let mut read = Field::default();
    for part in text.split(',') {
        if part == "?" {
            if !quartz || kind == Kind::Plain {
                return Err(UNREADABLE);
            }
            read.any = true;
            continue;
        }
        let (base, step) = match part.split_once('/') {
            Some((base, step)) => {
                let step = step.parse::<u32>().ok().filter(|step| *step > 0);
                (base, Some(step.ok_or(UNREADABLE)?))
            }
            None => (part, None),
        };
        if kind == Kind::DayOfMonth && quartz && step.is_none() {
            if base.eq_ignore_ascii_case("L") {
                read.last = true;
                continue;
            }
            if let Some(offset) = base.strip_prefix("L-").or_else(|| base.strip_prefix("l-")) {
                read.last_offsets
                    .insert(offset.parse().map_err(|_| UNREADABLE)?);
                continue;
            }
            if base.to_ascii_uppercase().ends_with('W') {
                return Err(NEAREST_WEEKDAY);
            }
        }
        if kind == Kind::DayOfWeek && quartz && step.is_none() {
            // Quartz counts Sunday as 1: the weekday is Sunday-zero from here on
            let weekday = |day: &str| {
                number(day, names, names_from)
                    .filter(|day| (low..=high).contains(day))
                    .map(|day| day - 1)
                    .ok_or(UNREADABLE)
            };
            if let Some((day, nth)) = base.split_once('#') {
                let nth = nth.parse::<u32>().ok().filter(|nth| (1..=5).contains(nth));
                read.nth.insert((weekday(day)?, nth.ok_or(UNREADABLE)?));
                continue;
            }
            if let Some(day) = base.strip_suffix(['L', 'l']).filter(|day| !day.is_empty()) {
                read.last_weekdays.insert(weekday(day)?);
                continue;
            }
        }
        read.stepped |= step.is_some();
        let (first, last) = if base == "*" {
            read.star = true;
            (low, high)
        } else if let Some((first, last)) = base.split_once('-') {
            (
                number(first, names, names_from).ok_or(UNREADABLE)?,
                number(last, names, names_from).ok_or(UNREADABLE)?,
            )
        } else {
            let first = number(base, names, names_from).ok_or(UNREADABLE)?;
            (first, if step.is_some() { high } else { first })
        };
        if first < low || last > high || first > last {
            return Err(UNREADABLE);
        }
        let mut value = first;
        while value <= last {
            read.values.insert(value);
            value += step.unwrap_or(1);
        }
    }
    Ok(read)
}

/// Whether the hour field fires several times a day (`specs/backtest.md` 1.6, and 1.7 for `2/24`),
/// decided from the hours it selects: all 24 (`*`, `0-23`, a full list), or a
/// step that selects more than one (`*/2`, `0/2`, `0-23/2`). A single hour, a
/// step that selects one (`2/24`), and a list or range short of 24 (`1-3`,
/// `0,12`) is a fixed hour.
fn several_times(hours: &Field) -> bool {
    hours.values.len() == 24 || (hours.stepped && hours.values.len() > 1)
}

fn set(text: &str, range: (u32, u32)) -> Result<BTreeSet<u32>, NotModelled> {
    Ok(field(text, range, (&[], 0), Kind::Plain, false)?.values)
}

impl Cron {
    /// Reads `expression`: five fields are Vixie's, six or seven Quartz's.
    pub(super) fn parse(expression: &str) -> Result<Self, NotModelled> {
        let fields: Vec<&str> = expression.split_whitespace().collect();
        match fields.len() {
            5 => {
                let hours = field(fields[1], (0, 23), (&[], 0), Kind::Plain, false)?;
                let mut day_of_week = field(fields[4], (0, 7), (&DAYS, 0), Kind::DayOfWeek, false)?;
                // 7 is Sunday too
                if day_of_week.values.remove(&7) {
                    day_of_week.values.insert(0);
                }
                Ok(Self {
                    quartz: false,
                    seconds: BTreeSet::from([0]),
                    minutes: set(fields[0], (0, 59))?,
                    hour_wild: several_times(&hours),
                    hours: hours.values,
                    day_of_month: field(fields[2], (1, 31), (&[], 0), Kind::DayOfMonth, false)?,
                    months: field(fields[3], (1, 12), (&MONTHS, 1), Kind::Plain, false)?.values,
                    day_of_week,
                    years: None,
                })
            }
            6 | 7 => {
                let hours = field(fields[2], (0, 23), (&[], 0), Kind::Plain, true)?;
                let day_of_week = field(fields[5], (1, 7), (&DAYS, 1), Kind::DayOfWeek, true)?;
                // Quartz counts Sunday as 1: Sunday-zero is one less
                let shift = |values: &BTreeSet<u32>| -> BTreeSet<u32> {
                    values.iter().map(|value| value - 1).collect()
                };
                let day_of_week = Field {
                    values: shift(&day_of_week.values),
                    ..day_of_week
                };
                let day_of_month = field(fields[3], (1, 31), (&[], 0), Kind::DayOfMonth, true)?;
                if day_of_month.any == day_of_week.any {
                    return Err(DAY_FIELDS);
                }
                Ok(Self {
                    quartz: true,
                    seconds: set(fields[0], (0, 59))?,
                    minutes: set(fields[1], (0, 59))?,
                    hour_wild: several_times(&hours),
                    hours: hours.values,
                    day_of_month,
                    months: field(fields[4], (1, 12), (&MONTHS, 1), Kind::Plain, true)?.values,
                    day_of_week,
                    years: match fields.get(6) {
                        Some(years) => Some(set(years, (1970, 2099))?),
                        None => None,
                    },
                })
            }
            _ => Err(WIDTH),
        }
    }

    /// Whether the date `year-month-day`, a `weekday` (Sunday 0), fires.
    fn day_fires(&self, year: i64, month: u32, day: u32, weekday: u32) -> bool {
        if !self.months.contains(&month) {
            return false;
        }
        if let Some(years) = &self.years
            && !u32::try_from(year).is_ok_and(|year| years.contains(&year))
        {
            return false;
        }
        let last = days_in_month(year, month);
        let of_month = &self.day_of_month;
        let month_matches = of_month.values.contains(&day)
            || (of_month.last && day == last)
            || of_month
                .last_offsets
                .iter()
                .any(|offset| last.checked_sub(*offset) == Some(day));
        let of_week = &self.day_of_week;
        let week_matches = of_week.values.contains(&weekday)
            || of_week
                .nth
                .iter()
                .any(|(wanted, nth)| *wanted == weekday && (day - 1) / 7 + 1 == *nth)
            || (of_week.last_weekdays.contains(&weekday) && day + 7 > last);
        if self.quartz {
            // exactly one day field is `?` (read refuses the rest)
            if of_month.any {
                week_matches
            } else {
                month_matches
            }
        } else if of_month.star || of_week.star {
            month_matches && week_matches
        } else {
            month_matches || week_matches
        }
    }

    /// The fire times in `[from, to)` (seconds since the epoch, to the second),
    /// in order, of the expression on the zone's clock; at most `cap` of them.
    /// It walks every day of the window (and one either side, for the zone's
    /// offset), so its work is the days plus the fire times, whatever the
    /// expression. A time the clock skips or repeats is read as `zone.rs` says:
    /// every real instant for a wildcard or step in the hour, one for a fixed
    /// hour. The cap counts distinct instants.
    pub(super) fn fires(
        &self,
        zone: &Zone,
        from: i64,
        to: i64,
        cap: usize,
    ) -> Result<Vec<i64>, NotModelled> {
        let mut fires = Vec::new();
        if to <= from {
            return Ok(fires);
        }
        let (first_day, last_day) = days_around(zone, from, to);
        for day in first_day..=last_day {
            let (year, month, of_month) = civil_from_days(day);
            if !self.day_fires(year, month, of_month, weekday(day)) {
                continue;
            }
            for hour in &self.hours {
                for minute in &self.minutes {
                    for second in &self.seconds {
                        let local = day * DAY
                            + i64::from(*hour) * 3_600
                            + i64::from(*minute) * 60
                            + i64::from(*second);
                        let instants = if self.hour_wild {
                            zone.instants(local)?
                        } else {
                            vec![zone.instant(local)?]
                        };
                        for t in instants {
                            if t >= from && t < to {
                                fires.push(t);
                            }
                        }
                        capped(&mut fires, cap)?;
                    }
                }
            }
        }
        fires.sort_unstable();
        fires.dedup();
        Ok(fires)
    }
}

/// The days `fires` walks for `[from, to)`: the days of the window on the
/// zone's clock, and one either side.
///
/// The margin finds no fire in the zones there are: a fire in `[from, to)` is
/// on a local day of the window, since no zone's clock jumps over a midnight
/// (a gap shifts a skipped time later by its length, within its day). It is
/// kept for a clock that does, so that no fire is lost. No test can tell it
/// from its absence, so `.cargo/mutants.toml` leaves the function out.
fn days_around(zone: &Zone, from: i64, to: i64) -> (i64, i64) {
    (
        zone.local(from).div_euclid(DAY) - 1,
        zone.local(to - 1).div_euclid(DAY) + 1,
    )
}

#[cfg(test)]
mod tests {
    use super::super::TOO_MANY;
    use super::*;

    #[test]
    fn the_cap_counts_distinct_instants() {
        // 02:30 and 03:30 are one instant on the day Paris skips 02:xx
        let zone = Zone::get("Europe/Paris").unwrap();
        let cron = Cron::parse("30 2,3 * * *").unwrap();
        let day = 1_806_192_000; // 2027-03-28T00:00Z
        let fires = cron.fires(&zone, day, day + 86_400, 1);
        assert!(fires.is_ok(), "{fires:?}");
        assert_eq!(fires.unwrap().len(), 1);
    }

    fn instant(text: &str) -> i64 {
        text.parse::<jiff::Timestamp>().unwrap().as_second()
    }

    #[test]
    fn a_number_is_digits_only_or_a_name() {
        let months = ["JAN", "FEB", "MAR"];
        assert_eq!(number("5", &[], 0), Some(5));
        assert_eq!(number("007", &[], 0), Some(7));
        assert_eq!(number("feb", &months, 1), Some(2));
        // a sign is not a digit, though `parse` takes a plus
        assert_eq!(number("+5", &[], 0), None);
        assert_eq!(number("-5", &[], 0), None);
        assert_eq!(number("5x", &[], 0), None);
        assert_eq!(number("", &[], 0), None);
        // too large for a `u32`
        assert_eq!(number("99999999999", &[], 0), None);
    }

    #[test]
    fn a_wildcard_hour_across_a_fold_is_stopped_by_the_cap_whatever_the_count_jumps_to() {
        // Paris on 2026-10-25: 02:30 happens twice, so one local time pushes two
        // instants and the count can pass the cap without equalling it.
        let zone = Zone::get("Europe/Paris").unwrap();
        let cron = Cron::parse("30 */2 * * *").unwrap();
        let (from, to) = (
            instant("2026-10-24T22:00:00Z"),
            instant("2026-10-25T23:00:00Z"),
        );
        // twelve local times, one of them twice: thirteen distinct instants
        let all = cron.fires(&zone, from, to, 13).unwrap();
        assert_eq!(all.len(), 13);
        assert_eq!(cron.fires(&zone, from, to, 12), Err(TOO_MANY));
        assert_eq!(cron.fires(&zone, from, to, 1), Err(TOO_MANY));
    }
}
