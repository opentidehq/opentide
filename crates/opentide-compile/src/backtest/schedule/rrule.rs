//! A recurrence rule's fire times in UTC (Datadog's `schedule.rrule`, RFC 5545
//! as the model's `rrule_problem` reads it): the subset a scheduled rule uses,
//! from `SECONDLY` to `WEEKLY`.
//!
//! Read: `FREQ`, `INTERVAL`, `UNTIL` (`YYYYMMDDTHHMMSSZ` or `YYYYMMDD`, the day
//! through its end), `WKST`, `BYSECOND`, `BYMINUTE`, `BYHOUR` and `BYDAY` (the
//! weekday alone: `MO` to `SU`). The series starts at `DTSTART`, which is the
//! block's `start` or, with none, the run's anchor, so that `--phases` moves a
//! rule with no start (**unverified**: Datadog does not say where an unset start
//! is). Each BY part expands or limits as RFC 5545's table says for the
//! frequency, and a time component with no BY part is `DTSTART`'s.
//!
//! Not modelled, each named: any other key (never ignored), a `DTSTART` inside
//! the rule, `COUNT`, `BYMONTH`, `BYMONTHDAY`, `BYYEARDAY`,
//! `BYWEEKNO`, `BYSETPOS`, an ordinal `BYDAY` (`1MO`), and `MONTHLY` and
//! `YEARLY`. A rule is never guessed.

use std::collections::BTreeMap;

use super::civil::{DAY, days_from_civil, weekday};
use crate::backtest::NotModelled;

const UNREADABLE: NotModelled =
    NotModelled::new("schedule::runs (a recurrence rule it cannot read)");
const TOO_MANY: NotModelled = NotModelled::new("schedule::runs (more than 1,000,000 runs)");
const TOO_LONG: NotModelled =
    NotModelled::new("schedule::runs (a recurrence rule over more than 10,000,000 periods)");
const UNKNOWN_KEY: NotModelled =
    NotModelled::new("schedule::runs (a recurrence rule key it does not model)");
/// The keys a rule may have: the others are refused by name, never ignored.
const SUPPORTED: [&str; 8] = [
    "FREQ", "INTERVAL", "UNTIL", "WKST", "BYSECOND", "BYMINUTE", "BYHOUR", "BYDAY",
];
/// The periods one rule is walked over at most (90 days of seconds is
/// 7,776,000): the work is the window's, and a window of years is refused
/// rather than walked.
const MAX_PERIODS: usize = 10_000_000;

/// The weekday names of a rule, Sunday as 0.
const DAYS: [&str; 7] = ["SU", "MO", "TU", "WE", "TH", "FR", "SA"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Freq {
    Secondly,
    Minutely,
    Hourly,
    Daily,
    Weekly,
}

/// A recurrence rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Rule {
    freq: Freq,
    interval: i64,
    by_second: Vec<u32>,
    by_minute: Vec<u32>,
    by_hour: Vec<u32>,
    by_day: Vec<u32>,
    wkst: u32,
    until: Option<i64>,
}

fn numbers(value: &str, high: u32) -> Result<Vec<u32>, NotModelled> {
    let mut read = value
        .split(',')
        .map(|item| {
            item.parse::<u32>()
                .ok()
                .filter(|item| *item <= high)
                .ok_or(UNREADABLE)
        })
        .collect::<Result<Vec<_>, _>>()?;
    read.sort_unstable();
    read.dedup();
    Ok(read)
}

fn weekday_of(name: &str) -> Result<u32, NotModelled> {
    if name
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_digit() || matches!(byte, b'+' | b'-'))
    {
        return Err(NotModelled::new("schedule::runs (an ordinal BYDAY)"));
    }
    DAYS.iter()
        .position(|day| *day == name)
        .and_then(|at| u32::try_from(at).ok())
        .ok_or(UNREADABLE)
}

/// `UNTIL` as the last second it keeps.
fn until(value: &str) -> Result<i64, NotModelled> {
    let digits = |text: &str| -> Option<i64> {
        (text.len() >= 2 && text.bytes().all(|byte| byte.is_ascii_digit()))
            .then(|| text.parse().ok())
            .flatten()
    };
    let date = value.get(..8).ok_or(UNREADABLE)?;
    let (year, month, day) = (
        digits(date.get(..4).ok_or(UNREADABLE)?).ok_or(UNREADABLE)?,
        digits(date.get(4..6).ok_or(UNREADABLE)?).ok_or(UNREADABLE)?,
        digits(date.get(6..8).ok_or(UNREADABLE)?).ok_or(UNREADABLE)?,
    );
    if !(1..=12).contains(&month) || !(1..=31).contains(&day) {
        return Err(UNREADABLE);
    }
    let midnight = days_from_civil(
        year,
        u32::try_from(month).map_err(|_| UNREADABLE)?,
        u32::try_from(day).map_err(|_| UNREADABLE)?,
    ) * DAY;
    match value.get(8..) {
        Some("") => Ok(midnight + DAY - 1),
        Some(time) => {
            let time = time
                .strip_prefix('T')
                .and_then(|time| time.strip_suffix('Z'))
                .ok_or(UNREADABLE)?;
            if time.len() != 6 {
                return Err(UNREADABLE);
            }
            let part =
                |at: usize| digits(time.get(at..at + 2).ok_or(UNREADABLE)?).ok_or(UNREADABLE);
            Ok(midnight + part(0)? * 3_600 + part(2)? * 60 + part(4)?)
        }
        None => Err(UNREADABLE),
    }
}

impl Rule {
    /// Reads `rrule`.
    pub(super) fn parse(rrule: &str) -> Result<Self, NotModelled> {
        let mut parts: BTreeMap<&str, &str> = BTreeMap::new();
        for part in rrule.split(';') {
            let (key, value) = part.split_once('=').ok_or(UNREADABLE)?;
            if value.is_empty() || parts.insert(key, value).is_some() {
                return Err(UNREADABLE);
            }
        }
        // DTSTART inside the rule would move every time: the start is the block's
        if parts.contains_key("DTSTART") {
            return Err(NotModelled::new(
                "schedule::runs (a recurrence rule with DTSTART)",
            ));
        }
        for (key, what) in [
            ("COUNT", "schedule::runs (a recurrence rule with COUNT)"),
            ("BYMONTH", "schedule::runs (a recurrence rule with BYMONTH)"),
            (
                "BYMONTHDAY",
                "schedule::runs (a recurrence rule with BYMONTHDAY)",
            ),
            (
                "BYYEARDAY",
                "schedule::runs (a recurrence rule with BYYEARDAY)",
            ),
            (
                "BYWEEKNO",
                "schedule::runs (a recurrence rule with BYWEEKNO)",
            ),
            (
                "BYSETPOS",
                "schedule::runs (a recurrence rule with BYSETPOS)",
            ),
        ] {
            if parts.contains_key(key) {
                return Err(NotModelled::new(what));
            }
        }
        // Every other key is refused: ignoring one (a misspelt BYHOUR) would
        // list runs of another rule.
        if parts.keys().any(|key| !SUPPORTED.contains(key)) {
            return Err(UNKNOWN_KEY);
        }
        let freq = match parts.get("FREQ").copied().ok_or(UNREADABLE)? {
            "SECONDLY" => Freq::Secondly,
            "MINUTELY" => Freq::Minutely,
            "HOURLY" => Freq::Hourly,
            "DAILY" => Freq::Daily,
            "WEEKLY" => Freq::Weekly,
            "MONTHLY" | "YEARLY" => {
                return Err(NotModelled::new(
                    "schedule::runs (a monthly or yearly recurrence rule)",
                ));
            }
            _ => return Err(UNREADABLE),
        };
        let interval = match parts.get("INTERVAL") {
            Some(text) => text
                .parse::<i64>()
                .ok()
                .filter(|n| *n > 0)
                .ok_or(UNREADABLE)?,
            None => 1,
        };
        let by_day = match parts.get("BYDAY") {
            Some(list) => {
                let mut days = list
                    .split(',')
                    .map(weekday_of)
                    .collect::<Result<Vec<_>, _>>()?;
                days.sort_unstable();
                days.dedup();
                days
            }
            None => Vec::new(),
        };
        Ok(Self {
            freq,
            interval,
            by_second: parts
                .get("BYSECOND")
                .map_or(Ok(Vec::new()), |v| numbers(v, 59))?,
            by_minute: parts
                .get("BYMINUTE")
                .map_or(Ok(Vec::new()), |v| numbers(v, 59))?,
            by_hour: parts
                .get("BYHOUR")
                .map_or(Ok(Vec::new()), |v| numbers(v, 23))?,
            by_day,
            wkst: parts.get("WKST").map_or(Ok(1), |v| weekday_of(v))?,
            until: parts.get("UNTIL").map(|v| until(v)).transpose()?,
        })
    }

    /// The seconds a period of the frequency is, and how far back from a
    /// period's time its expanded times can lie.
    fn unit(&self) -> (i64, i64) {
        match self.freq {
            Freq::Secondly => (1, 1),
            Freq::Minutely => (60, 60),
            Freq::Hourly => (3_600, 3_600),
            Freq::Daily => (DAY, DAY),
            Freq::Weekly => (7 * DAY, 7 * DAY),
        }
    }

    /// The times of one period whose time is `p`, before the window and the
    /// start are applied.
    fn period(&self, p: i64, start: i64) -> Vec<i64> {
        let day = p.div_euclid(DAY);
        let into = p.rem_euclid(DAY);
        let (h, m, s) = (
            u32::try_from(into / 3_600).unwrap_or(0),
            u32::try_from(into / 60 % 60).unwrap_or(0),
            u32::try_from(into % 60).unwrap_or(0),
        );
        let or = |list: &[u32], own: u32| {
            if list.is_empty() {
                vec![own]
            } else {
                list.to_vec()
            }
        };
        let in_list = |list: &[u32], value: u32| list.is_empty() || list.contains(&value);
        let at = |day: i64, h: u32, m: u32, s: u32| {
            day * DAY + i64::from(h) * 3_600 + i64::from(m) * 60 + i64::from(s)
        };
        let mut times = Vec::new();
        match self.freq {
            Freq::Secondly => {
                if in_list(&self.by_second, s)
                    && in_list(&self.by_minute, m)
                    && in_list(&self.by_hour, h)
                    && in_list(&self.by_day, weekday(day))
                {
                    times.push(p);
                }
            }
            Freq::Minutely => {
                if in_list(&self.by_minute, m)
                    && in_list(&self.by_hour, h)
                    && in_list(&self.by_day, weekday(day))
                {
                    times.extend(or(&self.by_second, s).into_iter().map(|s| at(day, h, m, s)));
                }
            }
            Freq::Hourly => {
                if in_list(&self.by_hour, h) && in_list(&self.by_day, weekday(day)) {
                    for m in or(&self.by_minute, m) {
                        for s in or(&self.by_second, s) {
                            times.push(at(day, h, m, s));
                        }
                    }
                }
            }
            Freq::Daily | Freq::Weekly => {
                let days: Vec<i64> = if self.freq == Freq::Daily {
                    if in_list(&self.by_day, weekday(day)) {
                        vec![day]
                    } else {
                        Vec::new()
                    }
                } else if self.by_day.is_empty() {
                    // the weekday of the start, in the week this period is
                    let own = weekday(start.div_euclid(DAY));
                    vec![day + i64::from((own + 7 - self.wkst) % 7)]
                } else {
                    self.by_day
                        .iter()
                        .map(|wd| day + i64::from((wd + 7 - self.wkst) % 7))
                        .collect()
                };
                for day in days {
                    for h in or(&self.by_hour, h) {
                        for m in or(&self.by_minute, m) {
                            for s in or(&self.by_second, s) {
                                times.push(at(day, h, m, s));
                            }
                        }
                    }
                }
            }
        }
        times.sort_unstable();
        times.dedup();
        times
    }

    /// The fire times in `[from, to)` of the series that starts at `start`
    /// (seconds since the epoch), in order; at most `cap` of them.
    pub(super) fn fires(
        &self,
        start: i64,
        from: i64,
        to: i64,
        cap: usize,
    ) -> Result<Vec<i64>, NotModelled> {
        let mut fires = Vec::new();
        let (unit, slack) = self.unit();
        let step = self.interval.saturating_mul(match self.freq {
            Freq::Weekly => 7 * DAY,
            _ => unit,
        });
        // The time of period 0: the start, or for a week the start of the
        // week (WKST) it is in, at the start's time of day.
        let first = if self.freq == Freq::Weekly {
            let day = start.div_euclid(DAY);
            let back = i64::from((weekday(day) + 7 - self.wkst) % 7);
            (day - back) * DAY + start.rem_euclid(DAY)
        } else {
            start
        };
        let lowest = from.max(start);
        let mut p = ((lowest - slack - first).div_euclid(step)).max(0);
        let mut periods = 0_usize;
        loop {
            let time = first.saturating_add(p.saturating_mul(step));
            // the start of the unit the period's times are in
            let floor = time - time.rem_euclid(if self.freq == Freq::Weekly { DAY } else { unit });
            if floor >= to {
                break;
            }
            periods += 1;
            if periods > MAX_PERIODS {
                return Err(TOO_LONG);
            }
            for t in self.period(time, start) {
                if t >= lowest && t < to && self.until.is_none_or(|until| t <= until) {
                    if fires.len() >= cap {
                        return Err(TOO_MANY);
                    }
                    fires.push(t);
                }
            }
            p += 1;
        }
        fires.sort_unstable();
        fires.dedup();
        Ok(fires)
    }
}
