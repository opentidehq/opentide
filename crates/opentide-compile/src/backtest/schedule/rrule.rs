//! A recurrence rule's fire times, as instants (Datadog's `schedule.rrule`, RFC 5545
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

use super::capped;
use super::civil::{DAY, civil_from_days, days_from_civil, weekday};
use super::zone::Zone;
use crate::backtest::NotModelled;

const UNREADABLE: NotModelled =
    NotModelled::new("schedule::runs (a recurrence rule it cannot read)");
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

/// Counts one more period of a walk: past [`MAX_PERIODS`] the rule is
/// refused rather than walked on.
fn count_period(periods: &mut usize) -> Result<(), NotModelled> {
    *periods += 1;
    if *periods > MAX_PERIODS {
        Err(TOO_LONG)
    } else {
        Ok(())
    }
}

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
    until: Option<Until>,
}

/// Where `UNTIL` ends the series.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Until {
    /// The last instant it keeps (a date-time, in UTC).
    Instant(i64),
    /// The last day it keeps, on the zone's clock (a date).
    Day(i64),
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

/// `UNTIL`: a date-time is an instant, a date is that day on the zone's clock.
fn until(value: &str) -> Result<Until, NotModelled> {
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
        Some("") => Ok(Until::Day(midnight / DAY)),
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
            Ok(Until::Instant(
                midnight + part(0)? * 3_600 + part(2)? * 60 + part(4)?,
            ))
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

    /// `value`'s list, or `[own]` when the rule names none.
    fn or(list: &[u32], own: u32) -> Vec<u32> {
        if list.is_empty() {
            vec![own]
        } else {
            list.to_vec()
        }
    }

    fn allows(list: &[u32], value: u32) -> bool {
        list.is_empty() || list.contains(&value)
    }

    /// The times of one period of a `SECONDLY`, `MINUTELY` or `HOURLY` rule
    /// whose time is the instant `p`: the period steps in elapsed time (a
    /// minute is a minute through a change of the clock), and `BYHOUR`,
    /// `BYDAY` and the like read the zone's clock at `p`. A time component with
    /// no BY part is `DTSTART`'s (RFC 5545), on `start`'s clock `(minute,
    /// second)`: an hourly rule keeps its minute and second, a minutely rule its
    /// second, so a zone whose offset changes by half an hour keeps the
    /// start's minute. The expansions are offsets from `p`, so a repeated hour
    /// is walked twice, each pass at its own instants.
    fn elapsed_period(&self, zone: &Zone, p: i64, start: (u32, u32)) -> Vec<i64> {
        let local = zone.local(p);
        let day = local.div_euclid(DAY);
        let into = local.rem_euclid(DAY);
        let (h, m, s) = (
            u32::try_from(into / 3_600).unwrap_or(0),
            u32::try_from(into / 60 % 60).unwrap_or(0),
            u32::try_from(into % 60).unwrap_or(0),
        );
        let day_ok = Self::allows(&self.by_day, weekday(day));
        let mut times = Vec::new();
        match self.freq {
            Freq::Secondly => {
                if Self::allows(&self.by_second, s)
                    && Self::allows(&self.by_minute, m)
                    && Self::allows(&self.by_hour, h)
                    && day_ok
                {
                    times.push(p);
                }
            }
            Freq::Minutely => {
                if Self::allows(&self.by_minute, m) && Self::allows(&self.by_hour, h) && day_ok {
                    for second in Self::or(&self.by_second, start.1) {
                        times.push(p + i64::from(second) - i64::from(s));
                    }
                }
            }
            Freq::Hourly => {
                if Self::allows(&self.by_hour, h) && day_ok {
                    for minute in Self::or(&self.by_minute, start.0) {
                        for second in Self::or(&self.by_second, start.1) {
                            times.push(
                                p + (i64::from(minute) - i64::from(m)) * 60 + i64::from(second)
                                    - i64::from(s),
                            );
                        }
                    }
                }
            }
            Freq::Daily | Freq::Weekly => {}
        }
        times
    }

    /// Whether the nominal local time `n` (seconds on the zone's clock) is one
    /// the rule fires at, for the times a gap skips: `BYHOUR` names its hour.
    /// Only a `SECONDLY` or `MINUTELY` rule is asked: an `HOURLY` one never
    /// reads a gap ([`Self::local_hours`] places `INTERVAL=1`, and a larger one
    /// is refused across any change of the clock from a day before its start,
    /// which holds every gap [`Self::elapsed`] reads).
    fn names(&self, n: i64, start: (u32, u32)) -> bool {
        let day = n.div_euclid(DAY);
        let into = n.rem_euclid(DAY);
        let (h, m, s) = (
            u32::try_from(into / 3_600).unwrap_or(0),
            u32::try_from(into / 60 % 60).unwrap_or(0),
            u32::try_from(into % 60).unwrap_or(0),
        );
        let (minute, second) = match self.freq {
            Freq::Minutely => (
                Self::allows(&self.by_minute, m),
                Self::allows(&Self::or(&self.by_second, start.1), s),
            ),
            _ => (
                Self::allows(&self.by_minute, m),
                Self::allows(&self.by_second, s),
            ),
        };
        self.by_hour.contains(&h) && minute && second && Self::allows(&self.by_day, weekday(day))
    }

    /// The fire times of a `SECONDLY`, `MINUTELY` or `HOURLY` rule.
    ///
    /// A `BYHOUR` is a fixed local hour (`zone.rs`): a repeated time fires once,
    /// at its first occurrence (a candidate is kept only if its local time reads
    /// back to it), and a time a gap skips fires once, shifted by the gap (the
    /// gap's nominal times are read for it, whatever the elapsed steps).
    fn elapsed(
        &self,
        zone: &Zone,
        start: (i64, i64),
        window: (i64, i64),
        cap: usize,
    ) -> Result<Vec<i64>, NotModelled> {
        if self.freq == Freq::Hourly && self.interval == 1 {
            return self.local_hours(zone, start, window, cap);
        }
        let (from, to) = window;
        let (start_wall, start) = start;
        let at = start_wall.rem_euclid(DAY);
        let clock = (
            u32::try_from(at / 60 % 60).unwrap_or(0),
            u32::try_from(at % 60).unwrap_or(0),
        );
        // The steps are elapsed time, and RFC 5545's are local: after a change of
        // the clock anywhere from the start they differ (and move against the
        // local hours a `BYHOUR` names): refused, never a guessed run. A start
        // that the clock skips resolves to after its change, so the search
        // begins a day before it (backtest 1.7).
        if self.interval > 1
            && let Some(change) = zone.changes(start.saturating_sub(DAY), to).first()
        {
            return Err(self.interval_change(zone, *change));
        }
        let (unit, slack) = match self.freq {
            Freq::Secondly => (1, 1),
            Freq::Minutely => (60, 60),
            _ => (3_600, 3_600),
        };
        let step = self.interval.saturating_mul(unit);
        let lowest = from.max(start);
        let mut p = ((lowest - slack - start).div_euclid(step)).max(0);
        let mut fires = Vec::new();
        let mut periods = 0_usize;
        let fixed = !self.by_hour.is_empty();
        loop {
            let time = start.saturating_add(p.saturating_mul(step));
            // every time of the period is within `slack` before it, or after
            if time.saturating_sub(slack) >= to {
                break;
            }
            count_period(&mut periods)?;
            for t in self.elapsed_period(zone, time, clock) {
                if t >= lowest
                    && t < to
                    && zone.local(t) >= start_wall
                    && self.keeps_until(zone, t)
                    && (!fixed || self.fixed_hour(zone, t)?)
                {
                    fires.push(t);
                    capped(&mut fires, cap)?;
                }
            }
            p += 1;
        }
        // a rule without BYHOUR names no time of a gap, and one with an INTERVAL
        // over 1 has no change of the clock here (refused above)
        for (first, jump) in zone.gaps(lowest, to) {
            for n in first..first + jump {
                if !self.names(n, clock) {
                    continue;
                }
                let t = zone.instant(n)?;
                // a time before the start's own on the clock is not in the series
                if n >= start_wall && t >= from && t < to && self.keeps_until(zone, t) {
                    fires.push(t);
                    capped(&mut fires, cap)?;
                }
            }
        }
        Ok(fires)
    }

    /// Whether `t`, a candidate of a rule with `BYHOUR`, is a fixed local hour:
    /// its local time is in an hour the rule names (a minute moved to the
    /// start's can cross a change of the clock into another hour) and is the
    /// first instant of that time (a repeated time fires once).
    fn fixed_hour(&self, zone: &Zone, t: i64) -> Result<bool, NotModelled> {
        let local = zone.local(t);
        let hour = u32::try_from(local.rem_euclid(DAY) / 3_600).unwrap_or(0);
        Ok(self.by_hour.contains(&hour) && zone.instant(local)? == t)
    }

    /// The refusal of a rule with `INTERVAL` over 1 across a change of the
    /// clock (backtest 1.7), `(the local time it read, the jump)`: it names the
    /// rule, the zone and the change.
    fn interval_change(&self, zone: &Zone, (local, jump): (i64, i64)) -> NotModelled {
        let (year, month, day) = civil_from_days(local.div_euclid(DAY));
        let into = local.rem_euclid(DAY);
        let freq = match self.freq {
            Freq::Secondly => "a SECONDLY",
            Freq::Minutely => "a MINUTELY",
            _ => "an HOURLY",
        };
        let how = if jump.is_negative() {
            "back"
        } else {
            "forward"
        };
        let by_hour = if self.by_hour.is_empty() {
            ""
        } else {
            " and BYHOUR"
        };
        NotModelled::refusal(format!(
            "schedule::runs ({freq} recurrence with INTERVAL={}{by_hour} cannot place its runs \
             across {}'s clock change on {year:04}-{month:02}-{day:02} {:02}:{:02}, when the \
             clock goes {how}; use INTERVAL=1 or a cron schedule)",
            self.interval,
            zone.name(),
            into / 3_600,
            into / 60 % 60,
        ))
    }

    /// The fire times of an `HOURLY` rule with `INTERVAL=1`: every hour of the
    /// zone's clock, at the minute and second of the rule (the start's when it
    /// names none), as `cron.rs` reads a clock. Several times a day (no
    /// `BYHOUR`) it is every real instant of a local time, a repeated one twice
    /// and a skipped one never; with `BYHOUR` it is fixed, once, a skipped time
    /// shifted by the gap and a repeated one at its first occurrence
    /// (`zone.rs`).
    fn local_hours(
        &self,
        zone: &Zone,
        start: (i64, i64),
        window: (i64, i64),
        cap: usize,
    ) -> Result<Vec<i64>, NotModelled> {
        let (from, to) = window;
        let (start_wall, start) = start;
        let at = start_wall.rem_euclid(DAY);
        let (start_minute, start_second) = (
            u32::try_from(at / 60 % 60).unwrap_or(0),
            u32::try_from(at % 60).unwrap_or(0),
        );
        let lowest = from.max(start);
        // a local hour's times are within a day of their instants
        let first = (zone.local(lowest) - DAY).div_euclid(3_600);
        let last = (zone.local(to) + DAY).div_euclid(3_600);
        let mut fires = Vec::new();
        let mut periods = 0_usize;
        for hour in first..=last {
            count_period(&mut periods)?;
            let local = hour * 3_600;
            let of_day = u32::try_from(local.rem_euclid(DAY) / 3_600).unwrap_or(0);
            if !Self::allows(&self.by_hour, of_day)
                || !Self::allows(&self.by_day, weekday(local.div_euclid(DAY)))
            {
                continue;
            }
            for minute in Self::or(&self.by_minute, start_minute) {
                for second in Self::or(&self.by_second, start_second) {
                    let n = local + i64::from(minute) * 60 + i64::from(second);
                    let instants = if self.by_hour.is_empty() {
                        zone.instants(n)?
                    } else {
                        vec![zone.instant(n)?]
                    };
                    for t in instants {
                        // a time before the start's own on the clock is not in the series
                        if n >= start_wall && t >= from && t < to && self.keeps_until(zone, t) {
                            fires.push(t);
                            capped(&mut fires, cap)?;
                        }
                    }
                }
            }
        }
        Ok(fires)
    }

    /// Whether `t` is not after `UNTIL`.
    fn keeps_until(&self, zone: &Zone, t: i64) -> bool {
        match self.until {
            None => true,
            Some(Until::Instant(until)) => t <= until,
            // a date: the whole of that day on the zone's clock
            Some(Until::Day(last)) => zone.local(t).div_euclid(DAY) <= last,
        }
    }

    /// The fire times of a `DAILY` or `WEEKLY` rule: the periods are calendar
    /// days or weeks on the zone's clock (a day is a day through a change of
    /// the clock), and each time is a fixed local time read by the zone's rule
    /// for a skipped or repeated one (see `zone.rs`). `start` is the series'
    /// wall clock and the instant of it.
    fn nominal(
        &self,
        zone: &Zone,
        start: (i64, i64),
        window: (i64, i64),
        cap: usize,
    ) -> Result<Vec<i64>, NotModelled> {
        let (from, to) = window;
        let (local_start, start) = start;
        let start_day = local_start.div_euclid(DAY);
        let into = local_start.rem_euclid(DAY);
        let (h, m, s) = (
            u32::try_from(into / 3_600).unwrap_or(0),
            u32::try_from(into / 60 % 60).unwrap_or(0),
            u32::try_from(into % 60).unwrap_or(0),
        );
        let weekly = self.freq == Freq::Weekly;
        let base_day = if weekly {
            start_day - i64::from((weekday(start_day) + 7 - self.wkst) % 7)
        } else {
            start_day
        };
        let step_days = self.interval.saturating_mul(if weekly { 7 } else { 1 });
        // a local day's times are less than 26 hours from their instants: the
        // most an offset can be either way (jiff's range; the database's own go
        // past 15 hours, Manila's -15:56 and Juneau's +15:02 before they
        // took a zone's time)
        let guard = 26 * 3_600;
        let lowest = from.max(start);
        // no day before this one has a time at or after `lowest`
        let first = (lowest - guard).div_euclid(DAY) - base_day;
        let mut p = first.div_euclid(step_days).max(0);
        let mut fires = Vec::new();
        let mut periods = 0_usize;
        loop {
            let day = base_day.saturating_add(p.saturating_mul(step_days));
            if day.saturating_mul(DAY) - guard >= to {
                break;
            }
            count_period(&mut periods)?;
            let days: Vec<i64> = if !weekly {
                if Self::allows(&self.by_day, weekday(day)) {
                    vec![day]
                } else {
                    Vec::new()
                }
            } else if self.by_day.is_empty() {
                vec![day + i64::from((weekday(start_day) + 7 - self.wkst) % 7)]
            } else {
                self.by_day
                    .iter()
                    .map(|wd| day + i64::from((wd + 7 - self.wkst) % 7))
                    .collect()
            };
            let mut times = Vec::new();
            for day in days {
                for hour in Self::or(&self.by_hour, h) {
                    for minute in Self::or(&self.by_minute, m) {
                        for second in Self::or(&self.by_second, s) {
                            let local = day * DAY
                                + i64::from(hour) * 3_600
                                + i64::from(minute) * 60
                                + i64::from(second);
                            times.push((local, zone.instant(local)?));
                        }
                    }
                }
            }
            for (local, t) in times {
                // a time before the start's own on the clock is not in the series
                if local >= local_start && t >= from && t < to && self.keeps_until(zone, t) {
                    fires.push(t);
                    capped(&mut fires, cap)?;
                }
            }
            p += 1;
        }
        Ok(fires)
    }

    /// The fire times in `[from, to)` of the series that starts at `start`, in
    /// order, on the zone's clock; at most `cap` of them. `start` is the series'
    /// first time as `(wall clock, instant)`, both in seconds since the epoch:
    /// the wall clock is the time as written (a start in a skipped hour keeps
    /// its time of day for every later run), the instant is where that clock
    /// reads in the zone.
    pub(super) fn fires(
        &self,
        zone: &Zone,
        start: (i64, i64),
        window: (i64, i64),
        cap: usize,
    ) -> Result<Vec<i64>, NotModelled> {
        let mut fires = match self.freq {
            Freq::Secondly | Freq::Minutely | Freq::Hourly => {
                self.elapsed(zone, start, window, cap)?
            }
            Freq::Daily | Freq::Weekly => self.nominal(zone, start, window, cap)?,
        };
        fires.sort_unstable();
        fires.dedup();
        Ok(fires)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Seconds since the epoch of 2026-12-01T00:00, worked out from the calendar.
    const DEC_1: i64 = 1_796_083_200;

    #[test]
    fn a_walk_takes_ten_million_periods_and_refuses_the_next() {
        let mut periods = 0;
        assert_eq!(count_period(&mut periods), Ok(()));
        assert_eq!(periods, 1);
        let mut periods = MAX_PERIODS - 1;
        assert_eq!(count_period(&mut periods), Ok(()));
        assert_eq!(periods, MAX_PERIODS);
        assert_eq!(count_period(&mut periods), Err(TOO_LONG));
        assert_eq!(periods, MAX_PERIODS + 1);
    }

    #[test]
    fn until_reads_a_date_as_that_day_and_a_date_time_as_its_exact_instant() {
        assert_eq!(until("20261201"), Ok(Until::Day(DEC_1 / DAY)));
        // 01:02:03 on the day: each part, and every part different
        assert_eq!(
            until("20261201T010203Z"),
            Ok(Until::Instant(DEC_1 + 3_600 + 2 * 60 + 3))
        );
        assert_eq!(
            until("20261201T235959Z"),
            Ok(Until::Instant(DEC_1 + 86_399))
        );
        assert_eq!(until("20261201T000000Z"), Ok(Until::Instant(DEC_1)));
        // a time that is not six digits between `T` and `Z`, or a date that is not one
        assert!(until("20261201T0102Z").is_err());
        assert!(until("20261201T010203").is_err());
        assert!(until("20261301").is_err());
        assert!(until("20261232").is_err());
        // only digits make a number, though `parse` takes a sign
        assert!(until("+0261201").is_err());
        assert!(until("2026+201").is_err());
        assert!(until("202612+1").is_err());
        assert!(until("20261201T+10203Z").is_err());
        assert!(until("20261201T0102+3Z").is_err());
    }
}
