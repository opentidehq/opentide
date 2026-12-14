//! A schedule's time zone (`specs/backtest.md`, Schedules and runs): the offset
//! at an instant and the instants of a local time, from the IANA database that
//! `jiff-tzdb` embeds (read directly, never from the host), so a run's time
//! never depends on the machine's tzdata.
//!
//! **Daylight saving time** (`specs/backtest.md` 1.5, Schedules and runs). One
//! principle decides it: *a schedule that fires
//! several times a day never loses a run to a clock change.* A local time the
//! clock skips (the spring gap) or repeats (the autumn fold) is read by the
//! shape of the schedule:
//!
//! - **a wildcard or step in the hour** (cron `*` or `*/n` in the hour field,
//!   `FREQ=HOURLY`, `MINUTELY` or `SECONDLY`) matches every real instant whose
//!   local time matches: a repeated time fires at both of its instants, a
//!   skipped time has no instant and fires none;
//! - **a fixed local hour** (a cron literal hour, `BYHOUR` with `DAILY` or
//!   coarser, `BYHOUR` on an hourly or finer rule) fires once: a skipped time
//!   is shifted later by the length of the gap (30 minutes at Lord Howe, 2
//!   hours at Troll, one hour in most zones), a repeated time fires at its
//!   first occurrence.
//!
//! The fixed-hour reading is `jiff`'s `compatible` disambiguation and RFC 5545's
//! rule for a `DTSTART` (section 3.3.5). **No vendor states what its scheduler
//! does** (Splunk's `cron_schedule`, Graylog's Quartz, Datadog's `rrule`): all
//! of it is **unverified**, and RFC 5545 section 3.3.10 would drop a
//! recurrence instance in the gap instead.

use jiff::Timestamp;
use jiff::civil::DateTime;
use jiff::tz::{AmbiguousOffset, TimeZone};

use super::civil::{DAY, civil_from_days};
use crate::backtest::NotModelled;

const UNKNOWN: NotModelled =
    NotModelled::new("schedule::runs (a time zone the database does not have)");
const OUT_OF_RANGE: NotModelled =
    NotModelled::new("schedule::runs (a local time outside the years 1 to 9999)");

/// A time zone: UTC, or one of the database's.
#[derive(Debug, Clone)]
pub(super) struct Zone {
    /// `None` is UTC, which needs no database.
    tz: Option<TimeZone>,
}

impl Zone {
    /// The zone `name` (`UTC`, `Etc/UTC`, or an IANA name of the database).
    pub(super) fn get(name: &str) -> Result<Self, NotModelled> {
        if matches!(name, "UTC" | "Etc/UTC") {
            return Ok(Self { tz: None });
        }
        // The embedded copy only: `TimeZone::get` would read the host's tzdata
        // first.
        let (iana, data) = jiff_tzdb::get(name).ok_or(UNKNOWN)?;
        TimeZone::tzif(iana, data)
            .map(|tz| Self { tz: Some(tz) })
            .map_err(|_| UNKNOWN)
    }

    /// The seconds the zone is ahead of UTC at the instant `t` (seconds since
    /// the epoch). An instant beyond the years `jiff` represents (1 to 9999) is
    /// read at the nearest end: no schedule lists runs there, and the offset of
    /// those years is the zone's last rule's anyway.
    pub(super) fn offset(&self, t: i64) -> i64 {
        match &self.tz {
            None => 0,
            Some(tz) => {
                let t = Timestamp::from_second(t).unwrap_or(if t < 0 {
                    Timestamp::MIN
                } else {
                    Timestamp::MAX
                });
                i64::from(tz.to_offset(t).seconds())
            }
        }
    }

    /// The local clock at the instant `t`, as seconds since 1970-01-01T00:00 on
    /// that clock.
    pub(super) fn local(&self, t: i64) -> i64 {
        t + self.offset(t)
    }

    /// How far the clock jumped forward at the transition that is at most `t`,
    /// when `t` is within that many seconds of it (so `t` is a time of the
    /// skipped hour, shifted later); else `0`. The shifted reading of a fixed
    /// local hour (see the module docs) is `local(t) - skipped(t)`.
    pub(super) fn skipped(&self, t: i64) -> i64 {
        let Some(tz) = &self.tz else {
            return 0;
        };
        let Some(after) = t
            .checked_add(1)
            .and_then(|t| Timestamp::from_second(t).ok())
        else {
            return 0;
        };
        let Some(transition) = tz.preceding(after).next() else {
            return 0;
        };
        let at = transition.timestamp().as_second();
        let jump = self.offset(at) - self.offset(at - 1);
        if jump > 0 && t - at < jump { jump } else { 0 }
    }

    /// The date and time of `local`, for the database.
    fn date_time(local: i64) -> Result<DateTime, NotModelled> {
        let (year, month, day) = civil_from_days(local.div_euclid(DAY));
        let seconds = local.rem_euclid(DAY);
        let to = |value: i64| i8::try_from(value).ok();
        (|| {
            DateTime::new(
                i16::try_from(year).ok()?,
                to(i64::from(month))?,
                to(i64::from(day))?,
                to(seconds / 3_600)?,
                to(seconds / 60 % 60)?,
                to(seconds % 60)?,
                0,
            )
            .ok()
        })()
        .ok_or(OUT_OF_RANGE)
    }

    /// The one instant of the local time `local` (seconds since
    /// 1970-01-01T00:00 on the local clock) that a fixed local hour fires at: a
    /// skipped time is shifted later by the length of the gap, a repeated one
    /// is its first occurrence (see the module docs).
    pub(super) fn instant(&self, local: i64) -> Result<i64, NotModelled> {
        let Some(tz) = &self.tz else {
            return Ok(local);
        };
        tz.to_ambiguous_timestamp(Self::date_time(local)?)
            .compatible()
            .map(|t| t.as_second())
            .map_err(|_| OUT_OF_RANGE)
    }

    /// Every instant of the local time `local` that a wildcard or step in the
    /// hour fires at: none in the gap, one, or both of a repeated time's.
    pub(super) fn instants(&self, local: i64) -> Result<Vec<i64>, NotModelled> {
        let Some(tz) = &self.tz else {
            return Ok(vec![local]);
        };
        let offsets = match tz.to_ambiguous_timestamp(Self::date_time(local)?).offset() {
            AmbiguousOffset::Unambiguous { offset } => vec![offset],
            AmbiguousOffset::Gap { .. } => Vec::new(),
            AmbiguousOffset::Fold { before, after } => vec![before, after],
        };
        Ok(offsets
            .into_iter()
            .map(|offset| local - i64::from(offset.seconds()))
            .collect())
    }
}
