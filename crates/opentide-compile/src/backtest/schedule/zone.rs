//! A schedule's time zone (`specs/backtest.md`, Schedules and runs): the offset
//! at an instant and the instant of a local time, from the IANA database that
//! `jiff-tzdb` embeds (read directly, never from the host), so a run's time
//! never depends on the machine's tzdata.
//!
//! **Daylight saving time**, the one rule this file decides, for a local time
//! that is not one instant:
//!
//! - **skipped** (the spring gap, `02:30` where the clock goes from `02:00` to
//!   `03:00`): the time is read with the offset before the gap, so it falls an
//!   hour later, `03:30`. The run happens, once, and is never dropped;
//! - **repeated** (the autumn fold, `02:30` twice): the first occurrence, once.
//!
//! This is `jiff`'s `compatible` disambiguation and RFC 5545's rule for a
//! `DTSTART` (section 3.3.5). It errs towards more runs, never fewer (a missing
//! run is a smaller count). **No vendor states what its scheduler does**
//! (Splunk's `cron_schedule`, Graylog's Quartz, Datadog's `rrule`): it is
//! **unverified**, and RFC 5545 section 3.3.10 would drop a recurrence instance
//! in the gap instead.

use jiff::Timestamp;
use jiff::civil::DateTime;
use jiff::tz::TimeZone;

use super::civil::{DAY, civil_from_days};
use crate::backtest::NotModelled;

const UNKNOWN: NotModelled =
    NotModelled::new("schedule::runs (a time zone the database does not have)");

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
    /// the epoch).
    pub(super) fn offset(&self, t: i64) -> i64 {
        match &self.tz {
            None => 0,
            Some(tz) => {
                Timestamp::from_second(t).map_or(0, |t| i64::from(tz.to_offset(t).seconds()))
            }
        }
    }

    /// The local clock at the instant `t`, as seconds since 1970-01-01T00:00 on
    /// that clock.
    pub(super) fn local(&self, t: i64) -> i64 {
        t + self.offset(t)
    }

    /// The instant of the local time `local` (seconds since 1970-01-01T00:00 on
    /// the local clock): see the module docs for a skipped and a repeated time.
    pub(super) fn instant(&self, local: i64) -> i64 {
        let Some(tz) = &self.tz else {
            return local;
        };
        let (year, month, day) = civil_from_days(local.div_euclid(DAY));
        let seconds = local.rem_euclid(DAY);
        let to = |value: i64| i8::try_from(value).ok();
        let date_time = (|| {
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
        })();
        date_time
            .and_then(|date_time| tz.to_ambiguous_timestamp(date_time).compatible().ok())
            .map_or(local, |t| t.as_second())
    }
}
