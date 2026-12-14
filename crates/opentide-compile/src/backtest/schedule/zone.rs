//! A schedule's time zone (`specs/backtest.md`, Schedules and runs): the offset
//! at an instant and the instants of a local time, from the IANA database that
//! `jiff-tzdb` embeds (read directly, never from the host), so a run's time
//! never depends on the machine's tzdata.
//!
//! **Daylight saving time** (`specs/backtest.md` 1.5 and 1.6, Schedules and runs). One
//! principle decides it: *a schedule that fires
//! several times a day never loses a run to a clock change.* A local time the
//! clock skips (the spring gap) or repeats (the autumn fold) is read by the
//! shape of the schedule:
//!
//! - **several times a day** (a cron hour field that selects all 24 hours
//!   (`*`, `0-23`) or has a step that selects more than one (`*/2`, `0/2`,
//!   `0-23/2`; `2/24` selects one and is fixed); `FREQ=HOURLY`,
//!   `MINUTELY` or `SECONDLY` without `BYHOUR`) matches every real instant
//!   whose local time matches: a repeated time fires at both of its instants,
//!   a skipped time has no instant and fires none;
//! - **a fixed local hour** (a cron hour that is a single value, or a list or
//!   range short of all 24, like `1-3` or `0,12`; `BYHOUR` on any frequency)
//!   fires once: a skipped time is shifted later by the length of the gap (30
//!   minutes at Lord Howe, 2 hours at Troll, one hour in most zones), a
//!   repeated time fires at its first occurrence.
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
    /// The name it was asked for.
    name: String,
    /// `None` is UTC, which needs no database.
    tz: Option<TimeZone>,
}

impl Zone {
    /// The zone `name` (`UTC`, `Etc/UTC`, or an IANA name of the database).
    pub(super) fn get(name: &str) -> Result<Self, NotModelled> {
        if matches!(name, "UTC" | "Etc/UTC") {
            return Ok(Self {
                name: name.to_owned(),
                tz: None,
            });
        }
        // The embedded copy only: `TimeZone::get` would read the host's tzdata
        // first.
        let (iana, data) = jiff_tzdb::get(name).ok_or(UNKNOWN)?;
        TimeZone::tzif(iana, data)
            .map(|tz| Self {
                name: name.to_owned(),
                tz: Some(tz),
            })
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

    /// The name the zone was asked for.
    pub(super) fn name(&self) -> &str {
        &self.name
    }

    /// The changes of the offset strictly after `from` and before `to`, in
    /// order, as `(the local time the clock read when it changed, the jump in
    /// seconds)`: a gap's is its first skipped time, and the jump is positive
    /// for a gap and negative for a fold.
    pub(super) fn changes(&self, from: i64, to: i64) -> Vec<(i64, i64)> {
        let Some(tz) = &self.tz else {
            return Vec::new();
        };
        let start = Timestamp::from_second(from).unwrap_or(if from < 0 {
            Timestamp::MIN
        } else {
            Timestamp::MAX
        });
        let mut changes = Vec::new();
        for transition in tz.following(start) {
            let at = transition.timestamp().as_second();
            if at >= to {
                break;
            }
            let jump = self.offset(at) - self.offset(at - 1);
            if jump != 0 {
                changes.push((self.local(at - 1) + 1, jump));
            }
        }
        changes
    }

    /// The gaps (a clock jump forward) whose shifted times can fall in
    /// `[from, to)`, as `(the first local time the gap skips, its length)` in
    /// seconds: a fixed local hour inside one is shifted by its length.
    pub(super) fn gaps(&self, from: i64, to: i64) -> Vec<(i64, i64)> {
        // a gap's shifted times are within a day after its transition
        self.changes(from.saturating_sub(DAY), to)
            .into_iter()
            .filter(|(_, jump)| *jump > 0)
            .collect()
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
