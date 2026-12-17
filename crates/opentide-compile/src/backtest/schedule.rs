//! When a rule runs (`specs/backtest.md`, Schedules and runs): every block
//! reduces, offline and without a tenant, to a [`Schedule`].

use std::time::Duration;

use jiff::Timestamp;

use super::NotModelled;
use super::window::{Window, back};
use crate::json::{Json, Object};

mod civil;
mod cron;
mod mask;
mod rrule;
mod zone;

use zone::Zone;

/// The most runs one window lists (a minute's interval over 90 days is
/// 129,600): a schedule with more is not modelled, rather than a list that
/// takes the memory of the machine.
const MAX_RUNS: usize = 1_000_000;

const ZERO_INTERVAL: NotModelled = NotModelled::new("schedule::runs (an interval of zero)");
const START_RANGE: NotModelled =
    NotModelled::new("schedule::runs (a start outside the years 1 to 9999)");
const TOO_MANY: NotModelled = NotModelled::new("schedule::runs (more than 1,000,000 runs)");

/// Fails when `fires` holds more than `cap` distinct instants. Only a list
/// longer than the cap is sorted and de-duplicated (the same instant twice is
/// one run), so a list within it comes back as it was.
fn capped(fires: &mut Vec<i64>, cap: usize) -> Result<(), NotModelled> {
    if fires.len() > cap {
        fires.sort_unstable();
        fires.dedup();
        if fires.len() > cap {
            return Err(TOO_MANY);
        }
    }
    Ok(())
}

/// `wall`, a time on a clock, as seconds since 1970-01-01T00:00 on that clock
/// (not an instant: no `Timestamp` holds it).
fn wall_seconds(wall: jiff::civil::DateTime) -> Result<i64, NotModelled> {
    let month = u32::try_from(wall.month()).map_err(|_| START_RANGE)?;
    let day = u32::try_from(wall.day()).map_err(|_| START_RANGE)?;
    Ok(
        civil::days_from_civil(i64::from(wall.year()), month, day) * civil::DAY
            + i64::from(wall.hour()) * 3_600
            + i64::from(wall.minute()) * 60
            + i64::from(wall.second()),
    )
}

/// `t` in seconds since the epoch, rounded up.
fn ceil_second(t: Timestamp) -> i64 {
    t.as_second() + i64::from(t.subsec_nanosecond() > 0)
}

/// The runs at `fires` (seconds since the epoch).
fn at_seconds(fires: &[i64], lookback: Duration, delay: Duration) -> Vec<Run> {
    fires
        .iter()
        .filter_map(|t| Timestamp::from_second(*t).ok())
        .map(|t| Run::at(t, lookback, delay))
        .collect()
}

string_enum! {
    /// Which timestamp a run's read span is on.
    pub enum Clock {
        /// The event's own time (Sentinel `TimeGenerated`, Splunk `_time`).
        Event => "event",
        /// When the platform ingested it (Sentinel NRT, Defender).
        Ingest => "ingest",
    }
}

/// The span within which a schedule runs: CrowdStrike runs only between
/// `schedule.start` and `schedule.end` when they are set. A bound left `None`
/// is open.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Active {
    /// The first instant a run may fall at, inclusive.
    pub from: Option<Timestamp>,
    /// The end, exclusive.
    pub to: Option<Timestamp>,
}

/// A recurrence that masks an interval schedule: Exabeam runs every 4 minutes,
/// but only at the times its block's `schedule` recurrences name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mask {
    /// The recurrences, as the block states them; a run time is kept when any
    /// matches.
    pub expressions: Vec<String>,
    /// The zone they are in.
    pub zone: String,
}

/// How often a rule runs and what each run reads.
///
/// The variants and the optional parts cover every platform's schedule
/// (`specs/backtest.md`, Schedules and runs), so that no platform's extraction
/// adds to this type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Schedule {
    /// Runs every `every`, each reading `lookback` back from `t - delay`.
    /// Run times are `t_k = epoch + k * every`, moved by the anchor
    /// ([`Schedule::runs`]).
    Interval {
        /// The period between runs.
        every: Duration,
        /// How far back a run reads.
        lookback: Duration,
        /// How long before the run the read ends.
        delay: Duration,
        /// The clock the read is on.
        clock: Clock,
        /// Runs only within this span (CrowdStrike `schedule.start` and `end`).
        active: Option<Active>,
        /// Runs only at the times of these recurrences (Exabeam `schedule`).
        mask: Option<Mask>,
        /// Whether a run reads its end instant too, `[t - lookback, t]`
        /// (Elastic: Kibana's range filter is `lte`, `specs/backtest.md` 1.11).
        /// The read span is then `[.., t + 1 ms)`, which at the millisecond
        /// resolution of the platform's timestamps is `t` included.
        end_inclusive: bool,
    },
    /// Runs at each fire time of a cron expression in the block's time zone.
    Cron {
        /// The cron expression, as the block states it.
        expression: String,
        /// The IANA zone (or the platform's name for it) the expression is in.
        zone: String,
        /// How far back a run reads.
        lookback: Duration,
        /// How long before the run the read ends.
        delay: Duration,
        /// The clock the read is on.
        clock: Clock,
    },
    /// Runs at the times of a recurrence rule (Datadog `schedule.rrule`), from
    /// `start`, in `zone`.
    Recurrence {
        /// The recurrence rule, as the block states it.
        rrule: String,
        /// The zone it is in.
        zone: String,
        /// The first time it may fire at (`schedule.start`): a time on the
        /// clock of `zone`, with no offset, resolved only by [`Schedule::runs`].
        /// `2027-03-28T02:30:00` in Paris is a time the clock skips, which
        /// keeps its time of day for every later run (`zone.rs`).
        start: Option<jiff::civil::DateTime>,
        /// How far back a run reads.
        lookback: Duration,
        /// How long before the run the read ends.
        delay: Duration,
        /// The clock the read is on.
        clock: Clock,
    },
    /// No runs: each matching event is a candidate alert at its own time,
    /// after `delay`.
    Streaming {
        /// How long after the event the platform raises it.
        delay: Duration,
        /// The clock the event's time is on.
        clock: Clock,
    },
}

/// One scheduled execution: a run time `t`, reading `[read_from, read_to)`,
/// that is `[t - delay - lookback, t - delay)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Run {
    /// The run time.
    pub t: Timestamp,
    /// The start of the read span, inclusive.
    pub read_from: Timestamp,
    /// The end of the read span, exclusive.
    pub read_to: Timestamp,
}

/// How much later the read span of a run that reads its end instant ends: one
/// millisecond, the resolution of the platform's timestamps, so that an event
/// at exactly the end is read and nothing after it is.
const END_INSTANT: Duration = Duration::from_millis(1);

impl Run {
    /// This run, reading its end instant too: `[read_from, read_to]` as
    /// Elastic's `lte` range reads it, which at a millisecond resolution is
    /// `[read_from, read_to + 1 ms)`.
    #[must_use]
    pub fn with_end_inclusive(mut self) -> Self {
        self.read_to = self
            .read_to
            .checked_add(END_INSTANT)
            .unwrap_or(self.read_to);
        self
    }

    /// The run at `t` of a schedule with `lookback` and `delay`.
    pub fn at(t: Timestamp, lookback: Duration, delay: Duration) -> Self {
        Self {
            t,
            read_from: back(t, delay + lookback),
            read_to: back(t, delay),
        }
    }
}

/// The runs of a schedule over a window, in order of run time.
#[derive(Debug, Clone)]
pub struct Runs {
    inner: std::vec::IntoIter<Run>,
}

impl Runs {
    /// An iterator over `runs`, which the caller gives in order of run time.
    pub fn new(runs: Vec<Run>) -> Self {
        Self {
            inner: runs.into_iter(),
        }
    }
}

impl Iterator for Runs {
    type Item = Run;

    fn next(&mut self) -> Option<Run> {
        self.inner.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl ExactSizeIterator for Runs {}

impl Schedule {
    /// An interval schedule that is neither active-bounded nor masked.
    pub fn interval(every: Duration, lookback: Duration, delay: Duration, clock: Clock) -> Self {
        Self::Interval {
            every,
            lookback,
            delay,
            clock,
            active: None,
            mask: None,
            end_inclusive: false,
        }
    }

    /// This schedule with every run reading its end instant too.
    #[must_use]
    pub fn with_end_inclusive(mut self) -> Self {
        if let Self::Interval { end_inclusive, .. } = &mut self {
            *end_inclusive = true;
        }
        self
    }

    /// The runs whose time falls in `window`, in order of run time, each with
    /// its read span, with run times moved by `anchor`: a real rule's runs are
    /// anchored to when it was enabled, not to the epoch, and `--phases N`
    /// replays at N evenly spaced anchors (`specs/backtest.md`, Phase). An
    /// anchor of zero is the epoch's.
    ///
    /// - **Interval**: `anchor + k * every` for every integer `k`, so an anchor
    ///   moves a run by its remainder over `every` (an anchor of `every` is an
    ///   anchor of zero). `active` keeps the runs from its `from` (inclusive) to
    ///   its `to` (exclusive); `mask` keeps those a recurrence names
    ///   ([`Mask`]).
    /// - **Cron**: the fire times of the expression on its zone's clock (Vixie's
    ///   five fields for Splunk, Quartz's six or seven for Graylog). The anchor
    ///   moves nothing: a cron expression names its times.
    /// - **Recurrence**: the recurrence rule's times from its `start`, else from
    ///   the anchor, on its zone's clock.
    ///
    /// A zone is UTC or one of the IANA database's (bundled, so no run depends on
    /// the host). A schedule that fires several times a day never loses a run to
    /// a clock change (`specs/backtest.md` 1.5 to 1.7): a cron hour of `*`, all 24
    /// hours or a step that selects more than one, and `FREQ=HOURLY`, `MINUTELY`, `SECONDLY` without
    /// `BYHOUR`, run at every real instant that matches (a repeated time twice,
    /// a skipped one never); a fixed local hour (any other cron hour, `BYHOUR`)
    /// runs once, a skipped time later by the length of the gap and a repeated
    /// one at its first occurrence. **Unverified**: no vendor states it
    /// (`zone.rs`).
    /// - **Streaming**: no runs, an empty list.
    ///
    /// # Errors
    ///
    /// [`NotModelled`], named for what it is: an interval of zero, a time zone
    /// the database does not have, an expression or rule it cannot read or does not model
    /// (a Quartz `W`, a `COUNT`), or more than 1,000,000 runs. Never a guess.
    pub fn runs(&self, window: &Window, anchor: Duration) -> Result<Runs, NotModelled> {
        match self {
            Self::Streaming { .. } => Ok(Runs::new(Vec::new())),
            Self::Interval { .. } => self.interval_runs(window, anchor),
            Self::Cron {
                expression,
                zone,
                lookback,
                delay,
                ..
            } => {
                let zone = Zone::get(zone)?;
                let fires = cron::Cron::parse(expression)?.fires(
                    &zone,
                    ceil_second(window.from),
                    ceil_second(window.to),
                    MAX_RUNS,
                )?;
                Ok(Runs::new(at_seconds(&fires, *lookback, *delay)))
            }
            Self::Recurrence {
                rrule,
                zone,
                start,
                lookback,
                delay,
                ..
            } => {
                let zone = Zone::get(zone)?;
                let rule = rrule::Rule::parse(rrule)?;
                // the wall clock and the instant of the series' first time: an
                // anchor is an instant, a `start` is a wall clock
                let start = match start {
                    Some(wall) => {
                        let wall = wall_seconds(*wall)?;
                        (wall, zone.instant(wall)?)
                    }
                    None => {
                        let anchor = i64::try_from(anchor.as_secs()).unwrap_or(0);
                        (zone.local(anchor), anchor)
                    }
                };
                let fires = rule.fires(
                    &zone,
                    start,
                    (ceil_second(window.from), ceil_second(window.to)),
                    MAX_RUNS,
                )?;
                Ok(Runs::new(at_seconds(&fires, *lookback, *delay)))
            }
        }
    }

    /// The runs of an interval schedule: see [`Schedule::runs`].
    fn interval_runs(&self, window: &Window, anchor: Duration) -> Result<Runs, NotModelled> {
        let Self::Interval {
            every,
            lookback,
            delay,
            active,
            mask,
            end_inclusive,
            ..
        } = self
        else {
            return Ok(Runs::new(Vec::new()));
        };
        let (masks, mask_zone) = match mask {
            Some(mask) => {
                let zone = Zone::get(&mask.zone)?;
                let masks = mask
                    .expressions
                    .iter()
                    .map(|expression| mask::Recurrence::parse(expression))
                    .collect::<Result<Vec<_>, _>>()?;
                (masks, zone)
            }
            None => (Vec::new(), Zone::get("UTC")?),
        };
        let every_ns = i128::try_from(every.as_nanos()).unwrap_or(i128::MAX);
        if every_ns == 0 {
            return Err(ZERO_INTERVAL);
        }
        let phase = i128::try_from(anchor.as_nanos())
            .unwrap_or(0)
            .rem_euclid(every_ns);
        let mut low = window.from.as_nanosecond();
        let mut high = window.to.as_nanosecond();
        if let Some(active) = active {
            if let Some(from) = active.from {
                low = low.max(from.as_nanosecond());
            }
            if let Some(to) = active.to {
                high = high.min(to.as_nanosecond());
            }
        }
        if high <= low {
            return Ok(Runs::new(Vec::new()));
        }
        // the first `phase + k * every` at or after `low`
        let first = phase + (low - phase + every_ns - 1).div_euclid(every_ns) * every_ns;
        let count = if first >= high {
            0
        } else {
            (high - first - 1) / every_ns + 1
        };
        if usize::try_from(count).map_or(true, |count| count > MAX_RUNS) {
            return Err(TOO_MANY);
        }
        let mut runs = Vec::with_capacity(usize::try_from(count).unwrap_or(0));
        let mut t = first;
        while t < high {
            let Ok(at) = Timestamp::from_nanosecond(t) else {
                break;
            };
            let local = mask_zone.local(at.as_second());
            if masks.is_empty() || masks.iter().any(|mask| mask.keeps(local)) {
                let run = Run::at(at, *lookback, *delay);
                runs.push(if *end_inclusive {
                    run.with_end_inclusive()
                } else {
                    run
                });
            }
            t += every_ns;
        }
        Ok(Runs::new(runs))
    }

    /// The period between runs; `None` for every schedule but an interval.
    pub fn every(&self) -> Option<Duration> {
        match self {
            Self::Interval { every, .. } => Some(*every),
            Self::Cron { .. } | Self::Recurrence { .. } | Self::Streaming { .. } => None,
        }
    }

    /// What a cron or recurrence schedule runs at: its kind (`cron` or
    /// `rrule`), the expression as the block states it, and the zone it is read
    /// in. `None` for an interval and a streaming schedule, which have an
    /// [`every`](Self::every) or no runs.
    pub fn pattern(&self) -> Option<(&'static str, &str, &str)> {
        match self {
            Self::Cron {
                expression, zone, ..
            } => Some(("cron", expression, zone)),
            Self::Recurrence { rrule, zone, .. } => Some(("rrule", rrule, zone)),
            Self::Interval { .. } | Self::Streaming { .. } => None,
        }
    }

    /// How far back a run reads; zero for a streaming schedule.
    pub fn lookback(&self) -> Duration {
        match self {
            Self::Interval { lookback, .. }
            | Self::Cron { lookback, .. }
            | Self::Recurrence { lookback, .. } => *lookback,
            Self::Streaming { .. } => Duration::ZERO,
        }
    }

    /// How long before a run its read ends (after an event, for a streaming
    /// schedule).
    pub fn delay(&self) -> Duration {
        match self {
            Self::Interval { delay, .. }
            | Self::Cron { delay, .. }
            | Self::Recurrence { delay, .. }
            | Self::Streaming { delay, .. } => *delay,
        }
    }

    /// The clock the read is on.
    pub fn clock(&self) -> Clock {
        match self {
            Self::Interval { clock, .. }
            | Self::Cron { clock, .. }
            | Self::Recurrence { clock, .. }
            | Self::Streaming { clock, .. } => *clock,
        }
    }

    /// Whether the schedule has no runs.
    pub fn is_streaming(&self) -> bool {
        matches!(self, Self::Streaming { .. })
    }

    /// The summary a result prints, for a window of `runs` runs.
    pub fn summary(&self, runs: u32) -> ScheduleSummary {
        ScheduleSummary {
            every: self.every(),
            lookback: self.lookback(),
            delay: self.delay(),
            runs,
        }
    }
}

/// The `schedule` of a result: `{"every", "lookback", "delay", "runs"}` in a
/// report ([`ScheduleSummary::to_json`]); `Serialize` and `Deserialize` are the
/// lossless cache form.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ScheduleSummary {
    /// The period between runs; `None` (printed `null`) for cron and streaming.
    pub every: Option<Duration>,
    /// How far back a run reads.
    pub lookback: Duration,
    /// The delay.
    pub delay: Duration,
    /// How many runs the window holds.
    pub runs: u32,
}

impl ScheduleSummary {
    /// The document of the spec's sample: durations as `backtest.toml` writes
    /// them ([`duration_text`]).
    pub fn to_json(&self) -> Json {
        let mut object = Object::new();
        object.insert(
            "every".into(),
            self.every
                .map_or(Json::Null, |every| Json::Str(duration_text(every))),
        );
        object.insert("lookback".into(), Json::Str(duration_text(self.lookback)));
        object.insert("delay".into(), Json::Str(duration_text(self.delay)));
        object.insert("runs".into(), Json::Int(i64::from(self.runs)));
        Json::Object(object)
    }
}

/// A duration as `backtest.toml` writes one (`specs/backtest.md`, Keys: a whole
/// number and a unit `m`, `h` or `d`): the largest of `d`, `h` and `m` that holds
/// it exactly (`"1d"`, `"2h"`, `"5m"`), else whole minutes, rounded up
/// (`90s` is `"2m"`, `1s` is `"1m"`). Zero is `"0m"`, which the file's grammar
/// does not allow but a streaming schedule's lookback and no delay need.
pub fn duration_text(duration: Duration) -> String {
    let seconds = duration.as_secs() + u64::from(duration.subsec_nanos() > 0);
    let minutes = seconds.div_ceil(60);
    if minutes > 0 && minutes.is_multiple_of(1_440) {
        format!("{}d", minutes / 1_440)
    } else if minutes > 0 && minutes.is_multiple_of(60) {
        format!("{}h", minutes / 60)
    } else {
        format!("{minutes}m")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cron_and_a_recurrence_name_their_pattern_and_zone_and_have_no_every() {
        let cron = Schedule::Cron {
            expression: "*/15 * * * *".into(),
            zone: "UTC".into(),
            lookback: Duration::from_mins(15),
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        assert_eq!(cron.pattern(), Some(("cron", "*/15 * * * *", "UTC")));
        assert_eq!(cron.every(), None);
        let recurrence = Schedule::Recurrence {
            rrule: "FREQ=DAILY".into(),
            zone: "Europe/Brussels".into(),
            start: None,
            lookback: Duration::from_hours(24),
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        assert_eq!(
            recurrence.pattern(),
            Some(("rrule", "FREQ=DAILY", "Europe/Brussels"))
        );
        assert_eq!(recurrence.every(), None);
        let interval = Schedule::interval(
            Duration::from_hours(1),
            Duration::from_hours(1),
            Duration::ZERO,
            Clock::Event,
        );
        assert_eq!(interval.pattern(), None);
        let streaming = Schedule::Streaming {
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        assert_eq!(streaming.pattern(), None);
    }

    /// A time on a zone's clock, as a `Recurrence` start is.
    fn civil(text: &str) -> jiff::civil::DateTime {
        text.parse().unwrap()
    }

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    const MINUTE: Duration = Duration::from_secs(60);
    const HOUR: Duration = Duration::from_hours(1);

    fn interval() -> Schedule {
        Schedule::interval(HOUR, 2 * HOUR, 5 * MINUTE, Clock::Event)
    }

    fn cron() -> Schedule {
        Schedule::Cron {
            expression: "0 9 * * 1-5".into(),
            zone: "Europe/Paris".into(),
            lookback: 24 * HOUR,
            delay: 2 * MINUTE,
            clock: Clock::Ingest,
        }
    }

    fn recurrence() -> Schedule {
        Schedule::Recurrence {
            rrule: "FREQ=DAILY;BYHOUR=9".into(),
            zone: "UTC".into(),
            start: Some(civil("2026-12-01T00:00:00")),
            lookback: 6 * HOUR,
            delay: 3 * MINUTE,
            clock: Clock::Event,
        }
    }

    fn streaming() -> Schedule {
        Schedule::Streaming {
            delay: 30 * MINUTE,
            clock: Clock::Event,
        }
    }

    #[test]
    fn a_run_reads_the_span_before_its_time_less_the_delay() {
        let run = Run::at(ts("2026-12-01T10:00:00Z"), 2 * HOUR, 5 * MINUTE);
        assert_eq!(run.t, ts("2026-12-01T10:00:00Z"));
        assert_eq!(run.read_from, ts("2026-12-01T07:55:00Z"));
        assert_eq!(run.read_to, ts("2026-12-01T09:55:00Z"));
    }

    #[test]
    fn a_run_with_no_delay_and_no_lookback_reads_nothing() {
        let t = ts("2026-12-01T10:00:00Z");
        let run = Run::at(t, Duration::ZERO, Duration::ZERO);
        assert_eq!((run.read_from, run.read_to), (t, t));
    }

    #[test]
    fn a_run_read_before_the_earliest_instant_stops_there() {
        let run = Run::at(Timestamp::MIN, HOUR, MINUTE);
        assert_eq!(
            (run.read_from, run.read_to),
            (Timestamp::MIN, Timestamp::MIN)
        );
    }

    #[test]
    fn runs_iterate_in_the_order_given_and_know_their_length() {
        let a = Run::at(ts("2026-12-01T10:00:00Z"), HOUR, MINUTE);
        let b = Run::at(ts("2026-12-01T11:00:00Z"), HOUR, MINUTE);
        let mut runs = Runs::new(vec![a, b]);
        assert_eq!(runs.len(), 2);
        assert_eq!(runs.next(), Some(a));
        assert_eq!(runs.len(), 1);
        assert_eq!(runs.next(), Some(b));
        assert_eq!(runs.next(), None);
        assert_eq!(Runs::new(Vec::new()).count(), 0);
    }

    #[test]
    fn each_schedule_names_its_period_lookback_delay_and_clock() {
        assert_eq!(interval().every(), Some(HOUR));
        assert_eq!(interval().lookback(), 2 * HOUR);
        assert_eq!(interval().delay(), 5 * MINUTE);
        assert_eq!(interval().clock(), Clock::Event);

        assert_eq!(cron().every(), None);
        assert_eq!(cron().lookback(), 24 * HOUR);
        assert_eq!(cron().delay(), 2 * MINUTE);
        assert_eq!(cron().clock(), Clock::Ingest);

        assert_eq!(recurrence().every(), None);
        assert_eq!(recurrence().lookback(), 6 * HOUR);
        assert_eq!(recurrence().delay(), 3 * MINUTE);
        assert_eq!(recurrence().clock(), Clock::Event);

        assert_eq!(streaming().every(), None);
        assert_eq!(streaming().lookback(), Duration::ZERO);
        assert_eq!(streaming().delay(), 30 * MINUTE);
        assert_eq!(streaming().clock(), Clock::Event);
    }

    #[test]
    fn only_a_streaming_schedule_is_streaming() {
        assert!(streaming().is_streaming());
        assert!(!interval().is_streaming());
        assert!(!cron().is_streaming());
        assert!(!recurrence().is_streaming());
    }

    /// The optional parts carry the platforms' schedules that an interval or a
    /// cron expression alone cannot: CrowdStrike's span, Exabeam's recurrences.
    #[test]
    fn an_interval_can_be_bounded_and_masked() {
        let start = ts("2026-12-01T00:00:00Z");
        let end = ts("2026-12-08T00:00:00Z");
        let schedule = Schedule::Interval {
            every: 4 * MINUTE,
            lookback: 4 * MINUTE,
            delay: 7 * MINUTE,
            clock: Clock::Event,
            active: Some(Active {
                from: Some(start),
                to: Some(end),
            }),
            mask: Some(Mask {
                expressions: vec!["FREQ=DAILY;BYHOUR=9".into()],
                zone: "UTC".into(),
            }),
            end_inclusive: false,
        };
        assert_eq!(schedule.every(), Some(4 * MINUTE));
        assert_ne!(
            schedule,
            Schedule::interval(4 * MINUTE, 4 * MINUTE, 7 * MINUTE, Clock::Event)
        );
        let Schedule::Interval { active, mask, .. } = &schedule else {
            panic!("an interval");
        };
        assert_eq!(active.unwrap().from, Some(start));
        assert_eq!(active.unwrap().to, Some(end));
        assert_eq!(mask.as_ref().unwrap().expressions.len(), 1);
        assert_eq!(
            Active::default(),
            Active {
                from: None,
                to: None
            }
        );
    }

    #[test]
    fn a_plain_interval_has_no_span_and_no_mask() {
        let Schedule::Interval { active, mask, .. } = interval() else {
            panic!("an interval");
        };
        assert_eq!((active, mask), (None, None));
    }

    #[test]
    fn a_clock_names_itself() {
        assert_eq!(Clock::Event.name(), "event");
        assert_eq!(Clock::Ingest.name(), "ingest");
        assert_eq!(Clock::parse("ingest"), Some(Clock::Ingest));
        assert_eq!(Clock::parse("Event"), None);
    }

    #[test]
    fn the_summary_prints_the_spec_sample() {
        assert_eq!(
            interval().summary(336).to_json().to_compact(),
            r#"{"every":"1h","lookback":"2h","delay":"5m","runs":336}"#
        );
    }

    #[test]
    fn a_streaming_summary_has_no_period() {
        assert_eq!(
            streaming().summary(0).to_json().to_compact(),
            r#"{"every":null,"lookback":"0m","delay":"30m","runs":0}"#
        );
    }

    #[test]
    fn durations_print_in_the_files_grammar_only() {
        let text = |seconds| duration_text(Duration::from_secs(seconds));
        assert_eq!(text(0), "0m");
        assert_eq!(text(60), "1m");
        assert_eq!(text(300), "5m");
        assert_eq!(text(3_540), "59m");
        assert_eq!(text(3_600), "1h");
        assert_eq!(text(5_400), "90m");
        assert_eq!(text(7_200), "2h");
        assert_eq!(text(82_800), "23h");
        assert_eq!(text(86_400), "1d");
        assert_eq!(text(90_000), "25h");
        assert_eq!(text(14 * 86_400), "14d");
    }

    #[test]
    fn a_duration_that_is_not_whole_minutes_rounds_up() {
        let text = |seconds| duration_text(Duration::from_secs(seconds));
        assert_eq!(text(1), "1m");
        assert_eq!(text(59), "1m");
        assert_eq!(text(61), "2m");
        assert_eq!(text(90), "2m");
        assert_eq!(text(3_601), "61m");
        assert_eq!(duration_text(Duration::from_millis(1)), "1m");
        assert_eq!(duration_text(Duration::from_millis(60_001)), "2m");
        assert_eq!(duration_text(Duration::from_millis(60_000)), "1m");
    }

    #[test]
    fn the_summary_round_trips_through_the_cache_form() {
        let summary = interval().summary(336);
        let text = serde_json::to_string(&summary).unwrap();
        assert_eq!(
            serde_json::from_str::<ScheduleSummary>(&text).unwrap(),
            summary
        );
    }

    // --- the runs ---------------------------------------------------------

    /// A window of any two instants (`Window::new` is whole days).
    fn win(from: &str, to: &str) -> Window {
        Window {
            from: ts(from),
            to: ts(to),
        }
    }

    fn times(schedule: &Schedule, window: &Window, anchor: Duration) -> Vec<String> {
        schedule
            .runs(window, anchor)
            .unwrap()
            .map(|run| run.t.to_string())
            .collect()
    }

    fn at_utc(day: &str, hours: &[&str]) -> Vec<String> {
        hours
            .iter()
            .map(|hour| format!("{day}T{hour}:00Z"))
            .collect()
    }

    fn not_modelled(schedule: &Schedule, window: &Window) -> String {
        schedule
            .runs(window, Duration::ZERO)
            .unwrap_err()
            .what
            .into_owned()
    }

    fn cron_of(expression: &str) -> Schedule {
        Schedule::Cron {
            expression: expression.into(),
            zone: "UTC".into(),
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        }
    }

    fn rule_of(rrule: &str, start: Option<&str>) -> Schedule {
        Schedule::Recurrence {
            rrule: rrule.into(),
            zone: "UTC".into(),
            start: start.map(civil),
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        }
    }

    fn every(period: Duration) -> Schedule {
        Schedule::interval(period, period, Duration::ZERO, Clock::Event)
    }

    #[test]
    fn an_hourly_interval_is_one_run_each_hour_with_its_read_span() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        let runs: Vec<Run> = interval().runs(&window, Duration::ZERO).unwrap().collect();
        assert_eq!(runs.len(), 24);
        assert_eq!(runs[0].t, ts("2026-12-01T00:00:00Z"));
        assert_eq!(runs[23].t, ts("2026-12-01T23:00:00Z"));
        // [t - delay - lookback, t - delay) = [t - 2h5m, t - 5m)
        assert_eq!(runs[1].read_from, ts("2026-11-30T22:55:00Z"));
        assert_eq!(runs[1].read_to, ts("2026-12-01T00:55:00Z"));
        assert_eq!(runs[0].read_to, ts("2026-11-30T23:55:00Z"));
    }

    #[test]
    fn a_run_exactly_at_the_start_is_in_and_exactly_at_the_end_is_out() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T03:00:00Z");
        assert_eq!(
            times(&interval(), &window, Duration::ZERO),
            at_utc("2026-12-01", &["00:00", "01:00", "02:00"])
        );
        // one nanosecond is the whole difference to either side
        let schedule = every(HOUR);
        let runs = schedule.runs(&window, Duration::ZERO).unwrap();
        assert_eq!(runs.len(), 3);
    }

    #[test]
    fn an_anchor_moves_the_runs_by_its_remainder_over_the_period() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T03:00:00Z");
        let at7 = at_utc("2026-12-01", &["00:07", "01:07", "02:07"]);
        assert_eq!(times(&interval(), &window, 7 * MINUTE), at7);
        // an anchor of the period is an anchor of nothing, a period and a
        // remainder is the remainder
        assert_eq!(
            times(&interval(), &window, HOUR),
            times(&interval(), &window, Duration::ZERO)
        );
        assert_eq!(times(&interval(), &window, HOUR + 7 * MINUTE), at7);
        assert_eq!(times(&interval(), &window, 5 * HOUR + 7 * MINUTE), at7);
        // just under a period
        assert_eq!(
            times(&interval(), &window, Duration::from_secs(3_599))[0],
            "2026-12-01T00:59:59Z"
        );
    }

    #[test]
    fn a_period_that_does_not_divide_a_day_is_aligned_to_the_epoch_not_to_midnight() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        let seven = every(7 * MINUTE);
        let list = times(&seven, &window, Duration::ZERO);
        // 206 multiples of 7 minutes since 1970 fall on this day
        assert_eq!(list.len(), 206);
        assert_eq!(list[0], "2026-12-01T00:03:00Z");
        assert_eq!(list[1], "2026-12-01T00:10:00Z");
        assert_eq!(list[205], "2026-12-01T23:58:00Z");
        // the next day starts where the 7 minutes leave it
        let next = win("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z");
        assert_eq!(
            times(&seven, &next, Duration::ZERO)[0],
            "2026-12-02T00:05:00Z"
        );
    }

    #[test]
    fn sub_second_anchors_and_periods_are_kept_to_the_nanosecond() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T00:00:03Z");
        let schedule = every(Duration::from_millis(1_500));
        assert_eq!(
            times(&schedule, &window, Duration::from_millis(250)),
            vec!["2026-12-01T00:00:00.25Z", "2026-12-01T00:00:01.75Z"]
        );
    }

    #[test]
    fn an_active_bound_on_a_run_keeps_the_start_and_drops_the_end() {
        let schedule = Schedule::Interval {
            every: HOUR,
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
            active: Some(Active {
                from: Some(ts("2026-12-01T03:00:00Z")),
                to: Some(ts("2026-12-01T05:00:00Z")),
            }),
            mask: None,
            end_inclusive: false,
        };
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        assert_eq!(
            times(&schedule, &window, Duration::ZERO),
            at_utc("2026-12-01", &["03:00", "04:00"])
        );
    }

    #[test]
    fn an_active_span_with_one_bound_open_and_one_outside_the_window() {
        let bounded = |from: Option<&str>, to: Option<&str>| Schedule::Interval {
            every: HOUR,
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
            active: Some(Active {
                from: from.map(ts),
                to: to.map(ts),
            }),
            mask: None,
            end_inclusive: false,
        };
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T04:00:00Z");
        assert_eq!(
            times(
                &bounded(Some("2026-12-01T02:00:00Z"), None),
                &window,
                Duration::ZERO
            ),
            at_utc("2026-12-01", &["02:00", "03:00"])
        );
        assert_eq!(
            times(
                &bounded(None, Some("2026-12-01T02:00:00Z")),
                &window,
                Duration::ZERO
            ),
            at_utc("2026-12-01", &["00:00", "01:00"])
        );
        // wholly outside, and an empty span
        assert!(
            times(
                &bounded(Some("2026-12-05T00:00:00Z"), None),
                &window,
                Duration::ZERO
            )
            .is_empty()
        );
        assert!(
            times(
                &bounded(None, Some("2026-11-01T00:00:00Z")),
                &window,
                Duration::ZERO
            )
            .is_empty()
        );
        assert!(
            times(
                &bounded(Some("2026-12-01T02:00:00Z"), Some("2026-12-01T02:00:00Z")),
                &window,
                Duration::ZERO
            )
            .is_empty()
        );
        // an unbounded span is every run
        assert_eq!(
            times(&bounded(None, None), &window, Duration::ZERO).len(),
            4
        );
    }

    fn masked(expressions: &[&str]) -> Schedule {
        Schedule::Interval {
            every: 4 * MINUTE,
            lookback: 4 * MINUTE,
            delay: 7 * MINUTE,
            clock: Clock::Event,
            active: None,
            mask: Some(Mask {
                expressions: expressions.iter().map(|e| (*e).to_owned()).collect(),
                zone: "UTC".into(),
            }),
            end_inclusive: false,
        }
    }

    #[test]
    fn a_mask_keeps_the_runs_in_its_span_from_the_start_to_before_the_end() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        assert_eq!(
            times(&masked(&["day 08:00Z-08:12Z"]), &window, Duration::ZERO),
            vec![
                "2026-12-01T08:00:00Z",
                "2026-12-01T08:04:00Z",
                "2026-12-01T08:08:00Z"
            ]
        );
        // two recurrences: a run is kept when either names it
        assert_eq!(
            times(
                &masked(&["day 08:00Z-08:04Z", "day 20:00Z-20:08Z"]),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T08:00:00Z",
                "2026-12-01T20:00:00Z",
                "2026-12-01T20:04:00Z"
            ]
        );
    }

    #[test]
    fn a_mask_that_drops_every_run_is_an_empty_list_not_an_error() {
        let window = win("2026-12-13T00:00:00Z", "2026-12-14T00:00:00Z"); // a Sunday
        assert!(
            times(
                &masked(&["week monday 00:00Z-23:00Z"]),
                &window,
                Duration::ZERO
            )
            .is_empty()
        );
        let day = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        // a span of equal ends is empty
        assert!(times(&masked(&["day 09:00Z-09:00Z"]), &day, Duration::ZERO).is_empty());
        // a run is kept when a mask matches; none at all masks nothing
        assert_eq!(times(&masked(&[]), &day, Duration::ZERO).len(), 360);
    }

    #[test]
    fn a_week_mask_names_weekdays_a_days_mask_a_range_round_the_week() {
        let week = win("2026-12-13T00:00:00Z", "2026-12-20T00:00:00Z"); // Sunday to Saturday
        assert_eq!(
            times(
                &masked(&["week monday,friday 00:00Z-00:04Z"]),
                &week,
                Duration::ZERO
            ),
            vec!["2026-12-14T00:00:00Z", "2026-12-18T00:00:00Z"]
        );
        assert_eq!(
            times(
                &masked(&["days friday-monday 00:00Z-00:04Z"]),
                &week,
                Duration::ZERO
            ),
            vec![
                "2026-12-13T00:00:00Z",
                "2026-12-14T00:00:00Z",
                "2026-12-18T00:00:00Z",
                "2026-12-19T00:00:00Z"
            ]
        );
        assert_eq!(
            times(
                &masked(&["days monday-monday 00:00Z-00:04Z"]),
                &week,
                Duration::ZERO
            ),
            vec!["2026-12-14T00:00:00Z"]
        );
    }

    #[test]
    fn a_month_mask_names_days_and_the_last_day() {
        let window = win("2026-11-30T00:00:00Z", "2026-12-03T00:00:00Z");
        assert_eq!(
            times(
                &masked(&["month 1,last 00:00Z-00:04Z"]),
                &window,
                Duration::ZERO
            ),
            vec!["2026-11-30T00:00:00Z", "2026-12-01T00:00:00Z"]
        );
        // a 31st is not in a month of 30 days, nor the 30th in February
        let february = win("2026-02-27T00:00:00Z", "2026-03-02T00:00:00Z");
        assert_eq!(
            times(
                &masked(&["month 29,30,31,last 00:00Z-00:04Z"]),
                &february,
                Duration::ZERO
            ),
            vec!["2026-02-28T00:00:00Z"]
        );
        let leap = win("2028-02-27T00:00:00Z", "2028-03-02T00:00:00Z");
        assert_eq!(
            times(
                &masked(&["month 29,last 00:00Z-00:04Z"]),
                &leap,
                Duration::ZERO
            ),
            vec!["2028-02-29T00:00:00Z"]
        );
    }

    #[test]
    fn an_overnight_mask_runs_to_midnight_and_from_midnight_on_the_day_after() {
        // 22:00 to 00:08, on mondays: Monday 22:00 to Tuesday 00:08
        let window = win("2026-12-14T00:00:00Z", "2026-12-16T00:00:00Z");
        let list = times(
            &masked(&["week monday 22:00Z-00:08Z"]),
            &window,
            Duration::ZERO,
        );
        assert_eq!(list.len(), 2 * 60 / 4 + 2);
        assert_eq!(list[0], "2026-12-14T22:00:00Z");
        assert_eq!(list[29], "2026-12-14T23:56:00Z");
        assert_eq!(list[30], "2026-12-15T00:00:00Z");
        assert_eq!(list[31], "2026-12-15T00:04:00Z");
        // the first night of a window that starts after midnight has no tail
        let later = win("2026-12-15T00:00:00Z", "2026-12-16T00:00:00Z");
        assert_eq!(
            times(
                &masked(&["week monday 22:00Z-00:08Z"]),
                &later,
                Duration::ZERO
            ),
            vec!["2026-12-15T00:00:00Z", "2026-12-15T00:04:00Z"]
        );
    }

    #[test]
    fn a_mask_that_cannot_be_read_or_is_in_another_zone_is_not_modelled() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        for expression in [
            "",
            "hourly 08:00Z-17:00Z",
            "day 8:00-17:00",
            "day 25:00Z-26:00Z",
            "day 08:60Z-09:00Z",
            "week funday 08:00Z-17:00Z",
            "month 0 08:00Z-17:00Z",
            "month 32 08:00Z-17:00Z",
            "days monday 08:00Z-17:00Z",
            "day 08:00Z",
        ] {
            assert_eq!(
                not_modelled(&masked(&[expression]), &window),
                "schedule::runs (a mask expression it cannot read)",
                "{expression:?}"
            );
        }
        let zoned = Schedule::Interval {
            every: 4 * MINUTE,
            lookback: 4 * MINUTE,
            delay: Duration::ZERO,
            clock: Clock::Event,
            active: None,
            mask: Some(Mask {
                expressions: vec!["day 08:00Z-17:00Z".into()],
                zone: "Mars/Phobos".into(),
            }),
            end_inclusive: false,
        };
        assert_eq!(
            not_modelled(&zoned, &window),
            "schedule::runs (a time zone the database does not have)"
        );
    }

    #[test]
    fn a_one_minute_interval_over_ninety_days_is_129600_runs() {
        let window = win("2026-09-01T00:00:00Z", "2026-11-30T00:00:00Z");
        assert_eq!(window.days(), 90);
        let runs: Vec<Run> = every(MINUTE)
            .runs(&window, Duration::ZERO)
            .unwrap()
            .collect();
        assert_eq!(runs.len(), 129_600);
        assert_eq!(runs[0].t, ts("2026-09-01T00:00:00Z"));
        assert_eq!(runs[129_599].t, ts("2026-11-29T23:59:00Z"));
        assert!(runs.windows(2).all(|pair| pair[0].t < pair[1].t));
        // the same count through a 5-field cron
        let fires = cron_of("* * * * *").runs(&window, Duration::ZERO).unwrap();
        assert_eq!(fires.len(), 129_600);
    }

    #[test]
    fn an_interval_of_zero_or_more_than_a_million_runs_is_not_modelled() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        assert_eq!(
            not_modelled(&every(Duration::ZERO), &window),
            "schedule::runs (an interval of zero)"
        );
        let long = win("2026-01-01T00:00:00Z", "2026-04-01T00:00:00Z"); // 90 days
        // 90 days of seconds is 7,776,000 runs
        assert_eq!(
            not_modelled(&every(Duration::from_secs(1)), &long),
            "schedule::runs (more than 1,000,000 runs)"
        );
        // 1,000,000 exactly is the most
        let exact = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        assert_eq!(
            every(Duration::from_micros(86_400))
                .runs(&exact, Duration::ZERO)
                .unwrap()
                .len(),
            1_000_000
        );
        assert_eq!(
            not_modelled(&every(Duration::from_micros(86_399)), &exact),
            "schedule::runs (more than 1,000,000 runs)"
        );
        // one run more than the most: the day and one period after it
        let over = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00.0864Z");
        assert_eq!(
            not_modelled(&every(Duration::from_micros(86_400)), &over),
            "schedule::runs (more than 1,000,000 runs)"
        );
    }

    #[test]
    fn a_daily_or_weekly_time_more_than_fourteen_hours_from_utc_is_found_at_either_end() {
        // Juneau kept its local mean time, +15:02:19, until 1867: midnight of
        // the 11th is 08:57:41 UTC on the 10th, before a window that ends at 09:30
        let juneau = win("1850-06-10T00:00:00Z", "1850-06-10T09:30:00Z");
        for rrule in ["FREQ=DAILY", "FREQ=WEEKLY"] {
            assert_eq!(
                times(
                    &zoned_rule(rrule, "America/Juneau", "1850-06-04T00:00:00"),
                    &juneau,
                    Duration::ZERO
                ),
                vec!["1850-06-10T08:57:41Z"],
                "{rrule}"
            );
        }
        // Manila's, -15:56:08, until 1845: 23:00 on the 9th is 14:56:08 UTC on
        // the 10th, after a window that starts at 14:00
        let manila = win("1844-06-10T14:00:00Z", "1844-06-11T00:00:00Z");
        for rrule in ["FREQ=DAILY", "FREQ=WEEKLY"] {
            assert_eq!(
                times(
                    &zoned_rule(rrule, "Asia/Manila", "1844-06-02T23:00:00"),
                    &manila,
                    Duration::ZERO
                ),
                vec!["1844-06-10T14:56:08Z"],
                "{rrule}"
            );
        }
    }

    #[test]
    fn a_window_shorter_than_the_period_holds_its_one_run() {
        let window = win("2026-12-01T00:30:00Z", "2026-12-01T00:40:00Z");
        assert_eq!(
            times(&every(HOUR), &window, 35 * MINUTE),
            vec!["2026-12-01T00:35:00Z"]
        );
        // and two when the second falls just inside the end
        assert_eq!(
            times(&every(5 * MINUTE), &window, 4 * MINUTE),
            vec!["2026-12-01T00:34:00Z", "2026-12-01T00:39:00Z"]
        );
    }

    #[test]
    fn a_streaming_schedule_has_no_runs_and_that_is_not_an_error() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        let runs = streaming().runs(&window, 7 * MINUTE).unwrap();
        assert_eq!(runs.len(), 0);
    }

    // --- cron: Splunk ---------------------------------------------------------

    #[test]
    fn a_quartz_cron_fires_at_its_seconds() {
        let window = win("2026-12-14T00:00:00Z", "2026-12-15T00:00:00Z");
        assert_eq!(
            times(&cron_of("30 15 10 * * ?"), &window, Duration::ZERO),
            vec!["2026-12-14T10:15:30Z"]
        );
    }

    #[test]
    fn a_weekday_cron_fires_on_monday_to_friday() {
        let window = win("2026-12-13T00:00:00Z", "2026-12-21T00:00:00Z"); // Sunday to Sunday
        assert_eq!(
            times(&cron_of("0 9 * * 1-5"), &window, Duration::ZERO),
            vec![
                "2026-12-14T09:00:00Z",
                "2026-12-15T09:00:00Z",
                "2026-12-16T09:00:00Z",
                "2026-12-17T09:00:00Z",
                "2026-12-18T09:00:00Z",
            ]
        );
        let runs: Vec<Run> = cron_of("0 9 * * 1-5")
            .runs(&window, Duration::ZERO)
            .unwrap()
            .collect();
        assert_eq!(runs[0].read_from, ts("2026-12-14T08:00:00Z"));
        assert_eq!(runs[0].read_to, ts("2026-12-14T09:00:00Z"));
        // the anchor moves nothing
        assert_eq!(
            times(&cron_of("0 9 * * 1-5"), &window, 7 * MINUTE),
            times(&cron_of("0 9 * * 1-5"), &window, Duration::ZERO)
        );
    }

    #[test]
    fn a_step_restarts_at_each_hour_so_seven_minutes_is_four_minutes_across_the_boundary() {
        let window = win("2026-12-01T10:00:00Z", "2026-12-01T12:00:00Z");
        let list = times(&cron_of("*/7 * * * *"), &window, Duration::ZERO);
        let minutes: Vec<&str> = list.iter().map(|t| t.get(14..16).unwrap()).collect();
        let hour = ["00", "07", "14", "21", "28", "35", "42", "49", "56"];
        assert_eq!(list.len(), 18);
        assert_eq!(minutes[..9], hour);
        assert_eq!(minutes[9..], hour);
        assert_eq!(list[8], "2026-12-01T10:56:00Z");
        assert_eq!(list[9], "2026-12-01T11:00:00Z"); // four minutes later, not seven
    }

    #[test]
    fn a_day_of_month_and_a_day_of_week_both_set_fire_on_either() {
        // Vixie and Splunk: the 13th, or a Friday (December 2026: the 13th is a Sunday)
        let december = win("2026-12-01T00:00:00Z", "2027-01-01T00:00:00Z");
        let days = |expression: &str| -> Vec<String> {
            times(&cron_of(expression), &december, Duration::ZERO)
                .iter()
                .map(|t| t.get(8..10).unwrap().to_owned())
                .collect()
        };
        assert_eq!(days("0 0 13 * 5"), ["04", "11", "13", "18", "25"]);
        // one of them `*`: the other alone
        assert_eq!(days("0 0 13 * *"), ["13"]);
        assert_eq!(days("0 0 * * 5"), ["04", "11", "18", "25"]);
        // a step on the star is still a star: both must match (the 1st, 14th
        // and 27th are never a Friday this month)
        assert!(days("0 0 */13 * 5").is_empty());
    }

    #[test]
    fn sunday_is_zero_seven_or_its_name_and_names_are_any_case() {
        let window = win("2026-12-13T00:00:00Z", "2026-12-20T00:00:00Z"); // a Sunday is the 13th
        for expression in [
            "0 0 * * 0",
            "0 0 * * 7",
            "0 0 * * SUN",
            "0 0 * * sun",
            "0 0 * * Sun",
        ] {
            assert_eq!(
                times(&cron_of(expression), &window, Duration::ZERO),
                vec!["2026-12-13T00:00:00Z"],
                "{expression}"
            );
        }
        let year = win("2026-01-01T00:00:00Z", "2027-01-01T00:00:00Z");
        assert_eq!(
            times(&cron_of("0 0 1 JAN,jul *"), &year, Duration::ZERO),
            vec!["2026-01-01T00:00:00Z", "2026-07-01T00:00:00Z"]
        );
        assert_eq!(
            times(&cron_of("30 6 1 feb-mar *"), &year, Duration::ZERO),
            vec!["2026-02-01T06:30:00Z", "2026-03-01T06:30:00Z"]
        );
    }

    #[test]
    fn ranges_and_steps_combine() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        assert_eq!(
            times(&cron_of("*/20 9-17/4 * * *"), &window, Duration::ZERO),
            at_utc(
                "2026-12-01",
                &[
                    "09:00", "09:20", "09:40", "13:00", "13:20", "13:40", "17:00", "17:20", "17:40"
                ]
            )
        );
        // a step from a value runs to the end of the field
        assert_eq!(
            times(&cron_of("50/5 0 * * *"), &window, Duration::ZERO),
            at_utc("2026-12-01", &["00:50", "00:55"])
        );
        assert_eq!(
            times(&cron_of("0 0,12 * * *"), &window, Duration::ZERO),
            at_utc("2026-12-01", &["00:00", "12:00"])
        );
    }

    #[test]
    fn a_window_over_a_leap_day_has_the_29th_and_other_years_do_not() {
        let leap = win("2028-02-27T00:00:00Z", "2028-03-02T00:00:00Z");
        assert_eq!(
            times(&cron_of("0 0 * * *"), &leap, Duration::ZERO),
            vec![
                "2028-02-27T00:00:00Z",
                "2028-02-28T00:00:00Z",
                "2028-02-29T00:00:00Z",
                "2028-03-01T00:00:00Z"
            ]
        );
        assert_eq!(
            times(
                &cron_of("0 0 29 2 *"),
                &win("2028-01-01T00:00:00Z", "2029-01-01T00:00:00Z"),
                Duration::ZERO
            ),
            vec!["2028-02-29T00:00:00Z"]
        );
        assert!(
            times(
                &cron_of("0 0 29 2 *"),
                &win("2027-01-01T00:00:00Z", "2028-01-01T00:00:00Z"),
                Duration::ZERO
            )
            .is_empty()
        );
        // the 31st skips the months of 30 days and February
        let months = win("2026-04-01T00:00:00Z", "2026-07-01T00:00:00Z");
        assert!(times(&cron_of("0 0 31 4,6 *"), &months, Duration::ZERO).is_empty());
        assert_eq!(
            times(
                &cron_of("0 0 31 * *"),
                &win("2026-12-01T00:00:00Z", "2027-02-01T00:00:00Z"),
                Duration::ZERO
            ),
            vec!["2026-12-31T00:00:00Z", "2027-01-31T00:00:00Z"]
        );
    }

    #[test]
    fn a_fire_time_at_the_start_is_in_and_at_the_end_is_out() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T02:00:00Z");
        assert_eq!(
            times(&cron_of("0 * * * *"), &window, Duration::ZERO),
            at_utc("2026-12-01", &["00:00", "01:00"])
        );
        let day = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        assert_eq!(
            times(&cron_of("0 0 * * *"), &day, Duration::ZERO),
            at_utc("2026-12-01", &["00:00"])
        );
    }

    #[test]
    fn a_cron_that_cannot_be_read_or_is_in_another_zone_is_not_modelled() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        for expression in [
            "61 * * * *",
            "* 24 * * *",
            "* * 0 * *",
            "* * 32 * *",
            "* * * 13 *",
            "* * * * 8",
            "*/0 * * * *",
            "5-1 * * * *",
            "a b c d e",
            "* * * * MON-",
            "1,,2 * * * *",
            "? * * * *",
            "L * * * *",
        ] {
            assert_eq!(
                not_modelled(&cron_of(expression), &window),
                "schedule::runs (a cron expression it cannot read)",
                "{expression}"
            );
        }
        for expression in ["", "* * * *", "0 0 0 * * ? 2026 2027", "@hourly"] {
            assert_eq!(
                not_modelled(&cron_of(expression), &window),
                "schedule::runs (a cron expression of other than 5, 6 or 7 fields)",
                "{expression:?}"
            );
        }
        let unknown = Schedule::Cron {
            expression: "0 9 * * *".into(),
            zone: "Mars/Phobos".into(),
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        assert_eq!(
            not_modelled(&unknown, &window),
            "schedule::runs (a time zone the database does not have)"
        );
        let etc = match cron_of("0 9 * * *") {
            Schedule::Cron {
                expression,
                lookback,
                delay,
                clock,
                ..
            } => Schedule::Cron {
                expression,
                zone: "Etc/UTC".into(),
                lookback,
                delay,
                clock,
            },
            other => other,
        };
        assert_eq!(
            times(&etc, &window, Duration::ZERO),
            at_utc("2026-12-01", &["09:00"])
        );
    }

    // --- cron: Graylog (Quartz) -------------------------------------------------

    #[test]
    fn a_quartz_cron_has_seconds_and_a_question_mark_for_the_day_it_leaves_out() {
        let window = win("2026-12-13T00:00:00Z", "2026-12-20T00:00:00Z");
        assert_eq!(
            times(&cron_of("0 0 9 ? * MON-FRI"), &window, Duration::ZERO),
            vec![
                "2026-12-14T09:00:00Z",
                "2026-12-15T09:00:00Z",
                "2026-12-16T09:00:00Z",
                "2026-12-17T09:00:00Z",
                "2026-12-18T09:00:00Z",
            ]
        );
        // Quartz counts Sunday as 1: 2 is Monday, 7 Saturday
        assert_eq!(
            times(&cron_of("0 0 9 ? * 1"), &window, Duration::ZERO),
            vec!["2026-12-13T09:00:00Z"]
        );
        assert_eq!(
            times(&cron_of("0 0 9 ? * 7"), &window, Duration::ZERO),
            vec!["2026-12-19T09:00:00Z"]
        );
        let hour = win("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(
            times(&cron_of("15,45 * * * * ?"), &hour, Duration::ZERO),
            vec!["2026-12-01T10:00:15Z", "2026-12-01T10:00:45Z"]
        );
        let list = times(
            &cron_of("0 */5 * * * ?"),
            &win("2026-12-01T10:00:00Z", "2026-12-01T10:20:00Z"),
            Duration::ZERO,
        );
        assert_eq!(list.len(), 4);
        assert_eq!(list[3], "2026-12-01T10:15:00Z");
    }

    #[test]
    fn a_quartz_last_day_and_a_last_day_minus_n() {
        let months = win("2026-11-01T00:00:00Z", "2027-03-01T00:00:00Z");
        assert_eq!(
            times(&cron_of("0 0 0 L * ?"), &months, Duration::ZERO),
            vec![
                "2026-11-30T00:00:00Z",
                "2026-12-31T00:00:00Z",
                "2027-01-31T00:00:00Z",
                "2027-02-28T00:00:00Z"
            ]
        );
        assert_eq!(
            times(&cron_of("0 0 0 L-2 * ?"), &months, Duration::ZERO),
            vec![
                "2026-11-28T00:00:00Z",
                "2026-12-29T00:00:00Z",
                "2027-01-29T00:00:00Z",
                "2027-02-26T00:00:00Z"
            ]
        );
    }

    #[test]
    fn a_quartz_last_weekday_of_the_month_and_the_nth() {
        let december = win("2026-12-01T00:00:00Z", "2027-01-01T00:00:00Z");
        // the last Friday (6 is Friday in Quartz) and the first Monday (2)
        assert_eq!(
            times(&cron_of("0 0 12 ? * 6L"), &december, Duration::ZERO),
            vec!["2026-12-25T12:00:00Z"]
        );
        assert_eq!(
            times(&cron_of("0 0 12 ? * 2#1"), &december, Duration::ZERO),
            vec!["2026-12-07T12:00:00Z"]
        );
        assert_eq!(
            times(&cron_of("0 0 12 ? * MON#3"), &december, Duration::ZERO),
            vec!["2026-12-21T12:00:00Z"]
        );
        // a fifth Monday this month has none
        assert!(times(&cron_of("0 0 12 ? * MON#5"), &december, Duration::ZERO).is_empty());
        assert_eq!(
            times(
                &cron_of("0 0 12 ? * MON#5"),
                &win("2026-11-01T00:00:00Z", "2026-12-01T00:00:00Z"),
                Duration::ZERO
            ),
            vec!["2026-11-30T12:00:00Z"]
        );
    }

    #[test]
    fn a_quartz_year_is_read_and_exactly_one_day_field_must_be_a_question_mark() {
        let years = win("2026-01-01T00:00:00Z", "2029-01-01T00:00:00Z");
        assert_eq!(
            times(&cron_of("0 0 0 1 1 ? 2027"), &years, Duration::ZERO),
            vec!["2027-01-01T00:00:00Z"]
        );
        assert_eq!(
            times(&cron_of("0 0 0 1 1 ? 2026-2027"), &years, Duration::ZERO),
            vec!["2026-01-01T00:00:00Z", "2027-01-01T00:00:00Z"]
        );
        // Quartz itself rejects both day fields set, none to `?`, and both `?`:
        // not zero runs, not a guess
        for expression in [
            "0 0 0 13 * FRI",
            "0 0 0 13 * 6",
            "0 0 9 * * MON-FRI",
            "0 0 9 * * *",
            "0 0 9 ? * ?",
        ] {
            assert_eq!(
                not_modelled(&cron_of(expression), &years),
                "schedule::runs (a Quartz expression that does not leave exactly one day field to ?)",
                "{expression}"
            );
        }
    }

    #[test]
    fn a_quartz_nearest_weekday_is_not_modelled_and_the_question_mark_is_quartz_only() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        for expression in ["0 0 0 15W * ?", "0 0 0 LW * ?"] {
            assert_eq!(
                not_modelled(&cron_of(expression), &window),
                "schedule::runs (a Quartz W day of the month)",
                "{expression}"
            );
        }
        for expression in [
            "0 0 0 ? * 9",
            "0 0 0 L-x * ?",
            "0 0 0 ? * 2#6",
            "0 0 0 ? * 2#0",
            "0 0 0 ? * XL",
            // `#` and `nL` are Quartz's, of the day of week, and never with a step
            "0 0 * * 1#2",
            "0 0 * * 5L",
            "0 0 0 ? * 2#1/2",
            "0 0 0 5L * ?",
            // `L`, `L-n` and `W` are Quartz's, of the day of month, and never with a step
            "0 0 L * *",
            "0 0 L-2 * *",
            "0 0 15W * *",
            "0 0 L * * ?",
            "0 0 0 ? * L-2",
            "0 0 0 L/2 * ?",
            "0 0 0 15W/2 * ?",
            // `?` is Quartz's, and of a day field only
            "0 0 ? * *",
            "0 0 * * ?",
            "0 ? 0 ? * 2",
            "0 0 0 ? ? 2",
        ] {
            assert_eq!(
                not_modelled(&cron_of(expression), &window),
                "schedule::runs (a cron expression it cannot read)",
                "{expression}"
            );
        }
    }

    // --- recurrence rules -----------------------------------------------------------

    #[test]
    fn a_series_from_the_first_day_of_1970_is_walked_from_the_window_on() {
        // its days are counted from 0 (2026-12-01 is day 20788), and every
        // second day is in the series
        let window = win("2026-12-01T00:00:00Z", "2026-12-05T00:00:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY;INTERVAL=2", Some("1970-01-01T07:15:00")),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-01T07:15:00Z", "2026-12-03T07:15:00Z"]
        );
    }

    #[test]
    fn a_daily_rule_keeps_the_starts_second() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY", Some("2026-11-01T07:15:30")),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-01T07:15:30Z", "2026-12-02T07:15:30Z"]
        );
    }

    #[test]
    fn a_weekly_rule_every_third_week_counts_its_weeks_from_the_starts() {
        // Wednesday 2026-12-02: the weeks of Monday 11-30, 12-21 and 2027-01-11
        let window = win("2026-12-01T00:00:00Z", "2027-01-20T00:00:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=WEEKLY;INTERVAL=3", Some("2026-12-02T09:00:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-02T09:00:00Z",
                "2026-12-23T09:00:00Z",
                "2027-01-13T09:00:00Z"
            ]
        );
    }

    #[test]
    fn a_minutely_series_that_began_years_ago_is_walked_from_the_window_on() {
        // walked from its start, its 14 million minutes would pass the most periods
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T00:03:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=MINUTELY", Some("2000-01-01T00:00:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T00:00:00Z",
                "2026-12-01T00:01:00Z",
                "2026-12-01T00:02:00Z"
            ]
        );
    }

    #[test]
    fn a_daily_rule_with_an_hour_fires_at_that_hour_and_the_starts_minute() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-04T00:00:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY;BYHOUR=9", Some("2026-12-01T00:00:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T09:00:00Z",
                "2026-12-02T09:00:00Z",
                "2026-12-03T09:00:00Z"
            ]
        );
        // the start's time of day when no BY part names one
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY", Some("2026-12-01T08:30:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T08:30:00Z",
                "2026-12-02T08:30:00Z",
                "2026-12-03T08:30:00Z"
            ]
        );
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY;BYHOUR=9", Some("2026-12-01T08:30:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T09:30:00Z",
                "2026-12-02T09:30:00Z",
                "2026-12-03T09:30:00Z"
            ]
        );
        assert_eq!(
            times(
                &rule_of(
                    "FREQ=DAILY;BYHOUR=9,17;BYMINUTE=0,30",
                    Some("2026-12-02T00:00:00")
                ),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-02T09:00:00Z",
                "2026-12-02T09:30:00Z",
                "2026-12-02T17:00:00Z",
                "2026-12-02T17:30:00Z",
                "2026-12-03T09:00:00Z",
                "2026-12-03T09:30:00Z",
                "2026-12-03T17:00:00Z",
                "2026-12-03T17:30:00Z",
            ]
        );
    }

    #[test]
    fn nothing_fires_before_the_start_and_a_start_after_the_window_has_no_runs() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-04T00:00:00Z");
        // the 09:00 of the 1st is before a start at 10:00
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY;BYHOUR=9", Some("2026-12-01T10:00:00")),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-02T09:00:00Z", "2026-12-03T09:00:00Z"]
        );
        assert!(
            times(
                &rule_of("FREQ=DAILY", Some("2026-12-05T00:00:00")),
                &window,
                Duration::ZERO
            )
            .is_empty()
        );
        // a start exactly at a fire time is in
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY;BYHOUR=9", Some("2026-12-02T09:00:00")),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-02T09:00:00Z", "2026-12-03T09:00:00Z"]
        );
    }

    #[test]
    fn a_rule_with_no_start_starts_at_the_anchor() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T03:00:00Z");
        assert_eq!(
            times(&rule_of("FREQ=HOURLY", None), &window, Duration::ZERO),
            at_utc("2026-12-01", &["00:00", "01:00", "02:00"])
        );
        assert_eq!(
            times(&rule_of("FREQ=HOURLY", None), &window, 7 * MINUTE),
            at_utc("2026-12-01", &["00:07", "01:07", "02:07"])
        );
        // every 90 minutes from the epoch
        assert_eq!(
            times(
                &rule_of("FREQ=MINUTELY;INTERVAL=90", None),
                &window,
                Duration::ZERO
            ),
            at_utc("2026-12-01", &["00:00", "01:30"])
        );
    }

    #[test]
    fn a_minutely_rule_keeps_the_start_second_and_names_its_own() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T01:30:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=MINUTELY;INTERVAL=30", Some("2026-12-01T00:00:20")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T00:00:20Z",
                "2026-12-01T00:30:20Z",
                "2026-12-01T01:00:20Z"
            ]
        );
        // the first period's :05 is before the start, so it is not in the series
        assert_eq!(
            times(
                &rule_of(
                    "FREQ=MINUTELY;INTERVAL=30;BYSECOND=5",
                    Some("2026-12-01T00:00:20")
                ),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-01T00:30:05Z", "2026-12-01T01:00:05Z"]
        );
    }

    #[test]
    fn an_hourly_rule_with_an_interval_fires_only_on_the_days_and_hours_it_names() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z");
        let fires = |rule: &str| {
            times(
                &rule_of(rule, Some("2026-12-01T00:00:00")),
                &window,
                Duration::ZERO,
            )
        };
        // 2026-12-01 is a Tuesday: the hours of the 2nd are not fired
        assert_eq!(
            fires("FREQ=HOURLY;INTERVAL=2;BYHOUR=2,4;BYDAY=TU"),
            at_utc("2026-12-01", &["02:00", "04:00"])
        );
        assert_eq!(
            fires("FREQ=HOURLY;INTERVAL=2;BYDAY=TU"),
            at_utc(
                "2026-12-01",
                &[
                    "00:00", "02:00", "04:00", "06:00", "08:00", "10:00", "12:00", "14:00",
                    "16:00", "18:00", "20:00", "22:00"
                ]
            )
        );
        assert_eq!(
            fires("FREQ=HOURLY;INTERVAL=2;BYHOUR=2,4;BYDAY=WE"),
            at_utc("2026-12-02", &["02:00", "04:00"])
        );
        // an hour no step reaches is no fire
        assert_eq!(
            fires("FREQ=HOURLY;INTERVAL=2;BYHOUR=3;BYDAY=TU,WE"),
            Vec::<String>::new()
        );
    }

    #[test]
    fn an_hourly_rule_with_an_interval_places_its_seconds_in_the_minute() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T13:00:00Z");
        let hourly =
            |rule: &str, start: &str| times(&rule_of(rule, Some(start)), &window, Duration::ZERO);
        // BYSECOND names the seconds, whatever the start's
        assert_eq!(
            hourly("FREQ=HOURLY;INTERVAL=6;BYSECOND=15", "2026-12-01T03:00:00"),
            vec!["2026-12-01T03:00:15Z", "2026-12-01T09:00:15Z"]
        );
        assert_eq!(
            hourly(
                "FREQ=HOURLY;INTERVAL=6;BYMINUTE=7,40;BYSECOND=10,50",
                "2026-12-01T03:00:20"
            ),
            vec![
                "2026-12-01T03:07:10Z",
                "2026-12-01T03:07:50Z",
                "2026-12-01T03:40:10Z",
                "2026-12-01T03:40:50Z",
                "2026-12-01T09:07:10Z",
                "2026-12-01T09:07:50Z",
                "2026-12-01T09:40:10Z",
                "2026-12-01T09:40:50Z",
            ]
        );
        // with no BYSECOND, the start's own second
        assert_eq!(
            hourly("FREQ=HOURLY;INTERVAL=6", "2026-12-01T03:04:20"),
            vec!["2026-12-01T03:04:20Z", "2026-12-01T09:04:20Z"]
        );
    }

    #[test]
    fn a_window_that_ends_between_two_seconds_holds_the_whole_second_runs_inside_it() {
        // [00:01:00.5, 00:03:00.5): 00:01:00 is before it, 00:03:00 is in it
        let window = win("2026-12-01T00:01:00.5Z", "2026-12-01T00:03:00.5Z");
        let inside = vec!["2026-12-01T00:02:00Z", "2026-12-01T00:03:00Z"];
        assert_eq!(
            times(&cron_of("* * * * *"), &window, Duration::ZERO),
            inside
        );
        assert_eq!(
            times(
                &rule_of("FREQ=MINUTELY", Some("2026-12-01T00:00:00")),
                &window,
                Duration::ZERO
            ),
            inside
        );
        // on a whole second, the start is in and the end is out
        let whole = win("2026-12-01T00:01:00Z", "2026-12-01T00:03:00Z");
        assert_eq!(
            times(&cron_of("* * * * *"), &whole, Duration::ZERO),
            vec!["2026-12-01T00:01:00Z", "2026-12-01T00:02:00Z"]
        );
    }

    #[test]
    fn an_hourly_rule_with_an_interval_counts_from_the_start() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T04:00:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=HOURLY;INTERVAL=6", Some("2026-12-01T03:00:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T03:00:00Z",
                "2026-12-01T09:00:00Z",
                "2026-12-01T15:00:00Z",
                "2026-12-01T21:00:00Z",
                "2026-12-02T03:00:00Z",
            ]
        );
        // BYMINUTE expands an hour to the minutes it names
        assert_eq!(
            times(
                &rule_of(
                    "FREQ=HOURLY;INTERVAL=12;BYMINUTE=0,30",
                    Some("2026-12-01T03:00:00")
                ),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T03:00:00Z",
                "2026-12-01T03:30:00Z",
                "2026-12-01T15:00:00Z",
                "2026-12-01T15:30:00Z",
                "2026-12-02T03:00:00Z",
                "2026-12-02T03:30:00Z"
            ]
        );
        // BYHOUR limits an hourly rule
        assert_eq!(
            times(
                &rule_of("FREQ=HOURLY;BYHOUR=9,10", Some("2026-12-01T00:00:00")),
                &win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
                Duration::ZERO
            ),
            at_utc("2026-12-01", &["09:00", "10:00"])
        );
    }

    #[test]
    fn a_minutely_and_a_secondly_rule() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T01:00:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=MINUTELY;INTERVAL=30", Some("2026-12-01T00:00:00")),
                &window,
                Duration::ZERO
            ),
            at_utc("2026-12-01", &["00:00", "00:30"])
        );
        let minute = win("2026-12-01T00:00:00Z", "2026-12-01T00:01:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=SECONDLY;INTERVAL=20", Some("2026-12-01T00:00:05")),
                &minute,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T00:00:05Z",
                "2026-12-01T00:00:25Z",
                "2026-12-01T00:00:45Z"
            ]
        );
        assert_eq!(
            times(
                &rule_of("FREQ=MINUTELY;BYSECOND=10,40", Some("2026-12-01T00:00:00")),
                &minute,
                Duration::ZERO
            ),
            vec!["2026-12-01T00:00:10Z", "2026-12-01T00:00:40Z"]
        );
    }

    #[test]
    fn a_weekly_rule_fires_on_its_days_in_the_week_the_week_starts_on() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-15T00:00:00Z");
        // the start is a Tuesday (the 1st): its own week's Monday is before it
        assert_eq!(
            times(
                &rule_of("FREQ=WEEKLY;BYDAY=MO,FR", Some("2026-12-01T10:00:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-04T10:00:00Z",
                "2026-12-07T10:00:00Z",
                "2026-12-11T10:00:00Z",
                "2026-12-14T10:00:00Z"
            ]
        );
        // no BYDAY: the start's weekday
        assert_eq!(
            times(
                &rule_of("FREQ=WEEKLY", Some("2026-12-01T10:00:00")),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-01T10:00:00Z", "2026-12-08T10:00:00Z"]
        );
        // every second week
        assert_eq!(
            times(
                &rule_of(
                    "FREQ=WEEKLY;INTERVAL=2;BYDAY=MO",
                    Some("2026-12-01T10:00:00")
                ),
                &win("2026-12-01T00:00:00Z", "2027-01-05T00:00:00Z"),
                Duration::ZERO
            ),
            vec!["2026-12-14T10:00:00Z", "2026-12-28T10:00:00Z"]
        );
        // a week that starts on a Sunday: the start (a Wednesday) is in the
        // week of Sunday the 29th, whose days are before it
        assert_eq!(
            times(
                &rule_of(
                    "FREQ=WEEKLY;WKST=SU;BYDAY=SU,MO",
                    Some("2026-12-02T10:00:00")
                ),
                &win("2026-12-02T00:00:00Z", "2026-12-16T00:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2026-12-06T10:00:00Z",
                "2026-12-07T10:00:00Z",
                "2026-12-13T10:00:00Z",
                "2026-12-14T10:00:00Z"
            ]
        );
    }

    #[test]
    fn a_daily_rule_limited_to_a_weekday_and_an_until() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-22T00:00:00Z");
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY;BYDAY=MO", Some("2026-12-01T00:00:00")),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-07T00:00:00Z",
                "2026-12-14T00:00:00Z",
                "2026-12-21T00:00:00Z"
            ]
        );
        // UNTIL in full keeps a run at it, a date keeps that day
        assert_eq!(
            times(
                &rule_of(
                    "FREQ=DAILY;UNTIL=20261203T000000Z",
                    Some("2026-12-01T00:00:00")
                ),
                &window,
                Duration::ZERO
            ),
            vec![
                "2026-12-01T00:00:00Z",
                "2026-12-02T00:00:00Z",
                "2026-12-03T00:00:00Z"
            ]
        );
        assert_eq!(
            times(
                &rule_of("FREQ=DAILY;UNTIL=20261202", Some("2026-12-01T09:00:00")),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-01T09:00:00Z", "2026-12-02T09:00:00Z"]
        );
    }

    #[test]
    fn a_key_the_rule_does_not_model_is_refused_never_ignored() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        // a misspelt BYHOUR would list 31 runs at midnight, an unknown key
        // another rule, a DTSTART inside the rule every time wrong
        for rule in [
            "FREQ=DAILY;BYHOURS=9",
            "FREQ=DAILY;X-FOO=1",
            "FREQ=DAILY;byhour=9",
            "FREQ=DAILY;RDATE=20261201",
        ] {
            assert_eq!(
                not_modelled(&rule_of(rule, Some("2026-12-01T00:00:00")), &window),
                "schedule::runs (a recurrence rule key it does not model)",
                "{rule}"
            );
        }
        assert_eq!(
            not_modelled(
                &rule_of(
                    "FREQ=DAILY;DTSTART=20261201T000000Z",
                    Some("2026-12-01T00:00:00")
                ),
                &window
            ),
            "schedule::runs (a recurrence rule with DTSTART)"
        );
        // every supported key is still read
        let all =
            "FREQ=DAILY;INTERVAL=1;UNTIL=20261231;WKST=MO;BYSECOND=0;BYMINUTE=0;BYHOUR=9;BYDAY=TU";
        assert_eq!(
            times(
                &rule_of(all, Some("2026-12-01T00:00:00")),
                &window,
                Duration::ZERO
            ),
            vec!["2026-12-01T09:00:00Z"]
        );
    }

    #[test]
    fn a_rule_over_more_periods_than_it_walks_is_not_modelled_not_walked_for_ever() {
        // a secondly rule limited to one second a day, over a year: 31.5 million
        // periods for 365 runs
        let year = win("2026-01-01T00:00:00Z", "2027-01-01T00:00:00Z");
        let rule = "FREQ=SECONDLY;BYHOUR=23;BYMINUTE=59;BYSECOND=59";
        assert_eq!(
            not_modelled(&rule_of(rule, Some("2026-01-01T00:00:00")), &year),
            "schedule::runs (a recurrence rule over more than 10,000,000 periods)"
        );
        // 90 days of seconds (7,776,000 periods) is walked
        let days = win("2026-09-01T00:00:00Z", "2026-11-30T00:00:00Z");
        let list = times(
            &rule_of(rule, Some("2026-09-01T00:00:00")),
            &days,
            Duration::ZERO,
        );
        assert_eq!(list.len(), 90);
        assert_eq!(list[0], "2026-09-01T23:59:59Z");
    }

    #[test]
    fn a_rule_that_is_not_modelled_says_which_part() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        for (rule, what) in [
            (
                "FREQ=DAILY;COUNT=3",
                "schedule::runs (a recurrence rule with COUNT)",
            ),
            (
                "FREQ=DAILY;BYMONTH=12",
                "schedule::runs (a recurrence rule with BYMONTH)",
            ),
            (
                "FREQ=DAILY;BYMONTHDAY=1",
                "schedule::runs (a recurrence rule with BYMONTHDAY)",
            ),
            (
                "FREQ=DAILY;BYYEARDAY=1",
                "schedule::runs (a recurrence rule with BYYEARDAY)",
            ),
            (
                "FREQ=DAILY;BYWEEKNO=1",
                "schedule::runs (a recurrence rule with BYWEEKNO)",
            ),
            (
                "FREQ=DAILY;BYSETPOS=1",
                "schedule::runs (a recurrence rule with BYSETPOS)",
            ),
            (
                "FREQ=MONTHLY",
                "schedule::runs (a monthly or yearly recurrence rule)",
            ),
            (
                "FREQ=YEARLY",
                "schedule::runs (a monthly or yearly recurrence rule)",
            ),
            ("FREQ=WEEKLY;BYDAY=1MO", "schedule::runs (an ordinal BYDAY)"),
            (
                "FREQ=WEEKLY;BYDAY=-1FR",
                "schedule::runs (an ordinal BYDAY)",
            ),
        ] {
            assert_eq!(
                not_modelled(&rule_of(rule, Some("2026-12-01T00:00:00")), &window),
                what,
                "{rule}"
            );
        }
        for rule in [
            "",
            "DAILY",
            "FREQ=",
            "FREQ=FORTNIGHTLY",
            "FREQ=DAILY;FREQ=DAILY",
            "FREQ=DAILY;INTERVAL=0",
            "FREQ=DAILY;INTERVAL=x",
            "FREQ=DAILY;BYHOUR=24",
            "FREQ=DAILY;BYMINUTE=60",
            "FREQ=DAILY;BYSECOND=60",
            "FREQ=DAILY;BYDAY=XX",
            "FREQ=DAILY;UNTIL=soon",
            "FREQ=DAILY;UNTIL=20261301",
            "FREQ=DAILY;UNTIL=20261201T0000Z",
            "BYHOUR=9",
        ] {
            assert_eq!(
                not_modelled(&rule_of(rule, Some("2026-12-01T00:00:00")), &window),
                "schedule::runs (a recurrence rule it cannot read)",
                "{rule:?}"
            );
        }
        let unknown = Schedule::Recurrence {
            rrule: "FREQ=DAILY".into(),
            zone: "Mars/Phobos".into(),
            start: None,
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        assert_eq!(
            not_modelled(&unknown, &window),
            "schedule::runs (a time zone the database does not have)"
        );
    }

    #[test]
    fn the_read_span_of_every_kind_of_run_is_the_schedules_lookback_and_delay() {
        let window = win("2026-12-01T00:00:00Z", "2026-12-01T02:00:00Z");
        for schedule in [
            Schedule::interval(HOUR, 2 * HOUR, 5 * MINUTE, Clock::Event),
            Schedule::Cron {
                expression: "0 * * * *".into(),
                zone: "UTC".into(),
                lookback: 2 * HOUR,
                delay: 5 * MINUTE,
                clock: Clock::Event,
            },
            Schedule::Recurrence {
                rrule: "FREQ=HOURLY".into(),
                zone: "UTC".into(),
                start: Some(civil("2026-12-01T00:00:00")),
                lookback: 2 * HOUR,
                delay: 5 * MINUTE,
                clock: Clock::Event,
            },
        ] {
            let runs: Vec<Run> = schedule.runs(&window, Duration::ZERO).unwrap().collect();
            assert_eq!(runs.len(), 2);
            assert_eq!(
                runs[1],
                Run::at(ts("2026-12-01T01:00:00Z"), 2 * HOUR, 5 * MINUTE)
            );
            assert_eq!(runs[1].read_from, ts("2026-11-30T22:55:00Z"));
            assert_eq!(runs[1].read_to, ts("2026-12-01T00:55:00Z"));
        }
    }

    // --- zones: daylight saving time ----------------------------------------------

    fn zoned_cron(expression: &str, zone: &str) -> Schedule {
        Schedule::Cron {
            expression: expression.into(),
            zone: zone.into(),
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        }
    }

    fn zoned_rule(rrule: &str, zone: &str, start: &str) -> Schedule {
        Schedule::Recurrence {
            rrule: rrule.into(),
            zone: zone.into(),
            start: Some(civil(start)),
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        }
    }

    // Europe/Paris, 2027: the clock goes from 02:00 CET (UTC+1) to 03:00 CEST
    // (UTC+2) on Sunday March 28, and back from 03:00 CEST to 02:00 CET on
    // Sunday October 31. Every expected instant below was worked out apart from this code, from the zone's
    // IANA rules (an independent calendar tool), not read back from it.

    #[test]
    fn a_daily_nine_oclock_in_paris_moves_an_hour_across_both_changes_in_utc() {
        let spring = win("2027-03-26T00:00:00Z", "2027-03-30T00:00:00Z");
        let expected = vec![
            "2027-03-26T08:00:00Z", // CET
            "2027-03-27T08:00:00Z",
            "2027-03-28T07:00:00Z", // CEST: the day of the change
            "2027-03-29T07:00:00Z",
        ];
        assert_eq!(
            times(
                &zoned_cron("0 9 * * *", "Europe/Paris"),
                &spring,
                Duration::ZERO
            ),
            expected
        );
        assert_eq!(
            times(
                &zoned_rule("FREQ=DAILY;BYHOUR=9", "Europe/Paris", "2027-03-01T00:00:00"),
                &spring,
                Duration::ZERO
            ),
            expected
        );
        let autumn = win("2027-10-29T00:00:00Z", "2027-11-02T00:00:00Z");
        let expected = vec![
            "2027-10-29T07:00:00Z", // CEST
            "2027-10-30T07:00:00Z",
            "2027-10-31T08:00:00Z", // CET: the day of the change
            "2027-11-01T08:00:00Z",
        ];
        assert_eq!(
            times(
                &zoned_cron("0 9 * * *", "Europe/Paris"),
                &autumn,
                Duration::ZERO
            ),
            expected
        );
        assert_eq!(
            times(
                &zoned_rule("FREQ=DAILY;BYHOUR=9", "Europe/Paris", "2027-10-01T00:00:00"),
                &autumn,
                Duration::ZERO
            ),
            expected
        );
        // the same expression in UTC does not move
        assert_eq!(
            times(&cron_of("0 9 * * *"), &spring, Duration::ZERO)[..2],
            ["2027-03-26T09:00:00Z", "2027-03-27T09:00:00Z"]
        );
    }

    #[test]
    fn a_fixed_time_the_spring_gap_skips_runs_once_later_by_the_length_of_the_gap() {
        // 02:30 does not exist on March 28: it is read with the offset before the
        // gap, 03:30 CEST, which is 01:30 UTC
        let window = win("2027-03-26T00:00:00Z", "2027-03-30T00:00:00Z");
        let expected = vec![
            "2027-03-26T01:30:00Z", // 02:30 CET
            "2027-03-27T01:30:00Z",
            "2027-03-28T01:30:00Z", // 03:30 CEST, the day of the gap
            "2027-03-29T00:30:00Z", // 02:30 CEST
        ];
        assert_eq!(
            times(
                &zoned_cron("30 2 * * *", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            expected
        );
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=DAILY;BYHOUR=2;BYMINUTE=30",
                    "Europe/Paris",
                    "2027-03-01T00:00:00"
                ),
                &window,
                Duration::ZERO
            ),
            expected
        );
        // 01:30 (before the gap) and 03:30 (after it) are ordinary: a UTC day
        // holds the 01:30 of two Paris days, the second already CEST
        assert_eq!(
            times(
                &zoned_cron("30 1 * * *", "Europe/Paris"),
                &win("2027-03-28T00:00:00Z", "2027-03-29T00:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-03-28T00:30:00Z", "2027-03-28T23:30:00Z"]
        );
        assert_eq!(
            times(
                &zoned_cron("30 3 * * *", "Europe/Paris"),
                &win("2027-03-28T00:00:00Z", "2027-03-29T00:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-03-28T01:30:00Z"]
        );
    }

    #[test]
    fn a_gap_and_the_hour_after_it_that_name_the_same_instant_run_once() {
        // 02:30 and 03:30 both land on 03:30 CEST (01:30 UTC) on March 28
        let window = win("2027-03-28T00:00:00Z", "2027-03-29T00:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("30 2,3 * * *", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            vec!["2027-03-28T01:30:00Z"]
        );
        // a quarter-hour step runs through the gap without a hole or a double
        let list = times(
            &zoned_cron("*/15 * * * *", "Europe/Paris"),
            &win("2027-03-28T00:00:00Z", "2027-03-28T03:00:00Z"),
            Duration::ZERO,
        );
        assert_eq!(list.len(), 12);
        assert_eq!(list[3], "2027-03-28T00:45:00Z"); // 01:45 CET
        assert_eq!(list[4], "2027-03-28T01:00:00Z"); // 03:00 CEST
    }

    #[test]
    fn a_fixed_time_the_autumn_fold_repeats_runs_at_its_first_occurrence_only() {
        // 02:30 happens twice on October 31 (CEST, then CET): the first, 00:30 UTC
        let window = win("2027-10-30T00:00:00Z", "2027-11-02T00:00:00Z");
        let expected = vec![
            "2027-10-30T00:30:00Z", // 02:30 CEST
            "2027-10-31T00:30:00Z", // the first 02:30 (CEST); 01:30 UTC is the second
            "2027-11-01T01:30:00Z", // 02:30 CET
        ];
        assert_eq!(
            times(
                &zoned_cron("30 2 * * *", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            expected
        );
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=DAILY;BYHOUR=2;BYMINUTE=30",
                    "Europe/Paris",
                    "2027-10-01T00:00:00"
                ),
                &window,
                Duration::ZERO
            ),
            expected
        );
    }

    #[test]
    fn an_hourly_rule_steps_in_elapsed_time_so_the_repeated_hour_is_walked_twice() {
        // every hour from midnight UTC on October 31: 25 elapsed hours of the
        // Paris day, 02:00 CEST, 02:00 CET (the repeated hour) and 03:00 CET among them
        let window = win("2027-10-30T22:00:00Z", "2027-10-31T03:00:00Z");
        assert_eq!(
            times(
                &zoned_rule("FREQ=HOURLY", "Europe/Paris", "2027-10-01T00:00:00"),
                &window,
                Duration::ZERO
            ),
            vec![
                "2027-10-30T22:00:00Z", // 00:00 CEST
                "2027-10-30T23:00:00Z", // 01:00 CEST
                "2027-10-31T00:00:00Z", // 02:00 CEST
                "2027-10-31T01:00:00Z", // 02:00 CET (the second 02:00)
                "2027-10-31T02:00:00Z", // 03:00 CET
            ]
        );
        // BYHOUR is a fixed hour: of the two passes of 02:xx only the first runs
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=2",
                    "Europe/Paris",
                    "2027-10-01T00:00:00"
                ),
                &window,
                Duration::ZERO
            ),
            vec!["2027-10-31T00:00:00Z"]
        );
        // through the spring gap a fixed hour fires once, shifted by the gap:
        // 02:00 does not exist, so it is 03:00 CEST (01:00 UTC)
        let spring = win("2027-03-27T23:00:00Z", "2027-03-28T03:00:00Z");
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=2",
                    "Europe/Paris",
                    "2027-03-01T00:00:00"
                ),
                &spring,
                Duration::ZERO
            ),
            vec!["2027-03-28T01:00:00Z"]
        );
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=3",
                    "Europe/Paris",
                    "2027-03-01T00:00:00"
                ),
                &spring,
                Duration::ZERO
            ),
            vec!["2027-03-28T01:00:00Z"]
        );
    }

    #[test]
    fn a_weekly_rule_in_a_zone_keeps_its_local_weekday_and_time_through_the_change() {
        // Mondays and Sundays at 09:00 Paris time around the spring change
        let window = win("2027-03-21T00:00:00Z", "2027-04-05T00:00:00Z");
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=WEEKLY;BYDAY=SU,MO;BYHOUR=9",
                    "Europe/Paris",
                    "2027-03-01T00:00:00"
                ),
                &window,
                Duration::ZERO
            ),
            vec![
                "2027-03-21T08:00:00Z",
                "2027-03-22T08:00:00Z",
                "2027-03-28T07:00:00Z", // the Sunday of the change
                "2027-03-29T07:00:00Z",
                "2027-04-04T07:00:00Z",
            ]
        );
    }

    #[test]
    fn new_york_has_its_own_changes_and_kolkata_and_tokyo_have_none() {
        // 2027-03-14: 02:00 EST (UTC-5) jumps to 03:00 EDT (UTC-4)
        let spring = win("2027-03-13T00:00:00Z", "2027-03-16T00:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("0 9 * * *", "America/New_York"),
                &spring,
                Duration::ZERO
            ),
            vec![
                "2027-03-13T14:00:00Z",
                "2027-03-14T13:00:00Z",
                "2027-03-15T13:00:00Z"
            ]
        );
        assert_eq!(
            times(
                &zoned_cron("30 2 14 3 *", "America/New_York"),
                &spring,
                Duration::ZERO
            ),
            vec!["2027-03-14T07:30:00Z"] // 03:30 EDT
        );
        // 2027-11-07: 02:00 EDT falls back to 01:00 EST: 01:30 is first at 05:30 UTC
        let autumn = win("2027-11-07T00:00:00Z", "2027-11-08T00:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("30 1 * * *", "America/New_York"),
                &autumn,
                Duration::ZERO
            ),
            vec!["2027-11-07T05:30:00Z"]
        );
        // half an hour east, and no change at all
        let day = win("2027-03-28T00:00:00Z", "2027-03-29T00:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("0 9 * * *", "Asia/Kolkata"),
                &day,
                Duration::ZERO
            ),
            vec!["2027-03-28T03:30:00Z"]
        );
        assert_eq!(
            times(&zoned_cron("0 9 * * *", "Asia/Tokyo"), &day, Duration::ZERO),
            vec!["2027-03-28T00:00:00Z"]
        );
    }

    #[test]
    fn a_zones_local_day_can_start_before_the_utc_window_does() {
        // 00:30 Tokyo on the 29th is 15:30 UTC on the 28th: in a window of the 28th
        let day = win("2027-03-28T00:00:00Z", "2027-03-29T00:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("30 0 * * *", "Asia/Tokyo"),
                &day,
                Duration::ZERO
            ),
            vec!["2027-03-28T15:30:00Z"]
        );
        // and 23:30 in Honolulu (UTC-10) on the 28th is 09:30 UTC on the 29th: not in it
        assert!(
            times(
                &zoned_cron("30 23 * * *", "Pacific/Honolulu"),
                &day,
                Duration::ZERO
            )
            .iter()
            .all(|t| t.as_str() >= "2027-03-28T00:00:00Z" && t.as_str() < "2027-03-29T00:00:00Z")
        );
        assert_eq!(
            times(
                &zoned_cron("30 23 * * *", "Pacific/Honolulu"),
                &day,
                Duration::ZERO
            ),
            vec!["2027-03-28T09:30:00Z"] // 23:30 on the 27th
        );
    }

    #[test]
    fn a_mask_in_a_zone_reads_the_zones_clock() {
        // 4-minute runs, kept 09:00 to 09:08 Paris time: 08:00 UTC before the
        // change, 07:00 UTC after it
        let masked_in = |zone: &str| Schedule::Interval {
            every: 4 * MINUTE,
            lookback: 4 * MINUTE,
            delay: Duration::ZERO,
            clock: Clock::Event,
            active: None,
            mask: Some(Mask {
                expressions: vec!["day 09:00Z-09:08Z".into()],
                zone: zone.into(),
            }),
            end_inclusive: false,
        };
        let spring = win("2027-03-27T00:00:00Z", "2027-03-29T00:00:00Z");
        assert_eq!(
            times(&masked_in("Europe/Paris"), &spring, Duration::ZERO),
            vec![
                "2027-03-27T08:00:00Z",
                "2027-03-27T08:04:00Z",
                "2027-03-28T07:00:00Z",
                "2027-03-28T07:04:00Z"
            ]
        );
        assert_eq!(
            times(&masked_in("UTC"), &spring, Duration::ZERO),
            vec![
                "2027-03-27T09:00:00Z",
                "2027-03-27T09:04:00Z",
                "2027-03-28T09:00:00Z",
                "2027-03-28T09:04:00Z"
            ]
        );
    }

    // --- the two shapes of a daylight saving change ----------------------------
    //
    // A schedule that fires several times a day never loses a run to a clock
    // change: a wildcard or step in the hour runs at every real instant of a
    // matching local time, a fixed local hour runs once. Every instant below was
    // worked out apart from this code, from the zones' IANA rules.

    #[test]
    fn a_wildcard_hour_runs_at_both_instants_of_a_repeated_time_in_paris() {
        // 2027-10-31: 03:00 CEST goes back to 02:00 CET at 01:00 UTC, so 02:00 to
        // 02:59 is on the clock twice
        let window = win("2027-10-30T23:00:00Z", "2027-10-31T02:00:00Z");
        let hourly = times(
            &zoned_cron("0 * * * *", "Europe/Paris"),
            &window,
            Duration::ZERO,
        );
        assert_eq!(
            hourly,
            vec![
                "2027-10-30T23:00:00Z", // 01:00 CEST
                "2027-10-31T00:00:00Z", // 02:00 CEST
                "2027-10-31T01:00:00Z", // 02:00 CET
            ]
        );
        // the Quartz spelling, with seconds, is the same rule
        assert_eq!(
            times(
                &zoned_cron("0 0 * * * ?", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            hourly
        );
        // a quarter-hour step: the three hours of elapsed time are twelve runs
        let steps = times(
            &zoned_cron("*/15 * * * *", "Europe/Paris"),
            &window,
            Duration::ZERO,
        );
        assert_eq!(steps.len(), 12);
        assert_eq!(steps[3], "2027-10-30T23:45:00Z"); // 01:45 CEST
        assert_eq!(steps[4], "2027-10-31T00:00:00Z"); // 02:00 CEST
        assert_eq!(steps[7], "2027-10-31T00:45:00Z"); // 02:45 CEST
        assert_eq!(steps[8], "2027-10-31T01:00:00Z"); // 02:00 CET, the repeat
        assert_eq!(steps[11], "2027-10-31T01:45:00Z"); // 02:45 CET
        // every hour of the series (`*/1`) and every hour of the repeated one
        assert_eq!(
            times(
                &zoned_cron("0 */1 * * *", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            hourly
        );
    }

    #[test]
    fn a_wildcard_hour_runs_at_every_instant_of_the_day_the_clock_skips_an_hour() {
        // 2027-03-28 in Paris: 02:00 CET goes to 03:00 CEST at 01:00 UTC. No
        // local time is skipped by an hourly run: 03:00 CEST is the hour after
        // 01:00 CET, and nothing is shifted
        let window = win("2027-03-27T23:00:00Z", "2027-03-28T03:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("0 * * * *", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            vec![
                "2027-03-27T23:00:00Z", // 00:00 CET
                "2027-03-28T00:00:00Z", // 01:00 CET
                "2027-03-28T01:00:00Z", // 03:00 CEST
                "2027-03-28T02:00:00Z", // 04:00 CEST
            ]
        );
    }

    #[test]
    fn a_wildcard_hour_in_sydney_and_new_york_keeps_every_instant_through_both_changes() {
        // Sydney, 2027-04-04: 03:00 AEDT goes back to 02:00 AEST at 16:00 UTC the
        // day before: 02:00 twice
        assert_eq!(
            times(
                &zoned_cron("0 * * * *", "Australia/Sydney"),
                &win("2027-04-03T14:00:00Z", "2027-04-03T18:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-04-03T14:00:00Z", // 01:00 AEDT
                "2027-04-03T15:00:00Z", // 02:00 AEDT
                "2027-04-03T16:00:00Z", // 02:00 AEST
                "2027-04-03T17:00:00Z", // 03:00 AEST
            ]
        );
        // Sydney, 2027-10-03: 02:00 AEST goes to 03:00 AEDT at 16:00 UTC the day
        // before: 02:xx is skipped and nothing runs for it
        assert_eq!(
            times(
                &zoned_cron("0 * * * *", "Australia/Sydney"),
                &win("2027-10-02T15:00:00Z", "2027-10-02T18:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-10-02T15:00:00Z", // 01:00 AEST
                "2027-10-02T16:00:00Z", // 03:00 AEDT
                "2027-10-02T17:00:00Z", // 04:00 AEDT
            ]
        );
        // New York, 2027-11-07: 02:00 EDT goes back to 01:00 EST at 06:00 UTC
        assert_eq!(
            times(
                &zoned_cron("0 * * * *", "America/New_York"),
                &win("2027-11-07T04:00:00Z", "2027-11-07T08:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-11-07T04:00:00Z", // 00:00 EDT
                "2027-11-07T05:00:00Z", // 01:00 EDT
                "2027-11-07T06:00:00Z", // 01:00 EST
                "2027-11-07T07:00:00Z", // 02:00 EST
            ]
        );
        // New York, 2027-03-14: 02:00 EST goes to 03:00 EDT at 07:00 UTC
        assert_eq!(
            times(
                &zoned_cron("0 * * * *", "America/New_York"),
                &win("2027-03-14T05:00:00Z", "2027-03-14T09:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-03-14T05:00:00Z", // 00:00 EST
                "2027-03-14T06:00:00Z", // 01:00 EST
                "2027-03-14T07:00:00Z", // 03:00 EDT
                "2027-03-14T08:00:00Z", // 04:00 EDT
            ]
        );
    }

    #[test]
    fn a_fixed_hour_in_sydney_is_shifted_out_of_the_gap_and_first_in_the_fold() {
        // gap: 02:30 does not exist on 2027-10-03 (02:00 AEST goes to 03:00
        // AEDT): it is 03:30 AEDT, 16:30 UTC the day before
        let gap = win("2027-10-01T00:00:00Z", "2027-10-04T00:00:00Z");
        let expected = vec![
            "2027-10-01T16:30:00Z", // 02:30 AEST on the 2nd
            "2027-10-02T16:30:00Z", // 03:30 AEDT on the 3rd, shifted
            "2027-10-03T15:30:00Z", // 02:30 AEDT on the 4th
        ];
        assert_eq!(
            times(
                &zoned_cron("30 2 * * *", "Australia/Sydney"),
                &gap,
                Duration::ZERO
            ),
            expected
        );
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=DAILY;BYHOUR=2;BYMINUTE=30",
                    "Australia/Sydney",
                    "2027-10-01T00:00:00"
                ),
                &gap,
                Duration::ZERO
            ),
            expected
        );
        // fold: 02:30 happens twice on 2027-04-04: the first is 02:30 AEDT, 15:30
        // UTC the day before (the second is 16:30)
        let fold = win("2027-04-02T00:00:00Z", "2027-04-05T00:00:00Z");
        let expected = vec![
            "2027-04-02T15:30:00Z",
            "2027-04-03T15:30:00Z", // the first 02:30 on the 4th
            "2027-04-04T16:30:00Z", // 02:30 AEST on the 5th
        ];
        assert_eq!(
            times(
                &zoned_cron("30 2 * * *", "Australia/Sydney"),
                &fold,
                Duration::ZERO
            ),
            expected
        );
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=DAILY;BYHOUR=2;BYMINUTE=30",
                    "Australia/Sydney",
                    "2027-04-01T00:00:00"
                ),
                &fold,
                Duration::ZERO
            ),
            expected
        );
    }

    #[test]
    fn a_fixed_hour_on_an_hourly_rule_is_once_in_the_gap_and_once_in_the_fold() {
        let rule = |zone: &str, start: &str| zoned_rule("FREQ=HOURLY;BYHOUR=2", zone, start);
        // Sydney's fold: 02:00 AEDT and 02:00 AEST are both the hour 2, a fixed
        // hour fires at the first
        assert_eq!(
            times(
                &rule("Australia/Sydney", "2027-04-01T00:00:00"),
                &win("2027-04-03T13:00:00Z", "2027-04-03T18:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-04-03T15:00:00Z"]
        );
        // Sydney's gap: hour 2 is shifted to 03:00 AEDT, once
        assert_eq!(
            times(
                &rule("Australia/Sydney", "2027-10-01T00:00:00"),
                &win("2027-10-02T14:00:00Z", "2027-10-02T18:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-10-02T16:00:00Z"]
        );
        // New York's gap, 02:00 EST to 03:00 EDT at 07:00 UTC: once, at 03:00 EDT
        assert_eq!(
            times(
                &rule("America/New_York", "2027-03-01T00:00:00"),
                &win("2027-03-14T05:00:00Z", "2027-03-14T10:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-03-14T07:00:00Z"]
        );
        // New York's fold, 02:00 EDT to 01:00 EST: hour 1 runs at the first
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=1",
                    "America/New_York",
                    "2027-11-01T00:00:00"
                ),
                &win("2027-11-07T04:00:00Z", "2027-11-07T08:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-11-07T05:00:00Z"]
        );
        // a minutely rule shifts the whole skipped hour's minutes, once each
        let minutes = times(
            &zoned_rule(
                "FREQ=MINUTELY;BYHOUR=2",
                "Europe/Paris",
                "2027-03-01T00:00:00",
            ),
            &win("2027-03-28T00:00:00Z", "2027-03-28T03:00:00Z"),
            Duration::ZERO,
        );
        assert_eq!(minutes.len(), 60);
        assert_eq!(minutes[0], "2027-03-28T01:00:00Z");
        assert_eq!(minutes[59], "2027-03-28T01:59:00Z");
        // a shifted minute at the window's end is out, the one before it in
        let cut = times(
            &zoned_rule(
                "FREQ=MINUTELY;BYHOUR=2",
                "Europe/Paris",
                "2027-03-01T00:00:00",
            ),
            &win("2027-03-28T00:00:00Z", "2027-03-28T01:30:00Z"),
            Duration::ZERO,
        );
        assert_eq!(cut.len(), 30);
        assert_eq!(cut[29], "2027-03-28T01:29:00Z");
        // a minute the rule names in the skipped hour is shifted, and no other
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=MINUTELY;BYHOUR=2;BYMINUTE=30",
                    "Europe/Paris",
                    "2027-03-01T00:00:00",
                ),
                &win("2027-03-28T00:00:00Z", "2027-03-28T03:00:00Z"),
                Duration::ZERO,
            ),
            vec!["2027-03-28T01:30:00Z"]
        );
    }

    #[test]
    fn the_length_of_the_gap_is_what_a_fixed_time_is_shifted_by() {
        // Lord Howe, 2027-10-03: 02:00 (+10:30) goes to 02:30 (+11), a gap of 30
        // minutes: 02:10 is 02:40, 15:40 UTC the day before; not "an hour"
        assert_eq!(
            times(
                &zoned_cron("10 2 * * *", "Australia/Lord_Howe"),
                &win("2027-10-01T00:00:00Z", "2027-10-04T00:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-10-01T15:40:00Z", // 02:10 on the 2nd, +10:30
                "2027-10-02T15:40:00Z", // 02:10 on the 3rd, shifted to 02:40 +11
                "2027-10-03T15:10:00Z", // 02:10 on the 4th, +11
            ]
        );
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=2",
                    "Australia/Lord_Howe",
                    "2027-10-01T00:00:00"
                ),
                &win("2027-10-02T14:00:00Z", "2027-10-02T17:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-10-02T15:30:00Z"]
        );
        // Troll, 2027-03-28: 01:00 (+00) goes to 03:00 (+02), a gap of 2 hours:
        // 01:30 is 03:30, 01:30 UTC
        assert_eq!(
            times(
                &zoned_cron("30 1 * * *", "Antarctica/Troll"),
                &win("2027-03-27T00:00:00Z", "2027-03-30T00:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-03-27T01:30:00Z",
                "2027-03-28T01:30:00Z", // 03:30 +02, shifted 2 hours
                "2027-03-28T23:30:00Z", // 01:30 +02 on the 29th
                "2027-03-29T23:30:00Z",
            ]
        );
    }

    #[test]
    fn in_utc_a_civil_start_is_the_instant_it_names() {
        // the same runs as a start that was an instant: UTC has no offset
        let window = win("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        for zone in ["UTC", "Etc/UTC"] {
            let schedule = Schedule::Recurrence {
                rrule: "FREQ=HOURLY;INTERVAL=5".into(),
                zone: zone.into(),
                start: Some(civil("2026-12-01T03:20:00")),
                lookback: HOUR,
                delay: Duration::ZERO,
                clock: Clock::Event,
            };
            assert_eq!(
                times(&schedule, &window, Duration::ZERO),
                vec![
                    "2026-12-01T03:20:00Z",
                    "2026-12-01T08:20:00Z",
                    "2026-12-01T13:20:00Z",
                    "2026-12-01T18:20:00Z",
                    "2026-12-01T23:20:00Z",
                ]
            );
        }
    }

    #[test]
    fn an_hour_step_or_all_24_hours_is_several_times_a_day_whatever_it_is_written_as() {
        // Paris 2027-10-31, the repeated 02:xx: every one of these runs at both
        // 02:00s, 00:00 and 01:00 UTC
        let window = win("2027-10-30T22:00:00Z", "2027-10-31T04:00:00Z");
        let every_two = vec![
            "2027-10-30T22:00:00Z", // 00:00 CEST
            "2027-10-31T00:00:00Z", // 02:00 CEST
            "2027-10-31T01:00:00Z", // 02:00 CET, the repeat
            "2027-10-31T03:00:00Z", // 04:00 CET
        ];
        for expression in [
            "0 0 */2 * * ?",
            "0 0 0/2 * * ?",
            "0 0 0-23/2 * * ?",
            "0 0 0/2 * * ?",
            "0 0/2 * * *",
        ] {
            assert_eq!(
                times(
                    &zoned_cron(expression, "Europe/Paris"),
                    &window,
                    Duration::ZERO
                ),
                every_two,
                "{expression}"
            );
        }
        // every hour of the day, as a range or a list, is every hour
        let all: Vec<String> = (0..24).map(|hour| hour.to_string()).collect();
        for expression in [
            "0 0 0-23 * * ?".to_owned(),
            format!("0 0 {} * * ?", all.join(",")),
        ] {
            assert_eq!(
                times(
                    &zoned_cron(&expression, "Europe/Paris"),
                    &window,
                    Duration::ZERO
                ),
                vec![
                    "2027-10-30T22:00:00Z",
                    "2027-10-30T23:00:00Z",
                    "2027-10-31T00:00:00Z",
                    "2027-10-31T01:00:00Z",
                    "2027-10-31T02:00:00Z",
                    "2027-10-31T03:00:00Z",
                ],
                "{expression}"
            );
        }
        // short of 24 hours a range or a list is a fixed hour: once, at the
        // first of the repeated 02:00
        assert_eq!(
            times(
                &zoned_cron("0 0 1-3 * * ?", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            vec![
                "2027-10-30T23:00:00Z", // 01:00 CEST
                "2027-10-31T00:00:00Z", // 02:00 CEST, the first
                "2027-10-31T02:00:00Z", // 03:00 CET
            ]
        );
        assert_eq!(
            times(
                &zoned_cron("0 0 0,2 * * ?", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            vec!["2027-10-30T22:00:00Z", "2027-10-31T00:00:00Z"]
        );
        // in the spring gap a step has no 02:00 and a fixed hour is shifted
        let spring = win("2027-03-27T23:00:00Z", "2027-03-28T03:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("0 0 0/2 * * ?", "Europe/Paris"),
                &spring,
                Duration::ZERO
            ),
            vec!["2027-03-27T23:00:00Z", "2027-03-28T02:00:00Z"] // 00:00 CET, 04:00 CEST
        );
        assert_eq!(
            times(
                &zoned_cron("0 0 2 * * ?", "Europe/Paris"),
                &spring,
                Duration::ZERO
            ),
            vec!["2027-03-28T01:00:00Z"]
        );
    }

    #[test]
    fn a_byhour_on_a_sub_daily_rule_fires_at_the_first_of_a_repeated_hour() {
        // Paris 2027-10-31, 02:00 CEST then 02:00 CET
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=2",
                    "Europe/Paris",
                    "2027-10-01T00:00:00"
                ),
                &win("2027-10-30T22:00:00Z", "2027-10-31T03:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-10-31T00:00:00Z"]
        );
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=MINUTELY;BYHOUR=2;BYMINUTE=0,30",
                    "Europe/Paris",
                    "2027-10-01T00:00:00"
                ),
                &win("2027-10-30T22:00:00Z", "2027-10-31T03:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-10-31T00:00:00Z", "2027-10-31T00:30:00Z"]
        );
        // Troll, 2027-10-31: 03:00 +02 goes back to 01:00 +00, so 01:00 and 02:00
        // are on the clock twice; 03:00 once
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=1,2,3",
                    "Antarctica/Troll",
                    "2027-10-01T00:00:00"
                ),
                &win("2027-10-30T22:00:00Z", "2027-10-31T05:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-10-30T23:00:00Z", // 01:00 +02
                "2027-10-31T00:00:00Z", // 02:00 +02
                "2027-10-31T03:00:00Z", // 03:00 +00
            ]
        );
        // without BYHOUR every instant is a run
        assert_eq!(
            times(
                &zoned_rule("FREQ=HOURLY", "Antarctica/Troll", "2027-10-01T00:00:00"),
                &win("2027-10-30T22:00:00Z", "2027-10-31T05:00:00Z"),
                Duration::ZERO
            )
            .len(),
            7
        );
    }

    #[test]
    fn a_sub_daily_rule_keeps_its_start_s_minute_through_a_half_hour_change() {
        // Lord Howe is +11 until 2027-04-04 (02:00 to 01:30, +10:30), and +11
        // again from 2027-10-03. A start at 00:00 on January 1 keeps the minute
        // :00 of the local clock all winter: 00:30 UTC is 11:00 local
        let hourly = zoned_rule("FREQ=HOURLY", "Australia/Lord_Howe", "2027-01-01T00:00:00");
        assert_eq!(
            times(
                &hourly,
                &win("2027-09-29T23:00:00Z", "2027-09-30T03:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-09-29T23:30:00Z",
                "2027-09-30T00:30:00Z",
                "2027-09-30T01:30:00Z",
                "2027-09-30T02:30:00Z",
            ]
        );
        // the 02:00 hour of the gap day, 2027-10-03, is shifted by the gap's 30
        // minutes: 02:30 +11, 15:30 UTC
        assert_eq!(
            times(
                &zoned_rule(
                    "FREQ=HOURLY;BYHOUR=2",
                    "Australia/Lord_Howe",
                    "2027-01-01T00:00:00"
                ),
                &win("2027-10-02T14:00:00Z", "2027-10-02T17:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-10-02T15:30:00Z"]
        );
        // a rule with no BYHOUR reads no skipped time: the gap adds no run
        let secondly = zoned_rule(
            "FREQ=SECONDLY;BYMINUTE=0;BYSECOND=0",
            "Australia/Lord_Howe",
            "2027-10-01T00:00:00",
        );
        assert_eq!(
            times(
                &secondly,
                &win("2027-10-02T15:00:00Z", "2027-10-02T17:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-10-02T16:00:00Z"] // 03:00 +11; local 02:30 has minute 30
        );
    }

    #[test]
    fn an_interval_over_one_is_not_modelled_across_any_clock_change() {
        let even: String = (0..24)
            .step_by(2)
            .map(|h| h.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let refusal = |rule: &str, zone: &str, start: &str, from: &str, to: &str| {
            not_modelled(&zoned_rule(rule, zone, start), &win(from, to))
        };
        // a fold inside the window
        assert_eq!(
            refusal(
                &format!("FREQ=HOURLY;INTERVAL=2;BYHOUR={even}"),
                "Europe/Paris",
                "2027-10-01T00:00:00",
                "2027-10-30T00:00:00Z",
                "2027-11-02T00:00:00Z"
            ),
            "schedule::runs (an HOURLY recurrence with INTERVAL=2 and BYHOUR cannot place its \
             runs across Europe/Paris's clock change on 2027-10-31 03:00, when the clock goes \
             back; use INTERVAL=1 or a cron schedule)"
        );
        // a change between the start and the window: the gap in March
        let january = |rule: &str| {
            refusal(
                rule,
                "Europe/Paris",
                "2027-01-01T00:00:00",
                "2027-07-01T00:00:00Z",
                "2027-07-03T00:00:00Z",
            )
        };
        let march = "schedule::runs (an HOURLY recurrence with INTERVAL=3 and BYHOUR cannot place \
             its runs across Europe/Paris's clock change on 2027-03-28 02:00, when the clock \
             goes forward; use INTERVAL=1 or a cron schedule)";
        assert_eq!(january("FREQ=HOURLY;INTERVAL=3;BYHOUR=9"), march);
        assert_eq!(
            january(&format!("FREQ=HOURLY;INTERVAL=2;BYHOUR={even}")),
            march.replace("INTERVAL=3", "INTERVAL=2")
        );
        // the same rule from a start after the last change reads no change
        let quiet = zoned_rule(
            "FREQ=HOURLY;INTERVAL=3;BYHOUR=9",
            "Europe/Paris",
            "2027-04-01T00:00:00",
        );
        assert!(
            quiet
                .runs(
                    &win("2027-07-01T00:00:00Z", "2027-07-03T00:00:00Z"),
                    Duration::ZERO
                )
                .is_ok()
        );
        // a minutely rule, and a half-hour change
        assert_eq!(
            refusal(
                "FREQ=MINUTELY;INTERVAL=2;BYHOUR=2",
                "Australia/Lord_Howe",
                "2027-10-01T00:00:00",
                "2027-10-02T14:00:00Z",
                "2027-10-02T17:00:00Z"
            ),
            "schedule::runs (a MINUTELY recurrence with INTERVAL=2 and BYHOUR cannot place its \
             runs across Australia/Lord_Howe's clock change on 2027-10-03 02:00, when the clock \
             goes forward; use INTERVAL=1 or a cron schedule)"
        );
    }

    #[test]
    fn an_interval_over_one_without_byhour_is_refused_the_same_and_runs_when_nothing_changed() {
        let refusal = |rule: &str, zone: &str, start: &str, from: &str, to: &str| {
            not_modelled(&zoned_rule(rule, zone, start), &win(from, to))
        };
        // with no BYHOUR it is refused just the same: the Paris fold, from a start
        // before it
        assert_eq!(
            refusal(
                "FREQ=HOURLY;INTERVAL=2",
                "Europe/Paris",
                "2027-10-01T00:00:00",
                "2027-10-30T00:00:00Z",
                "2027-11-02T00:00:00Z"
            ),
            "schedule::runs (an HOURLY recurrence with INTERVAL=2 cannot place its runs across \
             Europe/Paris's clock change on 2027-10-31 03:00, when the clock goes back; use \
             INTERVAL=1 or a cron schedule)"
        );
        // the same for a SECONDLY rule, named as it is
        assert_eq!(
            refusal(
                "FREQ=SECONDLY;INTERVAL=2",
                "Europe/Paris",
                "2027-10-01T00:00:00",
                "2027-10-30T00:00:00Z",
                "2027-11-02T00:00:00Z"
            ),
            "schedule::runs (a SECONDLY recurrence with INTERVAL=2 cannot place its runs across \
             Europe/Paris's clock change on 2027-10-31 03:00, when the clock goes back; use \
             INTERVAL=1 or a cron schedule)"
        );
        // from a start after the last change in range, it runs
        for rule in [
            "FREQ=HOURLY;INTERVAL=2",
            "FREQ=MINUTELY;INTERVAL=15;BYHOUR=9",
        ] {
            assert!(
                zoned_rule(rule, "Europe/Paris", "2027-04-01T00:00:00")
                    .runs(
                        &win("2027-07-01T00:00:00Z", "2027-07-03T00:00:00Z"),
                        Duration::ZERO
                    )
                    .is_ok(),
                "{rule}"
            );
        }
        // and in UTC, which never changes, from any start
        assert!(
            zoned_rule("FREQ=HOURLY;INTERVAL=2", "UTC", "2027-01-01T00:00:00")
                .runs(
                    &win("2027-10-30T00:00:00Z", "2027-11-02T00:00:00Z"),
                    Duration::ZERO
                )
                .is_ok()
        );
        // INTERVAL=1 is modelled across the change
        for rule in [
            "FREQ=HOURLY",
            "FREQ=HOURLY;BYHOUR=9",
            "FREQ=MINUTELY;BYHOUR=9",
        ] {
            assert!(
                zoned_rule(rule, "Europe/Paris", "2027-01-01T00:00:00")
                    .runs(
                        &win("2027-10-30T00:00:00Z", "2027-11-02T00:00:00Z"),
                        Duration::ZERO
                    )
                    .is_ok(),
                "{rule}"
            );
        }
    }

    #[test]
    fn an_hourly_rule_at_lord_howe_keeps_its_minute_through_the_transition_hours() {
        let at = |rule: &str, start: &str, from: &str, to: &str| {
            times(
                &zoned_rule(rule, "Australia/Lord_Howe", start),
                &win(from, to),
                Duration::ZERO,
            )
        };
        // the April fold, 02:00 +11 to 01:30 +10:30 at 15:00 UTC: only :00 local,
        // so no 14:30 UTC (01:30 +11); the repeated :30 is not a minute of the rule
        for start in ["2027-01-01T00:00:00", "2027-04-01T00:00:00"] {
            assert_eq!(
                at(
                    "FREQ=HOURLY",
                    start,
                    "2027-04-03T13:00:00Z",
                    "2027-04-03T17:00:00Z"
                ),
                vec![
                    "2027-04-03T13:00:00Z",
                    "2027-04-03T14:00:00Z",
                    "2027-04-03T15:30:00Z",
                    "2027-04-03T16:30:00Z"
                ],
                "{start}"
            );
        }
        // the October gap, 02:00 +10:30 to 02:30 +11 at 15:30 UTC: no 15:00 UTC
        // (01:30 +10:30), and 02:00 is skipped
        let october = ("2027-10-02T14:00:00Z", "2027-10-02T17:00:00Z");
        assert_eq!(
            at("FREQ=HOURLY", "2027-09-30T00:00:00", october.0, october.1),
            vec!["2027-10-02T14:30:00Z", "2027-10-02T16:00:00Z"]
        );
        // a start at :20 keeps :20 local: no 15:20 UTC (01:50 +10:30)
        assert_eq!(
            at("FREQ=HOURLY", "2027-06-15T00:20:00", october.0, october.1),
            vec!["2027-10-02T14:50:00Z", "2027-10-02T16:20:00Z"]
        );
        // BYMINUTE=0,30 loses no run: 15:30 UTC is 02:30 +11, a real time just
        // after the gap
        assert_eq!(
            at(
                "FREQ=HOURLY;BYMINUTE=0,30",
                "2027-01-01T00:00:00",
                october.0,
                october.1
            ),
            vec![
                "2027-10-02T14:00:00Z",
                "2027-10-02T14:30:00Z",
                "2027-10-02T15:00:00Z",
                "2027-10-02T15:30:00Z",
                "2027-10-02T16:00:00Z",
                "2027-10-02T16:30:00Z"
            ]
        );
        // with BYHOUR=2 the hour the gap skips is shifted, from any start
        for start in ["2027-01-01T00:00:00", "2027-06-15T00:20:00"] {
            let times = at("FREQ=HOURLY;BYHOUR=2", start, october.0, october.1);
            assert_eq!(times.len(), 1, "{start}");
        }
    }

    #[test]
    fn an_interval_over_one_from_a_start_in_or_just_after_a_gap_is_refused() {
        // a refusal of the case, which a host reports as unsupported
        assert!(
            zoned_rule(
                "FREQ=HOURLY;INTERVAL=2",
                "Europe/Paris",
                "2027-03-28T02:30:00"
            )
            .runs(
                &win("2027-03-28T00:00:00Z", "2027-03-28T08:00:00Z"),
                Duration::ZERO
            )
            .unwrap_err()
            .is_refusal()
        );
        // and an unnamed part is not
        assert!(
            !zoned_cron("0 9 * * * ?", "Mars/Phobos")
                .runs(
                    &win("2027-03-28T00:00:00Z", "2027-03-28T08:00:00Z"),
                    Duration::ZERO
                )
                .unwrap_err()
                .is_refusal()
        );
        // Paris skips 02:00 to 03:00 on 2027-03-28: a start inside the gap
        // resolves to after it, and a start just after it still has the gap a
        // step behind; the refusal looks from a day before the start
        let refusal = |rule: &str, start: &str, from: &str, to: &str| {
            not_modelled(&zoned_rule(rule, "Europe/Paris", start), &win(from, to))
        };
        assert_eq!(
            refusal(
                "FREQ=HOURLY;INTERVAL=3;BYHOUR=9",
                "2027-03-28T02:30:00",
                "2027-03-28T00:00:00Z",
                "2027-04-01T00:00:00Z"
            ),
            "schedule::runs (an HOURLY recurrence with INTERVAL=3 and BYHOUR cannot place its \
             runs across Europe/Paris's clock change on 2027-03-28 02:00, when the clock goes \
             forward; use INTERVAL=1 or a cron schedule)"
        );
        assert_eq!(
            refusal(
                "FREQ=HOURLY;INTERVAL=2",
                "2027-03-28T02:30:00",
                "2027-03-28T00:00:00Z",
                "2027-03-28T08:00:00Z"
            ),
            "schedule::runs (an HOURLY recurrence with INTERVAL=2 cannot place its runs across \
             Europe/Paris's clock change on 2027-03-28 02:00, when the clock goes forward; use \
             INTERVAL=1 or a cron schedule)"
        );
        assert_eq!(
            refusal(
                "FREQ=MINUTELY;INTERVAL=15;BYHOUR=2",
                "2027-03-28T03:10:00",
                "2027-03-28T00:00:00Z",
                "2027-03-28T03:00:00Z"
            ),
            "schedule::runs (a MINUTELY recurrence with INTERVAL=15 and BYHOUR cannot place its \
             runs across Europe/Paris's clock change on 2027-03-28 02:00, when the clock goes \
             forward; use INTERVAL=1 or a cron schedule)"
        );
    }

    #[test]
    fn a_start_inside_a_change_keeps_no_run_before_its_own_time_on_the_clock() {
        // DAILY at hour 2 from 03:10 on the day Paris skips 02:xx: the skipped
        // 02:10 shifts onto the start's instant, but it is before 03:10 on the
        // clock, so the first run is the next day's
        assert_eq!(
            times(
                &zoned_rule("FREQ=DAILY;BYHOUR=2", "Europe/Paris", "2027-03-28T03:10:00"),
                &win("2027-03-28T00:00:00Z", "2027-03-30T00:00:00Z"),
                Duration::ZERO
            ),
            vec!["2027-03-29T00:10:00Z"]
        );
        // MINUTELY from the repeated 02:30 (00:30 UTC the first, 01:30 UTC the
        // second): 02:00 to 02:29 CET, before the start on the clock, is out
        let minutes = times(
            &zoned_rule("FREQ=MINUTELY", "Europe/Paris", "2027-10-31T02:30:00"),
            &win("2027-10-31T00:00:00Z", "2027-10-31T03:00:00Z"),
            Duration::ZERO,
        );
        assert_eq!(minutes.len(), 120);
        assert_eq!(minutes[0], "2027-10-31T00:30:00Z");
        assert_eq!(minutes[29], "2027-10-31T00:59:00Z");
        assert_eq!(minutes[30], "2027-10-31T01:30:00Z");
        // MINUTELY at hour 2 from 03:10 just after the gap: none
        assert!(
            times(
                &zoned_rule(
                    "FREQ=MINUTELY;BYHOUR=2",
                    "Europe/Paris",
                    "2027-03-28T03:10:00"
                ),
                &win("2027-03-28T00:00:00Z", "2027-03-28T03:00:00Z"),
                Duration::ZERO
            )
            .is_empty()
        );
        // HOURLY at Troll from the repeated 02:00: not the first 01:00
        assert_eq!(
            times(
                &zoned_rule("FREQ=HOURLY", "Antarctica/Troll", "2027-10-31T02:00:00"),
                &win("2027-10-30T22:00:00Z", "2027-10-31T05:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-10-31T00:00:00Z",
                "2027-10-31T02:00:00Z",
                "2027-10-31T03:00:00Z",
                "2027-10-31T04:00:00Z"
            ]
        );
    }

    #[test]
    fn a_step_that_selects_one_hour_is_a_fixed_hour() {
        // 2/24 is hour 2 once a day: one run in the Paris fold, not two
        let window = win("2027-10-30T22:00:00Z", "2027-10-31T04:00:00Z");
        assert_eq!(
            times(
                &zoned_cron("0 0 2/24 * * ?", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            vec!["2027-10-31T00:00:00Z"]
        );
        // and a step that selects several is several times a day
        assert_eq!(
            times(
                &zoned_cron("0 0 2/12 * * ?", "Europe/Paris"),
                &window,
                Duration::ZERO
            ),
            vec!["2027-10-31T00:00:00Z", "2027-10-31T01:00:00Z"]
        );
    }

    #[test]
    fn a_start_in_the_skipped_hour_does_not_move_every_later_run() {
        // `start` is a wall clock: 02:30 in Paris on 2027-03-28 does not exist, so
        // the first run is 03:30 CEST, and the days after are 02:30 CEST, not 03:30
        assert_eq!(
            times(
                &zoned_rule("FREQ=DAILY", "Europe/Paris", "2027-03-28T02:30:00"),
                &win("2027-03-28T00:00:00Z", "2027-03-31T00:00:00Z"),
                Duration::ZERO
            ),
            vec![
                "2027-03-28T01:30:00Z",
                "2027-03-29T00:30:00Z",
                "2027-03-30T00:30:00Z",
            ]
        );
    }

    #[test]
    fn utc_names_and_database_zones_agree_and_an_unknown_name_is_refused() {
        let day = win("2027-03-28T00:00:00Z", "2027-03-29T00:00:00Z");
        let utc = times(&zoned_cron("0 9 * * *", "UTC"), &day, Duration::ZERO);
        for zone in ["Etc/UTC", "Etc/GMT", "Africa/Abidjan"] {
            assert_eq!(
                times(&zoned_cron("0 9 * * *", zone), &day, Duration::ZERO),
                utc,
                "{zone}"
            );
        }
        for zone in ["Mars/Phobos", "", "Europe/Paris ", "Paris", "Europe/Paris/"] {
            assert_eq!(
                not_modelled(&zoned_cron("0 9 * * *", zone), &day),
                "schedule::runs (a time zone the database does not have)",
                "{zone:?}"
            );
        }
    }

    /// The names of `data/catalogs/tz/zones.txt` (zones and links).
    const ZONE_NAMES: usize = 598;

    #[test]
    fn the_catalogue_is_of_the_tzdata_the_bundled_database_is() {
        // `scripts/engine/sync_tz_zones.py` writes the version into the header;
        // a `jiff-tzdb` bump that moves the data moves the catalogue with it
        let names = include_str!("../../../../data/catalogs/tz/zones.txt");
        let header = format!("from tzdata {};", jiff_tzdb::VERSION);
        assert!(
            names.lines().take(3).any(|line| line.contains(&header)),
            "zones.txt is not of tzdata {}: run scripts/engine/sync_tz_zones.py",
            jiff_tzdb::VERSION
        );
    }

    #[test]
    fn every_zone_the_models_accept_is_in_the_bundled_database() {
        // the editor's list of zones (`data/catalogs/tz/zones.txt`) and the
        // models' `timezone_ok` are the zones a block can name
        let names = include_str!("../../../../data/catalogs/tz/zones.txt");
        let mut checked = 0;
        for name in names
            .lines()
            .map(str::trim)
            .filter(|name| !name.is_empty() && !name.starts_with('#'))
        {
            let schedule = zoned_cron("0 9 * * *", name);
            let day = win("2027-03-28T00:00:00Z", "2027-03-29T00:00:00Z");
            assert!(
                schedule.runs(&day, Duration::ZERO).is_ok(),
                "{name}: {:?}",
                schedule.runs(&day, Duration::ZERO).err()
            );
            checked += 1;
        }
        assert_eq!(
            checked, ZONE_NAMES,
            "the catalogue changed: pin the new count"
        );
    }

    #[test]
    fn an_hourly_rule_fires_at_the_minute_and_second_it_names() {
        // 15 minutes and 30 seconds past each hour: neither is zero or one
        let rule = rule_of(
            "FREQ=HOURLY;BYMINUTE=15;BYSECOND=30",
            Some("2026-12-01T00:00:00"),
        );
        assert_eq!(
            times(
                &rule,
                &win("2026-12-01T00:00:00Z", "2026-12-01T03:00:00Z"),
                Duration::ZERO
            ),
            [
                "2026-12-01T00:15:30Z",
                "2026-12-01T01:15:30Z",
                "2026-12-01T02:15:30Z"
            ]
        );
    }

    #[test]
    fn a_daily_run_in_a_zone_fourteen_hours_ahead_of_utc_is_not_lost_at_the_edges() {
        // Kiritimati is UTC+14: 00:30 on the 2nd is 10:30 on the 1st in UTC, hours
        // before the day it belongs to starts in UTC.
        let rule = zoned_rule(
            "FREQ=DAILY;BYHOUR=0;BYMINUTE=30",
            "Pacific/Kiritimati",
            "2026-11-28T00:00:00",
        );
        assert_eq!(
            times(
                &rule,
                &win("2026-12-01T00:00:00Z", "2026-12-01T12:00:00Z"),
                Duration::ZERO
            ),
            ["2026-12-01T10:30:00Z"]
        );
        // and a run just before the window's end, 13 hours ahead of its local day
        assert_eq!(
            times(
                &rule,
                &win("2026-12-01T10:30:00Z", "2026-12-01T10:30:01Z"),
                Duration::ZERO
            ),
            ["2026-12-01T10:30:00Z"]
        );
        assert!(
            times(
                &rule,
                &win("2026-12-01T10:30:01Z", "2026-12-02T10:30:00Z"),
                Duration::ZERO
            )
            .is_empty()
        );
    }

    #[test]
    fn the_cap_counts_distinct_instants_and_stops_above_it() {
        // at the cap, or under it, nothing is checked or changed
        let mut fires = vec![3, 1, 2];
        assert!(capped(&mut fires, 3).is_ok());
        assert_eq!(fires, [3, 1, 2]);
        // above it by repeats alone, the distinct instants are exactly the cap: ok
        let mut fires = vec![2, 1, 2, 1];
        assert!(capped(&mut fires, 2).is_ok());
        assert_eq!(fires, [1, 2]);
        // above it with one distinct instant too many: refused
        let mut fires = vec![2, 1, 3, 1];
        assert_eq!(capped(&mut fires, 2), Err(TOO_MANY));
        let mut fires = vec![1, 2, 3];
        assert_eq!(capped(&mut fires, 2), Err(TOO_MANY));
    }
}
