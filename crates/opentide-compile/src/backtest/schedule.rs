//! When a rule runs (`specs/backtest.md`, Schedules and runs): every block
//! reduces, offline and without a tenant, to a [`Schedule`].

use std::time::Duration;

use jiff::Timestamp;

use super::NotModelled;
use super::window::{Window, back};
use crate::json::{Json, Object};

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
        /// The first instant it may fire at (`schedule.start`).
        start: Option<Timestamp>,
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

impl Run {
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
        }
    }

    /// The runs whose time falls in `window`, with run times moved by `anchor`:
    /// a real rule's runs are anchored to when it was enabled, not to the
    /// epoch, and `--phases N` replays at N evenly spaced anchors
    /// (`specs/backtest.md`, Phase). An anchor of zero is the epoch's.
    ///
    /// Not modelled yet: issue 04 fills it (an interval's `t_k`, a cron
    /// expression's or recurrence's fire times, no runs for a streaming rule).
    pub fn runs(&self, window: &Window, anchor: Duration) -> Result<Runs, NotModelled> {
        let _ = (window, anchor);
        Err(NotModelled::new("schedule::runs"))
    }

    /// The period between runs; `None` for every schedule but an interval.
    pub fn every(&self) -> Option<Duration> {
        match self {
            Self::Interval { every, .. } => Some(*every),
            Self::Cron { .. } | Self::Recurrence { .. } | Self::Streaming { .. } => None,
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
            start: Some(ts("2026-12-01T00:00:00Z")),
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
    fn the_runs_are_not_modelled_yet() {
        let window = Window::ending_before(ts("2026-12-04T01:00:00Z"), 1);
        for schedule in [interval(), cron(), recurrence(), streaming()] {
            for anchor in [Duration::ZERO, 7 * MINUTE] {
                assert_eq!(
                    schedule.runs(&window, anchor).unwrap_err(),
                    NotModelled::new("schedule::runs")
                );
            }
        }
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
}
