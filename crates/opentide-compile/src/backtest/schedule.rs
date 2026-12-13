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

/// How often a rule runs and what each run reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Schedule {
    /// Runs every `every`, each reading `lookback` back from `t - delay`.
    /// Run times are `t_k = epoch + k * every`.
    Interval {
        /// The period between runs.
        every: Duration,
        /// How far back a run reads.
        lookback: Duration,
        /// How long before the run the read ends.
        delay: Duration,
        /// The clock the read is on.
        clock: Clock,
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
    /// The runs whose time falls in `window`.
    ///
    /// Not modelled yet: issue 04 fills it (an interval's `t_k`, a cron
    /// expression's fire times, no runs for a streaming rule).
    pub fn runs(&self, window: &Window) -> Result<Runs, NotModelled> {
        let _ = window;
        Err(NotModelled::new("schedule::runs"))
    }

    /// The period between runs; `None` for a cron or streaming schedule.
    pub fn every(&self) -> Option<Duration> {
        match self {
            Self::Interval { every, .. } => Some(*every),
            Self::Cron { .. } | Self::Streaming { .. } => None,
        }
    }

    /// How far back a run reads; zero for a streaming schedule.
    pub fn lookback(&self) -> Duration {
        match self {
            Self::Interval { lookback, .. } | Self::Cron { lookback, .. } => *lookback,
            Self::Streaming { .. } => Duration::ZERO,
        }
    }

    /// How long before a run its read ends (after an event, for a streaming
    /// schedule).
    pub fn delay(&self) -> Duration {
        match self {
            Self::Interval { delay, .. }
            | Self::Cron { delay, .. }
            | Self::Streaming { delay, .. } => *delay,
        }
    }

    /// The clock the read is on.
    pub fn clock(&self) -> Clock {
        match self {
            Self::Interval { clock, .. }
            | Self::Cron { clock, .. }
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

/// The `schedule` of a result: `{"every", "lookback", "delay", "runs"}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

serialize_as_json!(ScheduleSummary);

/// A duration as `backtest.toml` writes one: the largest of `d`, `h` and `m`
/// that holds it exactly (`"1d"`, `"2h"`, `"5m"`), and whole seconds (`"90s"`,
/// `"0s"`) when none does. Fractions of a second are dropped.
pub fn duration_text(duration: Duration) -> String {
    let seconds = duration.as_secs();
    if seconds > 0 && seconds.is_multiple_of(86_400) {
        format!("{}d", seconds / 86_400)
    } else if seconds > 0 && seconds.is_multiple_of(3_600) {
        format!("{}h", seconds / 3_600)
    } else if seconds > 0 && seconds.is_multiple_of(60) {
        format!("{}m", seconds / 60)
    } else {
        format!("{seconds}s")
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
        Schedule::Interval {
            every: HOUR,
            lookback: 2 * HOUR,
            delay: 5 * MINUTE,
            clock: Clock::Event,
        }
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
        for schedule in [interval(), cron(), streaming()] {
            assert_eq!(
                schedule.runs(&window).unwrap_err(),
                NotModelled::new("schedule::runs")
            );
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
        assert_eq!(
            serde_json::to_string(&interval().summary(336)).unwrap(),
            r#"{"every":"1h","lookback":"2h","delay":"5m","runs":336}"#
        );
    }

    #[test]
    fn a_streaming_summary_has_no_period() {
        assert_eq!(
            streaming().summary(0).to_json().to_compact(),
            r#"{"every":null,"lookback":"0s","delay":"30m","runs":0}"#
        );
    }

    #[test]
    fn durations_print_in_the_largest_exact_unit() {
        let text = |seconds| duration_text(Duration::from_secs(seconds));
        assert_eq!(text(0), "0s");
        assert_eq!(text(1), "1s");
        assert_eq!(text(59), "59s");
        assert_eq!(text(60), "1m");
        assert_eq!(text(90), "90s");
        assert_eq!(text(300), "5m");
        assert_eq!(text(3_599), "3599s");
        assert_eq!(text(3_600), "1h");
        assert_eq!(text(5_400), "90m");
        assert_eq!(text(7_200), "2h");
        assert_eq!(text(86_399), "86399s");
        assert_eq!(text(86_400), "1d");
        assert_eq!(text(90_000), "25h");
        assert_eq!(text(14 * 86_400), "14d");
        assert_eq!(duration_text(Duration::from_millis(1_500)), "1s");
    }
}
