//! The result of a backtest (`specs/backtest.md`, Results): the statuses, the
//! lower-bound reasons, the notes, the plan kinds with their exact `--json`
//! spellings, a [`Measurement`] (a result before grading) and the
//! [`BacktestResult`] (the document of the spec's Output).

use jiff::civil::Date;
use opentide_schema::configuration::backtest::Level;
use opentide_schema::platforms::{Fidelity, PlatformId};

use super::budget_types::{ResolvedBudget, number, uint};
use super::observation::{Daily, Peak};
use super::schedule::ScheduleSummary;
use super::window::Window;
use crate::json::{Json, Object};

string_enum! {
    /// A result's status: exactly one, the first that applies from the top
    /// (declaration order is that order).
    pub enum Status {
        /// Nothing to measure: the compiled rule is unchanged, or the change
        /// retires it.
        Skipped => "skipped",
        /// The tenant could not be queried.
        Unreachable => "unreachable",
        /// No backtest for the platform or the rule's type.
        Unsupported => "unsupported",
        /// The platform would have disabled the rule: a guardrail was crossed.
        WouldDeactivate => "would_deactivate",
        /// An exception applies and the result is within it.
        Excepted => "excepted",
        /// Over budget, already over on the base, and no worse.
        Grandfathered => "grandfathered",
        /// A budget key is breached.
        Over => "over",
        /// A lower bound within budget, or an effective window under 3 days.
        Incomplete => "incomplete",
        /// The rule's source had no events in the window.
        NoData => "no_data",
        /// Within budget.
        Within => "within",
    }
}

string_enum! {
    /// Why a count may be too low (`lower_bound`).
    pub enum LowerBound {
        /// A row or detection cap was hit.
        Truncated => "truncated",
        /// A native preview stopped early.
        Aborted => "aborted",
        /// The platform answered with a partial result.
        Partial => "partial",
        /// `[backtest] timeout` passed before the result finished.
        TimedOut => "timed_out",
        /// The tenant's query quota was spent.
        QuotaExhausted => "quota_exhausted",
    }
}

string_enum! {
    /// What else a reader should know. None of them makes the count a lower
    /// bound.
    pub enum Note {
        /// The effective window is shorter than `window`.
        Clipped => "clipped",
        /// The platform's retention was asked for and could not be read, so the
        /// window is not clipped.
        RetentionUnknown => "retention_unknown",
        /// Runs were sampled under the cost bound.
        Sampled => "sampled",
        /// A streaming rule approximated by a search and client-side grouping.
        Streaming => "streaming",
        /// The read span is longer than the platform's retention.
        RetentionLimit => "retention_limit",
        /// A folded replay disagreed with its self-check.
        SelfCheckMismatch => "self_check_mismatch",
        /// Time functions could not be rebased.
        TimeRelativeQuery => "time_relative_query",
        /// A chunked native backtest lost suppression state at the chunk
        /// boundaries.
        StateReset => "state_reset",
        /// The change adds an exception that would cover this result.
        ExceptionPending => "exception_pending",
        /// The rule's exception has expired and no longer applies.
        ExceptionExpired => "exception_expired",
        /// The change touches `.opentide/configurations/`, which was read from
        /// the base.
        ConfigChanged => "config_changed",
        /// A job the backtest created (`native_jobs`) could not be confirmed
        /// gone; its name is on stderr, never in the report (backtest 1.4).
        JobMayRemain => "job_may_remain",
    }
}

string_enum! {
    /// How the count was obtained (`plan`).
    pub enum PlanKind {
        /// The vendor's engine replayed the rule.
        Native => "native",
        /// One query over the whole span, the simulator assigning rows to runs.
        Folded => "folded",
        /// One query per run.
        RunByRun => "per_run",
        /// One search, the platform's grouping applied client-side.
        Estimate => "estimate",
    }
}

string_enum! {
    /// Why a result is `skipped` (`reason`).
    pub enum SkipReason {
        /// The compiled rule is byte-identical on the base and the head.
        Unchanged => "unchanged",
        /// The change retires the rule.
        Retired => "retired",
        /// All the rule's output is what a budget does not count (Graylog
        /// `alert: false`, an Elastic `building_block` rule, a Google SecOps
        /// rule with alerting off, an Exabeam rule whose outcome is none or
        /// that is in test mode): nothing is sent, nothing is gated.
        NotCounted => "not_counted",
    }
}

string_enum! {
    /// A budget key a result breached (`breaches`).
    pub enum Breach {
        /// The mean over the effective window.
        DailyMean => "daily_mean",
        /// The busiest day.
        DailyPeak => "daily_peak",
        /// The rise over the base.
        MaxIncrease => "max_increase",
    }
}

/// A closed interval of a sampled estimate.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Range {
    /// The lower end.
    pub low: f64,
    /// The upper end, which the budget is checked on.
    pub high: f64,
}

/// The 90% intervals of a sampled result (`interval`).
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SampleInterval {
    /// The interval of `daily_mean`.
    pub daily_mean: Range,
    /// The interval of `daily_peak`.
    pub daily_peak: Range,
}

impl SampleInterval {
    /// `{"daily_mean": {"low", "high"}, "daily_peak": {"low", "high"}}`.
    pub fn to_json(&self) -> Json {
        let range = |range: Range| {
            let mut object = Object::new();
            object.insert("low".into(), number(range.low));
            object.insert("high".into(), number(range.high));
            Json::Object(object)
        };
        let mut object = Object::new();
        object.insert("daily_mean".into(), range(self.daily_mean));
        object.insert("daily_peak".into(), range(self.daily_peak));
        Json::Object(object)
    }
}

/// The rule a result is about (`rule`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleRef {
    /// The UUID.
    pub uuid: String,
    /// The name.
    pub name: String,
    /// The file, relative to the workspace.
    pub path: String,
}

/// The exception that applies or is noted (`exception`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExceptionRef {
    /// Its name.
    pub name: String,
    /// Who answers for it.
    pub owner: String,
    /// The last day it applies.
    pub expires: Date,
}

/// The base version's measurement a result compares with (`base`).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Base {
    /// The base's mean alerts a day.
    pub daily_mean: f64,
    /// The base's busiest day.
    pub daily_peak: Peak,
}

/// A result before grading: what was counted and how.
///
/// `Serialize` and `Deserialize` are the lossless form the on-disk cache keeps;
/// a report prints [`BacktestResult::to_json`].
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Measurement {
    /// The alerts over the effective window.
    pub alerts: u64,
    /// Alerts per UTC day of the effective window.
    pub daily: Daily,
    /// Events in the rule's source over the window; `None` when not counted.
    pub source_events: Option<u64>,
    /// Why the count may be too low; empty when it is exact.
    pub lower_bound: Vec<LowerBound>,
    /// Whether a cut read is no bound for this rule: its trigger is `<`, `<=`,
    /// `==` or `!=`, so fewer rows can add an alert as well as drop one. With
    /// a [`Measurement::lower_bound`] reason the count is then no bound at all
    /// ([`Measurement::is_lower_bound`] is `false`, [`Measurement::is_cut`] is
    /// `true`).
    #[serde(default)]
    pub non_monotone: bool,
    /// What else a reader should know.
    pub notes: Vec<Note>,
    /// The 90% intervals of a sampled result.
    pub interval: Option<SampleInterval>,
    /// How many queries were sent.
    pub queries_sent: u32,
    /// How the count was obtained; `None` for `skipped`, `unreachable` and
    /// `unsupported`.
    pub fidelity: Option<Fidelity>,
    /// The plan that measured it.
    pub plan: Option<PlanKind>,
    /// The effective window.
    pub window: Window,
    /// The schedule, summarised.
    pub schedule_summary: Option<ScheduleSummary>,
    /// Whether the platform would have disabled the rule (a verified
    /// guardrail was crossed). Not printed: it decides the status.
    pub would_deactivate: bool,
    /// The busiest day over every anchor of a `--phases N` replay, when it is
    /// not the busiest day of [`Measurement::daily`] (which is the anchor with
    /// the highest mean): the spec gates on the highest `daily_peak` over the
    /// anchors. `None` for a single anchor.
    #[serde(default)]
    pub phase_peak: Option<Peak>,
    /// The longest that one run of the rule's query took, as the platform
    /// reports it: `None` when it did not say, or when no query of the
    /// measurement stands for one run. Not printed, and not kept: a cached
    /// measurement ran nothing.
    #[serde(skip)]
    pub slowest_run: Option<std::time::Duration>,
    /// The noisiest grouping keys, the most alerts first, when the run asked
    /// for them (`--samples N`) and the measurement could tell: never an empty
    /// list standing for "no values" (a native or sampled measurement has no
    /// keys, and an alert model with no group column has none). The cache
    /// keeps them with `samples_asked`.
    #[serde(default)]
    pub samples: Vec<Sample>,
    /// How many keys the run that took this measurement asked for: `0` when
    /// it asked for none. A cached measurement answers a request for at most
    /// this many, or for any number when it held fewer keys than that (the
    /// list was complete); a request for more is otherwise a miss, never an
    /// empty list.
    #[serde(default)]
    pub samples_asked: u32,
    /// Whether the alert model groups its alerts by a column: without one a
    /// measurement has no keys to give, and a grouped one that raised no alert
    /// has an empty list for it.
    #[serde(default)]
    pub grouped: bool,
}

impl Measurement {
    /// A measurement of nothing over `window`: no alerts, no day, no query.
    pub fn empty(window: Window) -> Self {
        Self {
            alerts: 0,
            daily: Daily::default(),
            source_events: None,
            lower_bound: Vec::new(),
            non_monotone: false,
            notes: Vec::new(),
            interval: None,
            queries_sent: 0,
            fidelity: None,
            plan: None,
            window,
            schedule_summary: None,
            would_deactivate: false,
            phase_peak: None,
            slowest_run: None,
            samples: Vec::new(),
            samples_asked: 0,
            grouped: false,
        }
    }

    /// Mean alerts a day: the alerts over the days measured; 0 when none was.
    pub fn daily_mean(&self) -> f64 {
        let days = self.daily.len();
        if days == 0 {
            return 0.0;
        }
        #[expect(
            clippy::cast_precision_loss,
            reason = "alert and day counts are far below 2^52"
        )]
        let mean = self.alerts as f64 / days as f64;
        mean
    }

    /// The busiest UTC day, the earliest when several tie; `None` when no day
    /// was measured. Derived from [`Measurement::daily`] and the window's first
    /// day, so it cannot disagree with them, unless a `--phases N` replay found
    /// a busier day at another anchor ([`Measurement::phase_peak`]).
    pub fn peak(&self) -> Option<Peak> {
        if let Some(peak) = self.phase_peak {
            return Some(peak);
        }
        self.daily_peak_of_this_anchor()
    }

    /// The busiest day of [`Measurement::daily`] alone.
    pub fn daily_peak_of_this_anchor(&self) -> Option<Peak> {
        let (index, alerts) = self
            .daily
            .as_slice()
            .iter()
            .copied()
            .enumerate()
            .rev()
            .max_by_key(|(_, alerts)| *alerts)?;
        let first = jiff::tz::Offset::UTC.to_datetime(self.window.from).date();
        let days = i32::try_from(index).ok()?;
        Some(Peak {
            date: first.checked_add(jiff::Span::new().days(days)).ok()?,
            alerts,
        })
    }

    /// Whether the count is a lower bound: a read was cut short and the rule's
    /// trigger can only be met by more rows, so more data can only add alerts.
    pub fn is_lower_bound(&self) -> bool {
        self.is_cut() && !self.non_monotone
    }

    /// Whether a read was cut short (any lower-bound reason). Under a `<`,
    /// `<=`, `==` or `!=` trigger the count is then no bound at all
    /// ([`Measurement::non_monotone`]).
    pub fn is_cut(&self) -> bool {
        !self.lower_bound.is_empty()
    }

    /// Whether the count is a cut read of a rule whose trigger a cut can
    /// also satisfy: neither a figure nor a bound, so nothing is checked
    /// against it.
    pub fn is_no_bound(&self) -> bool {
        self.is_cut() && self.non_monotone
    }
}

/// One rule on one tenant: a [`Measurement`], graded against its budget. The
/// document of the spec's Output, `data.results[]`.
#[derive(Debug, Clone, PartialEq)]
pub struct BacktestResult {
    /// The rule.
    pub rule: RuleRef,
    /// The platform.
    pub platform: PlatformId,
    /// The tenant.
    pub tenant: String,
    /// What was measured.
    pub measurement: Measurement,
    /// Its status.
    pub status: Status,
    /// Its level.
    pub level: Level,
    /// Why it is `skipped`.
    pub reason: Option<SkipReason>,
    /// The base version's mean and busiest day, when it was measured.
    pub base: Option<Base>,
    /// The budget it was held to.
    pub budget: ResolvedBudget,
    /// The limits it breached.
    pub breaches: Vec<Breach>,
    /// The exception that applies or is noted.
    pub exception: Option<ExceptionRef>,
    /// The noisiest grouping keys of `--samples N`: in the JSON and the table
    /// only, never in Markdown or SARIF. Empty unless asked for. The JSON key
    /// (`samples`) is provisional until the spec names it.
    pub samples: Vec<Sample>,
    /// Why the tenant was `unreachable`, and the variables to set: a sentence,
    /// never a secret. The JSON key (`cause`) is provisional until the spec
    /// names it.
    pub cause: Option<String>,
    /// What each exclusion removed, when the run asked (`--exclusions`): each
    /// `unknown` for a rule that was not measured, and empty for one no
    /// exclusion applies to. `None` for a retired or unchanged rule.
    pub exclusions: Option<Vec<super::exclusions::Effect>>,
}

impl Base {
    /// `{"daily_mean", "daily_peak"}`, the mean to one decimal.
    pub fn to_json(&self) -> Json {
        let mut object = Object::new();
        object.insert("daily_mean".into(), number(one_decimal(self.daily_mean)));
        object.insert("daily_peak".into(), self.daily_peak.to_json());
        Json::Object(object)
    }
}

impl ExceptionRef {
    /// `{"name", "owner", "expires"}`.
    pub fn to_json(&self) -> Json {
        let mut object = Object::new();
        object.insert("name".into(), Json::Str(self.name.clone()));
        object.insert("owner".into(), Json::Str(self.owner.clone()));
        object.insert("expires".into(), Json::Str(self.expires.to_string()));
        Json::Object(object)
    }
}

impl Sample {
    /// `{"key", "alerts"}`.
    pub fn to_json(&self) -> Json {
        let mut object = Object::new();
        object.insert(
            "key".into(),
            Json::Array(self.key.iter().cloned().map(Json::Str).collect()),
        );
        object.insert("alerts".into(), uint(self.alerts));
        Json::Object(object)
    }
}

/// One grouping key of `--samples`, and the alerts it raised.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Sample {
    /// The key: the values of [`AlertModel::columns`](super::AlertModel::columns).
    pub key: Vec<String>,
    /// The alerts it raised over the window.
    pub alerts: u64,
}

/// `value` rounded to one decimal, as the spec's sample prints a mean (`41.2`).
fn one_decimal(value: f64) -> f64 {
    (value * 10.0).round() / 10.0
}

fn names<T: Copy>(values: &[T], name: fn(T) -> &'static str) -> Json {
    Json::Array(
        values
            .iter()
            .map(|value| Json::Str(name(*value).into()))
            .collect(),
    )
}

impl BacktestResult {
    /// The document of the spec's Output, in its key order: `rule`,
    /// `platform`, `tenant`, `status`, `level`, `reason`, `fidelity`, `plan`,
    /// `window`, `schedule`, `alerts`, `daily_mean`, `daily_peak`, `daily`,
    /// `interval`, `source_events`, `lower_bound`, `notes`, `queries_sent`,
    /// `base`, `budget`, `breaches`, `exception`, then `samples`, `cause`
    /// and `exclusions` when set.
    ///
    /// `daily_mean` is rounded to one decimal, as the sample prints it. Counts,
    /// never rows: nothing here is data from the tenant.
    pub fn to_json(&self) -> Json {
        let measured = &self.measurement;
        let mut rule = Object::new();
        rule.insert("uuid".into(), Json::Str(self.rule.uuid.clone()));
        rule.insert("name".into(), Json::Str(self.rule.name.clone()));
        rule.insert("path".into(), Json::Str(self.rule.path.clone()));

        let mut object = Object::new();
        object.insert("rule".into(), Json::Object(rule));
        object.insert("platform".into(), Json::Str(self.platform.as_str().into()));
        object.insert("tenant".into(), Json::Str(self.tenant.clone()));
        object.insert("status".into(), Json::Str(self.status.name().into()));
        object.insert("level".into(), Json::Str(self.level.name().into()));
        object.insert(
            "reason".into(),
            self.reason
                .map_or(Json::Null, |reason| Json::Str(reason.name().into())),
        );
        object.insert(
            "fidelity".into(),
            measured
                .fidelity
                .map_or(Json::Null, |fidelity| Json::Str(fidelity.name().into())),
        );
        object.insert(
            "plan".into(),
            measured
                .plan
                .map_or(Json::Null, |plan| Json::Str(plan.name().into())),
        );
        object.insert("window".into(), measured.window.to_json());
        object.insert(
            "schedule".into(),
            measured
                .schedule_summary
                .as_ref()
                .map_or(Json::Null, ScheduleSummary::to_json),
        );
        object.insert("alerts".into(), uint(measured.alerts));
        object.insert(
            "daily_mean".into(),
            number(one_decimal(measured.daily_mean())),
        );
        object.insert(
            "daily_peak".into(),
            measured.peak().as_ref().map_or(Json::Null, Peak::to_json),
        );
        object.insert(
            "daily".into(),
            Json::Array(
                measured
                    .daily
                    .as_slice()
                    .iter()
                    .map(|day| Json::Int(i64::from(*day)))
                    .collect(),
            ),
        );
        object.insert(
            "interval".into(),
            measured
                .interval
                .as_ref()
                .map_or(Json::Null, SampleInterval::to_json),
        );
        object.insert(
            "source_events".into(),
            measured.source_events.map_or(Json::Null, uint),
        );
        object.insert(
            "lower_bound".into(),
            names(&measured.lower_bound, LowerBound::name),
        );
        object.insert("notes".into(), names(&measured.notes, Note::name));
        object.insert(
            "queries_sent".into(),
            Json::Int(i64::from(measured.queries_sent)),
        );
        object.insert(
            "base".into(),
            self.base.as_ref().map_or(Json::Null, Base::to_json),
        );
        object.insert("budget".into(), self.budget.to_json());
        object.insert("breaches".into(), names(&self.breaches, Breach::name));
        object.insert(
            "exception".into(),
            self.exception
                .as_ref()
                .map_or(Json::Null, ExceptionRef::to_json),
        );
        self.insert_extras(&mut object);
        Json::Object(object)
    }

    /// The keys not in the spec's sample: present only when asked for or known.
    fn insert_extras(&self, object: &mut Object) {
        if !self.samples.is_empty() {
            object.insert(
                "samples".into(),
                Json::Array(self.samples.iter().map(Sample::to_json).collect()),
            );
        }
        if let Some(cause) = &self.cause {
            object.insert("cause".into(), Json::Str(cause.clone()));
        }
        if let Some(exclusions) = &self.exclusions {
            object.insert(
                "exclusions".into(),
                Json::Array(
                    exclusions
                        .iter()
                        .map(super::exclusions::Effect::to_json)
                        .collect(),
                ),
            );
        }
    }
}

serialize_as_json!(BacktestResult);

#[cfg(test)]
mod tests {
    use super::super::budget_types::{Key, Source};
    use super::*;
    use std::time::Duration;

    fn names_of<T: Copy>(all: &[T], name: fn(T) -> &'static str) -> Vec<&'static str> {
        all.iter().map(|value| name(*value)).collect()
    }

    #[test]
    fn the_statuses_are_in_the_order_the_first_that_applies_is_taken() {
        assert_eq!(
            names_of(Status::ALL, Status::name),
            [
                "skipped",
                "unreachable",
                "unsupported",
                "would_deactivate",
                "excepted",
                "grandfathered",
                "over",
                "incomplete",
                "no_data",
                "within"
            ]
        );
        assert!(Status::Skipped < Status::Within);
        assert!(Status::WouldDeactivate < Status::Over);
    }

    #[test]
    fn the_lower_bound_reasons_have_the_specs_names() {
        assert_eq!(
            names_of(LowerBound::ALL, LowerBound::name),
            [
                "truncated",
                "aborted",
                "partial",
                "timed_out",
                "quota_exhausted"
            ]
        );
    }

    #[test]
    fn the_notes_have_the_specs_names() {
        assert_eq!(
            names_of(Note::ALL, Note::name),
            [
                "clipped",
                "retention_unknown",
                "sampled",
                "streaming",
                "retention_limit",
                "self_check_mismatch",
                "time_relative_query",
                "state_reset",
                "exception_pending",
                "exception_expired",
                "config_changed",
                "job_may_remain"
            ]
        );
    }

    #[test]
    fn the_plan_kinds_have_the_specs_spellings() {
        assert_eq!(
            names_of(PlanKind::ALL, PlanKind::name),
            ["native", "folded", "per_run", "estimate"]
        );
    }

    #[test]
    fn skip_reasons_and_breaches_have_the_specs_names() {
        assert_eq!(
            names_of(SkipReason::ALL, SkipReason::name),
            ["unchanged", "retired", "not_counted"]
        );
        assert_eq!(
            names_of(Breach::ALL, Breach::name),
            ["daily_mean", "daily_peak", "max_increase"]
        );
    }

    #[test]
    fn every_name_parses_back_and_no_other_text_does() {
        for status in Status::ALL {
            assert_eq!(Status::parse(status.name()), Some(*status));
        }
        for bound in LowerBound::ALL {
            assert_eq!(LowerBound::parse(bound.name()), Some(*bound));
        }
        for note in Note::ALL {
            assert_eq!(Note::parse(note.name()), Some(*note));
        }
        for plan in PlanKind::ALL {
            assert_eq!(PlanKind::parse(plan.name()), Some(*plan));
        }
        assert_eq!(PlanKind::parse("run_by_run"), None);
        assert_eq!(Status::parse("Over"), None);
        assert_eq!(Status::parse("exited"), None);
        assert_eq!(LowerBound::parse("timeout"), None);
        assert_eq!(Note::parse("sampled "), None);
        assert_eq!(Breach::parse("daily-mean"), None);
        assert_eq!(SkipReason::parse(""), None);
    }

    #[test]
    fn a_name_prints_as_a_json_string() {
        assert_eq!(
            serde_json::to_string(&Status::WouldDeactivate).unwrap(),
            "\"would_deactivate\""
        );
        assert_eq!(
            serde_json::to_string(&PlanKind::RunByRun).unwrap(),
            "\"per_run\""
        );
        assert_eq!(Note::SelfCheckMismatch.to_string(), "self_check_mismatch");
    }

    fn window() -> Window {
        Window::new(
            "2026-11-20T00:00:00Z".parse().unwrap(),
            "2026-12-04T00:00:00Z".parse().unwrap(),
        )
        .unwrap()
    }

    /// The sample of `specs/backtest.md`, Output.
    fn sample() -> BacktestResult {
        let daily = Daily::new(vec![38, 41, 29, 44, 40, 39, 97, 42, 35, 37, 31, 36, 33, 35]);
        let measurement = Measurement {
            alerts: daily.total(),
            daily,
            source_events: Some(1_840_233),
            queries_sent: 2,
            fidelity: Some(Fidelity::Replayed),
            plan: Some(PlanKind::Folded),
            schedule_summary: Some(ScheduleSummary {
                every: Some(Duration::from_hours(1)),
                lookback: Duration::from_hours(2),
                delay: Duration::from_mins(5),
                runs: 336,
            }),
            ..Measurement::empty(window())
        };
        let budget = ResolvedBudget {
            breach: Level::Error,
            unmeasured: Level::Error,
            estimated_breach: Level::Error,
            from: ResolvedBudget::bundled().from,
            ..ResolvedBudget::bundled()
        };
        BacktestResult {
            rule: RuleRef {
                uuid: "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40".into(),
                name: "Rare parent of rundll32".into(),
                path: "rules/rundll32_rare_parent.yaml".into(),
            },
            platform: PlatformId::Sentinel,
            tenant: "sentinel-prod".into(),
            measurement,
            status: Status::Over,
            level: Level::Error,
            reason: None,
            base: Some(Base {
                daily_mean: 3.2,
                daily_peak: Peak {
                    date: jiff::civil::date(2026, 11, 26),
                    alerts: 9,
                },
            }),
            budget,
            breaches: vec![Breach::DailyMean, Breach::DailyPeak],
            exception: None,
            samples: Vec::new(),
            cause: None,
            exclusions: None,
        }
    }

    const SAMPLE: &str = r#"{
      "rule": {"uuid": "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40", "name": "Rare parent of rundll32", "path": "rules/rundll32_rare_parent.yaml"},
      "platform": "sentinel",
      "tenant": "sentinel-prod",
      "status": "over",
      "level": "error",
      "reason": null,
      "fidelity": "replayed",
      "plan": "folded",
      "window": {"from": "2026-11-20T00:00:00Z", "to": "2026-12-04T00:00:00Z", "days": 14},
      "schedule": {"every": "1h", "lookback": "2h", "delay": "5m", "runs": 336},
      "alerts": 577,
      "daily_mean": 41.2,
      "daily_peak": {"date": "2026-11-26", "alerts": 97},
      "daily": [38, 41, 29, 44, 40, 39, 97, 42, 35, 37, 31, 36, 33, 35],
      "interval": null,
      "source_events": 1840233,
      "lower_bound": [],
      "notes": [],
      "queries_sent": 2,
      "base": {"daily_mean": 3.2, "daily_peak": {"date": "2026-11-26", "alerts": 9}},
      "budget": {
        "daily_mean": 5, "daily_peak": 25, "max_increase": null, "breach": "error",
        "unmeasured": "error", "estimated_breach": "error", "grandfather": true,
        "from": {"daily_mean": "[budget]", "daily_peak": "[budget]", "max_increase": "[budget]",
                 "breach": "[budget]", "unmeasured": "as breach", "estimated_breach": "as breach",
                 "grandfather": "[budget]"}
      },
      "breaches": ["daily_mean", "daily_peak"],
      "exception": null
    }"#;

    /// Key order is part of the contract: the golden string is compared
    /// compactly, where `Json`'s `==` would ignore the order.
    #[test]
    fn the_result_prints_the_specs_sample_key_for_key_in_order() {
        let golden = Json::parse(SAMPLE).unwrap().to_compact();
        assert_eq!(sample().to_json().to_compact(), golden);
        assert_eq!(serde_json::to_string(&sample()).unwrap(), golden);
    }

    #[test]
    fn a_skipped_result_prints_its_reason_and_null_for_what_it_did_not_measure() {
        let mut result = sample();
        result.status = Status::Skipped;
        result.level = Level::Off;
        result.reason = Some(SkipReason::Unchanged);
        result.measurement = Measurement::empty(window());
        result.base = None;
        result.breaches = Vec::new();
        let json = result.to_json();
        assert_eq!(json.get("reason"), Some(&Json::Str("unchanged".into())));
        for key in [
            "fidelity",
            "plan",
            "schedule",
            "daily_peak",
            "interval",
            "source_events",
            "base",
            "exception",
        ] {
            assert_eq!(json.get(key), Some(&Json::Null), "{key}");
        }
        assert_eq!(json.get("alerts"), Some(&Json::Int(0)));
        assert_eq!(json.get("daily_mean"), Some(&Json::Int(0)));
        assert_eq!(json.get("daily"), Some(&Json::Array(Vec::new())));
        assert_eq!(json.get("breaches"), Some(&Json::Array(Vec::new())));
    }

    #[test]
    fn lower_bounds_notes_the_interval_and_the_exception_print_when_set() {
        let mut result = sample();
        result.measurement.lower_bound = vec![LowerBound::Truncated, LowerBound::TimedOut];
        result.measurement.notes = vec![Note::Sampled, Note::ExceptionPending];
        result.measurement.interval = Some(SampleInterval {
            daily_mean: Range {
                low: 3.5,
                high: 6.0,
            },
            daily_peak: Range {
                low: 10.0,
                high: 31.0,
            },
        });
        result.exception = Some(ExceptionRef {
            name: "DET-1432".into(),
            owner: "soc-detection".into(),
            expires: jiff::civil::date(2027, 1, 15),
        });
        let json = result.to_json();
        assert_eq!(
            json.get("lower_bound").unwrap().to_compact(),
            r#"["truncated","timed_out"]"#
        );
        assert_eq!(
            json.get("notes").unwrap().to_compact(),
            r#"["sampled","exception_pending"]"#
        );
        assert_eq!(
            json.get("interval").unwrap().to_compact(),
            r#"{"daily_mean":{"low":3.5,"high":6},"daily_peak":{"low":10,"high":31}}"#
        );
        assert_eq!(
            json.get("exception").unwrap().to_compact(),
            r#"{"name":"DET-1432","owner":"soc-detection","expires":"2027-01-15"}"#
        );
    }

    #[test]
    fn a_mean_prints_rounded_to_one_decimal() {
        let mut result = sample();
        result.measurement.alerts = 10;
        result.measurement.daily = Daily::new(vec![0; 3]);
        // 10 / 3 = 3.33...: one decimal.
        assert_eq!(result.to_json().get("daily_mean"), Some(&Json::Float(3.3)));
        result.measurement.alerts = 11;
        // 11 / 3 = 3.66...: rounds up.
        assert_eq!(result.to_json().get("daily_mean"), Some(&Json::Float(3.7)));
        result.base = Some(Base {
            daily_mean: 3.25,
            daily_peak: Peak {
                date: jiff::civil::date(2026, 11, 26),
                alerts: 9,
            },
        });
        assert_eq!(
            result.to_json().get("base").unwrap().get("daily_mean"),
            Some(&Json::Float(3.3))
        );
    }

    #[test]
    fn an_empty_measurement_has_nothing() {
        let empty = Measurement::empty(window());
        assert_eq!(empty.alerts, 0);
        assert!(empty.daily.is_empty());
        assert_eq!(empty.peak(), None);
        assert_eq!(empty.source_events, None);
        assert!(empty.lower_bound.is_empty());
        assert!(empty.notes.is_empty());
        assert_eq!(empty.interval, None);
        assert_eq!(empty.queries_sent, 0);
        assert_eq!((empty.fidelity, empty.plan), (None, None));
        assert_eq!(empty.window, window());
        assert_eq!(empty.schedule_summary, None);
        assert!(!empty.would_deactivate);
    }

    #[test]
    fn the_mean_is_alerts_over_days_and_zero_with_no_day() {
        let mut measurement = Measurement::empty(window());
        assert_eq!(measurement.daily_mean(), 0.0);
        measurement.alerts = 577;
        assert_eq!(measurement.daily_mean(), 0.0, "no day measured");
        measurement.daily = Daily::new(vec![0; 14]);
        assert!((measurement.daily_mean() - 577.0 / 14.0).abs() < 1e-12);
        measurement.daily = Daily::new(vec![0; 2]);
        measurement.alerts = 3;
        assert_eq!(measurement.daily_mean(), 1.5);
    }

    #[test]
    fn a_count_is_a_lower_bound_when_a_reason_is_listed() {
        let mut measurement = Measurement::empty(window());
        assert!(!measurement.is_lower_bound());
        measurement.lower_bound.push(LowerBound::Partial);
        assert!(measurement.is_lower_bound());
        assert!(measurement.is_cut());
        assert!(!measurement.is_no_bound());
    }

    #[test]
    fn a_cut_read_of_a_non_monotone_rule_is_cut_but_neither_a_bound_nor_exact() {
        let mut measurement = Measurement::empty(window());
        measurement.non_monotone = true;
        assert!(!measurement.is_cut() && !measurement.is_lower_bound());
        assert!(!measurement.is_no_bound(), "nothing was cut");
        measurement.lower_bound.push(LowerBound::TimedOut);
        assert!(measurement.is_cut());
        assert!(!measurement.is_lower_bound());
        assert!(measurement.is_no_bound());
    }

    #[test]
    fn a_cached_measurement_from_before_the_flag_reads_as_monotone() {
        let mut stored = serde_json::to_value(Measurement::empty(window())).unwrap();
        stored.as_object_mut().unwrap().remove("non_monotone");
        let read: Measurement = serde_json::from_value(stored).unwrap();
        assert!(!read.non_monotone);
    }

    #[test]
    fn a_budget_that_came_from_an_override_prints_it() {
        let mut result = sample();
        result
            .budget
            .from
            .insert(Key::DailyPeak, Source::Exception("DET-1432".into()));
        let from = result
            .to_json()
            .get("budget")
            .unwrap()
            .get("from")
            .unwrap()
            .clone();
        assert_eq!(
            from.get("daily_peak"),
            Some(&Json::Str("exception DET-1432".into()))
        );
    }

    #[test]
    fn the_peak_is_the_busiest_day_with_its_date() {
        let mut measurement = Measurement::empty(window());
        measurement.daily = Daily::new(vec![3, 9, 4]);
        assert_eq!(
            measurement.peak(),
            Some(Peak {
                date: jiff::civil::date(2026, 11, 21),
                alerts: 9
            })
        );
        measurement.daily = Daily::new(vec![9, 1, 2]);
        assert_eq!(
            measurement.peak(),
            Some(Peak {
                date: jiff::civil::date(2026, 11, 20),
                alerts: 9
            })
        );
        measurement.daily = Daily::new(vec![1, 2, 7]);
        assert_eq!(
            measurement.peak(),
            Some(Peak {
                date: jiff::civil::date(2026, 11, 22),
                alerts: 7
            })
        );
    }

    #[test]
    fn the_earliest_of_tied_days_is_the_peak() {
        let mut measurement = Measurement::empty(window());
        measurement.daily = Daily::new(vec![1, 5, 2, 5, 5]);
        assert_eq!(
            measurement.peak(),
            Some(Peak {
                date: jiff::civil::date(2026, 11, 21),
                alerts: 5
            })
        );
    }

    #[test]
    fn the_peak_of_a_quiet_window_is_its_first_day_at_zero() {
        let mut measurement = Measurement::empty(window());
        measurement.daily = Daily::new(vec![0, 0]);
        assert_eq!(
            measurement.peak(),
            Some(Peak {
                date: jiff::civil::date(2026, 11, 20),
                alerts: 0
            })
        );
        assert_eq!(Measurement::empty(window()).peak(), None);
    }

    #[test]
    fn the_peak_counts_from_the_day_of_an_effective_windows_start() {
        let mut measurement =
            Measurement::empty(window().effective("2026-11-22T06:00:00Z".parse().unwrap()));
        measurement.daily = Daily::new(vec![1, 4]);
        assert_eq!(
            measurement.peak(),
            Some(Peak {
                date: jiff::civil::date(2026, 11, 23),
                alerts: 4
            })
        );
    }

    #[test]
    fn a_measurement_round_trips_through_the_cache_form() {
        let measurement = sample().measurement;
        let text = serde_json::to_string(&measurement).unwrap();
        assert_eq!(
            serde_json::from_str::<Measurement>(&text).unwrap(),
            measurement
        );
        let mut sampled = measurement;
        sampled.lower_bound = vec![LowerBound::Truncated];
        sampled.notes = vec![Note::Sampled];
        sampled.interval = Some(SampleInterval {
            daily_mean: Range {
                low: 1.5,
                high: 2.5,
            },
            daily_peak: Range {
                low: 3.0,
                high: 4.0,
            },
        });
        let text = serde_json::to_string(&sampled).unwrap();
        assert_eq!(serde_json::from_str::<Measurement>(&text).unwrap(), sampled);
    }

    #[test]
    fn samples_and_the_cause_print_after_the_exception_only_when_set() {
        let mut result = sample();
        let keys = |result: &BacktestResult| -> Vec<String> {
            result
                .to_json()
                .as_object()
                .unwrap()
                .keys()
                .cloned()
                .collect()
        };
        assert_eq!(keys(&result).last().map(String::as_str), Some("exception"));
        result.samples = vec![
            Sample {
                key: vec!["host-1".into(), "alice".into()],
                alerts: 40,
            },
            Sample {
                key: vec!["host-2".into()],
                alerts: 3,
            },
        ];
        result.cause = Some("Set SENTINEL_CLIENT_ID".into());
        assert_eq!(
            keys(&result)[keys(&result).len() - 2..],
            ["samples", "cause"]
        );
        let json = result.to_json();
        assert_eq!(
            json.get("samples").unwrap().to_compact(),
            r#"[{"key":["host-1","alice"],"alerts":40},{"key":["host-2"],"alerts":3}]"#
        );
        assert_eq!(
            json.get("cause"),
            Some(&Json::Str("Set SENTINEL_CLIENT_ID".into()))
        );
    }
}
