//! The facade's backtest (feature `connectors`; #3665): `plan`, offline and
//! synchronous, and the options `Connection.backtest` takes. Both return the
//! command's document, parsed by `JSON.parse` (the keys of `opentide backtest
//! --format json`, in its order, nothing dropped); the interfaces below only
//! declare its shape for TypeScript, as `specs/backtest.md` 7.2 gives it. A
//! test holds them to the document's keys, so an interface cannot name a key
//! the command does not print, nor miss one it does.

use napi::bindgen_prelude::{Either, Function, JsObjectValue, Object, Unknown};
use napi::{Env, JSON, JsDate};
use napi_derive::napi;
use opentide::backtest::{
    self, BacktestBudget, BacktestOptions as Options, BacktestWindow as Window, Date, Rule,
    Timestamp,
};
use serde::{Deserialize, Serialize};

use crate::Failure;
use crate::tenants::{date_instant, duration, instant};

/// The window of a result or a plan: whole UTC days, `from` inclusive to `to`
/// exclusive.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestWindow {
    /// The first instant, RFC 3339.
    pub from: String,
    /// The end, RFC 3339.
    pub to: String,
    /// Whole days.
    pub days: u32,
}

/// The rule a result is about.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestRule {
    /// Its UUID.
    pub uuid: String,
    /// Its name.
    pub name: String,
    /// Its file, relative to the workspace (`""` for text given in code).
    pub path: String,
}

/// How often the rule runs, summarised.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestSchedule {
    /// The interval between runs (`1h`); `null` for a streaming rule.
    pub every: Option<String>,
    /// How far back each run reads.
    pub lookback: String,
    /// How long after the data it runs.
    pub delay: String,
    /// How many runs the window holds.
    pub runs: u32,
}

/// The busiest whole UTC day.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestPeak {
    /// The day, `YYYY-MM-DD`.
    pub date: String,
    /// Its alerts.
    pub alerts: u32,
}

/// A 90% interval.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestRange {
    /// Its low end.
    pub low: f64,
    /// Its high end.
    pub high: f64,
}

/// The intervals of a sampled result.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestInterval {
    /// The interval of `daily_mean`.
    #[napi(js_name = "daily_mean")]
    pub daily_mean: BacktestRange,
    /// The interval of `daily_peak`.
    #[napi(js_name = "daily_peak")]
    pub daily_peak: BacktestRange,
}

/// The base version's measurement a result is compared with.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestBase {
    /// The base's mean alerts a day.
    #[napi(js_name = "daily_mean")]
    pub daily_mean: f64,
    /// The base's busiest day.
    #[napi(js_name = "daily_peak")]
    pub daily_peak: BacktestPeak,
}

/// The budget a result is graded against.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestBudgetUsed {
    /// The most alerts a day, on average.
    #[napi(js_name = "daily_mean")]
    pub daily_mean: f64,
    /// The most alerts on the busiest day.
    #[napi(js_name = "daily_peak")]
    pub daily_peak: f64,
    /// The most the mean may grow against the base, as a fraction.
    #[napi(js_name = "max_increase")]
    pub max_increase: Option<f64>,
    /// The level of a breach.
    #[napi(ts_type = "'off' | 'info' | 'warning' | 'error'")]
    pub breach: String,
    /// The level of a rule that could not be measured.
    #[napi(ts_type = "'off' | 'info' | 'warning' | 'error'")]
    pub unmeasured: String,
    /// The level of a breach by an estimate.
    #[napi(
        js_name = "estimated_breach",
        ts_type = "'off' | 'info' | 'warning' | 'error'"
    )]
    pub estimated_breach: String,
    /// Whether a rule over budget before is held to its own level.
    pub grandfather: bool,
    /// Where each key's value came from.
    #[napi(ts_type = "Record<string, string>")]
    pub from: std::collections::BTreeMap<String, String>,
}

/// The exception that applies to a result.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestException {
    /// Its name.
    pub name: String,
    /// Who answers for it.
    pub owner: String,
    /// The last day it applies, `YYYY-MM-DD`.
    pub expires: String,
}

/// One grouping key (`samples`) and the alerts it raised.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestSample {
    /// The values of the alert's columns.
    pub key: Vec<String>,
    /// The alerts it raised over the window.
    pub alerts: u32,
}

/// What `Connection.backtest` resolves to: the command's `data.results[]`
/// entry, counts and never rows. `status` is the first of the spec's table
/// that applies; `level` is what it is under the budget; `lower_bound` names
/// why a count may be too low (and is empty when it is exact); `notes` say
/// what else a reader should know. `samples` and `cause` are present only
/// when there is something to say.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestResult {
    /// The rule.
    pub rule: BacktestRule,
    /// The platform's identifier.
    pub platform: String,
    /// The tenant's name.
    pub tenant: String,
    /// The status.
    #[napi(
        ts_type = "'skipped' | 'unreachable' | 'unsupported' | 'would_deactivate' | 'excepted' | 'grandfathered' | 'over' | 'incomplete' | 'no_data' | 'within'"
    )]
    pub status: String,
    /// The level the status has under the budget.
    #[napi(ts_type = "'off' | 'info' | 'warning' | 'error'")]
    pub level: String,
    /// Why a rule was skipped; `null` otherwise.
    #[napi(ts_type = "'unchanged' | 'retired'")]
    pub reason: Option<String>,
    /// How the count was obtained; `null` when nothing was counted.
    #[napi(ts_type = "'native' | 'replayed' | 'estimated'")]
    pub fidelity: Option<String>,
    /// Which plan measured the rule; `null` when nothing was.
    #[napi(ts_type = "'native' | 'folded' | 'per_run' | 'estimate'")]
    pub plan: Option<String>,
    /// The effective window.
    pub window: BacktestWindow,
    /// The rule's schedule, summarised.
    pub schedule: Option<BacktestSchedule>,
    /// The alerts over the window.
    pub alerts: f64,
    /// The mean alerts a day, to one decimal.
    #[napi(js_name = "daily_mean")]
    pub daily_mean: f64,
    /// The busiest day; `null` when nothing was counted.
    #[napi(js_name = "daily_peak")]
    pub daily_peak: Option<BacktestPeak>,
    /// Alerts per UTC day of the window, the first of them partial.
    pub daily: Vec<u32>,
    /// The 90% intervals of a sampled result.
    pub interval: Option<BacktestInterval>,
    /// The events in the rule's source over the window; `null` when not counted.
    #[napi(js_name = "source_events")]
    pub source_events: Option<f64>,
    /// Why the count may be too low.
    #[napi(
        js_name = "lower_bound",
        ts_type = "Array<'truncated' | 'aborted' | 'partial' | 'timed_out' | 'quota_exhausted'>"
    )]
    pub lower_bound: Vec<String>,
    /// What else a reader should know.
    #[napi(
        ts_type = "Array<'clipped' | 'retention_unknown' | 'sampled' | 'streaming' | 'retention_limit' | 'self_check_mismatch' | 'time_relative_query' | 'state_reset' | 'exception_pending' | 'exception_expired' | 'config_changed' | 'job_may_remain'>"
    )]
    pub notes: Vec<String>,
    /// How many queries were sent.
    #[napi(js_name = "queries_sent")]
    pub queries_sent: u32,
    /// The base version's measurement, when compared with one.
    pub base: Option<BacktestBase>,
    /// The budget the result is graded against.
    pub budget: BacktestBudgetUsed,
    /// The budget keys the result breached.
    #[napi(ts_type = "Array<'daily_mean' | 'daily_peak' | 'max_increase'>")]
    pub breaches: Vec<String>,
    /// The exception that applies or is noted.
    pub exception: Option<BacktestException>,
    /// The grouping keys and their alerts, when asked for.
    // The key is absent when there is nothing to say: napi cannot declare one optional key
    // beside nullable ones (`use_nullable` is the struct's), so it is `| undefined`.
    #[napi(ts_type = "Array<BacktestSample> | undefined")]
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub samples: Vec<BacktestSample>,
    /// What went wrong, in fixed words, when a rule was not measured.
    #[napi(ts_type = "string | undefined")]
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub cause: String,
    /// The names of the jobs that may remain on the tenant after this
    /// backtest (a Datadog historical job whose delete failed): delete them
    /// there, or they run on. Never in the command's document (backtest 1.4),
    /// which carries the note `job_may_remain`; empty when none may remain.
    #[serde(default)]
    pub jobs: Vec<String>,
}

/// One query a plan would send.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PlannedQuery {
    /// `rows`, `bins`, `source` (a count of the rule's source) or `native`.
    #[napi(ts_type = "'rows' | 'bins' | 'source' | 'native'")]
    pub kind: String,
    /// What it is for, when it has a label.
    pub label: Option<String>,
    /// The query's text; `null` for a native job.
    pub text: Option<String>,
    /// The span it reads.
    pub span: Option<PlannedSpan>,
    /// `[phase, run]` of the run it measures; `null` when it is shared.
    pub run: Option<Vec<u32>>,
}

/// An interval of time.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PlannedSpan {
    /// Its start, RFC 3339.
    pub from: String,
    /// Its end, RFC 3339.
    pub to: String,
}

/// What `plan` returns: how a rule would be measured on a platform, offline.
#[napi(object, object_to_js = false, object_from_js = false)]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BacktestPlan {
    /// Which plan measures the rule.
    #[napi(ts_type = "'native' | 'folded' | 'per_run' | 'estimate'")]
    pub plan: String,
    /// The fidelity it is expected to reach.
    #[napi(ts_type = "'native' | 'replayed' | 'estimated'")]
    pub fidelity: String,
    /// The query language of the rule's block.
    pub language: String,
    /// The window of runs it measures, from the first run whose read span
    /// the platform still holds.
    pub window: BacktestWindow,
    /// How many runs the window holds before sampling; 0 for a streaming
    /// rule.
    pub runs: u32,
    /// How many anchors a replay uses.
    pub phases: u32,
    /// The span the data must cover.
    pub required: PlannedSpan,
    /// How far back the platform's retention must reach, in seconds.
    #[napi(js_name = "retention_needed")]
    pub retention_needed: f64,
    /// How many chunks the queries are cut into.
    pub chunks: u32,
    /// What it would send.
    pub queries: Vec<PlannedQuery>,
    /// Whether the runs are sampled.
    pub sampled: bool,
    /// How many runs check the replay against the platform.
    #[napi(js_name = "self_check")]
    pub self_check: u32,
    /// Whether the plan cannot reach the whole window.
    pub incomplete: bool,
    /// Whether a second plan stands behind it.
    pub fallback: bool,
    /// What a reader should know.
    pub notes: Vec<String>,
    /// Codes of what the plan could not do.
    pub warnings: Vec<String>,
}

/// What `plan` takes.
#[napi(object, object_to_js = false)]
pub struct PlanOptions<'a> {
    /// Whole days (`'14d'` or `14`, 1 to 90), ending at the last UTC midnight
    /// at least an hour before now. Default: the command's.
    pub window: Option<Either<f64, String>>,
    /// With `toDate`, the explicit alternative to `window`: `YYYY-MM-DD`.
    pub from_date: Option<String>,
    /// See `fromDate`.
    pub to_date: Option<String>,
    /// Past this many queries the runs are sampled (default 200, at least 1).
    pub max_queries_per_rule: Option<f64>,
    /// Replays an aggregating rule at this many anchors (default 1, at least
    /// 1).
    pub phases: Option<f64>,
    /// A `Date` or an RFC 3339 instant replacing the clock (tests).
    #[napi(ts_type = "Date | string")]
    pub now: Option<Either<JsDate<'a>, String>>,
    /// The file the rule came from, which the document's `rule.path` names.
    pub path: Option<String>,
}

/// What `Connection.backtest` takes: `plan`'s options, and the rest of the
/// command's.
#[napi(object, object_to_js = false)]
pub struct BacktestOptions<'a> {
    /// Whole days (`'14d'` or `14`, 1 to 90), ending at the last UTC midnight
    /// at least an hour before now.
    pub window: Option<Either<f64, String>>,
    /// With `toDate`, the explicit alternative to `window`: `YYYY-MM-DD`.
    pub from_date: Option<String>,
    /// See `fromDate`.
    pub to_date: Option<String>,
    /// Past this many queries the runs are sampled, and the result is
    /// `estimated` with the note `sampled` (default 200, at least 1).
    pub max_queries_per_rule: Option<f64>,
    /// Replays an aggregating rule at this many anchors (default 1, at least
    /// 1).
    pub phases: Option<f64>,
    /// How long, in seconds, the measurement may take: what has not finished
    /// is `incomplete` with `timed_out`, never dropped.
    pub timeout: Option<f64>,
    /// The budget's mean alerts a day, with `budgetDailyPeak`: both or
    /// neither (the bundled 5 and 25 otherwise).
    pub budget_daily_mean: Option<f64>,
    /// The budget's busiest day, with `budgetDailyMean`.
    pub budget_daily_peak: Option<f64>,
    /// The rule as a deploy sends it (JSON text), which lets a platform's own
    /// engine replay it (Elastic's preview, Google SecOps' test rule).
    pub compiled: Option<String>,
    /// A `Date` or an RFC 3339 instant replacing the clock (tests).
    #[napi(ts_type = "Date | string")]
    pub now: Option<Either<JsDate<'a>, String>>,
    /// The file the rule came from, which the document's `rule.path` names.
    pub path: Option<String>,
    /// Aborts this backtest alone: the promise rejects with `interrupted` and
    /// the searches stop where the API allows it. The abort cancels the
    /// backtest instead of dropping it: a Datadog historical job it created is
    /// cancelled and deleted on the tenant **before** the promise rejects, as
    /// `Connection.canceller` does; a job the cleanup could not delete is named
    /// on the error (`jobs`). A signal already aborted rejects at once.
    #[napi(ts_type = "AbortSignal")]
    pub signal: Option<Object<'a>>,
}

/// The options as JavaScript gave them, the instants not read yet.
#[derive(Debug, Clone, Default)]
pub(crate) struct Given {
    pub window: Option<Either<f64, String>>,
    pub from_date: Option<String>,
    pub to_date: Option<String>,
    pub max_queries_per_rule: Option<f64>,
    pub phases: Option<f64>,
    pub timeout: Option<f64>,
    pub budget_daily_mean: Option<f64>,
    pub budget_daily_peak: Option<f64>,
    pub compiled: Option<String>,
    pub now: Option<When>,
    pub path: Option<String>,
}

/// An instant as JavaScript gave it.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum When {
    /// A `Date`: its milliseconds since the epoch, `None` when they do not
    /// read.
    Date(Option<f64>),
    /// An RFC 3339 string.
    Text(String),
}

impl<'a> From<PlanOptions<'a>> for Given {
    fn from(options: PlanOptions<'a>) -> Self {
        Self {
            window: options.window,
            from_date: options.from_date,
            to_date: options.to_date,
            max_queries_per_rule: options.max_queries_per_rule,
            phases: options.phases,
            now: options.now.map(when),
            path: options.path,
            ..Self::default()
        }
    }
}

/// `options` as [`Given`], and its signal.
pub(crate) fn given(options: Option<BacktestOptions<'_>>) -> (Given, Option<Object<'_>>) {
    let Some(options) = options else {
        return (Given::default(), None);
    };
    (
        Given {
            window: options.window,
            from_date: options.from_date,
            to_date: options.to_date,
            max_queries_per_rule: options.max_queries_per_rule,
            phases: options.phases,
            timeout: options.timeout,
            budget_daily_mean: options.budget_daily_mean,
            budget_daily_peak: options.budget_daily_peak,
            compiled: options.compiled,
            now: options.now.map(when),
            path: options.path,
        },
        options.signal,
    )
}

fn when(value: Either<JsDate<'_>, String>) -> When {
    match value {
        Either::A(date) => When::Date(date.value_of().ok()),
        Either::B(text) => When::Text(text),
    }
}

/// A count of at least 1 that fits `u32`: anything else is
/// `usage_invalid_value`, never a silent rounding.
fn count(name: &str, value: f64) -> Result<u32, Failure> {
    let whole =
        value.is_finite() && value.fract() == 0.0 && (1.0..=f64::from(u32::MAX)).contains(&value);
    if !whole {
        return Err(Failure::invalid(format!(
            "{name}: {value} is not a whole number from 1 up"
        )));
    }
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "checked whole, positive and within u32"
    )]
    Ok(value as u32)
}

/// A calendar day, `YYYY-MM-DD`.
fn day(name: &str, text: &str) -> Result<Date, Failure> {
    text.parse::<Date>()
        .map_err(|_| Failure::invalid(format!("{name}: {text} is not a date as YYYY-MM-DD")))
}

/// The window as the command's `14d` text: a number of whole days or text.
fn window_text(window: Either<f64, String>) -> Result<String, Failure> {
    match window {
        Either::A(days) => {
            let whole = days.is_finite()
                && days.fract() == 0.0
                && days >= 0.0
                && days <= f64::from(u32::MAX);
            if whole {
                Ok(format!("{days}d"))
            } else {
                Err(Failure::invalid(format!(
                    "window: {days} is not a whole number of days"
                )))
            }
        }
        Either::B(text) => Ok(text),
    }
}

impl Given {
    /// The facade's options: each value read, one that does not read is
    /// `usage_invalid_value` naming its option, before anything is sent.
    pub(crate) fn options(self) -> Result<Options, Failure> {
        let mut options = Options::default();
        if let Some(queries) = self.max_queries_per_rule {
            options = options.max_queries_per_rule(count("maxQueriesPerRule", queries)?);
        }
        if let Some(phases) = self.phases {
            options = options.phases(count("phases", phases)?);
        }
        options = match (self.window, self.from_date, self.to_date) {
            (Some(_), Some(_), _) | (Some(_), _, Some(_)) => {
                return Err(Failure::invalid(
                    "window: cannot be combined with fromDate or toDate".to_owned(),
                ));
            }
            (None, Some(from), Some(to)) => options.window(Window::Between(
                day("fromDate", &from)?,
                day("toDate", &to)?,
            )),
            (None, Some(_), None) => {
                return Err(Failure::invalid("fromDate: needs toDate".to_owned()));
            }
            (None, None, Some(_)) => {
                return Err(Failure::invalid("toDate: needs fromDate".to_owned()));
            }
            (Some(window), None, None) => {
                options.window(Window::parse(&window_text(window)?).map_err(Failure::from)?)
            }
            (None, None, None) => options,
        };
        if let Some(seconds) = self.timeout {
            options = options.timeout(duration("timeout", seconds)?);
        }
        options = match (self.budget_daily_mean, self.budget_daily_peak) {
            (None, None) => options,
            (Some(mean), Some(peak)) => {
                let whole = peak.is_finite()
                    && peak.fract() == 0.0
                    && (0.0..=9_007_199_254_740_991.0).contains(&peak);
                if !whole {
                    return Err(Failure::invalid(format!(
                        "budgetDailyPeak: {peak} is not a whole number from 0 up"
                    )));
                }
                #[expect(
                    clippy::cast_possible_truncation,
                    clippy::cast_sign_loss,
                    reason = "checked whole, not negative and within JavaScript's safe integers"
                )]
                let peak = peak as u64;
                options.budget(BacktestBudget::new(mean, peak))
            }
            (Some(_), None) => {
                return Err(Failure::invalid(
                    "budgetDailyPeak: needed with budgetDailyMean".to_owned(),
                ));
            }
            (None, Some(_)) => {
                return Err(Failure::invalid(
                    "budgetDailyMean: needed with budgetDailyPeak".to_owned(),
                ));
            }
        };
        if let Some(compiled) = self.compiled {
            options = options.compiled(compiled);
        }
        if let Some(now) = self.now {
            let at: Timestamp = match now {
                When::Date(milliseconds) => date_instant("now", milliseconds)?,
                When::Text(text) => instant("now", &text)?,
            };
            options = options.now(at);
        }
        Ok(options)
    }
}

/// The rule as the facade reads it: YAML text, or an object (any JSON is
/// YAML), read from `path` when it came from a file.
pub(crate) fn rule(
    env: Env,
    rule: Either<String, Object<'_>>,
    path: Option<&str>,
) -> Result<Rule, Failure> {
    let text = match rule {
        Either::A(text) => text,
        Either::B(object) => stringify(env, object)?,
    };
    let rule = Rule::from_yaml(&text).map_err(Failure::from)?;
    Ok(match path {
        Some(path) => rule.with_path(path),
        None => rule,
    })
}

/// `JSON.stringify(object)`: what a rule given as an object is read from.
fn stringify(env: Env, object: Object<'_>) -> Result<String, Failure> {
    let refuse = |error: napi::Error| {
        Failure::invalid(format!("rule: the object is not a JSON document: {error}"))
    };
    let json: JSON = env
        .get_global()
        .and_then(|global| global.get_named_property_unchecked("JSON"))
        .map_err(refuse)?;
    let stringify: Function<Object, Option<String>> = json
        .get_named_property_unchecked("stringify")
        .map_err(refuse)?;
    stringify
        .call(object)
        .map_err(refuse)?
        .ok_or_else(|| Failure::invalid("rule: the object is not a JSON document".to_owned()))
}

/// The plan of `rule` on `platform`, as the document's text.
pub(crate) fn planned(rule: &Rule, platform: &str, options: &Options) -> Result<String, Failure> {
    Ok(backtest::plan(rule, platform, options)
        .map_err(Failure::from)?
        .as_json()
        .to_text())
}

/// How *rule* (YAML text, or an object) would be measured on *platform*,
/// offline: no tenant, no credential, no network. Synchronous; returns the
/// plan's document (`BacktestPlan`). A platform with no backtest throws
/// `operation_unsupported`; a platform that is not built in, a rule with no
/// block for it, nothing to search or an invalid window throws
/// `usage_invalid_value`; a part of the backtest that is not filled in yet
/// throws `not_modelled`.
#[napi(catch_unwind, ts_return_type = "BacktestPlan")]
pub fn plan<'env>(
    env: &'env Env,
    #[napi(ts_arg_type = "string | object")] rule_document: Either<String, Object<'env>>,
    platform: String,
    options: Option<PlanOptions<'env>>,
) -> napi::Result<Unknown<'env>> {
    let given = options.map_or_else(Given::default, Given::from);
    let outcome = rule(*env, rule_document, given.path.as_deref()).and_then(|rule| {
        let options = given.options()?;
        planned(&rule, &platform, &options)
    });
    match outcome {
        Ok(text) => crate::parse(*env, &text),
        Err(failure) => Err(crate::throw(*env, failure)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// Every key path of `value`: `a`, `a.b`, an array's elements as `a[]`.
    fn paths(value: &serde_json::Value, at: &str, into: &mut BTreeSet<String>) {
        match value {
            serde_json::Value::Object(members) => {
                for (key, member) in members {
                    let path = if at.is_empty() {
                        key.clone()
                    } else {
                        format!("{at}.{key}")
                    };
                    into.insert(path.clone());
                    paths(member, &path, into);
                }
            }
            serde_json::Value::Array(items) => {
                for item in items {
                    paths(item, &format!("{at}[]"), into);
                }
            }
            _ => {}
        }
    }

    fn key_paths(value: &serde_json::Value) -> BTreeSet<String> {
        let mut into = BTreeSet::new();
        paths(value, "", &mut into);
        into
    }

    fn given_with(set: impl FnOnce(&mut Given)) -> Result<Options, Failure> {
        let mut given = Given::default();
        set(&mut given);
        given.options()
    }

    /// Every option `plan` takes reaches the facade's options, and nothing it
    /// does not take is set (`From<PlanOptions>`).
    #[test]
    fn every_option_plan_takes_reaches_the_given_options() {
        let given = Given::from(PlanOptions {
            window: Some(Either::A(14.0)),
            from_date: Some("2026-12-01".to_owned()),
            to_date: Some("2026-12-04".to_owned()),
            max_queries_per_rule: Some(7.0),
            phases: Some(2.0),
            now: Some(Either::B("2026-12-14T05:00:00Z".to_owned())),
            path: Some("rules/a.yaml".to_owned()),
        });
        let Some(Either::A(days)) = given.window else {
            panic!("the window: {:?}", given.window)
        };
        assert_eq!(days, 14.0);
        assert_eq!(given.from_date.as_deref(), Some("2026-12-01"));
        assert_eq!(given.to_date.as_deref(), Some("2026-12-04"));
        assert_eq!(given.max_queries_per_rule, Some(7.0));
        assert_eq!(given.phases, Some(2.0));
        assert_eq!(
            given.now,
            Some(When::Text("2026-12-14T05:00:00Z".to_owned()))
        );
        assert_eq!(given.path.as_deref(), Some("rules/a.yaml"));
        // What a plan does not take stays unset.
        assert_eq!(
            (
                given.timeout,
                given.budget_daily_mean,
                given.budget_daily_peak
            ),
            (None, None, None)
        );
        assert_eq!(given.compiled, None);
        // Nothing given is nothing set.
        let none = Given::from(PlanOptions {
            window: None,
            from_date: None,
            to_date: None,
            max_queries_per_rule: None,
            phases: None,
            now: None,
            path: None,
        });
        assert!(none.window.is_none() && none.now.is_none());
        assert_eq!(
            (none.from_date, none.to_date, none.path),
            (None, None, None)
        );
        assert_eq!((none.max_queries_per_rule, none.phases), (None, None));
    }

    /// The same for `connection.backtest`'s options, and its signal.
    #[test]
    fn every_option_backtest_takes_reaches_the_given_options() {
        let (given, signal) = given(Some(BacktestOptions {
            window: Some(Either::B("30d".to_owned())),
            from_date: Some("2026-12-01".to_owned()),
            to_date: Some("2026-12-04".to_owned()),
            max_queries_per_rule: Some(7.0),
            phases: Some(2.0),
            timeout: Some(1.5),
            budget_daily_mean: Some(2.5),
            budget_daily_peak: Some(11.0),
            compiled: Some("{}".to_owned()),
            now: Some(Either::B("2026-12-14T05:00:00Z".to_owned())),
            path: Some("rules/a.yaml".to_owned()),
            signal: None,
        }));
        assert!(signal.is_none());
        let Some(Either::B(window)) = given.window else {
            panic!("the window: {:?}", given.window)
        };
        assert_eq!(window, "30d");
        assert_eq!(given.from_date.as_deref(), Some("2026-12-01"));
        assert_eq!(given.to_date.as_deref(), Some("2026-12-04"));
        assert_eq!(given.max_queries_per_rule, Some(7.0));
        assert_eq!(given.phases, Some(2.0));
        assert_eq!(given.timeout, Some(1.5));
        assert_eq!(given.budget_daily_mean, Some(2.5));
        assert_eq!(given.budget_daily_peak, Some(11.0));
        assert_eq!(given.compiled.as_deref(), Some("{}"));
        assert_eq!(
            given.now,
            Some(When::Text("2026-12-14T05:00:00Z".to_owned()))
        );
        assert_eq!(given.path.as_deref(), Some("rules/a.yaml"));
        // No options at all is nothing set and no signal.
        let (none, signal) = super::given(None);
        assert!(signal.is_none());
        assert_eq!(
            (
                none.window.is_none(),
                none.from_date,
                none.timeout,
                none.compiled
            ),
            (true, None, None, None)
        );
    }

    #[test]
    fn a_count_is_a_whole_number_from_one_to_u32_max() {
        assert_eq!(count("phases", 1.0).unwrap(), 1);
        assert_eq!(count("phases", 4_294_967_295.0).unwrap(), u32::MAX);
        for bad in [0.0, -1.0, 1.5, f64::NAN, f64::INFINITY, 4_294_967_296.0] {
            let failure = count("phases", bad).unwrap_err();
            assert_eq!(failure.code, "usage_invalid_value", "{bad}");
            assert!(
                failure.message.starts_with("phases: "),
                "{}",
                failure.message
            );
        }
    }

    #[test]
    fn a_window_is_days_as_a_number_or_text_and_never_both_ways() {
        assert_eq!(window_text(Either::A(14.0)).unwrap(), "14d");
        assert_eq!(window_text(Either::B("30d".to_owned())).unwrap(), "30d");
        for bad in [1.5, -1.0, f64::NAN, 5_000_000_000.0] {
            assert_eq!(
                window_text(Either::A(bad)).unwrap_err().code,
                "usage_invalid_value",
                "{bad}"
            );
        }
        let both = given_with(|given| {
            given.window = Some(Either::A(7.0));
            given.from_date = Some("2026-01-01".to_owned());
            given.to_date = Some("2026-01-08".to_owned());
        })
        .unwrap_err();
        assert_eq!(both.code, "usage_invalid_value");
        assert_eq!(
            both.message,
            "window: cannot be combined with fromDate or toDate"
        );
        let only = given_with(|given| given.from_date = Some("2026-01-01".to_owned()));
        assert_eq!(only.unwrap_err().message, "fromDate: needs toDate");
        let only = given_with(|given| given.to_date = Some("2026-01-08".to_owned()));
        assert_eq!(only.unwrap_err().message, "toDate: needs fromDate");
        let bad = given_with(|given| {
            given.from_date = Some("2026-13-01".to_owned());
            given.to_date = Some("2026-01-08".to_owned());
        });
        assert!(bad.unwrap_err().message.starts_with("fromDate: 2026-13-01"));
        assert!(
            given_with(|given| {
                given.from_date = Some("2026-01-01".to_owned());
                given.to_date = Some("2026-01-08".to_owned());
            })
            .is_ok()
        );
    }

    #[test]
    fn the_budget_is_both_keys_or_neither_and_the_peak_is_whole() {
        assert!(given_with(|_| {}).is_ok());
        assert!(
            given_with(|given| {
                given.budget_daily_mean = Some(2.5);
                given.budget_daily_peak = Some(10.0);
            })
            .is_ok()
        );
        let mean_only = given_with(|given| given.budget_daily_mean = Some(2.5)).unwrap_err();
        assert_eq!(
            mean_only.message,
            "budgetDailyPeak: needed with budgetDailyMean"
        );
        let peak_only = given_with(|given| given.budget_daily_peak = Some(10.0)).unwrap_err();
        assert_eq!(
            peak_only.message,
            "budgetDailyMean: needed with budgetDailyPeak"
        );
        for peak in [-1.0, 1.5, f64::NAN, 9_007_199_254_740_992.0] {
            let bad = given_with(|given| {
                given.budget_daily_mean = Some(1.0);
                given.budget_daily_peak = Some(peak);
            })
            .unwrap_err();
            assert_eq!(bad.code, "usage_invalid_value", "{peak}");
            assert!(bad.message.starts_with("budgetDailyPeak: "), "{peak}");
        }
    }

    #[test]
    fn a_timeout_and_an_instant_that_do_not_read_are_usage_errors() {
        for seconds in [-1.0, f64::NAN, f64::INFINITY] {
            let bad = given_with(|given| given.timeout = Some(seconds)).unwrap_err();
            assert_eq!(bad.code, "usage_invalid_value", "{seconds}");
            assert!(bad.message.starts_with("timeout: "), "{seconds}");
        }
        assert!(given_with(|given| given.timeout = Some(0.5)).is_ok());
        let bad = given_with(|given| given.now = Some(When::Text("yesterday".to_owned())));
        assert!(
            bad.unwrap_err()
                .message
                .starts_with("now: `yesterday` is not an RFC 3339")
        );
        let bad = given_with(|given| given.now = Some(When::Date(None))).unwrap_err();
        assert_eq!(bad.message, "now: the Date is not a valid instant");
        assert!(
            given_with(|given| given.now = Some(When::Text("2026-11-12T10:00:00Z".to_owned())))
                .is_ok()
        );
        assert!(given_with(|given| given.now = Some(When::Date(Some(1.0e12)))).is_ok());
    }

    /// A SentinelOne rule, as `test/backtest.test.mjs` plans it.
    const RULE: &str = "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
        schema: rule::1.1\nconfigurations:\n  sentinel_one:\n    status: RELEASE\n    \
        name: Example\n    severity: HIGH\n    condition:\n      type: Single Event\n      \
        single_event:\n        query: event.type = \"Process Creation\"\n";

    /// `planned` is the plan's document as text, in the command's key order;
    /// a platform with no backtest is the facade's `operation_unsupported`.
    #[test]
    fn a_plan_is_the_plans_document_as_text() {
        let rule = Rule::from_yaml(RULE).unwrap();
        let options = Options::default()
            .window(Window::Days(14))
            .now("2026-12-14T05:00:00Z".parse().unwrap());
        let text = planned(&rule, "sentinel_one", &options).unwrap();
        let document: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(document["plan"], "estimate");
        assert_eq!(document["fidelity"], "estimated");
        assert_eq!(
            document["window"],
            serde_json::json!({
                "from": "2026-11-30T00:00:00Z", "to": "2026-12-14T00:00:00Z", "days": 14
            })
        );
        assert_eq!(document["queries"].as_array().map(Vec::len), Some(1));
        assert_eq!(
            document["queries"][0]["text"],
            "event.type = \"Process Creation\""
        );
        // The command's order: `plan` first, `warnings` last.
        assert!(text.starts_with("{\"plan\":\"estimate\","), "{text}");
        assert!(
            text.ends_with(",\"warnings\":[\"streaming_reads_the_clock\"]}"),
            "{text}"
        );
        let refused = planned(&rule, "sysdig", &options).unwrap_err();
        assert_eq!(refused.code, "operation_unsupported");
    }

    #[test]
    fn the_plan_interface_names_the_keys_of_the_plans_document() {
        let document: serde_json::Value = serde_json::from_str(PLAN).unwrap();
        let typed: BacktestPlan = serde_json::from_value(document.clone()).unwrap();
        assert_eq!(
            key_paths(&serde_json::to_value(&typed).unwrap()),
            key_paths(&document)
        );
    }

    #[test]
    fn the_result_interface_names_the_keys_of_the_results_document() {
        for text in [RESULT, RESULT_WITH_EXTRAS] {
            let document: serde_json::Value = serde_json::from_str(text).unwrap();
            let typed: BacktestResult = serde_json::from_value(document.clone()).unwrap();
            assert_eq!(
                key_paths(&serde_json::to_value(&typed).unwrap()),
                key_paths(&document),
                "{text}"
            );
        }
    }

    /// A plan document as `plan` prints it (keys and their order).
    const PLAN: &str = r#"{"plan":"per_run","fidelity":"replayed","language":"kql","window":{"from":"2026-11-01T00:00:00Z","to":"2026-11-15T00:00:00Z","days":14},"runs":336,"phases":1,"required":{"from":"2026-10-31T23:00:00Z","to":"2026-11-15T00:00:00Z"},"retention_needed":1213200,"chunks":14,"queries":[{"kind":"rows","label":null,"text":"T | take 1","span":{"from":"2026-11-01T00:00:00Z","to":"2026-11-02T00:00:00Z"},"run":[0,0]}],"sampled":false,"self_check":0,"incomplete":false,"fallback":false,"notes":[],"warnings":[]}"#;

    /// A result document as `opentide backtest --format json` prints it,
    /// with every nullable key set, and the SDK's last key, `jobs`, which the
    /// command's document never has.
    const RESULT: &str = r#"{"rule":{"uuid":"00000000-0000-4000-8000-000000000001","name":"A rule","path":"rules/a.yaml"},"platform":"sentinel","tenant":"prod","status":"over","level":"error","reason":null,"fidelity":"replayed","plan":"per_run","window":{"from":"2026-11-01T00:00:00Z","to":"2026-11-15T00:00:00Z","days":14},"schedule":{"every":"1h","lookback":"1h","delay":"0s","runs":336},"alerts":812,"daily_mean":58,"daily_peak":{"date":"2026-11-03","alerts":120},"daily":[1,2],"interval":{"daily_mean":{"low":50,"high":66},"daily_peak":{"low":100,"high":140}},"source_events":9000,"lower_bound":["truncated"],"notes":["sampled"],"queries_sent":14,"base":{"daily_mean":41.2,"daily_peak":{"date":"2026-11-02","alerts":90}},"budget":{"daily_mean":5,"daily_peak":25,"max_increase":0.5,"breach":"error","unmeasured":"warning","estimated_breach":"warning","grandfather":true,"from":{"daily_mean":"default","daily_peak":"default"}},"breaches":["daily_mean","daily_peak"],"exception":{"name":"known noisy","owner":"soc","expires":"2027-01-01"},"jobs":[]}"#;

    /// The same with `samples` and `cause`, and nothing in the nullable keys.
    const RESULT_WITH_EXTRAS: &str = r#"{"rule":{"uuid":"00000000-0000-4000-8000-000000000001","name":"A rule","path":""},"platform":"sentinel","tenant":"prod","status":"unreachable","level":"error","reason":null,"fidelity":null,"plan":null,"window":{"from":"2026-11-01T00:00:00Z","to":"2026-11-15T00:00:00Z","days":14},"schedule":null,"alerts":0,"daily_mean":0,"daily_peak":null,"daily":[],"interval":null,"source_events":null,"lower_bound":[],"notes":[],"queries_sent":0,"base":null,"budget":{"daily_mean":5,"daily_peak":25,"max_increase":null,"breach":"error","unmeasured":"warning","estimated_breach":"warning","grandfather":true,"from":{}},"breaches":[],"exception":null,"samples":[{"key":["a"],"alerts":3}],"cause":"authentication_failed","jobs":[]}"#;
}
