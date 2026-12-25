//! Backtest a rule (feature `connectors`): what it would raise on a tenant,
//! counted on the tenant's own data, and the offline plan that says how
//! (`opentide backtest`, `opentide backtest --plan`; `specs/backtest.md`).
//!
//! [`plan`] needs no tenant, no credential and no network: it says which of
//! the four plans measures the rule on a platform, what it would send, over
//! which window. [`Connection::backtest`](crate::connectors::Connection::backtest)
//! measures the rule on the connection's tenant, with the command's bounds
//! ([`BacktestOptions`]), and returns a [`BacktestResult`]. Both are read-only:
//! a backtest searches, previews and tests; it writes nothing.
//!
//! A result holds counts, never rows. It is the document the command prints
//! (`data.results[]` of `opentide backtest --format json`):
//! [`BacktestResult::as_json`] is the contract, and the accessors cover the few
//! fields a caller branches on.
//!
//! ```
//! use opentide::backtest::{BacktestOptions, BacktestWindow, Rule};
//!
//! let rule = Rule::from_yaml(
//!     "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
//!      schema: rule::1.1\n",
//! )?;
//! assert_eq!(rule.name(), "Example");
//! let options = BacktestOptions::default().window(BacktestWindow::Days(7)).phases(3);
//! assert_eq!(options.phases, 3);
//! // A platform with no backtest is a typed error, never a faked plan.
//! let refused = opentide::backtest::plan(&rule, "sysdig", &options).unwrap_err();
//! assert_eq!(refused.code(), "operation_unsupported");
//! # Ok::<(), opentide::Error>(())
//! ```

use std::time::Duration;

use opentide_compile::backtest::gate::{self, GateContext};
use opentide_compile::backtest::{
    BacktestResult as CompileResult, Measurement, PlanKind, ResolvedBudget, RuleRef, WindowSpec,
};
use opentide_compile::modifiers::Modifiers;
use opentide_compile::{Json, Rule as CompileRule};
use opentide_connectors::backtest::rule::{
    PlanRuleError, RuleInput, RulePlan, backtester_of, plan_rule,
};
use opentide_schema::platforms::PlatformId;

pub use crate::connectors::Timestamp;
pub use jiff::civil::Date;

use crate::Error;

/// The code of a part of the backtest that is not filled in yet.
pub const NOT_MODELLED: &str = "not_modelled";

/// A rule to backtest: one rule document.
#[derive(Debug, Clone)]
pub struct Rule(CompileRule);

impl Rule {
    /// The rule `yaml` holds (a Tide rule document).
    ///
    /// # Errors
    ///
    /// [`Error::Usage`] (`usage_invalid_value`) when `yaml` does not parse or
    /// holds no document.
    pub fn from_yaml(yaml: &str) -> Result<Self, Error> {
        let invalid = |message: String| Error::Usage {
            code: "usage_invalid_value",
            message,
        };
        let document = opentide_schema::node::load(yaml)
            .map_err(|error| invalid(format!("the rule does not parse: {error}")))?;
        let root = document
            .root_node()
            .ok_or_else(|| invalid("the rule holds no document".to_owned()))?;
        Ok(Self(CompileRule::new(root, None)))
    }

    /// The same rule, read from the file `path`: the result's `rule.path` names
    /// it, as the command's does.
    #[must_use]
    pub fn with_path(mut self, path: impl Into<String>) -> Self {
        self.0.file = Some(path.into());
        self
    }

    /// The rule's name; empty when it has none.
    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// The rule's UUID, in its canonical form.
    pub fn uuid(&self) -> &str {
        &self.0.uuid
    }
}

/// The window a backtest measures: whole UTC days.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum BacktestWindow {
    /// This many days, ending at the last UTC midnight at least an hour
    /// before now.
    Days(u32),
    /// From one day to another (`opentide backtest --from --to`): whole UTC
    /// days, at most 90.
    Between(Date, Date),
}

impl BacktestWindow {
    /// Whole days from text like `14d` (the command's `--window`): 1 to 90.
    ///
    /// ```
    /// use opentide::backtest::BacktestWindow;
    /// assert_eq!(BacktestWindow::parse("14d")?, BacktestWindow::Days(14));
    /// assert_eq!(BacktestWindow::parse("0d").unwrap_err().code(), "usage_invalid_value");
    /// # Ok::<(), opentide::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::Usage`] (`usage_invalid_value`) for text that is not whole days
    /// from `1d` to `90d`.
    pub fn parse(text: &str) -> Result<Self, Error> {
        let max = opentide_schema::configuration::backtest::MAX_WINDOW_DAYS;
        opentide_schema::configuration::backtest::Window::parse(text)
            .map(|days| Self::Days(days.0))
            .ok_or_else(|| {
                usage(format!(
                    "{text} is not whole days from 1d to {max}d, like 14d"
                ))
            })
    }
}

/// What a backtest is held to: the bounds the command's `[backtest]` table
/// gives, as plain values. The SDK never reads `backtest.toml`: a caller that
/// wants a rule's budget passes it here.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct BacktestBudget {
    /// Mean alerts a day over the effective window.
    pub daily_mean: f64,
    /// Alerts on the busiest whole UTC day.
    pub daily_peak: u64,
}

impl BacktestBudget {
    /// A budget of `daily_mean` and `daily_peak`; every level is the bundled
    /// one (`warning`).
    pub fn new(daily_mean: f64, daily_peak: u64) -> Self {
        Self {
            daily_mean,
            daily_peak,
        }
    }
}

/// How a backtest runs: the command's `[backtest]` bounds and options.
///
/// ```
/// use opentide::backtest::{BacktestOptions, BacktestBudget};
/// use std::time::Duration;
///
/// let options = BacktestOptions::default()
///     .max_queries_per_rule(50)
///     .timeout(Duration::from_secs(120))
///     .budget(BacktestBudget::new(5.0, 25));
/// assert_eq!(options.max_queries_per_rule, 50);
/// assert_eq!(options.timeout, Some(Duration::from_secs(120)));
/// ```
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct BacktestOptions {
    /// The window; `Days(14)` by default (`[backtest] window`).
    pub window: BacktestWindow,
    /// Now, which the window ends before and the retention is counted back
    /// from; `None` reads the clock. A test against a stand-in tenant sets it:
    /// on a real one, data deleted since that instant counts as quiet days.
    pub now: Option<Timestamp>,
    /// `[backtest] max_queries_per_rule`; 200 by default: past it the runs are
    /// sampled.
    pub max_queries_per_rule: u32,
    /// `--phases N`: how many anchors an aggregating rule is replayed at; 1 by
    /// default.
    pub phases: u32,
    /// `[backtest] timeout`: what has not finished when it passes is
    /// `incomplete` with `timed_out`; `None` is no bound.
    pub timeout: Option<Duration>,
    /// The budget the result is graded against; `None` is the bundled one (a
    /// mean of 5, a peak of 25, every level `warning`).
    pub budget: Option<BacktestBudget>,
    /// The rule compiled as a deploy sends it to the tenant (a deploy plan's
    /// payload, as JSON text), for a platform whose own engine replays the rule
    /// (Elastic's preview, Google SecOps' test rule). Without it the
    /// measurement replays or estimates.
    pub compiled: Option<String>,
}

impl Default for BacktestOptions {
    fn default() -> Self {
        Self {
            window: BacktestWindow::Days(14),
            now: None,
            max_queries_per_rule: 200,
            phases: 1,
            timeout: None,
            budget: None,
            compiled: None,
        }
    }
}

impl BacktestOptions {
    /// Measures `window`.
    #[must_use]
    pub fn window(mut self, window: BacktestWindow) -> Self {
        self.window = window;
        self
    }

    /// Takes `now` as the present.
    #[must_use]
    pub fn now(mut self, now: Timestamp) -> Self {
        self.now = Some(now);
        self
    }

    /// Sends at most `queries` queries a rule before it samples.
    #[must_use]
    pub fn max_queries_per_rule(mut self, queries: u32) -> Self {
        self.max_queries_per_rule = queries;
        self
    }

    /// Replays an aggregating rule at `phases` anchors.
    #[must_use]
    pub fn phases(mut self, phases: u32) -> Self {
        self.phases = phases;
        self
    }

    /// Stops measuring after `timeout`.
    #[must_use]
    pub fn timeout(mut self, timeout: Duration) -> Self {
        self.timeout = Some(timeout);
        self
    }

    /// Lets the platform's own engine replay the rule, from its compiled
    /// body (`compiled`, JSON text).
    #[must_use]
    pub fn compiled(mut self, compiled: impl Into<String>) -> Self {
        self.compiled = Some(compiled.into());
        self
    }

    /// Grades the result against `budget`.
    #[must_use]
    pub fn budget(mut self, budget: BacktestBudget) -> Self {
        self.budget = Some(budget);
        self
    }

    /// The compiled rule as JSON, or `null` when none was given.
    fn compiled_json(&self) -> Result<Json, Error> {
        match &self.compiled {
            Some(text) => serde_json::from_str::<Json>(text)
                .map_err(|error| usage(format!("the compiled rule is not JSON: {error}"))),
            None => Ok(Json::Null),
        }
    }

    /// The bounds the command refuses, refused before anything is sent.
    pub(crate) fn validate(&self) -> Result<(), Error> {
        if self.max_queries_per_rule < 1 {
            return Err(usage("max_queries_per_rule must be at least 1"));
        }
        if self.phases < 1 {
            return Err(usage("phases must be at least 1"));
        }
        if let Some(budget) = &self.budget
            && !(budget.daily_mean.is_finite() && budget.daily_mean >= 0.0)
        {
            return Err(usage(format!(
                "the budget's daily mean must be a number of at least 0, not {}",
                budget.daily_mean
            )));
        }
        Ok(())
    }

    /// The window as the command reads it, at `now`.
    pub(crate) fn resolved(
        &self,
        now: Timestamp,
    ) -> Result<opentide_compile::backtest::Window, Error> {
        let spec = match self.window {
            BacktestWindow::Days(days) => WindowSpec::Days(Some(days)),
            BacktestWindow::Between(from, to) => WindowSpec::Between(from, to),
        };
        let max = opentide_schema::configuration::backtest::MAX_WINDOW_DAYS;
        if let BacktestWindow::Days(days) = self.window
            && !(1..=max).contains(&days)
        {
            return Err(usage(format!(
                "a window is whole days from 1 to {max}, not {days}"
            )));
        }
        spec.window(now, 14).map_err(usage)
    }

    /// The `now` of this backtest.
    pub(crate) fn clock(&self) -> Timestamp {
        self.now.unwrap_or_else(Timestamp::now)
    }

    /// The budget graded against.
    pub(crate) fn resolved_budget(&self) -> ResolvedBudget {
        let mut budget = ResolvedBudget::bundled();
        if let Some(given) = &self.budget {
            budget.daily_mean = given.daily_mean;
            budget.daily_peak = given.daily_peak;
        }
        budget
    }
}

fn usage(message: impl Into<String>) -> Error {
    Error::Usage {
        code: "usage_invalid_value",
        message: message.into(),
    }
}

/// What a plan error is as the facade's [`Error`].
fn plan_error(error: PlanRuleError, platform: &str) -> Error {
    let connector = |code: &'static str, message: String| Error::Connector {
        code,
        platform: platform.to_owned(),
        tenant: String::new(),
        message,
        detail: None,
    };
    match error {
        PlanRuleError::Unsupported(message) => {
            connector(crate::connectors::OPERATION_UNSUPPORTED, message)
        }
        PlanRuleError::NotModelled(not_modelled) => {
            connector(NOT_MODELLED, not_modelled.to_string())
        }
        PlanRuleError::UnknownPlatform(_)
        | PlanRuleError::Query(_)
        | PlanRuleError::Modifiers(_) => Error::Usage {
            code: "usage_invalid_value",
            message: error.to_string(),
        },
    }
}

/// How a rule would be measured on a platform: the document `opentide
/// backtest --plan` prints for the planner's part.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct BacktestPlan {
    json: Json,
    kind: PlanKind,
    queries: usize,
}

impl BacktestPlan {
    pub(crate) fn of(planned: &RulePlan) -> Self {
        Self {
            json: planned.to_json(),
            kind: planned.plan.kind,
            queries: planned.plan.queries.len(),
        }
    }

    /// The document.
    pub fn as_json(&self) -> &Json {
        &self.json
    }

    /// Which plan measures the rule: `native`, `folded`, `per_run` or
    /// `estimate`.
    pub fn kind(&self) -> &'static str {
        self.kind.name()
    }

    /// How many queries it would send.
    pub fn queries(&self) -> usize {
        self.queries
    }
}

/// The names of the Datadog historical jobs this process created and has not
/// confirmed deleted, and of those that may remain on a tenant: what a call
/// that was dropped mid-cleanup (a cancelled task cancelled again) tells its
/// user, as the command's second Ctrl-C does. Empty when nothing is pending.
#[must_use]
pub fn pending_jobs() -> Vec<String> {
    opentide_connectors::backtest::datadog_jobs::pending_jobs()
}

/// The built-in platforms' connectors, built once for the process: an offline
/// plan reads their backtester's limits and nothing else.
fn builtin_registry() -> &'static opentide_connectors::Registry {
    static REGISTRY: std::sync::OnceLock<opentide_connectors::Registry> =
        std::sync::OnceLock::new();
    REGISTRY.get_or_init(opentide_connectors::builtin)
}

/// The plan for `rule` on `platform`, offline: no tenant, no credential, no
/// network.
///
/// It has no tenant, so it applies no workspace `[[modifiers]]`: for a
/// workspace that has some, the queries can differ from the ones
/// [`Connection::backtest`](crate::connectors::Connection::backtest) sends. A
/// budget in [`BacktestOptions`] is the caller's: the document's `budget.from`
/// still names `[budget]`.
///
/// # Errors
///
/// [`Error::Connector`]: `operation_unsupported` for a platform or a rule
/// type with no backtest, `not_modelled` for a part of the backtest that is not
/// filled in yet. [`Error::Usage`] (`usage_invalid_value`) for a platform that
/// is not built in, a rule with no block for it or nothing to search, or an
/// invalid window.
pub fn plan(rule: &Rule, platform: &str, options: &BacktestOptions) -> Result<BacktestPlan, Error> {
    options.validate()?;
    let now = options.clock();
    let window = options.resolved(now)?;
    let compiled = options.compiled_json()?;
    let registry = builtin_registry();
    let backtester =
        backtester_of(registry, platform).map_err(|error| plan_error(error, platform))?;
    let planned = plan_rule(&RuleInput {
        rule: &rule.0,
        backtester,
        rule_uuid: &rule.0.uuid,
        platform,
        tenant: "",
        setup: &Json::Null,
        modifiers: &Modifiers::default(),
        exclusions: &opentide_schema::configuration::exclusions::WorkspaceExclusions::default(),
        status: None,
        compiled: &compiled,
        window: &window,
        now,
        max_queries_per_rule: options.max_queries_per_rule,
        phases: options.phases,
        retention: None,
        // No tenant is asked: the credential a deploy uses is assumed, which
        // may run the vendor's own replay where the rule is given compiled.
        native_allowed: options.compiled.is_some()
            && opentide_connectors::backtest::rule::native_allowed(
                platform,
                &opentide_connectors::tenant::Backtest::SETUP,
            ),
    })
    .map_err(|error| plan_error(error, platform))?;
    Ok(BacktestPlan::of(&planned))
}

/// Cancels one backtest
/// ([`Connection::backtest_until`](crate::connectors::Connection::backtest_until)):
/// the run stops its searches, runs the platform's cleanup (a Datadog job's cancel and delete)
/// and settles with `interrupted`, naming a job it could not delete. Cloning
/// it is cheap; cancelling before the call starts stops it at once.
#[derive(Debug, Clone, Default)]
pub struct BacktestCancel(tokio_util::sync::CancellationToken);

impl BacktestCancel {
    /// A cancel that has not fired.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Cancels the backtest this was given to.
    pub fn cancel(&self) {
        self.0.cancel();
    }

    /// Whether [`BacktestCancel::cancel`] was called.
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.0.is_cancelled()
    }
}

/// What a backtest found: counts, never rows (`data.results[]` of `opentide
/// backtest --format json`).
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct BacktestResult {
    json: Json,
    status: &'static str,
    level: &'static str,
    alerts: u64,
    jobs: Vec<String>,
}

impl BacktestResult {
    /// The document's text with a last key, `jobs`: the names of the jobs that
    /// may remain on the tenant (see [`BacktestResult::jobs`]), for a binding
    /// that hands the document over as text and adds the names beside it.
    /// The key order of the document is kept.
    #[must_use]
    pub fn to_text_with_jobs(&self) -> String {
        let mut text = self.json.to_text();
        let names = Json::Array(self.jobs.iter().map(Json::str).collect()).to_text();
        if text.ends_with('}') {
            text.pop();
            text.push_str(",\"jobs\":");
            text.push_str(&names);
            text.push('}');
        }
        text
    }

    /// The names of the jobs that may remain on the tenant after this
    /// backtest (a Datadog historical job whose delete failed): delete them
    /// there, or they run on. The document carries the note `job_may_remain`
    /// and never a name (backtest 1.4); empty when none may remain.
    pub fn jobs(&self) -> &[String] {
        &self.jobs
    }

    /// The document.
    pub fn as_json(&self) -> &Json {
        &self.json
    }

    /// The status: `within`, `over`, `incomplete`, `no_data`, ... (the
    /// spec's table).
    pub fn status(&self) -> &'static str {
        self.status
    }

    /// The level the status has under the budget: `off`, `info`, `warning` or
    /// `error`.
    pub fn level(&self) -> &'static str {
        self.level
    }

    /// The alerts over the effective window.
    pub fn alerts(&self) -> u64 {
        self.alerts
    }
}

/// The result of `measurement`, graded against `options`' budget.
pub(crate) fn graded(
    rule: &Rule,
    platform: &str,
    tenant: &str,
    mut measurement: Measurement,
    options: &BacktestOptions,
) -> Result<BacktestResult, Error> {
    let platform_id = PlatformId::parse(platform)
        .ok_or_else(|| usage(format!("{platform} is not a platform with a backtest")))?;
    let budget = options.resolved_budget();
    let verdict = gate::grade(&measurement, &budget, None, &GateContext::default());
    for note in &verdict.notes {
        if !measurement.notes.contains(note) {
            measurement.notes.push(*note);
        }
    }
    let result = CompileResult {
        rule: RuleRef {
            uuid: rule.0.uuid.clone(),
            name: rule.0.name.clone(),
            path: rule.0.file.clone().unwrap_or_default(),
        },
        platform: platform_id,
        tenant: tenant.to_owned(),
        status: verdict.status,
        level: verdict.level,
        reason: verdict.reason,
        base: None,
        budget,
        breaches: verdict.breaches,
        exception: verdict.exception,
        samples: Vec::new(),
        cause: None,
        exclusions: None,
        measurement,
    };
    Ok(BacktestResult {
        status: result.status.name(),
        level: result.level.name(),
        alerts: result.measurement.alerts,
        json: result.to_json(),
        jobs: Vec::new(),
    })
}

/// What an execution's failure is as the facade's [`Error`].
fn exec_error(error: opentide_connectors::backtest::exec::ExecError, platform: &str) -> Error {
    use opentide_connectors::backtest::exec::ExecError;
    match error {
        ExecError::Connector(error) | ExecError::Rejected(error) | ExecError::NoReplay(error) => {
            Error::from(error)
        }
        ExecError::Cancelled => Error::from(opentide_connectors::ConnectorError::Cancelled),
        // A rule the platform cannot replay (a data view it cannot read): the
        // same `operation_unsupported` a rule type with no backtest is, in the
        // reason's fixed words.
        ExecError::Unsupported(why) => Error::Connector {
            code: crate::connectors::OPERATION_UNSUPPORTED,
            platform: platform.to_owned(),
            tenant: String::new(),
            message: why.to_string(),
            detail: None,
        },
        // The failure itself, with the job's name (backtest 1.4: on the
        // error, never in a report; the command also writes it to standard
        // error).
        ExecError::JobMayRemain { error, jobs } => {
            Error::Backtest(Box::new(crate::error::BacktestFailed {
                cause: exec_error(*error, platform),
                jobs,
            }))
        }
        other @ (ExecError::NotModelled(_) | ExecError::Simulator(_)) => Error::Connector {
            code: NOT_MODELLED,
            platform: platform.to_owned(),
            tenant: String::new(),
            message: other.to_string(),
            detail: None,
        },
    }
}

/// [`Connection::backtest`](crate::connectors::Connection::backtest).
pub(crate) async fn measure(
    connection: &crate::connectors::Connection,
    rule: &Rule,
    options: &BacktestOptions,
    cancel: Option<&BacktestCancel>,
) -> Result<BacktestResult, Error> {
    use opentide_connectors::backtest::cache::NoCache;
    use opentide_connectors::backtest::exec::{ExecInput, execute_naming};
    let (platform, tenant) = (connection.platform(), connection.tenant());
    let backtester = connection
        .backtester()
        .ok_or_else(|| connection.unsupported_error("has no backtest"))?;
    options.validate()?;
    let now = options.clock();
    let window = options.resolved(now)?;
    let compiled = options.compiled_json()?;
    // The connection first: its credential decides whether the platform's
    // own engine may replay the rule (a read-only one never writes into
    // Elastic's preview), and a table that cannot be read fails here, before
    // anything is planned or sent.
    let (backtest_tenant, http, held) = connection.backtest_tenant()?;
    let planned = plan_rule(&RuleInput {
        rule: &rule.0,
        backtester,
        rule_uuid: &rule.0.uuid,
        platform,
        tenant,
        setup: connection.setup_json(),
        modifiers: connection.modifiers(),
        exclusions: connection.exclusions(),
        status: None,
        compiled: &compiled,
        window: &window,
        now,
        max_queries_per_rule: options.max_queries_per_rule,
        phases: options.phases,
        retention: None,
        native_allowed: options.compiled.is_some()
            && opentide_connectors::backtest::rule::native_allowed(platform, &held),
    })
    .map_err(|error| plan_error(error, platform))?;

    // Told what the table makes of this run, right after the connection
    // (`Backtester::configure`): Datadog allows its historical job for this
    // tenant only when `native_jobs` and a credential that may write say so,
    // and withdraws an earlier permission otherwise.
    backtester.configure(&backtest_tenant, &held);
    // This operation's own token, a child of the connection's (its canceller
    // stops every operation): `cancel` stops this one, and the run, which is
    // not dropped, settles the platform's cleanup before it returns. Dropping
    // the future cancels it too, so the cleanup that runs on its own begins.
    let operation = connection.cancel_ref().child_token();
    let _stops_with_the_call = operation.clone().drop_guard();
    if let Some(cancel) = cancel {
        // Already cancelled: stopped before anything is sent, not after a race
        // with the task that carries the cancel over.
        if cancel.is_cancelled() {
            operation.cancel();
        }
        let (from, to) = (cancel.0.clone(), operation.clone());
        tokio::spawn(async move {
            tokio::select! {
                () = from.cancelled() => to.cancel(),
                () = to.cancelled() => {}
            }
        });
    }
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &backtest_tenant,
        http: &http,
        cancel: &operation,
    };
    let input = ExecInput {
        extracted: &planned.extracted,
        window: &window,
        now,
        budget: options.timeout,
        cache: &NoCache,
        samples: 0,
    };
    let (measured, jobs) = execute_naming(backtester, cx, &planned.plan, input).await;
    let measurement = measured.map_err(|error| exec_error(error, platform))?;
    let mut result = graded(rule, platform, tenant, measurement, options)?;
    result.jobs = jobs;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use opentide_compile::backtest::{Daily, Fidelity, LowerBound, Window};

    use super::*;

    const HEAD: &str = "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
                        schema: rule::1.1\n";

    fn now() -> Timestamp {
        "2026-12-04T01:00:00Z".parse().unwrap()
    }

    fn rule(extra: &str) -> Rule {
        Rule::from_yaml(&format!("{HEAD}{extra}")).unwrap()
    }

    fn options() -> BacktestOptions {
        BacktestOptions::default().now(now())
    }

    /// A rule the platform cannot replay is `operation_unsupported`, as a rule
    /// type with no backtest is, in the reason's fixed words.
    #[test]
    fn an_unsupported_scope_is_operation_unsupported_in_fixed_words() {
        use opentide_connectors::backtest::UnsupportedScope;
        use opentide_connectors::backtest::exec::ExecError;
        for why in [
            UnsupportedScope::DataViewUnreadable,
            UnsupportedScope::DataViewRuntimeFields,
        ] {
            let error = exec_error(ExecError::Unsupported(why), "elastic");
            assert_eq!(error.code(), "operation_unsupported", "{why:?}");
            assert_eq!(error.to_string(), why.text(), "{why:?}");
            // Under a job's wrapper it is the same error.
            let wrapped = exec_error(
                ExecError::JobMayRemain {
                    error: Box::new(ExecError::Unsupported(why)),
                    jobs: vec!["opentide backtest: Rule [run-1]".to_owned()],
                },
                "elastic",
            );
            assert_eq!(wrapped.code(), "operation_unsupported", "{why:?}");
            assert_eq!(wrapped.to_string(), why.text(), "{why:?}");
        }
    }

    #[test]
    fn a_rule_reads_its_name_and_canonical_uuid() {
        let rule = Rule::from_yaml(
            "name: Éclair\nmetadata:\n  uuid: 11111111-1111-4111-8111-11111111111A\n",
        )
        .unwrap();
        assert_eq!(rule.name(), "Éclair");
        assert_eq!(rule.uuid(), "11111111-1111-4111-8111-11111111111a");
    }

    #[test]
    fn a_text_that_is_not_a_rule_is_a_usage_error() {
        for text in ["", "a: [", "- 1\n- 2\n"] {
            let result = Rule::from_yaml(text);
            if let Err(error) = result {
                assert_eq!(error.code(), "usage_invalid_value", "{text:?}");
            }
        }
        assert_eq!(
            Rule::from_yaml("a: [").unwrap_err().code(),
            "usage_invalid_value"
        );
    }

    #[test]
    fn the_defaults_are_the_commands() {
        let options = BacktestOptions::default();
        assert_eq!(options.window, BacktestWindow::Days(14));
        assert_eq!(options.max_queries_per_rule, 200);
        assert_eq!(options.phases, 1);
        assert_eq!(
            (options.timeout, options.now, options.budget),
            (None, None, None)
        );
        assert_eq!(options.compiled, None);
    }

    #[test]
    fn a_window_of_days_is_one_to_the_longest_and_no_more() {
        let max = opentide_schema::configuration::backtest::MAX_WINDOW_DAYS;
        for days in [1, 14, max] {
            let window = options()
                .window(BacktestWindow::Days(days))
                .resolved(now())
                .unwrap();
            assert_eq!(window, Window::ending_before(now(), days), "{days}");
        }
        for days in [0, max + 1] {
            let error = options()
                .window(BacktestWindow::Days(days))
                .resolved(now())
                .unwrap_err();
            assert_eq!(error.code(), "usage_invalid_value", "{days}");
        }
    }

    #[test]
    fn a_window_between_two_days_is_checked_as_the_command_checks_it() {
        let day = |text: &str| -> Date { text.parse().unwrap() };
        let ok = options()
            .window(BacktestWindow::Between(
                day("2026-11-20"),
                day("2026-12-04"),
            ))
            .resolved(now())
            .unwrap();
        assert_eq!(ok.days(), 14);
        let reversed = options()
            .window(BacktestWindow::Between(
                day("2026-12-04"),
                day("2026-11-20"),
            ))
            .resolved(now())
            .unwrap_err();
        assert_eq!(reversed.code(), "usage_invalid_value");
    }

    #[test]
    fn a_platform_without_a_backtest_is_operation_unsupported_and_an_unknown_one_a_usage_error() {
        for platform in ["sysdig", "bitdefender", "harfanglab"] {
            let error = plan(&rule(""), platform, &options()).unwrap_err();
            assert_eq!(error.code(), "operation_unsupported", "{platform}");
        }
        let error = plan(&rule(""), "nowhere", &options()).unwrap_err();
        assert_eq!(error.code(), "usage_invalid_value");
    }

    #[test]
    fn a_plan_is_refused_before_anything_when_the_window_is_invalid() {
        let error = plan(
            &rule(""),
            "sentinel",
            &options().window(BacktestWindow::Days(0)),
        )
        .unwrap_err();
        assert_eq!(error.code(), "usage_invalid_value");
    }

    fn measurement(daily: &[u32]) -> Measurement {
        let window = Window::ending_before(now(), u32::try_from(daily.len()).unwrap());
        let mut measured = Measurement::empty(window);
        measured.daily = Daily::new(daily.to_vec());
        measured.alerts = measured.daily.total();
        measured.fidelity = Some(Fidelity::Replayed);
        measured.plan = Some(PlanKind::Folded);
        measured
    }

    fn graded_of(daily: &[u32], options: &BacktestOptions) -> BacktestResult {
        graded(&rule(""), "sentinel", "prod", measurement(daily), options).unwrap()
    }

    #[test]
    fn a_result_within_the_bundled_budget_is_within_at_off_and_counts_alerts() {
        let result = graded_of(&[1, 2, 3, 4], &options());
        assert_eq!(
            (result.status(), result.level(), result.alerts()),
            ("within", "off", 10)
        );
        let json = result.as_json().to_text();
        assert!(json.contains("\"status\":\"within\""), "{json}");
        assert!(json.contains("\"tenant\":\"prod\""), "{json}");
        assert!(json.contains("\"platform\":\"sentinel\""), "{json}");
    }

    #[test]
    fn a_result_over_the_budget_is_over_at_the_bundled_level_and_a_lower_budget_makes_it_so() {
        // A mean of 10 and a peak of 40 against the bundled 5 and 25.
        let over = graded_of(&[40, 0, 10, 10], &options());
        assert_eq!((over.status(), over.level()), ("over", "warning"));
        // The same days within a budget of 100 and 100.
        let within = graded_of(
            &[40, 0, 10, 10],
            &options().budget(BacktestBudget::new(100.0, 100)),
        );
        assert_eq!(within.status(), "within");
        // One key at a time: the mean alone, then the peak alone.
        let mean_only = graded_of(
            &[6, 6, 6, 6],
            &options().budget(BacktestBudget::new(5.0, 100)),
        );
        assert_eq!(mean_only.status(), "over");
        let peak_only = graded_of(
            &[1, 1, 1, 26],
            &options().budget(BacktestBudget::new(100.0, 25)),
        );
        assert_eq!(peak_only.status(), "over");
    }

    #[test]
    fn a_lower_bound_is_incomplete_within_budget_and_shows_its_reason() {
        let mut measured = measurement(&[1, 1, 1, 1]);
        measured.lower_bound = vec![LowerBound::TimedOut];
        let result = graded(&rule(""), "sentinel", "prod", measured, &options()).unwrap();
        assert_eq!(result.status(), "incomplete");
        assert!(result.as_json().to_text().contains("\"timed_out\""));
    }

    #[test]
    fn a_platform_that_is_not_one_cannot_be_graded() {
        let error = graded(&rule(""), "nowhere", "t", measurement(&[1]), &options()).unwrap_err();
        assert_eq!(error.code(), "usage_invalid_value");
    }

    #[test]
    fn a_job_that_may_remain_is_named_on_the_error_and_the_code_is_the_failures() {
        use opentide_connectors::ConnectorError;
        use opentide_connectors::backtest::exec::ExecError;
        let failure = ExecError::Connector(ConnectorError::authentication(
            "datadog",
            "prod",
            None,
            "the tenant refused the credential",
        ));
        let plain = exec_error(failure, "datadog");
        assert!(!matches!(plain, Error::Backtest(_)), "{plain:?}");
        let wrapped = ExecError::JobMayRemain {
            error: Box::new(ExecError::Connector(ConnectorError::authentication(
                "datadog",
                "prod",
                None,
                "the tenant refused the credential",
            ))),
            jobs: vec!["opentide backtest: Rule [run-1]".to_owned()],
        };
        let error = exec_error(wrapped, "datadog");
        let Error::Backtest(failed) = &error else {
            panic!("{error:?}");
        };
        assert_eq!(failed.jobs, ["opentide backtest: Rule [run-1]"]);
        assert_eq!(error.code(), plain.code());
        assert_eq!(error.to_string(), plain.to_string());
        assert!(!error.to_string().contains("run-1"));
    }

    /// A rule that holds no search (a Google SecOps detection) has nothing to
    /// plan without the platform's own engine: unsupported, never an empty
    /// estimate that grades `within`.
    #[test]
    fn a_detection_rule_is_planned_only_with_the_compiled_rule() {
        let file = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml"
        );
        let rule = Rule::from_yaml(&std::fs::read_to_string(file).unwrap()).unwrap();
        let bare = plan(&rule, "google_secops", &options()).unwrap_err();
        assert_eq!(bare.code(), "operation_unsupported", "{bare:?}");
        assert!(bare.to_string().contains("compiled rule"), "{bare}");
        let native = plan(
            &rule,
            "google_secops",
            &options().compiled("{\"rule\": \"r\"}"),
        )
        .unwrap();
        assert_eq!(native.kind(), "native");
        assert_eq!(native.queries(), 1, "one call of the test rule");
    }

    #[test]
    fn the_text_with_jobs_keeps_the_documents_order_and_adds_the_names_last() {
        let mut result = graded_of(&[1, 2], &options());
        let plain = result.as_json().to_text();
        let body = plain.strip_suffix('}').unwrap();
        let empty = result.to_text_with_jobs();
        assert_eq!(empty, format!("{body},\"jobs\":[]}}"));
        result.jobs = vec!["a [run-1] (job j-1)".to_owned()];
        let named = result.to_text_with_jobs();
        assert!(
            named.ends_with(",\"jobs\":[\"a [run-1] (job j-1)\"]}"),
            "{named}"
        );
        assert!(named.starts_with(body), "{named}");
        assert_eq!(result.jobs(), ["a [run-1] (job j-1)"]);
    }
}
