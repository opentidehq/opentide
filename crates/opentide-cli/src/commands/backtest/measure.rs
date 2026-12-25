//! Measuring (`specs/backtest.md`, Measuring a rule, Execution plans, Results):
//! each rule on each tenant its release reaches is planned, executed through
//! the platform's backtester, and graded against its budget.
//!
//! - **One tenant, one connection**, built through `backtest_connection`
//!   (the tenant's `[tenants.backtest]` credential, the transport's timeout
//!   raised to the backtester's). A tenant whose variables are unset, or whose
//!   credentials are refused, is `unreachable` at the budget's `unmeasured`
//!   level and the result names the variables to set; it is never exit 2.
//! - **A failing tenant stops no other**: the tenants run side by side, and
//!   each result is graded on its own.
//! - **Every `ExecError` is `unreachable`**, with `ExecError::reason()` as its
//!   cause. That includes a query the tenant refused (`query_rejected`), which
//!   is never `unsupported`.
//! - **Unchanged and retired** send nothing: `skipped`.
//! - **The base is measured on demand**: when the head is over budget (for
//!   grandfathering) or `max_increase` applies, over the same window.

use std::time::{Duration, Instant};

use jiff::Timestamp;
use opentide_compile::backtest::exclusions::{self, Effect};
use opentide_compile::backtest::extract::Unsupported;
use opentide_compile::backtest::gate::{GateContext, Graded, grade};
use opentide_compile::backtest::{
    BacktestResult, Base, ExceptionRef, Measurement, NotModelled, Note, ResolvedBudget, RuleFacts,
    SkipReason, Status, Window,
};
use opentide_compile::config::Config;
use opentide_compile::strategy::{StatusStrategy, Statuses};
use opentide_compile::{Json, Owned, Rule, modifiers, preview};
use opentide_connectors::backtest::Backtester;
use opentide_connectors::backtest::cache::{Cache, CacheKey};
use opentide_connectors::backtest::exec::{
    ExecError, ExecInput, cached, execute_known, read_retention, retention_sources,
};
use opentide_connectors::backtest::rule::{PlanRuleError, RuleInput, native_allowed, plan_rule};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::tenant::Backtest;
use opentide_connectors::{Environment, HttpClient, Registry, Tenant};
use opentide_schema::configuration::backtest::BacktestConfig;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::Workspace;
use tokio_util::sync::CancellationToken;

use super::route::{Disposition, Entry};
use super::select::{Candidate, Change, Selected};
use super::{Args, Request, base};

/// How many rules of one tenant are in flight together. The platform's own
/// limits (`Limits::concurrency`, `per_minute`) bound the requests inside.
pub const RULES_IN_FLIGHT: usize = 4;

/// What every measurement reads.
pub struct Shared<'a> {
    /// The arguments.
    pub args: &'a Args,
    /// The arguments, checked.
    pub request: &'a Request,
    /// The window.
    pub window: &'a Window,
    /// `backtest.toml`.
    pub config: &'a BacktestConfig,
    /// The workspace's vocabularies and configuration.
    pub owned: &'a Owned,
    /// The workspace.
    pub workspace: &'a Workspace,
    /// The platforms.
    pub registry: &'a Registry,
    /// The environment the credentials are read from.
    pub environment: &'a Environment,
    /// Where measurements and each tenant's retention are kept.
    pub cache: &'a super::cache::DirCache,
    /// The rules the run looks at.
    pub selected: &'a Selected,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// Now.
    pub now: Timestamp,
    /// Where `[backtest] timeout` ends.
    pub deadline: Option<Instant>,
    /// Fires on Ctrl-C.
    pub cancel: &'a CancellationToken,
}

/// What a tenant keeps its data for, by the sources asked about (one empty set
/// for a platform that keeps it per tenant), each read once.
type Retentions =
    std::collections::HashMap<Vec<String>, std::sync::Arc<tokio::sync::OnceCell<Option<Duration>>>>;

/// A tenant's connection, or why there is none.
pub struct Connection {
    /// The tenant.
    pub tenant: Tenant,
    /// Its client.
    pub http: HttpClient,
    /// The credential the backtest holds and whether `native_jobs` is set:
    /// what decides whether a vendor's own replay may run.
    held: Backtest,
    /// What identifies the tenant's endpoint, never a secret: a digest of its
    /// name and non-secret `setup` as the file writes it. A measurement is kept
    /// under it, so a tenant re-pointed under the same name is not served the
    /// old one.
    identity: String,
    /// How long the tenant keeps its data, read once for every rule and base
    /// of the tenant.
    retention: std::sync::Mutex<Retentions>,
}

/// A cache whose keys are salted with the tenant's identity.
struct Scoped<'a> {
    inner: &'a dyn Cache,
    identity: &'a str,
}

impl Scoped<'_> {
    fn key(&self, key: &CacheKey) -> CacheKey {
        CacheKey(opentide_core::text::sha256_hex(
            format!("{}|{}", self.identity, key.0).as_bytes(),
        ))
    }
}

impl Cache for Scoped<'_> {
    fn get(&self, key: &CacheKey) -> Option<Measurement> {
        self.inner.get(&self.key(key))
    }

    fn put(&self, key: CacheKey, measurement: &Measurement) {
        self.inner.put(self.key(&key), measurement);
    }
}

/// Why nothing was measured, as a result says it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Failed {
    /// The tenant could not be queried.
    Unreachable(String),
    /// The tenant could not be queried, and a job the run started may remain
    /// on it: `unreachable` with the note `job_may_remain`.
    JobMayRemain(String),
    /// There is no backtest of this.
    Unsupported(String),
    /// The run was interrupted.
    Interrupted,
}

impl Failed {
    /// The failure in words.
    fn text(self) -> String {
        match self {
            Self::Unreachable(text) | Self::JobMayRemain(text) | Self::Unsupported(text) => text,
            Self::Interrupted => "interrupted".to_owned(),
        }
    }

    /// What the failure does to a result: the gate's context says which
    /// status it is, the measurement carries its notes. Returns the cause.
    fn apply(self, context: &mut GateContext, measurement: &mut Measurement) -> String {
        match self {
            Self::Unreachable(text) => {
                context.unreachable = true;
                text
            }
            Self::JobMayRemain(text) => {
                context.unreachable = true;
                measurement.notes.push(Note::JobMayRemain);
                text
            }
            Self::Unsupported(text) => {
                context.unsupported = true;
                text
            }
            Self::Interrupted => {
                context.unreachable = true;
                "interrupted".to_owned()
            }
        }
    }
}

impl From<ExecError> for Failed {
    /// Classified through the error's `cause()` and `reason()`, never by
    /// matching a wrapper: a rule the platform cannot replay (a data view it
    /// cannot read) is `unsupported` with the reason's fixed text; a run
    /// stopped by Ctrl-C is no result; every other error is `unreachable`
    /// with its class, and a job that may remain on the tenant adds its note.
    fn from(error: ExecError) -> Self {
        match error.cause() {
            ExecError::Cancelled => Self::Interrupted,
            ExecError::Unsupported(why) => Self::Unsupported(why.text().to_owned()),
            // The backtester's own words: no replay of the rule, and no native plan
            // the credential may run. Nothing was refused by the tenant for the rule.
            ExecError::NoReplay(refusal) => Self::Unsupported(refusal.to_string()),
            _ if error.job_may_remain() => Self::JobMayRemain(error.reason().to_owned()),
            _ => Self::Unreachable(
                denied_streams_cause(&error)
                    .or_else(|| refused_call_cause(&error))
                    .unwrap_or_else(|| error.reason().to_owned()),
            ),
        }
    }
}

/// The facts an override matches, read from the rule at the head.
pub fn facts(entry: &Entry, rule: &Rule) -> RuleFacts {
    let block = rule.block(entry.platform.as_str());
    RuleFacts {
        uuid: entry.rule.uuid.clone(),
        severity: rule
            .data
            .get("response")
            .and_then(|response| response.get("alert_severity"))
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned(),
        status: entry.status.clone(),
        flags: block
            .map(|block| opentide_compile::deploy::strings(block.get("flags")))
            .unwrap_or_default(),
        platform: entry.platform,
        tenant: entry.tenant.clone(),
    }
}

/// Every entry measured, graded and in the order of `entries`.
pub async fn all(
    shared: &Shared<'_>,
    entries: &[Entry],
    budgets: &[ResolvedBudget],
) -> Vec<BacktestResult> {
    // The tenants, in the order a rule first reaches them.
    let mut tenants: Vec<(PlatformId, &str)> = Vec::new();
    for entry in entries {
        if !tenants.contains(&(entry.platform, entry.tenant.as_str())) {
            tenants.push((entry.platform, entry.tenant.as_str()));
        }
    }
    let runs: Vec<opentide_connectors::connector::BoxFuture<'_, Vec<(usize, BacktestResult)>>> =
        tenants
            .iter()
            .map(|(platform, tenant)| {
                let mine: Vec<usize> = (0..entries.len())
                    .filter(|at| {
                        entries[*at].platform == *platform && entries[*at].tenant == *tenant
                    })
                    .collect();
                Box::pin(tenant_run(shared, entries, budgets, mine)) as _
            })
            .collect();
    let mut done: Vec<(usize, BacktestResult)> = opentide_connectors::runtime::all(runs)
        .await
        .into_iter()
        .flatten()
        .collect();
    done.sort_by_key(|(at, _)| *at);
    done.into_iter().map(|(_, result)| result).collect()
}

/// One tenant's entries: the connection once, then the rules
/// [`RULES_IN_FLIGHT`] at a time.
async fn tenant_run(
    shared: &Shared<'_>,
    entries: &[Entry],
    budgets: &[ResolvedBudget],
    mine: Vec<usize>,
) -> Vec<(usize, BacktestResult)> {
    let Some(&first) = mine.first() else {
        return Vec::new();
    };
    let (platform, name) = (entries[first].platform, entries[first].tenant.clone());
    // Nothing to connect for: every entry is retired, unsupported or unchanged.
    let connection = connect(shared, platform, &name);
    let mut out = Vec::new();
    for chunk in mine.chunks(RULES_IN_FLIGHT) {
        let runs: Vec<opentide_connectors::connector::BoxFuture<'_, (usize, BacktestResult)>> =
            chunk
                .iter()
                .map(|at| {
                    let at = *at;
                    let connection = &connection;
                    Box::pin(async move {
                        let result = one(shared, &entries[at], &budgets[at], connection).await;
                        (at, result)
                    }) as _
                })
                .collect();
        out.extend(opentide_connectors::runtime::all(runs).await);
    }
    out
}

/// The tenant's connection for a backtest.
pub fn connect(
    shared: &Shared<'_>,
    platform: PlatformId,
    name: &str,
) -> Result<Connection, String> {
    let key = PlatformKey::from(platform);
    let table = opentide_compile::plan::tenants(&shared.owned.config, &key)
        .iter()
        .find(|table| table.name == name)
        .ok_or_else(|| "the tenant is not configured".to_owned())?;
    let setup = table.setup.as_object().cloned().unwrap_or_default();
    let backtest = table.backtest.as_object();
    let settings = opentide_connectors::http_settings(platform.as_str(), Duration::from_secs(60));
    match opentide_connectors::backtest_connection(
        platform.as_str(),
        name,
        &setup,
        backtest,
        shared.environment,
        &settings,
        shared.proxy,
    ) {
        Ok((tenant, http, backtest)) => {
            // Told what the tenant's `[tenants.backtest]` makes of the run,
            // right after the connection: a Datadog tenant with `native_jobs`
            // gets its historical job, and one without has an earlier
            // permission withdrawn (`Backtester::configure`).
            if let Some(backtester) = shared
                .registry
                .get(platform.as_str())
                .and_then(|found| found.backtester())
            {
                backtester.configure(&tenant, &backtest);
            }
            Ok(Connection {
                tenant,
                http,
                held: backtest,
                identity: identity_of(
                    platform,
                    name,
                    &setup,
                    table.backtest.as_object(),
                    shared.environment,
                ),
                retention: std::sync::Mutex::default(),
            })
        }
        Err(error) => Err(unreachable_cause(
            &ExecError::Connector(error),
            platform,
            name,
            &setup,
            backtest,
            shared.environment,
        )),
    }
}

/// Who a tenant is, as a digest the cache is keyed on: the platform, the name
/// and each **non-secret** setting (a secret is a key the platform's models
/// list as a credential: `tenant::secret_keys`, never a guess from its name) with its `$NAME` reference resolved (a
/// workspace id from the environment is the workspace, not the variable's
/// name). A credential key contributes its name only, so a rotated secret
/// keeps the cache and no digest of a secret is ever written.
fn identity_of(
    platform: PlatformId,
    name: &str,
    setup: &opentide_core::json::Object,
    table: Option<&opentide_core::json::Object>,
    environment: &Environment,
) -> String {
    let merged = table
        .and_then(|table| {
            opentide_connectors::tenant::backtest_setup(platform.as_str(), name, setup, table).ok()
        })
        .map_or_else(|| setup.clone(), |(merged, _)| merged);
    let secrets = opentide_connectors::tenant::secret_keys(platform.as_str());
    let settings: std::collections::BTreeMap<&str, String> = merged
        .iter()
        .map(|(key, value)| {
            let shown = if secrets.contains(&key.as_str()) {
                String::new()
            } else {
                match value
                    .as_str()
                    .and_then(opentide_workspace::info::env_reference)
                {
                    Some(variable) => environment.raw(variable).unwrap_or_default().to_owned(),
                    None => value.to_compact(),
                }
            };
            (key.as_str(), shown)
        })
        .collect();
    let mut text = format!("{platform}|{name}");
    for (key, value) in settings {
        text.push_str(&format!("|{key}={value}"));
    }
    opentide_core::text::sha256_hex(text.as_bytes())
}

/// The cause of a Graylog credential that may not read a stream: the ids,
/// never what else the tenant answered. `None` for any other error.
fn denied_streams_cause(error: &ExecError) -> Option<String> {
    let ExecError::Connector(refused) = error.cause() else {
        return None;
    };
    let denied = opentide_connectors::backtest::graylog::denied_streams(refused);
    (!denied.is_empty()).then(|| {
        format!(
            "credentials: no read permission on stream {}",
            denied.join(", ")
        )
    })
}

/// The cause of an Elastic call the tenant refused: the class, then the
/// request refused, its status and a bounded, masked excerpt of the answer
/// (`query_rejected: Elastic refused the rule preview on soc: POST
/// /s/soc/api/detection_engine/rules/preview answered HTTP 400: ...`), so the
/// refused call is named (#3877). `None` for any other error.
fn refused_call_cause(error: &ExecError) -> Option<String> {
    let ExecError::Rejected(refused) = error.cause() else {
        return None;
    };
    let said = opentide_connectors::backtest::elastic::refused_call(refused)?;
    Some(format!("{}: {said}", error.reason()))
}

/// What an unreachable result says: the class, and for a credential the
/// variables to set. Never the vendor's text.
fn unreachable_cause(
    error: &ExecError,
    platform: PlatformId,
    name: &str,
    setup: &opentide_core::json::Object,
    table: Option<&opentide_core::json::Object>,
    environment: &Environment,
) -> String {
    let reason = error.reason();
    if reason != "credentials" {
        return reason.to_owned();
    }
    if let Some(denied) = denied_streams_cause(error) {
        return denied;
    }
    let merged = match table {
        Some(table) => {
            opentide_connectors::tenant::backtest_setup(platform.as_str(), name, setup, table)
                .map_or_else(|_| setup.clone(), |(merged, _)| merged)
        }
        None => setup.clone(),
    };
    let unset = opentide_connectors::tenant::unset_variables(&merged, environment);
    if unset.is_empty() {
        "credentials".to_owned()
    } else {
        format!("credentials: set {}", unset.join(", "))
    }
}

/// An over-budget result an exception the change adds would cover: the context
/// then carries the exception and `exception_pending`, and the regraded
/// verdict is returned (still `over`).
fn regrade_pending(
    shared: &Shared<'_>,
    facts: Option<&RuleFacts>,
    (measurement, base): (&Measurement, Option<&Measurement>),
    budget: &ResolvedBudget,
    context: &mut GateContext,
) -> Option<Graded> {
    let (added, covering) = pending(shared, facts)?;
    let covered = GateContext {
        exception: Some(added.clone()),
        ..context.clone()
    };
    if grade(measurement, &covering, base, &covered).status != Status::Excepted {
        return None;
    }
    context.exception_pending = true;
    context.exception = Some(added);
    Some(grade(measurement, budget, base, context))
}

/// One entry: its result.
async fn one(
    shared: &Shared<'_>,
    entry: &Entry,
    budget: &ResolvedBudget,
    connection: &Result<Connection, String>,
) -> BacktestResult {
    let candidate = &shared.selected.rules[entry.candidate];
    let mut context = GateContext {
        config_changed: shared.selected.config_changed,
        ..GateContext::default()
    };
    let mut measurement = Measurement::empty(*shared.window);
    let mut base_measurement: Option<Measurement> = None;
    let mut cause: Option<String> = None;
    let mut measured = false;
    match &entry.disposition {
        Disposition::Retired => context.skip = Some(SkipReason::Retired),
        Disposition::Invalid(reason) => {
            context.unreachable = true;
            cause = Some(format!("the tenant's modifiers cannot apply: {reason}"));
        }
        Disposition::Measure(extracted) => match extracted.as_ref() {
            Err(reason) => {
                context.unsupported = true;
                cause = Some(reason.to_string());
            }
            Ok(extracted) => {
                if extracted.not_counted.is_some() {
                    // Everything the rule raises is what a budget does not
                    // count (backtest 1.10): nothing is sent, nothing is gated.
                    context.skip = Some(SkipReason::NotCounted);
                } else if is_unchanged(shared, entry, candidate) {
                    context.skip = Some(SkipReason::Unchanged);
                } else {
                    match measure_head(shared, entry, candidate, connection).await {
                        Ok(head) => {
                            measurement = head;
                            measured = true;
                        }
                        Err(failed) => {
                            cause = Some(failed.apply(&mut context, &mut measurement));
                        }
                    }
                }
            }
        },
    }
    let facts = candidate.rule().map(|rule| facts(entry, rule));
    context.exception = facts
        .as_ref()
        .and_then(|facts| super::config::exception_of(shared.config, facts, shared.now));
    let mut graded = grade(&measurement, budget, None, &context);
    // The base is measured on demand, by the gate's own verdict on the head
    // (a sampled result is judged on its upper bound, which a point estimate
    // is not): when the head is `over` (for grandfathering) or `max_increase`
    // applies.
    if measured && wants_base(shared, candidate, budget, graded.status) {
        base_measurement = measure_base(shared, entry, candidate, connection).await;
        if base_measurement.is_some() {
            graded = grade(&measurement, budget, base_measurement.as_ref(), &context);
        }
    }
    // An exception the change adds that would cover this result: the result
    // stays `over` and says so.
    if graded.status == Status::Over
        && let Some(regraded) = regrade_pending(
            shared,
            facts.as_ref(),
            (&measurement, base_measurement.as_ref()),
            budget,
            &mut context,
        )
    {
        graded = regraded;
    }
    for note in &graded.notes {
        if !measurement.notes.contains(note) {
            measurement.notes.push(*note);
        }
    }
    let exclusions = if measured && shared.args.exclusions {
        effects(shared, entry, candidate, connection, &mut measurement).await
    } else if shared.args.exclusions {
        unmeasured(shared, entry, candidate, &context, cause.as_deref())
    } else {
        None
    };
    // The grouping keys are the result's, not the measurement's.
    let samples = std::mem::take(&mut measurement.samples);
    BacktestResult {
        rule: entry.rule.clone(),
        platform: entry.platform,
        tenant: entry.tenant.clone(),
        base: shown_base(base_measurement.as_ref()),
        measurement,
        status: graded.status,
        level: graded.level,
        reason: graded.reason,
        budget: budget.clone(),
        breaches: graded.breaches,
        exception: graded.exception,
        samples,
        cause,
        exclusions,
    }
}

/// What each exclusion that applies to the rule on the tenant removed
/// (`--exclusions`): the rule measured again without it, everything else as
/// deployed, over the same window. `None` when the rule cannot be read as it
/// was measured.
async fn effects(
    shared: &Shared<'_>,
    entry: &Entry,
    candidate: &Candidate,
    connection: &Result<Connection, String>,
    with: &mut Measurement,
) -> Option<Vec<Effect>> {
    // Whether a job of one of these measurements may remain on the tenant,
    // which the result then says as it does for its own.
    let remains = std::sync::atomic::AtomicBool::new(false);
    let connection = connection.as_ref().ok()?;
    let head = candidate.head.as_ref()?;
    let backtester = shared
        .registry
        .get(entry.platform.as_str())
        .and_then(|platform| platform.backtester())?;
    let applied = applied(shared, &shared.owned.config, entry, head).ok()?;
    let without = |off: Vec<exclusions::Entry>| {
        let (applied, remains) = (&applied, &remains);
        async move {
            let key = PlatformKey::from(entry.platform);
            let rule = exclusions::turned_off(head, &key, &off);
            let mut config = shared.owned.config.clone();
            config.exclusions =
                std::sync::Arc::new(exclusions::turned_off_in_file(&config.exclusions, &off));
            // A modifier may write the block's `exclusions` over the rule's:
            // the rule measured must be the one without `off`, and no other.
            let left = self::applied(shared, &config, entry, &rule).map_err(Failed::text)?;
            if !applied
                .iter()
                .filter(|entry| !off.contains(entry))
                .eq(left.iter())
            {
                return Err("a modifier of the tenant sets the rule's exclusions".to_owned());
            }
            let found =
                measure_with(shared, &config, entry, &rule, backtester, (connection, 0)).await;
            if match &found {
                Ok(measured) => measured.notes.contains(&Note::JobMayRemain),
                Err(failed) => matches!(failed, Failed::JobMayRemain(_)),
            } {
                remains.store(true, std::sync::atomic::Ordering::Relaxed);
            }
            found.map_err(Failed::text)
        }
    };
    let mut effects = Vec::new();
    for entry in &applied {
        let measured = without(vec![entry.clone()]).await;
        effects.push(Effect::of(
            entry.clone(),
            with,
            measured.as_ref().map_err(Clone::clone),
        ));
    }
    let idle = exclusions::to_settle(&effects);
    if !idle.is_empty() {
        let measured = without(idle).await;
        exclusions::settle_together(&mut effects, with, measured.as_ref().map_err(Clone::clone));
    }
    if remains.into_inner() && !with.notes.contains(&Note::JobMayRemain) {
        with.notes.push(Note::JobMayRemain);
    }
    Some(effects)
}

/// Each exclusion that applies to a rule that was not measured, as `unknown`:
/// a reader of every result then knows which exclusions were not judged.
/// `None` for a rule the change retires or leaves as it is, and when the
/// tenant's block cannot be made.
fn unmeasured(
    shared: &Shared<'_>,
    entry: &Entry,
    candidate: &Candidate,
    context: &GateContext,
    cause: Option<&str>,
) -> Option<Vec<Effect>> {
    let why = match context.skip {
        Some(SkipReason::Retired | SkipReason::Unchanged) => return None,
        Some(SkipReason::NotCounted) => "the rule raises nothing that a backtest counts",
        None => cause.unwrap_or("no count was made"),
    };
    let applied = applied(
        shared,
        &shared.owned.config,
        entry,
        candidate.head.as_ref()?,
    )
    .ok()?;
    Some(
        applied
            .into_iter()
            .map(|entry| Effect::unknown(entry, format!("the rule was not measured: {why}")))
            .collect(),
    )
}

/// The exclusions that apply to `rule` as the tenant is sent it under `config`.
fn applied(
    shared: &Shared<'_>,
    config: &Config,
    entry: &Entry,
    rule: &Rule,
) -> Result<Vec<exclusions::Entry>, Failed> {
    let (released, _) = released_for(shared, config, entry, rule)?;
    Ok(exclusions::applied(
        &released,
        entry.platform,
        &entry.tenant,
        shared.owned.today,
        &config.exclusions,
    ))
}

/// The base a result shows: its mean and busiest day, when it counted
/// something and is a figure the gate stands on (a cut read under a `<`, `<=`,
/// `==` or `!=` trigger is no bound, so it is no base).
fn shown_base(base: Option<&Measurement>) -> Option<Base> {
    let base = base.filter(|base| base.fidelity.is_some() && !base.is_no_bound())?;
    Some(Base {
        daily_mean: base.daily_mean(),
        daily_peak: base.peak()?,
    })
}

/// Whether the base is worth measuring: a modified rule, not `--no-base`,
/// whose head the gate found `over` (so that it can be grandfathered) or
/// whose budget sets `max_increase`.
fn wants_base(
    shared: &Shared<'_>,
    candidate: &Candidate,
    budget: &ResolvedBudget,
    head: Status,
) -> bool {
    !shared.args.no_base
        && candidate.change == Change::Modified
        && candidate.base.is_some()
        && (budget.max_increase.is_some() || head == Status::Over)
}

/// Whether the change leaves what the deploy sends this tenant alone.
fn is_unchanged(shared: &Shared<'_>, entry: &Entry, candidate: &Candidate) -> bool {
    if shared.args.no_base || candidate.change != Change::Modified {
        return false;
    }
    let (Some(head), Some(base)) = (candidate.head.as_ref(), candidate.base.as_ref()) else {
        return false;
    };
    let key = PlatformKey::from(entry.platform);
    base::unchanged(
        modifiers::of_platform(&shared.owned.config, &key),
        &key,
        head,
        base,
        &entry.tenant,
    )
}

/// The exception the change adds, with the budget the head's `backtest.toml`
/// resolves with it, for the caller to see whether it would cover the result.
fn pending(
    shared: &Shared<'_>,
    facts: Option<&RuleFacts>,
) -> Option<(ExceptionRef, ResolvedBudget)> {
    let text = shared.selected.head_config.as_deref()?;
    super::config::adds_exception(text, facts?, shared.now)
}

/// The head measured on the tenant.
async fn measure_head(
    shared: &Shared<'_>,
    entry: &Entry,
    candidate: &Candidate,
    connection: &Result<Connection, String>,
) -> Result<Measurement, Failed> {
    let connection = connection
        .as_ref()
        .map_err(|cause| Failed::Unreachable(cause.clone()))?;
    let head = candidate
        .head
        .as_ref()
        .ok_or_else(|| Failed::Unsupported("the rule is not in the workspace".into()))?;
    let backtester = shared
        .registry
        .get(entry.platform.as_str())
        .and_then(|platform| platform.backtester())
        .ok_or_else(|| Failed::Unsupported(format!("{} has no backtest", entry.platform)))?;
    measure_rule(
        shared,
        entry,
        head,
        backtester,
        (connection, shared.request.samples),
    )
    .await
}

/// The base measured over the same window, when it can be: a base that cannot
/// be measured is no base (nothing is grandfathered and `max_increase` is not
/// checked).
async fn measure_base(
    shared: &Shared<'_>,
    entry: &Entry,
    candidate: &Candidate,
    connection: &Result<Connection, String>,
) -> Option<Measurement> {
    let connection = connection.as_ref().ok()?;
    let base_rule = candidate.base.as_ref()?;
    let backtester = shared
        .registry
        .get(entry.platform.as_str())
        .and_then(|platform| platform.backtester())?;
    // The base's own schedule and alert model come from its own block, as the
    // deploy sent it: a base that cannot be planned is no base. It is measured
    // for its counts: no grouping keys.
    measure_rule(shared, entry, base_rule, backtester, (connection, 0))
        .await
        .ok()
}

/// The tenant's `setup`, for an extraction.
fn connection_setup(shared: &Shared<'_>, entry: &Entry) -> Json {
    let key = PlatformKey::from(entry.platform);
    opentide_compile::plan::tenants(&shared.owned.config, &key)
        .iter()
        .find(|table| table.name == entry.tenant)
        .map_or(Json::Null, |table| table.setup.clone())
}

/// `rule` as the tenant is sent it under `config`, as released, with the
/// status it is released under when that is not its own.
fn released_for(
    shared: &Shared<'_>,
    config: &Config,
    entry: &Entry,
    rule: &Rule,
) -> Result<(Rule, Option<String>), Failed> {
    let key = PlatformKey::from(entry.platform);
    let sent = modifiers::rule_for_tenant(
        modifiers::of_platform(config, &key),
        &key,
        rule,
        &entry.tenant,
    )
    .map_err(|error| {
        Failed::Unreachable(format!(
            "the tenant's modifiers cannot apply: {}",
            error.reason
        ))
    })?;
    let status = released_as(&shared.owned.statuses, entry, &sent);
    let released = match status {
        Some(status) => modifiers::with_status(&sent, &key, status),
        None => sent.clone().into_owned(),
    };
    Ok((released, status.map(str::to_owned)))
}

/// `rule` as the tenant is sent it, compiled as released.
fn compiled_for(
    shared: &Shared<'_>,
    config: &Config,
    entry: &Entry,
    rule: &Rule,
) -> Result<(Json, Option<String>), Failed> {
    let (released, status) = released_for(shared, config, entry, rule)?;
    let compile_cx = opentide_compile::Context {
        config,
        ..shared.owned.context(shared.workspace.index())
    };
    preview::compile_tenant(
        &compile_cx,
        entry.platform,
        &released,
        &entry.tenant,
        &preview::Inputs::dry_run(None),
    )
    .map(|compiled| (compiled, status))
    .map_err(|error| {
        Failed::Unreachable(format!(
            "the rule does not compile for the tenant: {}",
            error.reason
        ))
    })
}

/// Why a rule could not be planned, in the command's own failures: what the
/// SDK and `--plan` call [`PlanRuleError`].
fn failed_rule_plan(error: PlanRuleError) -> Failed {
    match error {
        PlanRuleError::Modifiers(error) => Failed::Unreachable(format!(
            "the tenant's modifiers cannot apply: {}",
            error.reason
        )),
        PlanRuleError::NotModelled(error) => failed_planning(error),
        other => Failed::Unsupported(other.to_string()),
    }
}

/// One rule version measured on the tenant: compiled as released, planned
/// (through [`plan_rule`], the planning the SDK shares) and executed.
async fn measure_rule(
    shared: &Shared<'_>,
    entry: &Entry,
    rule: &Rule,
    backtester: &dyn Backtester,
    connection: (&Connection, u32),
) -> Result<Measurement, Failed> {
    measure_with(
        shared,
        &shared.owned.config,
        entry,
        rule,
        backtester,
        connection,
    )
    .await
}

/// [`measure_rule`] under `config` in place of the workspace's.
async fn measure_with(
    shared: &Shared<'_>,
    config: &Config,
    entry: &Entry,
    rule: &Rule,
    backtester: &dyn Backtester,
    (connection, samples): (&Connection, u32),
) -> Result<Measurement, Failed> {
    let (compiled, status) = compiled_for(shared, config, entry, rule)?;
    let setup = connection_setup(shared, entry);
    let key = PlatformKey::from(entry.platform);
    let planning = |retention| {
        plan_rule(&RuleInput {
            rule,
            // The registry's own backtester, whose limits the executor runs.
            backtester,
            // The head's uuid seeds the sample of the head and of its base
            // alike, though a change edits `metadata.uuid`.
            rule_uuid: &entry.rule.uuid,
            platform: entry.platform.as_str(),
            tenant: &entry.tenant,
            setup: &setup,
            modifiers: modifiers::of_platform(config, &key),
            exclusions: &config.exclusions,
            status: status.as_deref(),
            compiled: &compiled,
            window: shared.window,
            now: shared.now,
            max_queries_per_rule: shared.config.backtest.max_queries_per_rule,
            phases: shared.request.phases,
            retention,
            native_allowed: native_allowed(entry.platform.as_str(), &connection.held),
        })
        .map_err(failed_rule_plan)
    };
    let cancel = shared.cancel;
    let cx = TenantContext {
        tenant: &connection.tenant,
        http: &connection.http,
        cancel,
    };
    let scoped = Scoped {
        inner: shared.cache,
        identity: &connection.identity,
    };
    let exec_input = |extracted, budget| ExecInput {
        extracted,
        window: shared.window,
        now: shared.now,
        budget,
        cache: &scoped,
        samples,
    };
    // The cache first: a measurement that is kept asks the tenant for nothing,
    // its retention included. The retention is read only for a rule that has
    // to be measured.
    let first = planning(None)?;
    if let Some(kept) = cached(
        backtester,
        cx,
        &first.plan,
        &exec_input(&first.extracted, None),
    ) {
        return Ok(kept);
    }
    let sources = retention_names(
        retention_sources(&first.plan),
        first.plan.kind,
        &first.extracted.scope,
        backtester.retention_reads_sources(),
    );
    let retention = retention_of(shared, backtester, cx, connection, &sources).await;
    let planned = planning(retention)?;
    let budget = shared
        .deadline
        .map(|deadline| deadline.saturating_duration_since(Instant::now()));
    execute_known(
        backtester,
        cx,
        &planned.plan,
        exec_input(&planned.extracted, budget),
        retention,
    )
    .await
    .map_err(Failed::from)
}

/// The sources the retention is asked for: the plan's own (`names`), and, for a
/// native plan that names none (a native one has no request per source over a
/// data view) on a platform that keeps its data per source, the sources the
/// rule's block names (`scope`). Every other plan, and a platform that keeps
/// its data for the tenant, is asked as the plan says: for no source, the
/// tenant's whole.
fn retention_names(
    names: Vec<String>,
    kind: opentide_compile::backtest::PlanKind,
    scope: &[String],
    reads_sources: bool,
) -> Vec<String> {
    use opentide_compile::backtest::PlanKind;
    if names.is_empty() && reads_sources && kind == PlanKind::Native {
        scope.to_vec()
    } else {
        names
    }
}

/// Why a rule could not be planned: every `NotModelled` of the planner is a
/// schedule (or a part) the backtest has no model for, so the rule is
/// `unsupported` at `info`, with the part named in its words (backtest 1.7), and
/// nothing was sent to the tenant. `unreachable` is for a tenant that cannot be
/// reached.
fn failed_planning(error: NotModelled) -> Failed {
    Failed::Unsupported(error.what.into_owned())
}

/// How long the tenant keeps the data of `sources` (the sources the rule
/// reads), asked once for the tenant, or once for each set of sources when the
/// platform keeps data per source ([`Backtester::retention_reads_sources`]),
/// and only when a rule has to be measured, through the tenant's concurrency
/// limit and pace, `[backtest] timeout` and Ctrl-C like any search. A retention
/// the tenant could not give is unknown (`None`) for the rest of the run, not a
/// failure: the rule is measured all the same.
async fn retention_of(
    shared: &Shared<'_>,
    backtester: &dyn Backtester,
    cx: TenantContext<'_>,
    connection: &Connection,
    sources: &[String],
) -> Option<Duration> {
    let key = if backtester.retention_reads_sources() {
        // Sorted: `[a, b]` and `[b, a]` are one question.
        let mut sorted = sources.to_vec();
        sorted.sort();
        sorted.dedup();
        sorted
    } else {
        Vec::new()
    };
    let cell = std::sync::Arc::clone(
        connection
            .retention
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(key.clone())
            .or_default(),
    );
    *cell
        .get_or_init(|| async {
            let budget = shared
                .deadline
                .map(|deadline| deadline.saturating_duration_since(Instant::now()));
            read_retention(backtester, cx, shared.now, budget, &key)
                .await
                .unwrap_or(None)
        })
        .await
}

/// The status a version is compiled under, when it is not its own: a version in
/// a PREVIEW status is measured as released, so it is compiled as a RELEASE one
/// (`None` for a version that is one already, or a run that measures as
/// deployed). The strategy is the **version's own** (`rule`'s block), not the
/// head's: a promotion's base is still PREVIEW where its head is RELEASE.
fn released_as<'o>(statuses: &'o Statuses, entry: &Entry, rule: &Rule) -> Option<&'o str> {
    let own = rule
        .block(entry.platform.as_str())
        .and_then(opentide_compile::deploy::status)
        .and_then(|status| statuses.strategy(&status).ok())?;
    (entry.reached_as == StatusStrategy::Release && own != StatusStrategy::Release)
        .then(|| released_status(statuses))
        .flatten()
}

/// The first status a RELEASE run deploys.
fn released_status(statuses: &Statuses) -> Option<&str> {
    statuses
        .0
        .iter()
        .find(|(_, strategy)| *strategy == StatusStrategy::Release)
        .map(|(name, _)| name.as_str())
}

/// What [`Unsupported`] says in a plan's words.
pub fn unsupported_text(reason: &Unsupported) -> String {
    reason.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The retention of a native plan that names no source is asked for the
    /// block's own sources (a data view), and for nothing else: not for a plan
    /// that names its own, not for an empty scope, not where the platform keeps
    /// its data for the tenant, and not for a plan that is not native (a Graylog
    /// or Splunk rule's names are the plan's own).
    #[test]
    fn a_native_plan_with_no_source_of_its_own_is_asked_for_the_rules_scope() {
        use opentide_compile::backtest::PlanKind;
        let scope = vec!["#data_view:dv-1".to_owned()];
        let own = vec!["logs-*".to_owned()];
        // The one case that takes the scope.
        assert_eq!(
            retention_names(Vec::new(), PlanKind::Native, &scope, true),
            scope
        );
        // The plan's own names are kept.
        assert_eq!(
            retention_names(own.clone(), PlanKind::Native, &scope, true),
            own
        );
        // An empty scope leaves the tenant's whole.
        assert!(retention_names(Vec::new(), PlanKind::Native, &[], true).is_empty());
        // A platform that keeps its data for the tenant is asked for the tenant.
        assert!(retention_names(Vec::new(), PlanKind::Native, &scope, false).is_empty());
        // A replay or an estimate is asked as its plan says.
        for kind in [PlanKind::Folded, PlanKind::RunByRun, PlanKind::Estimate] {
            assert!(
                retention_names(Vec::new(), kind, &scope, true).is_empty(),
                "{kind:?}"
            );
        }
    }

    #[test]
    fn a_cut_base_under_a_non_monotone_trigger_is_not_shown_but_a_lower_bound_is() {
        let window = Window::ending_before("2026-12-04T05:00:00Z".parse().unwrap(), 3);
        let mut base = Measurement::empty(window);
        base.daily = opentide_compile::backtest::Daily::new(vec![2, 2, 2]);
        base.alerts = 6;
        assert_eq!(
            shown_base(Some(&base)),
            None,
            "no fidelity: nothing counted"
        );
        base.fidelity = Some(opentide_compile::backtest::Fidelity::Replayed);
        assert_eq!(shown_base(Some(&base)).map(|b| b.daily_mean), Some(2.0));
        base.lower_bound = vec![opentide_compile::backtest::LowerBound::Truncated];
        assert_eq!(
            shown_base(Some(&base)).map(|b| b.daily_mean),
            Some(2.0),
            "a lower bound under `>` is shown"
        );
        base.non_monotone = true;
        assert_eq!(shown_base(Some(&base)), None, "no bound: no base");
        assert_eq!(shown_base(None), None);
    }

    #[test]
    fn every_planning_not_modelled_is_unsupported_in_the_words_of_its_part() {
        for error in [
            NotModelled::refusal("schedule::runs (a zone and a change)".to_owned()),
            NotModelled::new("schedule::runs (a monthly or yearly recurrence rule)"),
        ] {
            let what = error.what.to_string();
            assert_eq!(failed_planning(error), Failed::Unsupported(what));
        }
    }

    /// An error of the tenant is `unreachable` with the class of the error, a
    /// Ctrl-C is no result.
    /// A Graylog credential that may not read a stream says which, by id;
    /// any other refusal is the class alone.
    #[test]
    fn a_forbidden_graylog_stream_is_named_in_the_cause_by_its_id_only() {
        let setup = opentide_core::json::Object::new();
        let environment = Environment::from_pairs([("X", "1")]);
        let cause = |detail: Option<&str>| {
            unreachable_cause(
                &ExecError::Connector(opentide_connectors::ConnectorError::Authentication {
                    status: None,
                    platform: "graylog".into(),
                    tenant: "lab".into(),
                    message: "vendor words".into(),
                    detail: detail.map(str::to_owned),
                }),
                PlatformId::Graylog,
                "lab",
                &setup,
                None,
                &environment,
            )
        };
        assert_eq!(
            cause(Some(
                "stream_permission:65f0c0ffee0123456789abce,65f0c0ffee0123456789abcd"
            )),
            "credentials: no read permission on stream 65f0c0ffee0123456789abce, \
             65f0c0ffee0123456789abcd"
        );
        assert_eq!(cause(None), "credentials");
        // The path of a refused search is `Failed::from`, which says the same.
        let refused = ExecError::Connector(opentide_connectors::ConnectorError::Authentication {
            status: None,
            platform: "graylog".into(),
            tenant: "lab".into(),
            message: "vendor words".into(),
            detail: Some("stream_permission:65f0c0ffee0123456789abce".into()),
        });
        assert_eq!(
            Failed::from(refused),
            Failed::Unreachable(
                "credentials: no read permission on stream 65f0c0ffee0123456789abce".into()
            )
        );
        assert_eq!(cause(Some("something else")), "credentials");
    }

    /// The variable to set is the one the backtest signs in with: the
    /// `[tenants.backtest]` table's in place of the deploy's.
    #[test]
    fn a_credential_that_is_unset_is_named_from_the_tenants_backtest_table() {
        let object = |key: &str, value: &str| {
            let mut object = opentide_core::json::Object::new();
            object.insert(key.to_owned(), Json::str(value));
            object
        };
        let setup = object("token", "$DEPLOY_TOKEN");
        let table = object("token", "$HUNT_TOKEN");
        let refused = ExecError::Connector(opentide_connectors::ConnectorError::Authentication {
            status: None,
            platform: "splunk".into(),
            tenant: "soc".into(),
            message: "vendor words".into(),
            detail: None,
        });
        let environment = Environment::from_pairs([("X", "1")]);
        let cause = |table: Option<&opentide_core::json::Object>| {
            unreachable_cause(
                &refused,
                PlatformId::Splunk,
                "soc",
                &setup,
                table,
                &environment,
            )
        };
        assert_eq!(cause(Some(&table)), "credentials: set HUNT_TOKEN");
        assert_eq!(cause(None), "credentials: set DEPLOY_TOKEN");
    }

    #[test]
    fn a_connection_refused_for_another_reason_is_that_reason_alone() {
        let refused = ExecError::Rejected(opentide_connectors::ConnectorError::Refused {
            status: None,
            platform: "splunk".into(),
            tenant: "soc".into(),
            message: "vendor words".into(),
            detail: None,
        });
        let setup = opentide_core::json::Object::new();
        let environment = Environment::from_pairs([("X", "1")]);
        assert_eq!(
            unreachable_cause(
                &refused,
                PlatformId::Splunk,
                "soc",
                &setup,
                None,
                &environment
            ),
            "query_rejected"
        );
    }

    #[test]
    fn a_measurement_stopped_by_ctrl_c_says_interrupted() {
        assert_eq!(Failed::Interrupted.text(), "interrupted");
    }

    #[test]
    fn an_execution_error_is_a_class_never_the_vendors_words() {
        assert_eq!(Failed::from(ExecError::Cancelled), Failed::Interrupted);
        let refused = opentide_connectors::ConnectorError::Refused {
            status: None,
            platform: "sentinel".into(),
            tenant: "prod".into(),
            message: "no".into(),
            detail: Some("vendor words".into()),
        };
        assert_eq!(
            Failed::from(ExecError::Rejected(refused)),
            Failed::Unreachable("query_rejected".into())
        );
        let refused = opentide_connectors::ConnectorError::Refused {
            status: None,
            platform: "datadog".into(),
            tenant: "prod".into(),
            message: "no".into(),
            detail: None,
        };
        // A rule the platform cannot replay is `unsupported` with the reason's
        // fixed text, never `unreachable`, even under a job's mark.
        for why in [
            opentide_connectors::backtest::UnsupportedScope::DataViewUnreadable,
            opentide_connectors::backtest::UnsupportedScope::DataViewRuntimeFields,
        ] {
            assert_eq!(
                Failed::from(ExecError::Unsupported(why)),
                Failed::Unsupported(why.text().to_owned())
            );
            assert_eq!(
                Failed::from(ExecError::JobMayRemain {
                    error: Box::new(ExecError::Unsupported(why)),
                    jobs: vec!["a job".to_owned()],
                }),
                Failed::Unsupported(why.text().to_owned())
            );
        }
        assert_eq!(
            Failed::from(ExecError::JobMayRemain {
                error: Box::new(ExecError::Rejected(refused)),
                jobs: vec!["a job".to_owned()],
            }),
            Failed::JobMayRemain("query_rejected".into())
        );
    }

    #[test]
    fn an_elastic_refusal_names_the_refused_call_and_no_other_platform_says_a_word() {
        let elastic = opentide_connectors::ConnectorError::Refused {
            status: None,
            platform: "elastic".into(),
            tenant: "siem".into(),
            message:
                "Elastic refused the rule preview on siem: POST /s/soc/api/x answered HTTP 400"
                    .into(),
            detail: Some("bad".into()),
        };
        let cause = "query_rejected: Elastic refused the rule preview on siem: \
                     POST /s/soc/api/x answered HTTP 400: bad";
        assert_eq!(
            Failed::from(ExecError::Rejected(elastic)),
            Failed::Unreachable(cause.into())
        );
        // An Elastic refusal with no excerpt is the message alone.
        let bare = opentide_connectors::ConnectorError::Refused {
            status: None,
            platform: "elastic".into(),
            tenant: "siem".into(),
            message: "m".into(),
            detail: None,
        };
        assert_eq!(
            Failed::from(ExecError::Rejected(bare)),
            Failed::Unreachable("query_rejected: m".into())
        );
        // Another error of Elastic's is its class.
        let down = opentide_connectors::ConnectorError::Refused {
            status: None,
            platform: "elastic".into(),
            tenant: "siem".into(),
            message: "m".into(),
            detail: Some("d".into()),
        };
        assert_eq!(
            Failed::from(ExecError::Connector(down)),
            Failed::Unreachable("failed".into())
        );
    }

    fn entry(reached_as: StatusStrategy) -> Entry {
        Entry {
            candidate: 0,
            rule: opentide_compile::backtest::RuleRef {
                uuid: "u".into(),
                name: "n".into(),
                path: "p".into(),
            },
            platform: PlatformId::Sentinel,
            tenant: "prod".into(),
            status: "PRODUCTION".into(),
            // The head's: a promotion's head is RELEASE.
            strategy: StatusStrategy::Release,
            reached_as,
            change: Change::Modified,
            disposition: Disposition::Retired,
        }
    }

    fn version(status: &str) -> Rule {
        let text =
            format!("name: R\nconfigurations:\n  sentinel:\n    status: {status}\n    query: q\n");
        let document = opentide_schema::node::load(&text).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    /// A version is compiled as released by **its own** status: a promotion's
    /// base (DEVELOPMENT) is compiled under PRODUCTION where its head
    /// (PRODUCTION) already is, whatever strategy the head has.
    #[test]
    fn each_version_is_compiled_under_its_own_status_strategy() {
        let owned = Statuses(
            vec![
                ("DEVELOPMENT".to_owned(), StatusStrategy::Preview),
                ("PRODUCTION".to_owned(), StatusStrategy::Release),
            ],
            None,
        );
        let measured_as_released = entry(StatusStrategy::Release);
        assert_eq!(
            released_as(&owned, &measured_as_released, &version("DEVELOPMENT")),
            Some("PRODUCTION"),
            "a PREVIEW base is compiled as released"
        );
        assert_eq!(
            released_as(&owned, &measured_as_released, &version("PRODUCTION")),
            None,
            "a RELEASE version already is"
        );
        // `--as-deployed` compiles each as its own status deploys it.
        assert_eq!(
            released_as(
                &owned,
                &entry(StatusStrategy::Preview),
                &version("DEVELOPMENT")
            ),
            None
        );
    }

    /// A tenant is its non-secret settings, resolved: the secret is told by
    /// the platform's own list of credential keys, whatever it is called
    /// (Google SecOps' is `credentials`, which no name guess would catch), so
    /// changing it keeps the identity and nothing of it is hashed; changing
    /// a setting, or the value a variable gives it, does not.
    #[test]
    fn a_secret_is_told_by_the_platforms_credential_keys_not_by_its_name() {
        let setup = |project: &str| {
            let Json::Object(object) = Json::object([
                ("project_id", Json::str(project)),
                ("region", Json::str("$REGION")),
                ("credentials", Json::str("$GCP_CREDENTIALS")),
            ]) else {
                unreachable!()
            };
            object
        };
        let identity = |project: &str, region: &str, credentials: &str| {
            identity_of(
                PlatformId::GoogleSecops,
                "soc",
                &setup(project),
                None,
                &Environment::from_pairs([("REGION", region), ("GCP_CREDENTIALS", credentials)]),
            )
        };
        let base = identity("p1", "eu", "{\"private_key\":\"one\"}");
        assert_eq!(base, identity("p1", "eu", "{\"private_key\":\"two\"}"));
        assert_ne!(base, identity("p2", "eu", "{\"private_key\":\"one\"}"));
        assert_ne!(base, identity("p1", "us", "{\"private_key\":\"one\"}"));
    }
}
