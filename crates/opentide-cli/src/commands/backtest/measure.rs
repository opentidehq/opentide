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
use opentide_compile::backtest::extract::{Extracted, Unsupported};
use opentide_compile::backtest::gate::{GateContext, grade};
use opentide_compile::backtest::{
    BacktestResult, Base, ExceptionRef, Measurement, ResolvedBudget, RuleFacts, SkipReason, Status,
    Window,
};
use opentide_compile::rule_query::rule_queries;
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Json, Owned, Rule, modifiers, preview};
use opentide_connectors::backtest::Backtester;
use opentide_connectors::backtest::cache::Cache;
use opentide_connectors::backtest::exec::{ExecError, ExecInput, execute};
use opentide_connectors::backtest::plan::{LabeledText, PlanInput, plan, shape_of};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::tenant::{Native, NativeWrite};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Registry, Tenant};
use opentide_core::LanguageId;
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
    /// Where measurements are kept.
    pub cache: &'a dyn Cache,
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

/// A tenant's connection, or why there is none.
struct Connection {
    tenant: Tenant,
    http: HttpClient,
    native_jobs: bool,
    /// Whether the credential may run a native plan that writes.
    credential_read_only: bool,
}

/// Why nothing was measured, as a result says it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Failed {
    /// The tenant could not be queried.
    Unreachable(String),
    /// There is no backtest of this.
    Unsupported(String),
    /// The run was interrupted.
    Interrupted,
}

impl From<ExecError> for Failed {
    fn from(error: ExecError) -> Self {
        match error {
            ExecError::Cancelled => Self::Interrupted,
            other => Self::Unreachable(other.reason().to_owned()),
        }
    }
}

/// The query language of a platform's rule query, when a replay reads one.
pub fn language_of(platform: PlatformId, language: Option<&str>) -> Option<LanguageId> {
    match platform {
        PlatformId::Sentinel | PlatformId::MicrosoftDefender => Some(LanguageId::Kql),
        PlatformId::Splunk => Some(LanguageId::Spl),
        PlatformId::Crowdstrike => Some(LanguageId::Cql),
        PlatformId::CarbonBlackCloud | PlatformId::Graylog => Some(LanguageId::Lucene),
        PlatformId::Exabeam => Some(LanguageId::Exabeam),
        PlatformId::GoogleSecops => Some(LanguageId::Yaral),
        PlatformId::Datadog => Some(LanguageId::Datadog),
        PlatformId::Elastic => match language {
            Some("esql") => Some(LanguageId::Esql),
            Some("eql") => Some(LanguageId::Eql),
            Some("lucene") => Some(LanguageId::Lucene),
            Some("kuery" | "kql") | None => Some(LanguageId::Kuery),
            Some(_) => None,
        },
        // SentinelOne's PowerQuery has no language of the engine's, and its
        // backtester reads none: a streaming rule is an estimate whatever the
        // shape of its query.
        PlatformId::SentinelOne => Some(LanguageId::Kql),
        PlatformId::Harfanglab | PlatformId::Sysdig | PlatformId::Bitdefender => None,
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
fn connect(shared: &Shared<'_>, platform: PlatformId, name: &str) -> Result<Connection, String> {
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
        Ok((tenant, http, backtest)) => Ok(Connection {
            tenant,
            http,
            native_jobs: backtest.native_jobs,
            credential_read_only: backtest.native(NativeWrite::Preview) != Native::Allowed,
        }),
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

/// One entry: its result.
async fn one(
    shared: &Shared<'_>,
    entry: &Entry,
    budget: &ResolvedBudget,
    connection: &Result<Connection, String>,
) -> BacktestResult {
    let candidate = &shared.selected.rules[entry.candidate];
    let window = shared.window;
    let mut context = GateContext {
        config_changed: shared.selected.config_changed,
        ..GateContext::default()
    };
    let mut measurement = Measurement::empty(*window);
    let mut base_measurement: Option<Measurement> = None;
    let mut cause: Option<String> = None;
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
                if is_unchanged(shared, entry, candidate) {
                    context.skip = Some(SkipReason::Unchanged);
                } else {
                    match measure_head(shared, entry, candidate, extracted, budget, connection)
                        .await
                    {
                        Ok(measured) => {
                            measurement = measured.measurement;
                            base_measurement = measured.base;
                        }
                        Err(Failed::Unreachable(text)) => {
                            context.unreachable = true;
                            cause = Some(text);
                        }
                        Err(Failed::Unsupported(text)) => {
                            context.unsupported = true;
                            cause = Some(text);
                        }
                        Err(Failed::Interrupted) => {
                            context.unreachable = true;
                            cause = Some("interrupted".to_owned());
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
    let mut graded = grade(&measurement, budget, base_measurement.as_ref(), &context);
    if graded.status == Status::Over
        && let Some(added) = pending(shared, facts.as_ref())
    {
        context.exception_pending = true;
        context.exception = Some(added);
        graded = grade(&measurement, budget, base_measurement.as_ref(), &context);
    }
    for note in &graded.notes {
        if !measurement.notes.contains(note) {
            measurement.notes.push(*note);
        }
    }
    BacktestResult {
        rule: entry.rule.clone(),
        platform: entry.platform,
        tenant: entry.tenant.clone(),
        base: base_measurement
            .as_ref()
            .filter(|base| base.fidelity.is_some())
            .and_then(|base| {
                Some(Base {
                    daily_mean: base.daily_mean(),
                    daily_peak: base.peak()?,
                })
            }),
        measurement,
        status: graded.status,
        level: graded.level,
        reason: graded.reason,
        budget: budget.clone(),
        breaches: graded.breaches,
        exception: graded.exception,
        samples: Vec::new(),
        cause,
    }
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

/// The exception the change adds that would cover this result: the head's
/// `backtest.toml` applies one to the rule, the trusted one does not.
fn pending(shared: &Shared<'_>, facts: Option<&RuleFacts>) -> Option<ExceptionRef> {
    let text = shared.selected.head_config.as_deref()?;
    super::config::adds_exception(text, shared.config, facts?, shared.now)
}

/// What a head measured, and its base when one was needed.
struct Measured {
    measurement: Measurement,
    base: Option<Measurement>,
}

/// The head, and then the base when the head is over budget (for
/// grandfathering) or `max_increase` applies.
async fn measure_head(
    shared: &Shared<'_>,
    entry: &Entry,
    candidate: &Candidate,
    extracted: &Extracted,
    budget: &ResolvedBudget,
    connection: &Result<Connection, String>,
) -> Result<Measured, Failed> {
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
        .ok_or_else(|| Failed::Unsupported(format!("{} has no backtest yet", entry.platform)))?;
    let measurement = measure_rule(shared, entry, head, extracted, backtester, connection).await?;
    let wanted = !shared.args.no_base
        && candidate.change == Change::Modified
        && (budget.max_increase.is_some() || over_budget(&measurement, budget));
    let Some(base_rule) = candidate.base.as_ref().filter(|_| wanted) else {
        return Ok(Measured {
            measurement,
            base: None,
        });
    };
    // The base's own schedule and alert model, from the block the deploy sent.
    let key = PlatformKey::from(entry.platform);
    let setup = connection_setup(shared, entry);
    let base_block = base::sent_block(
        modifiers::of_platform(&shared.owned.config, &key),
        &key,
        base_rule,
        &entry.tenant,
    );
    let base_extracted = base_block.and_then(|block| {
        opentide_compile::backtest::extract::extract(entry.platform, &block, &setup).ok()
    });
    let base = match base_extracted {
        // A base that cannot be measured is no base: nothing is grandfathered
        // and `max_increase` is not checked.
        Some(base_extracted) => measure_rule(
            shared,
            entry,
            base_rule,
            &base_extracted,
            backtester,
            connection,
        )
        .await
        .ok(),
        None => None,
    };
    Ok(Measured { measurement, base })
}

/// Whether the head alone is over the budget's limits.
fn over_budget(measurement: &Measurement, budget: &ResolvedBudget) -> bool {
    measurement.daily_mean() > budget.daily_mean
        || measurement
            .peak()
            .is_some_and(|peak| u64::from(peak.alerts) > budget.daily_peak)
}

/// The tenant's `setup`, for an extraction.
fn connection_setup(shared: &Shared<'_>, entry: &Entry) -> Json {
    let key = PlatformKey::from(entry.platform);
    opentide_compile::plan::tenants(&shared.owned.config, &key)
        .iter()
        .find(|table| table.name == entry.tenant)
        .map_or(Json::Null, |table| table.setup.clone())
}

/// What a rule version is planned from: the rule as the deploy sends it to the
/// tenant, compiled as released, and its query texts.
struct Prepared {
    compiled: Json,
    texts: Vec<LabeledText>,
    language: LanguageId,
}

/// `rule` as the tenant is sent it, compiled as released, with its queries.
fn prepare(shared: &Shared<'_>, entry: &Entry, rule: &Rule) -> Result<Prepared, Failed> {
    let key = PlatformKey::from(entry.platform);
    let compile_cx = shared.owned.context(shared.workspace.index());
    let sent = modifiers::rule_for_tenant(
        modifiers::of_platform(&shared.owned.config, &key),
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
    // As released: a rule in a PREVIEW status is compiled as a RELEASE one.
    let released = match released_status(shared.owned) {
        Some(status)
            if entry.reached_as == StatusStrategy::Release
                && entry.strategy != StatusStrategy::Release =>
        {
            modifiers::with_status(&sent, &key, status)
        }
        _ => sent.clone().into_owned(),
    };
    let compiled = preview::compile_tenant(
        &compile_cx,
        entry.platform,
        &released,
        &entry.tenant,
        &preview::Inputs::dry_run(None),
    )
    .map_err(|error| {
        Failed::Unreachable(format!(
            "the rule does not compile for the tenant: {}",
            error.reason
        ))
    })?;
    let queries = rule_queries(&sent, entry.platform.as_str())
        .map_err(|error| Failed::Unsupported(error.to_string()))?;
    let language = queries
        .first()
        .and_then(|query| language_of(entry.platform, query.language.as_deref()))
        .ok_or_else(|| {
            Failed::Unsupported(format!(
                "{} has no query language a backtest replays yet",
                entry.platform
            ))
        })?;
    let texts = queries
        .iter()
        .map(|query| LabeledText {
            label: query.label.clone(),
            text: query.text_for(&entry.tenant),
        })
        .collect();
    Ok(Prepared {
        compiled,
        texts,
        language,
    })
}

/// One rule version measured on the tenant: compiled as released, planned and
/// executed.
async fn measure_rule(
    shared: &Shared<'_>,
    entry: &Entry,
    rule: &Rule,
    extracted: &Extracted,
    backtester: &dyn Backtester,
    connection: &Connection,
) -> Result<Measurement, Failed> {
    let Prepared {
        compiled,
        texts,
        language,
    } = prepare(shared, entry, rule)?;
    let cancel = shared.cancel;
    let cx = TenantContext {
        tenant: &connection.tenant,
        http: &connection.http,
        cancel,
    };
    let retention = backtester.retention(cx).await.map_err(failed_connector)?;
    let shape = shape_of(
        language,
        &texts
            .iter()
            .map(|text| text.text.clone())
            .collect::<Vec<_>>(),
    );
    let input = PlanInput {
        extracted,
        queries: &texts,
        language,
        shape,
        compiled: &compiled,
        rule_uuid: &entry.rule.uuid,
        window: shared.window,
        now: shared.now,
        limits: backtester.limits(),
        max_queries_per_rule: shared.config.backtest.max_queries_per_rule,
        phases: shared.request.phases,
        retention,
        native_allowed: native_allowed(entry.platform, connection),
    };
    let planned = plan(&input).map_err(|error| Failed::Unreachable(error.to_string()))?;
    let budget = shared
        .deadline
        .map(|deadline| deadline.saturating_duration_since(Instant::now()));
    execute(
        backtester,
        cx,
        &planned,
        ExecInput {
            extracted,
            window: shared.window,
            budget,
            cache: shared.cache,
        },
    )
    .await
    .map_err(Failed::from)
}

/// A connector error before any query: the tenant is unreachable.
fn failed_connector(error: ConnectorError) -> Failed {
    Failed::from(ExecError::Connector(error))
}

/// The first status a RELEASE run deploys.
fn released_status(owned: &Owned) -> Option<&str> {
    owned
        .statuses
        .0
        .iter()
        .find(|(_, strategy)| *strategy == StatusStrategy::Release)
        .map(|(name, _)| name.as_str())
}

/// Whether the vendor's own replay may run with this credential: Elastic's
/// preview writes, a Datadog job needs `native_jobs`; every other platform's
/// native replay is a read.
fn native_allowed(platform: PlatformId, connection: &Connection) -> bool {
    match platform {
        PlatformId::Elastic => !connection.credential_read_only,
        PlatformId::Datadog => connection.native_jobs && !connection.credential_read_only,
        _ => true,
    }
}

/// What [`Unsupported`] says in a plan's words.
pub fn unsupported_text(reason: &Unsupported) -> String {
    reason.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every platform with a backtest has a language a replay reads, Elastic's
    /// by the rule's own; the three with none have not.
    #[test]
    fn each_platform_has_the_language_of_its_queries() {
        let language = |platform, own| language_of(platform, own);
        assert_eq!(language(PlatformId::Sentinel, None), Some(LanguageId::Kql));
        assert_eq!(
            language(PlatformId::MicrosoftDefender, None),
            Some(LanguageId::Kql)
        );
        assert_eq!(language(PlatformId::Splunk, None), Some(LanguageId::Spl));
        assert_eq!(
            language(PlatformId::Crowdstrike, None),
            Some(LanguageId::Cql)
        );
        assert_eq!(
            language(PlatformId::CarbonBlackCloud, None),
            Some(LanguageId::Lucene)
        );
        assert_eq!(
            language(PlatformId::Graylog, None),
            Some(LanguageId::Lucene)
        );
        assert_eq!(
            language(PlatformId::Exabeam, None),
            Some(LanguageId::Exabeam)
        );
        assert_eq!(
            language(PlatformId::GoogleSecops, None),
            Some(LanguageId::Yaral)
        );
        assert_eq!(
            language(PlatformId::Datadog, None),
            Some(LanguageId::Datadog)
        );
        assert_eq!(
            language(PlatformId::SentinelOne, None),
            Some(LanguageId::Kql)
        );
        for platform in [
            PlatformId::Harfanglab,
            PlatformId::Sysdig,
            PlatformId::Bitdefender,
        ] {
            assert_eq!(language(platform, None), None, "{platform}");
        }
    }

    #[test]
    fn elastic_follows_the_language_of_the_rule() {
        let elastic = |own| language_of(PlatformId::Elastic, own);
        assert_eq!(elastic(Some("esql")), Some(LanguageId::Esql));
        assert_eq!(elastic(Some("eql")), Some(LanguageId::Eql));
        assert_eq!(elastic(Some("lucene")), Some(LanguageId::Lucene));
        assert_eq!(elastic(Some("kuery")), Some(LanguageId::Kuery));
        assert_eq!(elastic(Some("kql")), Some(LanguageId::Kuery));
        assert_eq!(elastic(None), Some(LanguageId::Kuery));
        assert_eq!(elastic(Some("sql")), None);
    }

    /// An error of the tenant is `unreachable` with the class of the error, a
    /// Ctrl-C is no result.
    #[test]
    fn an_execution_error_is_a_class_never_the_vendors_words() {
        assert_eq!(Failed::from(ExecError::Cancelled), Failed::Interrupted);
        let refused = ConnectorError::Refused {
            platform: "sentinel".into(),
            tenant: "prod".into(),
            message: "no".into(),
            detail: Some("vendor words".into()),
        };
        assert_eq!(
            Failed::from(ExecError::Rejected(refused)),
            Failed::Unreachable("query_rejected".into())
        );
    }
}
