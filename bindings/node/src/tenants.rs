//! The facade's tenant operations (feature `connectors`; UC-5.3b, #838):
//! [`TenantConfig`], [`Connection`] and [`Canceller`], one to one, as the
//! Python SDK has them (UC-5.2b).
//!
//! `Connection.open` is synchronous, as the facade's is: it resolves the
//! tenant's credentials and builds its client, and sends nothing. `query`,
//! `validateQuery` and `deploy` are the facade's `async fn`s: each returns a
//! `Promise` at once and runs the operation on a tokio runtime of this addon,
//! started by the first operation (never when Node loads the addon), so
//! Node's event loop keeps running; the result comes back on Node's thread
//! through the promise's deferred. A failure rejects the promise with an
//! `Error` whose `code` is the facade's code and whose `detail` is the
//! vendor's words, as a synchronous call throws.

use std::cell::Cell;
use std::collections::HashMap;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::Poll;
use std::time::Duration;

use napi::bindgen_prelude::{
    Either, FnArgs, Function, FunctionRef, JsObjectValue, Object, ObjectRef, Uint8Array, Unknown,
};
use napi::{Env, JsDate};
use napi_derive::napi;
use opentide::connectors::{
    self, DEFAULT_LIMIT, DEFAULT_QUERY_TIMEOUT, DeployRequest, Operation, QueryOutcome,
    QueryRequest, TimeWindow, Timestamp,
};
use serde::Serialize;

use crate::backtest::{self, BacktestOptions};
use crate::{Failure, parse, throw};

/// How far back `query` searches when it is given no `start`: the Python
/// SDK's default (`DEFAULT_SINCE`), 24 hours.
const QUERY_SINCE: Duration = Duration::from_hours(24);

/// A tenant as the workspace configures it (`Workspace.tenants`), or as code
/// configures it: its platform, its name and its `setup`, whose `$NAME`
/// credentials are read when it connects. Its setup's values never leave it.
#[napi]
pub struct TenantConfig {
    inner: connectors::TenantConfig,
}

impl From<connectors::TenantConfig> for TenantConfig {
    fn from(inner: connectors::TenantConfig) -> Self {
        Self { inner }
    }
}

#[napi]
impl TenantConfig {
    /// The tenant `name` of `platform` with its `setup`: each key and its
    /// value, a `$NAME` value read from the environment when it connects
    /// (`{ url: 'https://s1.example', api_token: '$S1_API_TOKEN' }`).
    #[napi(catch_unwind, constructor)]
    pub fn new(platform: String, name: String, setup: HashMap<String, String>) -> Self {
        Self {
            inner: connectors::TenantConfig::new(platform, name, setup),
        }
    }

    /// The platform's identifier (`splunk`, `sentinel_one`).
    #[napi(catch_unwind, getter)]
    pub fn platform(&self) -> String {
        self.inner.platform().to_owned()
    }

    /// The tenant's name.
    #[napi(catch_unwind, getter)]
    pub fn name(&self) -> String {
        self.inner.name().to_owned()
    }

    /// The keys of its `setup`, in name order; never their values.
    #[napi(catch_unwind, getter)]
    pub fn setup_keys(&self) -> Vec<String> {
        self.inner.setup_keys().map(str::to_owned).collect()
    }
}

/// What a platform's connector can do: `Connection.deploy`,
/// `Connection.validateQuery` (`validate query --live`) and
/// `Connection.query` (`opentide query`).
#[napi(object)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Capabilities {
    /// `Connection.deploy`.
    pub deploy: bool,
    /// `Connection.validateQuery`.
    pub live_validation: bool,
    /// `Connection.query`.
    pub query: bool,
}

impl From<connectors::Capabilities> for Capabilities {
    fn from(capabilities: connectors::Capabilities) -> Self {
        Self {
            deploy: capabilities.deploy,
            live_validation: capabilities.live_validation,
            query: capabilities.query,
        }
    }
}

/// The platforms with a connector, in the order opentide lists them.
#[napi(catch_unwind)]
pub fn platforms() -> Vec<String> {
    connectors::platforms()
        .into_iter()
        .map(str::to_owned)
        .collect()
}

/// What the connector of `platform` can do; `null` for a platform without
/// one.
#[napi(catch_unwind)]
pub fn capabilities(platform: String) -> Option<Capabilities> {
    connectors::capabilities(&platform).map(Capabilities::from)
}

/// How `Connection.open` reaches a tenant.
#[napi(object)]
#[derive(Debug, Clone, Default)]
pub struct ConnectOptions {
    /// Replaces the process's environment for the tenant's `$NAME`
    /// credentials, its CA bundles (`SSL_CERT_FILE`, ...) and its proxies
    /// (`HTTPS_PROXY`, `NO_PROXY`, ...).
    pub environment: Option<HashMap<String, String>>,
    /// The proxy every request goes through, before the environment's.
    pub proxy: Option<String>,
    /// How long, in seconds, the tenant may take to answer a read (Elastic,
    /// Splunk, Carbon Black Cloud, Sentinel, Google SecOps); default 120. A
    /// deploy waits as long as `opentide deploy` does, whatever this is.
    pub timeout: Option<f64>,
}

/// What `query` and `validateQuery` run: `opentide query`'s options, and
/// the signal that aborts the one operation.
#[napi(object, object_to_js = false)]
pub struct QueryOptions<'a> {
    /// The query's language (`kql`, `esql`, `s1ql`); empty or unset takes the
    /// platform's first.
    pub language: Option<String>,
    /// Where the search starts: a `Date` or an RFC 3339 instant
    /// (`2026-11-12T09:00:00Z`). Default: 24 hours before `end` for `query`,
    /// the minute before `end` for `validateQuery`.
    #[napi(ts_type = "Date | string")]
    pub start: Option<Either<JsDate<'a>, String>>,
    /// Where the search ends: a `Date` or an RFC 3339 instant. Default: now.
    #[napi(ts_type = "Date | string")]
    pub end: Option<Either<JsDate<'a>, String>>,
    /// The most rows to return, 1 to 5000 (default 100); `truncated` says
    /// there were more. Anything else rejects with `usage_invalid_value`.
    pub limit: Option<f64>,
    /// The Elastic indices, the HarfangLab telemetry source or the
    /// CrowdStrike repository.
    pub index: Option<Vec<String>>,
    /// Elastic's data view.
    pub data_view: Option<String>,
    /// How long, in seconds, an asynchronous search may run (default 120).
    pub timeout: Option<f64>,
    /// Aborts this operation alone: when it aborts, the promise rejects with
    /// the code `interrupted` and the search is stopped on the tenant where
    /// the API allows it; the connection's other operations run on. A signal
    /// already aborted rejects at once. (`Connection.canceller` cancels
    /// every operation of the connection.)
    #[napi(ts_type = "AbortSignal")]
    pub signal: Option<Object<'a>>,
}

/// `deploy`'s options: the signal that aborts it, and a Sysdig rule's
/// runtime policies.
#[napi(object, object_to_js = false)]
pub struct DeployOptions<'a> {
    /// Aborts this deploy alone, as `QueryOptions.signal` does a query. A
    /// deploy aborted after the tenant received it may have been applied.
    #[napi(ts_type = "AbortSignal")]
    pub signal: Option<Object<'a>>,
    /// A Sysdig rule's runtime policies, Sysdig policy ids as numbers (a
    /// plan entry's `policies`) or decimal text; unset, the tenant's for the
    /// rule's source, as `opentide deploy` takes them. A policy name, or a
    /// number that is not a whole id, fails the rule with
    /// `sysdig_policy_id`.
    pub policies: Option<Vec<Either<f64, String>>>,
}

/// A policy of [`DeployOptions::policies`] as the connector reads it: a
/// whole number as its canonical decimal text, text as it is. A number that
/// is not whole, or not a safe integer, keeps a form the connector refuses
/// (`sysdig_policy_id`), never a rounded id.
fn policy_id_text(policy: Either<f64, String>) -> String {
    const SAFE: f64 = 9_007_199_254_740_991.0;
    match policy {
        Either::A(number) if number.fract() == 0.0 && number.abs() <= SAFE => {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "a whole number within JavaScript's safe integers fits in i64"
            )]
            let id = number as i64;
            id.to_string()
        }
        // Rust's `Debug` keeps a fraction or an exponent (`9007199254740994.0`,
        // `1e300`), which is never an id's canonical text: a number past
        // 2^53 may already be rounded, so it is refused, not sent as another id.
        Either::A(number) => format!("{number:?}"),
        Either::B(text) => text,
    }
}

/// `QueryOptions` read on Node's thread: what the request is built from.
#[derive(Debug, Clone, Default)]
struct Settings {
    language: Option<String>,
    start: Option<Timestamp>,
    end: Option<Timestamp>,
    limit: Option<usize>,
    index: Option<Vec<String>>,
    data_view: Option<String>,
    timeout: Option<f64>,
}

/// Cancels a connection's operations: the one running rejects with the code
/// `interrupted`, and so does every later one.
#[napi]
pub struct Canceller {
    inner: connectors::Canceller,
}

#[napi]
impl Canceller {
    /// Cancels.
    #[napi(catch_unwind)]
    pub fn cancel(&self) {
        self.inner.cancel();
    }

    /// Whether `cancel` was called.
    #[napi(catch_unwind, getter)]
    pub fn is_cancelled(&self) -> bool {
        self.inner.is_cancelled()
    }
}

/// One tenant's client, built from that tenant's own settings (TLS, CA
/// bundle, proxy, timeout, credentials). Secrets never reach a message.
///
/// `query`, `validateQuery` and `deploy` return promises: each operation
/// runs off Node's thread, so one connection serves many at once.
#[napi]
pub struct Connection {
    inner: Arc<connectors::Connection>,
}

#[napi]
impl Connection {
    /// Connects to `tenant`: resolves its credentials and builds its client.
    /// Nothing is sent until an operation runs. Throws `credential_unset`
    /// (naming the variable), `tenant_setup_invalid`,
    /// `operation_unsupported` (a platform without a connector) or
    /// `usage_invalid_value` (a timeout that is not a number of seconds).
    #[napi(catch_unwind, factory)]
    pub fn open(
        env: &Env,
        tenant: &TenantConfig,
        options: Option<ConnectOptions>,
    ) -> napi::Result<Self> {
        open(tenant, options).map_err(|failure| throw(*env, failure))
    }

    /// The platform's identifier.
    #[napi(catch_unwind, getter)]
    pub fn platform(&self) -> String {
        self.inner.platform().to_owned()
    }

    /// The tenant's name.
    #[napi(catch_unwind, getter)]
    pub fn tenant(&self) -> String {
        self.inner.tenant().to_owned()
    }

    /// What this tenant's connector can do.
    #[napi(catch_unwind, getter)]
    pub fn capabilities(&self) -> Capabilities {
        self.inner.capabilities().into()
    }

    /// A handle that cancels this connection's operations from elsewhere (a
    /// signal handler, a timer).
    #[napi(catch_unwind)]
    pub fn canceller(&self) -> Canceller {
        Canceller {
            inner: self.inner.canceller(),
        }
    }

    /// Runs `text` on the tenant (`opentide query`) and resolves to at most
    /// `limit` rows. Nothing is saved on the tenant. Rejects with
    /// `tenant_refused` (the vendor's words in `detail`), `query_timed_out`,
    /// `tenant_unreachable`, `authentication_failed`, `interrupted`,
    /// `operation_unsupported`, ...
    #[napi(catch_unwind, ts_return_type = "Promise<QueryResult>")]
    pub fn query<'env>(
        &self,
        env: &'env Env,
        text: String,
        options: Option<QueryOptions<'env>>,
    ) -> napi::Result<Object<'env>> {
        let (settings, signal) = read_options(options);
        let abort = listen(*env, signal);
        let work = settings
            .and_then(|settings| request(text, settings, Since::Day))
            .map(|request| run_query(Arc::clone(&self.inner), request));
        promise(env, work, abort)
    }

    /// Checks `text` on the tenant (`opentide validate query --live`): by
    /// default a search for one row over the minute before now. Resolves for
    /// a query the tenant accepts; rejects with `tenant_refused` for one it
    /// refuses, and with `operation_unsupported` on a platform that cannot
    /// check a query live (CrowdStrike, HarfangLab, Sysdig).
    #[napi(catch_unwind, ts_return_type = "Promise<LiveCheck>")]
    pub fn validate_query<'env>(
        &self,
        env: &'env Env,
        text: String,
        options: Option<QueryOptions<'env>>,
    ) -> napi::Result<Object<'env>> {
        let (settings, signal) = read_options(options);
        let abort = listen(*env, signal);
        let work = settings
            .and_then(|settings| request(text, settings, Since::Minute))
            .map(|request| run_check(Arc::clone(&self.inner), request));
        promise(env, work, abort)
    }

    /// Measures `rule` (a rule document: YAML text, or an object) on the
    /// tenant (`opentide backtest`) and resolves to the result's document
    /// (`BacktestResult`): counts, never rows, graded against the budget
    /// given or the bundled one. Read-only. A tenant that answers part of the
    /// way is a result (`incomplete`, `unreachable`), never a rejection.
    /// Rejects with `authentication_failed`, `tenant_unreachable`,
    /// `tenant_refused` (the vendor's words in `detail`), `interrupted`,
    /// `operation_unsupported`, `usage_invalid_value`, ... `options.signal`
    /// aborts it.
    #[napi(catch_unwind, ts_return_type = "Promise<BacktestResult>")]
    pub fn backtest<'env>(
        &self,
        env: &'env Env,
        #[napi(ts_arg_type = "string | object")] rule_document: Either<String, Object<'env>>,
        options: Option<BacktestOptions<'env>>,
    ) -> napi::Result<Object<'env>> {
        let (given, signal) = backtest::given(options);
        let abort = listen(*env, signal);
        // The signal cancels the backtest instead of dropping it: it runs the
        // platform's cleanup (a Datadog job's cancel and delete) before the
        // promise rejects.
        let cancel = opentide::backtest::BacktestCancel::new();
        let work = backtest::rule(*env, rule_document, given.path.as_deref())
            .and_then(|rule| Ok((rule, given.options()?)))
            .map(|(rule, options)| {
                run_backtest(Arc::clone(&self.inner), rule, options, cancel.clone())
            });
        promise_with(env, work, abort, Some(cancel), |env, text: String| {
            parse(env, &text)
        })
    }

    /// Applies `operation` to the rule `ruleId` on the tenant, sending `body`
    /// (the request `opentide deploy` compiles for this tenant) as its
    /// bytes, and resolves to the platform's identifier of the rule. Rejects
    /// with `tenant_refused` and the other codes of `query`. A `delete`
    /// takes no body (`null`), but on HarfangLab, whose body names the
    /// rule's kind (`{"kind": "Sigma"}`); the
    /// other operations reject without one (`usage_invalid_value`).
    /// `options.signal` aborts it.
    #[napi(catch_unwind, ts_return_type = "Promise<DeployOutcome>")]
    pub fn deploy<'env>(
        &self,
        env: &'env Env,
        rule_id: String,
        #[napi(ts_arg_type = "'create' | 'update' | 'disable' | 'delete'")] operation: String,
        body: Option<Either<String, Uint8Array>>,
        options: Option<DeployOptions<'env>>,
    ) -> napi::Result<Object<'env>> {
        let body = body.map(|body| match body {
            Either::A(text) => text.into_bytes(),
            Either::B(bytes) => bytes.to_vec(),
        });
        let (signal, policies) =
            options.map_or((None, None), |options| (options.signal, options.policies));
        let policies = policies.map(|policies| policies.into_iter().map(policy_id_text).collect());
        let abort = listen(*env, signal);
        let work = deploy_request(rule_id, &operation, body)
            .map(|request| run_deploy(Arc::clone(&self.inner), request.with_policies(policies)));
        promise(env, work, abort)
    }
}

/// A column of a query's rows.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct QueryColumn {
    /// Its name (`process.name`).
    pub name: String,
    /// The vendor's type name; `null` when the platform names none.
    #[napi(js_name = "type")]
    #[serde(rename = "type")]
    pub kind: Option<String>,
}

/// What `query` resolves to.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct QueryResult {
    /// The columns, in order.
    pub columns: Vec<QueryColumn>,
    /// The rows, at most the request's `limit`: each an object of its
    /// columns in the order they came.
    #[napi(ts_type = "Array<Record<string, any>>")]
    pub rows: Vec<connectors::Row>,
    /// More rows matched than the limit let through.
    pub truncated: bool,
    /// The platform stopped early and says the rows are incomplete.
    pub partial: bool,
    /// The platform's reservations about the result.
    pub warnings: Vec<String>,
    /// The platform's id of the search (CrowdStrike's job id).
    pub vendor_query_id: Option<String>,
    /// What was sent, when the connector changed the query (a limit it
    /// added).
    pub sent: Option<String>,
    /// The language the connector used.
    pub language: Option<String>,
}

impl From<QueryOutcome> for QueryResult {
    fn from(outcome: QueryOutcome) -> Self {
        Self {
            columns: outcome
                .columns
                .into_iter()
                .map(|column| QueryColumn {
                    name: column.name,
                    kind: column.kind,
                })
                .collect(),
            rows: outcome.rows,
            truncated: outcome.truncated,
            partial: !outcome.completeness.is_complete(),
            warnings: outcome.warnings,
            vendor_query_id: outcome.vendor_query_id,
            sent: outcome.sent,
            language: outcome.language,
        }
    }
}

/// What `validateQuery` resolves to, for a query the tenant accepted.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct LiveCheck {
    /// The search's answer, when the check ran one.
    pub result: Option<QueryResult>,
    /// Why validation still fails the query (Defender's required columns).
    pub errors: Vec<String>,
    /// The tenant's reservations about the verdict.
    pub warnings: Vec<String>,
}

impl From<connectors::LiveCheck> for LiveCheck {
    fn from(check: connectors::LiveCheck) -> Self {
        Self {
            result: check.result.map(QueryResult::from),
            errors: check.errors,
            warnings: check.warnings,
        }
    }
}

/// What `deploy` resolves to.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DeployOutcome {
    /// The platform's identifier of the rule, which a deploy keeps in its
    /// deployment state.
    pub remote_id: Option<String>,
    /// What was done.
    #[napi(ts_type = "'create' | 'update' | 'disable' | 'delete'")]
    pub operation: String,
    /// What the deploy raised without failing: the rule is deployed, and
    /// these say what to check, as `opentide deploy` warns of them.
    pub warnings: Vec<DeployWarning>,
    /// What the deploy did, as the events `opentide deploy` logs at info
    /// level (`sysdig_rule_created`): nothing to act on.
    pub events: Vec<DeployEvent>,
}

/// Something a deploy did: the event's name and its fields, in order.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DeployEvent {
    /// The event's name, as `opentide deploy` logs it (`sysdig_rule_created`).
    pub name: String,
    /// Its fields, in order, as `[key, value]` pairs.
    #[napi(ts_type = "Array<[string, string]>")]
    pub fields: Vec<Vec<String>>,
}

/// A warning a deploy raised: the rule is deployed, with something to check.
#[napi(
    object,
    object_to_js = false,
    object_from_js = false,
    use_nullable = true
)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DeployWarning {
    /// The event `opentide deploy` logs it as (`sysdig_rule_recreated`).
    pub code: String,
    /// What happened.
    pub message: String,
    /// Whether it raises the run's warnings, as `opentide deploy` ends with
    /// its warnings exit code; `false` for one that only says what was done
    /// (`splunk_alert_deleted`).
    pub raised: bool,
}

impl From<connectors::DeployOutcome> for DeployOutcome {
    fn from(outcome: connectors::DeployOutcome) -> Self {
        Self {
            remote_id: outcome.remote_id,
            operation: operation_name(outcome.operation).to_owned(),
            warnings: outcome
                .warnings
                .into_iter()
                .map(|warning| DeployWarning {
                    code: warning.code,
                    message: warning.message,
                    raised: warning.raised,
                })
                .collect(),
            events: outcome
                .events
                .into_iter()
                .map(|event| DeployEvent {
                    name: event.name,
                    fields: event
                        .fields
                        .into_iter()
                        .map(|(key, value)| vec![key, value])
                        .collect(),
                })
                .collect(),
        }
    }
}

/// `Connection.open`'s connection.
fn open(tenant: &TenantConfig, options: Option<ConnectOptions>) -> Result<Connection, Failure> {
    let options = options.unwrap_or_default();
    let mut connect = connectors::ConnectOptions::default();
    if let Some(vars) = options.environment {
        connect = connect.environment(vars);
    }
    if let Some(proxy) = options.proxy {
        connect = connect.proxy(proxy);
    }
    if let Some(seconds) = options.timeout {
        connect = connect.timeout(duration("timeout", seconds)?);
    }
    let inner = connectors::Connection::open(&tenant.inner, &connect)?;
    Ok(Connection {
        inner: Arc::new(inner),
    })
}

async fn run_query(
    connection: Arc<connectors::Connection>,
    request: QueryRequest,
) -> Result<QueryResult, Failure> {
    Ok(connection.query(&request).await?.into())
}

async fn run_check(
    connection: Arc<connectors::Connection>,
    request: QueryRequest,
) -> Result<LiveCheck, Failure> {
    Ok(connection.validate_query(&request).await?.into())
}

async fn run_backtest(
    connection: Arc<connectors::Connection>,
    rule: opentide::backtest::Rule,
    options: opentide::backtest::BacktestOptions,
    cancel: opentide::backtest::BacktestCancel,
) -> Result<String, Failure> {
    Ok(connection
        .backtest_until(&rule, &options, &cancel)
        .await?
        .to_text_with_jobs())
}

async fn run_deploy(
    connection: Arc<connectors::Connection>,
    request: DeployRequest,
) -> Result<DeployOutcome, Failure> {
    Ok(connection.deploy(&request).await?.into())
}

/// What settles a promise, on Node's thread: the document, or the error.
type Resolver = Box<dyn FnOnce(Env) -> napi::Result<Unknown<'static>> + Send>;

/// A promise of `work`'s document: `work` runs on the SDK's runtime, until
/// `abort` says to stop waiting, and the promise settles on Node's thread. A
/// request that does not convert, a signal that is not one, a signal already
/// aborted, or a runtime that does not start, rejects it.
fn promise<T, F>(
    env: &Env,
    work: Result<F, Failure>,
    listening: Result<Listening, Failure>,
) -> napi::Result<Object<'_>>
where
    T: Serialize + Send + 'static,
    F: Future<Output = Result<T, Failure>> + Send + 'static,
{
    promise_with(env, work, listening, None, |env, document: T| {
        env.to_js_value(&document)
    })
}

/// [`promise`] for a document that is not a `Serialize` value of its own: the
/// outcome of `work` becomes the promise's value through `convert`, on
/// Node's thread (a text through `JSON.parse`, which keeps its key order).
fn promise_with<T, F, C>(
    env: &Env,
    work: Result<F, Failure>,
    listening: Result<Listening, Failure>,
    cleaning_up: Option<opentide::backtest::BacktestCancel>,
    convert: C,
) -> napi::Result<Object<'_>>
where
    T: Send + 'static,
    F: Future<Output = Result<T, Failure>> + Send + 'static,
    C: FnOnce(Env, T) -> napi::Result<Unknown<'static>> + Send + 'static,
{
    let (deferred, promise) = env.create_deferred::<Unknown<'static>, Resolver>()?;
    let (abort, detach) = parts(listening);
    // Boxed: the deferred's type, whose document borrows from no `Env`, is
    // then out of sight of the spawned future's `Send` check, which cannot
    // prove a higher-ranked lifetime (rust-lang/rust#110338).
    let settle: Box<dyn FnOnce(Result<T, Failure>) + Send> = Box::new(move |outcome| {
        deferred.resolve(Box::new(move |env| {
            if let Some(detach) = detach {
                // The outcome stands even if the listener does not come off.
                detach.detach(env).ok();
            }
            match outcome {
                Ok(document) => convert(env, document),
                Err(failure) => Err(throw(env, failure)),
            }
        }));
    });
    // An operation that cleans up after itself is not dropped when its
    // signal aborts: the signal cancels it, and it settles when it is done.
    let ready = match cleaning_up {
        Some(cancel) => cleaning(work, abort, cancel).map(|work| Box::pin(work) as Pinned<T>),
        None => ready(work, abort).map(|work| Box::pin(work) as Pinned<T>),
    }
    .and_then(|work| Ok((runtime()?, work)));
    match ready {
        Ok((runtime, work)) => {
            runtime.spawn(async move { settle(work.await) });
        }
        Err(failure) => settle(Err(failure)),
    }
    Ok(promise)
}

/// What waits for an operation's signal, and what takes the listener off it
/// when the operation settles.
fn parts(listening: Result<Listening, Failure>) -> (Result<Abort, Failure>, Option<Detach>) {
    match listening {
        Ok(listening) => (Ok(listening.abort), listening.detach),
        Err(failure) => (Err(failure), None),
    }
}

/// `work` as it runs until its signal aborts it; the failure that rejects the
/// promise at once instead: a request that does not convert, a signal that is
/// not one, or one already aborted.
fn ready<T, F>(
    work: Result<F, Failure>,
    abort: Result<Abort, Failure>,
) -> Result<impl Future<Output = Result<T, Failure>>, Failure>
where
    F: Future<Output = Result<T, Failure>>,
{
    let work = work?;
    match abort? {
        Abort::Already => Err(interrupted()),
        abort => Ok(abortable(work, abort)),
    }
}

/// An operation's future, pinned.
type Pinned<T> = Pin<Box<dyn Future<Output = Result<T, Failure>> + Send>>;

/// [`ready`] for an operation that cleans up after itself (a backtest): the
/// signal's `abort` fires `cancel` and the operation runs on, to its end,
/// instead of being dropped, so what it started on the tenant (a Datadog job)
/// is cancelled and deleted before the promise settles.
fn cleaning<T, F>(
    work: Result<F, Failure>,
    abort: Result<Abort, Failure>,
    cancel: opentide::backtest::BacktestCancel,
) -> Result<impl Future<Output = Result<T, Failure>>, Failure>
where
    F: Future<Output = Result<T, Failure>>,
{
    let work = work?;
    let mut receiver = match abort? {
        Abort::Already => return Err(interrupted()),
        Abort::Never => None,
        Abort::On(receiver) => Some(receiver),
    };
    let mut work = Box::pin(work);
    Ok(std::future::poll_fn(move |cx| {
        if let Some(signal) = receiver.as_mut() {
            match Pin::new(signal).poll(cx) {
                Poll::Ready(Ok(())) => {
                    cancel.cancel();
                    receiver = None;
                }
                // The listener is gone (the signal was collected): it never aborts.
                Poll::Ready(Err(_)) => receiver = None,
                Poll::Pending => {}
            }
        }
        work.as_mut().poll(cx)
    }))
}

/// Whether, and when, an operation stops waiting: its `AbortSignal`.
#[derive(Debug)]
enum Abort {
    /// No signal.
    Never,
    /// The signal had aborted before the call.
    Already,
    /// The signal's `abort` event sends on this channel.
    On(tokio::sync::oneshot::Receiver<()>),
}

/// The rejection of an aborted operation: the code a cancelled connection's
/// operations reject with.
fn interrupted() -> Failure {
    Failure::new(
        "interrupted",
        "interrupted: the operation's AbortSignal aborted it".to_owned(),
    )
}

/// An `abort` listener: its arguments are not read.
type Listener<'a> = Function<'a, (), ()>;

/// `signal.addEventListener('abort', listener, { once: true })`.
type AddListener<'a> = Function<'a, FnArgs<(&'a str, Listener<'a>, Object<'a>)>, Unknown<'a>>;

/// `signal.removeEventListener('abort', listener)`.
type RemoveListener<'a> = Function<'a, FnArgs<(&'a str, Listener<'a>)>, Unknown<'a>>;

/// An operation's signal, read on Node's thread: when it stops waiting, and
/// the listener to take off the signal when it settles.
struct Listening {
    abort: Abort,
    detach: Option<Detach>,
}

/// The `abort` listener an operation added to its signal, which comes off
/// when the operation settles, so that a signal shared by many operations
/// does not gather one for each (Node warns past ten).
struct Detach {
    signal: ObjectRef<false>,
    listener: FunctionRef<(), ()>,
}

impl Detach {
    /// Removes the listener, on Node's thread, and releases the signal.
    fn detach(self, env: Env) -> napi::Result<()> {
        let removed = (|| {
            let signal = self.signal.get_value(&env)?;
            let listener = self.listener.borrow_back(&env)?;
            let remove: RemoveListener<'_> = signal.get_named_property("removeEventListener")?;
            remove.apply(signal, ("abort", listener).into()).map(drop)
        })();
        self.signal.unref(&env)?;
        removed
    }
}

/// Listens, on Node's thread, for `signal`'s `abort` event. Anything that is
/// not an `AbortSignal` (no `aborted`, no `addEventListener`) is a usage
/// error, which rejects the operation's promise.
fn listen(env: Env, signal: Option<Object<'_>>) -> Result<Listening, Failure> {
    let Some(signal) = signal else {
        return Ok(Listening {
            abort: Abort::Never,
            detach: None,
        });
    };
    subscribe(env, signal)
        .map_err(|error| Failure::invalid(format!("signal: not an AbortSignal: {error}")))
}

fn subscribe(env: Env, signal: Object<'_>) -> napi::Result<Listening> {
    let aborted: Option<bool> = signal.get("aborted")?;
    if aborted == Some(true) {
        return Ok(Listening {
            abort: Abort::Already,
            detach: None,
        });
    }
    let (sender, receiver) = tokio::sync::oneshot::channel();
    let sender = Cell::new(Some(sender));
    let listener = env.create_function_from_closure::<(), (), _>("abort", move |_| {
        if let Some(sender) = sender.take() {
            // The operation has settled when nothing receives: nothing to stop.
            sender.send(()).ok();
        }
        Ok(())
    })?;
    let mut once = Object::new(&env)?;
    once.set_named_property("once", true)?;
    // `FnArgs`: the tuple is the call's three arguments, not one array.
    let add: AddListener<'_> = signal.get_named_property("addEventListener")?;
    let detach = Detach {
        signal: signal.create_ref()?,
        listener: listener.create_ref()?,
    };
    if let Err(error) = add.apply(signal, ("abort", listener, once).into()) {
        detach.signal.unref(&env).ok();
        return Err(error);
    }
    Ok(Listening {
        abort: Abort::On(receiver),
        detach: Some(detach),
    })
}

/// `work`, until `abort` fires: then `interrupted`, and `work` is dropped,
/// which stops the search on the tenant where the API allows it.
async fn abortable<T, F>(work: F, abort: Abort) -> Result<T, Failure>
where
    F: Future<Output = Result<T, Failure>>,
{
    let mut receiver = match abort {
        Abort::Never => return work.await,
        Abort::Already => return Err(interrupted()),
        Abort::On(receiver) => Some(receiver),
    };
    let mut work = std::pin::pin!(work);
    std::future::poll_fn(move |cx| {
        if let Poll::Ready(outcome) = work.as_mut().poll(cx) {
            return Poll::Ready(outcome);
        }
        if let Some(signal) = receiver.as_mut() {
            match Pin::new(signal).poll(cx) {
                Poll::Ready(Ok(())) => return Poll::Ready(Err(interrupted())),
                // The listener is gone (the signal was collected): it never aborts.
                Poll::Ready(Err(_)) => receiver = None,
                Poll::Pending => {}
            }
        }
        Poll::Pending
    })
    .await
}

/// The runtime the operations run on: the process's one
/// ([`opentide::connectors::runtime`], #1558), started by the first
/// operation. A failure to start it is `runtime_unavailable`, never a panic.
pub(crate) fn runtime() -> Result<&'static tokio::runtime::Runtime, Failure> {
    opentide::connectors::runtime().map_err(Failure::from)
}

/// Where a window without a `start` starts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Since {
    /// 24 hours before its end: `query`'s.
    Day,
    /// The minute before its end: a live check's ([`TimeWindow::check`]).
    Minute,
}

/// `options` read on Node's thread: its settings (a `start` or `end` that
/// does not read is a usage error, which rejects the promise) and its
/// signal.
fn read_options(
    options: Option<QueryOptions<'_>>,
) -> (Result<Settings, Failure>, Option<Object<'_>>) {
    let Some(options) = options else {
        return (Ok(Settings::default()), None);
    };
    let read = |value: Option<Either<JsDate<'_>, String>>| match value? {
        Either::A(date) => Some(When::Date(date.value_of().ok())),
        Either::B(text) => Some(When::Text(text)),
    };
    let given = Given {
        language: options.language,
        start: read(options.start),
        end: read(options.end),
        limit: options.limit,
        index: options.index,
        data_view: options.data_view,
        timeout: options.timeout,
    };
    (given.settings(), options.signal)
}

/// A window's instant as JavaScript gave it.
#[derive(Debug, Clone, PartialEq)]
enum When {
    /// A `Date`: its milliseconds since the epoch, `None` when they do not
    /// read.
    Date(Option<f64>),
    /// An RFC 3339 string.
    Text(String),
}

/// `QueryOptions` as JavaScript gave them, the instants not read yet.
#[derive(Debug, Clone, Default)]
struct Given {
    language: Option<String>,
    start: Option<When>,
    end: Option<When>,
    limit: Option<f64>,
    index: Option<Vec<String>>,
    data_view: Option<String>,
    timeout: Option<f64>,
}

impl Given {
    /// The settings, each instant read: one that does not read is a usage
    /// error naming its option.
    fn settings(self) -> Result<Settings, Failure> {
        let at = |name: &str, value: Option<When>| match value {
            None => Ok(None),
            Some(When::Date(milliseconds)) => date_instant(name, milliseconds).map(Some),
            Some(When::Text(text)) => instant(name, &text).map(Some),
        };
        Ok(Settings {
            language: self.language,
            start: at("start", self.start)?,
            end: at("end", self.end)?,
            limit: self.limit.map(rows).transpose()?,
            index: self.index,
            data_view: self.data_view,
            timeout: self.timeout,
        })
    }
}

/// The facade's request from `settings`; a missing `end` is now.
fn request(text: String, options: Settings, since: Since) -> Result<QueryRequest, Failure> {
    let end = options.end.unwrap_or_else(Timestamp::now);
    let mut window = TimeWindow::check(end);
    if since == Since::Day {
        window.start = end.checked_sub(QUERY_SINCE).unwrap_or(window.start);
    }
    if let Some(start) = options.start {
        window.start = start;
    }
    if window.start > window.end {
        return Err(Failure::invalid(
            "start: the window starts after it ends".to_owned(),
        ));
    }
    let mut request = QueryRequest::new(text, options.language.unwrap_or_default(), window);
    request.limit = options.limit.unwrap_or(DEFAULT_LIMIT);
    request.index = options.index.unwrap_or_default();
    request.data_view = options.data_view;
    request.timeout = match options.timeout {
        Some(seconds) => duration("timeout", seconds)?,
        None => DEFAULT_QUERY_TIMEOUT,
    };
    Ok(request)
}

/// The request of `deploy`: a delete without a body is
/// [`DeployRequest::delete`]; another operation needs one.
fn deploy_request(
    rule_id: String,
    operation: &str,
    body: Option<Vec<u8>>,
) -> Result<DeployRequest, Failure> {
    let operation = match operation {
        "create" => Operation::Create,
        "update" => Operation::Update,
        "disable" => Operation::Disable,
        "delete" => Operation::Delete,
        other => {
            return Err(Failure::usage(format!(
                "operation: `{other}` is not create, update, disable or delete"
            )));
        }
    };
    match body {
        Some(body) => Ok(DeployRequest::new(rule_id, operation, body)),
        None if operation == Operation::Delete => Ok(DeployRequest::delete(rule_id)),
        None => Err(Failure::invalid(format!(
            "body: a {} needs the compiled rule; only a delete takes none",
            operation_name(operation)
        ))),
    }
}

fn operation_name(operation: Operation) -> &'static str {
    match operation {
        Operation::Create => "create",
        Operation::Update => "update",
        Operation::Disable => "disable",
        Operation::Delete => "delete",
    }
}

/// A `limit` as a row count: a whole number from 1 to `MAX_QUERY_LIMIT`, as
/// `opentide query --limit` takes it; anything else (`0`, `-1`, `1.5`,
/// `NaN`) is a usage error, not truncated or wrapped.
fn rows(limit: f64) -> Result<usize, Failure> {
    let max = connectors::MAX_QUERY_LIMIT;
    #[expect(
        clippy::cast_precision_loss,
        reason = "MAX_QUERY_LIMIT (5000) is exact in an f64"
    )]
    let in_range = limit.fract() == 0.0 && (1.0..=max as f64).contains(&limit);
    if !in_range {
        return Err(Failure::invalid(format!(
            "limit must be between 1 and {max}, not {limit}"
        )));
    }
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "a whole number from 1 to 5000, checked above"
    )]
    Ok(limit as usize)
}

pub(crate) fn duration(name: &str, seconds: f64) -> Result<Duration, Failure> {
    Duration::try_from_secs_f64(seconds)
        .map_err(|_| Failure::invalid(format!("{name}: {seconds} is not a number of seconds")))
}

/// A `Date`'s instant, from its milliseconds since the epoch (`None` when
/// they do not read): an invalid `Date` (`new Date('x')`), or one outside
/// the years 1 to 9999 (`Timestamp`'s range), is a usage error.
pub(crate) fn date_instant(name: &str, milliseconds: Option<f64>) -> Result<Timestamp, Failure> {
    let invalid = || Failure::invalid(format!("{name}: the Date is not a valid instant"));
    let milliseconds = milliseconds
        .filter(|ms| ms.is_finite())
        .ok_or_else(invalid)?;
    // A `Date` holds a whole number of milliseconds within ±8.64e15 (ECMA-262
    // TimeClip), which an `i64` holds exactly.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "a finite Date value is a whole number within ±8.64e15"
    )]
    let milliseconds = milliseconds.trunc() as i64;
    Timestamp::from_millisecond(milliseconds).map_err(|_| invalid())
}

pub(crate) fn instant(name: &str, text: &str) -> Result<Timestamp, Failure> {
    text.parse().map_err(|error| {
        Failure::invalid(format!(
            "{name}: `{text}` is not an RFC 3339 instant: {error}"
        ))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const AT: &str = "2026-11-12T10:00:00Z";

    /// The settings of a `start` and an `end` given as RFC 3339 strings, as
    /// `read_options` reads them.
    fn options(start: Option<&str>, end: Option<&str>) -> Result<Settings, Failure> {
        Ok(Settings {
            start: start.map(|text| instant("start", text)).transpose()?,
            end: end.map(|text| instant("end", text)).transpose()?,
            ..Settings::default()
        })
    }

    fn windowed(
        start: Option<&str>,
        end: Option<&str>,
        since: Since,
    ) -> Result<QueryRequest, Failure> {
        options(start, end).and_then(|settings| request("x".into(), settings, since))
    }

    #[test]
    fn a_query_searches_the_day_and_a_check_the_minute_before_the_end() {
        let day = windowed(None, Some(AT), Since::Day).unwrap();
        assert_eq!(day.window.end, AT.parse::<Timestamp>().unwrap());
        assert_eq!(day.window.seconds(), 86_400);
        let minute = windowed(None, Some(AT), Since::Minute).unwrap();
        assert_eq!(minute.window.seconds(), 60);
        let given = windowed(Some("2026-11-12T09:00:00+00:00"), Some(AT), Since::Minute).unwrap();
        assert_eq!(given.window.seconds(), 3_600);
        // No end: now.
        let now = request("x".into(), Settings::default(), Since::Day).unwrap();
        assert!(now.window.end <= Timestamp::now());
        assert_eq!(now.limit, DEFAULT_LIMIT);
        assert_eq!(now.timeout, DEFAULT_QUERY_TIMEOUT);
        assert_eq!(now.language, "");
    }

    #[test]
    fn every_query_option_reaches_the_request() {
        let request = request(
            "event.type = 'x'".into(),
            Settings {
                language: Some("s1ql".into()),
                start: None,
                end: Some(AT.parse().unwrap()),
                limit: Some(7),
                index: Some(vec!["logs-*".into()]),
                data_view: Some("view".into()),
                timeout: Some(1.5),
            },
            Since::Day,
        )
        .unwrap();
        assert_eq!(request.text, "event.type = 'x'");
        assert_eq!(request.language, "s1ql");
        assert_eq!(request.limit, 7);
        assert_eq!(request.index, ["logs-*"]);
        assert_eq!(request.data_view.as_deref(), Some("view"));
        assert_eq!(request.timeout, Duration::from_millis(1500));
    }

    #[test]
    fn a_window_or_timeout_that_does_not_read_is_a_usage_error() {
        for (start, end) in [
            (Some("2026-11-12T10:00:01Z"), Some(AT)),
            (Some("yesterday"), Some(AT)),
            (None, Some("soon")),
        ] {
            let failure = windowed(start, end, Since::Day).unwrap_err();
            assert_eq!(failure.code, "usage_invalid_value", "{start:?}..{end:?}");
        }
        let slow = Settings {
            timeout: Some(-1.0),
            ..Settings::default()
        };
        let failure = request("x".into(), slow, Since::Day).unwrap_err();
        assert_eq!(failure.code, "usage_invalid_value");
        assert!(failure.message.starts_with("timeout:"), "{failure:?}");
        for seconds in [-1.0, f64::NAN, f64::INFINITY] {
            assert!(duration("timeout", seconds).is_err(), "{seconds}");
        }
    }

    #[test]
    fn a_limit_is_a_whole_number_from_one_to_five_thousand() {
        // As `opentide query --limit` takes it: no wrap, no truncation.
        for limit in [0.0, -1.0, 1.5, 5001.0, f64::NAN, f64::INFINITY] {
            let given = Given {
                limit: Some(limit),
                ..Given::default()
            };
            let failure = given.settings().unwrap_err();
            assert_eq!(failure.code, "usage_invalid_value", "{limit}");
            assert!(failure.message.contains("between 1 and 5000"), "{limit}");
        }
        let given = Given {
            limit: Some(5000.0),
            ..Given::default()
        };
        assert_eq!(given.settings().unwrap().limit, Some(5000));
    }

    #[test]
    fn given_options_read_their_instants_as_dates_or_strings() {
        let given = Given {
            language: Some("s1ql".into()),
            start: Some(When::Date(Some(1_794_474_000_000.0))),
            end: Some(When::Text(AT.into())),
            limit: Some(3.0),
            index: Some(vec!["logs".into()]),
            data_view: Some("view".into()),
            timeout: Some(2.0),
        };
        let settings = given.settings().unwrap();
        assert_eq!(
            settings.start,
            Some("2026-11-12T09:00:00Z".parse().unwrap())
        );
        assert_eq!(settings.end, Some(AT.parse().unwrap()));
        assert_eq!(
            (
                settings.language.as_deref(),
                settings.limit,
                settings.timeout
            ),
            (Some("s1ql"), Some(3), Some(2.0))
        );
        assert_eq!(settings.index, Some(vec!["logs".to_owned()]));
        assert_eq!(settings.data_view.as_deref(), Some("view"));
        assert_eq!(Given::default().settings().unwrap().start, None);
        for (start, end, named) in [
            (Some(When::Date(None)), None, "start:"),
            (None, Some(When::Text("soon".into())), "end:"),
            (Some(When::Text("2026-11-12".into())), None, "start:"),
        ] {
            let given = Given {
                start,
                end,
                ..Given::default()
            };
            let failure = given.settings().unwrap_err();
            assert_eq!(failure.code, "usage_invalid_value");
            assert!(failure.message.starts_with(named), "{failure:?}");
        }
    }

    #[test]
    fn an_operation_runs_unless_its_request_or_its_signal_refuses() {
        let done = || Ok(async { Ok::<_, Failure>(1) });
        let never = || Abort::Never;
        assert_eq!(run(ready(done(), Ok(never())).unwrap()).unwrap(), 1);
        let (sender, receiver) = tokio::sync::oneshot::channel::<()>();
        assert_eq!(
            run(ready(done(), Ok(Abort::On(receiver))).unwrap()).unwrap(),
            1
        );
        drop(sender);
        let refused = ready(done(), Ok(Abort::Already)).err().unwrap();
        assert_eq!(refused.code, "interrupted");
        let not_a_signal = ready(done(), Err(Failure::invalid("signal: x".into())))
            .err()
            .unwrap();
        assert_eq!(not_a_signal.code, "usage_invalid_value");
        // A request that does not convert wins over the signal.
        let bad: Result<std::future::Ready<Result<u8, Failure>>, Failure> =
            Err(Failure::usage("operation: upsert".into()));
        let failure = ready(bad, Ok(Abort::Already)).err().unwrap();
        assert_eq!(failure.code, "usage_invalid_choice");
    }

    #[test]
    fn no_signal_listens_to_nothing() {
        // No signal: Node is never called, so a null environment is never read.
        let listening = listen(Env::from_raw(std::ptr::null_mut()), None).unwrap();
        assert!(matches!(listening.abort, Abort::Never));
        assert!(listening.detach.is_none());
        let (abort, detach) = parts(Ok(listening));
        assert!(matches!(abort, Ok(Abort::Never)));
        assert!(detach.is_none());
        let (abort, detach) = parts(Err(Failure::invalid("signal: x".into())));
        assert_eq!(abort.unwrap_err().code, "usage_invalid_value");
        assert!(detach.is_none());
    }

    #[test]
    fn no_options_are_the_defaults_and_no_signal() {
        let (settings, signal) = read_options(None);
        let settings = settings.unwrap();
        assert_eq!(
            (settings.start, settings.end, settings.limit),
            (None, None, None)
        );
        assert!(signal.is_none());
    }

    #[test]
    fn a_signal_that_has_not_aborted_waits_for_the_work() {
        let (sender, receiver) = tokio::sync::oneshot::channel::<()>();
        let slow = async {
            for _ in 0..3 {
                tokio::task::yield_now().await;
            }
            Ok::<_, Failure>(3)
        };
        assert_eq!(run(abortable(slow, Abort::On(receiver))).unwrap(), 3);
        // Aborting after the work settled changes nothing.
        assert!(sender.send(()).is_err());
    }

    #[test]
    fn a_date_is_its_millisecond() {
        let at = date_instant("start", Some(1_794_477_600_000.0)).unwrap();
        assert_eq!(at, AT.parse::<Timestamp>().unwrap());
        assert_eq!(
            date_instant("end", Some(-1.0)).unwrap(),
            "1969-12-31T23:59:59.999Z".parse::<Timestamp>().unwrap()
        );
        // An invalid Date (`new Date('x')`), one that does not read, and one
        // beyond the year 9999 are usage errors naming the option.
        for milliseconds in [Some(f64::NAN), None, Some(8.64e15)] {
            let failure = date_instant("end", milliseconds).unwrap_err();
            assert_eq!(failure.code, "usage_invalid_value", "{milliseconds:?}");
            assert!(failure.message.starts_with("end:"), "{failure:?}");
        }
    }

    #[test]
    fn an_abort_stops_waiting_and_nothing_else_does() {
        let done = async { Ok::<_, Failure>(1) };
        assert_eq!(run(abortable(done, Abort::Never)).unwrap(), 1);
        let never = std::future::pending::<Result<u8, Failure>>();
        let failure = run(abortable(never, Abort::Already)).unwrap_err();
        assert_eq!(failure.code, "interrupted");

        let (sender, receiver) = tokio::sync::oneshot::channel();
        sender.send(()).unwrap();
        let never = std::future::pending::<Result<u8, Failure>>();
        let failure = run(abortable(never, Abort::On(receiver))).unwrap_err();
        assert_eq!(failure.code, "interrupted");

        // A listener that is gone never aborts: the work settles.
        let (sender, receiver) = tokio::sync::oneshot::channel::<()>();
        drop(sender);
        let slow = async {
            tokio::task::yield_now().await;
            Ok::<_, Failure>(2)
        };
        assert_eq!(run(abortable(slow, Abort::On(receiver))).unwrap(), 2);
    }

    #[test]
    fn a_deploy_takes_the_four_operations() {
        for name in ["create", "update", "disable", "delete"] {
            let request = deploy_request("r".into(), name, Some(b"{}".to_vec())).unwrap();
            assert_eq!(operation_name(request.operation), name);
            assert_eq!(
                (request.rule_id.as_str(), request.body.as_slice()),
                ("r", &b"{}"[..])
            );
        }
        let failure = deploy_request("r".into(), "upsert", Some(Vec::new())).unwrap_err();
        assert_eq!(failure.code, "usage_invalid_choice");
        assert!(failure.message.contains("upsert"), "{failure:?}");
    }

    /// #1142: a delete takes no body; the other operations need one.
    #[test]
    fn a_delete_takes_no_body() {
        let delete = deploy_request("r".into(), "delete", None).unwrap();
        assert_eq!(delete.operation, Operation::Delete);
        assert!(delete.body.is_empty());
        for name in ["create", "update", "disable"] {
            let failure = deploy_request("r".into(), name, None).unwrap_err();
            assert_eq!(failure.code, "usage_invalid_value", "{name}");
            assert!(failure.message.starts_with("body: a "), "{failure:?}");
        }
    }

    #[test]
    fn documents_keep_their_order_in_javascripts_names() {
        let row: connectors::Row = serde_json::from_str(r#"{"z":1,"a":"x"}"#).unwrap();
        let outcome = QueryOutcome {
            columns: vec![
                connectors::QueryColumn::named("z"),
                connectors::QueryColumn {
                    name: "a".into(),
                    kind: Some("string".into()),
                },
            ],
            rows: vec![row],
            truncated: true,
            vendor_query_id: Some("pq-1".into()),
            completeness: connectors::Completeness::Complete,
            warnings: Vec::new(),
            sent: None,
            language: None,
        };
        assert_eq!(
            serde_json::to_string(&QueryResult::from(outcome.clone())).unwrap(),
            r#"{"columns":[{"name":"z","type":null},{"name":"a","type":"string"}],"rows":[{"z":1,"a":"x"}],"truncated":true,"partial":false,"warnings":[],"vendorQueryId":"pq-1","sent":null,"language":null}"#
        );
        let check = connectors::LiveCheck {
            result: Some(outcome),
            errors: vec!["missing Timestamp".into()],
            ..connectors::LiveCheck::default()
        };
        let check = serde_json::to_value(LiveCheck::from(check)).unwrap();
        assert_eq!(check["errors"][0], "missing Timestamp");
        assert_eq!(check["result"]["vendorQueryId"], "pq-1");
        let none = connectors::LiveCheck::default();
        assert_eq!(
            serde_json::to_string(&LiveCheck::from(none)).unwrap(),
            r#"{"result":null,"errors":[],"warnings":[]}"#
        );
        let deployed = connectors::DeployOutcome::new(Some("42".into()), Operation::Disable);
        assert_eq!(
            serde_json::to_string(&DeployOutcome::from(deployed)).unwrap(),
            r#"{"remoteId":"42","operation":"disable","warnings":[],"events":[]}"#
        );
        let recreated = connectors::DeployOutcome::new(Some("43".into()), Operation::Update)
            .with_warnings(vec![
                connectors::DeployWarning::new("sysdig_rule_recreated", "creating it again"),
                connectors::DeployWarning::new("splunk_alert_deleted", "Rule").unraised(),
            ])
            .with_events(vec![
                connectors::DeployEvent::new("sysdig_rule_created").with_field("rule_id", "43"),
            ]);
        assert_eq!(
            serde_json::to_string(&DeployOutcome::from(recreated)).unwrap(),
            concat!(
                r#"{"remoteId":"43","operation":"update","warnings":["#,
                r#"{"code":"sysdig_rule_recreated","message":"creating it again","raised":true},"#,
                r#"{"code":"splunk_alert_deleted","message":"Rule","raised":false}],"#,
                r#""events":[{"name":"sysdig_rule_created","fields":[["rule_id","43"]]}]}"#
            )
        );
    }

    #[test]
    fn the_platforms_and_what_each_can_do() {
        assert_eq!(platforms().len(), 14);
        assert!(platforms().contains(&"sentinel_one".to_owned()));
        assert!(platforms().contains(&"graylog".to_owned()));
        assert_eq!(
            capabilities("sysdig".into()),
            Some(Capabilities {
                deploy: true,
                live_validation: false,
                query: false,
            })
        );
        assert_eq!(
            capabilities("bitdefender".into()),
            Some(Capabilities {
                deploy: true,
                live_validation: false,
                query: false,
            })
        );
        assert_eq!(
            capabilities("exabeam".into()),
            Some(Capabilities {
                deploy: true,
                live_validation: true,
                query: true,
            })
        );
        assert_eq!(capabilities("nowhere".into()), None);
    }

    fn setup(pairs: &[(&str, &str)]) -> HashMap<String, String> {
        pairs
            .iter()
            .map(|(key, value)| ((*key).to_owned(), (*value).to_owned()))
            .collect()
    }

    /// The SentinelOne tenant `soc` at `url`, its token `$S1_API_TOKEN`.
    fn soc(url: &str) -> TenantConfig {
        TenantConfig::new(
            "sentinel_one".into(),
            "soc".into(),
            setup(&[
                ("url", url),
                ("api_token", "$S1_API_TOKEN"),
                ("account_id", "42"),
            ]),
        )
    }

    /// An environment of its own: no proxy of the process applies.
    fn environment(pairs: &[(&str, &str)]) -> Option<ConnectOptions> {
        Some(ConnectOptions {
            environment: Some(setup(pairs)),
            ..ConnectOptions::default()
        })
    }

    #[test]
    fn a_tenant_names_its_keys_never_their_values() {
        let tenant = soc("https://s1.example");
        assert_eq!(tenant.platform(), "sentinel_one");
        assert_eq!(tenant.name(), "soc");
        assert_eq!(tenant.setup_keys(), ["account_id", "api_token", "url"]);

        let files = HashMap::from([(
            ".opentide/configurations/platforms/splunk.toml".to_owned(),
            "[[tenants]]\nname = \"prod\"\n[tenants.setup]\nurl = \"$SPLUNK_URL\"\n\n\
             [[tenants]]\nname = \"lab\"\n[tenants.setup]\nurl = \"https://lab\"\n"
                .to_owned(),
        )]);
        let ws = crate::workspace_from_files("/ws".into(), files).unwrap();
        let names: Vec<String> = ws
            .tenant_configs("splunk")
            .unwrap()
            .iter()
            .map(TenantConfig::name)
            .collect();
        assert_eq!(names, ["prod", "lab"]);
        assert!(ws.tenant_configs("elastic").unwrap().is_empty());
        let Err(failure) = ws.tenant_configs("splunck") else {
            panic!("a platform that is none is refused");
        };
        assert_eq!(failure.code, "usage_invalid_choice");
    }

    #[test]
    fn opening_refuses_what_cannot_connect() {
        let nowhere =
            TenantConfig::new("nowhere".into(), "x".into(), setup(&[("url", "https://x")]));
        let unset = soc("https://s1.example");
        let bad_ssl = TenantConfig::new("splunk".into(), "prod".into(), setup(&[("ssl", "maybe")]));
        for (tenant, code) in [
            (&nowhere, "operation_unsupported"),
            (&unset, "credential_unset"),
            (&bad_ssl, "tenant_setup_invalid"),
        ] {
            let failure = open(tenant, environment(&[])).err().unwrap();
            assert_eq!(failure.code, code, "{failure:?}");
            assert_eq!(failure.detail, None);
        }
        let failure = open(&unset, environment(&[])).err().unwrap();
        assert!(failure.message.contains("S1_API_TOKEN"), "{failure:?}");
        let slow = Some(ConnectOptions {
            environment: Some(setup(&[("S1_API_TOKEN", "t")])),
            proxy: Some("http://127.0.0.1:9".into()),
            timeout: Some(f64::NAN),
        });
        assert_eq!(
            open(&unset, slow).err().unwrap().code,
            "usage_invalid_value"
        );
    }

    /// `work` on the SDK's runtime, as a promise runs it.
    fn run<T: Send + 'static>(
        work: impl Future<Output = Result<T, Failure>> + Send + 'static,
    ) -> Result<T, Failure> {
        runtime().unwrap().block_on(work)
    }

    #[test]
    fn the_operations_run_on_the_process_runtime() {
        // One runtime per process (#1558): the promises' and `block_on`'s.
        assert!(std::ptr::eq(
            runtime().unwrap(),
            opentide::connectors::runtime().unwrap()
        ));
        // `runJson`'s thread, a `spawn_blocking` one, blocks on it: a
        // command's network work runs there, not refused.
        let blocked = runtime()
            .unwrap()
            .block_on(async {
                tokio::task::spawn_blocking(|| opentide::connectors::block_on(async { 1 })).await
            })
            .unwrap();
        assert_eq!(blocked.ok(), Some(1));
    }

    #[test]
    fn a_connection_runs_its_operations_on_the_runtime() {
        // Nothing listens on port 9: the operations reach no tenant.
        let closed = soc("http://127.0.0.1:9");
        let connection = open(&closed, environment(&[("S1_API_TOKEN", "s3cret")])).unwrap();
        assert_eq!(
            (connection.platform(), connection.tenant()),
            ("sentinel_one".to_owned(), "soc".to_owned())
        );
        assert_eq!(
            connection.capabilities(),
            Capabilities {
                deploy: true,
                live_validation: true,
                query: true,
            }
        );
        let query = request("x".into(), Settings::default(), Since::Day).unwrap();
        let failure = run(run_query(Arc::clone(&connection.inner), query.clone())).unwrap_err();
        assert_eq!(failure.code, "tenant_unreachable");
        assert!(!failure.message.contains("s3cret"), "{failure:?}");
        let failure = run(run_check(Arc::clone(&connection.inner), query.clone())).unwrap_err();
        assert_eq!(failure.code, "tenant_unreachable");
        let deploy = deploy_request("r".into(), "create", Some(b"{}".to_vec())).unwrap();
        let failure = run(run_deploy(Arc::clone(&connection.inner), deploy)).unwrap_err();
        assert_eq!(failure.code, "tenant_unreachable");

        // A cancelled connection is interrupted, now and later.
        let canceller = connection.canceller();
        assert!(!canceller.is_cancelled());
        canceller.cancel();
        assert!(canceller.is_cancelled());
        let failure = run(run_query(Arc::clone(&connection.inner), query)).unwrap_err();
        assert_eq!(failure.code, "interrupted");
    }

    const RULE: &str = "name: Example
metadata:
  uuid: 11111111-1111-4111-8111-111111111111
  schema: rule::1.1
configurations:
  sentinel_one:
    status: RELEASE
    name: Example
    severity: HIGH
    condition:
      type: Single Event
      single_event:
        query: event.type = \"Process Creation\"
";

    /// The last UTC midnight, in milliseconds. A result reads the tenant's
    /// retention back from the real clock (14 days on SentinelOne), so the
    /// test measures days that are still kept.
    fn midnight() -> i64 {
        let since = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap();
        i64::try_from(since.as_secs() / 86_400 * 86_400_000).unwrap()
    }

    /// A SentinelOne console on loopback that answers every request with the
    /// three alerts' rows: it reads each request whole, answers it and closes.
    fn console() -> String {
        use std::io::{Read as _, Write as _};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        // 10:00Z three days ago, then 10:00Z and 11:00Z two days ago, in
        // milliseconds.
        let hour = 3_600_000_i64;
        let (first, second, third) = (
            midnight() - 62 * hour,
            midnight() - 38 * hour,
            midnight() - 37 * hour,
        );
        let body = serde_json::json!({ "data": {
            "status": "FINISHED",
            "progress": 100,
            "queryId": "q-1",
            "columns": [{ "name": "event.time" }, { "name": "endpoint.name" }],
            "data": [
                [serde_json::json!(first), serde_json::json!("ws-1")],
                [serde_json::json!(second), serde_json::json!("ws-2")],
                [serde_json::json!(third), serde_json::json!("ws-3")],
            ],
        }})
        .to_string();
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { return };
                let mut seen = Vec::new();
                let mut chunk = [0_u8; 4096];
                // The head, then as many body bytes as it announces.
                let wanted = loop {
                    let Ok(read) = stream.read(&mut chunk) else {
                        break None;
                    };
                    if read == 0 {
                        break None;
                    }
                    seen.extend_from_slice(&chunk[..read]);
                    let text = String::from_utf8_lossy(&seen).to_lowercase();
                    if let Some(end) = text.find("\r\n\r\n") {
                        let length = text
                            .lines()
                            .find_map(|line| line.strip_prefix("content-length:"))
                            .and_then(|value| value.trim().parse::<usize>().ok())
                            .unwrap_or(0);
                        break Some(end + 4 + length);
                    }
                };
                while wanted.is_some_and(|total| seen.len() < total) {
                    let Ok(read) = stream.read(&mut chunk) else {
                        break;
                    };
                    if read == 0 {
                        break;
                    }
                    seen.extend_from_slice(&chunk[..read]);
                }
                let _ = write!(
                    stream,
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
            }
        });
        url
    }

    /// `run_backtest` resolves to the result's document as the facade writes
    /// it: the counts the tenant's rows give, in a text that parses, never an
    /// empty or a made-up one.
    #[test]
    fn a_backtest_resolves_to_the_results_document() {
        let open_console = soc(&console());
        let connection = open(&open_console, environment(&[("S1_API_TOKEN", "s3cret")])).unwrap();
        let rule = opentide::backtest::Rule::from_yaml(RULE).unwrap();
        #[expect(
            clippy::cast_precision_loss,
            reason = "milliseconds of this century fit an f64 exactly"
        )]
        let five_today = (midnight() + 5 * 3_600_000) as f64;
        let options = crate::backtest::Given {
            window: Some(Either::B("3d".to_owned())),
            now: Some(crate::backtest::When::Date(Some(five_today))),
            ..crate::backtest::Given::default()
        }
        .options()
        .unwrap();
        let cancel = opentide::backtest::BacktestCancel::new();
        let text = run(run_backtest(
            Arc::clone(&connection.inner),
            rule,
            options,
            cancel,
        ))
        .unwrap();
        let document: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(document["platform"], "sentinel_one");
        assert_eq!(document["tenant"], "soc");
        assert_eq!(document["rule"]["name"], "Example");
        assert_eq!(document["status"], "within");
        assert_eq!(document["alerts"], 3);
        assert_eq!(document["daily"], serde_json::json!([1, 2, 0]));
        assert_eq!(document["window"]["days"], 3);
        // Counts only: no row of the tenant is in the text.
        assert!(!text.contains("ws-1") && !text.contains("s3cret"), "{text}");
    }

    /// A tenant nothing listens at fails the backtest with its code: the
    /// failure is carried, not turned into a document.
    #[test]
    fn a_backtest_on_a_tenant_that_cannot_be_reached_fails_with_its_code() {
        let closed = soc("http://127.0.0.1:9");
        let connection = open(&closed, environment(&[("S1_API_TOKEN", "s3cret")])).unwrap();
        let rule = opentide::backtest::Rule::from_yaml(RULE).unwrap();
        let options = opentide::backtest::BacktestOptions::default();
        let cancel = opentide::backtest::BacktestCancel::new();
        let failure = run(run_backtest(
            Arc::clone(&connection.inner),
            rule,
            options,
            cancel,
        ))
        .unwrap_err();
        assert_eq!(failure.code, "tenant_unreachable");
        assert!(!failure.message.contains("s3cret"), "{failure:?}");
    }

    #[test]
    fn a_platform_that_cannot_check_live_says_so() {
        let lab = TenantConfig::new(
            "harfanglab".into(),
            "lab".into(),
            setup(&[("url", "http://127.0.0.1:9"), ("api_token", "t")]),
        );
        let connection = open(&lab, environment(&[])).unwrap();
        assert!(!connection.capabilities().live_validation);
        let check = request("x".into(), Settings::default(), Since::Minute).unwrap();
        let failure = run(run_check(Arc::clone(&connection.inner), check)).unwrap_err();
        assert_eq!(failure.code, "operation_unsupported");
    }

    #[test]
    fn a_refusal_keeps_the_vendors_words() {
        let failure = Failure::from(opentide::Error::Connector {
            code: "tenant_refused",
            platform: "sentinel_one".into(),
            tenant: "soc".into(),
            message: "the tenant refused the query".into(),
            detail: Some("Syntax error at 3".into()),
        });
        assert_eq!(failure.code, "tenant_refused");
        assert_eq!(failure.detail.as_deref(), Some("Syntax error at 3"));
        assert_eq!((failure.scope, failure.status), (None, None));
    }

    #[test]
    fn a_failed_deploy_keeps_its_scope_status_and_fields() {
        use opentide::connectors::{DeployError, DeployFailure};
        let failure = Failure::from(opentide::Error::from(DeployError::tenant(
            DeployFailure::new("tenant_gateway", "HTTP 502 from the gateway")
                .with_status(502)
                .with_field("platform", "splunk")
                .with_field("tenant", "soc"),
        )));
        assert_eq!(failure.code, "tenant_gateway");
        assert_eq!(failure.scope, Some("tenant"));
        assert_eq!(failure.status, Some(502));
        assert_eq!(failure.fields[1], ("tenant".to_owned(), "soc".to_owned()));
    }

    /// A whole number is an id's canonical text; any other number keeps a
    /// form the connector refuses, never a rounded id; text passes as it is.
    #[test]
    fn a_policy_number_is_an_id_only_when_whole_and_safe() {
        assert_eq!(policy_id_text(Either::A(101.0)), "101");
        assert_eq!(
            policy_id_text(Either::A(9_007_199_254_740_991.0)),
            "9007199254740991"
        );
        assert_eq!(policy_id_text(Either::A(1.5)), "1.5");
        assert_eq!(policy_id_text(Either::A(-1.0)), "-1");
        assert_eq!(policy_id_text(Either::A(-0.0)), "0");
        assert!(policy_id_text(Either::A(1e300)).parse::<i64>().is_err());
        // 2^53 + 2: whole, but past the safe integers, where JavaScript
        // already rounded 2^53 + 1 to 2^53.
        let past = policy_id_text(Either::A(9_007_199_254_740_994.0));
        assert_eq!(past, "9007199254740994.0");
        assert!(past.parse::<i64>().is_err());
        assert_eq!(policy_id_text(Either::A(f64::NAN)), "NaN");
        assert_eq!(policy_id_text(Either::B("007".to_owned())), "007");
    }
}
