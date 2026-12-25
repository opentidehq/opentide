//! Microsoft Sentinel (UC-4.3, #833): the ARM `alertRules` calls a deploy
//! makes, and the Log Analytics queries `opentide query` and `validate query
//! --live` run, one REST call each.
//!
//! Both sign in to Entra ID with the tenant's app registration
//! ([`crate::entra`]: `azure_tenant_id`, `azure_client_id`,
//! `azure_client_secret`, or an OpenID Connect token in place of the
//! secret), one token per tenant and resource (ARM's,
//! Log Analytics'), kept in the connector's [`TokenCache`] until it is due
//! for renewal. An API's `401` gets one new token and one resend.

use std::sync::Arc;
use std::time::Duration;

use crate::segment::seg;
use opentide_compile::json::{Json, Object};
use opentide_workspace::state::delete::{DeletePermit, Identity};
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, Completeness, DeployEvent, DeployOutcome, DeployRequest, Deployer, LiveCheck,
    LiveValidator, Operation, Platform, Prober, QueryColumn, QueryOutcome, QueryRequest,
    QueryRunner, RULE_UNCHANGED, Row, TenantContext, kept_delete, kql_with_limit, probe_verdict,
};
use crate::entra::{CredentialNames, FederationNames};
use crate::error::ConnectorError;
use crate::reply::{Lenient, Member, Obj, lenient, object, object_or_none};
use crate::retry::RetryPolicy;
use crate::token::TokenCache;
use crate::{HttpSettings, Secret};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Sentinel.as_str();

/// The tenant setup's names for the app registration.
pub const CREDENTIALS: CredentialNames = CredentialNames {
    auth: "auth",
    tenant_id: "azure_tenant_id",
    client_id: "azure_client_id",
    client_secret: "azure_client_secret",
    federation: FederationNames {
        token: "azure_federated_token",
        token_file: "azure_federated_token_file",
        request_url: "azure_oidc_request_url",
        request_token: "azure_oidc_request_token",
        audience: "azure_oidc_audience",
    },
};
/// Azure Resource Manager.
pub const ARM_ENDPOINT: &str = "https://management.azure.com";
/// The scope of ARM's tokens.
pub const ARM_SCOPE: &str = "https://management.azure.com/.default";
/// Log Analytics' query API.
pub const LOGS_ENDPOINT: &str = "https://api.loganalytics.io/v1";
/// The scope of Log Analytics' tokens.
pub const LOGS_SCOPE: &str = "https://api.loganalytics.io/.default";
/// The `alertRules` API version (`ALERT_RULES_API_VERSION`): NRT rules exist
/// only in the preview versions.
pub const ALERT_RULES_API_VERSION: &str = "2025-10-01-preview";
/// The longest a Log Analytics query may run on the server.
pub const MAX_SERVER_TIMEOUT: Duration = Duration::from_secs(600);
/// The shortest read timeout of a query: azure-core reads for 300 s, and
/// the server holds a query up to its own timeout (`Prefer: wait`).
pub const MIN_QUERY_TIMEOUT: Duration = Duration::from_secs(300);
/// The read timeout of a deploy's ARM session (it sends no query).
pub const DEPLOY_TIMEOUT: Duration = Duration::from_secs(60);

/// The HTTP settings of a Sentinel tenant: *timeout* on each request, and
/// the connectors' retries.
pub fn http_settings(timeout: Duration) -> HttpSettings {
    HttpSettings {
        timeout,
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// ARM's answer to an alert-rule call with an error status
/// (`SentinelApiError`).
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("{method} {url} failed with HTTP {status} {code}: {message}")]
pub struct ArmError {
    /// The method.
    pub method: String,
    /// The URL, without its query.
    pub url: String,
    /// The status.
    pub status: u16,
    /// ARM's `error.code`.
    pub code: String,
    /// ARM's `error.message`, else the answer's text.
    pub message: String,
    /// An earlier copy of the request may have run
    /// ([`Answer::earlier_copy_may_have_run`]).
    pub earlier_copy_may_have_run: bool,
}

/// The Sentinel connector.
#[derive(Debug)]
pub struct Sentinel {
    tokens: Arc<TokenCache>,
    /// The read-only backtester (`Platform::backtester`), on the same tokens.
    backtest: crate::backtest::sentinel::SentinelBacktest,
}

impl Default for Sentinel {
    fn default() -> Self {
        Self::with_tokens(Arc::default())
    }
}

impl Sentinel {
    /// A connector with no token yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// A connector whose tokens are kept in *tokens*.
    pub fn with_tokens(tokens: Arc<TokenCache>) -> Self {
        Self {
            backtest: crate::backtest::sentinel::SentinelBacktest::new(Arc::clone(&tokens)),
            tokens,
        }
    }

    /// A bearer token for *scope*, signing in when none is kept.
    ///
    /// # Errors
    ///
    /// A credential that is not set, or a sign-in Entra ID refused.
    pub async fn token(
        &self,
        cx: TenantContext<'_>,
        scope: &'static str,
    ) -> Result<Secret, ConnectorError> {
        self.tokens
            .token(&cx.tenant.label, scope, || {
                crate::entra::sign_in(cx, CREDENTIALS, scope)
            })
            .await
    }

    /// Sends the request *build* makes with the token for *scope*; a `401`
    /// gets one new token and one resend.
    async fn send(
        &self,
        cx: TenantContext<'_>,
        scope: &'static str,
        build: impl Fn(&Secret) -> crate::transport::RequestBuilder,
    ) -> Result<Answer, ConnectorError> {
        self.tokens
            .send(
                cx,
                scope,
                || crate::entra::sign_in(cx, CREDENTIALS, scope),
                build,
                cx.cancel,
            )
            .await
    }

    /// The `alertRules` collection of the tenant's workspace, or one rule.
    fn rules_url(cx: TenantContext<'_>, rule_id: Option<&str>) -> Result<String, ConnectorError> {
        let subscription = cx.tenant.secret("azure_subscription_id")?.expose();
        let group = cx.tenant.secret("resource_group")?.expose();
        let workspace = cx.tenant.secret("workspace_name")?.expose();
        let mut url = format!(
            "{ARM_ENDPOINT}/subscriptions/{}/resourceGroups/{}/providers/Microsoft.OperationalInsights/workspaces/{}/providers/Microsoft.SecurityInsights/alertRules",
            seg(&cx.tenant.label, subscription)?,
            seg(&cx.tenant.label, group)?,
            seg(&cx.tenant.label, workspace)?
        );
        if let Some(rule_id) = rule_id {
            url.push('/');
            url.push_str(&seg(&cx.tenant.label, rule_id)?.to_string());
        }
        Ok(url)
    }

    /// One ARM call: the token, `api-version` unless
    /// the URL has one, and an error status as [`ArmError`].
    async fn arm(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        url: &str,
        body: Option<&Json>,
    ) -> Result<Result<Answer, ArmError>, ConnectorError> {
        let sent = if url.contains("api-version=") {
            url.to_owned()
        } else {
            let joiner = if url.contains('?') { '&' } else { '?' };
            format!("{url}{joiner}api-version={ALERT_RULES_API_VERSION}")
        };
        let bytes =
            body.map(serde_json::to_vec)
                .transpose()
                .map_err(|error| ConnectorError::Setup {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    message: format!("the request body cannot be written: {error}"),
                })?;
        let answer = self
            .send(cx, ARM_SCOPE, |token| {
                let builder = cx
                    .http
                    .request(method.clone(), &sent)
                    .header("Accept", "application/json")
                    .secret_header("Authorization", format!("Bearer {}", token.expose()));
                match &bytes {
                    Some(bytes) => builder
                        .header("Content-Type", "application/json")
                        .body(bytes.clone()),
                    None => builder,
                }
            })
            .await?;
        // A 3xx is a failure: a redirect the client could not follow (no
        // `Location`) is not a rule written (#1142).
        if (200..300).contains(&answer.status) {
            return Ok(Ok(answer));
        }
        let (code, message) = arm_error(&answer);
        Ok(Err(ArmError {
            earlier_copy_may_have_run: answer.earlier_copy_may_have_run,
            method: method.to_string(),
            url: url.split('?').next().unwrap_or_default().to_owned(),
            status: answer.status,
            code,
            message,
        }))
    }

    /// Creates or replaces the analytics rule *rule_id* with *rule*: ARM's
    /// answer, `{}` for none.
    pub async fn create_or_update(
        &self,
        cx: TenantContext<'_>,
        rule_id: &str,
        rule: &Json,
    ) -> Result<Result<Json, ArmError>, ConnectorError> {
        let url = Self::rules_url(cx, Some(rule_id))?;
        Ok(self
            .arm(cx, crate::transport::Method::PUT, &url, Some(rule))
            .await?
            .map(|answer| {
                if answer.body.is_empty() {
                    Json::Object(Object::new())
                } else {
                    answer.json().unwrap_or(Json::Null)
                }
            }))
    }

    /// The analytics rule *rule_id* as the workspace holds it, `None` for a
    /// 404 (`GET` of the resource the `PUT` writes, same `api-version`).
    pub async fn read(
        &self,
        cx: TenantContext<'_>,
        rule_id: &str,
    ) -> Result<Result<Option<Json>, ArmError>, ConnectorError> {
        Ok(match self.read_raw(cx, rule_id).await? {
            Ok(held) => Ok(Some(held)),
            Err(error) if error.status == 404 => Ok(None),
            Err(error) => Err(error),
        })
    }

    /// [`Self::read`] with a `404` kept as the [`ArmError`] ARM answered, so
    /// that `opentide drift` can tell a rule that is gone from a wrong
    /// workspace ([`rule_not_found`]).
    async fn read_raw(
        &self,
        cx: TenantContext<'_>,
        rule_id: &str,
    ) -> Result<Result<Json, ArmError>, ConnectorError> {
        let url = Self::rules_url(cx, Some(rule_id))?;
        match self
            .arm(cx, crate::transport::Method::GET, &url, None)
            .await?
        {
            Ok(answer) => match answer.json() {
                Some(held) => Ok(Ok(held)),
                None => Err(ConnectorError::Answer {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    address: ARM_ENDPOINT.into(),
                    reason: format!(
                        "reading the analytics rule: {}",
                        answer.not_json_page().unwrap_or_default()
                    ),
                    status: Some(answer.status),
                }),
            },
            Err(error) => Ok(Err(error)),
        }
    }

    /// The `DELETE` of the analytics rule *permit* is for.
    async fn send_delete(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<Result<Answer, ArmError>, ConnectorError> {
        let url = Self::rules_url(cx, Some(&permit.spend()))?;
        self.arm(cx, crate::transport::Method::DELETE, &url, None)
            .await
    }

    /// Deletes the analytics rule *permit* is for.
    pub async fn delete(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<Result<(), ArmError>, ConnectorError> {
        Ok(self.send_delete(cx, permit).await?.map(|_| ()))
    }

    /// Every analytics rule of the workspace, following `nextLink`
    /// on ARM's origin only, each once, and for at most
    /// [`crate::paging::MAX_PAGES`] pages ([`crate::paging::NextLinks`]): a
    /// link elsewhere, a repeated one or one past the cap is
    /// [`ConnectorError::Answer`], and the token is never sent there.
    pub async fn list(
        &self,
        cx: TenantContext<'_>,
    ) -> Result<Result<Vec<Json>, ArmError>, ConnectorError> {
        // The first page as `arm` sends it, `api-version` included, so a link
        // back to it is known for the one already followed.
        let first = format!(
            "{}?api-version={ALERT_RULES_API_VERSION}",
            Self::rules_url(cx, None)?
        );
        let refused = |error: crate::paging::LinkError| ConnectorError::Answer {
            platform: PLATFORM.into(),
            tenant: cx.tenant.label.tenant.clone(),
            address: url::Url::parse(&first)
                .map(|url| crate::error::origin(&url))
                .unwrap_or_default(),
            reason: format!("listing the analytics rules: {error}"),
            status: None,
        };
        let mut links = crate::paging::NextLinks::new(&first).map_err(refused)?;
        let mut url = Some(first.clone());
        let mut rules = Vec::new();
        while let Some(current) = url.take() {
            let (items, link) = match self
                .arm(cx, crate::transport::Method::GET, &current, None)
                .await?
            {
                Ok(answer) => match page_of(&answer) {
                    Some(page) => page,
                    None => {
                        return Err(ConnectorError::Answer {
                            platform: PLATFORM.into(),
                            tenant: cx.tenant.label.tenant.clone(),
                            address: ARM_ENDPOINT.into(),
                            reason: format!(
                                "listing the analytics rules: {}",
                                answer.not_json_page().unwrap_or_else(|| {
                                    "the answer is not a page of rules".to_owned()
                                })
                            ),
                            status: Some(answer.status),
                        });
                    }
                },
                Err(error) => return Ok(Err(error)),
            };
            rules.extend(items);
            if let Some(link) = link {
                url = Some(links.follow(&link).map_err(refused)?);
            }
        }
        Ok(Ok(rules))
    }

    /// Runs *request* on the tenant's Log Analytics workspace: the query
    /// with `| take limit+1`, over the window, waiting on the server at most the
    /// request's timeout (600 s).
    pub async fn run(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<QueryOutcome, ConnectorError> {
        Ok(self.timed(cx, request, false).await?.0)
    }

    /// [`run`](Self::run), and how long Log Analytics says the query ran when
    /// `statistics` asks it to.
    // unproved(pending #5282)
    async fn timed(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
        statistics: bool,
    ) -> Result<(QueryOutcome, Option<Duration>), ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        for key in [CREDENTIALS.tenant_id, CREDENTIALS.client_id] {
            cx.tenant.secret(key)?;
        }
        crate::entra::source(cx, CREDENTIALS)?;
        let workspace = cx.tenant.secret("workspace_id")?.expose().to_owned();
        let sent = kql_with_limit(&request.text, request.limit);
        let mut body = Object::new();
        body.insert("query".into(), Json::Str(sent.clone()));
        body.insert(
            "timespan".into(),
            Json::Str(format!(
                "{}/{}",
                serialize_iso(request.window.start),
                serialize_iso(request.window.end)
            )),
        );
        body.insert("workspaces".into(), Json::Null);
        let bytes =
            serde_json::to_vec(&Json::Object(body)).map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.into(),
                tenant: tenant.clone(),
                message: format!("the request body cannot be written: {error}"),
            })?;
        let wait = request.timeout.min(MAX_SERVER_TIMEOUT).as_secs();
        let mut prefer = format!("wait={wait}");
        if statistics {
            prefer.push_str(", include-statistics=true");
        }
        let url = format!(
            "{LOGS_ENDPOINT}/workspaces/{}/query",
            seg(&cx.tenant.label, &workspace)?
        );
        let answer = self
            .send(cx, LOGS_SCOPE, |token| {
                cx.http
                    .request(crate::transport::Method::POST, &url)
                    .header("Accept", "application/json")
                    .secret_header("Authorization", format!("Bearer {}", token.expose()))
                    .header("Content-Type", "application/json")
                    .header("Prefer", prefer.as_str())
                    .body(bytes.clone())
                    // A query only reads: a 408, a 429 or a gateway's 502,
                    // 503 or 504 is sent again, `Retry-After` honoured
                    // (`crate::retry`, #3425).
                    .idempotent()
            })
            .await?;
        if answer.status != 200 {
            return Err(query_failure(&answer, &tenant));
        }
        let Some((columns, rows, partial, warnings)) = result_of(&answer) else {
            return Err(crate::completeness::not_understood(
                PLATFORM,
                &tenant,
                format!("Log Analytics did not answer the search on {tenant} with its results"),
                answer.not_json_detail(),
            ));
        };
        // A partial answer holds its `error` and may hold no table.
        crate::completeness::listing(&answer.body, "/tables", |table| {
            table
                .get("rows")
                .and_then(serde_json::Value::as_array)
                .is_some_and(|rows| rows.iter().all(serde_json::Value::is_array))
        })
        .ok_or_else(|| crate::completeness::unanswered(PLATFORM, &tenant, "Log Analytics"))?;
        let body = serde_json::from_slice::<Json>(&answer.body).ok();
        let member = |name: &str| body.as_ref().and_then(|body| body.get(name));
        let mut completeness = crate::completeness::error_beside_rows(member("error"));
        let run_time = crate::run_time::sentinel(member("statistics"));
        if partial && let Some(said) = warnings.first() {
            completeness = Completeness::Partial(said.clone());
        }
        let truncated = rows.len() > request.limit;
        let outcome = QueryOutcome {
            columns,
            rows: rows.into_iter().take(request.limit).collect(),
            truncated,
            completeness,
            warnings,
            vendor_query_id: None,
            sent: (sent != request.text.trim()).then_some(sent),
            language: Some("kql".into()),
        };
        Ok((outcome, run_time))
    }

    /// `validate query --live`'s check: a search for one row over the
    /// request's window.
    pub async fn check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<LiveCheck, ConnectorError> {
        Ok(self.timed_check(cx, request).await?.0)
    }

    /// [`check`](Self::check), and how long Log Analytics says the query ran.
    // unproved(pending #5282)
    async fn timed_check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<(LiveCheck, Option<Duration>), ConnectorError> {
        let (result, run_time) = self.timed(cx, &request.for_check(), true).await?;
        let check = LiveCheck {
            result: Some(result),
            errors: Vec::new(),
            warnings: Vec::new(),
        };
        Ok((check, run_time))
    }
}

/// The events of a deploy: what it did to the rule.
pub const RULE_CREATED: &str = "sentinel_rule_created";
/// See [`RULE_CREATED`].
pub const RULE_UPDATED: &str = "sentinel_rule_updated";

/// What ARM writes to a rule itself, never a difference: the members beside
/// `properties` ...
const SERVER_FIELDS: [&str; 5] = ["etag", "id", "name", "type", "systemData"];
/// ... and the one inside it.
const SERVER_PROPERTIES: [&str; 1] = ["lastModifiedUtc"];
/// The members ARM answers in its own form of a duration (`PT1H` for the
/// `PT01H00M00S` opentide sends), compared by their seconds.
const DURATIONS: [&str; 4] = [
    "queryFrequency",
    "queryPeriod",
    "suppressionDuration",
    "lookbackDuration",
];

/// Whether the workspace's rule *held* is what a `PUT` of *sent* would leave:
/// a `PUT` replaces the whole resource, so every member opentide sends has
/// the same value on the workspace (`same`), and every other member the
/// workspace has is one ARM writes itself (`SERVER_FIELDS`,
/// `lastModifiedUtc`), is empty (`null`, `false`, `""`, `[]`, `{}`) or is a
/// default ARM gives a member the rule leaves out (`arm_default`). A
/// member opentide sent once and no longer sends keeps its value until a
/// write replaces it: the rule is then not held, and is written.
///
/// A deploy calls this before its `PUT`, and `opentide drift` calls the same
/// function for its verdict ([`crate::connector::Audit::of`]).
pub fn holds(held: &Json, sent: &Json) -> bool {
    same_object(sent, held, Level::Rule)
}

/// Where in a rule an object is: the durations and the defaults ARM fills in
/// are read at the places they live, not by a member's name anywhere.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    /// The request body: `kind` and `properties`.
    Rule,
    /// `properties`.
    Properties,
    /// `incidentConfiguration`.
    IncidentConfiguration,
    /// `incidentConfiguration.groupingConfiguration`.
    Grouping,
    /// Anything below: a `customDetails` key named like a duration is no
    /// duration.
    Other,
}

impl Level {
    /// The level of the member *key* of an object at this level.
    fn below(self, key: &str) -> Level {
        match (self, key) {
            (Level::Rule, "properties") => Level::Properties,
            (Level::Properties, "incidentConfiguration") => Level::IncidentConfiguration,
            (Level::IncidentConfiguration, "groupingConfiguration") => Level::Grouping,
            _ => Level::Other,
        }
    }
}

/// *sent* and *held* as objects: each member sent is the same on the
/// workspace (a missing one is a sent empty value), and each other member
/// the workspace has is ARM's own, empty or a default of ARM's.
fn same_object(sent: &Json, held: &Json, level: Level) -> bool {
    let (Some(sent), Some(held)) = (sent.as_object(), held.as_object()) else {
        return false;
    };
    sent.iter().all(|(key, value)| match held.get(key) {
        Some(have) => same(level, key, value, have),
        // `enabled` is always answered; a rule without it is not held.
        None => key != "enabled" && is_empty(value),
    }) && held.iter().all(|(key, have)| {
        sent.contains_key(key)
            || (level == Level::Rule && SERVER_FIELDS.contains(&key.as_str()))
            || (level == Level::Properties && SERVER_PROPERTIES.contains(&key.as_str()))
            || is_empty(have)
            || (level == Level::Properties && arm_default(key, have))
    })
}

/// What ARM answers for a member of `properties` the rule never sent: a
/// Scheduled rule has the trigger `GreaterThan` `0`.
fn arm_default(key: &str, held: &Json) -> bool {
    match key {
        "triggerOperator" => held.as_str() == Some("GreaterThan"),
        "triggerThreshold" => number(held).as_deref() == Some("0"),
        _ => false,
    }
}

/// Whether the value sent under *key* is the one the workspace holds: the
/// same scalar (a number by its value, `5` and `5.0` alike, a duration by
/// its seconds), the same items in the same order, an object as
/// [`same_object`], or both empty.
fn same(level: Level, key: &str, sent: &Json, held: &Json) -> bool {
    match (sent, held) {
        (Json::Object(_), Json::Object(_)) => same_object(sent, held, level.below(key)),
        (Json::Array(sent), Json::Array(held)) => {
            sent.len() == held.len()
                && sent
                    .iter()
                    .zip(held)
                    .all(|(sent, held)| same(Level::Other, "", sent, held))
        }
        (Json::Str(sent), Json::Str(held))
            if matches!(level, Level::Properties | Level::Grouping) && DURATIONS.contains(&key) =>
        {
            match (
                opentide_compile::duration::sentinel_seconds(sent),
                opentide_compile::duration::sentinel_seconds(held),
            ) {
                (Ok(sent), Ok(held)) => sent == held,
                _ => sent == held,
            }
        }
        _ => match (number(sent), number(held)) {
            (Some(sent), Some(held)) => sent == held,
            _ => sent == held || (is_empty(sent) && is_empty(held)),
        },
    }
}

/// A number as text, `73.0` as `73`, so `73` and `73.0` are one value.
fn number(value: &Json) -> Option<String> {
    match value {
        Json::Int(_) | Json::UInt(_) | Json::Float(_) => {
            let text = value.to_compact();
            Some(text.strip_suffix(".0").map_or(text.clone(), str::to_owned))
        }
        _ => None,
    }
}

/// Whether a value is what ARM answers for a member nobody set: `null`,
/// `false`, an empty string, list or object.
fn is_empty(value: &Json) -> bool {
    match value {
        Json::Null | Json::Bool(false) => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.is_empty(),
        _ => false,
    }
}

/// A page of ARM's list: the rules it holds and the `nextLink` it names;
/// `None` when the answer is not such a page ([`crate::reply::listed_page`]).
fn page_of(answer: &Answer) -> Option<(Vec<Json>, Option<String>)> {
    let page = answer.json()?;
    crate::reply::listed_page(page.get("value"), page.get("nextLink"))
}

/// Log Analytics' answer to a query.
#[derive(Default, Deserialize)]
struct LogsReply {
    /// Set when the result is partial.
    #[serde(default)]
    error: Cut,
    #[serde(default, deserialize_with = "lenient")]
    tables: Vec<Lenient<Obj<LogsTable>>>,
}

/// A partial result's `error`: there (not `null`), and its `message` when it
/// is an object that has one.
#[derive(Default)]
struct Cut {
    present: bool,
    message: Member,
}

impl<'de> Deserialize<'de> for Cut {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Default, Deserialize)]
        struct Message {
            #[serde(default)]
            message: Member,
        }
        Ok(
            match Option::<crate::reply::Reading<Obj<Message>>>::deserialize(deserializer)? {
                None => Self::default(),
                Some(read) => Self {
                    present: true,
                    message: read.or_default().0.message,
                },
            },
        )
    }
}

/// A table of Log Analytics' answer.
#[derive(Default, Deserialize)]
struct LogsTable {
    #[serde(default, deserialize_with = "lenient")]
    columns: Vec<Lenient<Obj<LogsColumn>>>,
    /// Each row a list of cells; anything else is not a row.
    #[serde(default, deserialize_with = "lenient")]
    rows: Vec<Lenient<Option<Vec<Json>>>>,
}

/// A column of a table.
#[derive(Default, Deserialize)]
struct LogsColumn {
    #[serde(default)]
    name: Member,
    #[serde(default, rename = "type")]
    kind: Member,
}

/// A query's result: its columns, its rows, whether it is partial, and the
/// warnings the caller shows.
type LogsResult = (Vec<QueryColumn>, Vec<Row>, bool, Vec<String>);

/// What Log Analytics' 200 answer holds: its first table's columns and
/// rows, whether the result is partial, and the warnings the caller shows;
/// `None` when the answer is not JSON.
fn result_of(answer: &Answer) -> Option<LogsResult> {
    let reply: LogsReply = answer.read()?;
    let mut warnings = Vec::new();
    let partial = reply.error.present;
    if partial {
        warnings.push(format!(
            "partial result: {}",
            reply.error.message.get().map_or_else(
                || "null".to_owned(),
                |message| Json::to_text(&answer.quoted(message)),
            )
        ));
    }
    if reply.tables.len() > 1 {
        warnings.push(format!(
            "the query returned {} tables; showing the first",
            reply.tables.len()
        ));
    }
    let (columns, rows) = reply
        .tables
        .first()
        .map(|table| table_of(&table.0.0))
        .unwrap_or_default();
    Some((columns, rows, partial, warnings))
}

/// ARM's error answer: `{"error": {"code", "message"}}`.
#[derive(Default, Deserialize)]
struct ArmFailure {
    #[serde(default, deserialize_with = "object")]
    error: ArmDetail,
}

/// The `error` of an ARM answer.
#[derive(Default, Deserialize)]
struct ArmDetail {
    #[serde(default)]
    code: Member,
    #[serde(default)]
    message: Member,
}

/// ARM's `error.code` and `error.message`, else the text.
fn arm_error(answer: &Answer) -> (String, String) {
    let head = || answer.text().trim().chars().take(500).collect::<String>();
    // What an error copies out of the answer has the request's credentials
    // masked.
    let said = |member: &Member| {
        member
            .get()
            .filter(|value| value.is_filled())
            .map(|value| Json::to_text(&answer.quoted(value)))
    };
    match answer.read::<ArmFailure>() {
        Some(failure) => (
            said(&failure.error.code).unwrap_or_default(),
            said(&failure.error.message).unwrap_or_else(head),
        ),
        None => (String::new(), head()),
    }
}

/// Log Analytics' error answer: `{"error": {...}}`.
#[derive(Default, Deserialize)]
struct LogsFailure {
    #[serde(default, deserialize_with = "object_or_none")]
    error: Option<LogsError>,
}

/// The `error` of a Log Analytics answer.
#[derive(Default, Deserialize)]
struct LogsError {
    #[serde(default)]
    code: Member,
    #[serde(default)]
    message: Member,
    #[serde(default)]
    target: Member,
    #[serde(default, deserialize_with = "object_or_none")]
    innererror: Option<LogsInner>,
}

/// The `innererror` of a [`LogsError`].
#[derive(Default, Deserialize)]
struct LogsInner {
    #[serde(default)]
    message: Member,
    #[serde(default, deserialize_with = "object_or_none")]
    innererror: Option<LogsInnermost>,
}

/// The `innererror` of a [`LogsInner`].
#[derive(Default, Deserialize)]
struct LogsInnermost {
    #[serde(default)]
    message: Member,
}

/// A member that holds something: not `null`, `false` excepted, nor empty.
fn filled_member(member: &Member) -> Option<&Json> {
    member.get().filter(|value| value.is_filled())
}

/// A query answered with *answer*, not a 200 (#3425): a status that says
/// nothing about the query ([`crate::error::is_inconclusive`]: 5xx, 408,
/// 429) is [`ConnectorError::Inconclusive`], any other a refusal of the
/// query. Both name the status and Log Analytics' `error.code`, and carry its
/// own message without that code again.
fn query_failure(answer: &Answer, tenant: &str) -> ConnectorError {
    let status = answer.status;
    let code = answer.error_code();
    let named = code
        .as_deref()
        .map(|code| format!(" ({code})"))
        .unwrap_or_default();
    let said = inner_message(answer);
    let detail = match code {
        Some(code) if said == code => None,
        Some(code) => Some(
            said.strip_prefix(&format!("{code}: "))
                .map_or_else(|| said.clone(), str::to_owned),
        ),
        None => Some(said),
    };
    if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Log Analytics answered HTTP {status}{named} on {tenant}"),
            detail,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Log Analytics refused the query with HTTP {status}{named} on {tenant}"),
            detail,
        )
    }
}

/// The KQL parser's message inside a Log Analytics error, else the error's
/// `code: message` (and its target), else its HTTP status.
fn inner_message(answer: &Answer) -> String {
    let failure: LogsFailure = answer.read().unwrap_or_default();
    // What an error copies out of the answer has the request's credentials
    // masked.
    let text = |value: &Json| Json::to_text(&answer.quoted(value));
    if let Some(inner) = failure
        .error
        .as_ref()
        .and_then(|error| error.innererror.as_ref())
    {
        if let Some(message) = inner
            .innererror
            .as_ref()
            .and_then(|nested| filled_member(&nested.message))
        {
            return text(message);
        }
        if let Some(message) = filled_member(&inner.message) {
            return text(message);
        }
    }
    match failure.error {
        Some(error) => {
            let field = |member: &Member| {
                member
                    .get()
                    .filter(|value| !value.is_null())
                    .map(text)
                    .filter(|text| !text.is_empty())
            };
            let mut text = match (field(&error.code), field(&error.message)) {
                (Some(code), Some(message)) => format!("{code}: {message}"),
                (Some(text), None) | (None, Some(text)) => text,
                (None, None) => format!("HTTP {}", answer.status),
            };
            if let Some(target) = field(&error.target) {
                text.push_str(&format!(" (target: {target})"));
            }
            text
        }
        None => {
            let reason = crate::transport::StatusCode::from_u16(answer.status)
                .ok()
                .and_then(|status| status.canonical_reason())
                .map(|reason| format!(" {reason}"))
                .unwrap_or_default();
            format!("Log Analytics answered HTTP {}{reason}", answer.status)
        }
    }
}

/// A Log Analytics table: its columns and its rows, each value as
/// azure-monitor-query reads it and opentide writes it (a `datetime` as
/// [`TimeWindow::utc_z`]; `timespan` and `guid` as text).
fn table_of(table: &LogsTable) -> (Vec<QueryColumn>, Vec<Row>) {
    let columns: Vec<(String, Option<String>)> = table
        .columns
        .iter()
        .map(|column| {
            let column = &column.0.0;
            (
                column.name.get().map(Json::to_text).unwrap_or_default(),
                column.kind.get().map(Json::to_text),
            )
        })
        .collect();
    let rows: Vec<Row> = table
        .rows
        .iter()
        .filter_map(|row| row.0.as_ref())
        .map(|values| {
            let mut row = Row::new();
            for ((name, kind), value) in columns.iter().zip(values) {
                row.insert(name.clone(), native(kind.as_deref(), value));
            }
            row
        })
        .collect();
    let columns = columns
        .into_iter()
        .map(|(name, kind)| QueryColumn { name, kind })
        .collect();
    (columns, rows)
}

/// A value of a column of type *kind*, in a JSON-safe form.
fn native(kind: Option<&str>, value: &Json) -> Json {
    match (kind, value) {
        (Some("datetime"), Json::Str(text)) => {
            datetime(text).map_or_else(|| value.clone(), Json::Str)
        }
        (Some("timespan" | "guid"), other) if !matches!(other, Json::Str(_)) => {
            Json::Str(Json::to_text(other))
        }
        _ => value.clone(),
    }
}

/// An ISO 8601 date and time as `json_safe` writes the datetime
/// azure-monitor-query parses it into: UTC milliseconds with `Z` when it
/// has an offset, `isoformat()` when it has none; `None` when it is not one.
fn datetime(text: &str) -> Option<String> {
    let upper = text.to_uppercase();
    if let Ok(at) = upper.parse::<jiff::Timestamp>() {
        return Some(crate::connector::utc_z(at));
    }
    let civil = upper.parse::<jiff::civil::DateTime>().ok()?;
    let mut out = format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}",
        civil.year(),
        civil.month(),
        civil.day(),
        civil.hour(),
        civil.minute(),
        civil.second()
    );
    let micros = civil.subsec_nanosecond() / 1000;
    if micros != 0 {
        out.push_str(&format!(".{micros:06}"));
    }
    Some(out)
}

/// *at* as azure-core's `serialize_iso` writes it: UTC, at least three
/// fractional digits, trailing zeros beyond those dropped, `Z`.
pub fn serialize_iso(at: jiff::Timestamp) -> String {
    let civil = jiff::tz::Offset::UTC.to_datetime(at);
    let micros = format!("{:06}", civil.subsec_nanosecond() / 1000);
    let trimmed = micros.trim_end_matches('0');
    let fraction = format!("{trimmed:0<3}");
    format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}.{fraction}Z",
        civil.year(),
        civil.month(),
        civil.day(),
        civil.hour(),
        civil.minute(),
        civil.second()
    )
}

impl Sentinel {
    /// What a deploy does before its first rule: the workspace's address and
    /// the ARM token ([`Deployer::open`], and [`Prober::probe`]'s first step).
    async fn open_tenant(&self, cx: TenantContext<'_>) -> Result<(), ConnectorError> {
        Self::rules_url(cx, None)?;
        self.token(cx, ARM_SCOPE).await.map(|_| ())
    }
}

impl Prober for Sentinel {
    /// Opens the tenant as a deploy does (the Entra ID sign-in), then reads
    /// the first page of the workspace's analytics rules: `GET
    /// .../alertRules`, which writes nothing and needs the token.
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move {
            self.open_tenant(cx).await?;
            let url = Self::rules_url(cx, None)?;
            match self
                .arm(cx, crate::transport::Method::GET, &url, None)
                .await?
            {
                Ok(_) => Ok(()),
                Err(error) => probe_verdict(
                    PLATFORM,
                    &cx.tenant.label.tenant,
                    "reading the analytics rules",
                    error.status,
                ),
            }
        })
    }
}

impl Deployer for Sentinel {
    /// A closed change's staging copy (sentinel 1.7, retiring a closed pull
    /// request): the analytics rule read by its id, then deleted only when
    /// the id is the rule's uuid and the read answers that rule, of `kind`
    /// `Scheduled` or `NRT`, the only kinds deploy writes. ARM's own
    /// not-found, to the read or the delete, is gone.
    ///
    /// # Errors
    ///
    /// A read that fails or is not that rule, or a `DELETE` ARM refuses (the
    /// rule's failure: the caller keeps the binding); a refused credential or
    /// a connection that fails (the tenant's).
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::StagedDelete,
    ) -> BoxFuture<'a, Result<crate::connector::Retired, crate::connector::DeployError>> {
        Box::pin(self.retire(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }

    /// The workspace's address and the ARM token, signed in once: the
    /// first rule's request reuses it.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(self.open_tenant(cx))
    }

    /// The analytics rule `rule_id` (the rule's UUID): `PUT` with the
    /// compiled rule (a disabled rule is the rule with `enabled` false),
    /// `DELETE` for a delete of a rule the workspace holds.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            let refused = |error: ArmError| {
                ConnectorError::refused(
                    PLATFORM,
                    &cx.tenant.label.tenant,
                    Some(error.status),
                    error.to_string(),
                    None,
                )
            };
            if request.operation == Operation::Delete {
                // Read first, as a write does: ARM answers the `DELETE` of a
                // rule the workspace does not hold with a success (`204`), so
                // only the read tells a rule gone already from one deleted
                // (#3849). Only ARM's own "no such rule" is gone; any other
                // `404` is the route's (a workspace, a resource group that is
                // not there) and fails the rule.
                let gone = match self.read_raw(cx, &request.rule_id).await? {
                    Ok(_) => false,
                    Err(error)
                        if error.status == 404 && rule_not_found(&error, &request.rule_id) =>
                    {
                        true
                    }
                    Err(error) => return Err(refused(error).into()),
                };
                if !gone {
                    // Its id is the rule's uuid, the address opentide derives.
                    let id = request.rule_id.as_str();
                    let permit = match request.cleared().permit(id, Identity::Proven) {
                        Ok(permit) => permit,
                        Err(why) => {
                            let tenant = &cx.tenant.label.tenant;
                            return kept_delete("Sentinel rule", id, (tenant, None), why);
                        }
                    };
                    match self.delete(cx, permit).await? {
                        // Gone after a copy of the `DELETE` that may have
                        // run: that copy deleted it (#5153).
                        Err(error)
                            if error.earlier_copy_may_have_run
                                && error.status == 404
                                && rule_not_found(&error, &request.rule_id) => {}
                        deleted => deleted.map_err(refused)?,
                    }
                }
                return Ok(DeployOutcome {
                    id_change: None,
                    sysdig: None,
                    sysdig_beside: None,
                    events: if gone {
                        vec![
                            DeployEvent::new(crate::connector::RULE_GONE)
                                .with_field("rule_id", request.rule_id.clone()),
                        ]
                    } else {
                        Vec::new()
                    },
                    remote_id: None,
                    operation: request.operation,
                    warnings: Vec::new(),
                    released: false,
                });
            }
            let body: Json =
                serde_json::from_slice(&request.body).map_err(|error| ConnectorError::Setup {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    message: format!("the compiled rule is not JSON: {error}"),
                })?;
            // Read before writing (OT-3): a rule the workspace already holds
            // as the request has it is not written, and a failed read fails
            // the rule: it never falls through to the `PUT`.
            let event = match self.read(cx, &request.rule_id).await?.map_err(refused)? {
                None => RULE_CREATED,
                Some(held) if holds(&held, &body) => RULE_UNCHANGED,
                Some(_) => RULE_UPDATED,
            };
            if event != RULE_UNCHANGED {
                self.create_or_update(cx, &request.rule_id, &body)
                    .await?
                    .map_err(refused)?;
            }
            Ok(DeployOutcome {
                id_change: None,
                sysdig: None,
                sysdig_beside: None,
                events: vec![
                    DeployEvent::new(event).with_field("rule_id", request.rule_id.clone()),
                ],
                remote_id: Some(request.rule_id.clone()),
                operation: request.operation,
                warnings: Vec::new(),
                released: false,
            })
        })
    }
}

/// What ARM does to an analytics rule between the `PUT` and the `GET`, as
/// [`holds`] reads it (`opentide drift`): the members ARM writes itself
/// (`SERVER_FIELDS`, `lastModifiedUtc`), the durations it answers in its
/// own form, compared by their seconds (`DURATIONS`), and the trigger it
/// gives a rule that sends none (`arm_default`). A `PUT` replaces the whole
/// rule, so a member set by hand in the portal is a difference.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &[
        "etag",
        "id",
        "name",
        "type",
        "systemData",
        "properties.lastModifiedUtc",
    ],
    report_added: true,
    default: drift_default,
    durations: &[
        "properties.queryFrequency",
        "properties.queryPeriod",
        "properties.suppressionDuration",
        "properties.incidentConfiguration.groupingConfiguration.lookbackDuration",
    ],
    seconds: drift_seconds,
    sets: &[],
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    // ARM ids and the people behind `systemData` are the server's, never
    // compared; the tenant's own identifiers are masked from every printed
    // value (`crate::drift::mask`).
    secrets: &[],
    omitted: crate::drift::no_default,
    required: &["enabled"],
    null_is_absent: false,
    empties_equal: true,
    false_is_empty: true,
};

/// [`DRIFT`]'s defaults: ARM's trigger ([`arm_default`]).
fn drift_default(pattern: &str, value: &Json) -> bool {
    pattern
        .strip_prefix("properties.")
        .is_some_and(|key| arm_default(key, value))
}

/// [`DRIFT`]'s durations: an ISO 8601 duration's seconds, in opentide's form
/// or ARM's.
fn drift_seconds(text: &str) -> Option<i64> {
    opentide_compile::duration::sentinel_seconds(text)
        .ok()
        .and_then(|seconds| i64::try_from(seconds).ok())
}

impl crate::connector::Auditor for Sentinel {
    /// The `GET` of the analytics rule a deploy makes before its `PUT`, and
    /// the verdict of the deploy's own check ([`holds`]): the rule is in sync
    /// when a deploy would not write it. [`DRIFT`] lists the fields that
    /// differ.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        Box::pin(async move {
            self.open_tenant(cx).await?;
            use crate::connector::{AuditError, AuditFailure};
            let held = match self.read_raw(cx, &request.rule_id).await? {
                Ok(held) => Some(held),
                Err(error) if error.status == 404 && rule_not_found(&error, &request.rule_id) => {
                    None
                }
                // Any other `404` is the route's (a workspace, a resource
                // group or a subscription that is not there): every rule of
                // the tenant would read alike.
                Err(error) if error.status == 404 => {
                    return Err(AuditError::with_status(AuditFailure::Route, 404));
                }
                Err(error) => return Err(AuditError::answered(error.status)),
            };
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

/// Whether an ARM `404` to a read of `rule_id` is ARM's answer for that
/// rule: the error `code` is `ResourceNotFound` (or Sentinel's `NotFound`),
/// and its `message` says "not found" and names the rule's resource name as
/// a token of its own (after a `'` or a `/`, before a `'`). ARM words a
/// missing resource as "The Resource '<type>/<name>' under resource group
/// '<group>' was not found." ([Resource not found errors][arm]), Sentinel
/// as "Alert rule with id '<name>' was not found."; a missing parent has its
/// own code (`ResourceGroupNotFound`, `SubscriptionNotFound`,
/// `ParentResourceNotFound`, `WorkspaceNotFound`) and is the route's, like a
/// body that is not an ARM error (no code), a message that names another
/// resource or none, and one that only quotes the request's path ("no route
/// GET …/alertRules/<name>"). The answer of a workspace that is missing or
/// not onboarded is not verified live (sentinel-1.0, 1.4).
///
/// [arm]: https://learn.microsoft.com/en-us/azure/azure-resource-manager/troubleshooting/error-not-found
fn rule_not_found(error: &ArmError, rule_id: &str) -> bool {
    let message = error.message.to_lowercase();
    let name = rule_id.to_lowercase();
    !name.is_empty()
        && (error.code.eq_ignore_ascii_case("ResourceNotFound")
            || error.code.eq_ignore_ascii_case("NotFound"))
        && message.contains("not found")
        && (message.contains(&format!("'{name}'")) || message.contains(&format!("/{name}'")))
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has
/// none): [`holds`] decides, [`DRIFT`] explains, each on the body with its
/// placeholders replaced by what the tenant holds. The read-back's whole
/// comparison, apart from the read, which the parity fixtures run.
pub fn audit_held(
    request: &crate::connector::AuditRequest,
    held: Option<&Json>,
) -> crate::connector::Audit {
    crate::connector::Audit::of(
        request.expect,
        held,
        |held| {
            !holds(
                held,
                &crate::drift::resolve_placeholders(&request.body, held),
            )
        },
        |held| {
            let sent = crate::drift::resolve_placeholders(&request.body, held);
            crate::drift::diff(&sent, held, &DRIFT)
        },
    )
}

impl QueryRunner for Sentinel {
    /// A Log Analytics query over the request's window.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(Sentinel::run(self, cx, request))
    }
}

impl LiveValidator for Sentinel {
    /// A search for one row over the request's window.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(self.check(cx, request))
    }

    fn validate_timed<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<(LiveCheck, Option<Duration>), ConnectorError>> {
        Box::pin(self.timed_check(cx, request))
    }
}

impl Platform for Sentinel {
    fn id(&self) -> &'static str {
        PLATFORM
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn prober(&self) -> Option<&dyn Prober> {
        Some(self)
    }

    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self)
    }

    fn query_runner(&self) -> Option<&dyn QueryRunner> {
        Some(self)
    }

    fn auditor(&self) -> Option<&dyn crate::connector::Auditor> {
        Some(self)
    }

    fn backtester(&self) -> Option<&dyn crate::backtest::Backtester> {
        Some(&self.backtest)
    }
}

/// The kinds of analytics rule deploy writes: the only ones retire deletes.
const WRITTEN_KINDS: [&str; 2] = ["Scheduled", "NRT"];

impl Sentinel {
    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &crate::connector::StagedDelete,
    ) -> Result<crate::connector::Retired, crate::connector::DeployError> {
        use crate::connector::Retired;
        let id = request.id();
        let tenant = cx.tenant.label.tenant.as_str();
        // The id is the bare uuid deploy writes; any other id names a rule
        // opentide did not write under this rule (sentinel 1.7, ownership).
        if id != request.uuid() {
            return Ok(Retired::Left(format!(
                "Sentinel rule {id:?} of tenant {tenant:?} is not proven opentide's: retire \
                 deletes only {:?}, the id deploy writes for the rule",
                request.uuid()
            )));
        }
        let held = match self.read_raw(cx, id).await? {
            Ok(held) => held,
            Err(error) if error.status == 404 && rule_not_found(&error, id) => {
                return Ok(Retired::Gone);
            }
            Err(error) => return Err(retire_refused(cx, error)),
        };
        // A `2xx` that is not this rule (a proxy's `{}`, another rule's
        // name, no `kind`) proves nothing: nothing is deleted on it.
        let kind = match &held {
            Json::Object(rule)
                if rule
                    .get("name")
                    .is_none_or(|name| name.as_str() == Some(id)) =>
            {
                rule.get("kind").and_then(Json::as_str)
            }
            _ => None,
        };
        let Some(kind) = kind else {
            return Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                None,
                format!(
                    "ARM's answer for the analytics rule {id} is not that rule; it is left for \
                     the next run"
                ),
                None,
            )
            .into());
        };
        if !WRITTEN_KINDS.contains(&kind) {
            return Ok(Retired::Left(format!(
                "Sentinel rule {id:?} of tenant {tenant:?} is of kind {kind:?}, which deploy \
                 never writes (only Scheduled or NRT): not proven opentide's"
            )));
        }
        let permit = match request.permit(&format!("Sentinel rule {id:?}"), tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        match self.send_delete(cx, permit).await? {
            // A `200` or `204` is deleted; another `2xx` (a `202` that only
            // accepted it) is not (sentinel 1.7, retire step 3).
            Ok(answer) if matches!(answer.status, 200 | 204) => Ok(Retired::Deleted),
            Ok(answer) => Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                Some(answer.status),
                format!(
                    "ARM answered the DELETE of the analytics rule {id} with HTTP {}, not 200 \
                     or 204; it is left for the next run",
                    answer.status
                ),
                None,
            )
            .into()),
            Err(error) if error.status == 404 && rule_not_found(&error, id) => {
                Ok(Retired::Gone.deleted_if(error.earlier_copy_may_have_run))
            }
            Err(error) => Err(retire_refused(cx, error)),
        }
    }
}

/// The error a refused retire read or `DELETE` is: a `401` or `403` refuses
/// the credential, the tenant's ([`ConnectorError::Authentication`]), so
/// its other copies are not asked for; any other status fails the rule.
fn retire_refused(cx: TenantContext<'_>, error: ArmError) -> crate::connector::DeployError {
    let tenant = &cx.tenant.label.tenant;
    if matches!(error.status, 401 | 403) {
        return ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(error.status),
            error.to_string(),
        )
        .into();
    }
    ConnectorError::refused(
        PLATFORM,
        tenant,
        Some(error.status),
        error.to_string(),
        None,
    )
    .into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sentinel_can_be_read_back_for_drift() {
        assert!(Sentinel::new().auditor().is_some());
    }

    fn arm(code: &str, message: &str) -> ArmError {
        ArmError {
            earlier_copy_may_have_run: false,
            method: "GET".into(),
            url: "https://management.azure.com/x".into(),
            status: 404,
            code: code.into(),
            message: message.into(),
        }
    }

    /// ARM's or Sentinel's "not found" naming the rule as a token of its
    /// own (after `/` or `'`, before `'`, in either case) is the rule's; each
    /// part missing alone makes it the route's (#3849).
    #[test]
    fn a_rule_is_not_found_only_when_the_words_name_it_as_a_token() {
        const ID: &str = "rule-1";
        for (code, message) in [
            (
                "ResourceNotFound",
                "The Resource 'Microsoft.SecurityInsights/alertRules/rule-1' under resource \
                 group 'soc-rg' was not found.",
            ),
            ("NotFound", "Alert rule with id 'RULE-1' was not found."),
            ("notfound", "Alert rule with id 'rule-1' was NOT FOUND."),
        ] {
            assert!(rule_not_found(&arm(code, message), ID), "{code}: {message}");
        }
        for (code, message) in [
            // Another code: a parent's, or none.
            ("ResourceGroupNotFound", "alertRules/rule-1' was not found."),
            ("", "Alert rule with id 'rule-1' was not found."),
            // No "not found": the stand-in's fallback quotes the path.
            (
                "NotFound",
                "no route GET /subscriptions/s/alertRules/rule-1'",
            ),
            // The id, not as a token: after another character, before
            // another, or a longer id.
            ("NotFound", "Alert rule with id 'xrule-1' was not found."),
            ("NotFound", "Alert rule with id 'rule-1x' was not found."),
            (
                "NotFound",
                "no route GET /alertRules/rule-1?api-version=1 not found",
            ),
            ("NotFound", "Alert rule with id /rule-1 was not found."),
            ("NotFound", "Alert rule with id 'rule-2' was not found."),
        ] {
            assert!(
                !rule_not_found(&arm(code, message), ID),
                "{code}: {message}"
            );
        }
        // No id names nothing, not even an empty token.
        assert!(!rule_not_found(
            &arm("NotFound", "Alert rule with id '' was not found."),
            ""
        ));
        // A token after one that is not: the second names the rule.
        assert!(rule_not_found(
            &arm("NotFound", "xrule-1 or 'rule-1' was not found."),
            ID
        ));
    }
    use crate::answer::{TEST_BEARER, answer_to_bearer};

    #[test]
    fn arm_and_log_analytics_errors_do_not_quote_the_bearer() {
        let arm = answer_to_bearer(&format!(
            r#"{{"error":{{"code":"c","message":"bad {TEST_BEARER}"}}}}"#
        ));
        assert_eq!(arm_error(&arm), ("c".to_owned(), "bad ***".to_owned()));
        let inner = answer_to_bearer(&format!(
            r#"{{"error":{{"innererror":{{"message":"parse {TEST_BEARER}"}}}}}}"#
        ));
        assert_eq!(inner_message(&inner), "parse ***");
        let plain = answer_to_bearer(&format!(
            r#"{{"error":{{"code":"c","message":"no {TEST_BEARER}"}}}}"#
        ));
        let message = inner_message(&plain);
        assert!(!message.contains(TEST_BEARER), "{message}");
    }

    #[test]
    fn a_partial_result_message_does_not_quote_the_bearer() {
        let mut answer = answer_to_bearer(&format!(
            r#"{{"error":{{"message":"cut {TEST_BEARER}"}},"tables":[{{"rows":[["{TEST_BEARER}"]]}}]}}"#
        ));
        answer.status = 200;
        let (_, rows, partial, warnings) = result_of(&answer).unwrap();
        assert!(partial);
        assert_eq!(warnings, ["partial result: cut ***"]);
        assert_eq!(
            rows[0].values().next().and_then(Json::as_str),
            None,
            "a row without columns holds no cell"
        );
        assert!(answer.text().contains("***"), "the text quotes masked");
        assert!(
            String::from_utf8_lossy(&answer.body).contains(TEST_BEARER),
            "rows are data"
        );
    }

    /// An answer with `body`, status `status`.
    fn answered(status: u16, body: &str) -> Answer {
        let mut answer = answer_to_bearer(body);
        answer.status = status;
        answer
    }

    fn page(body: &str) -> Option<(Vec<String>, Option<String>)> {
        page_of(&answered(200, body))
            .map(|(items, link)| (items.iter().map(Json::to_compact).collect::<Vec<_>>(), link))
    }

    /// What the list reads of a page: the rules of `value` and the `nextLink`,
    /// none when it is absent, `null` or empty. Any other answer is no page:
    /// read as an empty or a last one, it would leave rules out in silence
    /// (#4803).
    #[test]
    fn a_page_gives_its_rules_and_its_link_and_anything_else_is_no_page() {
        assert_eq!(
            page(r#"{"value":[{"b":1,"a":2}],"nextLink":"https://x/y"}"#),
            Some((vec![r#"{"b":1,"a":2}"#.into()], Some("https://x/y".into())))
        );
        for last in [
            r#"{"value":[]}"#,
            r#"{"value":[],"nextLink":null}"#,
            r#"{"value":[],"nextLink":""}"#,
        ] {
            assert_eq!(page(last), Some((Vec::new(), None)), "{last}");
        }
        for body in [
            r#"{"value":[{},3]}"#,
            r#"{"value":{"a":1},"nextLink":""}"#,
            r#"{"value":"x","nextLink":5}"#,
            r#"{"value":null,"nextLink":null}"#,
            r#"{"value":[],"nextLink":[1]}"#,
            "{}",
            "[1,2]",
            "null",
            "7",
        ] {
            assert_eq!(page(body), None, "{body}");
        }
        assert_eq!(page("<html>"), None);
        assert_eq!(page(""), None);
    }

    /// A result as the tests compare it: columns as (name, type), rows as JSON,
    /// whether it is partial, and its warnings.
    type Read = (
        Vec<(String, Option<String>)>,
        Vec<String>,
        bool,
        Vec<String>,
    );

    fn result(body: &str) -> Read {
        let (columns, rows, partial, warnings) = result_of(&answered(200, body)).unwrap();
        (
            columns.into_iter().map(|c| (c.name, c.kind)).collect(),
            rows.iter()
                .map(|row| Json::Object(row.clone()).to_compact())
                .collect(),
            partial,
            warnings,
        )
    }

    /// The first table's columns and rows as the client has always read
    /// them: a member of the wrong type is a member that is not there.
    #[test]
    fn a_result_reads_the_first_table_and_ignores_what_is_not_there() {
        let table = r#"{"columns":[{"name":"n","type":"long"},{"name":"t","type":"datetime"}],"rows":[[1,"2026-10-27T09:51:00+02:00"],"skipped",[2],[3,"x","extra"]]}"#;
        let (columns, rows, partial, warnings) = result(&format!(r#"{{"tables":[{table}]}}"#));
        assert_eq!(
            columns,
            [
                ("n".into(), Some("long".into())),
                ("t".into(), Some("datetime".into()))
            ]
        );
        assert_eq!(
            rows,
            [
                r#"{"n":1,"t":"2026-10-27T07:51:00.000Z"}"#,
                r#"{"n":2}"#,
                r#"{"n":3,"t":"x"}"#
            ]
        );
        assert!(!partial);
        assert!(warnings.is_empty());
        // Two tables: the first, and a warning.
        let (_, rows, _, warnings) = result(&format!(r#"{{"tables":[{table},{table}]}}"#));
        assert_eq!(rows.len(), 3);
        assert_eq!(warnings, ["the query returned 2 tables; showing the first"]);
        // A column that is no object has no name; a numeric name and type are text.
        let (columns, rows, _, _) =
            result(r#"{"tables":[{"columns":["x",{"name":7,"type":8},{}],"rows":[[1,2,3]]}]}"#);
        assert_eq!(
            columns,
            [
                (String::new(), None),
                ("7".into(), Some("8".into())),
                (String::new(), None)
            ]
        );
        assert_eq!(rows, [r#"{"":3,"7":2}"#]);
        // Anything else: no table.
        for body in [
            "{}",
            r#"{"tables":{}}"#,
            r#"{"tables":"x"}"#,
            r#"{"tables":[]}"#,
            r#"{"tables":["x"]}"#,
            r#"{"tables":[{"columns":5,"rows":5}]}"#,
            "[1]",
            "null",
        ] {
            assert_eq!(
                result(body),
                (Vec::new(), Vec::new(), false, Vec::new()),
                "{body}"
            );
        }
        assert!(result_of(&answered(200, "<html>")).is_none());
    }

    /// An `error` is a partial result unless it is `null`, and says its
    /// `message`, or `null` when it has none.
    #[test]
    fn a_partial_result_says_its_message_or_null() {
        for (body, message) in [
            (r#"{"error":{"message":"cut"}}"#, "cut"),
            (r#"{"error":{"message":5}}"#, "5"),
            (r#"{"error":{"message":null}}"#, "null"),
            (r#"{"error":{"message":{"a":1}}}"#, r#"{"a":1}"#),
            (r#"{"error":{}}"#, "null"),
            (r#"{"error":"cut"}"#, "null"),
            (r#"{"error":[1]}"#, "null"),
            (r#"{"error":false}"#, "null"),
        ] {
            let (_, _, partial, warnings) = result(body);
            assert!(partial, "{body}");
            assert_eq!(warnings, [format!("partial result: {message}")], "{body}");
        }
        let (_, _, partial, warnings) = result(r#"{"error":null,"tables":[]}"#);
        assert!(!partial && warnings.is_empty());
    }

    /// ARM's `error.code` and `error.message`, each as text when it is
    /// there; the answer's first 500 characters for a message that is not.
    #[test]
    fn an_arm_error_says_its_code_and_message_or_the_text() {
        let error = |body: &str| arm_error(&answered(409, body));
        assert_eq!(
            error(r#"{"error":{"code":"Conflict","message":"busy"}}"#),
            ("Conflict".into(), "busy".into())
        );
        assert_eq!(
            error(r#"{"error":{"code":404,"message":{"a":1}}}"#),
            ("404".into(), r#"{"a":1}"#.into())
        );
        let text = r#"{"error":{"code":"","message":null}}"#;
        assert_eq!(error(text), (String::new(), text.into()));
        for body in [
            r#"{"error":"oops"}"#,
            r#"{"error":{}}"#,
            r#"{"error":[1]}"#,
            r#"{"other":1}"#,
            "[1]",
            "no json",
        ] {
            assert_eq!(error(body), (String::new(), body.into()), "{body}");
        }
    }

    /// A query's failure names the status and `error.code` (#3425): a 5xx, a
    /// 408 or a 429 is inconclusive, any other status a refusal; the
    /// detail is Log Analytics' own message without the code again.
    #[test]
    fn a_failed_query_is_inconclusive_or_refused_by_its_status() {
        let failure = |status: u16, body: &str| match query_failure(&answered(status, body), "lab")
        {
            ConnectorError::Inconclusive {
                message,
                status: kept,
                detail,
                ..
            } => {
                assert_eq!(kept, status);
                ("inconclusive", message, detail)
            }
            ConnectorError::Refused {
                message, detail, ..
            } => ("refused", message, detail),
            other => panic!("{other:?}"),
        };
        let unavailable = r#"{"error":{"code":"ServiceUnavailable","message":"Unexpected Error"}}"#;
        assert_eq!(
            failure(503, unavailable),
            (
                "inconclusive",
                "Log Analytics answered HTTP 503 (ServiceUnavailable) on lab".to_owned(),
                Some("Unexpected Error".to_owned())
            )
        );
        let semantic = r#"{"error":{"code":"BadArgumentError","message":"The request had some invalid properties","innererror":{"code":"SemanticError","message":"'whre' is not a function"}}}"#;
        assert_eq!(
            failure(400, semantic),
            (
                "refused",
                "Log Analytics refused the query with HTTP 400 (BadArgumentError) on lab"
                    .to_owned(),
                Some("'whre' is not a function".to_owned())
            )
        );
        assert_eq!(
            failure(429, "throttled"),
            (
                "inconclusive",
                "Log Analytics answered HTTP 429 on lab".to_owned(),
                Some("Log Analytics answered HTTP 429 Too Many Requests".to_owned())
            )
        );
        assert_eq!(
            failure(500, r#"{"error":{"code":"InternalServerError"}}"#),
            (
                "inconclusive",
                "Log Analytics answered HTTP 500 (InternalServerError) on lab".to_owned(),
                None
            )
        );
        assert_eq!(
            failure(408, r#"{"error":{"code":"c","message":"m","target":"t"}}"#),
            (
                "inconclusive",
                "Log Analytics answered HTTP 408 (c) on lab".to_owned(),
                Some("m (target: t)".to_owned())
            )
        );
        // A message that does not start with the code is kept whole.
        assert_eq!(
            failure(
                404,
                r#"{"error":{"code":"NotFound","innererror":{"message":"no workspace"}}}"#
            ),
            (
                "refused",
                "Log Analytics refused the query with HTTP 404 (NotFound) on lab".to_owned(),
                Some("no workspace".to_owned())
            )
        );
        assert_eq!(failure(407, "").0, "refused");
        assert_eq!(failure(499, "").0, "refused");
        assert_eq!(failure(599, "").0, "inconclusive");
    }

    /// The message of a Log Analytics error: the KQL parser's, the
    /// error's `code: message (target: …)`, or its HTTP status.
    #[test]
    fn a_log_analytics_error_says_the_deepest_message_it_has() {
        let message = |body: &str| inner_message(&answered(400, body));
        for (body, expected) in [
            (
                r#"{"error":{"code":"c","message":"m","innererror":{"message":"inner","innererror":{"message":"deepest"}}}}"#,
                "deepest",
            ),
            (
                r#"{"error":{"code":"c","innererror":{"message":"inner"}}}"#,
                "inner",
            ),
            (
                r#"{"error":{"code":"c","innererror":{"message":"","innererror":{"message":null}}}}"#,
                "c",
            ),
            (r#"{"error":{"code":"c","message":"m"}}"#, "c: m"),
            (
                r#"{"error":{"code":"c","message":"m","target":"t"}}"#,
                "c: m (target: t)",
            ),
            (r#"{"error":{"code":"c"}}"#, "c"),
            (r#"{"error":{"message":"m"}}"#, "m"),
            (
                r#"{"error":{"code":5,"message":null,"target":6}}"#,
                "5 (target: 6)",
            ),
            (r#"{"error":{"code":"","message":""}}"#, "HTTP 400"),
            (r#"{"error":{}}"#, "HTTP 400"),
            (r#"{"error":{"innererror":"x"}}"#, "HTTP 400"),
            (
                r#"{"error":{"innererror":{"innererror":"x","message":"inner"}}}"#,
                "inner",
            ),
            (
                r#"{"error":"oops"}"#,
                "Log Analytics answered HTTP 400 Bad Request",
            ),
            (
                r#"{"error":[{"message":"m"}]}"#,
                "Log Analytics answered HTTP 400 Bad Request",
            ),
            ("{}", "Log Analytics answered HTTP 400 Bad Request"),
            ("[1]", "Log Analytics answered HTTP 400 Bad Request"),
            ("no json", "Log Analytics answered HTTP 400 Bad Request"),
        ] {
            assert_eq!(message(body), expected, "{body}");
        }
    }

    #[test]
    fn instants_serialise_as_azure_core_writes_them() {
        let at = |text: &str| text.parse::<jiff::Timestamp>().unwrap();
        assert_eq!(
            serialize_iso(at("2026-10-26T08:00:00Z")),
            "2026-10-26T08:00:00.000Z"
        );
        assert_eq!(
            serialize_iso(at("2026-10-26T08:00:00.25Z")),
            "2026-10-26T08:00:00.250Z"
        );
        assert_eq!(
            serialize_iso(at("2026-10-26T08:00:00.123456Z")),
            "2026-10-26T08:00:00.123456Z"
        );
    }

    #[test]
    fn datetime_cells_read_as_json_safe_writes_them() {
        assert_eq!(
            datetime("2026-10-27T07:51:00.1234567Z").as_deref(),
            Some("2026-10-27T07:51:00.123Z")
        );
        assert_eq!(
            datetime("2026-10-27T09:51:00+02:00").as_deref(),
            Some("2026-10-27T07:51:00.000Z")
        );
        assert_eq!(
            datetime("2026-10-27T07:51:00").as_deref(),
            Some("2026-10-27T07:51:00")
        );
        assert_eq!(datetime("not a date"), None);
        assert_eq!(native(Some("guid"), &Json::Int(3)), Json::Str("3".into()));
    }

    /// `opentide drift` finds no drift exactly where a deploy finds the
    /// rule held and sends nothing ([`holds`]).
    #[test]
    fn drift_agrees_with_the_deploys_read_before_write() {
        let parse = |text: &str| serde_json::from_str::<Json>(text).unwrap_or(Json::Null);
        let sent = parse(
            r#"{"kind": "Scheduled", "properties": {"displayName": "r", "enabled": true,
                "query": "T | take 1", "queryFrequency": "PT01H00M00S", "severity": "High",
                "incidentConfiguration": {"createIncident": true, "groupingConfiguration":
                {"enabled": false, "lookbackDuration": "PT05H00M00S"}}}}"#,
        );
        let held = [
            // As ARM answers it: its own members, durations, defaults.
            r#"{"id": "/x", "etag": "1", "name": "u", "type": "t", "kind": "Scheduled",
                "properties": {"displayName": "r", "enabled": true, "query": "T | take 1",
                "queryFrequency": "PT1H", "severity": "High", "lastModifiedUtc": "now",
                "triggerOperator": "GreaterThan", "triggerThreshold": 0, "tactics": [],
                "incidentConfiguration": {"createIncident": true, "groupingConfiguration":
                {"enabled": false, "lookbackDuration": "PT5H"}}}}"#,
            // The query edited in the portal.
            r#"{"kind": "Scheduled", "properties": {"displayName": "r", "enabled": true,
                "query": "T | take 2", "queryFrequency": "PT1H", "severity": "High",
                "incidentConfiguration": {"createIncident": true, "groupingConfiguration":
                {"enabled": false, "lookbackDuration": "PT5H"}}}}"#,
            // Disabled in the portal.
            r#"{"kind": "Scheduled", "properties": {"displayName": "r", "enabled": false,
                "query": "T | take 1", "queryFrequency": "PT1H", "severity": "High",
                "incidentConfiguration": {"createIncident": true, "groupingConfiguration":
                {"enabled": false, "lookbackDuration": "PT5H"}}}}"#,
            // A member set by hand that the `PUT` would drop.
            r#"{"kind": "Scheduled", "properties": {"displayName": "r", "enabled": true,
                "query": "T | take 1", "queryFrequency": "PT1H", "severity": "High",
                "tactics": ["Execution"],
                "incidentConfiguration": {"createIncident": true, "groupingConfiguration":
                {"enabled": false, "lookbackDuration": "PT5H"}}}}"#,
        ];
        let expected_paths = [
            Vec::<&str>::new(),
            vec!["properties.query"],
            vec!["properties.enabled"],
            vec!["properties.tactics"],
        ];
        for (held, paths) in held.iter().zip(expected_paths) {
            let held = parse(held);
            let found = crate::drift::diff(&sent, &held, &DRIFT);
            assert_eq!(holds(&held, &sent), found.is_empty(), "{held:?}");
            let found: Vec<&str> = found.iter().map(|d| d.path.as_str()).collect();
            assert_eq!(found, paths);
        }
    }
}
