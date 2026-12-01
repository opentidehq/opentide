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

use opentide_compile::deploy::PATH_SEGMENT;
use opentide_compile::json::{Json, Object};
use percent_encoding::utf8_percent_encode;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, DeployEvent, DeployOutcome, DeployRequest, Deployer, LiveCheck, LiveValidator,
    Operation, Platform, Prober, QueryColumn, QueryOutcome, QueryRequest, QueryRunner,
    RULE_UNCHANGED, Row, TenantContext, kql_with_limit, probe_verdict,
};
use crate::entra::{CredentialNames, FederationNames};
use crate::error::ConnectorError;
use crate::retry::RetryPolicy;
use crate::token::TokenCache;
use crate::{HttpSettings, Secret};

/// The platform's identifier.
pub const PLATFORM: &str = "sentinel";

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
}

/// The Sentinel connector.
#[derive(Debug, Default)]
pub struct Sentinel {
    tokens: Arc<TokenCache>,
}

impl Sentinel {
    /// A connector with no token yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// A connector whose tokens are kept in *tokens*.
    pub fn with_tokens(tokens: Arc<TokenCache>) -> Self {
        Self { tokens }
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
            utf8_percent_encode(subscription, PATH_SEGMENT),
            utf8_percent_encode(group, PATH_SEGMENT),
            utf8_percent_encode(workspace, PATH_SEGMENT)
        );
        if let Some(rule_id) = rule_id {
            url.push('/');
            url.extend(utf8_percent_encode(rule_id, PATH_SEGMENT));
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
                    .header("Authorization", format!("Bearer {}", token.expose()));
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
        let url = Self::rules_url(cx, Some(rule_id))?;
        match self
            .arm(cx, crate::transport::Method::GET, &url, None)
            .await?
        {
            Ok(answer) => match answer.json() {
                Some(held) => Ok(Ok(Some(held))),
                None => Err(ConnectorError::Answer {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    address: ARM_ENDPOINT.into(),
                    reason: format!(
                        "reading the analytics rule: {}",
                        answer.not_json_page().unwrap_or_default()
                    ),
                }),
            },
            Err(error) if error.status == 404 => Ok(Ok(None)),
            Err(error) => Ok(Err(error)),
        }
    }

    /// Deletes the analytics rule *rule_id*.
    pub async fn delete(
        &self,
        cx: TenantContext<'_>,
        rule_id: &str,
    ) -> Result<Result<(), ArmError>, ConnectorError> {
        let url = Self::rules_url(cx, Some(rule_id))?;
        Ok(self
            .arm(cx, crate::transport::Method::DELETE, &url, None)
            .await?
            .map(|_| ()))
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
        };
        let mut links = crate::paging::NextLinks::new(&first).map_err(refused)?;
        let mut url = Some(first.clone());
        let mut rules = Vec::new();
        while let Some(current) = url.take() {
            let page = match self
                .arm(cx, crate::transport::Method::GET, &current, None)
                .await?
            {
                Ok(answer) => match answer.json() {
                    Some(page) => page,
                    None => {
                        return Err(ConnectorError::Answer {
                            platform: PLATFORM.into(),
                            tenant: cx.tenant.label.tenant.clone(),
                            address: ARM_ENDPOINT.into(),
                            reason: format!(
                                "listing the analytics rules: {}",
                                answer.not_json_page().unwrap_or_default()
                            ),
                        });
                    }
                },
                Err(error) => return Ok(Err(error)),
            };
            if let Some(Json::Array(items)) = page.get("value") {
                rules.extend(items.iter().cloned());
            }
            if let Some(link) = page
                .get("nextLink")
                .and_then(Json::as_str)
                .filter(|link| !link.is_empty())
            {
                url = Some(links.follow(link).map_err(refused)?);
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
        let url = format!(
            "{LOGS_ENDPOINT}/workspaces/{}/query",
            utf8_percent_encode(&workspace, PATH_SEGMENT)
        );
        let answer = self
            .send(cx, LOGS_SCOPE, |token| {
                cx.http
                    .request(crate::transport::Method::POST, &url)
                    .header("Accept", "application/json")
                    .header("Authorization", format!("Bearer {}", token.expose()))
                    .header("Content-Type", "application/json")
                    .header("Prefer", format!("wait={wait}"))
                    .body(bytes.clone())
            })
            .await?;
        if answer.status != 200 {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                format!("Log Analytics refused the query on {tenant}"),
                Some(inner_message(&answer)),
            ));
        }
        let Some(body) = answer.json() else {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                format!("Log Analytics refused the query on {tenant}"),
                answer.not_json_detail(),
            ));
        };
        let mut warnings = Vec::new();
        let partial = body
            .get("error")
            .is_some_and(|error| !matches!(error, Json::Null));
        if partial {
            warnings.push(format!(
                "partial result: {}",
                partial_message(&answer, &body)
            ));
        }
        let tables: &[Json] = match body.get("tables") {
            Some(Json::Array(tables)) => tables,
            _ => &[],
        };
        if tables.len() > 1 {
            warnings.push(format!(
                "the query returned {} tables; showing the first",
                tables.len()
            ));
        }
        let (columns, rows) = tables.first().map(table).unwrap_or_default();
        let truncated = rows.len() > request.limit;
        Ok(QueryOutcome {
            columns,
            rows: rows.into_iter().take(request.limit).collect(),
            truncated,
            partial,
            warnings,
            vendor_query_id: None,
            sent: (sent != request.text.trim()).then_some(sent),
            language: Some("kql".into()),
        })
    }

    /// `validate query --live`'s check: a search for one row over the
    /// request's window.
    pub async fn check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<LiveCheck, ConnectorError> {
        let result = self.run(cx, &request.for_check()).await?;
        Ok(LiveCheck {
            result: Some(result),
            errors: Vec::new(),
            warnings: Vec::new(),
        })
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
/// workspace has is one ARM writes itself ([`SERVER_FIELDS`],
/// `lastModifiedUtc`), is empty (`null`, `false`, `""`, `[]`, `{}`) or is a
/// default ARM gives a member the rule leaves out ([`arm_default`]). A
/// member opentide sent once and no longer sends keeps its value until a
/// write replaces it: the rule is then not held, and is written.
fn holds(held: &Json, sent: &Json) -> bool {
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

/// The `error.message` of a partial result, the request's credentials masked
/// (the rows around it are data and stay as they came).
fn partial_message(answer: &Answer, body: &Json) -> String {
    body.get("error")
        .and_then(|error| error.get("message"))
        .map_or_else(
            || "null".to_owned(),
            |message| Json::to_text(&answer.quoted(message)),
        )
}

/// ARM's `error.code` and `error.message`, else the text.
fn arm_error(answer: &Answer) -> (String, String) {
    let head = || answer.text().trim().chars().take(500).collect::<String>();
    match answer.quotable_json() {
        Some(body) => {
            let error = body.get("error").filter(|error| error.is_filled());
            let code = error
                .and_then(|error| error.get("code"))
                .filter(|code| code.is_filled())
                .map(Json::to_text)
                .unwrap_or_default();
            let message = error
                .and_then(|error| error.get("message"))
                .filter(|message| message.is_filled())
                .map_or_else(head, Json::to_text);
            (code, message)
        }
        None => (String::new(), head()),
    }
}

/// The KQL parser's message inside a Log Analytics error, else the error's
/// `code: message` (and its target), else its HTTP status.
fn inner_message(answer: &Answer) -> String {
    let body = answer.quotable_json().unwrap_or(Json::Null);
    let error = body
        .get("error")
        .filter(|error| error.as_object().is_some());
    if let Some(inner) = error
        .and_then(|error| error.get("innererror"))
        .filter(|inner| inner.as_object().is_some())
    {
        if let Some(message) = inner
            .get("innererror")
            .filter(|nested| nested.as_object().is_some())
            .and_then(|nested| nested.get("message"))
            .filter(|message| message.is_filled())
        {
            return Json::to_text(message);
        }
        if let Some(message) = inner.get("message").filter(|message| message.is_filled()) {
            return Json::to_text(message);
        }
    }
    match error {
        Some(error) => {
            let field = |name: &str| {
                error
                    .get(name)
                    .filter(|value| !value.is_null())
                    .map(Json::to_text)
                    .filter(|text| !text.is_empty())
            };
            let mut text = match (field("code"), field("message")) {
                (Some(code), Some(message)) => format!("{code}: {message}"),
                (Some(text), None) | (None, Some(text)) => text,
                (None, None) => format!("HTTP {}", answer.status),
            };
            if let Some(target) = field("target") {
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
fn table(table: &Json) -> (Vec<QueryColumn>, Vec<Row>) {
    let columns: Vec<(String, Option<String>)> = match table.get("columns") {
        Some(Json::Array(columns)) => columns
            .iter()
            .map(|column| {
                (
                    column.get("name").map(Json::to_text).unwrap_or_default(),
                    column.get("type").map(Json::to_text),
                )
            })
            .collect(),
        _ => Vec::new(),
    };
    let rows: Vec<Row> = match table.get("rows") {
        Some(Json::Array(rows)) => rows
            .iter()
            .filter_map(|row| match row {
                Json::Array(values) => Some(values),
                _ => None,
            })
            .map(|values| {
                let mut row = Row::new();
                for ((name, kind), value) in columns.iter().zip(values) {
                    row.insert(name.clone(), native(kind.as_deref(), value));
                }
                row
            })
            .collect(),
        _ => Vec::new(),
    };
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
    /// `DELETE` for a delete.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            let refused = |error: ArmError| {
                ConnectorError::refused(PLATFORM, &cx.tenant.label.tenant, error.to_string(), None)
            };
            if request.operation == Operation::Delete {
                self.delete(cx, &request.rule_id).await?.map_err(refused)?;
                return Ok(DeployOutcome {
                    events: Vec::new(),
                    remote_id: None,
                    operation: request.operation,
                    warnings: Vec::new(),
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
                events: vec![
                    DeployEvent::new(event).with_field("rule_id", request.rule_id.clone()),
                ],
                remote_id: Some(request.rule_id.clone()),
                operation: request.operation,
                warnings: Vec::new(),
            })
        })
    }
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
}

#[cfg(test)]
mod tests {
    use super::*;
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
        let body = answer.json().unwrap();
        assert_eq!(partial_message(&answer, &body), "cut ***");
        assert!(body.to_compact().contains(TEST_BEARER), "rows are data");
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
}
