//! Verus: proved in #5318
//!
//! Exabeam New-Scale SIEM (exabeam-1.0): correlation rules through the
//! Correlation Rules API, and Exabeam Query Language searches through
//! Search.
//!
//! One [`Session`] serves one tenant for a run. It asks for one bearer token
//! (`POST /auth/v1/token`, client credentials) and reuses it; a `401` whose
//! body or challenge says the token expired gets one new token and one
//! retry. A `401` after that, or a `403`, stops the tenant
//! (`exabeam_tenant_unauthorized`), as a `409` ("Feature is not enabled for
//! subscription") does (`exabeam_feature_unavailable`).
//!
//! Exabeam allows 100 requests a minute per source IP, so every request of
//! every Exabeam session in the process goes through one [`Pacer`]
//! ([`shared_pacer`]): at most 100 in any rolling minute. A `429` waits out
//! `Retry-After` ([`RATE_LIMIT`]: at most 120 seconds, 60 when absent) and
//! sends the same request again, because a rate-limited request was not
//! executed: at most ten times. No transport-level retry is mounted: a
//! create that got no answer is never sent again
//! (`exabeam_create_unconfirmed`).
//!
//! Deploy plans every create, update, disable and delete from deployment
//! state; the one listing call, the name check before a create, can only
//! refuse the create (`exabeam_name_conflict`): deploy never adopts a rule
//! it finds by name. Every update sends the whole rule (`PUT` replaces it),
//! and a disable is that same `PUT` with `enabled: false`.
//!
//! [`unchanged`] says whether a rule read from the tenant already holds what a
//! `PUT` would write; the deploy does not call it (it sends no read). Drift's
//! read-back ([`audit_held`]) does: its verdict is [`unchanged`].
//!
//! A closed pull request's staging copy is deleted ([`Deployer::retire_staged`])
//! only once its own read shows the rule's marker, by the predicate adoption
//! uses.
//!
//! The bodies are `opentide-compile`'s (`exabeam::compile_rule`).

use crate::segment::seg;
use std::sync::{Arc, LazyLock, OnceLock};
use std::time::Duration;

use opentide_compile::Json;
use opentide_compile::exabeam::{RULES_PATH, SEARCH_PATH, search_body};
use opentide_compile::json::Object;
use opentide_core::ids;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
use regex::Regex;
use tokio::sync::Mutex;
use vstd::prelude::*;

use opentide_workspace::state::delete::DeletePermit;
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, Completeness, DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest,
    DeployWarning, Deployer, LiveCheck, LiveValidator, Operation, Platform, Prober, QueryOutcome,
    QueryRequest, QueryRunner, Retired, Row, StagedDelete, TenantContext, columns_of, flatten,
};
use crate::deploy::adopt::{Listing, Sent, Target, looks_up_gone};
use crate::deploy::listing::{Keyed, ListedRule, Naming, Shown, lists, shown};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::pace::Pacer;
use crate::reply::{Member, lenient};
use crate::retry::{Attempt, RetryPolicy};
use crate::{Secret, TenantLabel};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Exabeam.as_str();
/// The token endpoint, on the tenant's API host.
pub const TOKEN_PATH: &str = "/auth/v1/token";

/// Exabeam's limit: requests per [`PACE_WINDOW`] per source IP.
pub const PACED_CALLS: usize = 100;
/// The window of [`PACED_CALLS`].
pub const PACE_WINDOW: Duration = Duration::from_secs(60);
/// The wait when a `429` names no `Retry-After`.
pub const DEFAULT_RETRY_AFTER: Duration = Duration::from_secs(60);
/// Rate-limited resends of one request before it fails.
pub const MAX_RATE_LIMITED: u32 = 10;
/// How a `429` is waited out and the request sent again.
pub const RATE_LIMIT: RetryPolicy =
    RetryPolicy::rate_limited(MAX_RATE_LIMITED, DEFAULT_RETRY_AFTER);
/// The pacer's one key: the limit is per source IP, not per tenant.
const PACE_KEY: u64 = 0;
/// The most rows one search returns (the API's default `limit`).
pub const MAX_ROWS: usize = 3000;
/// The most characters an Exabeam rule name has.
pub const NAME_LIMIT: usize = opentide_schema::objects::platform::exabeam::NAME_LIMIT;

/// A refused API key, at the token endpoint or on a call.
pub const UNAUTHORIZED: &str = crate::tenant_codes::EXABEAM.unauthorized;
/// The subscription lacks the feature (`409`).
pub const FEATURE_UNAVAILABLE: &str = "exabeam_feature_unavailable";
/// No token could be had, or the tenant did not answer.
pub const UNREACHABLE: &str = crate::tenant_codes::EXABEAM.unreachable;

/// The connect timeout and the read timeout of each request to the tenant;
/// with retries, a whole request can take longer.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

/// How an Exabeam tenant is reached: 30 s and no transport retries (a
/// create is never sent twice).
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        timeout: REQUEST_TIMEOUT,
        ..HttpSettings::default()
    }
}

// ---------------------------------------------------------------------------
// The pacer.
// ---------------------------------------------------------------------------

/// The pacer every Exabeam session of the process shares: the limit is per
/// source IP, so every tenant of a run shares it (`PACER`).
pub fn shared_pacer() -> Arc<Pacer> {
    static PACER: LazyLock<Arc<Pacer>> =
        LazyLock::new(|| Arc::new(Pacer::new(PACED_CALLS, PACE_WINDOW)));
    Arc::clone(&PACER)
}

// ---------------------------------------------------------------------------
// Errors.
// ---------------------------------------------------------------------------

/// The tenant cannot take any request: a refused key, no licence for the
/// feature, no token. It stops the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TenantError {
    /// [`UNAUTHORIZED`], [`FEATURE_UNAVAILABLE`] or [`UNREACHABLE`].
    pub code: &'static str,
    /// What happened.
    pub message: String,
    /// The HTTP status of the answer that refused the tenant, `None` where
    /// none came.
    pub status: Option<u16>,
}

impl std::fmt::Display for TenantError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// A request that failed for this rule or query only.
#[derive(Clone, Debug, PartialEq)]
pub struct ApiError {
    /// What was asked (`PUT /correlation-rules/v2/rules/<id>`).
    pub action: String,
    /// The HTTP status.
    pub status: u16,
    /// Exabeam's reason.
    pub detail: String,
    /// Exabeam's `errors[]` entries.
    pub errors: Vec<Json>,
    /// Exabeam's `traceId`.
    pub trace_id: Option<String>,
}

impl ApiError {
    fn new(action: impl Into<String>, status: u16, detail: impl Into<String>) -> Self {
        Self {
            action: action.into(),
            status,
            detail: detail.into(),
            errors: Vec::new(),
            trace_id: None,
        }
    }

    /// Whether Exabeam has no such rule (`404`).
    pub fn not_found(&self) -> bool {
        self.status == 404
    }
}

impl std::fmt::Display for ApiError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: HTTP {}: {}", self.action, self.status, self.detail)
    }
}

/// Why a call failed.
#[derive(Debug)]
pub enum Failure {
    /// This rule's or query's request failed.
    Api(ApiError),
    /// The tenant cannot take any request.
    Tenant(TenantError),
    /// The request got no answer (or the run was cancelled).
    NoAnswer(ConnectorError),
}

impl From<ApiError> for Failure {
    fn from(error: ApiError) -> Self {
        Self::Api(error)
    }
}

impl From<TenantError> for Failure {
    fn from(error: TenantError) -> Self {
        Self::Tenant(error)
    }
}

impl From<ConnectorError> for Failure {
    fn from(error: ConnectorError) -> Self {
        Self::NoAnswer(error)
    }
}

/// One `errors[]` entry as `code: message (fields: a, b)`.
fn error_entry(entry: &Object) -> String {
    let code = entry.get("code").filter(|code| code.is_filled());
    let message = entry
        .get("message")
        .filter(|message| message.is_filled())
        .map(|message| Json::to_text(message).trim().to_owned())
        .unwrap_or_default();
    let mut text = match code {
        Some(code) if !message.is_empty() => format!("{}: {message}", Json::to_text(code)),
        Some(code) => Json::to_text(code),
        None => message,
    };
    match entry.get("fields") {
        Some(Json::Array(fields)) if !fields.is_empty() => {
            let names: Vec<String> = fields.iter().map(Json::to_text).collect();
            text.push_str(&format!(" (fields: {})", names.join(", ")));
        }
        Some(fields @ (Json::Str(_) | Json::Object(_))) if fields.is_filled() => {
            text.push_str(&format!(" (fields: {})", Json::to_text(fields)));
        }
        _ => {}
    }
    text
}

/// The bearer token a sign-in answered, or why there is none. The answer is a
/// bearer credential: never logged nor quoted.
fn token_in(answer: &Answer) -> Result<Secret, &'static str> {
    let Some(sign_in) = answer.read::<SignIn>() else {
        return Err("the answer is not JSON");
    };
    sign_in
        .access_token
        .filter(|token| !token.is_empty())
        .map(Secret::new)
        .ok_or("the answer has no access_token")
}

/// What the sign-in answers: the bearer token, when it is text.
#[derive(Default, Deserialize)]
struct SignIn {
    #[serde(default, deserialize_with = "lenient")]
    access_token: Option<String>,
}

/// What Exabeam answers to a request it refuses: its `errors` (entries that
/// are objects are kept), a `traceId`, and a `message` or an `error` to say.
#[derive(Default, Deserialize)]
struct Refusal {
    #[serde(default, deserialize_with = "lenient")]
    errors: Vec<Json>,
    #[serde(default, rename = "traceId")]
    trace_id: Member,
    #[serde(default)]
    message: Member,
    #[serde(default)]
    error: Member,
}

/// The [`ApiError`] a non-2xx answer reports, with Exabeam's details
/// (`api_error`).
pub fn api_error(action: &str, reply: &Reply) -> ApiError {
    let mut error = ApiError::new(action, reply.answer.status, "");
    let mut message = String::new();
    if let Some(refusal) = reply.answer.read::<Refusal>() {
        error.errors = refusal
            .errors
            .iter()
            .filter(|entry| matches!(entry, Json::Object(_)))
            .map(|entry| reply.answer.quoted(entry))
            .collect();
        error.trace_id = refusal
            .trace_id
            .get()
            .filter(|trace| trace.is_filled())
            .map(|trace| Json::to_text(&reply.answer.quoted(trace)));
        message = error
            .errors
            .iter()
            .filter_map(Json::as_object)
            .map(error_entry)
            .collect::<Vec<_>>()
            .join("; ");
        if message.is_empty() {
            message = refusal
                .message
                .get()
                .filter(|value| value.is_filled())
                .or_else(|| refusal.error.get().filter(|value| value.is_filled()))
                .map(|value| Json::to_text(&reply.answer.quoted(value)))
                .unwrap_or_default();
        }
    }
    if message.is_empty() {
        message = reply
            .answer
            .not_json_detail()
            .filter(|detail| !detail.is_empty())
            .or_else(|| Some(reply.answer.text_head(500)).filter(|text| !text.is_empty()))
            .unwrap_or_else(|| reason(reply.answer.status));
    }
    if let Some(trace) = &error.trace_id {
        message = if message.is_empty() {
            format!("traceId {trace}")
        } else {
            format!("{message} (traceId {trace})")
        };
    }
    error.detail = message;
    error
}

/// The status's reason phrase (`response.reason`).
fn reason(status: u16) -> String {
    crate::transport::StatusCode::from_u16(status)
        .ok()
        .and_then(|status| status.canonical_reason())
        .unwrap_or_default()
        .to_owned()
}

#[expect(
    clippy::expect_used,
    reason = "a regex literal, exercised by every expired-token case"
)]
fn expired_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| Regex::new(r"(?i)expired").expect("a valid pattern"))
}

/// An answer and the headers the client reads.
#[derive(Clone, Debug)]
pub struct Reply {
    /// The answer.
    pub answer: Answer,
    /// `Retry-After`.
    pub retry_after: Option<String>,
    /// `WWW-Authenticate`.
    pub challenge: Option<String>,
}

impl Reply {
    /// Whether a `401` says the bearer token expired, in its body or its
    /// challenge.
    fn token_expired(&self) -> bool {
        expired_pattern().is_match(&self.answer.text())
            || self
                .challenge
                .as_deref()
                .is_some_and(|challenge| expired_pattern().is_match(challenge))
    }

    /// The body as JSON; `None` for an empty body; an [`ApiError`] for one
    /// that is not JSON.
    fn json(&self, action: &str) -> Result<Option<Json>, ApiError> {
        if self.answer.body.is_empty() {
            return Ok(None);
        }
        self.answer.json().map(Some).ok_or_else(|| {
            ApiError::new(
                action,
                self.answer.status,
                self.answer
                    .not_json_detail()
                    .unwrap_or_else(|| "the answer is not JSON".to_owned()),
            )
        })
    }
}

// ---------------------------------------------------------------------------
// The session.
// ---------------------------------------------------------------------------

/// The API base URL of a tenant: `api_url`, else the region's.
pub fn base_url(cx: TenantContext<'_>) -> Result<String, ConnectorError> {
    let api_url = cx
        .tenant
        .secret("api_url")
        .ok()
        .map(|url| url.expose().to_owned());
    let region = match &api_url {
        Some(url) if !url.is_empty() => String::new(),
        _ => cx.tenant.secret("region")?.expose().to_owned(),
    };
    Ok(opentide_schema::configuration::models::exabeam_base_url(
        &region,
        api_url.as_deref(),
    ))
}

/// One tenant's client for a run: its token, asked for
/// once, and the shared pacer.
#[derive(Debug)]
pub struct Session<'a> {
    cx: TenantContext<'a>,
    base: String,
    pacer: Arc<Pacer>,
    token: Mutex<Option<Secret>>,
}

impl<'a> Session<'a> {
    /// The tenant's session, paced by `pacer` (the process's: [`shared_pacer`]).
    pub fn new(cx: TenantContext<'a>, pacer: Arc<Pacer>) -> Result<Self, ConnectorError> {
        // An unset `$EXABEAM_CLIENT_ID` is refused here, never sent.
        cx.tenant.secret("client_id")?;
        cx.tenant.secret("client_secret")?;
        Ok(Self {
            cx,
            base: base_url(cx)?,
            pacer,
            token: Mutex::new(None),
        })
    }

    /// A session with the token of an earlier session of the run.
    fn with_token(
        cx: TenantContext<'a>,
        pacer: Arc<Pacer>,
        token: Option<Secret>,
    ) -> Result<Self, ConnectorError> {
        let session = Self::new(cx, pacer)?;
        session.token.try_lock().map(|mut held| *held = token).ok();
        Ok(session)
    }

    /// The tenant's name.
    pub fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    /// The API base URL.
    pub fn base(&self) -> &str {
        &self.base
    }

    async fn current_token(&self) -> Option<Secret> {
        self.token.lock().await.clone()
    }

    /// One request, paced, with `429`s waited out. No status is judged
    /// here.
    async fn send(
        &self,
        method: &crate::transport::Method,
        path: &str,
        query: &[(&str, &str)],
        body: Option<&Json>,
        token: Option<&Secret>,
        timeout: Option<Duration>,
    ) -> Result<Reply, Failure> {
        let action = format!("{method} {path}");
        let mut url = url::Url::parse(&format!("{}{path}", self.base)).map_err(|error| {
            ConnectorError::Setup {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: format!("the API URL is not a URL: {error}"),
            }
        })?;
        if !query.is_empty() {
            url.query_pairs_mut().extend_pairs(query);
        }
        let bytes =
            body.map(serde_json::to_vec)
                .transpose()
                .map_err(|error| ConnectorError::Setup {
                    platform: PLATFORM.to_owned(),
                    tenant: self.tenant().to_owned(),
                    message: error.to_string(),
                })?;
        let answered = RATE_LIMIT
            .wait_out(self.pacer.clock(), self.cx.cancel, || async {
                self.pacer.wait(PACE_KEY, self.cx.cancel).await?;
                let mut builder = self
                    .cx
                    .http
                    .request(method.clone(), url.as_str())
                    .header("Accept", "application/json");
                if let Some(bytes) = &bytes {
                    builder = builder
                        .header("Content-Type", "application/json")
                        .body(bytes.clone());
                }
                if let Some(token) = token {
                    builder = builder
                        .secret_header("Authorization", format!("Bearer {}", token.expose()));
                }
                if path == TOKEN_PATH || path == SEARCH_PATH {
                    // A sign-in or a search writes no rule (`HttpClient::writes_taken`).
                    builder = builder.read_only();
                }
                if let Some(timeout) = timeout {
                    builder = builder.timeout(timeout);
                }
                let reply = self.fetch(builder).await?;
                Ok::<_, Failure>(if reply.answer.status == 429 {
                    Attempt::RateLimited(reply.retry_after)
                } else {
                    Attempt::Done(reply)
                })
            })
            .await?;
        answered.ok_or_else(|| {
            ApiError::new(
                action,
                429,
                format!("still rate limited after {MAX_RATE_LIMITED} waits"),
            )
            .into()
        })
    }

    async fn fetch(
        &self,
        builder: crate::transport::RequestBuilder,
    ) -> Result<Reply, ConnectorError> {
        let request = builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message: error.describe(),
        })?;
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = self.cx.http.send(request, self.cx.cancel).await?;
        let elapsed = started.elapsed();
        let header = |name: crate::transport::HeaderName| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let retry_after = header(crate::transport::header::RETRY_AFTER);
        let challenge = header(crate::transport::header::WWW_AUTHENTICATE);
        let content_type = header(crate::transport::header::CONTENT_TYPE);
        let status = response.status().as_u16();
        let body = self.cx.http.bytes(response, self.cx.cancel).await?;
        Ok(Reply {
            answer: Answer::new(status, content_type, body, elapsed, &credentials),
            retry_after,
            challenge,
        })
    }

    fn refused(&self, reply: &Reply, what: &str) -> TenantError {
        let detail = reply
            .answer
            .not_json_detail()
            .unwrap_or_else(|| reply.answer.text_head(300));
        let detail = detail.trim();
        let mut message = format!(
            "tenant {} refused {what}: HTTP {}",
            self.tenant(),
            reply.answer.status
        );
        if !detail.is_empty() {
            message.push_str(&format!(" ({detail})"));
        }
        TenantError {
            code: UNAUTHORIZED,
            message,
            status: Some(reply.answer.status),
        }
    }

    /// The bearer token: asked for once per session, again only when
    /// `refresh` (`token`).
    pub async fn token(&self, refresh: bool) -> Result<Secret, Failure> {
        let mut held = self.token.lock().await;
        if let Some(token) = held.as_ref().filter(|_| !refresh) {
            return Ok(token.clone());
        }
        let action = format!("POST {TOKEN_PATH}");
        let mut body = Object::new();
        body.insert(
            "client_id".into(),
            self.cx.tenant.secret("client_id")?.expose().into(),
        );
        body.insert(
            "client_secret".into(),
            self.cx.tenant.secret("client_secret")?.expose().into(),
        );
        body.insert("grant_type".into(), "client_credentials".into());
        let reply = self
            .send(
                &crate::transport::Method::POST,
                TOKEN_PATH,
                &[],
                Some(&Json::Object(body)),
                None,
                None,
            )
            .await?;
        let status = reply.answer.status;
        if matches!(status, 400 | 401 | 403) {
            return Err(self.refused(&reply, "the API key").into());
        }
        if status >= 300 {
            return Err(api_error(&action, &reply).into());
        }
        let token =
            token_in(&reply.answer).map_err(|reason| ApiError::new(action, status, reason))?;
        *held = Some(token.clone());
        Ok(token)
    }

    /// The token for a request, or the [`TenantError`] that stops the
    /// tenant: the request itself was never sent, so a create that needed
    /// it is not unconfirmed.
    async fn token_for(&self, action: &str, refresh: bool) -> Result<Secret, Failure> {
        match self.token(refresh).await {
            Ok(token) => Ok(token),
            Err(Failure::NoAnswer(ConnectorError::Cancelled)) => {
                Err(ConnectorError::Cancelled.into())
            }
            Err(Failure::Api(error)) => Err(self
                .unreachable(action, Some(error.status), &error.to_string())
                .into()),
            Err(Failure::NoAnswer(error)) => {
                Err(self.unreachable(action, None, &error.text()).into())
            }
            Err(Failure::Tenant(error)) => Err(error.into()),
        }
    }

    fn unreachable(&self, action: &str, status: Option<u16>, error: &str) -> TenantError {
        TenantError {
            code: UNREACHABLE,
            message: format!("tenant {}: no token for {action}: {error}", self.tenant()),
            status,
        }
    }

    /// An authenticated request. A `401` or `403` refuses the tenant, as a
    /// `409` does; every other answer is the caller's to judge (`request`).
    pub async fn request(
        &self,
        method: &crate::transport::Method,
        path: &str,
        query: &[(&str, &str)],
        body: Option<&Json>,
        timeout: Option<Duration>,
    ) -> Result<Reply, Failure> {
        let action = format!("{method} {path}");
        let mut refreshed = false;
        loop {
            let token = self.token_for(&action, false).await?;
            let reply = self
                .send(method, path, query, body, Some(&token), timeout)
                .await?;
            let status = reply.answer.status;
            if status == 401 && !refreshed && reply.token_expired() {
                refreshed = true;
                self.token_for(&action, true).await?;
                continue;
            }
            if crate::error::refuses_credential(status) {
                return Err(self.refused(&reply, &action).into());
            }
            if status == 409 {
                let detail = api_error(&action, &reply).detail;
                return Err(TenantError {
                    code: FEATURE_UNAVAILABLE,
                    message: format!(
                        "tenant {} answered {action} with HTTP 409: {}",
                        self.tenant(),
                        if detail.is_empty() {
                            "the feature is not enabled for the subscription"
                        } else {
                            &detail
                        }
                    ),
                    status: Some(status),
                }
                .into());
            }
            return Ok(reply);
        }
    }

    /// `GET /correlation-rules/v2/rules?nameContains=<name>`: the rules whose
    /// name holds `name`. The API answers one array, with no paging
    /// (`rules_named`).
    pub async fn rules_named(&self, name: &str) -> Result<Vec<Object>, Failure> {
        let action = format!("GET {RULES_PATH}?nameContains");
        Ok(self
            .listing(&action, &[("nameContains", name)])
            .await?
            .0
            .into_iter()
            .filter_map(|rule| match rule {
                Json::Object(rule) => Some(rule),
                _ => None,
            })
            .collect())
    }

    /// `GET /correlation-rules/v2/rules`, unfiltered: every rule of the
    /// tenant, under [`Self::rules_named`]'s shape checks, each an object
    /// with an `id`, which a delete's `404` is confirmed against (#3849).
    /// Whether Exabeam answers the listing without `nameContains` is not
    /// verified on a live tenant: a refusal is the listing's failure.
    ///
    /// # Errors
    ///
    /// The listing's failure, a listing that is not a list of rules, an
    /// item that is not an object or has no `id`, and an answer that shows
    /// it is not the whole list (a paging member, or a count or total that
    /// is not the number of items: `incomplete`), as an [`ApiError`].
    pub async fn all_rules(&self) -> Result<Vec<Object>, Failure> {
        let action = format!("GET {RULES_PATH}");
        let (listed, shows) = self.listing(&action, &[]).await?;
        if let Some(shows) = shows {
            return Err(ApiError::new(action, 200, shows).into());
        }
        let mut rules = Vec::with_capacity(listed.len());
        for rule in listed {
            match rule {
                Json::Object(rule) if rule.contains_key("id") => rules.push(rule),
                _ => {
                    return Err(ApiError::new(
                        action,
                        200,
                        "the answer lists a rule that is not an object with an id",
                    )
                    .into());
                }
            }
        }
        Ok(rules)
    }

    /// `GET /correlation-rules/v2/rules` with *query*: the listed items, and
    /// what the answer shows of its own incompleteness ([`incomplete`]). The
    /// API answers one array, with no paging; a wrapped list is read only
    /// under a known key.
    async fn listing(
        &self,
        action: &str,
        query: &[(&str, &str)],
    ) -> Result<(Vec<Json>, Option<String>), Failure> {
        let reply = self
            .request(
                &crate::transport::Method::GET,
                RULES_PATH,
                query,
                None,
                None,
            )
            .await?;
        if reply.answer.status >= 300 {
            return Err(api_error(action, &reply).into());
        }
        let mut payload = reply.json(action)?;
        let mut shows = None;
        if let Some(Json::Object(wrapper)) = &payload {
            // A wrapped list is read only under a known key: any other shape
            // is refused, never read as "no rule has this name".
            let listed: Vec<&Json> = ["rules", "items"]
                .iter()
                .filter_map(|key| wrapper.get(*key))
                .collect();
            let one = match listed.as_slice() {
                [one] => Some((*one).clone()),
                _ => None,
            };
            if let Some(Json::Array(items)) = &one {
                shows = incomplete(wrapper, items.len());
            }
            payload = one;
        }
        let Some(Json::Array(rules)) = payload else {
            return Err(ApiError::new(
                action,
                reply.answer.status,
                "the answer is not a list of rules",
            )
            .into());
        };
        Ok((rules, shows))
    }

    async fn rule_call(
        &self,
        method: &crate::transport::Method,
        path: &str,
        body: &Json,
    ) -> Result<Object, Failure> {
        let action = format!("{method} {path}");
        let reply = self.request(method, path, &[], Some(body), None).await?;
        if reply.answer.status >= 300 {
            return Err(api_error(&action, &reply).into());
        }
        Ok(match reply.json(&action)? {
            Some(Json::Object(rule)) => rule,
            _ => Object::new(),
        })
    }

    /// `POST /correlation-rules/v2/rules`: the rule Exabeam created.
    pub async fn create_rule(&self, body: &Json) -> Result<Object, Failure> {
        self.rule_call(&crate::transport::Method::POST, RULES_PATH, body)
            .await
    }

    /// `PUT /correlation-rules/v2/rules/{id}`: the rule as Exabeam stored it.
    pub async fn update_rule(&self, rule_id: &str, body: &Json) -> Result<Object, Failure> {
        self.rule_call(
            &crate::transport::Method::PUT,
            &format!("{RULES_PATH}/{}", seg(&self.cx.tenant.label, rule_id)?),
            body,
        )
        .await
    }

    /// `GET /correlation-rules/v2/rules/{id}`: the rule as Exabeam holds it,
    /// whatever the status (`get_rule`). Drift's one read; it writes nothing.
    pub async fn get_rule(&self, rule_id: &str) -> Result<Reply, Failure> {
        let path = format!("{RULES_PATH}/{}", seg(&self.cx.tenant.label, rule_id)?);
        self.request(&crate::transport::Method::GET, &path, &[], None, None)
            .await
    }

    /// `DELETE /correlation-rules/v2/rules/{id}`; a `404` is an [`ApiError`]
    /// whose [`ApiError::not_found`] holds.
    pub async fn delete_rule(&self, permit: DeletePermit) -> Result<(), Failure> {
        let rule_id = permit.spend();
        let path = format!("{RULES_PATH}/{}", seg(&self.cx.tenant.label, &rule_id)?);
        let reply = self
            .request(&crate::transport::Method::DELETE, &path, &[], None, None)
            .await?;
        if reply.answer.status >= 300 {
            return Err(api_error(&format!("DELETE {path}"), &reply).into());
        }
        Ok(())
    }

    /// `POST /search/v2/events`; the answer whatever its status (`search`).
    pub async fn search(&self, body: &Json, timeout: Option<Duration>) -> Result<Reply, Failure> {
        self.request(
            &crate::transport::Method::POST,
            SEARCH_PATH,
            &[],
            Some(body),
            timeout,
        )
        .await
    }
}

// ---------------------------------------------------------------------------
// Deploy.
// ---------------------------------------------------------------------------

/// What a deploy does to the rule on the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// No id is recorded: create the rule, unless one has its name.
    Create,
    /// The recorded id: update the rule (or disable it).
    Update(String),
    /// The recorded id, under a DELETION status: delete the rule.
    Delete(DeletePermit),
}

/// One rule to deploy to one tenant.
#[derive(Clone, Debug, PartialEq)]
pub struct RuleDeploy {
    /// What to do.
    pub action: Action,
    /// The compiled body (`compile_rule`).
    pub body: Json,
    /// The Exabeam rule name.
    pub name: String,
    /// Whether the block's status is a DISABLEMENT.
    pub disable: bool,
    /// Why deployment state cannot take a rule created again, when it cannot:
    /// the code and the message. A recorded rule the tenant lost is then not created again.
    pub recreate_refusal: Option<(&'static str, String)>,
    /// Whether the request names the rule's uuid, its marker (RFC 0041): a
    /// recorded rule found gone is then reported gone
    /// ([`RuleOutcome::gone`]) for the deployer to look up by its marker
    /// (row 3b). A request with none keeps the by-id answer: forgotten under
    /// a DISABLEMENT or a deletion, else created again
    /// (`exabeam_rule_recreated`) unless *recreate_refusal* says it cannot be.
    pub marked: bool,
}

/// What deployment state makes of a deploy: the one enum the by-id
/// connectors share (#2939).
pub use crate::deploy::outcome::IdChange;

/// A warning or an error a deploy raises, with its log fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    /// The code (`exabeam_name_conflict`).
    pub code: &'static str,
    /// What happened (the log's `error`, or `detail` for a warning).
    pub message: String,
    /// More fields of the log line (`detail`, `existing_id`, `errors`,
    /// `trace_id`, and `name` on the create path).
    pub fields: Vec<(&'static str, String)>,
}

impl Event {
    fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            fields: Vec::new(),
        }
    }

    fn with(mut self, key: &'static str, value: impl Into<String>) -> Self {
        self.fields.push((key, value.into()));
        self
    }
}

/// What a deploy of one rule did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleOutcome {
    /// The deployment-state change.
    pub state: IdChange,
    /// What was done (`exabeam_rule_created`, `_updated`, `_disabled`,
    /// `_deleted`), with the rule id, when it was.
    pub done: Option<(&'static str, String)>,
    /// Warnings raised.
    pub warnings: Vec<Event>,
    /// The rule's failure.
    pub failure: Option<Event>,
    /// The recorded rule of a [`marked`](RuleDeploy::marked) request is gone,
    /// and nothing was written to it: the deployer looks it up by its marker,
    /// then updates, disables or deletes a copy, or creates it again
    /// ([`crate::deploy::adopt::Sent::Gone`]).
    pub gone: bool,
}

impl RuleOutcome {
    fn new() -> Self {
        Self {
            state: IdChange::Keep,
            done: None,
            warnings: Vec::new(),
            failure: None,
            gone: false,
        }
    }
}

/// A failure that stops the tenant: its code and its text
/// (`exabeam_tenant_deployment_failed`).
#[derive(Debug)]
pub struct TenantFailure {
    /// [`UNAUTHORIZED`], [`FEATURE_UNAVAILABLE`] or [`UNREACHABLE`].
    pub code: &'static str,
    /// The error, as the log line's `error`.
    pub message: String,
    /// The connector's error, when the tenant did not answer.
    pub error: Option<Box<ConnectorError>>,
    /// The HTTP status of the answer that failed the tenant, `None` where
    /// none came.
    pub status: Option<u16>,
}

impl TenantFailure {
    fn of(failure: Failure) -> Self {
        match failure {
            Failure::Tenant(error) => Self {
                code: error.code,
                message: error.to_string(),
                error: None,
                status: error.status,
            },
            Failure::Api(error) => Self {
                code: UNREACHABLE,
                message: error.to_string(),
                error: None,
                status: Some(error.status),
            },
            Failure::NoAnswer(error) => Self {
                code: UNREACHABLE,
                message: error.text(),
                error: Some(Box::new(error)),
                status: None,
            },
        }
    }

    /// The connector's error for this failure.
    pub fn into_error(self, tenant: &str) -> ConnectorError {
        match self.error {
            Some(error) => *error,
            None => ConnectorError::refused(PLATFORM, tenant, self.status, self.message, None),
        }
    }
}

/// The rule UUID a create answered, lower-case and canonical, or `None`
/// (`returned_rule_id`).
pub fn returned_rule_id(result: &Object) -> Option<String> {
    let value = result.get("id")?.as_str()?.trim();
    // Only the hyphenated 8-4-4-4-12 form is an id: a bare 32-digit or a
    // braced UUID is `None`.
    opentide_core::ids::is_hyphenated(value)
        .then(|| opentide_core::ids::canonical(value))
        .flatten()
}

/// The rules whose name is `name`, compared case-insensitively and exactly:
/// `nameContains` matches substrings (`name_matches`).
pub fn name_matches<'r>(rules: &'r [Object], name: &str) -> Vec<&'r Object> {
    let wanted = caseless_fold(name);
    rules
        .iter()
        .filter(|rule| {
            caseless_fold(&rule.get("name").map(Json::to_text).unwrap_or_default()) == wanted
        })
        .collect()
}

/// The members of a list answer that name a next page.
const PAGING: [&str; 14] = [
    "next",
    "nextpage",
    "nextpagetoken",
    "nexttoken",
    "nextcursor",
    "nextlink",
    "cursor",
    "pagetoken",
    "continuation",
    "continuationtoken",
    "hasmore",
    "links",
    "paging",
    "pagination",
];

/// The members of a list answer that state how many items the whole list
/// holds.
const COUNTS: [&str; 7] = [
    "total",
    "count",
    "totalcount",
    "totalitems",
    "totalrules",
    "totalelements",
    "numfound",
];

/// Why a list answer (the object that wraps `items` items) is not known to
/// be the whole list, or `None` (exabeam-1.0 1.3): it carries a paging
/// member holding something (a next token or link, `hasMore: true`; `null`,
/// `false`, `""` and an empty list or object say there is no next page), or
/// a count or total member that is not the number of items. Member names are
/// compared without case, `_` and `-`.
fn incomplete(wrapper: &Object, items: usize) -> Option<String> {
    for (name, value) in wrapper {
        let key: String = name
            .chars()
            .filter(|c| !matches!(c, '_' | '-'))
            .flat_map(char::to_lowercase)
            .collect();
        if PAGING.contains(&key.as_str()) {
            let none = match value {
                Json::Null | Json::Bool(false) => true,
                Json::Str(text) => text.is_empty(),
                Json::Array(list) => list.is_empty(),
                Json::Object(members) => members.is_empty(),
                _ => false,
            };
            if !none {
                return Some(format!(
                    "the answer carries a paging member ({name}), so the list may not be whole"
                ));
            }
        } else if COUNTS.contains(&key.as_str()) {
            let counted = match value {
                Json::Int(count) => usize::try_from(*count).ok(),
                Json::UInt(count) => usize::try_from(*count).ok(),
                Json::Str(text) => text.trim().parse::<usize>().ok(),
                _ => None,
            };
            if counted != Some(items) {
                return Some(format!(
                    "the answer's {name} ({}) is not the {items} rules it lists",
                    value.to_text()
                ));
            }
        }
    }
    None
}

/// The code of a rule adopted by its marker instead of created.
pub const RULE_ADOPTED: &str = "exabeam_rule_adopted";
/// The code of a rule whose marker is on more than one rule of the tenant.
pub const RULE_DUPLICATED: &str = "exabeam_rule_duplicated";
/// The code of a marker lookup that could not be answered: the listing
/// failed, or it carries no `description` to read the marker from.
pub const RULE_LOOKUP_FAILED: &str = "exabeam_rule_lookup_failed";
/// What adoption by marker raises on Exabeam ([`crate::deploy::adopt`]).
pub const ADOPTION: crate::deploy::adopt::Codes = crate::deploy::adopt::Codes {
    product: "Exabeam",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};

/// Whether *rule*'s `description` holds the marker of rule *uuid* (RFC 0041,
/// exabeam-1.0 1.3: the description's last non-empty line, trimmed, is exactly
/// `opentide: <uuid>`, compared in exact case:
/// [`opentide_compile::marker::description_marks`]); a description that is
/// absent, null or not text holds none. The one marker match of adoption
/// ([`marked_ids`]) and of a staging delete ([`Deployer::retire_staged`]).
fn holds_marker(rule: &Object, uuid: &str) -> bool {
    rule.get("description")
        .and_then(Json::as_str)
        .is_some_and(|description| opentide_compile::marker::description_marks(description, uuid))
}

/// Whether *id* may be retired: a UUID in its canonical form (lower-case
/// `8-4-4-4-12`), the shape deployment state keeps an Exabeam rule id in
/// (exabeam-1.0, Deploy). The planner compares ids as exact strings, so a
/// variant of another rule's id (padded, upper case, a list, a path) must
/// never reach a `DELETE`; a refused id only leaves a copy behind.
fn is_retirable_rule_id(id: &str) -> bool {
    opentide_core::ids::is_canonical(id)
}

/// The ids of the listed `rules` whose `description` holds the marker of
/// `uuid` (RFC 0041, exabeam-1.0 1.3: the description's last non-empty line,
/// trimmed, is exactly `opentide: <uuid>`, compared in exact case:
/// [`opentide_compile::marker::description_marks`]), in listing order. A rule
/// whose description is absent, null or not text, or whose id is empty, is
/// skipped.
pub fn marked_ids(rules: &[Object], uuid: &str) -> Vec<String> {
    rules
        .iter()
        .filter(|rule| holds_marker(rule, uuid))
        .filter_map(listed_id)
        .collect()
}

/// *rule*'s id as deployment state keeps it ([`canonical_id`]); `None` when
/// it has none.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Some(id) ==> rule.key() == Some(id@), r is None ==> rule.key() is None)]
fn listed_id(rule: &Object) -> Option<String> {
    let id = canonical_id(&rule.get("id")?.to_text());
    (!id.is_empty()).then_some(id)
}

/// *id* as deployment state keeps it: a canonical lower-case UUID, however
/// the tenant spells it; any other id trimmed.
#[verus_spec(r => ensures r@ == canonical_name(id@))]
fn canonical_id(id: &str) -> String {
    let id = id.trim();
    let canonical = if ids::is_hyphenated(id) {
        ids::canonical(id)
    } else {
        None
    };
    match canonical {
        Some(canonical) => canonical,
        None => id.to_owned(),
    }
}

/// One run's tenant listings, by name and base URL: each tenant's unfiltered
/// rule list ([`Session::all_rules`]). A failed listing is not kept: the next
/// lookup lists again.
pub type Listings = crate::deploy::listing::Listings<Vec<Object>>;

/// Exabeam's ids are compared as deployment state keeps them
/// ([`canonical_id`]).
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct Canonical;

verus! {

/// `id` as deployment state keeps it.
pub open spec fn canonical_name(id: Seq<char>) -> Seq<char> {
    let id = trimmed(id);
    if ids::shaped(id, false) && ids::canonical_of(id) is Some {
        ids::canonical_of(id)->Some_0
    } else {
        id
    }
}

/// The markers in the text of `rule`.
uninterp spec fn marks_of(rule: Object) -> Seq<Seq<char>>;

/// The canonical form of the text of the `id` member of `rule`, when it has
/// one ([`listed_id`]).
uninterp spec fn id_member(rule: Object) -> Option<Seq<char>>;

impl Naming for Canonical {
    open spec fn name(id: Seq<char>) -> Seq<char> {
        canonical_name(id)
    }
}

impl Keyed for Object {
    /// The canonical form of the `id` member's text; `None` without one.
    closed spec fn key(&self) -> Option<Seq<char>> {
        id_member(*self)
    }

    /// Of the text a marker is read from.
    closed spec fn marks(&self) -> Seq<Seq<char>> {
        marks_of(*self)
    }
}

} // verus!

#[verus_verify]
impl ListedRule for Object {
    type Ids = Canonical;

    #[verus_spec]
    fn is(&self, id: &str) -> bool {
        match listed_id(self) {
            Some(listed) => listed.as_str() == canonical_id(id).as_str(),
            None => false,
        }
    }

    /// A copy of a JSON object has the same members.
    #[verus_verify(external_body)]
    #[verus_spec]
    fn again(&self) -> Self {
        self.clone()
    }
}

/// Keeps the tenant's listing in step with what deploying *target* did: a
/// rule recorded under *state* that is not *target* (a create, the first or a
/// retried one, or a rule gone created again) is recorded from *body*;
/// *target* deleted or confirmed gone is forgotten, so a later lookup of its marker does not
/// adopt a rule that is no longer there; *target* only answered not
/// found (*gone*) has the tenant listed again.
fn noted(
    listings: &Listings,
    session: &Session<'_>,
    target: &str,
    (state, gone): (&IdChange, bool),
    body: &Json,
) {
    let tenant = listing_key(session);
    match state {
        IdChange::Record(id) if id != target => {
            // Empty for a create; else the rule gone, created again.
            listings.forget(&tenant, target);
            listings.record(&tenant, id, listed(id, body));
        }
        // Deleted, or answered not found and confirmed gone by the tenant's
        // rule list ([`unconfirmed_gone`]).
        IdChange::Forget => listings.forget(&tenant, target),
        _ if gone => listings.doubt(&tenant, target),
        _ => {}
    }
}

/// The rule *id* created from *body*, as the tenant's listing shows it: its
/// id and its description, which carries the marker.
fn listed(id: &str, body: &Json) -> Object {
    let mut created = Object::new();
    created.insert("id".into(), Json::Str(id.to_owned()));
    if let Some(description) = body.get("description") {
        created.insert("description".into(), description.clone());
    }
    created
}

/// *request*'s compiled body: none for a delete that sends none.
///
/// # Errors
///
/// A body that is not JSON, found before any request.
fn compiled_body(request: &DeployRequest, tenant: &str) -> Result<Json, DeployError> {
    if request.operation == Operation::Delete && request.body.is_empty() {
        return Ok(Json::Null);
    }
    serde_json::from_slice(&request.body).map_err(|error| {
        DeployError::from(ConnectorError::refused(
            PLATFORM,
            tenant,
            // Found before any request: no answer.
            None,
            format!("the compiled body is not JSON: {error}"),
            None,
        ))
    })
}

/// The key of *session*'s tenant in [`Listings`]: its name and base URL.
fn listing_key(session: &Session<'_>) -> String {
    format!("{}\n{}", session.tenant(), session.base())
}

/// The ids of the tenant's rules marked with `uuid` ([`marked_ids`] over the
/// run's listing, [`Listings`]), in listing order. An empty listing is no
/// match. [`Listing::StillListed`] when the tenant still lists *gone*, the
/// recorded id it answered not found
/// ([`proving`](crate::deploy::listing::Listings::proving)).
///
/// # Errors
///
/// The listing's failure, a listing that is not a list of rules, one with a
/// rule whose `description` is there but is no text (#4825), and a listing
/// with rules of which none has a `description` text: the marker cannot be
/// read there, so "no match" would be a guess.
pub async fn rules_marked(
    session: &Session<'_>,
    listings: &Listings,
    uuid: &str,
    gone: Option<&str>,
) -> Result<Listing, Failure> {
    let Some(rules) = listings
        .proving(&listing_key(session), gone, || session.all_rules())
        .await?
    else {
        return Ok(Listing::StillListed);
    };
    if rules
        .iter()
        .any(|rule| crate::reply::text_or_none(rule.get("description")).is_err())
    {
        return Err(ApiError::new(
            format!("GET {RULES_PATH}"),
            200,
            "the answer lists a rule whose description is not text, so its marker can't be read",
        )
        .into());
    }
    let readable = rules
        .iter()
        .any(|rule| matches!(rule.get("description"), Some(Json::Str(_))));
    if !rules.is_empty() && !readable {
        return Err(ApiError::new(
            format!("GET {RULES_PATH}"),
            200,
            "the listing carries no rule description, so no marker can be read from it",
        )
        .into());
    }
    Ok(Listing::Complete(marked_ids(&rules, uuid)))
}

/// `str.casefold()` (Unicode full case folding), for the names Exabeam
/// compares.
fn caseless_fold(text: &str) -> String {
    caseless::default_case_fold_str(text)
}

/// Whether the rule a `PUT` returned keeps a schedule the block no longer
/// sets (`schedule_retained`).
pub fn schedule_retained(stored: &Object, has_schedule: bool) -> bool {
    if has_schedule {
        return false;
    }
    match stored.get("scheduleConfig") {
        Some(Json::Object(config)) => config.get("recurrences").is_some_and(Json::is_filled),
        Some(other) => other.is_filled(),
        None => false,
    }
}

/// The members Exabeam writes itself that a rule's read carries and the body
/// never does, and so are not compared: the rule's `id` (the create's
/// answer), `autoDisabled` (judged apart), and the other members of the
/// documented `RuleDetail` that no request sets (`correlation-get-rule-by-id`:
/// `type`, `author`, `lastModifier`, `createdAt`, `updatedAt`,
/// `lastTriggeredAt`, `timesTriggered`, `timesSuppressed`). Any other member
/// the body omits is compared, because its read form is not known.
const SERVER_MEMBERS: [&str; 10] = [
    "id",
    "autoDisabled",
    "type",
    "author",
    "lastModifier",
    "createdAt",
    "updatedAt",
    "lastTriggeredAt",
    "timesTriggered",
    "timesSuppressed",
];

/// Whether a `PUT` of `expected` would change nothing on the rule `held`,
/// the answer of `GET /correlation-rules/v2/rules/{id}`.
///
/// A `PUT` replaces the rule, so the two agree when:
///
/// 1. every member `expected` sends is held with the same value: a number by
///    its value (`30` and `30.0`), a string, a flag and a list item by item
///    in order, an object member by member; a member the tenant lacks
///    matches only an `expected` value that says nothing (`null`, `""`,
///    `[]`, or an object of such), never `false` or a number;
/// 2. every member the tenant holds that `expected` does not send is empty or
///    `false` (the default of an omitted flag), or one of
///    `SERVER_MEMBERS`: a `scheduleConfig` kept after the block dropped its
///    `schedule` is a difference (a `PUT` may not clear it), as is an outcome
///    added in the console, and so is any member whose read form is unknown;
/// 3. a rule Exabeam stopped (`autoDisabled: true`) differs on `enabled`
///    unless `expected` keeps it disabled.
///
/// Whatever cannot be read (a `held` or `expected` that is not an object) is
/// a difference.
pub fn unchanged(held: &Json, expected: &Json) -> bool {
    let (Some(held), Some(expected)) = (held.as_object(), expected.as_object()) else {
        return false;
    };
    if held.get("autoDisabled") == Some(&Json::Bool(true))
        && expected.get("enabled") != Some(&Json::Bool(false))
    {
        return false;
    }
    expected.iter().all(|(key, value)| match held.get(key) {
        Some(have) => same(value, have),
        None => silent(value),
    }) && held.iter().all(|(key, have)| {
        expected.contains_key(key) || SERVER_MEMBERS.contains(&key.as_str()) || default_like(have)
    })
}

/// Whether the value expected is the one held. See [`unchanged`].
fn same(sent: &Json, held: &Json) -> bool {
    match (sent, held) {
        (Json::Object(sent), Json::Object(held)) => {
            sent.iter().all(|(key, value)| match held.get(key) {
                Some(have) => same(value, have),
                None => silent(value),
            }) && held
                .iter()
                .all(|(key, have)| sent.contains_key(key) || default_like(have))
        }
        (Json::Array(sent), Json::Array(held)) => {
            sent.len() == held.len() && sent.iter().zip(held).all(|(sent, held)| same(sent, held))
        }
        _ => match (number(sent), number(held)) {
            (Some(sent), Some(held)) => sent == held,
            _ => sent == held,
        },
    }
}

/// A number as text, `30.0` as `30`, so `30` and `30.0` are one value.
fn number(value: &Json) -> Option<String> {
    match value {
        Json::Int(_) | Json::UInt(_) | Json::Float(_) => {
            let text = value.to_compact();
            Some(text.strip_suffix(".0").map_or(text.clone(), str::to_owned))
        }
        _ => None,
    }
}

/// A value that says nothing: `null`, `""`, `[]`, or an object of such. A
/// body value of this kind matches a member the tenant does not hold.
fn silent(value: &Json) -> bool {
    match value {
        Json::Null => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.values().all(silent),
        _ => false,
    }
}

/// What a tenant holds for a member the body omits and the rule behaves as
/// if unset: [`silent`], or `false`, the default of an omitted flag.
fn default_like(value: &Json) -> bool {
    match value {
        Json::Bool(false) => true,
        Json::Object(members) => members.values().all(default_like),
        other => silent(other),
    }
}

fn failed(error: &ApiError) -> Event {
    if error.status == 400 {
        let mut event = Event::new("exabeam_request_rejected", error.to_string());
        if !error.errors.is_empty() {
            let kept: Vec<Json> = error
                .errors
                .iter()
                .filter_map(Json::as_object)
                .map(|entry| {
                    let mut kept = Object::new();
                    for key in ["code", "message", "fields"] {
                        if let Some(value) = entry.get(key) {
                            kept.insert(key.into(), value.clone());
                        }
                    }
                    Json::Object(kept)
                })
                .collect();
            event = event.with("errors", Json::Array(kept).to_compact());
        }
        if let Some(trace) = &error.trace_id {
            event = event.with("trace_id", trace.clone());
        }
        event
    } else {
        Event::new(
            crate::tenant_codes::EXABEAM.request_failed,
            error.to_string(),
        )
    }
}

/// Deploys one rule. A rule's failure is in
/// the outcome; an `Err` stops the tenant: a refused key, no licence, no
/// token, or a request other than a create that got no answer.
pub async fn deploy_rule(
    session: &Session<'_>,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, TenantFailure> {
    let mut outcome = RuleOutcome::new();
    match run(session, rule, &mut outcome).await {
        Ok(()) => Ok(outcome),
        Err(failure) => Err(TenantFailure::of(failure)),
    }
}

async fn run(
    session: &Session<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let rule_id = match &rule.action {
        Action::Delete(permit) => {
            let rule_id = &permit.id().to_owned();
            // A `404` that the tenant's rule list confirms: Exabeam has no
            // such rule, so nothing was deleted; the sender skips it
            // ([`RULE_GONE`](crate::connector::RULE_GONE), #3849).
            let mut done = "exabeam_rule_deleted";
            match session.delete_rule(permit.clone()).await {
                Ok(()) => {}
                Err(Failure::Api(error)) if error.not_found() => {
                    if let Some(failure) = unconfirmed_gone(session, rule_id, &error).await? {
                        outcome.failure = Some(failure);
                        return Ok(());
                    }
                    // A marked rule is looked up by its marker (row 3b): a
                    // copy found is deleted in its place.
                    if rule.marked {
                        outcome.gone = true;
                    } else {
                        outcome.warnings.push(missing());
                    }
                    done = crate::connector::RULE_GONE;
                }
                Err(Failure::Api(error)) => {
                    outcome.failure = Some(failed(&error));
                    return Ok(());
                }
                Err(other) => return Err(other),
            }
            outcome.done = Some((done, rule_id.clone()));
            outcome.state = IdChange::Forget;
            return Ok(());
        }
        Action::Create | Action::Update(_) if rule.name.chars().count() > NAME_LIMIT => {
            // validate reports it too; a deploy never sends a name Exabeam refuses.
            outcome.failure = Some(Event::new(
                "exabeam_name_length",
                format!(
                    "the Exabeam rule name is {} characters, more than {NAME_LIMIT}: set a \
                     shorter configurations.exabeam.name",
                    rule.name.chars().count()
                ),
            ));
            return Ok(());
        }
        Action::Create => return create(session, rule, outcome).await,
        Action::Update(rule_id) => rule_id,
    };
    let stored = match session.update_rule(rule_id, &rule.body).await {
        Ok(stored) => stored,
        Err(Failure::Api(error)) if error.not_found() => {
            return recreate(session, rule, rule_id, &error, outcome).await;
        }
        Err(Failure::Api(error)) => {
            outcome.failure = Some(failed(&error));
            return Ok(());
        }
        Err(other) => return Err(other),
    };
    outcome.done = Some((
        if rule.disable {
            "exabeam_rule_disabled"
        } else {
            "exabeam_rule_updated"
        },
        rule_id.clone(),
    ));
    let has_schedule = rule.body.get("scheduleConfig").is_some();
    if schedule_retained(&stored, has_schedule) {
        outcome.warnings.push(Event::new(
            "exabeam_schedule_retained",
            format!(
                "Exabeam rule {rule_id} keeps a schedule the block no longer sets; clear it in \
                 the console"
            ),
        ));
    }
    if stored.get("autoDisabled") == Some(&Json::Bool(true)) {
        outcome.warnings.push(Event::new(
            "exabeam_rule_auto_disabled",
            format!(
                "Exabeam stopped rule {rule_id} (autoDisabled): it matched or triggered too \
                 often, or its query or context table is broken"
            ),
        ));
    }
    Ok(())
}

/// The create path: its failures name the Exabeam rule
/// (`name`, the compiled name), where the update path's name the object.
async fn create(
    session: &Session<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let sent = create_unnamed(session, rule, outcome).await;
    if let Some(failure) = &mut outcome.failure {
        failure.fields.push(("name", rule.name.clone()));
    }
    sent
}

async fn create_unnamed(
    session: &Session<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let name = &rule.name;
    let listed = match session.rules_named(name).await {
        Ok(listed) => listed,
        Err(Failure::Api(error)) => {
            outcome.failure = Some(failed(&error));
            return Ok(());
        }
        Err(other) => return Err(other),
    };
    let existing = name_matches(&listed, name);
    if !existing.is_empty() {
        let ids = existing
            .iter()
            .map(|rule| rule.get("id").map_or_else(|| "?".to_owned(), Json::to_text))
            .collect::<Vec<_>>()
            .join(", ");
        outcome.failure = Some(
            Event::new(
                "exabeam_name_conflict",
                format!(
                    "an Exabeam rule named {} already exists (id {ids}); deploy does not adopt \
                     it. Rename the block (name) or delete the other rule",
                    opentide_schema::configuration::repr::quote(name)
                ),
            )
            .with("existing_id", ids),
        );
        return Ok(());
    }
    let quoted = opentide_schema::configuration::repr::quote(name);
    let unconfirmed = |how: &str| {
        format!(
            "the create of {quoted} {how}, so Exabeam may have created it with an id opentide \
             does not know; it is not sent again. Find the rule in the console: delete it, or \
             record its id in .opentide/states/deployment/"
        )
    };
    let result = match session.create_rule(&rule.body).await {
        Ok(result) => result,
        Err(Failure::NoAnswer(error)) => {
            outcome.failure = Some(
                Event::new("exabeam_create_unconfirmed", unconfirmed("got no answer"))
                    .with("detail", error.text()),
            );
            return Ok(());
        }
        Err(Failure::Api(error)) if (200..300).contains(&error.status) => {
            // Exabeam created the rule but its answer cannot be read: no id to keep.
            outcome.failure = Some(
                Event::new(
                    "exabeam_create_no_id",
                    format!(
                        "the create of {quoted} was accepted (HTTP {}) but its answer is not a \
                         rule: the rule may exist on the tenant without a binding: remove it in \
                         the console",
                        error.status
                    ),
                )
                .with("detail", error.to_string()),
            );
            return Ok(());
        }
        Err(Failure::Api(error)) if error.status >= 500 => {
            outcome.failure = Some(
                Event::new(
                    "exabeam_create_unconfirmed",
                    unconfirmed(&format!("got HTTP {}", error.status)),
                )
                .with("detail", error.to_string()),
            );
            return Ok(());
        }
        Err(Failure::Api(error)) => {
            outcome.failure = Some(failed(&error));
            return Ok(());
        }
        Err(other) => return Err(other),
    };
    let Some(rule_id) = returned_rule_id(&result) else {
        let id = result.get("id").map_or_else(
            || "null".to_owned(),
            |id| match id {
                Json::Str(text) => opentide_schema::configuration::repr::quote(text),
                other => Json::to_text(other),
            },
        );
        outcome.failure = Some(Event::new(
            "exabeam_create_no_id",
            format!(
                "the create of {quoted} answered no rule UUID (id {id}); the rule may exist on \
                 the tenant without a binding: remove it in the console"
            ),
        ));
        return Ok(());
    };
    outcome.done = Some(("exabeam_rule_created", rule_id.clone()));
    outcome.state = IdChange::Record(rule_id);
    Ok(())
}

/// The bound rule *rule_id* answered `404` (*error*) to the `PUT`. Under a
/// DISABLEMENT it is forgotten once the tenant's rule list confirms it gone
/// ([`unconfirmed_gone`], #3849). A [`marked`](RuleDeploy::marked) rule is
/// then reported gone ([`RuleOutcome::gone`]): the deployer looks it up by
/// its marker (RFC 0041, row 3b), then disables or updates a copy, or
/// creates it again (`exabeam_rule_recreated`). An unmarked one keeps the
/// by-id answer: [`missing`] to disable, else created again.
async fn recreate(
    session: &Session<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    error: &ApiError,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    if rule.disable {
        if let Some(failure) = unconfirmed_gone(session, rule_id, error).await? {
            outcome.failure = Some(failure);
            return Ok(());
        }
        outcome.state = IdChange::Forget;
        if rule.marked {
            outcome.gone = true;
        } else {
            outcome.warnings.push(missing());
        }
        return Ok(());
    }
    if rule.marked {
        outcome.gone = true;
        return Ok(());
    }
    outcome.warnings.push(recreated());
    if let Some((code, message)) = &rule.recreate_refusal {
        outcome.failure = Some(Event::new(code, message.clone()));
        return Ok(());
    }
    create(session, rule, outcome).await
}

/// `exabeam_rule_recreated`: the recorded rule is gone and no other rule
/// holds its marker, so it is created again.
fn recreated() -> Event {
    Event::new(
        "exabeam_rule_recreated",
        "the recorded rule no longer exists on the tenant; creating it again",
    )
}

/// The failure of a lookup by marker that did not list the tenant's rules:
/// the rule's [`RULE_LOOKUP_FAILED`] for an answer that fails or cannot be
/// read, else the failure itself (a refused key, no licence, no answer),
/// which stops the tenant as every other read does.
fn lookup_failed(failure: Failure, uuid: &str) -> Result<Event, Failure> {
    match failure {
        Failure::Api(error) => Ok(Event::new(
            RULE_LOOKUP_FAILED,
            format!(
                "listing the tenant's rules to find the rule with the opentide marker of rule \
                 {uuid} failed, so it is not known whether Exabeam already holds it; nothing was \
                 created: {error}"
            ),
        )),
        other => Err(other),
    }
}

/// Why a DELETION's `DELETE` or a DISABLEMENT's `PUT` answered `404`
/// (*error*) does not show the rule *rule_id* gone, or `None` when the
/// tenant's unfiltered rule list ([`Session::all_rules`]) holds no rule of
/// that id (#3849). A route answers `404` too, and a `--prune` delete has no
/// body, so no name to look up: the list is matched on `id`. A list that
/// holds the id, fails, or is not a list of rules fails the rule
/// (`exabeam_request_failed`), and its id is kept.
///
/// # Errors
///
/// A listing the tenant refused or that got no answer: the tenant's
/// failure.
async fn unconfirmed_gone(
    session: &Session<'_>,
    rule_id: &str,
    error: &ApiError,
) -> Result<Option<Event>, Failure> {
    let listed = session.all_rules().await;
    let listed = listed.map(|rules| lists(&rules, |rule| rule.is(rule_id)));
    let shown = match shown(listed) {
        Shown::Gone => return Ok(None),
        Shown::Listed => "the tenant's rule list still holds the rule".to_owned(),
        Shown::Unread(Failure::Api(listing)) => {
            format!("listing the tenant's rules to confirm it gone failed ({listing})")
        }
        Shown::Unread(other) => return Err(other),
    };
    Ok(Some(Event::new(
        crate::tenant_codes::EXABEAM.request_failed,
        format!(
            "{}: HTTP 404, which a route answers too, so Exabeam rule {rule_id} is not known \
             gone: {shown}; its id is kept",
            error.action
        ),
    )))
}

/// `exabeam_rule_missing`: the bound rule answered `404` to a DISABLEMENT's
/// `PUT` or a DELETION's `DELETE`, and the tenant's rule list confirmed it
/// gone ([`unconfirmed_gone`] found nothing against it), so its id is
/// forgotten.
fn missing() -> Event {
    Event::new(
        "exabeam_rule_missing",
        "the recorded rule no longer exists on the tenant; its id is removed",
    )
}

// ---------------------------------------------------------------------------
// Drift: the read-back.
// ---------------------------------------------------------------------------

/// What Exabeam does to a rule between the write and the read, as
/// [`crate::drift::diff`] explains it (`opentide drift`): the members it
/// writes itself (`SERVER_MEMBERS`) are never a difference, a held member
/// the body omits is one unless it is empty or `false`, and a rule's email
/// recipients are never printed. The verdict is [`unchanged`], not this.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &SERVER_MEMBERS,
    report_added: true,
    default: crate::drift::no_default,
    omitted: crate::drift::no_default,
    required: &BOOLEAN_MEMBERS,
    false_is_empty: true,
    null_is_absent: false,
    empties_equal: false,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &[],
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    secrets: &["sequencesConfig.outcomes.email"],
};

/// The flags a compiled body sends. A sent `false` the tenant lacks is a
/// difference for [`unchanged`] (it never accepts it for a member the tenant
/// does not hold), so the explanation lists it too.
const BOOLEAN_MEMBERS: [&str; 12] = [
    "enabled",
    "testMode",
    "triggerOnAnyMatch",
    "groupByOption",
    "sendAlertTriage",
    "createCase",
    "sendEmail",
    "attachCsv",
    "lastDayOfMonth",
    "suppressOption",
    "granularSuppressOption",
    "delay",
];

/// What a failed call is, by its class and status alone.
fn audit_error(failure: Failure) -> crate::connector::AuditError {
    use crate::connector::{AuditError, AuditFailure};
    match failure {
        Failure::NoAnswer(error) => AuditError::of(&error),
        Failure::Tenant(error) if error.code == UNAUTHORIZED => AuditError {
            code: None,
            class: AuditFailure::Authentication,
            status: error.status,
        },
        // A token endpoint that answered `429` or `503` is an unavailable
        // tenant, classed by its status.
        Failure::Tenant(error) if error.code == UNREACHABLE => error
            .status
            .map_or(AuditError::new(AuditFailure::Setup), AuditError::answered),
        // The tenant's own settings (the feature is off: `409`) say their
        // status too.
        Failure::Tenant(error) => AuditError {
            code: None,
            class: AuditFailure::Setup,
            status: error.status,
        },
        Failure::Api(error) => AuditError::answered(error.status),
    }
}

/// Whether a `404` to a read of `rule_id` is Exabeam's answer for that rule:
/// an `HttpErrorResponse` (`errors`, a list with an entry) that names the
/// rule, its id appearing in the body. Any other `404` (no body, a page,
/// another shape, an error that names nothing) is the route's, and every rule
/// of the tenant would read alike: a gateway's `404` must never be a rule
/// that is gone, which is in sync under a DISABLEMENT.
fn is_rule_not_found(reply: &Reply, rule_id: &str) -> bool {
    let listed = reply
        .answer
        .json()
        .and_then(|body| {
            body.get("errors")
                .and_then(Json::as_array)
                .map(|errors| !errors.is_empty())
        })
        .unwrap_or(false);
    listed
        && !rule_id.is_empty()
        && reply
            .answer
            .text()
            .to_lowercase()
            .contains(&rule_id.to_lowercase())
}

impl crate::connector::Auditor for Exabeam {
    /// `GET /correlation-rules/v2/rules/{id}` by the id deployment state
    /// keeps, paced with every other Exabeam request, and the verdict of
    /// [`unchanged`]. A `404` Exabeam answers for the rule is a missing rule
    /// (in sync under a DISABLEMENT, which creates nothing); a `401`, a
    /// `403`, a `409` or any other `404` stops the tenant; an answer that is
    /// not a rule object is unreadable, never in sync.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        Box::pin(async move {
            use crate::connector::{AuditError, AuditFailure};
            let session = self.session(cx).map_err(|error| AuditError::of(&error))?;
            let reply = session
                .get_rule(&request.rule_id)
                .await
                .map_err(audit_error)?;
            let status = reply.answer.status;
            let held = match status {
                404 if is_rule_not_found(&reply, &request.rule_id) => None,
                404 => return Err(AuditError::with_status(AuditFailure::Route, 404)),
                200..=299 => match reply.answer.json() {
                    Some(rule @ Json::Object(_)) => Some(rule),
                    _ => return Err(AuditError::with_status(AuditFailure::Unreadable, status)),
                },
                status => return Err(AuditError::answered(status)),
            };
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has
/// none): [`unchanged`] decides, [`DRIFT`] explains. A rule expected
/// disabled that the tenant does not hold is in sync: Exabeam's disable
/// creates nothing for a rule it does not find (`recreate`).
pub fn audit_held(
    request: &crate::connector::AuditRequest,
    held: Option<&Json>,
) -> crate::connector::Audit {
    use crate::connector::{Audit, AuditState, Expect};
    if held.is_none() && request.expect == Expect::Present && request.disabled {
        return Audit {
            found: None,
            state: AuditState::InSync,
            differences: Vec::new(),
            held: None,
        };
    }
    Audit::of(
        request.expect,
        held,
        |held| {
            !unchanged(
                held,
                &crate::drift::resolve_placeholders(&request.body, held),
            )
        },
        |held| {
            let body = crate::drift::resolve_placeholders(&request.body, held);
            let mut found = crate::drift::diff(&body, held, &DRIFT);
            if held.get("autoDisabled") == Some(&Json::Bool(true))
                && body.get("enabled") != Some(&Json::Bool(false))
            {
                found.push(crate::drift::Difference {
                    path: "autoDisabled".to_owned(),
                    kind: crate::drift::Kind::Added,
                    expected: None,
                    observed: Some(Json::Bool(true)),
                });
            }
            found
        },
    )
}

// ---------------------------------------------------------------------------
// Search: the query runner and the live check.
// ---------------------------------------------------------------------------

#[expect(
    clippy::expect_used,
    reason = "regex literals, exercised by every SELECT case"
)]
fn select_patterns() -> &'static (Regex, Regex, Regex) {
    static PATTERNS: OnceLock<(Regex, Regex, Regex)> = OnceLock::new();
    PATTERNS.get_or_init(|| {
        (
            Regex::new(r"(?i)^\s*SELECT\s+(?:DISTINCT\s+)?").expect("a valid pattern"),
            Regex::new(r"(?i)\b(?:FROM|WHERE|GROUP-BY|ORDER-BY|LIMIT)\b|\|")
                .expect("a valid pattern"),
            Regex::new(r"(?i)\s+AS\s+([A-Za-z_][A-Za-z0-9_]*)\s*$").expect("a valid pattern"),
        )
    })
}

/// `text` split at the commas outside brackets and strings.
fn split_columns(text: &str) -> Vec<String> {
    let mut columns = Vec::new();
    let mut depth: i64 = 0;
    let mut quote: Option<char> = None;
    let mut escaped = false;
    let mut current = String::new();
    for character in text.chars() {
        if let Some(open) = quote {
            current.push(character);
            if escaped {
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character == open {
                quote = None;
            }
            continue;
        }
        match character {
            '"' | '\'' => quote = Some(character),
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                columns.push(current.trim().to_owned());
                current.clear();
                continue;
            }
            _ => {}
        }
        current.push(character);
    }
    columns.push(current.trim().to_owned());
    columns.retain(|column| !column.is_empty());
    columns
}

/// The columns a `SELECT` names, each by its `AS` name when it has one;
/// empty for `SELECT *` or a query without `SELECT` (`selected_columns`).
pub fn selected_columns(query: &str) -> Vec<String> {
    let (select, clause, alias) = select_patterns();
    let Some(head) = select.find(query) else {
        return Vec::new();
    };
    // A regex match's bounds are char boundaries.
    let rest = crate::cut(query, head.end(), query.len());
    let end = clause.find(rest).map_or(rest.len(), |found| found.start());
    let columns = split_columns(crate::cut(rest, 0, end));
    if columns.is_empty() || columns == ["*"] {
        return Vec::new();
    }
    columns
        .into_iter()
        .map(|column| {
            alias
                .captures(&column)
                .and_then(|captures| captures.get(1))
                .map_or_else(|| column.clone(), |name| name.as_str().to_owned())
        })
        .collect()
}

/// What Exabeam answers to a search: its `rows` (the entries that are
/// objects are rows), and its `totalRows`.
#[derive(Default, Deserialize)]
struct Search {
    #[serde(default, deserialize_with = "lenient")]
    rows: Vec<Json>,
    #[serde(default, rename = "totalRows")]
    total_rows: Member,
}

/// The answer's rows, flattened, and its `totalRows`.
fn rows(search: &Search) -> (Vec<Row>, Option<i64>) {
    let rows = search
        .rows
        .iter()
        .filter_map(Json::as_object)
        .map(flatten)
        .collect();
    let total = match search.total_rows.get() {
        Some(Json::Int(total)) => Some(*total),
        _ => None,
    };
    (rows, total)
}

/// `POST /search/v2/events`: the answer, or the reason it has none.
async fn search(
    session: &Session<'_>,
    body: &Json,
    timeout: Duration,
) -> Result<(Search, Completeness), ConnectorError> {
    let tenant = session.tenant().to_owned();
    let refused = |status: u16, message: String, detail: Option<String>| {
        ConnectorError::refused(PLATFORM, &tenant, Some(status), message, detail)
    };
    let reply = match session.search(body, Some(timeout)).await {
        Ok(reply) => reply,
        Err(Failure::Tenant(error)) => {
            return Err(ConnectorError::authentication(
                PLATFORM,
                &tenant,
                error.status,
                error.to_string(),
            ));
        }
        Err(Failure::Api(error)) => {
            return Err(refused(
                error.status,
                format!("Exabeam could not run the search on {tenant}"),
                Some(error.detail),
            ));
        }
        // The search has no cancel: stopping waiting closes the connection.
        Err(Failure::NoAnswer(error)) => return Err(error),
    };
    let action = format!("POST {SEARCH_PATH}");
    match reply.answer.status {
        200 => {
            let found = reply.answer.read::<Search>().ok_or_else(|| {
                crate::completeness::not_understood(
                    PLATFORM,
                    &tenant,
                    format!("Exabeam did not answer the search with JSON on {tenant}"),
                    None,
                )
            })?;
            let said = crate::completeness::listing(
                &reply.answer.body,
                "/rows",
                serde_json::Value::is_object,
            )
            .ok_or_else(|| crate::completeness::unanswered(PLATFORM, &tenant, "Exabeam"))?;
            Ok((
                found,
                crate::completeness::listed_errors(
                    said.get("errors").and_then(serde_json::Value::as_array),
                ),
            ))
        }
        400 => Err(refused(
            400,
            format!("Exabeam refused the query on {tenant}"),
            Some(api_error(&action, &reply).detail),
        )),
        status => Err(refused(
            status,
            format!("Exabeam answered HTTP {status} to the search on {tenant}"),
            Some(api_error(&action, &reply).detail),
        )),
    }
}

/// Runs `request` on the tenant: at most 3,000
/// rows, the query's `SELECT` columns or every field.
pub async fn run_query(
    session: &Session<'_>,
    request: &QueryRequest,
) -> Result<QueryOutcome, ConnectorError> {
    let limit = request.limit.saturating_add(1).min(MAX_ROWS);
    let body = search_body(
        &request.text,
        request.window.start,
        request.window.end,
        limit,
        &selected_columns(&request.text),
    );
    let (found, completeness) = search(session, &body, request.timeout).await?;
    let (rows, total) = rows(&found);
    let shown: Vec<Row> = rows.iter().take(request.limit).cloned().collect();
    let mut warnings = Vec::new();
    if request.limit >= MAX_ROWS {
        warnings.push("Exabeam returns at most 3,000 rows per search".to_owned());
    }
    let truncated = rows.len() > request.limit
        || total.is_some_and(|total| {
            usize::try_from(total).map_or(total > 0, |total| total > shown.len())
        });
    let completeness = completeness.warn(&mut warnings);
    Ok(QueryOutcome {
        columns: columns_of(&shown),
        rows: shown,
        truncated,
        completeness,
        warnings,
        vendor_query_id: None,
        sent: None,
        language: Some("exabeam".to_owned()),
    })
}

/// One row over `request.window`, every field: whether the tenant accepts
/// the filter. A `200` passes, a `400`
/// refuses the query with Exabeam's message, any other answer fails.
pub async fn check_query(
    session: &Session<'_>,
    request: &QueryRequest,
) -> Result<LiveCheck, ConnectorError> {
    let body = search_body(
        &request.text,
        request.window.start,
        request.window.end,
        1,
        &[],
    );
    let (found, completeness) = search(session, &body, request.timeout).await?;
    let (rows, _) = rows(&found);
    Ok(LiveCheck {
        result: Some(QueryOutcome {
            columns: columns_of(&rows),
            rows,
            truncated: false,
            completeness,
            warnings: Vec::new(),
            vendor_query_id: None,
            sent: None,
            language: Some("exabeam".to_owned()),
        }),
        ..LiveCheck::default()
    })
}

/// The window a rule's sequence filters are checked over: the 15 minutes
/// before `end`, the console's "Test Last 15 mins".
pub fn rule_check_window(end: jiff::Timestamp) -> crate::connector::TimeWindow {
    let start = end
        .checked_sub(jiff::SignedDuration::from_mins(
            opentide_compile::exabeam::LIVE_WINDOW_MINUTES,
        ))
        .unwrap_or(end);
    crate::connector::TimeWindow { start, end }
}

// ---------------------------------------------------------------------------
// The platform.
// ---------------------------------------------------------------------------

/// The platform: a deployer, a live validator and a query runner, every
/// session paced by the process's pacer.
#[derive(Debug)]
pub struct Exabeam {
    pacer: Arc<Pacer>,
    /// The read-only backtester, on the same pacer.
    backtest: crate::backtest::exabeam::ExabeamBacktest,
    /// The token of each tenant the deployer reached in this run.
    tokens: Mutex<std::collections::BTreeMap<TenantLabel, Secret>>,
    /// The tenants' rule listings of the run, one each (RFC 0041).
    listings: Listings,
}

impl Default for Exabeam {
    fn default() -> Self {
        Self::with_pacer(shared_pacer())
    }
}

impl Exabeam {
    /// The platform, paced by the process's pacer.
    pub fn new() -> Self {
        Self::default()
    }

    /// The platform, paced by `pacer`.
    pub fn with_pacer(pacer: Arc<Pacer>) -> Self {
        Self {
            backtest: crate::backtest::exabeam::ExabeamBacktest::new(Arc::clone(&pacer)),
            pacer,
            tokens: Mutex::new(std::collections::BTreeMap::new()),
            listings: Listings::default(),
        }
    }

    /// A session for `cx`.
    pub fn session<'a>(&self, cx: TenantContext<'a>) -> Result<Session<'a>, ConnectorError> {
        Session::new(cx, Arc::clone(&self.pacer))
    }

    /// A session for `cx` that holds its token: the client id and secret and
    /// the API's address read, the sign-in made once, and the token kept for
    /// the first rule's session (no second sign-in). What
    /// [`Deployer::open`] and [`Prober::probe`] both do first.
    async fn signed_in<'a>(&self, cx: TenantContext<'a>) -> Result<Session<'a>, TenantFailure> {
        let session = self
            .session(cx)
            .map_err(|error| TenantFailure::of(Failure::NoAnswer(error)))?;
        let token = session.token(false).await.map_err(TenantFailure::of)?;
        self.tokens
            .lock()
            .await
            .insert(cx.tenant.label.clone(), token);
        Ok(session)
    }
}

/// A tenant failure as the probe reports it: a refused API key is
/// [`ConnectorError::Authentication`] (`authentication_failed`), anything
/// else as a deploy reports it.
fn probe_error(failure: TenantFailure, tenant: &str) -> ConnectorError {
    if failure.code == UNAUTHORIZED {
        ConnectorError::authentication(PLATFORM, tenant, failure.status, failure.message)
    } else {
        failure.into_error(tenant)
    }
}

impl Prober for Exabeam {
    /// The sign-in a deploy makes (`POST /auth/v1/token`), then one
    /// `GET /correlation-rules/v2/rules?nameContains=…`, a read that lists
    /// the rules whose name holds a word and changes nothing. A refused key
    /// is `authentication_failed`; a tenant without the feature (HTTP 409)
    /// or any other non-2xx answer is `tenant_refused`.
    fn probe<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        crate::connector::probing(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let session = self
                .signed_in(cx)
                .await
                .map_err(|failure| probe_error(failure, tenant))?;
            let reply = session
                .request(
                    &crate::transport::Method::GET,
                    RULES_PATH,
                    &[("nameContains", "opentide")],
                    None,
                    None,
                )
                .await
                .map_err(|failure| probe_error(TenantFailure::of(failure), tenant))?;
            crate::connector::probe_verdict(
                PLATFORM,
                tenant,
                "listing the correlation rules",
                reply.answer.status,
            )
        })
    }
}

impl Deployer for Exabeam {
    /// The tenant's client id and secret and its API's address, then the
    /// sign-in, once: the first rule's session reuses the token.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            self.signed_in(cx)
                .await
                .map(|_| ())
                .map_err(|failure| failure.into_error(tenant))
        })
    }

    /// [`open`](Deployer::open), and the run's start on the tenant: the
    /// listing an earlier run took there is forgotten, so a lookup by marker
    /// reads the tenant as it is now (RFC 0041).
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<crate::connector::TenantState, crate::connector::DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let session = self.signed_in(cx).await.map_err(|failure| {
                let mut failed = crate::connector::DeployError::from(failure.into_error(tenant));
                failed.scope = crate::connector::DeployScope::Tenant;
                failed
            })?;
            self.listings.invalidate(&listing_key(&session));
            Ok(crate::connector::TenantState::none())
        })
    }

    /// One rule from the compiled body alone: its name is the body's, a
    /// [`Operation::Disable`] disables; a delete takes no body. What was
    /// done is the outcome's event (`exabeam_rule_created`, `_updated`,
    /// `_disabled`, `_deleted`, with its `rule_id`).
    ///
    /// A rule Exabeam refuses fails with the failure's own code
    /// (`exabeam_name_conflict`, `exabeam_request_rejected`, ...) and its
    /// fields (`detail`, `existing_id`, `errors`, `trace_id`, `name`), or
    /// the request's recreate refusal, whose [`DeployError::partial`] keeps
    /// the `exabeam_rule_recreated` warning raised before it. A refused key,
    /// no licence or no answer fails the tenant ([`UNAUTHORIZED`],
    /// [`FEATURE_UNAVAILABLE`], [`UNREACHABLE`]).
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let located = |failure: DeployFailure| {
                failure
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant)
            };
            let body = compiled_body(request, tenant)?;
            let name = body
                .get("name")
                .and_then(Json::as_str)
                .unwrap_or_default()
                .to_owned();
            let refusal = request
                .recreate_refusal
                .as_ref()
                .filter(|refusal| !refusal.message.is_empty());
            let token = self.tokens.lock().await.get(&cx.tenant.label).cloned();
            let session = Session::with_token(cx, Arc::clone(&self.pacer), token)
                .map_err(DeployError::from)?;
            let tenant_failed = |failure: TenantFailure| tenant_error(tenant, failure);
            let uuid = marker_uuid(request);
            let find = |gone: Option<String>| {
                let (session, located, tenant_failed) = (&session, &located, &tenant_failed);
                async move {
                    match rules_marked(session, &self.listings, uuid, gone.as_deref()).await {
                        Ok(listing) => Ok(listing),
                        Err(failure) => match lookup_failed(failure, uuid) {
                            Ok(event) => Err(DeployError::rule(located(DeployFailure::new(
                                event.code,
                                event.message,
                            )))),
                            Err(failure) => Err(tenant_failed(TenantFailure::of(failure))),
                        },
                    }
                }
            };
            // A create after the recorded rule was found gone creates it again.
            let was_gone = std::sync::atomic::AtomicBool::new(false);
            let apply = |target: Target| {
                let body = body.clone();
                let name = name.clone();
                let (session, was_gone, tenant_failed, located) =
                    (&session, &was_gone, &tenant_failed, &located);
                async move {
                    let rule_id = target.id().unwrap_or(&request.rule_id).to_owned();
                    let action = match target {
                        Target::Create => Action::Create,
                        Target::Delete(permit) => Action::Delete(permit),
                        Target::Existing(id) => Action::Update(id),
                    };
                    let creating = matches!(action, Action::Create);
                    let target = if creating {
                        String::new()
                    } else {
                        rule_id.clone()
                    };
                    let rule = RuleDeploy {
                        action,
                        body,
                        name,
                        disable: request.operation == Operation::Disable,
                        recreate_refusal: refusal
                            .map(|refusal| (refusal.code, refusal.message.clone())),
                        marked: request.adopt || request.uuid.is_some(),
                    };
                    let mut outcome = deploy_rule(session, &rule).await.map_err(tenant_failed)?;
                    // One the seam is about to look up is left for that
                    // lookup to judge (#4507).
                    if !(outcome.gone && looks_up_gone(request, &target)) {
                        noted(
                            &self.listings,
                            session,
                            &target,
                            (&outcome.state, outcome.gone),
                            &rule.body,
                        );
                    }
                    if creating && was_gone.load(std::sync::atomic::Ordering::Relaxed) {
                        outcome.warnings.insert(0, recreated());
                    }
                    let gone = std::mem::take(&mut outcome.gone);
                    if gone {
                        was_gone.store(true, std::sync::atomic::Ordering::Relaxed);
                    }
                    let done = reported(outcome, &rule_id, request.operation, refusal, located)?;
                    Ok(if gone {
                        Sent::Gone(done)
                    } else {
                        Sent::Done(done)
                    })
                }
            };
            let result =
                crate::deploy::adopt::deploy(&ADOPTION, (tenant, request), find, apply).await;
            if let Some(token) = session.current_token().await {
                self.tokens
                    .lock()
                    .await
                    .insert(cx.tenant.label.clone(), token);
            }
            result
        })
    }

    /// A pull request's staging copy, deleted once its ownership is checked
    /// (deployment-state "The ownership check", exabeam-1.0 "Retiring a closed
    /// pull request").
    ///
    /// The id is used exactly as given: one that is not a canonical lower-case
    /// UUID is [`Retired::Left`], with nothing sent. The rule is read by its
    /// id (`GET /correlation-rules/v2/rules/{id}`). One whose `description`
    /// does not end with the rule's `opentide: <uuid>` line, as adoption
    /// reads it, is [`Retired::Left`], except for a `displaced` copy
    /// ([`StagedDelete::displaced`]). Then the `DELETE`
    /// ([`Retired::Deleted`]). A `404` to the read or the `DELETE`, which a
    /// route answers too, is [`Retired::Gone`] only once the tenant's
    /// unfiltered rule list lacks the id, as a deploy confirms one (#3849). A
    /// copy deleted or gone leaves the run's listing, so a later adoption in
    /// the run never finds it.
    ///
    /// # Errors
    ///
    /// A read that fails or answers another rule, a `404` the list does not
    /// confirm, or a `DELETE` Exabeam refuses, is the rule's failure, with a
    /// deploy's codes (`exabeam_request_rejected` for a `400`, else
    /// `exabeam_request_failed`): nothing is deleted on a failed read. A
    /// refused key, no licence, no token or no answer stops the tenant.
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        Box::pin(self.retire(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }
}

/// A tenant's failure, as a deploy's and a staging delete's error.
fn tenant_error(tenant: &str, failure: TenantFailure) -> DeployError {
    let mut failed = DeployError::tenant(
        DeployFailure::new(failure.code, failure.message)
            .with_field("platform", PLATFORM)
            .with_field("tenant", tenant),
    );
    failed.connector = failure.error;
    failed
}

/// A staging delete's failure *event* on rule *id*, the rule's.
fn retire_refused(tenant: &str, id: &str, event: Event) -> DeployError {
    let mut failure = DeployFailure::new(
        event.code,
        format!(
            "{}; rule {id} of tenant {tenant:?} is left for the next run",
            event.message
        ),
    )
    .with_field("platform", PLATFORM)
    .with_field("tenant", tenant);
    for (key, value) in event.fields {
        failure = failure.with_field(key, value);
    }
    DeployError::rule(failure)
}

/// A staging delete's failed call on rule *id*: the rule's, or, for a refused
/// key, no licence, no token or no answer, the tenant's.
fn retire_failed(tenant: &str, id: &str, failure: Failure) -> DeployError {
    match failure {
        Failure::Api(error) => retire_refused(tenant, id, failed(&error)),
        other => tenant_error(tenant, TenantFailure::of(other)),
    }
}

impl Exabeam {
    /// [`Deployer::retire_staged`], with the run's token of the tenant.
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let id = request.id();
        if !is_retirable_rule_id(id) {
            return Ok(Retired::Left(format!(
                "{id:?} is not an Exabeam rule id opentide retires (a lower-case UUID, \
                 8-4-4-4-12)"
            )));
        }
        let token = self.tokens.lock().await.get(&cx.tenant.label).cloned();
        let session =
            Session::with_token(cx, Arc::clone(&self.pacer), token).map_err(DeployError::from)?;
        let result = self.retire_on(&session, request).await;
        if let Some(token) = session.current_token().await {
            self.tokens
                .lock()
                .await
                .insert(cx.tenant.label.clone(), token);
        }
        result
    }

    /// The read, the marker check and the `DELETE` of *request*'s copy, whose
    /// id [`is_retirable_rule_id`] holds.
    async fn retire_on(
        &self,
        session: &Session<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let tenant = session.tenant();
        let id = request.id();
        let failed_call = |failure: Failure| retire_failed(tenant, id, failure);
        let action = format!("GET {RULES_PATH}/{id}");
        let reply = session.get_rule(id).await.map_err(failed_call)?;
        let status = reply.answer.status;
        let retired = if status == 404 {
            let error = api_error(&action, &reply);
            confirm_gone(session, id, &error).await?
        } else {
            if status >= 300 {
                return Err(failed_call(api_error(&action, &reply).into()));
            }
            // A `2xx` that is not this rule (a proxy's `{}`) proves nothing:
            // nothing is deleted on it.
            let rule = match reply.answer.json() {
                Some(Json::Object(rule)) if matches!(rule.get("id"), Some(Json::Str(held)) if held == id) => {
                    rule
                }
                _ => {
                    return Err(failed_call(
                        ApiError::new(action, status, "the answer is not the rule asked for")
                            .into(),
                    ));
                }
            };
            if request.marker_required() && !holds_marker(&rule, request.uuid()) {
                return Ok(Retired::Left(format!(
                    "Exabeam rule {id} does not carry the marker of its rule, the last line of \
                     its description: opentide: {}",
                    request.uuid()
                )));
            }
            let permit = match request.permit(&format!("Exabeam rule {id}"), session.tenant()) {
                Ok(permit) => permit,
                Err(left) => return Ok(left),
            };
            match session.delete_rule(permit).await {
                Ok(()) => Retired::Deleted,
                Err(Failure::Api(error)) if error.not_found() => {
                    confirm_gone(session, id, &error).await?
                }
                Err(failure) => return Err(failed_call(failure)),
            }
        };
        self.listings.forget(&listing_key(session), id);
        Ok(retired)
    }
}

/// A staging delete's `404` (*error*) on rule *id*: [`Retired::Gone`] once the
/// tenant's rule list confirms it ([`unconfirmed_gone`]).
///
/// # Errors
///
/// The rule's failure when the list holds the id or fails; the tenant's when
/// it is refused or gets no answer.
async fn confirm_gone(
    session: &Session<'_>,
    id: &str,
    error: &ApiError,
) -> Result<Retired, DeployError> {
    let tenant = session.tenant();
    match unconfirmed_gone(session, id, error).await {
        Ok(None) => Ok(Retired::Gone),
        Ok(Some(event)) => Err(retire_refused(tenant, id, event)),
        Err(failure) => Err(retire_failed(tenant, id, failure)),
    }
}

/// The rule's uuid, its marker: an adopting request names the rule by it, any
/// other carries it beside the recorded id (RFC 0041).
fn marker_uuid(request: &DeployRequest) -> &str {
    if request.adopt {
        &request.rule_id
    } else {
        request.uuid.as_deref().unwrap_or(&request.rule_id)
    }
}

/// What a rule's deploy to the rule *rule_id* (the id it was sent to, or the
/// rule's uuid for a create) reports: its outcome, or its failure, located by
/// *located*, with what it did before. A failure that is the request's
/// *refusal* is the refusal as it was given.
fn reported(
    outcome: RuleOutcome,
    rule_id: &str,
    operation: Operation,
    refusal: Option<&DeployFailure>,
    located: &impl Fn(DeployFailure) -> DeployFailure,
) -> Result<DeployOutcome, DeployError> {
    let done = DeployOutcome::with_id_change(outcome.state.clone(), rule_id, operation)
        .with_warnings(
            outcome
                .warnings
                .into_iter()
                .map(|warning| DeployWarning::new(warning.code, warning.message))
                .collect(),
        )
        .with_events(
            outcome
                .done
                .into_iter()
                .map(|(event, id)| DeployEvent::new(event).with_field("rule_id", id))
                .collect(),
        );
    let Some(failure) = outcome.failure else {
        return Ok(done);
    };
    let refused = refusal
        .filter(|refusal| refusal.code == failure.code && refusal.message == failure.message);
    let mut failed = located(match refused {
        Some(refusal) => refusal.clone(),
        None => DeployFailure::new(failure.code, failure.message),
    });
    for (key, value) in failure.fields {
        failed = failed.with_field(key, value);
    }
    // A failure leaves no id to record: only the warnings before it.
    let mut partial = done;
    partial.remote_id = None;
    Err(DeployError::rule(failed).with_partial(partial))
}

impl LiveValidator for Exabeam {
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move { check_query(&self.session(cx)?, request).await })
    }
}

impl QueryRunner for Exabeam {
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move { run_query(&self.session(cx)?, request).await })
    }
}

impl Platform for Exabeam {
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

    /// A rule with no recorded id is looked up by the `opentide: <uuid>` line
    /// of its description before a create (exabeam-1.0, Pull-request staging).
    fn adopts_by_marker(&self) -> bool {
        true
    }
}

#[cfg(test)]
#[path = "exabeam_tests.rs"]
mod tests;
