//! Verus: proved in #5318
//!
//! Bitdefender GravityZone (bitdefender-1.0, Deploy): custom detection rules
//! through the Incidents API, JSON-RPC 2.0 at `<url>/v1.0/jsonrpc/incidents`.
//!
//! How the client speaks to GravityZone, rule by rule:
//!
//! - Every request is a `POST` with a fresh string `id`. A personal API key
//!   is HTTP Basic (the key as user name), a service key the `X-API-Key`
//!   header. A response with an `error` member is a failure whatever its
//!   HTTP status.
//! - `-32001`, HTTP 401 and HTTP 403 refuse the whole tenant
//!   (`bitdefender_tenant_unauthorized`), and `-32601` says it has no
//!   Incidents API (`bitdefender_incidents_api_unavailable`, an on-premises
//!   console). `-32003` and HTTP 429 are waited out ([`RATE_LIMIT`]:
//!   `Retry-After`, at most 120 s, else 60 s) and the same request is sent
//!   again, because a rate-limited request was not executed: at most ten
//!   times.
//! - `createCustomRule` and `deleteCustomRule` are paced at most five per
//!   rolling minute per API key, across every tenant of the run that shares
//!   the key ([`pacer`]). The pacer holds a per-process salted digest of the
//!   key ([`pace_key`]), never the key.
//! - No transport-level retry: a create that got no answer may have
//!   happened, so it is sent again once, never more, and a name conflict on
//!   that retry is `bitdefender_create_unconfirmed`.
//! - The GravityZone rule id is what deployment state records
//!   ([`IdChange`]): deploy never lists rules nor finds one by name. An
//!   update sends the whole payload; a rule the tenant lost (`-32002`) is
//!   created again, or forgotten when it was to be disabled. Exclusion rules
//!   (`type: 2`) are never created, updated or deleted: every call carries
//!   `type: 1` (`opentide-compile`'s params).
//!
//! The params are `opentide-compile`'s (`bitdefender::create_params`,
//! `update_params`, `delete_params`). GravityZone has no live validation and
//! no query runner here (`supported: false`).

use std::hash::BuildHasher as _;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use opentide_compile::Json;
use opentide_compile::bitdefender::{
    CREATE, DELETE, GravityZoneRule, UPDATE, create_params, delete_params, update_params,
};
use opentide_compile::json::Object;
use opentide_compile::marker::{self, Marked};

use crate::deploy::adopt::{self, Sent, Target, looks_up_gone};
#[cfg(verus_keep_ghost)]
use crate::deploy::listing::texts_of;
use crate::deploy::listing::{Keyed, ListedRule, Listings, Moment, Naming, copied};
use opentide_schema::objects::platform::bitdefender::Kind as RuleKind;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::ascii_lower;
use opentide_workspace::state::delete::DeletePermit;
use serde::Deserialize;
use vstd::prelude::*;

use crate::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, BoxFuture, CodedError, DeployError, DeployEvent,
    DeployFailure, DeployOutcome, DeployRequest, DeployWarning, Deployer, Operation, Platform,
    RULE_GONE, Retired, StagedDelete, TenantContext,
};
use crate::drift::path::{self, Segment};
use crate::drift::{Difference, Kind, Profile, shown};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::pace::Pacer;
use crate::reply::{Member, object_or_none};
use crate::retry::{Attempt, RetryPolicy};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Bitdefender.as_str();

/// The Incidents API's JSON-RPC endpoint, under the tenant's `url`.
pub const API_PATH: &str = "/v1.0/jsonrpc/incidents";

/// The key is refused.
pub const UNAUTHORIZED: i64 = -32001;
/// The rule does not exist.
pub const NOT_FOUND: i64 = -32002;
/// Rate limited: the request was not executed.
pub const TOO_MANY_REQUESTS: i64 = -32003;
/// The method does not exist: no Incidents API.
pub const METHOD_NOT_FOUND: i64 = -32601;

/// At most this many paced calls per [`PACE_WINDOW`] per API key.
pub const PACED_CALLS: usize = 5;
/// The pacing window.
pub const PACE_WINDOW: Duration = Duration::from_secs(60);
/// The methods paced per API key.
pub const PACED_METHODS: [&str; 2] = [CREATE, DELETE];
/// The wait when a rate limit names no `Retry-After`.
pub const DEFAULT_RETRY_AFTER: Duration = Duration::from_secs(60);
/// Rate-limited resends of one request before it fails.
pub const MAX_RATE_LIMITED: u32 = 10;
/// How a rate-limited request is waited out and sent again.
pub const RATE_LIMIT: RetryPolicy =
    RetryPolicy::rate_limited(MAX_RATE_LIMITED, DEFAULT_RETRY_AFTER);

/// `bitdefender_tenant_unauthorized`.
pub const TENANT_UNAUTHORIZED: &str = crate::tenant_codes::BITDEFENDER.unauthorized;
/// `bitdefender_incidents_api_unavailable`.
pub const INCIDENTS_API_UNAVAILABLE: &str = "bitdefender_incidents_api_unavailable";
/// `bitdefender_tenant_unreachable`.
pub const TENANT_UNREACHABLE: &str = crate::tenant_codes::BITDEFENDER.unreachable;
/// `bitdefender_request_failed`.
pub const REQUEST_FAILED: &str = crate::tenant_codes::BITDEFENDER.request_failed;
/// `bitdefender_name_conflict`.
pub const NAME_CONFLICT: &str = "bitdefender_name_conflict";
/// `bitdefender_create_unconfirmed`.
pub const CREATE_UNCONFIRMED: &str = "bitdefender_create_unconfirmed";
/// `bitdefender_create_no_id`.
pub const CREATE_NO_ID: &str = "bitdefender_create_no_id";
/// `bitdefender_kind_changed`.
pub const KIND_CHANGED: &str = "bitdefender_kind_changed";
/// `bitdefender_rule_missing`.
pub const RULE_MISSING: &str = "bitdefender_rule_missing";
/// `bitdefender_rule_recreated`.
pub const RULE_RECREATED: &str = "bitdefender_rule_recreated";
/// `bitdefender_actions_unsupported`.
pub const ACTIONS_UNSUPPORTED: &str = "bitdefender_actions_unsupported";
/// `bitdefender_create_retried`: the first create got no answer (a log
/// event, not a warning).
pub const CREATE_RETRIED: &str = "bitdefender_create_retried";
/// The event of a rule found by its opentide marker and adopted (#4228): a
/// rule with no recorded id, a recorded rule the tenant lost, or a create
/// refused for its name whose rule carries the marker. Its `rule_id` is the
/// adopted rule's id, which deployment state records.
pub const RULE_ADOPTED: &str = "bitdefender_rule_adopted";
/// The failure of a rule whose opentide marker several rules on the tenant
/// carry (#4228): nothing is written; its `ids` field lists them.
pub const RULE_DUPLICATED: &str = "bitdefender_rule_duplicated";
/// The failure of a rule the tenant's rules could not be listed for, to look
/// it up by its opentide marker (#4228): nothing is written, never a create.
pub const RULE_LOOKUP_FAILED: &str = "bitdefender_rule_lookup_failed";
/// What adoption by marker raises on GravityZone.
pub const CODES: crate::deploy::adopt::Codes = crate::deploy::adopt::Codes {
    product: "GravityZone",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};

/// The connect timeout and the read timeout of each request to the tenant;
/// with retries, a whole request can take longer.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

/// How a GravityZone tenant is reached: 30 s, and no transport retry (a
/// create that got no answer must not be sent again blindly).
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        timeout: REQUEST_TIMEOUT,
        retry: RetryPolicy::none(),
        ..HttpSettings::default()
    }
}

/// A JSON-RPC call that failed for this rule only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApiError {
    /// The JSON-RPC method that failed (`createCustomRule`).
    pub method: String,
    /// The JSON-RPC error code, when there was one.
    pub code: Option<i64>,
    /// What failed.
    pub message: String,
    /// `error.data.details`, when given.
    pub details: Option<String>,
    /// The HTTP status of the answer that failed, `None` where none came.
    pub status: Option<u16>,
}

impl ApiError {
    fn new(method: &str, code: Option<i64>, message: impl Into<String>) -> Self {
        Self {
            method: method.to_owned(),
            code,
            message: message.into(),
            details: None,
            status: None,
        }
    }

    /// This error, answered with the HTTP *status*.
    fn answered(mut self, status: u16) -> Self {
        self.status = Some(status);
        self
    }

    /// The error and its details, as one text (`text`).
    pub fn text(&self) -> String {
        match &self.details {
            Some(details) if !details.is_empty() => format!("{self} {details}"),
            _ => self.to_string(),
        }
    }

    /// GravityZone refused a create because the name exists in the company
    /// (`name_conflict`).
    pub fn name_conflict(&self) -> bool {
        self.method == CREATE && is_name_conflict(self.details.as_deref())
    }

    /// GravityZone refused an update because the rule's kind differs
    /// (`type_mismatch`).
    pub fn type_mismatch(&self) -> bool {
        self.method == UPDATE && type_mismatch(&self.text())
    }
}

impl std::fmt::Display for ApiError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.code {
            Some(code) => write!(f, "{}: error {code}: {}", self.method, self.message)?,
            None => write!(f, "{}: {}", self.method, self.message)?,
        }
        if let Some(details) = self
            .details
            .as_deref()
            .filter(|details| !details.is_empty())
        {
            write!(f, " ({details})")?;
        }
        Ok(())
    }
}

fn pattern(
    cell: &'static OnceLock<Option<regex::Regex>>,
    text: &str,
) -> Option<&'static regex::Regex> {
    cell.get_or_init(|| regex::Regex::new(text).ok()).as_ref()
}

/// Whether a refusal's `error.data.details` says the rule name is already
/// taken (`is_name_conflict`). The spec maps `bitdefender_name_conflict` by
/// the details, not by the error code, which GravityZone shares with other
/// invalid parameters. The exact text is unconfirmed (RFC 0016, open
/// questions): this one pattern is what to tighten after a tenant check.
pub fn is_name_conflict(details: Option<&str>) -> bool {
    static NAME: OnceLock<Option<regex::Regex>> = OnceLock::new();
    static TAKEN: OnceLock<Option<regex::Regex>> = OnceLock::new();
    let text = details.unwrap_or_default();
    pattern(&NAME, r"(?i)\bnames?\b").is_some_and(|name| name.is_match(text))
        && pattern(
            &TAKEN,
            r"(?i)duplicat|already exists?|\bexists\b|taken|in use|unique",
        )
        .is_some_and(|taken| taken.is_match(text))
}

/// Whether an update's refusal says the rule's kind differs.
fn type_mismatch(text: &str) -> bool {
    static MISMATCH: OnceLock<Option<regex::Regex>> = OnceLock::new();
    pattern(
        &MISMATCH,
        r"(?i)\b(?:sub)?type\b[^.]*(?:mismatch|does not match|differ|cannot be changed)|(?:mismatch|cannot change)[^.]*\b(?:sub)?type\b",
    )
    .is_some_and(|mismatch| mismatch.is_match(text))
}

/// The 24-hex id a `createCustomRule` with `returnRuleId: true` answered
/// (`returned_rule_id`): the result itself, or its `ruleId` or `id`.
pub fn returned_rule_id(result: &Json) -> Option<String> {
    let value = match result {
        Json::Object(object) => object.get("ruleId").or_else(|| object.get("id"))?,
        other => other,
    };
    let id = value.as_str()?.trim().to_lowercase();
    (id.len() == 24 && id.bytes().all(|byte| byte.is_ascii_hexdigit())).then_some(id)
}

/// The pacer's key for `api_key`: a digest salted per process, so the
/// pacer never holds the key and its keys mean nothing outside the process
/// (`pace_key`).
pub fn pace_key(api_key: &str) -> u64 {
    static SALT: OnceLock<std::hash::RandomState> = OnceLock::new();
    SALT.get_or_init(std::hash::RandomState::new)
        .hash_one(api_key)
}

/// The process's pacer: at most [`PACED_CALLS`] paced calls per rolling
/// [`PACE_WINDOW`] per API key, so tenants that share a key share its
/// budget.
pub fn pacer() -> &'static Pacer {
    static PACER: OnceLock<Pacer> = OnceLock::new();
    PACER.get_or_init(|| Pacer::new(PACED_CALLS, PACE_WINDOW))
}

/// How a call failed.
#[derive(Debug)]
pub enum CallError {
    /// This rule's call failed; the run goes on to the next rule.
    Api(ApiError),
    /// The call got no answer (a timeout, a reset, a truncated body): it may
    /// or may not have happened.
    NoAnswer(ConnectorError),
    /// The call was never sent: its connection could not be made, or the
    /// tenant's certificate was refused. Nothing happened.
    Unsent(ConnectorError),
    /// The tenant refused the key, has no Incidents API, or the run was
    /// cancelled: no rule on it can deploy. The code is Bitdefender's when
    /// the call names one ([`TENANT_UNAUTHORIZED`],
    /// [`INCIDENTS_API_UNAVAILABLE`]).
    Tenant(CodedError),
}

impl From<ConnectorError> for CallError {
    /// A wait the run cancelled, or a tenant's setup that cannot be used.
    fn from(error: ConnectorError) -> Self {
        Self::Tenant(error.into())
    }
}

impl From<ApiError> for CallError {
    fn from(error: ApiError) -> Self {
        Self::Api(error)
    }
}

/// One tenant's client.
pub struct Client<'a> {
    cx: TenantContext<'a>,
    pacer: &'a Pacer,
}

impl std::fmt::Debug for Client<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Client")
            .field("tenant", &self.cx.tenant.label)
            .finish_non_exhaustive()
    }
}

impl<'a> Client<'a> {
    /// The tenant's client, paced by `pacer`; rate limits are waited out
    /// on the pacer's clock.
    pub fn new(cx: TenantContext<'a>, pacer: &'a Pacer) -> Self {
        Self { cx, pacer }
    }

    fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    fn build(&self, body: &Json) -> Result<crate::transport::Request, CallError> {
        let tenant = self.cx.tenant;
        let base = tenant
            .secret("url")
            .map_err(CallError::from)?
            .expose()
            .trim_end_matches('/')
            .to_owned();
        let key = tenant.secret("api_key").map_err(CallError::from)?;
        let service = tenant
            .secret("key_type")
            .is_ok_and(|kind| kind.expose() == "service");
        let bytes = serde_json::to_vec(body).map_err(|error| {
            CallError::from(ConnectorError::Setup {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: error.to_string(),
            })
        })?;
        let mut builder = self
            .cx
            .http
            .request(crate::transport::Method::POST, &format!("{base}{API_PATH}"))
            .header("Accept", "application/json")
            .header("Content-Type", "application/json")
            .body(bytes);
        builder = if service {
            builder.secret_header("X-API-Key", key.expose())
        } else {
            builder.basic_auth(key.expose(), Some(""))
        };
        builder.build().map_err(|error| {
            CallError::from(ConnectorError::Setup {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: error.describe(),
            })
        })
    }

    /// Sends *body*: its status, `Retry-After`, bytes, and the credentials
    /// the request sent, to mask in whatever the answer is quoted in.
    async fn post(
        &self,
        body: &Json,
    ) -> Result<(u16, Option<String>, Vec<u8>, crate::answer::Credentials), CallError> {
        let request = self.build(body)?;
        let credentials = crate::answer::Credentials::of(&request);
        let classify = |error: ConnectorError| match error {
            ConnectorError::Cancelled => CallError::from(error),
            other => CallError::NoAnswer(other),
        };
        let response = self
            .cx
            .http
            .send_or_unsent(request, self.cx.cancel)
            .await
            .map_err(|failed| {
                if failed.unsent {
                    // Never sent, so nothing happened.
                    CallError::Unsent(failed.error)
                } else {
                    classify(failed.error)
                }
            })?;
        let status = response.status().as_u16();
        let retry_after = response
            .headers()
            .get(crate::transport::header::RETRY_AFTER)
            .and_then(|value| value.to_str().ok())
            .map(str::to_owned);
        let bytes = self
            .cx
            .http
            .bytes(response, self.cx.cancel)
            .await
            .map_err(classify)?;
        Ok((status, retry_after, bytes, credentials))
    }

    /// Deletes the rule *permit* is for.
    async fn delete(&self, permit: DeletePermit) -> Result<Json, CallError> {
        self.call(DELETE, &delete_params(&permit.spend())).await
    }

    /// Sends one JSON-RPC request and returns its `result` (`call`).
    pub async fn call(&self, method: &str, params: &Json) -> Result<Json, CallError> {
        let mut body = Object::new();
        body.insert("jsonrpc".into(), "2.0".into());
        body.insert("method".into(), method.into());
        body.insert("params".into(), params.clone());
        body.insert(
            "id".into(),
            uuid::Uuid::new_v4().simple().to_string().into(),
        );
        let body = Json::Object(body);
        let key = pace_key(
            self.cx
                .tenant
                .secret("api_key")
                .map_err(CallError::from)?
                .expose(),
        );
        let answered = RATE_LIMIT
            .wait_out(self.pacer.clock(), self.cx.cancel, || {
                self.attempt(method, &body, key)
            })
            .await?;
        answered.ok_or_else(|| {
            ApiError::new(
                method,
                Some(TOO_MANY_REQUESTS),
                format!("still rate limited after {MAX_RATE_LIMITED} waits"),
            )
            .answered(429)
            .into()
        })
    }

    /// Sends *body* once, paced: its `result`, or the rate limit that
    /// refused it.
    async fn attempt(
        &self,
        method: &str,
        body: &Json,
        key: u64,
    ) -> Result<Attempt<Json>, CallError> {
        if PACED_METHODS.contains(&method) {
            self.pacer.wait(key, self.cx.cancel).await?;
        }
        let (status, retry_after, bytes, credentials) = self.post(body).await?;
        interpret(
            self.tenant(),
            method,
            status,
            retry_after,
            &bytes,
            &credentials,
        )
    }
}

/// The refusal of the tenant *tenant*, coded *code*.
fn refusal(tenant: &str, status: u16, code: &'static str, message: String) -> CallError {
    CallError::Tenant(CodedError::new(
        code,
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("{code}: {message}"),
            None,
        ),
    ))
}

/// What a JSON-RPC answer to *method* is: its `result`, the rate limit that
/// refused it, or the failure it names.
fn interpret(
    tenant: &str,
    method: &str,
    status: u16,
    retry_after: Option<String>,
    bytes: &[u8],
    credentials: &crate::answer::Credentials,
) -> Result<Attempt<Json>, CallError> {
    let refused = |code: &'static str, message: String| refusal(tenant, status, code, message);
    if matches!(status, 401 | 403) {
        return Err(refused(
            TENANT_UNAUTHORIZED,
            format!("tenant {tenant} refused the API key: HTTP {status}"),
        ));
    }
    if status == 429 {
        return Ok(Attempt::RateLimited(retry_after));
    }
    let Some(answer) = crate::reply::read::<Envelope>(bytes) else {
        return Err(ApiError::new(
            method,
            None,
            format!("HTTP {status}: the answer is not JSON"),
        )
        .answered(status)
        .into());
    };
    if let Some(error) = answer.error {
        let code = match error.code.get() {
            Some(Json::Int(code)) => Some(*code),
            _ => None,
        };
        let message = error
            .message
            .get()
            .filter(|message| message.is_filled())
            .map(|message| credentials.mask_text(&Json::to_text(message)))
            .unwrap_or_default();
        return match code {
            Some(TOO_MANY_REQUESTS) => Ok(Attempt::RateLimited(retry_after)),
            Some(UNAUTHORIZED) => Err(refused(
                TENANT_UNAUTHORIZED,
                format!("tenant {tenant} refused the API key: {message}"),
            )),
            Some(METHOD_NOT_FOUND) => Err(refused(
                INCIDENTS_API_UNAVAILABLE,
                format!(
                    "tenant {tenant} has no {method} (on-premises GravityZone has no \
                     Incidents API)"
                ),
            )),
            _ => {
                let mut failure = ApiError::new(method, code, message).answered(status);
                failure.details =
                    details(error.data.get()).map(|details| credentials.mask_text(&details));
                Err(failure.into())
            }
        };
    }
    if status >= 300 {
        return Err(ApiError::new(method, None, format!("HTTP {status}"))
            .answered(status)
            .into());
    }
    match answer.result {
        Member::Present(result) => Ok(Attempt::Done(result)),
        Member::Absent => Err(ApiError::new(method, None, "the answer has no result")
            .answered(status)
            .into()),
    }
}

/// What GravityZone answers to a JSON-RPC call: an `error` object, or the
/// `result` (of any type, `null` included).
#[derive(Default, Deserialize)]
struct Envelope {
    #[serde(default, deserialize_with = "object_or_none")]
    error: Option<ErrorBody>,
    #[serde(default)]
    result: Member,
}

/// The `error` of an [`Envelope`]: each member as the JSON it holds.
#[derive(Default, Deserialize)]
struct ErrorBody {
    #[serde(default)]
    code: Member,
    #[serde(default)]
    message: Member,
    #[serde(default)]
    data: Member,
}

/// `error.data.details`, or `error.data` when it is a string.
fn details(data: Option<&Json>) -> Option<String> {
    match data? {
        Json::Object(data) => data
            .get("details")
            .filter(|details| !details.is_null())
            .map(Json::to_text),
        Json::Str(text) => Some(text.clone()),
        _ => None,
    }
}

/// What a deploy does to the rule on the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// No id is recorded: create the rule.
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
    /// What the block deploys on the tenant (`opentide-compile`'s
    /// `compile_rule`); unread for a delete.
    pub compiled: GravityZoneRule,
    /// Whether the block's status is a DISABLEMENT.
    pub disable: bool,
    /// Whether the block has actions the tenant cannot take (its
    /// `automatic_actions` is false): they are not sent.
    pub actions_unsupported: bool,
    /// Why deployment state cannot take a rule created again, when it
    /// cannot: a recorded
    /// rule the tenant lost is then not created again.
    pub recreate_refusal: Option<String>,
}

/// What deployment state makes of a deploy: the one enum the by-id
/// connectors share (#2939).
pub use crate::deploy::outcome::IdChange;

/// A warning a deploy raises, or a log event.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    /// The event (`bitdefender_rule_recreated`).
    pub event: &'static str,
    /// What happened.
    pub detail: String,
    /// Whether it raises the run's warning (the create retry only logs).
    pub raised: bool,
}

/// Why a rule failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// A request failed: its code (`bitdefender_request_failed`,
    /// `bitdefender_name_conflict`, `bitdefender_create_unconfirmed`,
    /// `bitdefender_create_no_id`, `bitdefender_kind_changed`), the error, and
    /// the request's own text.
    Request {
        /// Which of the codes above.
        code: &'static str,
        /// What failed, for the reader.
        error: String,
        /// The request's error, when it adds to it.
        detail: Option<String>,
    },
    /// Deployment state refused the rule created again
    /// ([`RuleDeploy::recreate_refusal`]).
    Refused(String),
    /// Several rules on the tenant carry the rule's opentide marker: their
    /// ids, in the order the tenant listed them ([`RULE_DUPLICATED`]).
    Duplicated(Vec<String>),
}

/// What a deploy of one rule did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleOutcome {
    /// The deployment-state change.
    pub state: IdChange,
    /// Warnings raised and events logged, in order.
    pub warnings: Vec<Warning>,
    /// The rule's failure.
    pub failure: Option<Failure>,
    /// A delete GravityZone answered with [`NOT_FOUND`]: the rule was gone
    /// already, and nothing was deleted (#3849).
    pub gone: bool,
    /// The id of the rule found by its opentide marker and adopted in place
    /// of a create refused for its name: [`RULE_ADOPTED`] (#4228). Set
    /// beside a [`RuleOutcome::failure`] too, when what was sent to the rule
    /// after it was found failed (#4323).
    pub adopted: Option<String>,
    /// The recorded rule GravityZone does not have ([`NOT_FOUND`] to its
    /// update), left to the caller to look up and create again
    /// ([`crate::deploy::adopt`], row 3b): nothing was written.
    pub missing: bool,
}

impl RuleOutcome {
    fn warn(&mut self, event: &'static str, detail: impl Into<String>) {
        self.warnings.push(Warning {
            event,
            detail: detail.into(),
            raised: true,
        });
    }

    fn fail(&mut self, code: &'static str, error: String, detail: Option<String>) {
        self.failure = Some(Failure::Request {
            code,
            error,
            detail,
        });
    }

    /// The rule under *rule_id* is of another kind than the block, as
    /// *detail* says.
    fn fail_kind_changed(&mut self, rule_id: &str, detail: String) {
        self.fail(
            KIND_CHANGED,
            format!(
                "GravityZone rule {rule_id} is of another kind; changing the kind means \
                 DELETION, then a new deploy"
            ),
            Some(detail),
        );
    }
}

/// A tenant error from a call: [`TENANT_UNREACHABLE`] for a call that got
/// no answer or was never sent, else the error itself.
fn tenant_error(error: CallError, tenant: &str) -> CodedError {
    match error {
        CallError::Tenant(error) => error,
        CallError::NoAnswer(error) | CallError::Unsent(error) => CodedError::new(
            TENANT_UNREACHABLE,
            ConnectorError::refused(
                PLATFORM,
                tenant,
                // Nothing came back: no status.
                None,
                format!("{TENANT_UNREACHABLE}: {}", error.text()),
                None,
            ),
        ),
        CallError::Api(error) => {
            ConnectorError::refused(PLATFORM, tenant, error.status, error.text(), None).into()
        }
    }
}

/// Deploys one rule with the process's
/// pacer. A rule's failure is in the outcome; an `Err` is the
/// tenant's (a refused key, no Incidents API, an unreachable tenant), which
/// stops the tenant.
pub async fn deploy_rule(
    cx: TenantContext<'_>,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, CodedError> {
    deploy_rule_with(cx, rule, pacer()).await
}

/// [`deploy_rule`] paced by `pacer`, on its clock.
pub async fn deploy_rule_with(
    cx: TenantContext<'_>,
    rule: &RuleDeploy,
    pacer: &Pacer,
) -> Result<RuleOutcome, CodedError> {
    let (outcome, sent) = deploy_on(&Client::new(cx, pacer), rule, None).await;
    sent.map(|()| outcome)
}

/// One rule deployed through *client*. With a *lookup* (the adoption seam's
/// deploy), a create refused for its name adopts the rule that carries the
/// opentide marker, and a recorded rule that is gone is left
/// [`RuleOutcome::missing`] for the seam to look up; without one, it is
/// created again here. The outcome is what was done, also before the tenant's
/// failure beside it.
async fn deploy_on(
    client: &Client<'_>,
    rule: &RuleDeploy,
    lookup: Option<&Lookup<'_>>,
) -> (RuleOutcome, Result<(), CodedError>) {
    let mut outcome = RuleOutcome {
        state: IdChange::Keep,
        warnings: Vec::new(),
        failure: None,
        gone: false,
        adopted: None,
        missing: false,
    };
    let sent = run(client, rule, &mut outcome, lookup)
        .await
        .map_err(|error| tenant_error(error, client.tenant()));
    (outcome, sent)
}

/// One rule of a tenant's listing, as the lookup by marker reads it.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
struct Listed {
    /// Its id, trimmed and lower-cased.
    id: String,
    /// The UUIDs of its marker tags ([`tag_uuids`]).
    uuids: Vec<String>,
    /// Its kind, `None` when its `subtype` is absent or names no kind
    /// ([`kind_of`]).
    kind: Option<RuleKind>,
}

/// Bitdefender's ids name one rule in either letter case.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
struct AnyCase;

verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExKind(RuleKind);

impl Naming for AnyCase {
    open spec fn name(id: Seq<char>) -> Seq<char> {
        ascii_lower(id)
    }
}

impl Keyed for Listed {
    closed spec fn key(&self) -> Option<Seq<char>> {
        Some(ascii_lower(self.id@))
    }

    closed spec fn marks(&self) -> Seq<Seq<char>> {
        texts_of(self.uuids@)
    }
}

} // verus!

#[verus_verify]
impl ListedRule for Listed {
    type Ids = AnyCase;

    /// Whatever the case of *id*: the listing's are lower-cased, an id given
    /// may not be.
    #[verus_spec]
    fn is(&self, id: &str) -> bool {
        self.id.as_str().eq_ignore_ascii_case(id)
    }

    #[verus_spec]
    fn again(&self) -> Self {
        Self {
            id: self.id.as_str().to_owned(),
            uuids: copied(&self.uuids),
            kind: self.kind,
        }
    }
}

/// The lookup by opentide marker (a tag `opentide:<uuid>`) of one rule on
/// one tenant, over the run's listing of that tenant.
struct Lookup<'s> {
    marked: &'s Listings<Vec<Listed>>,
    tenant: &'s str,
    uuid: &'s str,
    /// The kind of the rule's block.
    kind: RuleKind,
    /// The request's own rule id ([`DeployRequest::rule_id`]): a rule
    /// addressed under any other id was found by its marker.
    named: &'s str,
    /// The ids bound to other rules ([`DeployRequest::bound_elsewhere`]):
    /// never this rule's, whatever marker they carry.
    bound: &'s [String],
    /// The seam looks a recorded rule that is gone up (row 3b): it is left
    /// [`RuleOutcome::missing`], not created again here.
    seam: bool,
}

impl Lookup<'_> {
    /// What the seam's lookup read ([`adopt::Listing`]): as [`Lookup::ids`], and
    /// [`adopt::Listing::StillListed`] when the tenant still lists *gone*, the
    /// recorded id it answered not found ([`Listings::proving`]).
    async fn listing(
        &self,
        client: &Client<'_>,
        gone: Option<&str>,
    ) -> Result<Result<adopt::Listing, String>, CallError> {
        let load = || list_marked_calls(client);
        let listing = self.marked.proving(client.tenant(), gone, load).await;
        Ok(match rule_or_tenant(listing)? {
            Ok(Some(listing)) => Ok(adopt::Listing::Complete(self.marked_in(&listing))),
            Ok(None) => Ok(adopt::Listing::StillListed),
            Err(reason) => Err(unlisted(client, &reason)),
        })
    }

    /// The ids of the rules of *listing* that carry the marker, in order,
    /// each once, but the ids bound to other rules.
    fn marked_in(&self, listing: &[Listed]) -> Vec<String> {
        let mut ids: Vec<String> = Vec::new();
        for rule in listing {
            if rule.uuids.iter().any(|uuid| uuid == self.uuid)
                && !self.bound.contains(&rule.id)
                && !ids.contains(&rule.id)
            {
                ids.push(rule.id.clone());
            }
        }
        ids
    }

    /// The ids of the rules that carry the marker, in listing order, each
    /// once, but the ids bound to other rules; `Ok(Err)` is a listing that
    /// failed for the rule, `Err` the tenant's failure. The run's listing is
    /// read once and kept, unless *since* asks for one begun after it (the
    /// listing it replaces may predate a rule this run created).
    async fn ids(
        &self,
        client: &Client<'_>,
        since: Option<Moment>,
    ) -> Result<Result<Vec<String>, String>, CallError> {
        Ok(match marked_listing(self.marked, client, since).await? {
            Ok(listing) => Ok(self.marked_in(&listing)),
            Err(reason) => Err(unlisted(client, &reason)),
        })
    }

    /// The kind the run's listing gives the rule adopted under *rule_id*,
    /// when it is not the block's: GravityZone cannot change it, so nothing
    /// is to be sent. `None` for the request's own recorded rule, which was
    /// not looked up, and for a rule whose `subtype` the listing does not
    /// say. The spec leaves the listing's items unverified, so that fails
    /// neither the listing nor the rule: the update is sent, and GravityZone's
    /// own refusal ([`ApiError::type_mismatch`]) still says
    /// [`KIND_CHANGED`].
    fn other_kind(&self, rule_id: &str) -> Option<RuleKind> {
        if rule_id == self.named {
            return None;
        }
        let listing = self.marked.kept(self.tenant)?;
        let listed = listing.iter().find(|rule| rule.is(rule_id))?;
        listed.kind.filter(|kind| *kind != self.kind)
    }
}

/// Why the rule cannot be looked up: the tenant's rules could not be listed.
fn unlisted(client: &Client<'_>, reason: &str) -> String {
    format!(
        "the GravityZone rules of tenant {:?} could not be listed ({reason})",
        client.tenant()
    )
}

/// The run's listing of the tenant's marked rules, listed now when there is
/// none, or none begun after *since*: `Ok(Err)` is a listing that failed for
/// the rule, `Err` the tenant's failure. Neither is kept, and the listing
/// kept before it stays.
async fn marked_listing(
    marked: &Listings<Vec<Listed>>,
    client: &Client<'_>,
    since: Option<Moment>,
) -> Result<Result<std::sync::Arc<Vec<Listed>>, String>, CallError> {
    let load = || list_marked_calls(client);
    let listing = match since {
        Some(since) => marked.after(client.tenant(), since, load).await,
        None => marked.get(client.tenant(), load).await,
    };
    rule_or_tenant(listing)
}

/// *listed*, a listing's failure told apart: `Ok(Err)` the rule's, `Err` the
/// tenant's.
fn rule_or_tenant<T>(listed: Result<T, ListError>) -> Result<Result<T, String>, CallError> {
    match listed {
        Ok(listing) => Ok(Ok(listing)),
        Err(ListError::Call(CallError::Api(error))) => Ok(Err(error.to_string())),
        Err(ListError::Call(error)) => Err(error),
        Err(ListError::Read(error)) => Ok(Err(error.reason())),
    }
}

/// Whether *id* is a GravityZone rule id: 24 lower-case hex digits.
fn is_rule_id(id: &str) -> bool {
    id.len() == 24
        && id
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

async fn run(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
    lookup: Option<&Lookup<'_>>,
) -> Result<(), CallError> {
    let rule_id = match &rule.action {
        Action::Delete(permit) => {
            match client.delete(permit.clone()).await {
                Ok(_) => {}
                // GravityZone's "the rule does not exist": nothing to delete.
                Err(CallError::Api(error)) if error.code == Some(NOT_FOUND) => outcome.gone = true,
                Err(CallError::Api(error)) => {
                    outcome.fail(REQUEST_FAILED, error.to_string(), None);
                    return Ok(());
                }
                Err(other) => return Err(other),
            }
            outcome.state = IdChange::Forget;
            return Ok(());
        }
        Action::Create => None,
        Action::Update(rule_id) => Some(rule_id),
    };
    if rule.actions_unsupported {
        outcome.warn(
            ACTIONS_UNSUPPORTED,
            "the tenant has no automatic actions; the block's actions are not sent",
        );
    }
    let Some(rule_id) = rule_id else {
        return create(client, rule, outcome, lookup).await;
    };
    if update(client, rule, rule_id, outcome, lookup).await? {
        Ok(())
    } else if lookup.is_some_and(|lookup| lookup.seam) {
        outcome.missing = true;
        Ok(())
    } else {
        recreate(client, rule, outcome).await
    }
}

/// Updates the rule under *rule_id*: `false` when GravityZone does not have
/// it ([`NOT_FOUND`]); a refusal is the outcome's failure. A rule adopted
/// that the listing says is of another kind is refused with nothing sent
/// ([`Lookup::other_kind`]).
async fn update(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    outcome: &mut RuleOutcome,
    lookup: Option<&Lookup<'_>>,
) -> Result<bool, CallError> {
    if let Some(lookup) = lookup
        && let Some(kind) = lookup.other_kind(rule_id)
    {
        outcome.fail_kind_changed(
            rule_id,
            format!(
                "{LIST} lists it as a {} rule and the block is a {} one; no update was sent",
                kind.name(),
                lookup.kind.name()
            ),
        );
        return Ok(true);
    }
    match client
        .call(UPDATE, &update_params(&rule.compiled, rule_id))
        .await
    {
        Ok(_) => Ok(true),
        Err(CallError::Api(error)) if error.code == Some(NOT_FOUND) => Ok(false),
        Err(CallError::Api(error)) if error.type_mismatch() => {
            outcome.fail_kind_changed(rule_id, error.to_string());
            Ok(true)
        }
        Err(CallError::Api(error)) => {
            outcome.fail(REQUEST_FAILED, error.to_string(), None);
            Ok(true)
        }
        Err(other) => Err(other),
    }
}

/// The rule found under *rule_id* by its opentide marker, updated and
/// adopted: its id is recorded as a create's ([`RULE_ADOPTED`]). As the seam
/// does ([`crate::deploy::adopt`]), whatever fails after the lookup leaves it
/// adopted, so the next run updates it by id (#4323); only a rule that is
/// gone is not, and the tenant is listed again for the next lookup.
async fn adopt_found(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
    outcome: &mut RuleOutcome,
    lookup: &Lookup<'_>,
) -> Result<(), CallError> {
    outcome.state = IdChange::Record(rule_id.to_owned());
    outcome.adopted = Some(rule_id.to_owned());
    if !update(client, rule, rule_id, outcome, Some(lookup)).await? {
        lookup.marked.doubt(lookup.tenant, rule_id);
        outcome.state = IdChange::Keep;
        outcome.adopted = None;
        outcome.fail(
            REQUEST_FAILED,
            format!(
                "GravityZone rule {rule_id}, which carries the rule's opentide marker, was gone \
                 when it was updated; deploy again"
            ),
            None,
        );
    }
    Ok(())
}

/// A create refused for its name, or a create that may have landed: the
/// tenant is listed again, after that answer, and the one rule that carries
/// the marker is adopted. With no lookup, or none carrying it, *otherwise* says why the
/// rule failed; several carrying it is [`RULE_DUPLICATED`]. A listing that
/// fails keeps *otherwise*'s failure, after a [`RULE_LOOKUP_FAILED`]
/// warning.
async fn adopt_named(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
    lookup: Option<&Lookup<'_>>,
    otherwise: impl FnOnce(&mut RuleOutcome),
) -> Result<(), CallError> {
    let Some(lookup) = lookup else {
        otherwise(outcome);
        return Ok(());
    };
    match lookup.ids(client, Some(lookup.marked.now())).await? {
        Err(message) => {
            outcome.warn(RULE_LOOKUP_FAILED, message);
            otherwise(outcome);
        }
        Ok(ids) => match ids.as_slice() {
            [] => otherwise(outcome),
            [one] => adopt_found(client, rule, one, outcome, lookup).await?,
            several => outcome.failure = Some(Failure::Duplicated(several.to_vec())),
        },
    }
    Ok(())
}

async fn create(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
    lookup: Option<&Lookup<'_>>,
) -> Result<(), CallError> {
    let name = &rule.compiled.name;
    let params = create_params(&rule.compiled);
    let quoted = format!("{name:?}");
    let unconfirmed = format!(
        "the first create of {quoted} got no answer, so it may have succeeded with an id \
         opentide does not know. Resolve it in the GravityZone console (delete the rule, or \
         record its id in .opentide/states/deployment/)"
    );
    let result = match client.call(CREATE, &params).await {
        Ok(result) => result,
        Err(CallError::NoAnswer(first)) => {
            // No answer: the create may or may not have happened. Send it
            // once more, never more.
            outcome.warnings.push(Warning {
                event: CREATE_RETRIED,
                detail: first.text(),
                raised: false,
            });
            match client.call(CREATE, &params).await {
                Ok(result) => result,
                Err(CallError::NoAnswer(second)) => {
                    // Two creates may have landed: this rule only, the tenant goes on.
                    outcome.fail(
                        CREATE_UNCONFIRMED,
                        format!("{unconfirmed}; the retry got no answer either"),
                        Some(second.text()),
                    );
                    return Ok(());
                }
                // The retry never left (its connection refused), but the
                // first create may still have landed: unconfirmed all the
                // same, and the tenant goes on (#1658, D6).
                Err(CallError::Unsent(second)) => {
                    outcome.fail(
                        CREATE_UNCONFIRMED,
                        format!("{unconfirmed}; the retry could not be sent"),
                        Some(second.text()),
                    );
                    return Ok(());
                }
                // The name is taken, likely by the first create: the rule
                // that carries the marker is adopted.
                Err(CallError::Api(error)) if error.name_conflict() => {
                    return adopt_named(client, rule, outcome, lookup, |outcome| {
                        outcome.fail(
                            CREATE_UNCONFIRMED,
                            format!("{unconfirmed}; the retry found the name taken"),
                            Some(error.to_string()),
                        );
                    })
                    .await;
                }
                // The retry was refused, but the first create may still have
                // landed: unconfirmed, with the console-cleanup advice.
                Err(CallError::Api(error)) => {
                    outcome.fail(
                        CREATE_UNCONFIRMED,
                        format!("{unconfirmed}; the retry was refused"),
                        Some(error.to_string()),
                    );
                    return Ok(());
                }
                // The tenant refused the retry (401, 403) or the run was
                // cancelled: the first create may still have landed. Fail
                // this rule as unconfirmed, keeping its `create_retried`
                // warning; the tenant's next call meets the same refusal
                // and stops the run.
                Err(CallError::Tenant(second)) => {
                    outcome.fail(
                        CREATE_UNCONFIRMED,
                        format!("{unconfirmed}; the retry was refused by the tenant"),
                        Some(second.error.text()),
                    );
                    return Ok(());
                }
            }
        }
        Err(CallError::Api(error)) if error.name_conflict() => {
            return adopt_named(client, rule, outcome, lookup, |outcome| {
                outcome.fail(
                    NAME_CONFLICT,
                    format!(
                        "a GravityZone rule named {quoted} already exists in the company and \
                         carries no opentide marker of this rule; deploy does not adopt it. \
                         Rename the block (name) or remove the other rule"
                    ),
                    Some(error.to_string()),
                );
            })
            .await;
        }
        Err(CallError::Api(error)) => {
            outcome.fail(REQUEST_FAILED, error.to_string(), None);
            return Ok(());
        }
        Err(other) => return Err(other),
    };
    match returned_rule_id(&result) {
        Some(id) => outcome.state = IdChange::Record(id),
        None => outcome.fail(
            CREATE_NO_ID,
            format!(
                "createCustomRule for {quoted} answered {}, not a 24-hex rule id; the rule may \
                 exist on the tenant without a binding",
                result.to_compact()
            ),
            None,
        ),
    }
    Ok(())
}

/// The bound rule is gone (`-32002`) and nothing looks it up: it is
/// created again, or forgotten under a DISABLEMENT.
async fn recreate(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), CallError> {
    if rule.disable {
        outcome.warn(
            RULE_MISSING,
            "the recorded rule no longer exists on the tenant; its id is removed",
        );
        outcome.state = IdChange::Forget;
        return Ok(());
    }
    outcome.warn(
        RULE_RECREATED,
        "the recorded rule no longer exists on the tenant; creating it again",
    );
    if let Some(refusal) = &rule.recreate_refusal {
        outcome.failure = Some(Failure::Refused(refusal.clone()));
        return Ok(());
    }
    create(client, rule, outcome, None).await
}

/// A lookup by marker that did not read (*message*), as a rule's failure:
/// nothing is written.
fn unread(message: String, located: impl Fn(DeployFailure) -> DeployFailure) -> DeployError {
    DeployError::rule(located(DeployFailure::new(RULE_LOOKUP_FAILED, message)))
}

/// Why a request whose UUID names no marker is not looked up: an adoption is
/// decided by its marker alone, so it fails [`RULE_LOOKUP_FAILED`] and
/// nothing is written. Never an empty listing, which would say the tenant was
/// read (a recorded rule answered not found is looked for by its id instead).
fn unmarked(request: &DeployRequest) -> DeployFailure {
    DeployFailure::new(
        RULE_LOOKUP_FAILED,
        format!(
            "{:?} is not a UUID, so no marker can name it",
            request.rule_id
        ),
    )
}

impl Lookup<'_> {
    /// Adds the rule this run just created, *id*, to the run's listing under
    /// the lookup's marker, so a later lookup of the same rule in the run
    /// finds it rather than creating it again (a rule renamed meanwhile
    /// would not meet GravityZone's name check).
    fn created(&self, id: &str) {
        let listed = Listed {
            id: id.to_owned(),
            uuids: marker::is_uuid(self.uuid)
                .then(|| self.uuid.to_owned())
                .into_iter()
                .collect(),
            kind: Some(self.kind),
        };
        self.marked.record(self.tenant, id, listed);
    }
}

/// Keeps the run's listing of *tenant* (in *marked*) in step with *sent*: a
/// rule created (*addressed* is `None`) is noted under its marker, so the
/// rest of the run finds it; the rule *addressed*, when it was deleted or
/// found gone, is dropped, so the rest of the run never addresses it (a
/// delete then a create of the same rule on one SDK connection, #4323). One
/// the seam is about to look up is left for that lookup to judge (#4507).
fn noted(
    sent: &Result<Sent, DeployError>,
    request: &DeployRequest,
    addressed: Option<&str>,
    (marked, tenant): (&Listings<Vec<Listed>>, &str),
    lookup: Option<&Lookup<'_>>,
) {
    match (addressed, sent) {
        (None, Ok(Sent::Done(done))) => {
            if let (Some(IdChange::Record(id)), Some(lookup)) = (&done.id_change, lookup) {
                lookup.created(id);
            }
        }
        (Some(id), Ok(Sent::Gone(_))) => {
            if lookup.is_none() || !looks_up_gone(request, id) {
                marked.doubt(tenant, id);
            }
        }
        // The rule addressed was gone, and created again under a new id by a
        // request the seam does not look up.
        (Some(id), Ok(Sent::Done(done))) if matches!(&done.id_change, Some(IdChange::Record(new)) if new != id) =>
        {
            marked.forget(tenant, id);
            if let (Some(IdChange::Record(new)), Some(lookup)) = (&done.id_change, lookup) {
                lookup.created(new);
            }
        }
        (Some(id), Ok(Sent::Done(_))) if request.operation == Operation::Delete => {
            marked.forget(tenant, id);
        }
        _ => {}
    }
}

/// *sent*, minding whether the recorded rule answered gone (row 3b, *lost*):
/// a *create* the seam then makes is the rule created again, and leads with
/// [`RULE_RECREATED`] (bitdefender-1.0, Errors), on the outcome or on what a
/// failed create did. A create that adopted the rule carrying the marker
/// instead (its name was taken) created nothing, whether or not the rule then
/// took the update: [`RULE_ADOPTED`] alone.
fn after_lost(
    sent: Result<Sent, DeployError>,
    create: bool,
    lost: &AtomicBool,
) -> Result<Sent, DeployError> {
    if matches!(sent, Ok(Sent::Gone(_))) {
        lost.store(true, Ordering::Relaxed);
    }
    if !create || !lost.load(Ordering::Relaxed) {
        return sent;
    }
    let warning = DeployWarning::new(
        RULE_RECREATED,
        "the recorded rule no longer exists on the tenant; creating it again",
    );
    let adopted = |done: &DeployOutcome| done.events.iter().any(|event| event.name == RULE_ADOPTED);
    match sent {
        Ok(Sent::Done(done)) if adopted(&done) => Ok(Sent::Done(done)),
        Err(error) if error.partial.as_deref().is_some_and(adopted) => Err(error),
        Ok(Sent::Done(mut done)) => {
            done.warnings.insert(0, warning);
            Ok(Sent::Done(done))
        }
        Err(mut error) => {
            let mut partial = error
                .partial
                .take()
                .map_or_else(|| DeployOutcome::new(None, Operation::Create), |done| *done);
            partial.warnings.insert(0, warning);
            Err(error.with_partial(partial))
        }
        other => other,
    }
}

/// The platform: a deployer and a drift read-back. No live validator and no
/// query runner.
///
/// A run of `opentide drift` lists each tenant's detection rules once, however
/// many rules it compares (`DriftListings`); `Auditor::begin_run` forgets the
/// listings, so the next run reads the tenant afresh. A run of deploys keeps
/// its own (`marked`).
#[derive(Debug, Default)]
pub struct Bitdefender {
    listings: std::sync::Mutex<DriftListings>,
    /// Each tenant's marked rules, listed once a run for adoption by marker
    /// (#4228). A registry, so a run, has its own platform.
    marked: Listings<Vec<Listed>>,
    /// The pacer of its deploys; `None` for the process's ([`pacer`]).
    paced: Option<std::sync::Arc<Pacer>>,
}

/// The listing of each tenant (by name) a run has made, behind a lock a read
/// holds while it asks the tenant, so that two audits of one tenant never
/// list it twice. `None` until read; a failure is kept as the listing.
type DriftListings =
    std::collections::BTreeMap<String, std::sync::Arc<tokio::sync::Mutex<Option<Listing>>>>;

/// A tenant's listing, or why it is not complete.
type Listing = Result<std::sync::Arc<Vec<Json>>, AuditError>;

impl Bitdefender {
    /// A platform whose deploys are paced by *pacer*, not the process's: what
    /// runs many deploys in one process (the random deploy histories).
    #[must_use]
    pub fn with_pacer(pacer: std::sync::Arc<Pacer>) -> Self {
        Self {
            paced: Some(pacer),
            ..Self::default()
        }
    }

    /// The slot of *tenant*'s listing for this run of `opentide drift`.
    fn slot(&self, tenant: &str) -> std::sync::Arc<tokio::sync::Mutex<Option<Listing>>> {
        let mut kept = self
            .listings
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        std::sync::Arc::clone(kept.entry(tenant.to_owned()).or_default())
    }
}

impl Deployer for Bitdefender {
    /// The console's `url` and `api_key`: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move {
            cx.tenant.secret("url")?;
            cx.tenant.secret("api_key").map(|_| ())
        })
    }

    /// A run of deploys to the tenant starts: its marker listing from an
    /// earlier run is forgotten, so this run lists the tenant afresh (an SDK
    /// connection begins again once its tenant state is stale). Nothing is
    /// sent.
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<crate::connector::TenantState, crate::connector::DeployError>> {
        self.marked.invalidate(&cx.tenant.label.tenant);
        Box::pin(async move {
            self.open(cx)
                .await
                .map(|()| crate::connector::TenantState::none())
        })
    }

    /// One rule, from the compiled `createCustomRule` params alone (the
    /// [`DeployRequest`]'s body, bare or as `params`): created, updated (a
    /// [`Operation::Disable`] is an update of a body compiled under the
    /// DISABLEMENT), or deleted, which takes no body. A body that also
    /// says `"actions_unsupported": true` raises
    /// [`ACTIONS_UNSUPPORTED`], as `opentide deploy` does for a block whose
    /// actions the tenant cannot take. What was done is the outcome's event
    /// (`bitdefender_rule_created`, with its `rule_id`;
    /// `bitdefender_rule_deleted`); a create retried is an unraised warning.
    ///
    /// A rule Bitdefender refuses fails with its own code
    /// ([`REQUEST_FAILED`], [`NAME_CONFLICT`], ...) and its `detail`, or the
    /// request's recreate refusal; [`DeployError::partial`] keeps the
    /// warnings raised before the failure. A refused key, no Incidents API
    /// or no answer fail the tenant ([`TENANT_UNAUTHORIZED`],
    /// [`INCIDENTS_API_UNAVAILABLE`], [`TENANT_UNREACHABLE`]).
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.deploy_with(
            cx,
            request,
            self.paced.as_deref().unwrap_or_else(|| pacer()),
        )
    }

    /// A pull request's staging copy, deleted once its ownership is checked
    /// (deployment-state "The ownership check"):
    /// [`Bitdefender::retire_staged_with`] on the process's pacer.
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        self.retire_staged_with(
            cx,
            request,
            self.paced.as_deref().unwrap_or_else(|| pacer()),
        )
    }

    fn retires_staged(&self) -> bool {
        true
    }
}

impl Bitdefender {
    /// [`Deployer::retire_staged`] paced by *pacer*, on its clock.
    ///
    /// An id that is not a GravityZone rule id (24 lower-case hex digits) is
    /// [`Retired::Left`], with nothing sent. The copy is read from the run's
    /// listing of the tenant (`getCustomRulesList`, read once a run, from
    /// [`Deployer::begin`] on, and kept, as adoption reads it): one the
    /// listing does not hold is [`Retired::Gone`]; one whose `tags` do not
    /// hold the marker `opentide:<uuid>`, compared exactly, is
    /// [`Retired::Left`]. Then `deleteCustomRule`, paced as a deploy's
    /// delete; `-32002` counts as done ([`Retired::Gone`]). A `displaced`
    /// copy ([`StagedDelete::displaced`]) is deleted without the listing. A
    /// copy deleted or gone leaves the run's listing, so a later adoption in
    /// the run never finds it.
    ///
    /// # Errors
    ///
    /// A listing that fails ([`RULE_LOOKUP_FAILED`]) or a delete the console
    /// refuses ([`REQUEST_FAILED`]) is the rule's failure: nothing is
    /// deleted on a failed listing. A refused key or no answer stops the
    /// tenant, as in a deploy.
    pub fn retire_staged_with<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a StagedDelete,
        pacer: &'a Pacer,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let failed = |code: &'static str, message: String| {
                DeployError::rule(
                    DeployFailure::new(code, message)
                        .with_field("platform", PLATFORM)
                        .with_field("tenant", tenant),
                )
            };
            // Exactly the id passed: the caller's ownership check compared
            // this string, so a padded or upper-case id is not trimmed or
            // lower-cased into one it did not check (a shard's id, say).
            let id = request.id();
            if !is_rule_id(id) {
                return Ok(Retired::Left(format!(
                    "{:?} is not a GravityZone rule id (24 lower-case hex digits)",
                    request.id()
                )));
            }
            let client = Client::new(cx, pacer);
            if request.marker_required() {
                let listing = match marked_listing(&self.marked, &client, None).await {
                    Ok(Ok(listing)) => listing,
                    Ok(Err(reason)) => {
                        return Err(failed(
                            RULE_LOOKUP_FAILED,
                            format!(
                                "the GravityZone rules of tenant {tenant:?} could not be listed \
                                 ({reason}); rule {id} is left for the next run"
                            ),
                        ));
                    }
                    Err(error) => return Err(tenant_failure(tenant_error(error, tenant))),
                };
                let Some(held) = listing.iter().find(|rule| rule.id == id) else {
                    return Ok(Retired::Gone);
                };
                if !held.uuids.iter().any(|uuid| uuid == request.uuid()) {
                    return Ok(Retired::Left(format!(
                        "GravityZone rule {id} does not carry the marker {MARKER_TAG_PREFIX}{}",
                        request.uuid()
                    )));
                }
            }
            let permit = match request.permit(&format!("GravityZone rule {id}"), tenant) {
                Ok(permit) => permit,
                Err(left) => return Ok(left),
            };
            let retired = match client.delete(permit).await {
                Ok(_) => Retired::Deleted,
                Err(CallError::Api(error)) if error.code == Some(NOT_FOUND) => Retired::Gone,
                Err(CallError::Api(error)) => {
                    return Err(failed(REQUEST_FAILED, error.to_string()));
                }
                Err(error) => return Err(tenant_failure(tenant_error(error, tenant))),
            };
            if matches!(retired, Retired::Gone) {
                self.marked.doubt(tenant, id);
            } else {
                self.marked.forget(tenant, id);
            }
            Ok(retired)
        })
    }

    /// [`Deployer::deploy`] paced by *pacer*, on its clock.
    ///
    /// A request that adopts ([`DeployRequest::adopt`], #4228) looks the rule
    /// up by its opentide marker first, over one listing of the tenant per
    /// run ([`crate::deploy::adopt::deploy`]): the one rule found is updated
    /// (or disabled, or deleted) and its id recorded ([`RULE_ADOPTED`]);
    /// several fail [`RULE_DUPLICATED`]; a listing that fails fails
    /// [`RULE_LOOKUP_FAILED`], and one the key is refused for stops the
    /// tenant. Nothing is written in either case. Any deploy also adopts the
    /// rule that carries the marker where a create is refused for its name,
    /// or where the recorded rule is gone.
    ///
    /// # Errors
    ///
    /// As [`Deployer::deploy`].
    pub fn deploy_with<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
        pacer: &'a Pacer,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let located = |failure: DeployFailure| {
                failure
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant)
            };
            let compiled = if request.operation == Operation::Delete && request.body.is_empty() {
                Some(GravityZoneRule {
                    uuid: String::new(),
                    kind: RuleKind::Detection,
                    name: String::new(),
                    description: String::new(),
                    tags: Vec::new(),
                    settings: Object::new(),
                    targets: None,
                    company_id: None,
                })
            } else {
                compiled_from_create(&request.body)
            };
            let compiled = compiled.ok_or_else(|| {
                DeployError::from(ConnectorError::refused(
                    PLATFORM,
                    tenant,
                    // Found before any request: no answer.
                    None,
                    "the request body is not createCustomRule params",
                    None,
                ))
            })?;
            let refusal = request
                .recreate_refusal
                .as_ref()
                .filter(|refusal| !refusal.message.is_empty());
            let client = Client::new(cx, pacer);
            // An adoption names the rule by its UUID; any other request by
            // its recorded id, the UUID being the one the compiled rule's
            // marker tag carries (the create params hold no other).
            let uuid = if request.adopt {
                request.rule_id.clone()
            } else if let Some(uuid) = &request.uuid {
                uuid.clone()
            } else {
                compiled
                    .tags
                    .iter()
                    .find_map(|tag| tag.trim().strip_prefix(MARKER_TAG_PREFIX))
                    .unwrap_or_default()
                    .to_owned()
            };
            // A recorded rule's marker that is not a UUID names no rule, but the
            // listing still says whether the recorded id is gone.
            let lookup =
                (marker::is_uuid(&uuid) || !request.adopt && request.uuid.is_some()).then(|| {
                    Lookup {
                        marked: &self.marked,
                        tenant,
                        uuid: &uuid,
                        kind: compiled.kind,
                        named: &request.rule_id,
                        bound: &request.bound_elsewhere,
                        seam: request.adopt || request.uuid.is_some(),
                    }
                });
            let find = |gone: Option<String>| {
                let (lookup, client) = (&lookup, &client);
                async move {
                    let Some(lookup) = lookup else {
                        return Err(DeployError::rule(located(unmarked(request))));
                    };
                    let read = lookup.listing(client, gone.as_deref()).await;
                    read.map_err(|error| tenant_failure(tenant_error(error, tenant)))?
                        .map_err(|message| unread(message, located))
                }
            };
            // A create after the recorded rule answered gone (row 3b) is the
            // rule created again: `bitdefender_rule_recreated`.
            let lost = AtomicBool::new(false);
            let apply = |target: Target| {
                let addressed = target.id().map(str::to_owned);
                let sent = self.apply(
                    &client,
                    request,
                    target,
                    compiled.clone(),
                    refusal,
                    lookup.as_ref(),
                    located,
                );
                let (lost, lookup) = (&lost, lookup.as_ref());
                async move {
                    let sent = sent.await;
                    noted(
                        &sent,
                        request,
                        addressed.as_deref(),
                        (&self.marked, tenant),
                        lookup,
                    );
                    after_lost(sent, addressed.is_none(), lost)
                }
            };
            crate::deploy::adopt::deploy(&CODES, (tenant, request), find, apply).await
        })
    }

    /// *request* sent to *target* (the rule found by its marker, or a create):
    /// the outcome [`Deployer::deploy`] reports.
    #[expect(
        clippy::too_many_arguments,
        reason = "the parts of one request, split where adoption decides its target"
    )]
    async fn apply(
        &self,
        client: &Client<'_>,
        request: &DeployRequest,
        target: Target,
        compiled: GravityZoneRule,
        refusal: Option<&DeployFailure>,
        lookup: Option<&Lookup<'_>>,
        located: impl Fn(DeployFailure) -> DeployFailure,
    ) -> Result<Sent, DeployError> {
        let addressed = target.id().unwrap_or(&request.rule_id).to_owned();
        let rule = RuleDeploy {
            action: match target {
                Target::Create => Action::Create,
                Target::Delete(permit) => Action::Delete(permit),
                Target::Existing(id) => Action::Update(id),
            },
            compiled,
            disable: request.operation == Operation::Disable,
            actions_unsupported: serde_json::from_slice::<Json>(&request.body)
                .is_ok_and(|body| body.get("actions_unsupported") == Some(&Json::Bool(true))),
            recreate_refusal: refusal.map(|refusal| refusal.message.clone()),
        };
        // Row 3b is the seam's only where the request names the rule's UUID
        // (`opentide deploy` does): a recorded rule that is gone is then left
        // to it, whatever the tag; without one, it is created again here.
        let unlisted = Listings::default();
        let seam = Lookup {
            marked: &unlisted,
            tenant: client.tenant(),
            uuid: "",
            kind: rule.compiled.kind,
            named: &request.rule_id,
            bound: &[],
            seam: true,
        };
        let named = request.adopt || request.uuid.is_some();
        let lookup = if named {
            Some(lookup.unwrap_or(&seam))
        } else {
            lookup
        };
        let (outcome, sent) = deploy_on(client, &rule, lookup).await;
        let warnings: Vec<DeployWarning> = outcome
            .warnings
            .iter()
            .map(|warning| {
                let said = DeployWarning::new(warning.event, warning.detail.clone());
                if warning.raised {
                    said
                } else {
                    said.unraised()
                }
            })
            .collect();
        if let Err(error) = sent {
            let failed = tenant_failure(error);
            // The tenant failed on the rule a create refused for its name
            // adopted: the id found is kept, as the seam keeps it (#4323).
            // The warnings before it (a create sent again) are kept either way.
            let done = DeployOutcome::new(None, request.operation).with_warnings(warnings);
            return Err(match &outcome.adopted {
                Some(id) => failed.with_partial(crate::deploy::adopt::adopted(&CODES, id, done)),
                None if done.warnings.is_empty() => failed,
                None => failed.with_partial(done),
            });
        }
        if outcome.missing {
            // Nothing written: the seam looks the rule up, then adopts, creates
            // or reports the rule gone with this outcome. A disable's binding
            // is forgotten with `bitdefender_rule_missing` (the spec's Errors
            // row); with nothing found the seam then fails it
            // `external_id_missing`.
            let gone = if rule.disable {
                DeployOutcome::with_id_change(IdChange::Forget, &addressed, request.operation)
                    .with_warnings(
                    warnings
                        .into_iter()
                        .chain([DeployWarning::new(
                            RULE_MISSING,
                            "the recorded rule no longer exists on the tenant; its id is removed",
                        )])
                        .collect(),
                )
            } else {
                DeployOutcome::new(None, request.operation).with_warnings(warnings)
            };
            return Ok(Sent::Gone(gone));
        }
        let was_gone = outcome.gone;
        reported(
            request, &addressed, outcome, warnings, refusal, lookup, located,
        )
        .map(|done| {
            if was_gone {
                Sent::Gone(done)
            } else {
                Sent::Done(done)
            }
        })
    }
}

/// *outcome*, the deploy of *request* to the rule *addressed*, as the
/// outcome or the rule's failure [`Deployer::deploy`] reports.
fn reported(
    request: &DeployRequest,
    addressed: &str,
    outcome: RuleOutcome,
    warnings: Vec<DeployWarning>,
    refusal: Option<&DeployFailure>,
    lookup: Option<&Lookup<'_>>,
    located: impl Fn(DeployFailure) -> DeployFailure,
) -> Result<DeployOutcome, DeployError> {
    {
        let mut done =
            DeployOutcome::with_id_change(outcome.state.clone(), addressed, request.operation)
                .with_warnings(warnings);
        done.events = match &outcome.state {
            // A rule adopted rather than created: its event is the
            // adoption's, below.
            IdChange::Record(_) if outcome.adopted.is_some() => Vec::new(),
            IdChange::Record(id) => {
                vec![DeployEvent::new(RULE_CREATED).with_field("rule_id", id.as_str())]
            }
            // A delete of a rule GravityZone does not have deleted
            // nothing: the sender skips it ([`RULE_GONE`]).
            IdChange::Forget if outcome.gone => {
                vec![DeployEvent::new(RULE_GONE).with_field("rule_id", addressed)]
            }
            IdChange::Forget => vec![DeployEvent::new(RULE_DELETED)],
            IdChange::Keep => Vec::new(),
        };
        if let Some(id) = &outcome.adopted {
            done = crate::deploy::adopt::adopted(&CODES, id, done);
        }
        let failed = match outcome.failure {
            None => return Ok(done),
            Some(Failure::Refused(message)) => match refusal {
                Some(refusal) if refusal.message == message => located(refusal.clone()),
                _ => located(DeployFailure::new("tenant_refused", message)),
            },
            Some(Failure::Duplicated(ids)) => located(
                DeployFailure::new(
                    RULE_DUPLICATED,
                    format!(
                        "{} GravityZone rules on this tenant carry the opentide marker of \
                             rule {}: {}. Nothing was written. Delete all but one of them, or \
                             all of them, and deploy again.",
                        ids.len(),
                        lookup.map_or("", |lookup| lookup.uuid),
                        ids.join(", ")
                    ),
                )
                .with_field("ids", ids.join(",")),
            ),
            Some(Failure::Request {
                code,
                error,
                detail,
            }) => {
                let failure = located(DeployFailure::new(code, error));
                match detail {
                    Some(detail) => failure.with_field("detail", detail),
                    None => failure,
                }
            }
        };
        // A failure leaves no id to record, only the warnings before it: but
        // a rule adopted before it failed keeps its id and its event (#4323).
        if outcome.adopted.is_none() {
            done.remote_id = None;
            done.events.clear();
        }
        Err(DeployError::rule(failed).with_partial(done))
    }
}

/// The event a created rule's id is logged with.
pub const RULE_CREATED: &str = "bitdefender_rule_created";

/// The event a deleted rule is logged with.
pub const RULE_DELETED: &str = "bitdefender_rule_deleted";

/// A tenant's failure from [`deploy_rule`], with its own code when the call
/// that raised it names one ([`TENANT_UNAUTHORIZED`],
/// [`INCIDENTS_API_UNAVAILABLE`], [`TENANT_UNREACHABLE`]): each of its rules
/// would fail the same way.
fn tenant_failure(error: CodedError) -> DeployError {
    error.into_tenant_failure()
}

/// The members of a `getCustomRulesList` item's `settings` that GravityZone
/// writes itself and the deploy never sends: `enableAutomaticActions`, a
/// boolean it derives from `automaticActions` (getCustomRulesList's
/// `settings` table). [`unchanged`] skips these and no other member.
const SETTINGS_WRITTEN_BY_GRAVITYZONE: [&str; 1] = ["enableAutomaticActions"];

/// Whether the `updateCustomRule` the deploy would send, `sent`, would leave
/// the tenant's rule, `held`, as it is: the rule's drift verdict
/// (specifications `specs/drift.md`, RFC 0024).
///
/// `held` is one item of `getCustomRulesList`'s `result.items`; `sent` is
/// [`opentide_compile::bitdefender::update_params`]'s params. Nothing is
/// read from the tenant by the deploy: this only compares two values.
///
/// # What `updateCustomRule` does
///
/// It sets the members it is sent and keeps the stored value of every
/// optional member it is not sent: "GravityZone keeps the stored value of
/// any optional parameter it is not sent" (bitdefender-1.0, Deploy, the
/// `updateCustomRule` requirement). It is not a full replace. So:
///
/// - a sent member must equal the held one;
/// - a member the block can set (`description`, `tags`, `targets`, and any
///   `settings` key) that the body omits stays on the tenant, so the held
///   value must be empty (absent, `null`, `""`, `[]` or `{}`), else a value
///   removed from the repository would stay and drift would hide it (drift
///   1.3, "in sync = the tenant holds what the repository defines");
/// - a member the block can never set (`id`, `owner`, `companyId`,
///   `subtype`: RFC 0016, "Custom rule methods", takes no `subtype` on an
///   update) stays as it is and does not count.
///
/// The public `updateCustomRule` page says neither whether an omitted
/// optional parameter is kept, nor whether `settings` is merged into the
/// stored settings or replaces them. The first is taken from the platform
/// spec above. A held setting the write does not carry is accepted only
/// when empty, which is right whether the write merges or replaces; the
/// exception is the members GravityZone writes itself
/// (`SETTINGS_WRITTEN_BY_GRAVITYZONE`).
///
/// # Member names and forms
///
/// The list item's members are `id`, `name`, `owner`, `description`,
/// `companyId`, `tags`, `type`, `subtype`, `settings` and `targets`
/// (getCustomRulesList, the public GravityZone API reference, "Custom
/// rules"; RFC 0016, "Custom rule methods", lists the methods and their
/// parameters, and does not list the item). A value is compared as it is,
/// deeply, with no normalisation: `tags` in order, numbers by kind. Where
/// the read form can differ from the write form the values differ and the
/// answer is `false`, never `true`. Known cases:
///
/// - `targets`: written as `endpointTags` or `companiesIds` (or `{}` for the
///   whole company), read as `endpointTags`, `companies` (`{name, _id}`) or
///   `companyId`. Only `endpointTags` is the same in both forms, so a rule
///   on companies or on the whole company is always a change.
/// - `settings.automaticActions` entries: the reference table says
///   `includeParent` and `includeChildren`, its own example `includeParentProcess`
///   and `includeChildrenProcesses`.
/// - `tags`, text: GravityZone may normalise or reorder what was sent.
///
/// `ruleId` is the write's address, not a member, and is not compared.
/// Anything that is not an object, on either side, is a change.
#[must_use]
pub fn unchanged(held: &Json, sent: &Json) -> bool {
    let (Json::Object(held), Json::Object(sent)) = (held, sent) else {
        return false;
    };
    let carried = sent.iter().all(|(key, value)| match key.as_str() {
        "ruleId" => true,
        "settings" => match (held.get("settings"), value) {
            (Some(Json::Object(held)), Json::Object(sent)) => {
                sent.iter()
                    .all(|(name, value)| held.get(name) == Some(value))
                    && held.iter().all(|(name, value)| {
                        sent.contains_key(name)
                            || SETTINGS_WRITTEN_BY_GRAVITYZONE.contains(&name.as_str())
                            || is_empty(value)
                    })
            }
            _ => false,
        },
        _ => held.get(key) == Some(value),
    });
    // What the block can set and the body omits stays on the tenant.
    carried
        && OPTIONAL_MEMBERS
            .iter()
            .all(|key| sent.contains_key(*key) || held.get(*key).is_none_or(is_empty))
}

/// The optional top-level members a block can set (`updateCustomRule`'s
/// `description`, `tags` and `targets`): one the body omits stays on the
/// tenant, so [`unchanged`] wants it empty there.
const OPTIONAL_MEMBERS: [&str; 3] = ["description", "tags", "targets"];

/// Nothing: `null`, `""`, `[]` or `{}`.
fn is_empty(value: &Json) -> bool {
    match value {
        Json::Null => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(fields) => fields.is_empty(),
        _ => false,
    }
}

/// A compiled rule read back from `createCustomRule` params (a
/// [`DeployRequest`]'s body), bare or as the `params` of a JSON-RPC request
/// or of `{"params": ..., "actions_unsupported": true}`; `None` when the
/// body is not such params.
pub fn compiled_from_create(body: &[u8]) -> Option<GravityZoneRule> {
    let body: Json = serde_json::from_slice(body).ok()?;
    let params = body.get("params").unwrap_or(&body);
    let kind = kind_of(params)?;
    let text = |key: &str| params.get(key).and_then(Json::as_str).map(str::to_owned);
    Some(GravityZoneRule {
        uuid: String::new(),
        kind,
        name: text("name")?,
        description: text("description").unwrap_or_default(),
        tags: match params.get("tags") {
            Some(Json::Array(tags)) => tags
                .iter()
                .filter_map(|tag| tag.as_str().map(str::to_owned))
                .collect(),
            _ => Vec::new(),
        },
        settings: params.get("settings")?.as_object()?.clone(),
        targets: params.get("targets").cloned(),
        company_id: text("companyId"),
    })
}

/// The kind a `subtype` member names, in `createCustomRule` params or a
/// `getCustomRulesList` item: 0 is a Basic rule, 1 a YARA rule, and any other
/// value, or none, no kind.
fn kind_of(rule: &Json) -> Option<RuleKind> {
    match rule.get("subtype")? {
        Json::Int(0) => Some(RuleKind::Detection),
        Json::Int(1) => Some(RuleKind::Yara),
        _ => None,
    }
}

/// The method drift reads with: one page of the company's custom rules.
pub const LIST: &str = "getCustomRulesList";

/// Rules a listing page is asked for (the method's maximum: RFC 0016,
/// "Custom rule methods").
pub const LIST_PAGE_SIZE: u64 = 100;

/// Pages a listing is read for, at most: a company holds at most 50 YARA
/// rules and a few thousand Basic ones, so more pages than this is an answer
/// that does not end, not a tenant ([`list_page`]'s `pagesCount` is
/// unverified).
pub const LIST_PAGE_LIMIT: u64 = 500;

/// `getCustomRulesList`'s params for *page*: `type: 1` (without it the list
/// is the exclusions, which are not opentide's), `perPage` the maximum.
pub fn list_params(page: u64) -> Json {
    let mut params = Object::new();
    params.insert(
        "type".into(),
        Json::Int(opentide_compile::bitdefender::RULE_TYPE),
    );
    params.insert(
        "page".into(),
        Json::Int(i64::try_from(page).unwrap_or(i64::MAX)),
    );
    params.insert(
        "perPage".into(),
        Json::Int(i64::try_from(LIST_PAGE_SIZE).unwrap_or(i64::MAX)),
    );
    Json::Object(params)
}

/// The rules and the page count of one `getCustomRulesList` `result`: its
/// `items` (every one an object) and `pagesCount`. A result of another shape
/// is unreadable, never an empty page: an empty list would make every rule
/// missing.
pub fn list_page(result: &Json) -> Result<(Vec<Json>, u64), AuditError> {
    let unreadable = || AuditError::new(AuditFailure::Unreadable);
    let items = result
        .get("items")
        .and_then(Json::as_array)
        .ok_or_else(unreadable)?;
    if items.iter().any(|item| !matches!(item, Json::Object(_))) {
        return Err(unreadable());
    }
    let pages = match result.get("pagesCount") {
        Some(Json::Int(pages)) => u64::try_from(*pages).map_err(|_| unreadable())?,
        _ => return Err(unreadable()),
    };
    Ok((items.clone(), pages))
}

/// What a failed call of the listing is to drift, by its class alone (never
/// the vendor's text): a refused key and an on-premises console without the
/// Incidents API stop the tenant; no answer is the connector's class; a
/// JSON-RPC error is the read's refusal, an answer that is no envelope is
/// unreadable.
fn audit_error(error: &CallError) -> AuditError {
    match error {
        CallError::Api(api) => match (api.code, api.status) {
            (Some(NOT_FOUND), _) => AuditError::new(AuditFailure::Route),
            // An error status (a gateway's page, a rate limit) is classed by
            // its status, whatever the body said.
            (_, Some(status)) if !(200..300).contains(&status) => AuditError::answered(status),
            (Some(_), _) => AuditError::new(AuditFailure::Refused),
            (None, Some(status)) => AuditError::with_status(AuditFailure::Unreadable, status),
            (None, None) => AuditError::new(AuditFailure::Unreadable),
        },
        CallError::NoAnswer(error) | CallError::Unsent(error) => AuditError::of(error),
        CallError::Tenant(coded) => match coded.code {
            Some(TENANT_UNAUTHORIZED) => AuditError {
                code: None,
                class: AuditFailure::Authentication,
                status: coded
                    .error
                    .status()
                    .filter(|status| matches!(status, 401 | 403)),
            },
            Some(INCIDENTS_API_UNAVAILABLE) => AuditError::new(AuditFailure::Route),
            _ => AuditError::of(&coded.error),
        },
    }
}

/// Every detection rule of the tenant's company, or why the listing is not
/// complete. It is complete only when every page up to `pagesCount` answered
/// and, where a page reports a `total`, the pages hold that many rules (a
/// `total` that is not a count is unreadable): a failure on any page is the
/// whole listing's, so a rule is never missing from a listing that stopped
/// or came back short.
pub async fn list_rules(client: &Client<'_>) -> Result<Vec<Json>, AuditError> {
    list_rules_calls(client).await.map_err(|error| match error {
        ListError::Call(error) => audit_error(&error),
        ListError::Read(error) => error,
    })
}

/// Why a listing is not complete: a call that failed, as it failed (a
/// deploy stops the tenant on what stops its other calls), or an answer
/// that could not be read.
enum ListError {
    Call(CallError),
    Read(AuditError),
}

/// [`list_rules`], its failed call kept as it is.
async fn list_rules_calls(client: &Client<'_>) -> Result<Vec<Json>, ListError> {
    let mut rules = Vec::new();
    let mut census = crate::paging::Census::new();
    let mut page = 1;
    loop {
        let result = client
            .call(LIST, &list_params(page))
            .await
            .map_err(ListError::Call)?;
        let (items, pages) = list_page(&result).map_err(ListError::Read)?;
        for rule in &items {
            let id = rule.get("id").and_then(Json::as_str);
            census = census.item(id.map(|id| id.trim().to_owned())).0;
        }
        // Repeated ones too: two items for one id are drift's to refuse
        // ([`held_rule`]).
        rules.extend(items);
        // A page with no `total` leaves completeness to `pagesCount`
        // (bitdefender-1.0 leaves the envelope unverified); one whose total
        // is not a count cannot be read.
        let Some(listed) = listed_total(&result) else {
            return Err(ListError::Read(AuditError::new(AuditFailure::Unreadable)));
        };
        census = census.total(listed);
        if page >= pages {
            // A listing that ends short of the total the console reports is
            // not complete: a rule missing from it must never read as no rule.
            return if census.whole() {
                Ok(rules)
            } else {
                Err(ListError::Read(AuditError::new(AuditFailure::Unreadable)))
            };
        }
        if page >= LIST_PAGE_LIMIT {
            return Err(ListError::Read(AuditError::new(AuditFailure::Unreadable)));
        }
        page += 1;
    }
}

/// The `total` a `getCustomRulesList` result reports: `Some(0)`, no bound,
/// when it names none; `None` when it names one that is not a count (a
/// negative number, a string, a fraction).
fn listed_total(result: &Json) -> Option<u64> {
    match result.get("total") {
        None => Some(0),
        Some(Json::Int(total)) => u64::try_from(*total).ok(),
        Some(Json::UInt(total)) => Some(*total),
        Some(_) => None,
    }
}

/// [`list_marked`] with each rule's kind, its failed call kept as it is.
async fn list_marked_calls(client: &Client<'_>) -> Result<Vec<Listed>, ListError> {
    listed_of(&list_rules_calls(client).await?).map_err(ListError::Read)
}

/// What a tag starts with when it is opentide's marker: `opentide:`.
const MARKER_TAG_PREFIX: &str = "opentide:";

/// The UUIDs of the marker tags in *tags* (a rule's `tags` members), as held,
/// in order. A tag is a marker only when, trimmed, it is exactly `opentide:`
/// and a whole UUID: no other case of the prefix, and a UUID in upper case
/// is returned as held (so it is not the lower-case one deploy writes). The
/// bare `opentide` tag, a longer or cut UUID, another word before the prefix
/// and a tag that is no text are not markers.
#[must_use]
pub fn tag_uuids(tags: &[Json]) -> Vec<String> {
    tags.iter()
        .filter_map(Json::as_str)
        .filter_map(|tag| tag.trim().strip_prefix(MARKER_TAG_PREFIX))
        .filter(|uuid| marker::is_uuid(uuid))
        .map(str::to_owned)
        .collect()
}

/// Each item of a listing with its `id`, trimmed and lower-cased, and the UUIDs of its marker
/// tags ([`tag_uuids`]). An item that is not an object, has no textual,
/// non-blank `id`, or has no `tags` array is unreadable and fails the whole
/// listing: a rule that cannot be read must never read as no rule.
pub fn marked_of(rules: &[Json]) -> Result<Vec<Marked>, AuditError> {
    Ok(listed_of(rules)?
        .into_iter()
        .map(|rule| Marked {
            id: rule.id,
            uuids: rule.uuids,
        })
        .collect())
}

/// [`marked_of`], with each rule's kind: a `subtype` that is absent or names
/// no kind is `None`, never an unreadable listing ([`Lookup::other_kind`]).
fn listed_of(rules: &[Json]) -> Result<Vec<Listed>, AuditError> {
    let unreadable = || AuditError::new(AuditFailure::Unreadable);
    rules
        .iter()
        .map(|rule| {
            let id = rule
                .get("id")
                .and_then(Json::as_str)
                .map(str::trim)
                .filter(|id| !id.is_empty())
                .ok_or_else(unreadable)?;
            let tags = rule
                .get("tags")
                .and_then(Json::as_array)
                .ok_or_else(unreadable)?;
            Ok(Listed {
                // Lower case, as a stored id is (bitdefender-1.0): matching
                // a recorded id, and forgetting one, never misses on case.
                id: id.to_ascii_lowercase(),
                uuids: tag_uuids(tags),
                kind: kind_of(rule),
            })
        })
        .collect()
}

/// The rules of the tenant's company with the UUIDs their `opentide:<uuid>`
/// tags carry: what deploy looks a rule up by when it has no recorded id.
/// The listing is [`list_rules`]'s, so a failed page fails it whole, and an
/// item that cannot be read fails it ([`marked_of`]).
pub async fn list_marked(client: &Client<'_>) -> Result<Vec<Marked>, AuditError> {
    marked_of(&list_rules(client).await?)
}

/// The item of *listing* whose `id` is *rule_id*: `Ok(Some(rule))`, `Ok(None)`
/// when no item is (the listing is complete: [`list_rules`]). An item with no
/// textual `id`, or two items for one id, is unreadable: the listing cannot
/// say the rule is absent.
pub fn held_rule(listing: &[Json], rule_id: &str) -> Result<Option<Json>, AuditError> {
    let unreadable = || AuditError::new(AuditFailure::Unreadable);
    let mut found: Option<&Json> = None;
    for item in listing {
        let id = item
            .get("id")
            .and_then(Json::as_str)
            .ok_or_else(unreadable)?;
        if id.eq_ignore_ascii_case(rule_id) && found.replace(item).is_some() {
            return Err(unreadable());
        }
    }
    Ok(found.cloned())
}

/// The `updateCustomRule` params a deploy would send for *request*, in the
/// form [`unchanged`] takes: an update's body as it is, a create's through
/// the deploy's own `compiled_from_create` and `update_params`. The body is a
/// JSON-RPC request (`params`) or the params alone. `None` for a body that is
/// neither, and for a rule expected disabled whose settings do not say
/// `status: 0`: the comparison is then changed, never a pass.
pub fn sent_by_update(request: &AuditRequest, held: &Json) -> Option<Json> {
    let body = crate::drift::resolve_placeholders(&request.body, held);
    let params = body.get("params").unwrap_or(&body);
    let sent = if params.get("subtype").is_some() {
        let bytes = serde_json::to_vec(params).ok()?;
        update_params(&compiled_from_create(&bytes)?, &request.rule_id)
    } else if params.get("ruleId").is_some() && params.get("settings").is_some() {
        params.clone()
    } else {
        return None;
    };
    if request.disabled
        && sent
            .get("settings")
            .and_then(|settings| settings.get("status"))
            != Some(&Json::Int(0))
    {
        return None;
    }
    Some(sent)
}

/// The fields of *held* that [`unchanged`] rejects against *sent*, each where
/// it is: a sent member that differs is [`Kind::Changed`] (or
/// [`Kind::Missing`]), a member the body omits and the tenant holds, which an
/// update keeps, is [`Kind::Added`].
pub fn differences(held: &Json, sent: &Json) -> Vec<Difference> {
    let (Json::Object(held), Json::Object(sent)) = (held, sent) else {
        return Vec::new();
    };
    let profile = Profile::default();
    let mut found = Vec::new();
    let mut walk = |at: &[Segment], expected: Option<&Json>, held: Option<&Json>| {
        let kind = match (expected, held) {
            (Some(expected), Some(held)) if expected == held => return,
            (Some(_), Some(_)) => Kind::Changed,
            (Some(_), None) => Kind::Missing,
            (None, Some(held)) if is_empty(held) => return,
            (None, Some(_)) => Kind::Added,
            (None, None) => return,
        };
        found.push(Difference {
            path: path::join(at),
            kind,
            expected: expected.map(|value| shown(&profile, at, value)),
            observed: held.map(|value| shown(&profile, at, value)),
        });
    };
    let key = |name: &str| vec![Segment::Key(name.to_owned())];
    for name in sent
        .keys()
        .filter(|name| !matches!(name.as_str(), "ruleId" | "settings"))
    {
        walk(&key(name), sent.get(name), held.get(name));
    }
    for name in OPTIONAL_MEMBERS
        .iter()
        .filter(|name| !sent.contains_key(**name))
    {
        walk(&key(name), None, held.get(*name));
    }
    match (sent.get("settings"), held.get("settings")) {
        (Some(Json::Object(wanted)), Some(Json::Object(there))) => {
            for (name, value) in wanted {
                let mut at = key("settings");
                at.push(Segment::Key(name.clone()));
                walk(&at, Some(value), there.get(name));
            }
            for (name, value) in there {
                if wanted.contains_key(name)
                    || SETTINGS_WRITTEN_BY_GRAVITYZONE.contains(&name.as_str())
                {
                    continue;
                }
                let mut at = key("settings");
                at.push(Segment::Key(name.clone()));
                walk(&at, None, Some(value));
            }
        }
        (sent, held) => walk(&key("settings"), sent, held),
    }
    found
}

/// The verdict on the rule the complete listing holds (*held*, `None` when
/// it has none): [`unchanged`] decides, on the update a deploy would send
/// ([`sent_by_update`]); [`differences`] lists the fields. A rule that is gone
/// is `missing`, except under a DISABLEMENT: GravityZone's disable creates
/// nothing for a rule it does not find (bitdefender-1.0, deploy decisions), so
/// a rule expected disabled is in sync held disabled or absent.
pub fn audit_held(request: &AuditRequest, held: Option<&Json>) -> Audit {
    if request.disabled && request.expect == crate::connector::Expect::Present && held.is_none() {
        return Audit::of(
            crate::connector::Expect::Absent,
            None,
            |_| false,
            |_| Vec::new(),
        );
    }
    Audit::of(
        request.expect,
        held,
        |held| !sent_by_update(request, held).is_some_and(|sent| unchanged(held, &sent)),
        |held| sent_by_update(request, held).map_or_else(Vec::new, |sent| differences(held, &sent)),
    )
}

impl crate::connector::Auditor for Bitdefender {
    /// Forgets every listing: a run never answers with an older run's.
    fn begin_run(&self) {
        self.listings
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
    }

    /// The company's detection rules, listed once per tenant for the run
    /// (`getCustomRulesList`, `type: 1`, paged; kept in `DriftListings`)
    /// and scanned for the rule's id; the verdict of [`unchanged`]. A listing
    /// that did not complete is its error for every rule, never `missing`.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        Box::pin(async move {
            cx.tenant.secret("url")?;
            cx.tenant.secret("api_key")?;
            let slot = self.slot(&cx.tenant.label.tenant);
            let mut slot = slot.lock().await;
            let listing = match &*slot {
                Some(kept) => kept.clone(),
                None => {
                    let client = Client::new(cx, pacer());
                    let listed = list_rules(&client).await.map(std::sync::Arc::new);
                    *slot = Some(listed.clone());
                    listed
                }
            };
            drop(slot);
            let rules = listing?;
            let held = held_rule(&rules, &request.rule_id)?;
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

impl Platform for Bitdefender {
    /// Deploy looks a rule up by its opentide marker (#4228), as the
    /// registry row says.
    fn adopts_by_marker(&self) -> bool {
        true
    }
    fn id(&self) -> &'static str {
        PLATFORM
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn auditor(&self) -> Option<&dyn crate::connector::Auditor> {
        Some(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::connector::{AuditState, Expect};

    fn parsed(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    fn audit_request(body: &str, expect: Expect, disabled: bool) -> AuditRequest {
        AuditRequest {
            uuid: None,
            rule_id: "r1".into(),
            expect,
            disabled,
            body: parsed(body),
            compiled: None,
        }
    }

    const UPDATE_PARAMS: &str = r#"{"ruleId":"r1","type":1,"name":"n","description":"d","tags":[],
        "settings":{"status":1},"targets":{}}"#;

    #[test]
    fn the_update_the_read_is_compared_with_is_the_deploys_and_never_guessed() {
        let held = Json::Null;
        let sent = |body: &str, disabled| {
            sent_by_update(&audit_request(body, Expect::Present, disabled), &held)
        };
        // An update, bare or as the JSON-RPC request, is its params.
        let bare = sent(UPDATE_PARAMS, false).unwrap();
        let wrapped =
            format!(r#"{{"jsonrpc":"2.0","method":"updateCustomRule","params":{UPDATE_PARAMS}}}"#);
        assert_eq!(sent(&wrapped, false), Some(bare.clone()));
        // A create's params become the update the deploy would send.
        let create = r#"{"type":1,"subtype":0,"name":"n","description":"d","tags":[],
            "settings":{"status":1},"returnRuleId":true}"#;
        let made = sent(create, false).unwrap();
        assert_eq!(made.get("ruleId"), Some(&"r1".into()));
        assert_eq!(made.get("targets"), Some(&parsed("{}")));
        assert_eq!(made.get("returnRuleId"), None);
        // Anything else is no expectation.
        for body in [
            "null",
            "[]",
            "\"x\"",
            r#"{"params":{"name":"n"}}"#,
            // An update needs its `ruleId` and its `settings`, both.
            r#"{"ruleId":"r1","name":"n"}"#,
            r#"{"settings":{"status":1},"name":"n"}"#,
        ] {
            assert_eq!(sent(body, false), None, "{body}");
        }
        // Expected disabled, the settings must say status 0.
        assert_eq!(sent(UPDATE_PARAMS, true), None);
        let off = UPDATE_PARAMS.replace(r#""status":1"#, r#""status":0"#);
        assert!(sent(&off, true).is_some());
    }

    #[test]
    fn an_uninterpretable_expectation_is_drifted_never_in_sync() {
        let held = parsed(
            r#"{"id":"r1","owner":"o","companyId":"c","subtype":0,"type":1,"name":"n",
            "description":"d","tags":[],"settings":{"status":1,"enableAutomaticActions":true},
            "targets":{}}"#,
        );
        let present = audit_request(UPDATE_PARAMS, Expect::Present, false);
        assert_eq!(audit_held(&present, Some(&held)).state, AuditState::InSync);
        let broken = audit_request("null", Expect::Present, false);
        let audited = audit_held(&broken, Some(&held));
        assert_eq!(audited.state, AuditState::Drifted);
        assert!(audited.differences.is_empty());
        // Absent: missing, except under a disablement; expected gone and
        // absent is in sync, expected gone and held is lingering.
        assert_eq!(audit_held(&present, None).state, AuditState::Missing);
        let disabled = audit_request(UPDATE_PARAMS, Expect::Present, true);
        assert_eq!(audit_held(&disabled, None).state, AuditState::InSync);
        let gone = audit_request("null", Expect::Absent, false);
        assert_eq!(audit_held(&gone, None).state, AuditState::InSync);
        assert_eq!(audit_held(&gone, Some(&held)).state, AuditState::Lingering);
    }

    #[test]
    fn the_list_is_asked_for_detection_rules_by_page() {
        let params = list_params(3);
        assert_eq!(params.get("type"), Some(&Json::Int(1)));
        assert_eq!(params.get("page"), Some(&Json::Int(3)));
        assert_eq!(params.get("perPage"), Some(&Json::Int(100)));
    }

    const MARK: &str = "00000000-0000-4000-8003-000000000051";

    fn tags_of(text: &str) -> Vec<String> {
        tag_uuids(parsed(text).as_array().unwrap())
    }

    #[test]
    fn a_marker_tag_is_exactly_the_prefix_and_a_whole_uuid_as_held() {
        assert_eq!(
            tags_of(&format!(r#"["opentide:{MARK}"]"#)),
            vec![MARK.to_owned()]
        );
        // An upper-case UUID is returned as held, not lower-cased.
        assert_eq!(
            tags_of(r#"["opentide:ABCDEF01-2345-6789-ABCD-EF0123456789"]"#),
            vec!["ABCDEF01-2345-6789-ABCD-EF0123456789".to_owned()]
        );
    }

    #[test]
    fn a_marker_tag_is_read_trimmed_with_its_case_kept() {
        assert_eq!(
            tags_of(&format!(
                r#"[" opentide:{MARK} ", "opentide:{MARK}\n", "\topentide:{MARK}"]"#
            )),
            vec![MARK.to_owned(); 3]
        );
        assert_eq!(
            tags_of(r#"["  opentide:ABCDEF01-2345-6789-ABCD-EF0123456789  "]"#),
            vec!["ABCDEF01-2345-6789-ABCD-EF0123456789".to_owned()]
        );
    }

    #[test]
    fn every_marker_tag_is_read_in_order_among_other_tags() {
        let other = "00000000-0000-4000-8003-000000000052";
        let tags = format!(r#"["team", "opentide:{other}", "opentide", "opentide:{MARK}"]"#);
        assert_eq!(tags_of(&tags), vec![other.to_owned(), MARK.to_owned()]);
    }

    #[test]
    fn what_is_not_exactly_a_marker_tag_reads_nothing() {
        for tags in [
            r#"["opentide"]"#.to_owned(),
            r#"["opentide:"]"#.to_owned(),
            format!(r#"["opentide:{MARK}x"]"#),
            format!(r#"["opentide:{}"]"#, MARK.trim_end_matches('1')),
            format!(r#"["xopentide:{MARK}"]"#),
            format!(r#"["opentide {MARK}"]"#),
            format!(r#"["opentide: {MARK}"]"#),
            format!(r#"["opentide-{MARK}"]"#),
            format!(r#"["OpenTide:{MARK}"]"#),
            format!(r#"["opentide:{MARK} x"]"#),
            format!(r#"["opentide: {MARK}"]"#),
            format!(r#"[7, null, {{"opentide":"{MARK}"}}, ["opentide:{MARK}"]]"#),
            "[]".to_owned(),
            format!("[\"opentidé:{MARK}\"]"),
            "[\"é\"]".to_owned(),
        ] {
            assert!(tags_of(&tags).is_empty(), "{tags}");
        }
    }

    fn marked(id: &str, uuids: &[&str]) -> Marked {
        Marked {
            id: id.to_owned(),
            uuids: uuids.iter().map(|uuid| (*uuid).to_owned()).collect(),
        }
    }

    fn marked_from(text: &str) -> Result<Vec<Marked>, AuditError> {
        marked_of(parsed(text).as_array().unwrap())
    }

    /// The run forgets a rule by the id it was sent to, which a caller may
    /// have written in upper case.
    #[test]
    fn a_listed_rule_is_told_by_its_id_in_any_case() {
        let rule = &listed_of(&[parsed(r#"{"id": "AB12", "tags": []}"#)]).unwrap()[0];
        assert!(rule.is("ab12"));
        assert!(rule.is("AB12"));
        assert!(!rule.is("ab1"));
        assert!(!rule.is("ab13"));
    }

    #[test]
    fn a_listed_rule_is_its_trimmed_text_id_and_its_marker_uuids() {
        let listing = marked_from(&format!(
            r#"[
            {{"id": " aaaaaaaaaaaaaaaaaaaaaaaa ", "tags": ["opentide:{MARK}"]}},
            {{"id": "bbbbbbbbbbbbbbbbbbbbbbbb", "tags": []}},
            {{"id": "cccccccccccccccccccccccc", "tags": ["x", 3]}}
        ]"#
        ))
        .unwrap();
        assert_eq!(
            listing,
            vec![
                marked("aaaaaaaaaaaaaaaaaaaaaaaa", &[MARK]),
                marked("bbbbbbbbbbbbbbbbbbbbbbbb", &[]),
                marked("cccccccccccccccccccccccc", &[]),
            ]
        );
        assert_eq!(marked_of(&[]).unwrap(), Vec::<Marked>::new());
    }

    /// The kind is the item's `subtype`; one that is absent or names no kind
    /// is no kind, and the item is still read.
    #[test]
    fn a_listed_rule_has_the_kind_its_subtype_names() {
        for (subtype, kind) in [
            (r#", "subtype": 0"#, Some(RuleKind::Detection)),
            (r#", "subtype": 1"#, Some(RuleKind::Yara)),
            (r#", "subtype": 2"#, None),
            (r#", "subtype": "1""#, None),
            (r#", "subtype": null"#, None),
            ("", None),
        ] {
            let item = parsed(&format!(r#"{{"id": " AB ", "tags": []{subtype}}}"#));
            assert_eq!(
                listed_of(&[item]),
                Ok(vec![Listed {
                    id: "ab".to_owned(),
                    uuids: Vec::new(),
                    kind,
                }]),
                "{subtype}"
            );
        }
    }

    #[test]
    fn an_item_that_cannot_be_read_fails_the_listing_never_reads_as_no_rule() {
        let good = r#"{"id": "aaaaaaaaaaaaaaaaaaaaaaaa", "tags": []}"#;
        for bad in [
            r#""text""#,
            "7",
            "null",
            "[]",
            r#"{"tags": []}"#,
            r#"{"id": null, "tags": []}"#,
            r#"{"id": 12, "tags": []}"#,
            r#"{"id": "", "tags": []}"#,
            r#"{"id": "   ", "tags": []}"#,
            r#"{"id": ["aaaaaaaaaaaaaaaaaaaaaaaa"], "tags": []}"#,
            r#"{"id": "aaaaaaaaaaaaaaaaaaaaaaaa"}"#,
            r#"{"id": "aaaaaaaaaaaaaaaaaaaaaaaa", "tags": null}"#,
            r#"{"id": "aaaaaaaaaaaaaaaaaaaaaaaa", "tags": "opentide:x"}"#,
            r#"{"id": "aaaaaaaaaaaaaaaaaaaaaaaa", "tags": {}}"#,
        ] {
            // Bad as the first, the last and the only item.
            for text in [
                format!("[{bad}, {good}]"),
                format!("[{good}, {bad}]"),
                format!("[{bad}]"),
            ] {
                let error = marked_from(&text).unwrap_err();
                assert_eq!(error.class, AuditFailure::Unreadable, "{text}");
                assert_eq!(error.status, None, "{text}");
            }
        }
    }

    /// A key long enough to be masked where an answer echoes it.
    const KEY: &str = "key-0123456789abcdef";

    fn credentials() -> crate::answer::Credentials {
        let mut request = crate::transport::Request::new(
            crate::transport::Method::POST,
            "https://gravityzone.example/v1.0/jsonrpc/incidents"
                .parse()
                .unwrap(),
        );
        request
            .headers_mut()
            .insert("x-api-key", KEY.parse().unwrap());
        crate::answer::Credentials::of(&request)
    }

    /// What a call to `createCustomRule` made of an answer, as one line.
    fn read(status: u16, retry_after: Option<&str>, body: &str) -> String {
        match interpret(
            "t",
            CREATE,
            status,
            retry_after.map(str::to_owned),
            body.as_bytes(),
            &credentials(),
        ) {
            Ok(Attempt::Done(result)) => format!("done {}", result.to_compact()),
            Ok(Attempt::RateLimited(after)) => format!("rate limited {after:?}"),
            Err(CallError::Api(error)) => format!(
                "api {:?} {:?} {:?}",
                error.code, error.message, error.details
            ),
            Err(CallError::Tenant(error)) => {
                format!("tenant {:?} {}", error.code, error.error.text())
            }
            Err(other) => panic!("{other:?}"),
        }
    }

    #[test]
    fn the_result_is_whatever_the_member_holds() {
        for (body, expected) in [
            (r#"{"result":null}"#, "done null"),
            (
                r#"{"result":"6372b7a4e5f9c2d1a0b3c4d5"}"#,
                r#"done "6372b7a4e5f9c2d1a0b3c4d5""#,
            ),
            (
                r#"{"result":{"b":1,"a":[1.50,2]},"id":"x"}"#,
                r#"done {"b":1,"a":[1.5,2]}"#,
            ),
            (r#"{"error":null,"result":5}"#, "done 5"),
            (r#"{"error":"boom","result":true}"#, "done true"),
            (r#"{"error":[1],"result":[]}"#, "done []"),
            (r#"{"error":7,"result":0}"#, "done 0"),
        ] {
            assert_eq!(read(200, None, body), expected, "{body}");
        }
    }

    #[test]
    fn an_answer_with_no_result_or_no_json_is_a_failure_of_the_call() {
        let no_result = r#"api None "the answer has no result" None"#;
        for body in [
            "{}",
            "[]",
            "[{\"result\":1}]",
            "null",
            "7",
            r#""x""#,
            r#"{"error":null}"#,
            r#"{"error":"x"}"#,
        ] {
            assert_eq!(read(200, None, body), no_result, "{body}");
        }
        assert_eq!(
            read(500, None, r#"{"error":"x"}"#),
            r#"api None "HTTP 500" None"#
        );
        assert_eq!(
            read(302, None, r#"{"result":1}"#),
            r#"api None "HTTP 302" None"#
        );
        for body in ["<html>", "", r#"{"result":1} x"#] {
            assert_eq!(
                read(200, None, body),
                r#"api None "HTTP 200: the answer is not JSON" None"#,
                "{body}"
            );
        }
    }

    #[test]
    fn an_error_member_is_a_failure_whatever_the_status_and_a_result() {
        let error = |status, body| read(status, None, body);
        assert_eq!(
            error(
                200,
                r#"{"error":{"code":-32602,"message":"Invalid params","data":{"details":"bad name"}},"result":1}"#
            ),
            r#"api Some(-32602) "Invalid params" Some("bad name")"#
        );
        assert_eq!(
            error(
                500,
                r#"{"error":{"code":-32602,"message":"Invalid params"}}"#
            ),
            r#"api Some(-32602) "Invalid params" None"#
        );
        // A code that is no integer is no code; a message that is not text is its JSON; an
        // empty or a missing message is empty.
        for (body, expected) in [
            (
                r#"{"error":{"code":"x","message":"m"}}"#,
                r#"api None "m" None"#,
            ),
            (
                r#"{"error":{"code":-32602.0,"message":"m"}}"#,
                r#"api None "m" None"#,
            ),
            (
                r#"{"error":{"code":null,"message":"m"}}"#,
                r#"api None "m" None"#,
            ),
            (
                r#"{"error":{"code":18446744073709551615,"message":"m"}}"#,
                r#"api None "m" None"#,
            ),
            (r#"{"error":{"code":5}}"#, r#"api Some(5) "" None"#),
            (
                r#"{"error":{"code":5,"message":null}}"#,
                r#"api Some(5) "" None"#,
            ),
            (
                r#"{"error":{"code":5,"message":""}}"#,
                r#"api Some(5) "" None"#,
            ),
            (
                r#"{"error":{"code":5,"message":[]}}"#,
                r#"api Some(5) "" None"#,
            ),
            (
                r#"{"error":{"code":5,"message":7}}"#,
                r#"api Some(5) "7" None"#,
            ),
            (
                r#"{"error":{"code":5,"message":["a",1]}}"#,
                r#"api Some(5) "[\"a\",1]" None"#,
            ),
            (r#"{"error":{}}"#, r#"api None "" None"#),
        ] {
            assert_eq!(error(200, body), expected, "{body}");
        }
    }

    #[test]
    fn the_details_of_an_error_are_its_data_details_or_its_data() {
        let details = |data: &str| {
            read(
                200,
                None,
                &format!(r#"{{"error":{{"code":5,"message":"m","data":{data}}}}}"#),
            )
        };
        for (data, expected) in [
            (r#"{"details":"taken"}"#, r#"api Some(5) "m" Some("taken")"#),
            (
                r#"{"details":["a",1]}"#,
                r#"api Some(5) "m" Some("[\"a\",1]")"#,
            ),
            (r#"{"details":7}"#, r#"api Some(5) "m" Some("7")"#),
            (r#"{"details":""}"#, r#"api Some(5) "m" Some("")"#),
            (r#"{"details":null}"#, r#"api Some(5) "m" None"#),
            (r#"{"other":1}"#, r#"api Some(5) "m" None"#),
            (r#""as text""#, r#"api Some(5) "m" Some("as text")"#),
            ("7", r#"api Some(5) "m" None"#),
            ("[1]", r#"api Some(5) "m" None"#),
            ("null", r#"api Some(5) "m" None"#),
        ] {
            assert_eq!(details(data), expected, "{data}");
        }
    }

    #[test]
    fn the_status_and_the_code_that_refuse_the_tenant_or_wait() {
        for status in [401, 403] {
            let refused = read(status, None, "<html>");
            assert!(
                refused.starts_with(r#"tenant Some("bitdefender_tenant_unauthorized")"#),
                "{refused}"
            );
            assert!(
                refused.ends_with(&format!("tenant t refused the API key: HTTP {status}")),
                "{refused}"
            );
        }
        assert_eq!(
            read(429, Some("17"), "<html>"),
            r#"rate limited Some("17")"#
        );
        assert_eq!(read(429, None, ""), "rate limited None");
        assert_eq!(
            read(
                200,
                Some("3"),
                r#"{"error":{"code":-32003,"message":"slow down"}}"#
            ),
            r#"rate limited Some("3")"#
        );
        let unauthorized = read(200, None, r#"{"error":{"code":-32001,"message":"no"}}"#);
        assert!(
            unauthorized.ends_with("tenant t refused the API key: no"),
            "{unauthorized}"
        );
        let missing = read(200, None, r#"{"error":{"code":-32601}}"#);
        assert!(
            missing.contains("bitdefender_incidents_api_unavailable"),
            "{missing}"
        );
        assert!(
            missing.contains("tenant t has no createCustomRule"),
            "{missing}"
        );
    }

    #[test]
    fn the_key_is_masked_in_an_error_and_in_nothing_else() {
        let body = format!(
            r#"{{"error":{{"code":5,"message":"bad {KEY}","data":{{"details":"echo {KEY}"}}}}}}"#
        );
        assert_eq!(
            read(200, None, &body),
            r#"api Some(5) "bad ***" Some("echo ***")"#
        );
        let unauthorized = format!(r#"{{"error":{{"code":-32001,"message":"key {KEY}"}}}}"#);
        assert!(read(200, None, &unauthorized).ends_with("refused the API key: key ***"));
        let result = format!(r#"{{"result":"{KEY}"}}"#);
        assert_eq!(read(200, None, &result), format!(r#"done "{KEY}""#));
    }

    #[test]
    fn a_name_conflict_is_read_from_the_details() {
        for details in [
            "A rule with this name already exists",
            "Duplicate rule name",
            "name is not unique",
            "The name is taken",
            "name already in use",
        ] {
            assert!(is_name_conflict(Some(details)), "{details}");
        }
        for details in ["Invalid params", "the name is too long", "already exists"] {
            assert!(!is_name_conflict(Some(details)), "{details}");
        }
        assert!(!is_name_conflict(None));
    }

    #[test]
    fn a_kind_change_is_read_from_the_error() {
        let mut error = ApiError::new(UPDATE, Some(-32602), "Invalid params");
        error.details = Some("The rule subtype cannot be changed".to_owned());
        assert!(error.type_mismatch());
        error.details = Some("type mismatch".to_owned());
        assert!(error.type_mismatch());
        error.details = Some("bad name".to_owned());
        assert!(!error.type_mismatch());
        error.method = CREATE.to_owned();
        error.details = Some("The rule subtype cannot be changed".to_owned());
        assert!(!error.type_mismatch());
    }

    #[test]
    fn api_errors_display_the_method_code_and_details() {
        let mut error = ApiError::new(CREATE, Some(-32602), "Invalid params");
        assert_eq!(
            error.to_string(),
            "createCustomRule: error -32602: Invalid params"
        );
        error.details = Some("A rule with this name already exists".to_owned());
        assert_eq!(
            error.to_string(),
            "createCustomRule: error -32602: Invalid params (A rule with this name already exists)"
        );
        assert!(error.name_conflict());
        assert_eq!(
            ApiError::new(UPDATE, None, "HTTP 500").to_string(),
            "updateCustomRule: HTTP 500"
        );
    }

    #[test]
    fn the_returned_rule_id_is_24_hex() {
        let id = "6372b7a3897aaa77ee021642";
        assert_eq!(returned_rule_id(&Json::Str(id.into())).as_deref(), Some(id));
        assert_eq!(
            returned_rule_id(&Json::Str(format!(" {} ", id.to_uppercase()))).as_deref(),
            Some(id)
        );
        let mut object = Object::new();
        object.insert("ruleId".into(), id.into());
        assert_eq!(returned_rule_id(&Json::Object(object)).as_deref(), Some(id));
        assert_eq!(returned_rule_id(&Json::Bool(true)), None);
        assert_eq!(returned_rule_id(&Json::Str("6372b7".into())), None);
    }

    #[test]
    fn the_pacer_never_holds_the_key() {
        assert_eq!(pace_key("secret"), pace_key("secret"));
        assert_ne!(pace_key("secret"), pace_key("other"));
        let pacer = Pacer::new(PACED_CALLS, PACE_WINDOW);
        let _ = pacer.reserve(pace_key("secret"));
        assert!(!format!("{pacer:?}").contains("secret"));
    }

    #[test]
    fn details_are_the_data_details_or_the_data() {
        let mut data = Object::new();
        data.insert("details".into(), "taken".into());
        assert_eq!(details(Some(&Json::Object(data))).as_deref(), Some("taken"));
        assert_eq!(
            details(Some(&Json::Str("text".into()))).as_deref(),
            Some("text")
        );
        assert_eq!(details(Some(&Json::Int(3))), None);
        assert_eq!(details(None), None);
    }

    fn parse(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    /// What `update_params` sends, and a list item that holds it.
    fn base_sent() -> Json {
        parse(
            r#"{"ruleId": "6372b7a3897aaa77ee021642", "type": 1, "name": "n",
                "description": "d", "tags": ["a", "b"],
                "settings": {"status": 1, "severity": 3, "target": "process",
                    "criteriaList": [{"field": "Process.Name", "relation": "is", "value": "x.exe"}],
                    "filters": [],
                    "automaticActions": [{"type": 1, "enabled": false}]},
                "targets": {"endpointTags": [{"tagId": "5b680f6fb1a43d860a7b23c8",
                    "companyId": "61827b8036492c2fc0718722"}]}}"#,
        )
    }

    fn base_held() -> Json {
        parse(
            r#"{"id": "6372b7a3897aaa77ee021642", "owner": "someone", "companyId": "c",
                "subtype": 0, "type": 1, "name": "n", "description": "d", "tags": ["a", "b"],
                "settings": {"enableAutomaticActions": true, "status": 1, "severity": 3,
                    "target": "process",
                    "criteriaList": [{"field": "Process.Name", "relation": "is", "value": "x.exe"}],
                    "filters": [],
                    "automaticActions": [{"type": 1, "enabled": false}]},
                "targets": {"endpointTags": [{"tagId": "5b680f6fb1a43d860a7b23c8",
                    "companyId": "61827b8036492c2fc0718722"}]}}"#,
        )
    }

    /// `base` with `path` (one or two keys) set to `value`, or removed.
    fn with(base: &Json, path: &[&str], value: Option<Json>) -> Json {
        let mut out = base.clone();
        let Json::Object(top) = &mut out else {
            panic!()
        };
        match path {
            [key] => match value {
                Some(value) => drop(top.insert((*key).to_owned(), value)),
                None => drop(top.shift_remove(*key)),
            },
            [outer, key] => {
                let Some(Json::Object(inner)) = top.get_mut(*outer) else {
                    panic!()
                };
                match value {
                    Some(value) => drop(inner.insert((*key).to_owned(), value)),
                    None => drop(inner.shift_remove(*key)),
                }
            }
            _ => panic!(),
        }
        out
    }

    #[test]
    fn a_rule_that_holds_what_is_sent_is_unchanged() {
        assert!(unchanged(&base_held(), &base_sent()));
    }

    #[test]
    fn a_member_the_write_does_not_carry_is_kept_and_does_not_count() {
        for key in ["id", "owner", "companyId", "subtype"] {
            assert!(
                unchanged(
                    &with(&base_held(), &[key], Some(Json::Int(9))),
                    &base_sent()
                ),
                "{key}"
            );
            assert!(
                unchanged(&with(&base_held(), &[key], None), &base_sent()),
                "{key}"
            );
        }
        // The address is not a member, whatever the item's id says.
        let other = with(&base_sent(), &["ruleId"], Some("0".into()));
        assert!(unchanged(&base_held(), &other));
    }

    #[test]
    fn every_sent_member_flipped_or_removed_is_a_change() {
        let flipped = [
            ("type", Json::Int(2)),
            ("name", "other".into()),
            ("description", "other".into()),
            ("tags", parse(r#"["a"]"#)),
            ("settings", parse(r#"{}"#)),
            ("targets", parse(r#"{}"#)),
        ];
        for (key, value) in flipped {
            assert!(
                !unchanged(&with(&base_held(), &[key], Some(value)), &base_sent()),
                "{key} flipped"
            );
            assert!(
                !unchanged(&with(&base_held(), &[key], None), &base_sent()),
                "{key} removed"
            );
        }
    }

    #[test]
    fn tags_are_compared_in_order() {
        let reordered = with(&base_held(), &["tags"], Some(parse(r#"["b", "a"]"#)));
        assert!(!unchanged(&reordered, &base_sent()));
    }

    #[test]
    fn every_sent_setting_flipped_or_removed_is_a_change() {
        let flipped = [
            ("status", Json::Int(0)),
            ("severity", Json::Int(1)),
            ("target", "file".into()),
            ("criteriaList", parse(r#"[]"#)),
            (
                "filters",
                parse(r#"[{"field": "detection", "value": "x"}]"#),
            ),
            (
                "automaticActions",
                parse(r#"[{"type": 1, "enabled": true}]"#),
            ),
        ];
        for (key, value) in flipped {
            let path = ["settings", key];
            assert!(
                !unchanged(&with(&base_held(), &path, Some(value)), &base_sent()),
                "{key} flipped"
            );
            assert!(
                !unchanged(&with(&base_held(), &path, None), &base_sent()),
                "{key} removed"
            );
        }
    }

    #[test]
    fn a_setting_the_write_does_not_carry_is_a_change_unless_gravityzone_writes_it() {
        let extra = with(
            &base_held(),
            &["settings", "yaraQuery"],
            Some("rule a {}".into()),
        );
        assert!(!unchanged(&extra, &base_sent()));
        // The ignored member: any value, or none.
        for value in [Some(Json::Bool(false)), Some(Json::Bool(true)), None] {
            let held = with(&base_held(), &["settings", "enableAutomaticActions"], value);
            assert!(unchanged(&held, &base_sent()));
        }
        // Only that one: a sent member of the same name is compared.
        let sent = with(
            &base_sent(),
            &["settings", "enableAutomaticActions"],
            Some(Json::Bool(false)),
        );
        assert!(!unchanged(&base_held(), &sent));
    }

    #[test]
    fn a_different_read_form_is_a_change() {
        let held = with(
            &base_held(),
            &["settings", "automaticActions"],
            Some(parse(
                r#"[{"type": 1, "enabled": false}, {"type": 6, "enabled": true,
                "settings": {"includeParentProcess": true, "includeChildrenProcesses": false}}]"#,
            )),
        );
        let sent = with(
            &base_sent(),
            &["settings", "automaticActions"],
            Some(parse(
                r#"[{"type": 1, "enabled": false}, {"type": 6, "enabled": true,
                "settings": {"includeParent": true, "includeChildren": false}}]"#,
            )),
        );
        assert!(!unchanged(&held, &sent));
        // A float for an integer is not the same value.
        assert!(!unchanged(
            &with(&base_held(), &["type"], Some(Json::Float(1.0))),
            &base_sent()
        ));
        // A company target read as `companies` is not what `companiesIds` wrote.
        let written = with(
            &base_sent(),
            &["targets"],
            Some(parse(r#"{"companiesIds": ["c"]}"#)),
        );
        let read = with(
            &base_held(),
            &["targets"],
            Some(parse(r#"{"companies": [{"name": "n", "_id": "c"}]}"#)),
        );
        assert!(!unchanged(&read, &written));
        // The whole company: written `{}`, read `companyId`.
        let whole = with(&base_sent(), &["targets"], Some(parse(r#"{}"#)));
        let read = with(
            &base_held(),
            &["targets"],
            Some(parse(r#"{"companyId": "c"}"#)),
        );
        assert!(!unchanged(&read, &whole));
    }

    #[test]
    fn a_member_sent_but_not_an_object_where_one_is_needed_is_a_change() {
        let held = with(&base_held(), &["settings"], Some("x".into()));
        assert!(!unchanged(&held, &base_sent()));
        let sent = with(&base_sent(), &["settings"], Some("x".into()));
        assert!(!unchanged(&base_held(), &sent));
    }

    #[test]
    fn something_that_is_not_an_object_is_a_change() {
        for other in [
            Json::Null,
            Json::Bool(true),
            Json::Int(1),
            "x".into(),
            parse("[]"),
        ] {
            assert!(!unchanged(&other, &base_sent()), "held {other:?}");
            assert!(!unchanged(&base_held(), &other), "sent {other:?}");
            assert!(!unchanged(&other, &other), "both {other:?}");
        }
    }

    #[test]
    fn an_optional_member_the_body_omits_must_be_empty_on_the_tenant() {
        let non_empty = [
            ("description", Json::from("kept")),
            ("tags", parse(r#"["kept"]"#)),
            ("targets", parse(r#"{"companyId": "c"}"#)),
        ];
        for (key, value) in non_empty {
            let omitted = with(&base_sent(), &[key], None);
            assert!(
                !unchanged(&with(&base_held(), &[key], Some(value)), &omitted),
                "{key}"
            );
            for empty in [Json::Null, "".into(), parse("[]"), parse("{}")] {
                assert!(
                    unchanged(&with(&base_held(), &[key], Some(empty)), &omitted),
                    "{key}"
                );
            }
            assert!(
                unchanged(&with(&base_held(), &[key], None), &omitted),
                "{key} absent"
            );
        }
    }

    #[test]
    fn the_members_a_block_never_sets_stay_ignored() {
        let bare = parse(r#"{"ruleId": "6372b7a3897aaa77ee021642"}"#);
        let held = parse(r#"{"id": "x", "owner": "o", "companyId": "c", "subtype": 1}"#);
        assert!(unchanged(&held, &bare));
        assert!(unchanged(&parse("{}"), &parse("{}")));
        assert!(!unchanged(&base_held(), &bare));
    }

    /// A refusal that is the request's recreate refusal is the refusal as it
    /// was given (its code, status and fields); one that says anything else
    /// is the tenant's.
    #[test]
    fn only_the_refusal_itself_is_reported_as_the_refusal() {
        let refusal = DeployFailure::new("deployment_state_unpersisted", "state is read-only")
            .with_status(409)
            .with_field("shard", "r.json");
        let located = |failure: DeployFailure| failure.with_field("tenant", "lab");
        let failed = |message: &str| {
            reported(
                &DeployRequest::new("r1", Operation::Update, Vec::new()),
                "r1",
                RuleOutcome {
                    state: IdChange::Keep,
                    warnings: Vec::new(),
                    failure: Some(Failure::Refused(message.to_owned())),
                    gone: false,
                    adopted: None,
                    missing: false,
                },
                Vec::new(),
                Some(&refusal),
                None,
                located,
            )
            .unwrap_err()
            .failure
        };
        assert_eq!(failed("state is read-only"), located(refusal.clone()));
        assert_eq!(
            failed("another reason"),
            located(DeployFailure::new("tenant_refused", "another reason"))
        );
    }
}
