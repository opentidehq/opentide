//! Sysdig Secure (UC-4.2, #832): custom Falco rules through the runtime API
//! (`/api/secure/rules`) and the runtime policies that name them
//! (`/api/v2/policies`), the endpoints Sysdig's own Terraform provider uses.
//!
//! Every request carries a bearer token and has 30 s ([`http_defaults`]); a
//! 401 or 403 refuses the whole tenant. A deploy works rule by rule: it
//! creates a rule and adds it to the policies the block or the tenant names;
//! updates it with the version the tenant holds, renaming it in those
//! policies; disables it (out of the policies) or deletes it; creates again
//! a recorded rule the tenant lost, or forgets one that was to be disabled.
//! The rule id Sysdig gives is what deployment state records ([`IdChange`]).
//! Sysdig has no live validation and no query runner (`supported: false`).
//!
//! Writes follow RFC 0028's write safety (#3450), what the tenant was seen
//! to do on 10 December 2026:
//!
//! - Sysdig applies a policy `PUT` that names a stale `version` (a lost
//!   update), so each policy is read by id just before its `PUT` and read
//!   back after; a join or leave the read-back lacks, or a `409`, is tried
//!   once more, then fails with [`POLICY_WRITE_CONFLICT`].
//! - Sysdig answers `200` to a rule `PUT` that names a stale `version` and
//!   drops it, so the answer must carry a higher `version` and what was sent,
//!   or the rule fails with [`RULE_WRITE_DROPPED`] (a `409` too).
//! - A `429` was not executed, so it is sent again whatever its method, after
//!   `Retry-After`, else `X-RateLimit-Reset`, else 5 s, up to three times,
//!   then [`RATE_LIMITED`]. No other answer is sent again.
//! - The policies are listed at most once per tenant run ([`PolicyIndex`],
//!   the run's [`TenantState`]); every later read is by id.
//!
//! Sysdig's Terraform provider (`draios/terraform-provider-sysdig`) also
//! retries `429` on every method; it does not read `X-RateLimit-Reset`.
//!
//! The body is `opentide-compile`'s (`sysdig::compile_body`): the Falco rule
//! with its block's macros and lists expanded into the condition, as Falco's
//! loader expands them.

use std::sync::{Arc, OnceLock};
use std::time::Duration;

use crate::segment::seg;
use opentide_compile::Json;
use opentide_compile::json::Object;
use serde::Deserialize;
use serde::de::IgnoredAny;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, DeployScope,
    DeployWarning, Deployer, Operation, Platform, Prober, TenantContext, TenantState,
};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::pace::{Clock, SystemClock};
use crate::reply::{Lenient, Member, Obj};
use crate::retry::{Ended, RetryPolicy, Step};

/// The platform's identifier.
pub const PLATFORM: &str = "sysdig";

/// Custom Falco rules.
const RULES: &str = "/api/secure/rules";
/// Runtime policies.
const POLICIES: &str = "/api/v2/policies";

/// The connect timeout and the read timeout of each request to the tenant;
/// with retries, a whole request can take longer.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

/// Resends of a request the tenant refused for its rate limit.
pub const MAX_RATE_LIMITED: u32 = 3;

/// The wait before resending a rate-limited request that names none: Sysdig's
/// `429` says to retry in 5 seconds.
pub const DEFAULT_RATE_LIMIT_WAIT: Duration = Duration::from_secs(5);

/// An `X-RateLimit-Reset` at least this large is a Unix time in seconds (the
/// tenant sends one), not a number of seconds to wait.
const EPOCH_RESET: u64 = 1_000_000_000;

/// How a Sysdig tenant is reached: 30 s, and a request is sent again by the
/// transport only when it never left (no connection was made): every request
/// is marked not idempotent (`Client::fetch`), so no answer is retried there.
/// A `429` is waited out by the client itself, whatever the method.
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        timeout: REQUEST_TIMEOUT,
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// A request that failed for this rule only; a refused
/// token or a tenant that cannot be reached is a [`ConnectorError`] and
/// stops the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApiError {
    /// The failure's code: [`REQUEST_FAILED`], [`RATE_LIMITED`],
    /// [`POLICY_WRITE_CONFLICT`] or [`RULE_WRITE_DROPPED`].
    pub code: &'static str,
    /// The answer's status, when there was one.
    pub status: Option<u16>,
    /// What failed, and the tenant's reason.
    pub message: String,
}

impl ApiError {
    /// A [`REQUEST_FAILED`] failure.
    fn request(status: Option<u16>, message: String) -> Self {
        Self {
            code: REQUEST_FAILED,
            status,
            message,
        }
    }
}

impl std::fmt::Display for ApiError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// What failed: the rule ([`Failure::Rule`]) or the tenant.
#[derive(Debug)]
enum Failure {
    /// This rule's request failed; the run goes on to the next rule.
    Rule(ApiError),
    /// The tenant refused the token or could not be reached.
    Tenant(ConnectorError),
}

impl From<ConnectorError> for Failure {
    fn from(error: ConnectorError) -> Self {
        Self::Tenant(error)
    }
}

impl From<ApiError> for Failure {
    fn from(error: ApiError) -> Self {
        Self::Rule(error)
    }
}

/// What Sysdig answers to a call it refuses: a `message`, an `error` or
/// `errors`, as the JSON each is.
#[derive(Default, Deserialize)]
struct Refusal {
    #[serde(default)]
    message: Member,
    #[serde(default)]
    error: Member,
    #[serde(default)]
    errors: Member,
}

/// Sysdig's error message from a body, else the raw text (`api_error`).
/// A message that is not a string is written as JSON.
fn api_error(answer: &Answer) -> String {
    if let Some(refusal) = answer.read::<Refusal>() {
        for member in [&refusal.message, &refusal.error, &refusal.errors] {
            match member.get().map(|value| answer.quoted(value)) {
                Some(Json::Str(text)) if !text.is_empty() => return text,
                Some(value) if value.is_filled() => return value.to_compact(),
                _ => {}
            }
        }
    }
    answer.text()
}

/// What a policies listing answers: a list of policies, or an object that
/// holds the list at `policies` or `data`.
#[derive(Deserialize)]
#[serde(untagged)]
enum Listing {
    /// A list.
    List(Vec<Lenient<Option<Obj<Object>>>>),
    /// An object.
    Wrapped(Obj<Wrapper>),
    /// Anything else: not a list of policies.
    Other(IgnoredAny),
}

/// A policies listing read from a body: it must be JSON as `Json` reads it
/// (so a lone surrogate, a number out of range or nesting past the depth is
/// not JSON, and the last of a repeated key wins), then the listing is read
/// from that value, re-encoded, as `read` does for an object.
fn listing_of(body: &[u8]) -> Option<Listing> {
    let json: Json = serde_json::from_slice(body).ok()?;
    serde_json::from_slice(&serde_json::to_vec(&json).ok()?).ok()
}

/// The members of a [`Listing`] object that may hold the list.
#[derive(Default, Deserialize)]
struct Wrapper {
    #[serde(default)]
    policies: Member<Items>,
    #[serde(default)]
    data: Member<Items>,
}

/// A member that holds the list of policies, or anything else.
#[derive(Deserialize)]
#[serde(untagged)]
enum Items {
    /// A list: the entries that are objects are policies.
    List(Vec<Lenient<Option<Obj<Object>>>>),
    /// Anything else, `null` included: not a list.
    Other(IgnoredAny),
}

impl Default for Items {
    fn default() -> Self {
        Self::Other(IgnoredAny)
    }
}

/// The policies a listing answers: the list itself, or the list at `policies`
/// (else `data`) of an object, whose entries that are no objects are left out.
fn policies_in(listing: Listing, action: &str) -> Result<Vec<Object>, ApiError> {
    let items = match listing {
        Listing::List(items) => Items::List(items),
        Listing::Wrapped(Obj(wrapper)) => match (wrapper.policies, wrapper.data) {
            (Member::Present(items), _) | (Member::Absent, Member::Present(items)) => items,
            (Member::Absent, Member::Absent) => Items::List(Vec::new()),
        },
        Listing::Other(_) => Items::Other(IgnoredAny),
    };
    match items {
        Items::List(items) => Ok(items
            .into_iter()
            .filter_map(|item| item.0)
            .map(|Obj(policy)| policy)
            .collect()),
        Items::Other(_) => Err(ApiError {
            code: REQUEST_FAILED,
            status: None,
            message: format!("{action}: the response is not a list of policies"),
        }),
    }
}

fn http_failure(action: &str, answer: &Answer) -> ApiError {
    ApiError::request(
        Some(answer.status),
        format!("{action}: HTTP {}: {}", answer.status, api_error(answer)),
    )
}

/// The wait a `429` asks before it is sent again, in nanoseconds:
/// `Retry-After` (seconds or an HTTP-date), else `X-RateLimit-Reset`
/// ([`reset_wait`]); `None` when neither reads, so the policy's 5 s is waited.
fn rate_limit_wait(
    retry_after: Option<&str>,
    reset: Option<&str>,
    now: jiff::Timestamp,
) -> Option<u128> {
    retry_after
        .and_then(|value| crate::retry::retry_after_nanos(value, now))
        .or_else(|| {
            reset
                .and_then(|value| reset_wait(value, now))
                .map(crate::deadline::nanos)
        })
}

/// The wait an `X-RateLimit-Reset` asks: a number of seconds, or, from
/// [`EPOCH_RESET`] up, the Unix time in seconds the window resets at (what the
/// tenant sends; zero when past). `None` when it is not a whole number.
fn reset_wait(value: &str, now: jiff::Timestamp) -> Option<Duration> {
    let seconds: u64 = value.trim().parse().ok()?;
    if seconds < EPOCH_RESET {
        return Some(Duration::from_secs(seconds));
    }
    let now = u64::try_from(now.as_second()).unwrap_or(0);
    Some(Duration::from_secs(seconds.saturating_sub(now)))
}

/// One answer and the rate-limit headers the client reads.
struct Reply {
    answer: Answer,
    /// `Retry-After`.
    retry_after: Option<String>,
    /// `X-RateLimit-Reset`.
    reset: Option<String>,
}

/// The tenant's policies, listed once for a tenant run (`GET
/// /api/v2/policies`), as the [`TenantState`] [`Deployer::begin`] gives
/// ([`tenant_state`]): each policy's `id`, `name` and `type`. Every read and
/// write after the listing is by id. A request without it lists once for its
/// own rule.
#[derive(Debug, Default)]
pub struct PolicyIndex {
    listed: OnceLock<Vec<Object>>,
}

/// A tenant run's state: its [`PolicyIndex`], empty until a rule needs it.
pub fn tenant_state() -> TenantState {
    TenantState::of(PolicyIndex::default())
}

/// What a listed policy is kept as: its `id`, `name` and `type`.
fn summary(policy: &Object) -> Object {
    let mut kept = Object::new();
    for key in ["id", "name", "type"] {
        if let Some(value) = policy.get(key) {
            kept.insert(key.into(), value.clone());
        }
    }
    kept
}

/// What a change does to a policy's rule names.
#[derive(Clone, Copy, Debug)]
enum Edit<'n> {
    /// Add the rule.
    Join(&'n str),
    /// Take the rule out.
    Leave(&'n str),
    /// Name the rule *new* where it is named *old*.
    Rename {
        /// The name the policy holds.
        old: &'n str,
        /// The name it is to hold.
        new: &'n str,
    },
}

impl Edit<'_> {
    /// *names* changed, or `None` when they already are as the edit wants.
    fn apply(self, names: &[Json]) -> Option<Vec<Json>> {
        let holds = |rule: &str| names.iter().any(|name| name.as_str() == Some(rule));
        match self {
            Edit::Join(rule) => {
                if holds(rule) {
                    return None;
                }
                let mut joined = names.to_vec();
                joined.push(rule.into());
                Some(joined)
            }
            Edit::Leave(rule) => holds(rule).then(|| {
                names
                    .iter()
                    .filter(|name| name.as_str() != Some(rule))
                    .cloned()
                    .collect()
            }),
            Edit::Rename { old, new } => holds(old).then(|| {
                let mut renamed: Vec<Json> = Vec::new();
                for name in names {
                    let name = if name.as_str() == Some(old) {
                        new.into()
                    } else {
                        name.clone()
                    };
                    if !renamed.contains(&name) {
                        renamed.push(name);
                    }
                }
                renamed
            }),
        }
    }

    /// The edit, for a message.
    fn describe(self) -> String {
        match self {
            Edit::Join(rule) => format!("adding rule '{rule}'"),
            Edit::Leave(rule) => format!("removing rule '{rule}'"),
            Edit::Rename { old, new } => format!("renaming rule '{old}' to '{new}'"),
        }
    }
}

/// How a policy `PUT` ended.
enum Put {
    /// The tenant took it (2xx).
    Taken,
    /// The tenant refused a stale `version` (`409`).
    Stale,
}

/// One tenant's client.
#[derive(Clone)]
pub struct Client<'a> {
    cx: TenantContext<'a>,
    clock: Arc<dyn Clock>,
    policies: &'a PolicyIndex,
}

impl std::fmt::Debug for Client<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Client")
            .field("tenant", &self.tenant())
            .field("policies", &self.policies)
            .finish_non_exhaustive()
    }
}

impl<'a> Client<'a> {
    /// The tenant's client, listing its policies into *policies* (at most
    /// once) and waiting on tokio's clock; its `url` and `api_token` are
    /// read when sent.
    pub fn new(cx: TenantContext<'a>, policies: &'a PolicyIndex) -> Self {
        Self {
            cx,
            clock: Arc::new(SystemClock::default()),
            policies,
        }
    }

    /// The client, waiting out rate limits on *clock* (a test's).
    #[must_use]
    pub fn with_clock(mut self, clock: Arc<dyn Clock>) -> Self {
        self.clock = clock;
        self
    }

    fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    /// Sends *method* to *path* with *body*, waiting out a `429` whatever the
    /// method ([`MAX_RATE_LIMITED`] resends, then [`RATE_LIMITED`]); a 401 or
    /// 403 refuses the tenant. *action* names the request in a failure.
    async fn send(
        &self,
        method: &crate::transport::Method,
        path: &str,
        body: Option<&[u8]>,
        action: &str,
    ) -> Result<Answer, Failure> {
        // The sends are `Resends::next`'s, proved: at most
        // `MAX_RATE_LIMITED + 1`, a resend only after a rate limit's refusal,
        // every wait at most `MAX_BACKOFF`.
        let mut sends =
            RetryPolicy::rate_limited(MAX_RATE_LIMITED, DEFAULT_RATE_LIMIT_WAIT).resends(false);
        let mut last = None;
        loop {
            match sends.next(last.take()) {
                Step::Send { .. } => {
                    let reply = self.fetch(method.clone(), path, body).await?;
                    if reply.answer.status != 429 {
                        return Ok(self.judged(reply.answer)?);
                    }
                    let wait = rate_limit_wait(
                        reply.retry_after.as_deref(),
                        reply.reset.as_deref(),
                        jiff::Timestamp::now(),
                    );
                    last = Some((Ended::RateLimited { retry_after: wait }, reply));
                }
                Step::Wait(wait) => {
                    self.clock
                        .sleep(crate::deadline::duration(wait), self.cx.cancel)
                        .await?;
                }
                Step::Stop(reply) => {
                    return Err(Failure::Rule(ApiError {
                        code: RATE_LIMITED,
                        status: Some(reply.answer.status),
                        message: format!(
                            "{action}: still rate limited after {} retries: {}",
                            sends.retried(),
                            api_error(&reply.answer)
                        ),
                    }));
                }
            }
        }
    }

    /// A 401 or 403 refuses the tenant; any other answer is the caller's.
    fn judged(&self, answer: Answer) -> Result<Answer, ConnectorError> {
        if matches!(answer.status, 401 | 403) {
            return Err(ConnectorError::Refused {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: format!(
                    "Tenant {} refused the API token: HTTP {}: {}",
                    self.tenant(),
                    answer.status,
                    api_error(&answer)
                ),
                detail: None,
            });
        }
        Ok(answer)
    }

    /// One request, sent once (the transport sends again only one that never
    /// left), with the answer's rate-limit headers.
    async fn fetch(
        &self,
        method: crate::transport::Method,
        path: &str,
        body: Option<&[u8]>,
    ) -> Result<Reply, ConnectorError> {
        let mut request = self.request(method, path, body)?;
        // A rule's `PUT` carries the `version` the tenant held, and a policy's
        // sends back the policy as it was read: a second copy after the tenant
        // applied the first names a stale version. A `429` is the client's
        // to wait out (`send`), and no other answer is sent again (RFC 0028).
        request.set_idempotent(false);
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = self.cx.http.send(request, self.cx.cancel).await?;
        let elapsed = started.elapsed().saturating_sub(response.reading());
        let header = |name: &str| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let retry_after = header("retry-after");
        let reset = header("x-ratelimit-reset");
        let content_type = header("content-type");
        let status = response.status().as_u16();
        let body = self.cx.http.bytes(response, self.cx.cancel).await?;
        Ok(Reply {
            answer: Answer::new(status, content_type, body, elapsed, &credentials),
            retry_after,
            reset,
        })
    }

    /// The request, with the bearer token.
    fn request(
        &self,
        method: crate::transport::Method,
        path: &str,
        body: Option<&[u8]>,
    ) -> Result<crate::transport::Request, ConnectorError> {
        let base = self
            .cx
            .tenant
            .secret("url")?
            .expose()
            .trim_end_matches('/')
            .to_owned();
        let token = self.cx.tenant.secret("api_token")?;
        let mut builder = self
            .cx
            .http
            .request(method, &format!("{base}{path}"))
            .header("Accept", "application/json")
            .header("Content-Type", "application/json")
            .secret_header("Authorization", format!("Bearer {}", token.expose()));
        if let Some(body) = body {
            builder = builder.body(body.to_vec());
        }
        builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message: error.describe(),
        })
    }

    /// [`Self::send`]'s one request, without its refusal of a 401 or 403 or
    /// its wait for a rate limit: the answer as the tenant gave it, for the
    /// connectivity probe, which judges the status itself and quotes no body.
    async fn send_unclassified(
        &self,
        method: crate::transport::Method,
        path: &str,
    ) -> Result<Answer, ConnectorError> {
        Ok(self.fetch(method, path, None).await?.answer)
    }

    /// The answer's JSON, or the rule's failure.
    fn json(answer: &Answer, action: &str) -> Result<Json, ApiError> {
        if answer.status >= 300 {
            return Err(http_failure(action, answer));
        }
        answer.json().ok_or_else(|| http_failure(action, answer))
    }

    fn serialise(&self, value: &Json) -> Result<Vec<u8>, ConnectorError> {
        serde_json::to_vec(value).map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message: error.to_string(),
        })
    }

    /// The path of the rule *rule_id*.
    fn rule_path(&self, rule_id: &str) -> Result<String, ConnectorError> {
        Ok(format!("{RULES}/{}", seg(&self.cx.tenant.label, rule_id)?))
    }

    /// Creates a rule from its *body* (`create_rule`).
    async fn create_rule(&self, body: &[u8]) -> Result<Json, Failure> {
        let action = "create rule";
        let answer = self
            .send(&crate::transport::Method::POST, RULES, Some(body), action)
            .await?;
        Ok(Self::json(&answer, action)?)
    }

    /// The rule, or `None` when Sysdig no longer has it (`get_rule`).
    async fn get_rule(&self, rule_id: &str) -> Result<Option<Json>, Failure> {
        let action = format!("read rule {rule_id}");
        let answer = self
            .send(
                &crate::transport::Method::GET,
                &self.rule_path(rule_id)?,
                None,
                &action,
            )
            .await?;
        if answer.status == 404 {
            return Ok(None);
        }
        Ok(Some(Self::json(&answer, &action)?))
    }

    /// Replaces the rule with *body* (`update_rule`), and checks that the
    /// tenant took it ([`dropped`]): a stale `version` is answered `200`
    /// with the rule unchanged, or `409`.
    async fn update_rule(&self, rule_id: &str, body: &Json) -> Result<Json, Failure> {
        let action = format!("update rule {rule_id}");
        let bytes = self.serialise(body)?;
        let answer = self
            .send(
                &crate::transport::Method::PUT,
                &self.rule_path(rule_id)?,
                Some(&bytes),
                &action,
            )
            .await?;
        if answer.status == 409 {
            return Err(Failure::Rule(ApiError {
                code: RULE_WRITE_DROPPED,
                status: Some(409),
                message: format!(
                    "{action}: the tenant refused the version sent (HTTP 409: {}): the rule \
                     changed on the tenant since it was read; deploy again",
                    api_error(&answer)
                ),
            }));
        }
        let taken = Self::json(&answer, &action)?;
        if let Some(reason) = dropped(body, &taken) {
            return Err(Failure::Rule(ApiError {
                code: RULE_WRITE_DROPPED,
                status: Some(answer.status),
                message: format!(
                    "{action}: the tenant answered HTTP {} without the update ({reason}): the \
                     rule changed on the tenant since it was read; deploy again",
                    answer.status
                ),
            }));
        }
        Ok(taken)
    }

    /// Deletes the rule; one already gone (404) is not an error
    /// (`delete_rule`).
    async fn delete_rule(&self, rule_id: &str) -> Result<(), Failure> {
        let action = format!("delete rule {rule_id}");
        let answer = self
            .send(
                &crate::transport::Method::DELETE,
                &self.rule_path(rule_id)?,
                None,
                &action,
            )
            .await?;
        if answer.status != 404 && answer.status >= 300 {
            return Err(http_failure(&action, &answer).into());
        }
        Ok(())
    }

    /// The tenant's runtime policies, listed once for the run
    /// ([`PolicyIndex`]): a list, or one wrapped in `policies` or `data`.
    async fn listed_policies(&self) -> Result<&'a [Object], Failure> {
        if let Some(listed) = self.policies.listed.get() {
            return Ok(listed);
        }
        let action = "list policies";
        let answer = self
            .send(&crate::transport::Method::GET, POLICIES, None, action)
            .await?;
        if answer.status >= 300 {
            return Err(http_failure(action, &answer).into());
        }
        let Some(listing) = listing_of(&answer.body) else {
            return Err(http_failure(action, &answer).into());
        };
        let listed = policies_in(listing, action)?.iter().map(summary).collect();
        Ok(self.policies.listed.get_or_init(|| listed))
    }

    /// The path of the policy *id*.
    fn policy_path(&self, id: &str) -> Result<String, ConnectorError> {
        Ok(format!("{POLICIES}/{}", seg(&self.cx.tenant.label, id)?))
    }

    /// The policy *id* as the tenant holds it now (`GET
    /// /api/v2/policies/{id}`); one gone is `sysdig_policy_missing`.
    async fn get_policy(&self, id: &str, name: &str) -> Result<Object, Failure> {
        let action = format!("read policy '{name}'");
        let answer = self
            .send(
                &crate::transport::Method::GET,
                &self.policy_path(id)?,
                None,
                &action,
            )
            .await?;
        if answer.status == 404 {
            return Err(ApiError::request(
                Some(404),
                format!(
                    "sysdig_policy_missing: no runtime policy named '{name}' on tenant {}; \
                     create it in Sysdig Secure, or change the block's or the tenant's policies",
                    self.tenant()
                ),
            )
            .into());
        }
        match Self::json(&answer, &action)? {
            Json::Object(policy) => Ok(policy),
            _ => Err(ApiError::request(
                Some(answer.status),
                format!("{action}: the response is not a policy"),
            )
            .into()),
        }
    }

    /// Replaces a policy with *policy*, which carries the `version` just read
    /// (`update_policy`).
    async fn update_policy(&self, id: &str, policy: &Object) -> Result<Put, Failure> {
        let name = policy.get("name").map(Json::to_text).unwrap_or_default();
        let action = format!("update policy '{name}'");
        let bytes = self.serialise(&Json::Object(policy.clone()))?;
        let answer = self
            .send(
                &crate::transport::Method::PUT,
                &self.policy_path(id)?,
                Some(&bytes),
                &action,
            )
            .await?;
        if answer.status == 409 {
            return Ok(Put::Stale);
        }
        Self::json(&answer, &action)?;
        Ok(Put::Taken)
    }

    /// Applies *edit* to the policy *id*: read just before the `PUT` (with
    /// the `version` read), read back after. A read-back without the edit, or
    /// a `409`, is tried once more, then [`POLICY_WRITE_CONFLICT`]. Nothing is
    /// written when the policy already is as the edit wants.
    async fn edit_policy(&self, id: &str, name: &str, edit: Edit<'_>) -> Result<(), Failure> {
        let mut seen = None;
        for _ in 0..2 {
            let policy = self.get_policy(id, name).await?;
            let Some(names) = edit.apply(&rule_names(&policy)) else {
                return Ok(());
            };
            match self
                .update_policy(id, &with_rule_names(&policy, names))
                .await?
            {
                Put::Stale => seen = Some("the tenant refused the version read (HTTP 409)"),
                Put::Taken => {
                    let back = self.get_policy(id, name).await?;
                    if edit.apply(&rule_names(&back)).is_none() {
                        return Ok(());
                    }
                    seen = Some("the policy read back without it");
                }
            }
        }
        Err(ApiError {
            code: POLICY_WRITE_CONFLICT,
            status: None,
            message: format!(
                "update policy '{name}': {} did not hold after a retry ({}): the policy is \
                 being changed on the tenant meanwhile; deploy again",
                edit.describe(),
                seen.unwrap_or_default()
            ),
        }
        .into())
    }
}

/// Why a rule `PUT`'s *answer* shows the update *sent* was not applied, or
/// `None` when it was: its `version` must be higher than the one sent, and
/// it must carry the `name`, `description`, `tags` and `details` sent
/// ([`differs`]).
fn dropped(sent: &Json, answer: &Json) -> Option<String> {
    if let Some(version) = sent.get("version").and_then(Json::as_i64) {
        match answer.get("version").and_then(Json::as_i64) {
            Some(taken) if taken > version => {}
            Some(taken) => {
                return Some(format!(
                    "version {taken}, not higher than the version {version} sent"
                ));
            }
            None => return Some(format!("no version, for the version {version} sent")),
        }
    }
    let mut fields = Vec::new();
    for key in ["name", "description", "tags", "details"] {
        if let Some(value) = sent.get(key) {
            differs(key, value, answer.get(key), &mut fields);
        }
    }
    let (last, rest) = fields.split_last()?;
    Some(if rest.is_empty() {
        format!("its {last} is not the one sent")
    } else {
        format!("its {} and {last} are not the ones sent", rest.join(", "))
    })
}

/// Pushes to *fields* each place where *answer* lacks what *sent* holds
/// there: every member of an object sent is compared, members the tenant
/// adds are not; an empty list or `null` sent matches one left out (Sysdig
/// drops a condition's empty `components`); `priority` is compared without
/// case.
fn differs(at: &str, sent: &Json, answer: Option<&Json>, fields: &mut Vec<String>) {
    match (sent, answer) {
        (Json::Object(sent), Some(Json::Object(answer))) => {
            for (key, value) in sent {
                differs(&format!("{at}.{key}"), value, answer.get(key), fields);
            }
        }
        (Json::Null, None) => {}
        (Json::Array(items), None) if items.is_empty() => {}
        (Json::Str(sent), Some(Json::Str(answer))) if at.ends_with(".priority") => {
            if !sent.eq_ignore_ascii_case(answer) {
                fields.push(at.to_owned());
            }
        }
        (sent, answer) => {
            if answer != Some(sent) {
                fields.push(at.to_owned());
            }
        }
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
    Delete(String),
}

/// One rule to deploy to one tenant.
#[derive(Clone, Debug, PartialEq)]
pub struct RuleDeploy {
    /// What to do.
    pub action: Action,
    /// The body `opentide-compile` built (`api_body`), as bytes.
    pub body: Vec<u8>,
    /// The rule's name on Sysdig.
    pub name: String,
    /// Whether the block tunes a rule Sysdig ships (`append`): a tuning
    /// joins no policy, and is deleted rather than disabled.
    pub tuning: bool,
    /// Whether the block's status is a DISABLEMENT.
    pub disable: bool,
    /// The policies the block names, else the tenant's (`policies`).
    pub policies: Vec<String>,
    /// Why deployment state cannot take a rule created again, when it
    /// cannot: a recorded
    /// rule the tenant lost is then not created again.
    pub recreate_refusal: Option<String>,
}

/// What deployment state makes of a deploy: the one enum the by-id
/// connectors share (#2939).
pub use crate::deploy::outcome::IdChange;

/// A warning a deploy raises.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    /// The event (`sysdig_rule_recreated`, `sysdig_rule_missing`).
    pub event: &'static str,
    /// What happened.
    pub detail: &'static str,
}

/// What a deploy of one rule did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleOutcome {
    /// The deployment-state change, made whether a later request failed
    /// or not (the create is recorded before the policies are joined).
    pub state: IdChange,
    /// Warnings raised.
    pub warnings: Vec<Warning>,
    /// The rule's failure (`sysdig_request_failed`).
    pub failure: Option<ApiError>,
}

/// Deploys one rule, listing the tenant's policies for it alone ([`Client`]
/// shares one listing between the rules of a run). A rule's failure is in
/// the outcome; an `Err` is the tenant's (a refused token, an unreachable
/// tenant), which stops the tenant.
pub async fn deploy_rule(
    cx: TenantContext<'_>,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, ConnectorError> {
    let policies = PolicyIndex::default();
    Client::new(cx, &policies).deploy(rule).await
}

impl Client<'_> {
    /// Deploys one rule (as [`deploy_rule`]), through this client's policy
    /// listing.
    ///
    /// # Errors
    ///
    /// The tenant's failure: a refused token, an unreachable tenant.
    pub async fn deploy(&self, rule: &RuleDeploy) -> Result<RuleOutcome, ConnectorError> {
        let mut outcome = RuleOutcome {
            state: IdChange::Keep,
            warnings: Vec::new(),
            failure: None,
        };
        match run(self, rule, &mut outcome).await {
            Ok(()) => Ok(outcome),
            Err(Failure::Rule(error)) => {
                outcome.failure = Some(error);
                Ok(outcome)
            }
            Err(Failure::Tenant(error)) => Err(error),
        }
    }
}

/// The policies a rule joins: none for a tuning.
fn policies(rule: &RuleDeploy) -> &[String] {
    if rule.tuning { &[] } else { &rule.policies }
}

async fn run(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let policies = policies(rule);
    let rule_id = match &rule.action {
        Action::Delete(rule_id) => {
            edit_policies(client, policies, Edit::Leave(&rule.name)).await?;
            client.delete_rule(rule_id).await?;
            outcome.state = IdChange::Forget;
            return Ok(());
        }
        Action::Create => return create(client, rule, outcome).await,
        Action::Update(rule_id) => rule_id,
    };
    let Some(remote) = client.get_rule(rule_id).await? else {
        return recreate(client, rule, outcome).await;
    };
    if rule.disable && rule.tuning {
        // A tuning cannot be disabled: it is removed, with its binding.
        client.delete_rule(rule_id).await?;
        outcome.state = IdChange::Forget;
        return Ok(());
    }
    let mut body: Json = serde_json::from_slice(&rule.body).map_err(|error| {
        ApiError::request(
            None,
            format!("update rule {rule_id}: the compiled body is not JSON: {error}"),
        )
    })?;
    if let Json::Object(object) = &mut body {
        let id = remote.get("id").cloned().unwrap_or_else(|| {
            rule_id
                .parse::<i64>()
                .map_or_else(|_| Json::Str(rule_id.clone()), Json::Int)
        });
        object.insert("id".into(), id);
        if let Some(version) = remote.get("version") {
            object.insert("version".into(), version.clone());
        }
    }
    client.update_rule(rule_id, &body).await?;
    if let Some(Json::Str(old_name)) = remote.get("name")
        && *old_name != rule.name
    {
        edit_policies(
            client,
            policies,
            Edit::Rename {
                old: old_name,
                new: &rule.name,
            },
        )
        .await?;
    }
    let edit = if rule.disable {
        Edit::Leave(&rule.name)
    } else {
        Edit::Join(&rule.name)
    };
    edit_policies(client, policies, edit).await
}

async fn create(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let created = client.create_rule(&rule.body).await?;
    // An id that is blank names no rule, as for the other by-id connectors
    // (#2939).
    let Some(id) = created
        .get("id")
        .filter(|id| !id.is_null())
        .map(Json::to_text)
        .filter(|id| !id.trim().is_empty())
    else {
        return Err(ApiError::request(
            None,
            "create rule: the response carries no rule id".to_owned(),
        )
        .into());
    };
    outcome.state = IdChange::Record(id);
    edit_policies(client, policies(rule), Edit::Join(&rule.name)).await
}

/// The recorded rule is gone from Sysdig (404): create it again, as a
/// create would; one to disable is forgotten.
async fn recreate(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    if rule.disable {
        outcome.warnings.push(Warning {
            event: "sysdig_rule_missing",
            detail: "the recorded rule no longer exists on the tenant; its id is removed",
        });
        outcome.state = IdChange::Forget;
        return Ok(());
    }
    outcome.warnings.push(Warning {
        event: "sysdig_rule_recreated",
        detail: "the recorded rule no longer exists on the tenant; creating it again",
    });
    if let Some(refusal) = &rule.recreate_refusal {
        return Err(ApiError::request(None, refusal.clone()).into());
    }
    create(client, rule, outcome).await
}

/// The named policies' ids and names, from the run's one listing, or
/// `sysdig_policy_missing` for those Sysdig lacks.
async fn named(client: &Client<'_>, names: &[String]) -> Result<Vec<(String, String)>, Failure> {
    let listed = client.listed_policies().await?;
    let by_name = |name: &str| {
        listed
            .iter()
            .rev()
            .find(|policy| policy.get("name").map(Json::to_text).as_deref() == Some(name))
    };
    let missing: Vec<String> = names
        .iter()
        .filter(|name| by_name(name).is_none())
        .map(|name| format!("'{name}'"))
        .collect();
    if !missing.is_empty() {
        return Err(ApiError::request(
            None,
            format!(
                "sysdig_policy_missing: no runtime policy named {} on tenant {}; create it in \
                 Sysdig Secure, or change the block's or the tenant's policies",
                missing.join(", "),
                client.tenant()
            ),
        )
        .into());
    }
    Ok(names
        .iter()
        .filter_map(|name| by_name(name))
        .map(|policy| {
            (
                policy.get("id").map(Json::to_text).unwrap_or_default(),
                policy.get("name").map(Json::to_text).unwrap_or_default(),
            )
        })
        .collect())
}

/// Applies *edit* to each named policy ([`Client::edit_policy`]); nothing is
/// listed when no policy is named.
async fn edit_policies(
    client: &Client<'_>,
    names: &[String],
    edit: Edit<'_>,
) -> Result<(), Failure> {
    if names.is_empty() {
        return Ok(());
    }
    for (id, name) in named(client, names).await? {
        client.edit_policy(&id, &name, edit).await?;
    }
    Ok(())
}

/// A policy's rule names; none when it has no `ruleNames`.
fn rule_names(policy: &Object) -> Vec<Json> {
    match policy.get("ruleNames") {
        Some(Json::Array(names)) => names.clone(),
        _ => Vec::new(),
    }
}

/// *policy* with *names* as its rule names, in their place, and its `rules`
/// (`[{ruleName, enabled}]`) kept in step when it has them (sysdig-1.1): an
/// entry of a name kept stays as it was, a name added is `enabled: true`, a
/// name gone is dropped. Every other property, `version` included, is sent as
/// read.
fn with_rule_names(policy: &Object, names: Vec<Json>) -> Object {
    let mut updated = policy.clone();
    if let Some(Json::Array(rules)) = policy.get("rules") {
        let entry = |name: &Json| {
            rules
                .iter()
                .find(|rule| rule.get("ruleName") == Some(name))
                .cloned()
                .unwrap_or_else(|| {
                    let mut added = Object::new();
                    added.insert("ruleName".into(), name.clone());
                    added.insert("enabled".into(), Json::Bool(true));
                    Json::Object(added)
                })
        };
        updated.insert(
            "rules".into(),
            Json::Array(names.iter().map(entry).collect()),
        );
    }
    updated.insert("ruleNames".into(), Json::Array(names));
    updated
}

/// The platform: a deployer. No live validator and no query runner.
pub struct Sysdig {
    clock: Arc<dyn Clock>,
}

impl std::fmt::Debug for Sysdig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Sysdig").finish_non_exhaustive()
    }
}

impl Default for Sysdig {
    fn default() -> Self {
        Self::with_clock(Arc::new(SystemClock::default()))
    }
}

impl Sysdig {
    /// The platform, waiting out rate limits on tokio's clock.
    pub fn new() -> Self {
        Self::default()
    }

    /// The platform, waiting out rate limits on *clock* (a test's).
    pub fn with_clock(clock: Arc<dyn Clock>) -> Self {
        Self { clock }
    }
}

/// The tenant's `url` and `api_token`: what [`Deployer::open`] and
/// [`Prober::probe`] resolve before they send anything.
fn resolve(cx: TenantContext<'_>) -> Result<(), ConnectorError> {
    cx.tenant.secret("url")?;
    cx.tenant.secret("api_token").map(|_| ())
}

impl Prober for Sysdig {
    /// The credentials resolved as a deploy resolves them (Sysdig has no
    /// sign-in), then one `GET /api/v2/policies`, the read a deploy makes
    /// to add a rule to its policies: it lists and changes nothing. A 401 or
    /// 403 is `authentication_failed`, as for every platform (a deploy's own
    /// refusal of the token keeps its message); no answer body is quoted.
    fn probe<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        crate::connector::probing(async move {
            resolve(cx)?;
            let policies = PolicyIndex::default();
            let answer = Client::new(cx, &policies)
                .send_unclassified(crate::transport::Method::GET, POLICIES)
                .await?;
            crate::connector::probe_verdict(
                PLATFORM,
                &cx.tenant.label.tenant,
                "reading the runtime policies",
                answer.status,
            )
        })
    }
}

impl Deployer for Sysdig {
    /// The tenant's `url` and `api_token`: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { resolve(cx) })
    }

    /// [`open`](Deployer::open), and the run's [`PolicyIndex`] ([`tenant_state`]),
    /// empty: the policies are listed when a rule first needs them, once for
    /// every rule that carries the state. Nothing is sent.
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<TenantState, DeployError>> {
        Box::pin(async move { self.open(cx).await.map(|()| tenant_state()) })
    }

    /// One rule, from the compiled body alone: its name and whether it is a
    /// tuning are read from the body (`name`, `details.append`), a
    /// [`Operation::Disable`] disables, and the rule joins (or, disabled,
    /// leaves) the request's runtime policies ([`DeployRequest::policies`]:
    /// the block's), else the tenant's (its setup's `policies`), as
    /// `opentide deploy` chooses them. A recorded rule the tenant lost is
    /// created again and its new id returned, unless the request refuses it
    /// ([`DeployRequest::recreate_refusal`]). A delete sent without a body
    /// reads the rule's name from the tenant, to take it out of the
    /// policies. A created rule's id is the [`RULE_CREATED`] event.
    ///
    /// A rule Sysdig refuses fails with [`REQUEST_FAILED`] and its status
    /// ([`RATE_LIMITED`], [`POLICY_WRITE_CONFLICT`] or [`RULE_WRITE_DROPPED`]
    /// for a write that did not land), or the refusal's code; its [`DeployError::partial`] keeps the id of a
    /// rule created before the failure (its policies refused) and the
    /// warnings raised (`sysdig_rule_recreated` before a refused recreate).
    /// Refused credentials or an unreachable tenant fail the tenant.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            // The run's one listing (`begin`), else one for this rule alone.
            let own = PolicyIndex::default();
            let index = request.state.get::<PolicyIndex>().unwrap_or(&own);
            let client = Client::new(cx, index).with_clock(Arc::clone(&self.clock));
            let mut policies = request
                .policies
                .clone()
                .unwrap_or_else(|| cx.tenant.list("policies").to_vec());
            let mut body: Option<Json> = serde_json::from_slice(&request.body).ok();
            if request.operation == Operation::Delete
                && !policies.is_empty()
                && identity(body.as_ref()).0.is_empty()
            {
                body = match client.get_rule(&request.rule_id).await {
                    Ok(body) => body,
                    Err(Failure::Tenant(error)) => return Err(tenant_failure(error)),
                    Err(Failure::Rule(error)) => return Err(rule_failure(error, tenant)),
                };
            }
            let (name, tuning) = identity(body.as_ref());
            if name.is_empty() {
                // No name to find in a policy: the rule is in none of them.
                policies.clear();
            }
            let action = match request.operation {
                Operation::Create => Action::Create,
                Operation::Update | Operation::Disable => Action::Update(request.rule_id.clone()),
                Operation::Delete => Action::Delete(request.rule_id.clone()),
            };
            let refusal = request
                .recreate_refusal
                .as_ref()
                .filter(|refusal| !refusal.message.is_empty());
            let rule = RuleDeploy {
                action,
                body: request.body.clone(),
                name,
                tuning,
                disable: request.operation == Operation::Disable,
                policies,
                recreate_refusal: refusal.map(|refusal| refusal.message.clone()),
            };
            let outcome = client.deploy(&rule).await.map_err(tenant_failure)?;
            let recorded = match &outcome.state {
                IdChange::Record(id) => Some(id.clone()),
                IdChange::Keep | IdChange::Forget => None,
            };
            let done = DeployOutcome::with_id_change(
                outcome.state.clone(),
                &request.rule_id,
                request.operation,
            )
            .with_warnings(
                outcome
                    .warnings
                    .into_iter()
                    .map(|warning| DeployWarning::new(warning.event, warning.detail))
                    .collect(),
            )
            .with_events(
                recorded
                    .iter()
                    .map(|id| DeployEvent::new(RULE_CREATED).with_field("rule_id", id.as_str()))
                    .collect(),
            );
            let Some(failure) = outcome.failure else {
                return Ok(done);
            };
            let error = match refusal {
                Some(refusal) if refusal.message == failure.message => DeployError::rule(
                    refusal
                        .clone()
                        .with_field("platform", PLATFORM)
                        .with_field("tenant", tenant),
                ),
                _ => rule_failure(failure, tenant),
            };
            let mut partial = done;
            partial.remote_id = recorded;
            Err(error.with_partial(partial))
        })
    }
}

/// The event a created rule's id is logged with.
pub const RULE_CREATED: &str = "sysdig_rule_created";

/// The code of a rule Sysdig refused, or answered without what it needs.
pub const REQUEST_FAILED: &str = "sysdig_request_failed";

/// The code of a request still refused for the tenant's rate limit after
/// [`MAX_RATE_LIMITED`] resends.
pub const RATE_LIMITED: &str = "sysdig_rate_limited";

/// The code of a policy join or leave that did not hold: the policy changed
/// between its read and its write, and once more on the retry.
pub const POLICY_WRITE_CONFLICT: &str = "sysdig_policy_write_conflict";

/// The code of a rule update the tenant did not apply: answered `200`
/// without a higher `version` or without the body sent, or `409`.
pub const RULE_WRITE_DROPPED: &str = "sysdig_rule_write_dropped";

/// A tenant's failure from [`deploy_rule`]: refused credentials, an
/// unreachable tenant. Each of its rules would fail the same way.
fn tenant_failure(error: ConnectorError) -> DeployError {
    let mut failed = DeployError::from(error);
    failed.scope = DeployScope::Tenant;
    failed
}

/// A rule's failure, under its code ([`REQUEST_FAILED`] and the others), with
/// the status Sysdig answered.
fn rule_failure(error: ApiError, tenant: &str) -> DeployError {
    let mut failure = DeployFailure::new(error.code, error.message)
        .with_field("platform", PLATFORM)
        .with_field("tenant", tenant);
    if let Some(status) = error.status {
        failure = failure.with_status(status);
    }
    DeployError::rule(failure)
}

/// A rule's name and whether it is a tuning, from its compiled body or the
/// tenant's copy (`name`, `details.append`): no name without one.
fn identity(rule: Option<&Json>) -> (String, bool) {
    let name = rule
        .and_then(|rule| rule.get("name"))
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned();
    let tuning = rule
        .and_then(|rule| rule.get("details"))
        .and_then(|details| details.get("append"))
        .is_some_and(Json::is_true);
    (name, tuning)
}

impl Platform for Sysdig {
    fn id(&self) -> &'static str {
        PLATFORM
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn prober(&self) -> Option<&dyn Prober> {
        Some(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn answer(status: u16, body: &str) -> Answer {
        Answer {
            status,
            content_type: Some("application/json".to_owned()),
            body: body.as_bytes().to_vec(),
            elapsed: std::time::Duration::from_millis(5),
            credentials: crate::answer::Credentials::default(),
        }
    }

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    fn names(list: &[&str]) -> Vec<Json> {
        list.iter().map(|name| (*name).into()).collect()
    }

    /// The tenant sends `X-RateLimit-Reset` as a Unix time; a small number is
    /// seconds to wait; a time past waits nothing; anything else is unread.
    #[test]
    fn a_reset_is_seconds_or_a_unix_time() {
        let now = jiff::Timestamp::from_second(1_796_923_600).unwrap();
        let secs = Duration::from_secs;
        assert_eq!(reset_wait("1796923622", now), Some(secs(22)));
        assert_eq!(reset_wait(" 1796923600 ", now), Some(secs(0)));
        assert_eq!(reset_wait("1796923000", now), Some(secs(0)));
        assert_eq!(reset_wait("999999999", now), Some(secs(999_999_999)));
        assert_eq!(reset_wait("1000000000", now), Some(secs(0)));
        assert_eq!(reset_wait("7", now), Some(secs(7)));
        assert_eq!(reset_wait("0", now), Some(secs(0)));
        for unread in ["", "x", "-1", "1.5"] {
            assert_eq!(reset_wait(unread, now), None, "{unread}");
        }
    }

    /// `Retry-After` first, then `X-RateLimit-Reset`, else none (the
    /// policy's 5 s).
    #[test]
    fn a_rate_limit_waits_retry_after_then_the_reset() {
        let now = jiff::Timestamp::from_second(1_796_923_600).unwrap();
        let nanos = |s: u64| crate::deadline::nanos(Duration::from_secs(s));
        assert_eq!(rate_limit_wait(Some("2"), Some("9"), now), Some(nanos(2)));
        assert_eq!(rate_limit_wait(Some("x"), Some("9"), now), Some(nanos(9)));
        assert_eq!(
            rate_limit_wait(None, Some("1796923603"), now),
            Some(nanos(3))
        );
        assert_eq!(rate_limit_wait(None, Some("x"), now), None);
        assert_eq!(rate_limit_wait(None, None, now), None);
    }

    #[test]
    fn an_edit_changes_the_rule_names_only_when_it_must() {
        let held = names(&["a", "b"]);
        assert_eq!(Edit::Join("a").apply(&held), None);
        assert_eq!(Edit::Join("c").apply(&held), Some(names(&["a", "b", "c"])));
        assert_eq!(Edit::Leave("c").apply(&held), None);
        assert_eq!(Edit::Leave("a").apply(&held), Some(names(&["b"])));
        assert_eq!(Edit::Rename { old: "c", new: "d" }.apply(&held), None);
        assert_eq!(
            Edit::Rename { old: "a", new: "d" }.apply(&held),
            Some(names(&["d", "b"]))
        );
        assert_eq!(
            Edit::Rename { old: "a", new: "b" }.apply(&held),
            Some(names(&["b"]))
        );
        assert_eq!(Edit::Join("a").describe(), "adding rule 'a'");
        assert_eq!(Edit::Leave("a").describe(), "removing rule 'a'");
        assert_eq!(
            Edit::Rename { old: "a", new: "b" }.describe(),
            "renaming rule 'a' to 'b'"
        );
    }

    /// A rule `PUT`'s answer: a higher `version`, and what was sent, in the
    /// tenant's form (members it adds, an empty list it drops, a priority in
    /// another case).
    #[test]
    fn a_rule_answer_is_checked_for_its_version_and_what_was_sent() {
        let sent = json(
            r#"{"id":42,"version":7,"name":"r","description":"d","tags":[],
                "details":{"ruleType":"FALCO","append":false,"output":"o","priority":"NOTICE",
                "condition":{"condition":"c","components":[]},"exceptions":null}}"#,
        );
        let taken = json(
            r#"{"id":42,"version":8,"name":"r","description":"d","tags":[],"origin":"Secure UI",
                "details":{"ruleType":"FALCO","append":false,"output":"o","priority":"notice",
                "condition":{"condition":"c"},"description":"d"}}"#,
        );
        assert_eq!(dropped(&sent, &taken), None);
        let with = |path: &[&str], value: Json| {
            let mut answer = taken.clone();
            let mut at = &mut answer;
            for key in &path[..path.len() - 1] {
                let Json::Object(object) = at else { panic!() };
                at = object.get_mut(*key).unwrap();
            }
            let Json::Object(object) = at else { panic!() };
            object.insert(path[path.len() - 1].into(), value);
            answer
        };
        assert_eq!(
            dropped(&sent, &with(&["version"], Json::Int(7))).as_deref(),
            Some("version 7, not higher than the version 7 sent")
        );
        assert_eq!(
            dropped(&sent, &with(&["version"], Json::Null)).as_deref(),
            Some("no version, for the version 7 sent")
        );
        assert_eq!(
            dropped(&sent, &with(&["name"], "old".into())).as_deref(),
            Some("its name is not the one sent")
        );
        assert_eq!(
            dropped(&sent, &with(&["details", "priority"], "WARNING".into())).as_deref(),
            Some("its details.priority is not the one sent")
        );
        assert_eq!(
            dropped(
                &sent,
                &with(&["details", "condition", "components"], json("[1]"))
            )
            .as_deref(),
            Some("its details.condition.components is not the one sent")
        );
        assert_eq!(
            dropped(&sent, &with(&["details", "exceptions"], json("[]"))).as_deref(),
            Some("its details.exceptions is not the one sent")
        );
        let both = with(&["description"], "x".into());
        let Json::Object(mut both) = both else {
            panic!()
        };
        both.insert("tags".into(), json(r#"["t"]"#));
        both.shift_remove("details");
        assert_eq!(
            dropped(&sent, &Json::Object(both)).as_deref(),
            Some("its description, tags and details are not the ones sent")
        );
        // A `priority` outside `details` is compared as sent.
        let top = json(r#"{"priority":"NOTICE"}"#);
        assert_eq!(
            dropped(&top, &json(r#"{"priority":"notice"}"#)).as_deref(),
            None,
            "only name, description, tags and details are compared"
        );
        // No version sent: none asked of the answer.
        assert_eq!(
            dropped(&json(r#"{"name":"r"}"#), &json(r#"{"name":"r"}"#)),
            None
        );
    }

    /// A join adds `{ruleName, enabled: true}` to `rules`, a leave drops the
    /// entry, an entry kept keeps its `enabled`; a policy without `rules` gets
    /// none.
    #[test]
    fn a_policy_written_keeps_its_rules_in_step_with_its_rule_names() {
        let Json::Object(policy) = json(
            r#"{"id":7,"version":2,"ruleNames":["a","b"],
                "rules":[{"ruleName":"a","enabled":false},{"ruleName":"b","enabled":true}]}"#,
        ) else {
            panic!()
        };
        assert_eq!(
            Json::Object(with_rule_names(&policy, names(&["a", "c"]))),
            json(
                r#"{"id":7,"version":2,"ruleNames":["a","c"],
                    "rules":[{"ruleName":"a","enabled":false},{"ruleName":"c","enabled":true}]}"#
            )
        );
        let Json::Object(bare) = json(r#"{"id":7,"ruleNames":["a"]}"#) else {
            panic!()
        };
        assert_eq!(
            Json::Object(with_rule_names(&bare, names(&["b"]))),
            json(r#"{"id":7,"ruleNames":["b"]}"#)
        );
    }

    #[test]
    fn a_listed_policy_keeps_its_id_name_and_type() {
        let Json::Object(policy) =
            json(r#"{"id":7,"name":"p","type":"falco","ruleNames":["a"],"version":2}"#)
        else {
            panic!()
        };
        assert_eq!(
            Json::Object(summary(&policy)),
            json(r#"{"id":7,"name":"p","type":"falco"}"#)
        );
    }

    #[test]
    fn an_error_says_its_message_then_its_error_then_its_errors() {
        for (body, expected) in [
            (r#"{"message":"m","error":"e","errors":["x"]}"#, "m"),
            (r#"{"message":"","error":"e"}"#, "e"),
            (r#"{"message":null,"error":"e"}"#, "e"),
            (r#"{"message":[],"error":"e"}"#, "e"),
            (r#"{"message":{},"errors":"x"}"#, "x"),
            (r#"{"message":7}"#, "7"),
            (r#"{"message":["a",1]}"#, r#"["a",1]"#),
            (r#"{"message":false}"#, "false"),
            (r#"{"error":{"a":1}}"#, r#"{"a":1}"#),
            (r#"{"error":"","errors":["x"]}"#, r#"["x"]"#),
            (r#"{"errors":{"a":["b"]}}"#, r#"{"a":["b"]}"#),
            (r#"{"errors":"plain"}"#, "plain"),
        ] {
            assert_eq!(api_error(&answer(400, body)), expected, "{body}");
        }
        // Nothing to say, or no object: the body's own text.
        for body in [
            r#"{"message":""}"#,
            "{}",
            r#"{"other":"x"}"#,
            "[1]",
            "null",
            "7",
            r#""x""#,
            "<html>",
            "",
        ] {
            assert_eq!(api_error(&answer(500, body)), body, "{body}");
        }
    }

    #[test]
    fn policies_are_the_objects_of_a_list_or_of_its_wrapper() {
        let policies = |body: &str| {
            policies_in(listing_of(body.as_bytes()).unwrap(), "list policies")
                .map(|list| {
                    list.iter()
                        .map(|policy| Json::Object(policy.clone()).to_compact())
                        .collect::<Vec<_>>()
                })
                .map_err(|error| error.message)
        };
        let one = Ok(vec![r#"{"id":1,"name":"a"}"#.to_owned()]);
        for body in [
            r#"[{"id":1,"name":"a"},3,null,"x",[1]]"#,
            r#"{"policies":[{"id":1,"name":"a"},3],"data":[{"id":2}]}"#,
            r#"{"data":[{"id":1,"name":"a"},"x"]}"#,
            r#"{"other":1,"data":[{"id":1,"name":"a"}]}"#,
        ] {
            assert_eq!(policies(body), one, "{body}");
        }
        for body in [
            "{}",
            "[]",
            r#"{"policies":[]}"#,
            r#"{"data":[3]}"#,
            r#"{"other":[{"id":1}]}"#,
        ] {
            assert_eq!(policies(body), Ok(Vec::new()), "{body}");
        }
        let refused = Err("list policies: the response is not a list of policies".to_owned());
        for body in [
            r#"{"policies":null,"data":[{"id":1}]}"#,
            r#"{"policies":{"a":1}}"#,
            r#"{"policies":"x"}"#,
            r#"{"data":null}"#,
            r#"{"data":{"a":[1]}}"#,
            "null",
            "7",
            r#""x""#,
            "true",
        ] {
            assert_eq!(policies(body), refused, "{body}");
        }
    }

    /// What `Json` refuses is not JSON to the listing, and a key given twice
    /// is its last value, as the chains over `Json` read it.
    #[test]
    fn a_listing_is_read_as_json_reads_it() {
        let deep = format!("{}{}", "[".repeat(200), "]".repeat(200));
        for body in [
            r#"{"policies":[{"id":1}],"x":1e999}"#,
            r#"{"policies":[{"id":"\ud800"}]}"#,
            r#"[{"id":1e999}]"#,
            deep.as_str(),
            "",
            "<html>",
        ] {
            assert!(serde_json::from_str::<Json>(body).is_err(), "{body}");
            assert!(listing_of(body.as_bytes()).is_none(), "{body}");
        }
        let ids = |body: &str| {
            policies_in(listing_of(body.as_bytes()).unwrap(), "list policies").map(|list| {
                list.iter()
                    .map(|policy| Json::Object(policy.clone()).to_compact())
                    .collect::<Vec<_>>()
            })
        };
        let two = Ok(vec![r#"{"id":2}"#.to_owned()]);
        for body in [
            r#"{"policies":[{"id":1}],"policies":[{"id":2}]}"#,
            r#"{"data":[{"id":1}],"data":[{"id":2}]}"#,
            r#"{"policies":null,"policies":[{"id":2}]}"#,
            r#"{"data":[{"id":1}],"policies":[{"id":2}],"policies":[{"id":2}]}"#,
        ] {
            assert_eq!(ids(body).map_err(|error| error.message), two, "{body}");
        }
        // The last `policies` is not a list: the listing is refused, though an
        // earlier one was.
        assert!(ids(r#"{"policies":[{"id":1}],"policies":null}"#).is_err());
    }

    #[test]
    fn a_refusal_is_read_as_json_reads_it() {
        for (body, expected) in [
            (r#"{"message":"a","message":"b"}"#, "b"),
            (r#"{"message":"","message":"b"}"#, "b"),
            (r#"{"message":"a","error":"x","error":"y"}"#, "a"),
        ] {
            assert_eq!(api_error(&answer(400, body)), expected, "{body}");
        }
        for body in [
            r#"{"x":"\ud800","message":"m"}"#,
            r#"{"x":1e999,"message":"m"}"#,
        ] {
            assert_eq!(api_error(&answer(400, body)), body, "{body}");
        }
    }

    #[test]
    fn an_api_error_does_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let answer = answer_to_bearer(&format!(r#"{{"message":"denied {TEST_BEARER}"}}"#));
        assert_eq!(api_error(&answer), "denied ***");
        let answer = answer_to_bearer(&format!(r#"{{"errors":["{TEST_BEARER}"]}}"#));
        assert_eq!(api_error(&answer), r#"["***"]"#);
    }
}
