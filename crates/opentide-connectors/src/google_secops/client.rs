//! The Chronicle API v1 client of one Google SecOps instance.
//!
//! Every request goes to `<endpoint>/v1/projects/<project>/locations/
//! <location>/instances/<instance>` with an access token ([`super::auth`]).
//! HTTP 401 and 403 stop the tenant. HTTP 429, and 503 on any call but a
//! create, are waited out: `Retry-After` (at most 120 seconds), else the
//! `RetryInfo.retryDelay` of `error.details`, else 5, 15 and 60 seconds, and
//! the same request is sent again, at most three times; then the call
//! fails. Any other error is an [`ApiError`] with Google's `error.status` and
//! `error.message`. No transport-level retry is mounted, and `POST rules` is
//! never resent after a 5xx or no answer: the rule may exist
//! (`google_secops_create_unconfirmed`).

use std::future::Future;
use std::time::{Duration, Instant};

use opentide_compile::Json;
use opentide_compile::google_secops::{self as compile, Request, RunState};
use opentide_compile::marker::{Marked, is_uuid};
use opentide_workspace::state::delete::DeletePermit;
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{CodedError, TenantContext};
use crate::deadline::{duration, nanos};
use crate::error::ConnectorError;
use crate::reply::{Lenient, Member, Obj, lenient, object, object_or_none};
use crate::retry::{Ended, MAX_BACKOFF, Resends, Step, honour, parse_retry_after};

use super::PLATFORM;
use super::auth::{Authorizer, TENANT_UNAUTHORIZED};
use super::diagnostics::VerifyOutcome;
use super::search::UdmSearch;

/// Seconds each request may take.
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(60);

/// Waits after a 429 or 503 whose answer names none. A request is resent at
/// most this many times, whether or not Google names the wait.
pub const BACKOFF: [Duration; 3] = [
    Duration::from_secs(5),
    Duration::from_secs(15),
    Duration::from_secs(60),
];

/// [`BACKOFF`]`.len()`, the resends of one request.
const RESENDS: u32 = 3;
const _: () = assert!(BACKOFF.len() == RESENDS as usize);

/// `error.details` entry that names how long to wait.
pub const RETRY_INFO: &str = "type.googleapis.com/google.rpc.RetryInfo";

/// The rules a page of [`Client::rule_listed`] asks for: the largest page
/// `rules.list` serves in its `BASIC` view.
const LIST_PAGE_SIZE: &str = "1000";

/// The pages [`Client::rule_listed`] reads at most (a million rules) before
/// it gives up confirming.
pub const LIST_PAGES: usize = 1000;

/// Whether a rule resource `name` is the rule *rule_id*'s: it ends in
/// `/rules/<rule_id>`.
pub fn names_rule(name: &str, rule_id: &str) -> bool {
    !rule_id.is_empty()
        && name
            .strip_suffix(rule_id)
            .is_some_and(|head| head.ends_with("/rules/"))
}

/// The section headers of a YARA-L rule.
const SECTIONS: [&str; 9] = [
    "meta:",
    "setup:",
    "export:",
    "events:",
    "match:",
    "outcome:",
    "condition:",
    "options:",
    "rule_variables:",
];

/// The UUIDs of the `opentide_uuid = "<uuid>"` entries in the
/// `meta:` section of a rule's *text*, as written (a marker is compared
/// exactly): from the `meta:` line to the next
/// section header. A comment line, another key (`opentide_uuid_old`), a
/// value that is not exactly a UUID, the same text in another section or in
/// another meta value, and the same text inside a `/* … */` block comment
/// are not markers.
#[must_use]
pub fn meta_uuids(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut in_meta = false;
    for line in without_block_comments(text).lines() {
        let line = line.trim();
        if line.starts_with("//") {
            continue;
        }
        if let Some(section) = SECTIONS.iter().find(|name| line.starts_with(**name)) {
            in_meta = *section == "meta:";
            continue;
        }
        if !in_meta {
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        if key.trim() != "opentide_uuid" {
            continue;
        }
        let Some(uuid) = value
            .trim()
            .strip_prefix('"')
            .and_then(|value| value.strip_suffix('"'))
        else {
            continue;
        };
        if is_uuid(uuid) {
            found.push(uuid.to_owned());
        }
    }
    found
}

/// *text* with each `/* … */` block comment replaced by a space, keeping its
/// line breaks, so the lines around it keep their places. A `/*` inside a
/// string or after `//` opens nothing; an unclosed block runs to the end.
fn without_block_comments(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    let (mut string, mut line_comment) = (false, false);
    while let Some(c) = chars.next() {
        if string {
            out.push(c);
            if c == '\\' {
                out.extend(chars.next());
            } else if c == '"' || c == '\n' {
                string = false;
            }
        } else if line_comment {
            out.push(c);
            line_comment = c != '\n';
        } else if c == '/' && chars.peek() == Some(&'*') {
            chars.next();
            out.push(' ');
            let mut star = false;
            for c in chars.by_ref() {
                if c == '\n' {
                    out.push('\n');
                }
                if star && c == '/' {
                    break;
                }
                star = c == '*';
            }
        } else {
            out.push(c);
            if c == '"' {
                string = true;
            } else if c == '/' && chars.peek() == Some(&'/') {
                line_comment = true;
            }
        }
    }
    out
}

/// A listed rule as [`Marked`]: the `ru_<uuid>` id its `name` ends with
/// ([`super::deploy::returned_rule_id`], the id deploy records) and the
/// markers of its `text`. `Ok(None)` for a rule whose id is not a `ru_` one,
/// which deploy never records (google-secops-1.0, Scope: ignored); the
/// reason when it has no text `name`, a malformed `ru_` id, or no `text`.
fn marked_of(rule: &Json) -> Result<Option<Marked>, &'static str> {
    let name = rule
        .get("name")
        .and_then(Json::as_str)
        .ok_or("a rule has no `name`")?;
    if !name
        .trim()
        .rsplit('/')
        .next()
        .is_some_and(|id| id.starts_with("ru_"))
    {
        return Ok(None);
    }
    let id = super::deploy::returned_rule_id(rule.get("name"))
        .ok_or("a rule's `name` ends with a malformed ru_ id")?;
    let text = rule
        .get("text")
        .and_then(Json::as_str)
        .ok_or("a rule has no `text`")?;
    Ok(Some(Marked {
        id,
        uuids: meta_uuids(text),
    }))
}

/// One request that failed: Google's HTTP status, `error.status` and
/// `error.message`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApiError {
    /// The HTTP method (`GET`).
    pub method: String,
    /// The path relative to the instance (`rules/ru_…`, `:verifyRuleText`).
    pub path: String,
    /// The HTTP status.
    pub http_status: u16,
    /// Google's `error.status` (`NOT_FOUND`), empty when it names none.
    pub status: String,
    /// Google's `error.message`, or a description of the answer.
    pub message: String,
}

impl std::fmt::Display for ApiError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = format!(
            "{} {}: HTTP {} {}: {}",
            self.method, self.path, self.http_status, self.status, self.message
        );
        f.write_str(text.trim_end_matches([':', ' ']))
    }
}

impl ApiError {
    /// The rule (or its deployment) does not exist.
    pub fn not_found(&self) -> bool {
        self.http_status == 404 || self.status == "NOT_FOUND"
    }

    /// A stale `etag` (`ABORTED`) or another concurrent change.
    pub fn conflict(&self) -> bool {
        self.http_status == 409 || self.status == "ABORTED"
    }

    /// A 5xx.
    pub fn server_error(&self) -> bool {
        self.http_status >= 500
    }

    /// A `DELETE` Google refused: any 4xx but 401, 403, 404 and 429.
    pub fn refused_delete(&self) -> bool {
        (400..500).contains(&self.http_status) && !matches!(self.http_status, 401 | 403 | 404 | 429)
    }

    /// `error.status`, else `HTTP <status>`, then the message.
    pub fn short(&self) -> String {
        let status = if self.status.is_empty() {
            format!("HTTP {}", self.http_status)
        } else {
            self.status.clone()
        };
        format!("{status}: {}", self.message)
    }
}

/// A protobuf `Duration` (`"1800s"`) in seconds.
fn seconds(value: Option<&Json>) -> Option<f64> {
    compile::protobuf_seconds(value)
}

/// The wait an answer names: `Retry-After` ([`parse_retry_after`]), else
/// `RetryInfo.retryDelay` of its body; either honoured at most
/// [`MAX_BACKOFF`] ([`honour`], proved).
pub fn retry_after(
    header: Option<&str>,
    answer: &Answer,
    now: jiff::Timestamp,
) -> Option<Duration> {
    if let Some(wait) = header.and_then(|value| parse_retry_after(value, now)) {
        return Some(wait);
    }
    let body: RetryAnswer = answer.read()?;
    body.error
        .details
        .iter()
        .filter_map(|detail| detail.0.as_ref())
        .filter(|detail| detail.0.kind.as_deref() == Some(RETRY_INFO))
        .find_map(|detail| self::seconds(detail.0.delay.get()))
        .map(|seconds| duration(honour(seconds_nanos(seconds))))
}

/// `seconds` in nanoseconds, rounded as `Duration::from_secs_f64` rounds:
/// none below zero, and `u128::MAX` (more than any wait honoured) past the
/// longest `Duration`.
fn seconds_nanos(seconds: f64) -> u128 {
    Duration::try_from_secs_f64(seconds.max(0.0)).map_or(u128::MAX, nanos)
}

/// What a refused call may carry besides its message: `error.details`.
#[derive(Default, Deserialize)]
struct RetryAnswer {
    #[serde(default, deserialize_with = "object")]
    error: RetryError,
}

/// The `error` of a [`RetryAnswer`].
#[derive(Default, Deserialize)]
struct RetryError {
    /// Each detail an object; anything else names no wait.
    #[serde(default, deserialize_with = "lenient")]
    details: Vec<Lenient<Option<Obj<RetryDetail>>>>,
}

/// One of the `details`: its `@type` and its `retryDelay`.
#[derive(Default, Deserialize)]
struct RetryDetail {
    #[serde(default, rename = "@type", deserialize_with = "lenient")]
    kind: Option<String>,
    #[serde(default, rename = "retryDelay")]
    delay: Member,
}

/// What Google answers to a call it refuses: an `error` object.
#[derive(Default, Deserialize)]
struct Refusal {
    #[serde(default, deserialize_with = "object_or_none")]
    error: Option<ErrorBody>,
}

/// The `error` of a [`Refusal`]: its `status` and its `message`, each as the
/// JSON it is.
#[derive(Default, Deserialize)]
struct ErrorBody {
    #[serde(default)]
    status: Member,
    #[serde(default)]
    message: Member,
}

/// Google's `error.status` and `error.message`, or a description of the
/// answer.
pub fn error_of(answer: &Answer) -> (String, String) {
    let Some(refusal) = answer.read::<Refusal>() else {
        return (
            String::new(),
            answer
                .not_json_detail()
                .unwrap_or_else(|| format!("HTTP {}", answer.status)),
        );
    };
    match refusal.error {
        Some(error) => {
            let said = |member: &Member| {
                member
                    .get()
                    .map(|value| text(&answer.quoted(value)))
                    .unwrap_or_default()
            };
            (said(&error.status), said(&error.message))
        }
        None => (String::new(), format!("HTTP {}", answer.status)),
    }
}

/// A value as text; an empty or `null` one as nothing.
fn text(value: &Json) -> String {
    if value.is_filled() {
        Json::to_text(value)
    } else {
        String::new()
    }
}

/// An answer and its `Retry-After` header.
#[derive(Clone, Debug)]
pub struct Reply {
    /// The answer.
    pub answer: Answer,
    /// Its `Retry-After`, as sent.
    pub retry_after: Option<String>,
}

/// The answer's JSON object; an empty one for any other body.
fn as_object(body: Option<Json>) -> Json {
    match body {
        Some(body @ Json::Object(_)) => body,
        None | Some(_) => Json::Object(opentide_compile::json::Object::new()),
    }
}

/// Sends a request with `send` until it is answered with a status other
/// than 429 (or 503, when `resend_unavailable`), at most [`BACKOFF`]`.len()`
/// resends, waiting between them as the answer names or as [`BACKOFF`] says.
/// The waits run on tokio's clock and stop at cancellation.
///
/// # Errors
///
/// What `send` returns, or [`ConnectorError::Cancelled`].
pub async fn with_waits<F, Fut, E>(
    cancel: &tokio_util::sync::CancellationToken,
    resend_unavailable: bool,
    mut send: F,
) -> Result<Reply, E>
where
    F: FnMut() -> Fut,
    Fut: Future<Output = Result<Reply, E>>,
    E: From<ConnectorError>,
{
    // The sends are `Resends::next`'s, proved: at most `BACKOFF.len()`
    // resends, a 429 resent as a rate limit's refusal (not executed), a 503
    // only when the caller says the request may be repeated. A Retry-After
    // counts against the same budget: a tenant that keeps naming a wait
    // must not hold the run forever.
    let mut sends = Resends::new(RESENDS, 0, resend_unavailable);
    let mut last = None;
    let mut may_have_run = false;
    loop {
        match sends.next(last.take()) {
            Step::Send { last: true } => {
                let mut reply = send().await?;
                reply.answer.earlier_copy_may_have_run |= may_have_run;
                return Ok(reply);
            }
            Step::Send { last: false } => {
                let mut reply = send().await?;
                let status = reply.answer.status;
                reply.answer.earlier_copy_may_have_run |= may_have_run;
                may_have_run |= crate::retry::answer_may_have_run(status);
                if status != 429 && !(resend_unavailable && status == 503) {
                    return Ok(reply);
                }
                let wait = retry_after(
                    reply.retry_after.as_deref(),
                    &reply.answer,
                    jiff::Timestamp::now(),
                )
                .or_else(|| BACKOFF.get(sends.retried() as usize).copied())
                .unwrap_or(MAX_BACKOFF);
                let asked = Some(nanos(wait));
                let ended = if status == 429 {
                    Ended::RateLimited { retry_after: asked }
                } else {
                    Ended::Answer {
                        status,
                        retry_after: asked,
                    }
                };
                last = Some((ended, reply));
            }
            Step::Wait(wait) => tokio::select! {
                () = cancel.cancelled() => return Err(ConnectorError::Cancelled.into()),
                () = tokio::time::sleep(duration(wait)) => {}
            },
            Step::Stop(reply) => return Ok(reply),
        }
    }
}

/// What failed: one request ([`Failure::Api`]), or the tenant.
#[derive(Debug)]
pub enum Failure {
    /// Google answered with an error.
    Api(ApiError),
    /// The tenant refused the credentials or could not be reached, or the
    /// run was cancelled: under Google SecOps's code when the failure names
    /// one ([`TENANT_UNAUTHORIZED`], `google_secops_credentials_missing`).
    Tenant(CodedError),
}

impl From<CodedError> for Failure {
    fn from(error: CodedError) -> Self {
        Self::Tenant(error)
    }
}

impl From<ConnectorError> for Failure {
    fn from(error: ConnectorError) -> Self {
        Self::Tenant(error.into())
    }
}

impl From<ApiError> for Failure {
    fn from(error: ApiError) -> Self {
        Self::Api(error)
    }
}

/// One instance's client.
#[derive(Clone, Copy, Debug)]
pub struct Client<'a> {
    cx: TenantContext<'a>,
    auth: &'a Authorizer,
    endpoint: &'a str,
    instance: &'a str,
}

impl<'a> Client<'a> {
    /// The client of the instance resource `instance` at `endpoint`.
    pub fn new(
        cx: TenantContext<'a>,
        auth: &'a Authorizer,
        endpoint: &'a str,
        instance: &'a str,
    ) -> Self {
        Self {
            cx,
            auth,
            endpoint,
            instance,
        }
    }

    /// The instance resource.
    pub fn instance(&self) -> &str {
        self.instance
    }

    pub(crate) fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    /// Sends one request once, with a fresh token.
    async fn send_once(&self, request: &Request, body: Option<&[u8]>) -> Result<Reply, CodedError> {
        let headers = self.auth.headers(self.cx).await?;
        let mut url = format!("{}{}", self.endpoint.trim_end_matches('/'), request.path);
        if !request.query.is_empty() {
            url.push('?');
            url.push_str(
                &url::form_urlencoded::Serializer::new(String::new())
                    .extend_pairs(
                        request
                            .query
                            .iter()
                            .map(|(key, value)| (*key, value.as_str())),
                    )
                    .finish(),
            );
        }
        let mut builder = self
            .cx
            .http
            .request(
                crate::transport::Method::from_bytes(request.method.as_bytes())
                    .unwrap_or(crate::transport::Method::GET),
                &url,
            )
            .header("Accept", "application/json");
        if request.path.ends_with(":verifyRuleText") {
            // A rule's check writes nothing (`HttpClient::writes_taken`).
            builder = builder.read_only();
        }
        for (name, value) in headers {
            // The bearer token is a credential, marked so its echo is masked
            // (#2793); the quota project is an identifier.
            builder = if name.eq_ignore_ascii_case("authorization") {
                builder.secret_header(name, value)
            } else {
                builder.header(name, value)
            };
        }
        if let Some(body) = body {
            builder = builder
                .header("Content-Type", "application/json")
                .body(body.to_vec());
        }
        let built = builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message: error.describe(),
        })?;
        let credentials = crate::answer::Credentials::of(&built);
        let started = Instant::now();
        let response = self.cx.http.send(built, self.cx.cancel).await?;
        let elapsed = started.elapsed();
        let status = response.status().as_u16();
        let header = |name: crate::transport::HeaderName| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let content_type = header(crate::transport::header::CONTENT_TYPE);
        let retry_after = header(crate::transport::header::RETRY_AFTER);
        let body = self.cx.http.bytes(response, self.cx.cancel).await?;
        Ok(Reply {
            answer: Answer::new(status, content_type, body, elapsed, &credentials),
            retry_after,
        })
    }

    /// A rule id no path segment can carry (empty, `.` or `..`): the request
    /// is refused, as one the tenant refused, and never sent.
    fn unsendable(&self, error: opentide_compile::path::NotASegment) -> Failure {
        ConnectorError::Refused {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message: error.to_string(),
            detail: None,
            // Never sent: the tenant answered nothing.
            status: None,
        }
        .into()
    }

    /// Sends `request` and returns its JSON answer: the waits on 429 (and
    /// 503 with `resend_unavailable`), 401 and 403 as the tenant's refusal,
    /// any other error as an [`ApiError`].
    ///
    /// # Errors
    ///
    /// [`Failure::Tenant`] for a refusal or a request that got no answer,
    /// [`Failure::Api`] for an error answer.
    pub async fn request(
        &self,
        request: &Request,
        resend_unavailable: bool,
    ) -> Result<Json, Failure> {
        let answer = self.answer(request, resend_unavailable, &mut false).await?;
        Ok(as_object(answer))
    }

    /// [`Client::request`], with the 2xx answer's body as Google wrote it:
    /// `None` when it is empty, any JSON value as it is. *earlier* becomes
    /// whether an earlier copy of the request may have run
    /// ([`Answer::earlier_copy_may_have_run`]), an error answer's included.
    async fn answer(
        &self,
        request: &Request,
        resend_unavailable: bool,
        earlier: &mut bool,
    ) -> Result<Option<Json>, Failure> {
        let body = request
            .body
            .as_ref()
            .map(serde_json::to_vec)
            .transpose()
            .map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: error.to_string(),
            })?;
        let reply = with_waits(self.cx.cancel, resend_unavailable, || {
            self.send_once(request, body.as_deref())
        })
        .await?;
        let answer = reply.answer;
        *earlier = answer.earlier_copy_may_have_run;
        let relative = request
            .path
            .strip_prefix(&format!("/v1/{}", self.instance))
            .map(|path| path.trim_start_matches('/'))
            .unwrap_or(&request.path)
            .to_owned();
        if crate::error::refuses_credential(answer.status) {
            let (status, message) = error_of(&answer);
            let status = if status.is_empty() {
                String::new()
            } else {
                format!(" {status}")
            };
            return Err(Failure::Tenant(CodedError::new(
                TENANT_UNAUTHORIZED,
                ConnectorError::Authentication {
                    platform: PLATFORM.to_owned(),
                    tenant: self.tenant().to_owned(),
                    message: format!(
                        "{TENANT_UNAUTHORIZED}: tenant {} refused the request (HTTP {}{status}): \
                         {message}",
                        self.tenant(),
                        answer.status
                    ),
                    detail: None,
                    status: Some(answer.status),
                },
            )));
        }
        let failed = |status: String, message: String| ApiError {
            method: request.method.to_owned(),
            path: relative.clone(),
            http_status: answer.status,
            status,
            message,
        };
        if answer.status >= 300 {
            let (status, message) = error_of(&answer);
            return Err(Failure::Api(failed(status, message)));
        }
        if answer.body.is_empty() {
            return Ok(None);
        }
        match answer.json() {
            Some(body) => Ok(Some(body)),
            None => Err(Failure::Api(failed(
                String::new(),
                answer
                    .not_json_detail()
                    .unwrap_or_else(|| "the answer is not JSON".to_owned()),
            ))),
        }
    }

    /// `POST :verifyRuleText`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn verify(&self, text: &str) -> Result<VerifyOutcome, Failure> {
        self.request(&compile::verify_request(self.instance, text), true)
            .await
            .map(|answer| VerifyOutcome::from_json(&answer))
    }

    /// `POST rules`, never resent after a 5xx: the rule may have been
    /// created. A 429 is resent: Google did not execute it.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn create(&self, text: &str, scope: Option<&str>) -> Result<Json, Failure> {
        self.request(&compile::create_request(self.instance, text, scope), false)
            .await
    }

    /// `GET rules/<id>?view=FULL`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn get_rule(&self, rule_id: &str) -> Result<Json, Failure> {
        self.request(
            &compile::get_rule_request(self.instance, rule_id)
                .map_err(|error| self.unsendable(error))?,
            true,
        )
        .await
    }

    /// `PATCH rules/<id>?updateMask=text`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn update_text(
        &self,
        rule_id: &str,
        text: &str,
        etag: Option<&str>,
    ) -> Result<Json, Failure> {
        self.request(
            &compile::update_text_request(self.instance, rule_id, text, etag)
                .map_err(|error| self.unsendable(error))?,
            true,
        )
        .await
    }

    /// `PATCH rules/<id>?updateMask=scope`; an empty `scope` makes the rule
    /// global.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn update_scope(
        &self,
        rule_id: &str,
        scope: &str,
        etag: Option<&str>,
    ) -> Result<Json, Failure> {
        self.request(
            &compile::update_scope_request(self.instance, rule_id, scope, etag)
                .map_err(|error| self.unsendable(error))?,
            true,
        )
        .await
    }

    /// `GET rules/<id>/deployment`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn get_deployment(&self, rule_id: &str) -> Result<Json, Failure> {
        self.request(
            &compile::get_deployment_request(self.instance, rule_id)
                .map_err(|error| self.unsendable(error))?,
            true,
        )
        .await
    }

    /// `PATCH rules/<id>/deployment?updateMask=<mask>`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn update_deployment(
        &self,
        rule_id: &str,
        state: &RunState,
    ) -> Result<Json, Failure> {
        self.request(
            &compile::deployment_request(self.instance, rule_id, state)
                .map_err(|error| self.unsendable(error))?,
            true,
        )
        .await
    }

    /// `PATCH rules/<id>/deployment?updateMask=archived`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn set_archived(&self, rule_id: &str, archived: bool) -> Result<Json, Failure> {
        self.request(
            &compile::archived_request(self.instance, rule_id, archived)
                .map_err(|error| self.unsendable(error))?,
            true,
        )
        .await
    }

    /// `DELETE rules/<id>` of the rule *permit* is for, never with `force`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn delete(&self, permit: DeletePermit) -> Result<Json, Failure> {
        self.delete_noting(permit, &mut false).await
    }

    /// [`Client::delete`]; *earlier* becomes whether an earlier copy of the
    /// `DELETE` may have run: a `NOT_FOUND` may then be that copy's work.
    pub(super) async fn delete_noting(
        &self,
        permit: DeletePermit,
        earlier: &mut bool,
    ) -> Result<Json, Failure> {
        let rule_id = permit.spend();
        let request = compile::delete_request(self.instance, &rule_id)
            .map_err(|error| self.unsendable(error))?;
        Ok(as_object(self.answer(&request, true, earlier).await?))
    }

    /// Whether the instance's rule list (`GET rules?pageSize=1000`, every
    /// page, the probe's listing) names the rule *rule_id*: a rule whose
    /// `name` ends in `/rules/<rule_id>`. A list that answers proves the
    /// project, the location and the instance (#3849).
    ///
    /// # Errors
    ///
    /// As [`Client::request`]; a page that is not a JSON object (an empty
    /// body, a `204`, a list), a page that is not a list of named rules, a
    /// page token seen before on this listing, or more than [`LIST_PAGES`]
    /// pages, as an [`ApiError`] of that page's `200`.
    pub async fn rule_listed(&self, rule_id: &str) -> Result<bool, Failure> {
        self.walk_rules(None, |rule| {
            let Some(name) = rule.get("name").and_then(Json::as_str) else {
                return Err("a rule has no `name`");
            };
            Ok(names_rule(name, rule_id))
        })
        .await
    }

    /// Every rule of the instance's list (`GET rules?view=FULL&pageSize=1000`,
    /// every page) as its vendor id and the opentide markers its text's
    /// `meta:` carries ([`meta_uuids`]). A rule whose id is not a `ru_` one is
    /// left out; one without a text `name`, with a malformed `ru_` id, or
    /// without a `text` fails the listing.
    ///
    /// # Errors
    ///
    /// As [`Client::rule_listed`]: a failed or unreadable page, a repeated
    /// page token, more than [`LIST_PAGES`] pages.
    pub async fn list_marked(&self) -> Result<Vec<Marked>, Failure> {
        let mut found = Vec::new();
        self.walk_rules(Some("FULL"), |rule| {
            found.extend(marked_of(rule)?);
            Ok(false)
        })
        .await?;
        Ok(found)
    }

    /// Reads the rule list page by page, handing each rule to `visit`
    /// until it answers `Ok(true)` (the walk then ends with `true`); an
    /// `Err(why)` is an unreadable list. `false`: every page was read.
    async fn walk_rules(
        &self,
        view: Option<&str>,
        mut visit: impl FnMut(&Json) -> Result<bool, &'static str>,
    ) -> Result<bool, Failure> {
        let mut token: Option<String> = None;
        let mut seen = std::collections::HashSet::new();
        let unreadable = |why: &str| {
            Failure::Api(ApiError {
                method: "GET".to_owned(),
                path: "rules".to_owned(),
                http_status: 200,
                status: String::new(),
                message: format!("the rule list cannot be read: {why}"),
            })
        };
        for _ in 0..LIST_PAGES {
            let mut query = Vec::new();
            if let Some(view) = view {
                query.push(("view", view.to_owned()));
            }
            query.push(("pageSize", LIST_PAGE_SIZE.to_owned()));
            if let Some(token) = &token {
                query.push(("pageToken", token.clone()));
            }
            let request = Request {
                method: "GET",
                path: format!("/v1/{}/rules", self.instance),
                query,
                body: None,
            };
            // Only a JSON object is a page: Google leaves `rules` out of
            // an empty one (`{}`), but an empty body, a `204` or another
            // JSON value is not the Chronicle API's list.
            let Some(page @ Json::Object(_)) = self.answer(&request, true, &mut false).await?
            else {
                return Err(unreadable("a page is not a JSON object"));
            };
            let rules = match page.get("rules") {
                None => &[][..],
                Some(Json::Array(rules)) => rules.as_slice(),
                Some(_) => return Err(unreadable("`rules` is not a list")),
            };
            for rule in rules {
                if visit(rule).map_err(unreadable)? {
                    return Ok(true);
                }
            }
            let next = match page.get("nextPageToken") {
                None | Some(Json::Null) => None,
                Some(Json::Str(next)) if next.is_empty() => None,
                Some(Json::Str(next)) => Some(next.clone()),
                Some(_) => return Err(unreadable("`nextPageToken` is not text")),
            };
            match next {
                None => return Ok(false),
                Some(next) if !seen.insert(next.clone()) => {
                    return Err(unreadable("the next page token repeats"));
                }
                next => token = next,
            }
        }
        Err(unreadable(&format!(
            "it holds more than {LIST_PAGES} pages"
        )))
    }

    /// `GET :udmSearch`.
    ///
    /// # Errors
    ///
    /// As [`Client::request`].
    pub async fn udm_search(
        &self,
        params: &[(&'static str, String)],
    ) -> Result<UdmSearch, Failure> {
        let answer = self
            .request(&compile::udm_search_request(self.instance, params), true)
            .await?;
        // Google's JSON leaves out an empty field, so `{}` is a search that
        // found nothing (assumed, from the protocol buffers JSON mapping);
        // an object of other members is no search answer.
        let shaped = answer.get("events").is_none_or(|events| {
            events.as_object().is_some_and(|events| {
                events.get("events").is_none_or(|rows| {
                    rows.as_array()
                        .is_some_and(|rows| rows.iter().all(|row| row.as_object().is_some()))
                })
            })
        });
        let answered = shaped
            && answer.as_object().is_some_and(|members| {
                members.is_empty()
                    || ["events", "stats", "moreDataAvailable"]
                        .iter()
                        .any(|member| members.contains_key(*member))
            });
        if !answered {
            return Err(Failure::Api(ApiError {
                method: "GET".to_owned(),
                path: ":udmSearch".to_owned(),
                http_status: 200,
                status: String::new(),
                message: "the answer holds no search result".to_owned(),
            }));
        }
        Ok(UdmSearch::from_json(&answer))
    }
}

#[cfg(test)]
mod tests {
    const U: &str = "00000000-0000-4000-8003-000000000051";

    fn rule_with(meta: &str, rest: &str) -> String {
        format!("rule r {{\n  meta:\n{meta}\n  events:\n{rest}\n  condition:\n    $e\n}}\n")
    }

    #[test]
    fn a_meta_marker_is_found_with_any_spacing() {
        use super::meta_uuids;
        let line = |l: &str| rule_with(l, "    $e.x = \"1\"");
        let want = vec![U.to_owned()];
        assert_eq!(
            meta_uuids(&line(&format!("    opentide_uuid = \"{U}\""))),
            want
        );
        assert_eq!(
            meta_uuids(&line(&format!("    opentide_uuid=\"{U}\""))),
            want
        );
        assert_eq!(
            meta_uuids(&line(&format!("\topentide_uuid  =  \"{U}\"  "))),
            want
        );
        let hex = "abcdef01-0000-4000-8003-00000000000b";
        let upper = hex.to_ascii_uppercase();
        // Compared exactly: an upper-case value stays upper case.
        assert_eq!(
            meta_uuids(&line(&format!("    opentide_uuid = \"{upper}\""))),
            vec![upper.clone()]
        );
        assert_ne!(upper, hex);
        let crlf = line(&format!("    opentide_uuid = \"{U}\"")).replace('\n', "\r\n");
        assert_eq!(meta_uuids(&crlf), want);
    }

    #[test]
    fn a_marker_in_a_block_comment_is_not_one() {
        use super::meta_uuids;
        let ev = "    $e.x = \"1\"";
        let none = Vec::<String>::new();
        for meta in [
            format!("    /* opentide_uuid = \"{U}\" */"),
            format!("    /*\n    opentide_uuid = \"{U}\"\n    */"),
            format!("    /* a ** b\n    opentide_uuid = \"{U}\"\n    **/"),
            format!("    /*\n    opentide_uuid = \"{U}\""),
            format!("    opentide_/**/uuid = \"{U}\""),
            // A `/` alone does not close the block.
            format!("    /* a / b\n    opentide_uuid = \"{U}\"\n    */"),
            // A `//` comment ends with its line.
            format!("    // note\n    /*\n    opentide_uuid = \"{U}\"\n    */"),
            // An unclosed string ends with its line.
            format!("    a = \"open\n    /*\n    opentide_uuid = \"{U}\"\n    */"),
        ] {
            assert_eq!(meta_uuids(&rule_with(&meta, ev)), none, "{meta}");
        }
        let want = vec![U.to_owned()];
        for meta in [
            // A closed block before or after the marker leaves it a marker.
            format!("    /* note */ opentide_uuid = \"{U}\""),
            format!("    opentide_uuid = \"{U}\" /* note */"),
            format!("    /* one\n    two */\n    opentide_uuid = \"{U}\""),
            // A `/*` inside a string or after `//` opens nothing.
            format!("    description = \"a /* b\"\n    opentide_uuid = \"{U}\""),
            format!("    description = \"a \\\" /* b\"\n    opentide_uuid = \"{U}\""),
            format!("    // see /*\n    opentide_uuid = \"{U}\""),
            // The block keeps its line breaks: the marker stays on a line of
            // its own.
            format!("    a = \"b\" /* c\n    */ opentide_uuid = \"{U}\""),
        ] {
            assert_eq!(meta_uuids(&rule_with(&meta, ev)), want, "{meta}");
        }
    }

    #[test]
    fn setup_and_export_end_the_meta_section() {
        use super::meta_uuids;
        for section in ["setup:", "export:"] {
            let text = format!(
                "rule r {{\n  meta:\n    a = \"b\"\n  {section}\n    opentide_uuid = \"{U}\"\n  condition:\n    $e\n}}\n"
            );
            assert_eq!(meta_uuids(&text), Vec::<String>::new(), "{section}");
        }
    }

    #[test]
    fn two_meta_entries_are_both_markers_in_order() {
        use super::meta_uuids;
        let other = "00000000-0000-4000-8003-000000000052";
        let meta = format!(
            "    opentide_uuid = \"{U}\"\n    severity = \"High\"\n    opentide_uuid = \"{other}\""
        );
        assert_eq!(
            meta_uuids(&rule_with(&meta, "    $e.x = \"1\"")),
            vec![U.to_owned(), other.to_owned()]
        );
    }

    #[test]
    fn what_is_not_a_meta_marker_is_not_one() {
        use super::meta_uuids;
        let none = Vec::<String>::new();
        let ev = "    $e.x = \"1\"";
        for meta in [
            format!("    opentide_uuid_old = \"{U}\""),
            format!("    my_opentide_uuid = \"{U}\""),
            format!("    opentide_uuid = \"{U}x\""),
            format!("    opentide_uuid = \"x{U}\""),
            format!("    opentide_uuid = \" {U}\""),
            format!("    opentide_uuid = \"{}\"", U.trim_start_matches('0')),
            format!("    opentide_uuid = {U}"),
            format!("    opentide_uuid = \"{U}"),
            "    opentide_uuid".to_owned(),
            format!("    description = \"copy of {U}\""),
            format!("    description = \"opentide_uuid = \\\"{U}\\\"\""),
            format!("    // opentide_uuid = \"{U}\""),
        ] {
            assert_eq!(meta_uuids(&rule_with(&meta, ev)), none, "{meta}");
        }
        // In another section, whatever it says.
        let text = rule_with(
            "    severity = \"High\"",
            &format!("    opentide_uuid = \"{U}\""),
        );
        assert_eq!(meta_uuids(&text), none);
        let text = format!(
            "rule r {{\n  events:\n    opentide_uuid = \"{U}\"\n  meta:\n    severity = \"x\"\n  \
             condition:\n    opentide_uuid = \"{U}\"\n}}\n"
        );
        assert_eq!(meta_uuids(&text), none);
        assert_eq!(meta_uuids(""), none);
        // Meta after the other sections, each header ends it.
        for header in ["match:", "outcome:", "condition:", "options:"] {
            let text = format!(
                "rule r {{\n  meta:\n    a = \"b\"\n  {header}\n    opentide_uuid = \"{U}\"\n}}\n"
            );
            assert_eq!(meta_uuids(&text), none, "{header}");
        }
    }

    #[test]
    fn a_listed_rule_is_its_ru_id_and_its_text_markers() {
        use super::{Marked, marked_of};
        use opentide_compile::Json;
        let rule = |v: serde_json::Value| -> Json { serde_json::from_value(v).unwrap() };
        let text = rule_with(&format!("    opentide_uuid = \"{U}\""), "    $e.x = \"1\"");
        assert_eq!(
            marked_of(&rule(
                serde_json::json!({"name": "projects/p/rules/ru_00000000-0000-4000-8000-0000000000a1", "text": text})
            )),
            Ok(Some(Marked {
                id: "ru_00000000-0000-4000-8000-0000000000a1".into(),
                uuids: vec![U.into()]
            }))
        );
        assert_eq!(
            marked_of(&rule(
                serde_json::json!({"name": " ru_00000000-0000-4000-8000-0000000000a2 ", "text": "rule r {}"})
            )),
            Ok(Some(Marked {
                id: "ru_00000000-0000-4000-8000-0000000000a2".into(),
                uuids: vec![]
            }))
        );
        let no_name = Err("a rule has no `name`");
        let malformed = Err("a rule's `name` ends with a malformed ru_ id");
        let no_text = Err("a rule has no `text`");
        assert_eq!(marked_of(&rule(serde_json::json!({"text": text}))), no_name);
        assert_eq!(
            marked_of(&rule(serde_json::json!({"name": 5, "text": text}))),
            no_name
        );
        assert_eq!(marked_of(&rule(serde_json::json!("ru_1"))), no_name);
        // An id that is not a ru_ one is no rule deploy records: left out
        // (google-secops-1.0, Scope), whatever its text, even none.
        for other in [
            "projects/p/rules/",
            "projects/p/rules/curated_1",
            "projects/p/rules/00000000-0000-4000-8000-0000000000a1",
        ] {
            assert_eq!(
                marked_of(&rule(serde_json::json!({"name": other, "text": text}))),
                Ok(None),
                "{other}"
            );
            assert_eq!(
                marked_of(&rule(serde_json::json!({"name": other}))),
                Ok(None),
                "{other}"
            );
        }
        assert_eq!(
            marked_of(&rule(
                serde_json::json!({"name": "a/ru_00000000-0000-4000-8000-0000000000a1"})
            )),
            no_text
        );
        assert_eq!(
            marked_of(&rule(
                serde_json::json!({"name": "a/ru_00000000-0000-4000-8000-0000000000a1", "text": 3})
            )),
            no_text
        );
        // A ru_ id that is not the ru_<uuid> deploy records fails.
        for broken in [
            "a/ru_1",
            "a/ru_",
            "a/ru_00000000-0000-4000-8000-0000000000A1",
        ] {
            assert_eq!(
                marked_of(&rule(serde_json::json!({"name": broken, "text": text}))),
                malformed,
                "{broken}"
            );
        }
    }

    /// A rule resource name is a rule's when it ends in `/rules/<id>`: not
    /// a longer id, not the id elsewhere, never an empty id.
    #[test]
    fn a_name_is_a_rules_when_it_ends_in_its_rules_segment() {
        use super::names_rule;
        let id = "ru_1";
        assert!(names_rule(
            "projects/p/locations/l/instances/i/rules/ru_1",
            id
        ));
        assert!(names_rule("/rules/ru_1", id));
        for name in [
            "projects/p/locations/l/instances/i/rules/xru_1",
            "projects/p/locations/l/instances/i/rules/ru_10",
            "projects/p/locations/l/instances/i/ru_1",
            "rules/ru_1",
            "ru_1",
            "",
        ] {
            assert!(!names_rule(name, id), "{name}");
        }
        assert!(!names_rule("projects/p/rules/", ""));
    }

    #[test]
    fn an_error_message_does_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let answer = answer_to_bearer(&format!(
            r#"{{"error":{{"status":"X","message":"bad {TEST_BEARER}"}}}}"#
        ));
        assert_eq!(error_of(&answer).1, "bad ***");
    }

    #[test]
    fn an_error_is_the_status_and_message_of_its_object() {
        use super::error_of;
        let said = |status: u16, body: &str| {
            error_of(&crate::answer::Answer {
                earlier_copy_may_have_run: false,
                status,
                content_type: Some("application/json".to_owned()),
                body: body.as_bytes().to_vec(),
                elapsed: std::time::Duration::ZERO,
                credentials: crate::answer::Credentials::default(),
            })
        };
        let pair = |status: &str, message: &str| (status.to_owned(), message.to_owned());
        for (body, expected) in [
            (
                r#"{"error":{"status":"NOT_FOUND","message":"no rule"}}"#,
                pair("NOT_FOUND", "no rule"),
            ),
            (r#"{"error":{"status":"","message":"m"}}"#, pair("", "m")),
            (r#"{"error":{"status":null,"message":null}}"#, pair("", "")),
            (
                r#"{"error":{"status":7,"message":["a",1]}}"#,
                pair("7", r#"["a",1]"#),
            ),
            (r#"{"error":{"status":[],"message":{}}}"#, pair("", "")),
            (r#"{"error":{"status":false}}"#, pair("false", "")),
            (r#"{"error":{"code":404}}"#, pair("", "")),
            (r#"{"error":{}}"#, pair("", "")),
        ] {
            assert_eq!(said(404, body), expected, "{body}");
        }
        // An error that is no object, no error at all, or a body that is no object:
        // the status line.
        for body in [
            r#"{"error":"boom"}"#,
            r#"{"error":null}"#,
            r#"{"error":[{"status":"X"}]}"#,
            r#"{"error":7}"#,
            "{}",
            "[1]",
            "null",
            "7",
            r#""x""#,
        ] {
            assert_eq!(said(503, body), pair("", "HTTP 503"), "{body}");
        }
        // Not JSON: described by its page.
        for body in ["", "<html>", r#"{"error":{}} x"#] {
            let (status, message) = said(502, body);
            assert!(status.is_empty() && !message.is_empty(), "{body}");
        }
    }

    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use tokio_util::sync::CancellationToken;

    use super::*;

    fn reply(status: u16, retry_after: Option<&str>, body: &str) -> Reply {
        Reply {
            answer: Answer {
                earlier_copy_may_have_run: false,
                status,
                content_type: Some("application/json".to_owned()),
                body: body.as_bytes().to_vec(),
                elapsed: Duration::ZERO,
                credentials: crate::answer::Credentials::default(),
            },
            retry_after: retry_after.map(str::to_owned),
        }
    }

    /// Sends the answers in order, counting the sends.
    async fn run(
        answers: Vec<Reply>,
        resend_unavailable: bool,
    ) -> (Result<Reply, ConnectorError>, usize, Duration) {
        let sent = Arc::new(AtomicUsize::new(0));
        let cancel = CancellationToken::new();
        let started = tokio::time::Instant::now();
        let outcome = with_waits(&cancel, resend_unavailable, || {
            let index = sent.fetch_add(1, Ordering::SeqCst);
            let answer = answers[index.min(answers.len() - 1)].clone();
            async move { Ok(answer) }
        })
        .await;
        (outcome, sent.load(Ordering::SeqCst), started.elapsed())
    }

    #[tokio::test(start_paused = true)]
    async fn without_a_named_wait_the_backoff_is_5_15_60_then_the_answer() {
        let (outcome, sent, waited) = run(vec![reply(429, None, "{}")], false).await;
        assert_eq!(outcome.unwrap().answer.status, 429);
        assert_eq!(sent, 4);
        assert_eq!(waited, Duration::from_secs(80));
    }

    #[tokio::test(start_paused = true)]
    async fn retry_after_then_retry_info_are_honoured_and_capped() {
        let info = r#"{"error": {"details": [
            {"@type": "type.googleapis.com/google.rpc.Other"},
            {"@type": "type.googleapis.com/google.rpc.RetryInfo", "retryDelay": "2.5s"}]}}"#;
        let (outcome, sent, waited) = run(
            vec![
                reply(503, Some("7"), "{}"),
                reply(429, None, info),
                reply(429, Some("999"), "{}"),
                reply(200, None, "{}"),
            ],
            true,
        )
        .await;
        assert_eq!(outcome.unwrap().answer.status, 200);
        assert_eq!(sent, 4);
        assert_eq!(waited, Duration::from_millis(7_000 + 2_500 + 120_000));
    }

    /// Only a 429, and a 503 when the caller allows it, is resent: any other
    /// answer, a gateway's 502 included, is the answer, even from a call
    /// that may be repeated (the retry policy calls a 502 transient, but
    /// this client does not resend it).
    #[tokio::test(start_paused = true)]
    async fn a_repeatable_call_is_not_resent_after_a_502() {
        for status in [408, 502, 504] {
            let (outcome, sent, waited) = run(vec![reply(status, None, "{}")], true).await;
            assert_eq!(outcome.unwrap().answer.status, status);
            assert_eq!(sent, 1, "{status}");
            assert_eq!(waited, Duration::ZERO, "{status}");
        }
    }

    #[tokio::test(start_paused = true)]
    async fn a_create_is_not_resent_after_a_503() {
        let (outcome, sent, waited) = run(vec![reply(503, None, "{}")], false).await;
        assert_eq!(outcome.unwrap().answer.status, 503);
        assert_eq!(sent, 1);
        assert_eq!(waited, Duration::ZERO);
    }

    #[tokio::test(start_paused = true)]
    async fn cancellation_stops_a_wait() {
        let cancel = CancellationToken::new();
        let stop = cancel.clone();
        let waiting = with_waits(&cancel, false, || async {
            Ok(reply(429, Some("60"), "{}"))
        });
        let canceller = async move {
            tokio::time::sleep(Duration::from_secs(1)).await;
            stop.cancel();
        };
        let (outcome, ()) = tokio::join!(waiting, canceller);
        assert!(matches!(outcome, Err(ConnectorError::Cancelled)));
    }

    fn answer_of(body: &str) -> crate::answer::Answer {
        crate::answer::Answer {
            earlier_copy_may_have_run: false,
            status: 429,
            content_type: Some("application/json".to_owned()),
            body: body.as_bytes().to_vec(),
            elapsed: std::time::Duration::ZERO,
            credentials: crate::answer::Credentials::default(),
        }
    }

    #[test]
    fn retry_after_values() {
        let now: jiff::Timestamp = "2026-11-11T12:00:00Z".parse().unwrap_or_default();
        assert_eq!(
            retry_after(Some(" 7 "), &answer_of(""), now),
            Some(Duration::from_secs(7))
        );
        assert_eq!(
            retry_after(Some("3600"), &answer_of(""), now),
            Some(MAX_BACKOFF)
        );
        assert_eq!(retry_after(Some("-3"), &answer_of(""), now), None);
        assert_eq!(
            retry_after(Some("Wed, 11 Nov 2026 12:00:30 GMT"), &answer_of(""), now),
            Some(Duration::from_secs(30))
        );
        assert_eq!(retry_after(None, &answer_of("null"), now), None);
        let body = answer_of(
            r#"{"error": {"details": [{"@type": "type.googleapis.com/google.rpc.RetryInfo",
                "retryDelay": "900s"}]}}"#,
        );
        assert_eq!(retry_after(Some("soon"), &body, now), Some(MAX_BACKOFF));
    }

    #[test]
    fn a_wait_is_read_from_odd_details_as_it_always_was() {
        let now: jiff::Timestamp = "2026-11-11T12:00:00Z".parse().unwrap_or_default();
        let wait = |body: &str| retry_after(None, &answer_of(body), now);
        let info = r#"{"@type":"type.googleapis.com/google.rpc.RetryInfo","retryDelay":"2.5s"}"#;
        assert_eq!(
            wait(&format!(r#"{{"error":{{"details":[{info}]}}}}"#)),
            Some(Duration::from_millis(2500))
        );
        // The first detail that names a usable wait; others are passed over.
        assert_eq!(
            wait(&format!(
                r#"{{"error":{{"details":[null,7,"x",{{"@type":"other","retryDelay":"9s"}},
                    {{"@type":"type.googleapis.com/google.rpc.RetryInfo","retryDelay":9}},
                    {{"@type":"type.googleapis.com/google.rpc.RetryInfo"}},{info}]}}}}"#
            )),
            Some(Duration::from_millis(2500))
        );
        for body in [
            "[]",
            "7",
            r#"{"error":"x"}"#,
            r#"{"error":{"details":{"@type":"type.googleapis.com/google.rpc.RetryInfo","retryDelay":"1s"}}}"#,
            r#"{"error":{"details":[{"@type":5,"retryDelay":"1s"}]}}"#,
            r#"{"error":{"details":[{"@type":"type.googleapis.com/google.rpc.RetryInfo","retryDelay":"1m"}]}}"#,
        ] {
            assert_eq!(wait(body), None, "{body}");
        }
    }

    #[test]
    fn api_errors_display_the_request_status_and_message() {
        let error = ApiError {
            method: "DELETE".to_owned(),
            path: "rules/ru_1".to_owned(),
            http_status: 400,
            status: "FAILED_PRECONDITION".to_owned(),
            message: "has detections".to_owned(),
        };
        assert_eq!(
            error.to_string(),
            "DELETE rules/ru_1: HTTP 400 FAILED_PRECONDITION: has detections"
        );
        assert!(error.refused_delete() && !error.not_found() && !error.conflict());
        assert_eq!(error.short(), "FAILED_PRECONDITION: has detections");
        let bare = ApiError {
            status: String::new(),
            message: String::new(),
            http_status: 409,
            ..error
        };
        assert_eq!(bare.to_string(), "DELETE rules/ru_1: HTTP 409");
        assert!(bare.conflict() && bare.refused_delete());
        assert_eq!(bare.short(), "HTTP 409: ");
        let answer = reply(
            404,
            None,
            r#"{"error": {"status": "NOT_FOUND", "message": "gone"}}"#,
        );
        assert_eq!(
            error_of(&answer.answer),
            ("NOT_FOUND".to_owned(), "gone".to_owned())
        );
        let answer = reply(500, None, r#"[1]"#);
        assert_eq!(
            error_of(&answer.answer),
            (String::new(), "HTTP 500".to_owned())
        );
    }
}
