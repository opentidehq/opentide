//! CrowdStrike Falcon (UC-4.2, #832): the correlation rules a deploy sends
//! and the Next-Gen SIEM (LogScale) query jobs `opentide query` runs.
//!
//! A deploy sends one request per rule: create, update or delete, each on
//! the tenant's OAuth2 client-credentials token (the first rule signs in).
//! A query starts a query job, polls it until it is done, and stops it
//! (`DELETE`) when it outlives the request's timeout or is cancelled
//! ([`Session::search`]). CrowdStrike has no live validation: the platform
//! has no [`crate::connector::LiveValidator`] (`supported: false`).
//!
//! The token comes from the cloud's own OAuth2 endpoint
//! (`<api>/oauth2/token`), never Entra ID's, and is kept in the platform's
//! [`TokenCache`] until five minutes before its `expires_in`, for deploys
//! and searches alike; a `401` gets one new token and one resend.
//!
//! The rule bodies are `opentide-compile`'s (`crowdstrike::compile`), as
//! bytes: a create's correlation rule, an update's (or a disable's) one-rule
//! list with the id.

use std::sync::Arc;
use std::time::Duration;

use crate::segment::seg;
use opentide_compile::Json;
use opentide_compile::json::Object;
use serde::Deserialize;
use serde::de::DeserializeOwned;
use tokio_util::sync::CancellationToken;

use crate::Secret;
use crate::answer::Answer;
use crate::connector::{
    BoxFuture, DeployOutcome, DeployRequest, Deployer, Operation, Platform, Prober, QueryOutcome,
    QueryRequest, QueryRunner, Row, TenantContext, columns_of, flatten, probe_verdict,
};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::reply::{Lenient, Member, Obj, lenient};
use crate::retry::RetryPolicy;
use crate::token::{Issued, TokenCache, lifetime};

/// The platform's identifier.
pub const PLATFORM: &str = "crowdstrike";

/// The repository a search reads when `--index` names none: every event
/// Falcon holds.
pub const DEFAULT_REPOSITORY: &str = "search-all";

/// The correlation rules endpoint, after the cloud's API.
const RULES: &str = "/correlation-rules/entities/rules/v1";

/// The correlation rule ids endpoint, after the cloud's API (what a probe
/// lists, one id).
const RULE_IDS: &str = "/correlation-rules/queries/rules/v1";

/// The first wait between two polls of a search, doubled up to
/// [`MAX_POLL_DELAY`].
const FIRST_POLL_DELAY: Duration = Duration::from_millis(500);
/// The longest wait between two polls.
const MAX_POLL_DELAY: Duration = Duration::from_secs(5);
/// How long stopping a search may take once the runner gave up on it.
const STOP_TIMEOUT: Duration = Duration::from_secs(10);

/// How a CrowdStrike tenant is reached when nothing else says: 120 s and
/// the connectors' retries.
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// The API of a tenant's cloud, or the setup error.
pub fn base_api(cx: TenantContext<'_>) -> Result<&'static str, ConnectorError> {
    let domain = cx.tenant.secret("api")?;
    opentide_compile::crowdstrike::base_api(domain.expose()).map_err(|_| ConnectorError::Setup {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message: "Invalid API Domain: the api is one of US-1, US-2, EU-1, US-GOV-1, US-GOV-2"
            .to_owned(),
    })
}

fn refused(cx: TenantContext<'_>, message: String, detail: Option<String>) -> ConnectorError {
    ConnectorError::Refused {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message,
        detail,
    }
}

fn build(
    builder: crate::transport::RequestBuilder,
    cx: TenantContext<'_>,
) -> Result<crate::transport::Request, ConnectorError> {
    builder.build().map_err(|error| ConnectorError::Setup {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message: error.describe(),
    })
}

/// Signs in to the cloud at *base* with the tenant's `client_id` and
/// `client_secret`: a form `POST` to `/oauth2/token`, answered 201 with an
/// `access_token` and its `expires_in`.
async fn sign_in(cx: TenantContext<'_>, base: &str) -> Result<Issued, ConnectorError> {
    sign_in_as(cx, base, false).await
}

/// The refusal of the token endpoint's answer *status* as a connectivity
/// probe tells it (`opentide doctor --live`): 400, 401 and 403 refuse the
/// credentials ([`ConnectorError::Authentication`]); a gateway's 502, 503 or
/// 504 is [`ConnectorError::Gateway`]; any other status (a 429, a 500) is the
/// tenant's own refusal. A rate-limited or failing token endpoint is never
/// reported as bad credentials.
fn token_refusal(cx: TenantContext<'_>, status: u16) -> ConnectorError {
    let tenant = &cx.tenant.label.tenant;
    match status {
        400 | 401 | 403 => ConnectorError::authentication(
            PLATFORM,
            tenant,
            format!("Cannot authenticate against {tenant} (HTTP {status})"),
        ),
        // Said as what it is, never as bad credentials.
        502..=504 => ConnectorError::Gateway {
            platform: PLATFORM.to_owned(),
            tenant: tenant.clone(),
            message: format!(
                "A gateway answered HTTP {status} for the token endpoint of {tenant}: it is not \
                 answering, which says nothing about the credentials"
            ),
            status,
        },
        _ => refused(
            cx,
            format!(
                "The token endpoint of {tenant} answered HTTP {status} and issued no token: the \
                 tenant refused the request, which says nothing about the credentials"
            ),
            None,
        ),
    }
}

/// [`sign_in`], with the refusal told by [`token_refusal`] when *probing*.
async fn sign_in_as(
    cx: TenantContext<'_>,
    base: &str,
    probing: bool,
) -> Result<Issued, ConnectorError> {
    let client_id = cx.tenant.secret("client_id")?;
    let client_secret = cx.tenant.secret("client_secret")?;
    let form = url::form_urlencoded::Serializer::new(String::new())
        .append_pair("client_id", client_id.expose())
        .append_pair("client_secret", client_secret.expose())
        .finish();
    let request = build(
        cx.http
            .request(
                crate::transport::Method::POST,
                &format!("{base}/oauth2/token"),
            )
            .header("Content-Type", "application/x-www-form-urlencoded")
            .body(form)
            // A sign-in writes no rule (`HttpClient::writes_taken`).
            .read_only(),
        cx,
    )?;
    let answer = Answer::fetch(cx.http, request, cx.cancel).await?;
    let tenant = &cx.tenant.label.tenant;
    if answer.status != 201 {
        if probing {
            return Err(token_refusal(cx, answer.status));
        }
        return Err(refused(
            cx,
            format!(
                "Cannot authenticate against {tenant} (HTTP {})",
                answer.status
            ),
            None,
        ));
    }
    // The answer is a bearer credential: never logged nor quoted.
    match issued_of(&answer) {
        Some(issued) => Ok(issued),
        None => Err(refused(
            cx,
            format!("CrowdStrike authentication for {tenant} returned no access token"),
            None,
        )),
    }
}

/// What the token endpoint answers.
#[derive(Default, Deserialize)]
struct TokenReply {
    #[serde(default)]
    access_token: Member,
    #[serde(default)]
    expires_in: Member,
}

/// The token a sign-in answer holds, and how long it lives.
fn issued_of(answer: &Answer) -> Option<Issued> {
    let reply: TokenReply = answer.read()?;
    let token = reply
        .access_token
        .get()
        .and_then(Json::as_str)
        .filter(|token| !token.is_empty())?;
    Some(Issued {
        token: Secret::new(token),
        lifetime: lifetime(reply.expires_in.get()),
    })
}

/// What the API answers to a rule's create.
#[derive(Default, Deserialize)]
struct CreatedRules {
    /// The rules created, each an object with its `id`.
    #[serde(default, deserialize_with = "lenient")]
    resources: Vec<Lenient<Option<Obj<Resource>>>>,
}

/// A created rule.
#[derive(Default, Deserialize)]
struct Resource {
    #[serde(default)]
    id: Member,
}

/// The id of the rule a 200 answer to a create names: `resources[0].id`, as
/// text.
fn created_rule_id(answer: &Answer) -> Option<String> {
    let created: CreatedRules = answer.read()?;
    let first = created.resources.first()?.0.as_ref()?;
    first.0.id.get().map(Json::to_text)
}

/// A started search job.
#[derive(Default, Deserialize)]
struct Job {
    #[serde(default)]
    id: Member,
}

/// The id of a started search job, empty when there is none.
fn job_id_of(job: &Job) -> String {
    job.id
        .get()
        .filter(|id| id.is_filled())
        .map(Json::to_text)
        .unwrap_or_default()
}

/// A search job as the API reports it while it runs and once it is done.
#[derive(Default, Deserialize)]
struct Status {
    #[serde(default)]
    cancelled: Member,
    #[serde(default)]
    done: Member,
    /// The events, the objects among them.
    #[serde(default, deserialize_with = "lenient")]
    events: Vec<Lenient<Option<Object>>>,
    #[serde(default, deserialize_with = "lenient")]
    messages: Vec<Json>,
}

/// Whether a polled search is cancelled, and whether it is done.
fn progress_of(status: &Status) -> (bool, bool) {
    (
        status.cancelled.get().is_some_and(Json::is_true),
        status.done.get().is_some_and(Json::is_true),
    )
}

/// The events of a finished search, each flattened into a row.
fn events_of(status: &Status) -> Vec<Row> {
    status
        .events
        .iter()
        .filter_map(|event| event.0.as_ref())
        .map(flatten)
        .collect()
}

/// The messages of a finished search, each as text (an object's `message`).
fn messages_of(status: &Status) -> Vec<String> {
    status
        .messages
        .iter()
        .map(|item| match item {
            Json::Object(object) => object
                .get("message")
                .map_or_else(|| Json::to_text(item), Json::to_text),
            other => Json::to_text(other),
        })
        .collect()
}

/// The body of a 2xx answer as the object type `T`: its default where it is
/// JSON of another shape, and `None` for a body that is not JSON.
fn object_of<T: DeserializeOwned + Default>(answer: &Answer) -> Option<T> {
    answer.read()
}

/// One tenant's authenticated client (`CrowdstrikeService`).
#[derive(Debug)]
pub struct Session<'a> {
    cx: TenantContext<'a>,
    base: &'static str,
    tokens: Arc<TokenCache>,
}

impl<'a> Session<'a> {
    /// A session with a token cache of its own, signed in at once, so a
    /// tenant that refuses the credentials fails here.
    pub async fn connect(cx: TenantContext<'a>) -> Result<Self, ConnectorError> {
        let session = Self {
            cx,
            base: base_api(cx)?,
            tokens: Arc::new(TokenCache::new()),
        };
        session
            .tokens
            .token(&cx.tenant.label, session.base, || sign_in(cx, session.base))
            .await?;
        Ok(session)
    }

    /// The cloud's API (`https://api.eu-1.crowdstrike.com`).
    pub fn base(&self) -> &'static str {
        self.base
    }

    /// Sends *method* *url* (with *body*, JSON) with the session's token
    /// and headers; a `401` gets one new token and one resend.
    async fn call(
        &self,
        method: crate::transport::Method,
        url: &str,
        body: Option<&[u8]>,
        cancel: &CancellationToken,
    ) -> Result<Answer, ConnectorError> {
        let (cx, base) = (self.cx, self.base);
        self.tokens
            .send(
                cx,
                base,
                || sign_in(cx, base),
                |token| {
                    let builder = cx
                        .http
                        .request(method.clone(), url)
                        .secret_header("Authorization", format!("Bearer {}", token.expose()))
                        .header("Content-Type", "application/json")
                        .header("accept", "application/json");
                    match body {
                        Some(body) => builder.body(body.to_vec()),
                        None => builder,
                    }
                },
                cancel,
            )
            .await
    }

    /// Creates a correlation rule from its compiled *body*, returning its id
    /// (`create_detection_rule`: 200 and `resources[0].id`).
    pub async fn create_detection_rule(&self, body: &[u8]) -> Result<String, ConnectorError> {
        let url = format!("{}{RULES}", self.base);
        let answer = self
            .call(
                crate::transport::Method::POST,
                &url,
                Some(body),
                self.cx.cancel,
            )
            .await?;
        let tenant = &self.cx.tenant.label.tenant;
        if answer.status != 200 {
            return Err(refused(
                self.cx,
                format!(
                    "Was not able to create rule against tenant {tenant} - Error Code {}",
                    answer.status
                ),
                Some(answer.text()),
            ));
        }
        created_rule_id(&answer).ok_or_else(|| {
            refused(
                self.cx,
                "the rule id was not present in the response body".to_owned(),
                Some(answer.text()),
            )
        })
    }

    /// Updates the rule *rule_id* with its compiled *body*, the one-rule
    /// list with the id (`update_detection_rule`: `PATCH`, 200).
    pub async fn update_detection_rule(
        &self,
        rule_id: &str,
        body: &[u8],
    ) -> Result<(), ConnectorError> {
        let url = format!("{}{RULES}", self.base);
        let answer = self
            .call(
                crate::transport::Method::PATCH,
                &url,
                Some(body),
                self.cx.cancel,
            )
            .await?;
        if answer.status == 200 {
            return Ok(());
        }
        Err(refused(
            self.cx,
            format!(
                "Was not able to update rule with id {rule_id} against tenant {} - Error Code {}",
                self.cx.tenant.label.tenant, answer.status
            ),
            Some(answer.text()),
        ))
    }

    /// Deletes the rule *rule_id* (`delete_detection_rule`: `DELETE ?ids=`,
    /// 200).
    pub async fn delete_detection_rule(&self, rule_id: &str) -> Result<(), ConnectorError> {
        let url = format!(
            "{}{RULES}?{}",
            self.base,
            url::form_urlencoded::Serializer::new(String::new())
                .extend_pairs([("ids", rule_id)])
                .finish()
        );
        let answer = self
            .call(crate::transport::Method::DELETE, &url, None, self.cx.cancel)
            .await?;
        if answer.status == 200 {
            return Ok(());
        }
        Err(refused(
            self.cx,
            format!(
                "Was not able to delete rule with ID {rule_id} against tenant {} - Error Code {}",
                self.cx.tenant.label.tenant, answer.status
            ),
            Some(
                "Verify API permission, and check if the rule was not already removed from the \
                 console"
                    .to_owned(),
            ),
        ))
    }

    /// Runs a CQL search: starts the query job, polls it until done, and stops
    /// it (`DELETE`) when it outlives *request*'s timeout, the tenant cancels
    /// it, or the run is cancelled.
    pub async fn search(&self, request: &QueryRequest) -> Result<QueryOutcome, ConnectorError> {
        let repository = request
            .index
            .first()
            .map_or(DEFAULT_REPOSITORY, String::as_str);
        let jobs = format!(
            "{}/humio/api/v1/repositories/{}/queryjobs",
            self.base,
            seg(&self.cx.tenant.label, repository)?
        );
        let sent = cql_with_limit(&request.text, request.limit);
        let start = JobStart {
            query_string: &sent,
            start: request.window.start.as_millisecond(),
            end: request.window.end.as_millisecond(),
            is_live: false,
        };
        let body = serde_json::to_vec(&start)
            .map_err(|error| refused(self.cx, error.to_string(), None))?;
        let started = self
            .call(
                crate::transport::Method::POST,
                &jobs,
                Some(&body),
                self.cx.cancel,
            )
            .await?;
        let job: Job = self.object(&started, "start the search")?;
        let job_id = job_id_of(&job);
        let tenant = &self.cx.tenant.label.tenant;
        if job_id.is_empty() {
            return Err(refused(
                self.cx,
                format!("Next-Gen SIEM returned no search id on {tenant}"),
                None,
            ));
        }
        let status_url = format!("{jobs}/{}", seg(&self.cx.tenant.label, &job_id)?);
        let status = match self.wait(&status_url, request).await {
            Ok(status) => status,
            Err(error) => {
                self.stop(&status_url).await;
                return Err(error);
            }
        };
        let rows = events_of(&status);
        let warnings = messages_of(&status);
        let kept: Vec<Row> = rows.iter().take(request.limit).cloned().collect();
        Ok(QueryOutcome {
            columns: columns_of(&kept),
            truncated: rows.len() > request.limit,
            rows: kept,
            partial: false,
            warnings,
            vendor_query_id: Some(job_id),
            sent: (sent != request.text.trim()).then_some(sent),
            language: Some("cql".to_owned()),
        })
    }

    /// Polls the job at *url* until it is done, its deadline passes, the
    /// tenant cancels it or the run is cancelled.
    async fn wait(&self, url: &str, request: &QueryRequest) -> Result<Status, ConnectorError> {
        // A timeout too long for the clock (`Duration::MAX`) is no panic.
        let deadline = crate::transport::deadline_after(request.timeout);
        let mut delay = FIRST_POLL_DELAY;
        let tenant = &self.cx.tenant.label.tenant;
        loop {
            let answer = self
                .call(crate::transport::Method::GET, url, None, self.cx.cancel)
                .await?;
            let status: Status = self.object(&answer, "read the search")?;
            let (cancelled, done) = progress_of(&status);
            if cancelled {
                return Err(refused(
                    self.cx,
                    format!("the search was cancelled on {tenant}"),
                    None,
                ));
            }
            if done {
                return Ok(status);
            }
            if tokio::time::Instant::now() >= deadline {
                return Err(ConnectorError::QueryTimedOut {
                    platform: PLATFORM.to_owned(),
                    tenant: tenant.clone(),
                    message: format!(
                        "the search did not finish within {}s on {tenant}",
                        request.timeout.as_secs_f64()
                    ),
                    detail: Some("narrow the window or raise --timeout".to_owned()),
                    timeout: request.timeout,
                });
            }
            tokio::select! {
                biased;
                () = self.cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
                () = tokio::time::sleep(delay) => {}
            }
            delay = (delay * 2).min(MAX_POLL_DELAY);
        }
    }

    /// Stops the search at *url*, which the runner no longer waits for; a
    /// failure to stop it is not the caller's error. It is sent
    /// even when the run was cancelled.
    async fn stop(&self, url: &str) {
        let cancel = CancellationToken::new();
        let stopping = self.call(crate::transport::Method::DELETE, url, None, &cancel);
        let _ = tokio::time::timeout(STOP_TIMEOUT, stopping).await;
    }

    /// The answer's JSON object: an HTTP error is a refusal
    /// naming *action* (with the scope a 403 lacks), an answer that is not
    /// JSON a refusal describing it, and JSON that is not an object an
    /// empty one.
    fn object<T: DeserializeOwned + Default>(
        &self,
        answer: &Answer,
        action: &str,
    ) -> Result<T, ConnectorError> {
        let tenant = &self.cx.tenant.label.tenant;
        // A 3xx is a refusal too: a redirect the client could not follow.
        if !(200..300).contains(&answer.status) {
            let detail = if answer.status == 403 {
                Some("the API client needs the NGSIEM: Read scope".to_owned())
            } else {
                answer
                    .not_json_detail()
                    .or_else(|| Some(answer.text_head(500)).filter(|text| !text.is_empty()))
            };
            return Err(refused(
                self.cx,
                format!(
                    "Next-Gen SIEM could not {action} on {tenant} (HTTP {})",
                    answer.status
                ),
                detail,
            ));
        }
        object_of(answer).ok_or_else(|| {
            refused(
                self.cx,
                format!("Next-Gen SIEM did not answer with JSON to {action} on {tenant}"),
                answer.not_json_detail(),
            )
        })
    }
}

/// The query job's body, in the client's key order.
#[derive(serde::Serialize)]
struct JobStart<'a> {
    #[serde(rename = "queryString")]
    query_string: &'a str,
    start: i64,
    end: i64,
    #[serde(rename = "isLive")]
    is_live: bool,
}

/// *query* with `| head(limit=limit+1)` appended, unless it has a `head` or
/// `tail` stage of its own (`cql_with_limit`). The tree decides, not the text:
/// a string or a comment that mentions `| head(` is no stage (#2813). A query
/// that already ends in `|` gets the stage without a second pipe, which CQL
/// rejects (`||`).
pub fn cql_with_limit(query: &str, limit: usize) -> String {
    let text = query.trim();
    let ending = opentide_cql::ending(text);
    if ending.limited {
        return text.to_owned();
    }
    let pipe = if ending.trailing_pipe { "" } else { "| " };
    format!("{text}\n{pipe}head(limit={})", limit.saturating_add(1))
}

/// The platform: a deployer and the CQL runner, which share each tenant's
/// token until it is due for renewal. No live validator.
#[derive(Debug, Default)]
pub struct Crowdstrike {
    tokens: Arc<TokenCache>,
}

impl Crowdstrike {
    /// A platform with no token yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// A platform whose tokens are kept in *tokens*.
    pub fn with_tokens(tokens: Arc<TokenCache>) -> Self {
        Self { tokens }
    }

    /// Signs in to the tenant now, unless a token is kept, so a tenant that
    /// refuses the credentials fails before any rule is sent; its
    /// [`Deployer`] then deploys on that token.
    ///
    /// # Errors
    ///
    /// The tenant's refusal of the credentials, or why it could not be asked.
    pub async fn sign_in(&self, cx: TenantContext<'_>) -> Result<(), ConnectorError> {
        self.sign_in_for(cx, false).await
    }

    /// [`Self::sign_in`], its refusal told as a probe tells it when *probing*
    /// ([`token_refusal`]).
    async fn sign_in_for(
        &self,
        cx: TenantContext<'_>,
        probing: bool,
    ) -> Result<(), ConnectorError> {
        let session = self.session(cx)?;
        let base = session.base;
        session
            .tokens
            .token(&cx.tenant.label, base, || sign_in_as(cx, base, probing))
            .await
            .map(|_| ())
    }

    /// The tenant's cloud and client id and secret, resolved: what a deploy's
    /// open and a connectivity probe both start with.
    fn resolve(cx: TenantContext<'_>) -> Result<(), ConnectorError> {
        base_api(cx)?;
        cx.tenant.secret("client_id")?;
        cx.tenant.secret("client_secret").map(|_| ())
    }

    /// The tenant's session on the platform's tokens; it signs in on its
    /// first call when no token is kept.
    fn session<'a>(&self, cx: TenantContext<'a>) -> Result<Session<'a>, ConnectorError> {
        Ok(Session {
            cx,
            base: base_api(cx)?,
            tokens: Arc::clone(&self.tokens),
        })
    }
}

impl Prober for Crowdstrike {
    /// Resolves the cloud and the client id and secret as a deploy does, signs
    /// in as a deploy does (`POST <api>/oauth2/token`, the token kept for
    /// later calls), then lists one correlation rule id
    /// (`GET <api>/correlation-rules/queries/rules/v1?limit=1`), a read the
    /// deploy's own scope covers. A token endpoint that answers 400, 401 or 403 is
    /// [`ConnectorError::Authentication`]; a 502, 503 or 504 is
    /// `tenant_gateway`, and any other non-201 (429, 500) `tenant_refused`: no
    /// call can follow, but the credentials are not blamed.
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move {
            Self::resolve(cx)?;
            self.sign_in_for(cx, true).await?;
            let session = self.session(cx)?;
            let url = format!("{}{RULE_IDS}?limit=1", session.base);
            let answer = session
                .call(crate::transport::Method::GET, &url, None, cx.cancel)
                .await?;
            probe_verdict(
                PLATFORM,
                &cx.tenant.label.tenant,
                "listing the correlation rules",
                answer.status,
            )
        })
    }
}

impl Deployer for Crowdstrike {
    /// The tenant's cloud and client id and secret, resolved, then the
    /// sign-in, once, unless a token is kept ([`Crowdstrike::sign_in`]): a
    /// tenant that refuses the credentials fails before any rule is sent, and
    /// the rules' requests reuse the token.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move {
            Self::resolve(cx)?;
            self.sign_in(cx).await
        })
    }

    /// Creates (`POST`), updates or disables (`PATCH` of the compiled
    /// one-rule list) or deletes (`DELETE ?ids=`) one rule; the remote id
    /// is the created rule's, or *request*'s for an update. The tenant is
    /// signed in first (on its kept token, if any): a sign-in that fails,
    /// whatever the answer, fails the tenant, as `opentide deploy` stops it,
    /// since no rule can deploy without a token.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            self.sign_in(cx).await.map_err(|error| {
                let mut failed = crate::connector::DeployError::from(error);
                failed.scope = crate::connector::DeployScope::Tenant;
                failed
            })?;
            let session = self.session(cx)?;
            let remote_id = match request.operation {
                Operation::Create => Some(session.create_detection_rule(&request.body).await?),
                Operation::Update | Operation::Disable => {
                    session
                        .update_detection_rule(&request.rule_id, &request.body)
                        .await?;
                    Some(request.rule_id.clone())
                }
                Operation::Delete => {
                    session.delete_detection_rule(&request.rule_id).await?;
                    None
                }
            };
            Ok(DeployOutcome {
                id_change: None,
                sysdig: None,
                events: Vec::new(),
                remote_id,
                operation: request.operation,
                warnings: Vec::new(),
            })
        })
    }
}

impl QueryRunner for Crowdstrike {
    /// A CQL search on one repository (`--index` once at most), on the
    /// tenant's kept token.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move {
            if request.index.len() > 1 {
                return Err(refused(
                    cx,
                    "a Next-Gen SIEM search reads one repository: pass --index once".to_owned(),
                    Some(format!("got {}", request.index.join(", "))),
                ));
            }
            self.session(cx)?.search(request).await
        })
    }
}

impl Platform for Crowdstrike {
    fn id(&self) -> &'static str {
        PLATFORM
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn prober(&self) -> Option<&dyn Prober> {
        Some(self)
    }

    fn query_runner(&self) -> Option<&dyn QueryRunner> {
        Some(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An answer with `body`.
    fn answered(body: &str) -> Answer {
        let mut answer = crate::answer::answer_to_bearer(body);
        answer.status = 200;
        answer
    }

    /// `text` read as the answer type `T`.
    fn read<T: DeserializeOwned + Default>(text: &str) -> T {
        answered(text).read().unwrap()
    }

    /// A sign-in's token and its lifetime: the token must be a non-empty
    /// string; `expires_in` whole seconds as a number or as text.
    #[test]
    fn a_sign_in_answer_holds_a_token_and_its_lifetime() {
        let issued = |body: &str| {
            issued_of(&answered(body))
                .map(|issued| (issued.token.expose().to_owned(), issued.lifetime))
        };
        assert_eq!(
            issued(r#"{"access_token":"t","expires_in":1799}"#),
            Some(("t".into(), Some(Duration::from_secs(1799))))
        );
        assert_eq!(
            issued(r#"{"access_token":"t","expires_in":" 30 "}"#),
            Some(("t".into(), Some(Duration::from_secs(30))))
        );
        for expires in ["-1", "1.5", "null", "true", "[1]", r#""x""#, "{}"] {
            assert_eq!(
                issued(&format!(r#"{{"access_token":"t","expires_in":{expires}}}"#)),
                Some(("t".into(), None)),
                "{expires}"
            );
        }
        assert_eq!(issued(r#"{"access_token":"t"}"#), Some(("t".into(), None)));
        for body in [
            r#"{"access_token":""}"#,
            r#"{"access_token":5}"#,
            r#"{"access_token":null}"#,
            r#"{"token":"t"}"#,
            "[1]",
            "null",
            "no json",
        ] {
            assert_eq!(issued(body), None, "{body}");
        }
    }

    /// The first resource's `id` as text, whatever type it has; nothing when
    /// there is no first resource with an `id`.
    #[test]
    fn a_created_rules_id_is_the_first_resources() {
        let id = |body: &str| created_rule_id(&answered(body));
        assert_eq!(
            id(r#"{"resources":[{"id":"abc"},{"id":"x"}]}"#).as_deref(),
            Some("abc")
        );
        assert_eq!(id(r#"{"resources":[{"id":12}]}"#).as_deref(), Some("12"));
        assert_eq!(
            id(r#"{"resources":[{"id":null}]}"#).as_deref(),
            Some("null")
        );
        assert_eq!(id(r#"{"resources":[{"id":""}]}"#).as_deref(), Some(""));
        for body in [
            r#"{"resources":[]}"#,
            r#"{"resources":[{}]}"#,
            r#"{"resources":["x"]}"#,
            r#"{"resources":[[1]]}"#,
            r#"{"resources":{"id":"a"}}"#,
            r#"{"resources":"x"}"#,
            "{}",
            "[1]",
            "no json",
        ] {
            assert_eq!(id(body), None, "{body}");
        }
    }

    /// A started job's id as text, empty for none.
    #[test]
    fn a_jobs_id_is_text_or_empty() {
        let id = |body: &str| job_id_of(&read(body));
        assert_eq!(id(r#"{"id":"j"}"#), "j");
        assert_eq!(id(r#"{"id":7}"#), "7");
        assert_eq!(id(r#"{"id":true}"#), "true");
        for body in [
            r#"{"id":""}"#,
            r#"{"id":null}"#,
            r#"{"id":[]}"#,
            r#"{"id":{}}"#,
            "{}",
        ] {
            assert_eq!(id(body), "", "{body}");
        }
    }

    /// A polled search: cancelled and done only when they are `true`; its
    /// events the objects among them, flattened; its messages as text.
    #[test]
    fn a_polled_search_reads_its_progress_events_and_messages() {
        let status: Status = read(
            r#"{"cancelled":false,"done":true,"events":[{"a":{"b":1,"c":{}},"d":[1]},"x",null,{"z":2}],"messages":[{"message":"m"},{"other":1},"s",3,null,{"message":null}]}"#,
        );
        assert_eq!(progress_of(&status), (false, true));
        let rows: Vec<String> = events_of(&status)
            .into_iter()
            .map(|row| Json::Object(row).to_compact())
            .collect();
        assert_eq!(rows, [r#"{"a.b":1,"a.c":{},"d":[1]}"#, r#"{"z":2}"#]);
        assert_eq!(
            messages_of(&status),
            ["m", r#"{"other":1}"#, "s", "3", "null", "null"]
        );
        for (body, progress) in [
            (r#"{"cancelled":true,"done":true}"#, (true, true)),
            (r#"{"cancelled":"true","done":1}"#, (false, false)),
            (r#"{"cancelled":null}"#, (false, false)),
            ("{}", (false, false)),
        ] {
            assert_eq!(progress_of(&read(body)), progress, "{body}");
        }
        for body in [
            r#"{"events":"x","messages":"x"}"#,
            r#"{"events":{"a":1},"messages":{"a":1}}"#,
            r#"{"events":null,"messages":null}"#,
            "{}",
        ] {
            let status: Status = read(body);
            assert!(events_of(&status).is_empty(), "{body}");
            assert!(messages_of(&status).is_empty(), "{body}");
        }
    }

    /// A 2xx answer is an object, and an empty one where it is JSON of
    /// another shape.
    #[test]
    fn an_answer_is_an_object_or_an_empty_one() {
        let id = |body: &str| object_of::<Job>(&answered(body)).map(|job| job_id_of(&job));
        assert_eq!(id(r#"{"b":1,"id":"a"}"#).as_deref(), Some("a"));
        for body in ["[1]", "null", "7", r#""x""#, "{}"] {
            assert_eq!(id(body).as_deref(), Some(""), "{body}");
        }
        assert_eq!(id("no json"), None);
    }

    #[test]
    fn a_limit_is_appended_unless_the_query_has_one() {
        assert_eq!(cql_with_limit("  x  ", 100), "x\n| head(limit=101)");
        assert_eq!(cql_with_limit("x | HEAD(5)", 1), "x | HEAD(5)");
        // A space before the parenthesis makes it free text, not a call.
        assert_eq!(
            cql_with_limit("x | HEAD (5)", 1),
            "x | HEAD (5)\n| head(limit=2)"
        );
        assert_eq!(cql_with_limit("x |tail(limit=3)", 1), "x |tail(limit=3)");
        assert_eq!(cql_with_limit("headline", 0), "headline\n| head(limit=1)");
    }

    #[test]
    fn a_string_or_comment_that_mentions_head_does_not_suppress_the_limit() {
        // #2813: the text said `| head(`, the tree has no such stage.
        assert_eq!(
            cql_with_limit(r#"msg = "a | head(5)""#, 9),
            "msg = \"a | head(5)\"\n| head(limit=10)"
        );
        assert_eq!(
            cql_with_limit("x // | tail(3)", 9),
            "x // | tail(3)\n| head(limit=10)"
        );
        // A nested branch is no top-level stage either.
        assert!(!opentide_cql::ending("case { a | head(2) ; * } ").limited);
        // A query with a syntax error is read from what the parse recovered.
        assert_eq!(cql_with_limit("x | head(5", 9), "x | head(5");
    }

    #[test]
    fn a_trailing_pipe_takes_the_limit_without_a_second_pipe() {
        // The engine reads `W|` and refuses `||`.
        assert_eq!(cql_with_limit("W|", 9), "W|\nhead(limit=10)");
        assert_eq!(cql_with_limit("W | ", 9), "W |\nhead(limit=10)");
        assert!(opentide_cql::parses(&cql_with_limit("W|", 9)));
        assert!(opentide_cql::parses(&cql_with_limit("W", 9)));
    }

    /// A `//` inside a word is no comment, so the `|` after `%//H` is the
    /// query's own and takes no second one (#2982): the rewriter reads the
    /// tree, which the fuzz target's model now agrees with.
    #[test]
    fn a_trailing_pipe_after_slashes_in_a_word_is_a_pipe() {
        let written = cql_with_limit("%//H|", 10);
        assert_eq!(written, "%//H|\nhead(limit=11)");
        assert!(opentide_cql::parses(&written));
        // With a space before them the slashes are a comment: no pipe is there.
        assert_eq!(cql_with_limit("% //H|", 10), "% //H|\n| head(limit=11)");
    }
}
