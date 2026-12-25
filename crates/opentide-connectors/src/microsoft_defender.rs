//! Microsoft Defender through the Microsoft Graph beta security API
//! (microsoft-defender-1.0, RFC 0021): custom detection rules addressed by
//! `opentide-<metadata.uuid>` (#1886), advanced hunting (`runHuntingQuery`) for
//! `opentide query` and `validate query --live`, and the columns a custom
//! detection needs.
//!
//! The client signs in to Entra ID with the tenant's app registration
//! ([`crate::entra`]: `tenant_id`, `client_id`, `client_secret` or an
//! OpenID Connect token in its place, scope Graph's), keeps the token until it is due for renewal (a `401` gets one
//! new token and one resend), and sends every call to Graph's beta security
//! API with the bearer token and `Content-Type: application/json`.
//!
//! Deploy keeps no deployment state ([`MicrosoftDefender::deploy`]): the
//! rule id is `opentide-` and the rule's lowercase canonical uuid
//! ([`opentide_compile::microsoft_defender::rule_id_of`]), since Graph
//! refuses an id that begins with a digit. Deploy reads before it writes
//! (microsoft-defender-1.3, #3404): `GET {base}/{id}` first. A rule the
//! tenant already holds as the body has it ([`changes`]) is not written
//! ([`RULE_UNCHANGED`]); any other stored rule gets `PATCH {base}/{id}`,
//! and the update names the paths that differed. A `404` on the `GET` (or
//! on that `PATCH`) leads to `POST {base}` with `id`; a `409` on that `POST`
//! (a concurrent create) is followed by one more `PATCH`, and when that one
//! finds no rule either, the `409` was another rule holding the name
//! ([`RULE_CONFLICT`]). A DISABLEMENT reads the same way and writes
//! `status: disabled`; the rule's not-found there creates nothing
//! ([`RULE_ABSENT`]). A DELETION is a `DELETE`, whose not-found is the rule
//! already gone. Under a DISABLEMENT, a DELETION and a retire, any other
//! `404` (a route's, or not JSON) fails the rule ([`ROUTE_NOT_FOUND`],
//! microsoft-defender 1.11).

use std::sync::Arc;

use opentide_compile::json::{Json, Object};
use opentide_workspace::state::delete::{DeletePermit, Identity};
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, DeployOutcome, DeployRequest, DeployWarning, Deployer, LiveCheck, LiveValidator,
    Operation, Platform, Prober, QueryColumn, QueryOutcome, QueryRequest, QueryRunner,
    RULE_UNCHANGED, Row, TenantContext, kept_delete, kql_with_limit, probe_verdict, utc_z,
};
use crate::entra::{CredentialNames, FederationNames};
use crate::error::ConnectorError;
use crate::reply::{Lenient, Member, Obj, object_or_none};
use crate::retry::RetryPolicy;
use crate::tenant::GRAPH_HOST;
use crate::token::TokenCache;
use crate::{HttpSettings, Secret};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::objects::platform::microsoft_defender::PLATFORM;

/// The tenant setup's names for the app registration.
pub const CREDENTIALS: CredentialNames = CredentialNames {
    auth: "auth",
    tenant_id: "tenant_id",
    client_id: "client_id",
    client_secret: "client_secret",
    federation: FederationNames {
        token: "federated_token",
        token_file: "federated_token_file",
        request_url: "oidc_request_url",
        request_token: "oidc_request_token",
        audience: "oidc_audience",
    },
};
/// Graph's security API.
pub const GRAPH_API_ENDPOINT: &str = "https://graph.microsoft.com/beta/security";
/// The custom detection rules collection.
pub const DETECTION_RULES_ENDPOINT: &str = opentide_compile::microsoft_defender::ENDPOINT;
/// Advanced hunting.
pub const HUNTING_QUERY_ENDPOINT: &str =
    "https://graph.microsoft.com/beta/security/runHuntingQuery";
/// The scope the client credentials are granted for.
pub const SCOPE: &str = "https://graph.microsoft.com/.default";

/// Advanced hunting keeps 30 days of data; Graph refuses a longer timespan.
pub const MAX_LOOKBACK_DAYS: i64 = 30;

/// The HTTP settings of a Microsoft Defender tenant: 120 s and the connectors'
/// retries.
pub fn http_settings() -> HttpSettings {
    HttpSettings {
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// Why a Graph call failed.
#[derive(Debug, thiserror::Error)]
pub enum DefenderError {
    /// Entra ID did not issue a token (`TenantConnectionError`).
    #[error("Cannot authenticate with the tenant configuration")]
    Authentication {
        /// What Entra ID answered.
        detail: String,
        /// The HTTP status Entra ID answered, `None` where it answered none.
        status: Option<u16>,
    },
    /// Graph refused a rule call (create, update or delete).
    #[error("{message}")]
    Refused {
        /// The call and the tenant.
        message: String,
        /// Graph's answer, as text.
        context: Option<String>,
        /// The HTTP status Graph answered, `None` where it answered none.
        status: Option<u16>,
    },
    /// The tenant could not be reached, or the run was cancelled.
    #[error(transparent)]
    Connector(#[from] ConnectorError),
}

impl DefenderError {
    /// The error as the framework's: a refused sign-in is the tenant's
    /// [`ConnectorError::Authentication`], a refused rule call its
    /// [`ConnectorError::Refused`].
    pub fn into_connector(self, tenant: &str) -> ConnectorError {
        match self {
            Self::Connector(error) => error,
            Self::Authentication { detail, status } => ConnectorError::Authentication {
                platform: PLATFORM.into(),
                tenant: tenant.to_owned(),
                message: "Cannot authenticate with the tenant configuration".into(),
                detail: Some(detail),
                status,
            },
            Self::Refused {
                message,
                context,
                status,
            } => ConnectorError::refused(PLATFORM, tenant, status, message, context),
        }
    }
}

/// The Microsoft Defender connector. A tenant's token serves every call
/// until it is due for renewal.
#[derive(Debug)]
pub struct MicrosoftDefender {
    tokens: Arc<TokenCache>,
    /// The read-only backtester (`Platform::backtester`), on the same tokens.
    backtest: crate::backtest::microsoft_defender::DefenderBacktest,
}

impl Default for MicrosoftDefender {
    fn default() -> Self {
        Self::with_tokens(Arc::default())
    }
}

/// A sign-in Entra ID refused as [`DefenderError::Authentication`]; any
/// other error as it is.
fn authentication(error: ConnectorError) -> DefenderError {
    match error {
        ConnectorError::Authentication {
            message,
            detail,
            status,
            ..
        } => DefenderError::Authentication {
            detail: match detail {
                Some(said) => format!("{message}: {said}"),
                None => message,
            },
            status,
        },
        other => DefenderError::Connector(other),
    }
}

impl MicrosoftDefender {
    /// A connector with no tenant signed in yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// A connector whose tokens are kept in *tokens*.
    pub fn with_tokens(tokens: Arc<TokenCache>) -> Self {
        Self {
            backtest: crate::backtest::microsoft_defender::DefenderBacktest::new(Arc::clone(
                &tokens,
            )),
            tokens,
        }
    }

    /// The tenant's bearer token, signing in when none is kept.
    pub async fn token(&self, cx: TenantContext<'_>) -> Result<Secret, DefenderError> {
        self.tokens
            .token(&cx.tenant.label, SCOPE, || {
                crate::entra::sign_in(cx, CREDENTIALS, SCOPE)
            })
            .await
            .map_err(authentication)
    }

    /// A call to Graph with the session's headers.
    async fn graph(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        url: &str,
        body: Option<&Json>,
    ) -> Result<Answer, DefenderError> {
        let bytes = body.map(|body| json_body(cx, body)).transpose()?;
        self.tokens
            .send(
                cx,
                SCOPE,
                || crate::entra::sign_in(cx, CREDENTIALS, SCOPE),
                |token| {
                    let mut builder = cx
                        .http
                        .request(method.clone(), url)
                        .secret_header("Authorization", format!("Bearer {}", token.expose()))
                        .header("Content-Type", "application/json");
                    if url == HUNTING_QUERY_ENDPOINT {
                        // A hunting query only reads: a 408, a 429 or a
                        // gateway's 502, 503 or 504 is sent again,
                        // `Retry-After` honoured (`crate::retry`, #3425).
                        builder = builder.idempotent();
                    }
                    match &bytes {
                        Some(bytes) => builder.body(bytes.clone()),
                        None => builder,
                    }
                },
                cx.cancel,
            )
            .await
            .map_err(authentication)
    }

    /// Every custom detection rule of the tenant, across Graph's pages
    /// (UC-4.4b): `@odata.nextLink`
    /// is followed on Graph's origin only, each once, and for at most
    /// [`crate::paging::MAX_PAGES`] pages ([`crate::paging::NextLinks`]: a
    /// link elsewhere never receives the token), and an error answer is an
    /// error, never an empty listing.
    pub async fn list_rules(&self, cx: TenantContext<'_>) -> Result<Vec<Json>, DefenderError> {
        let refused = |error: crate::paging::LinkError| {
            DefenderError::Connector(ConnectorError::Answer {
                platform: PLATFORM.into(),
                tenant: cx.tenant.label.tenant.clone(),
                address: GRAPH_HOST.into(),
                reason: format!("listing the detection rules: {error}"),
                status: None,
            })
        };
        let mut links = crate::paging::NextLinks::new(DETECTION_RULES_ENDPOINT).map_err(refused)?;
        let mut rules = Vec::new();
        let mut next = Some(DETECTION_RULES_ENDPOINT.to_owned());
        while let Some(url) = next.take() {
            let answer = self
                .graph(cx, crate::transport::Method::GET, &url, None)
                .await?;
            if !(200..300).contains(&answer.status) {
                let reason = crate::transport::StatusCode::from_u16(answer.status)
                    .ok()
                    .and_then(|status| status.canonical_reason())
                    .unwrap_or_default();
                return Err(DefenderError::Refused {
                    message: format!(
                        "Listing Microsoft Defender detection rules on tenant {} failed with \
                         HTTP {} {reason}",
                        cx.tenant.label.tenant, answer.status
                    ),
                    context: None,
                    status: Some(answer.status),
                });
            }
            let Some((items, link)) = page_of(&answer) else {
                return Err(DefenderError::Connector(ConnectorError::Answer {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    address: GRAPH_HOST.into(),
                    reason: format!(
                        "listing the detection rules: {}",
                        answer
                            .not_json_page()
                            .unwrap_or_else(|| "the answer is not a page of rules".to_owned())
                    ),
                    status: Some(answer.status),
                }));
            };
            rules.extend(items);
            if let Some(link) = link {
                next = Some(links.follow(&link).map_err(refused)?);
            }
        }
        Ok(rules)
    }

    /// Runs an advanced hunting query over the request's window.
    /// *now* is the moment the 30-day retention
    /// is counted from.
    pub async fn run(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
        now: jiff::Timestamp,
    ) -> Result<QueryOutcome, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let oldest = now
            .checked_sub(jiff::SignedDuration::from_hours(24 * MAX_LOOKBACK_DAYS))
            .unwrap_or(now);
        if request.window.start < oldest {
            return Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                None,
                format!(
                    "advanced hunting keeps {MAX_LOOKBACK_DAYS} days of data: start the window after {}",
                    utc_z(oldest)
                ),
                None,
            ));
        }
        for key in [CREDENTIALS.tenant_id, CREDENTIALS.client_id] {
            cx.tenant.secret(key)?;
        }
        crate::entra::source(cx, CREDENTIALS)?;
        let sent = kql_with_limit(&request.text, request.limit);
        let mut body = Object::new();
        body.insert("Query".into(), Json::Str(sent.clone()));
        body.insert(
            "Timespan".into(),
            Json::Str(format!(
                "{}/{}",
                utc_z(request.window.start),
                utc_z(request.window.end)
            )),
        );
        let answer = self
            .graph(
                cx,
                crate::transport::Method::POST,
                HUNTING_QUERY_ENDPOINT,
                Some(&Json::Object(body)),
            )
            .await
            .map_err(|error| error.into_connector(tenant))?;
        if answer.status != 200 {
            return Err(hunting_failure(&answer, tenant));
        }
        let Some((columns, rows)) = result_of(&answer) else {
            return Err(crate::completeness::not_understood(
                PLATFORM,
                tenant,
                format!("Graph did not answer the hunting query on {tenant} with JSON"),
                answer.not_json_detail(),
            ));
        };
        crate::completeness::listing(&answer.body, "/results", serde_json::Value::is_object)
            .or_else(|| {
                crate::completeness::listing(&answer.body, "/Results", serde_json::Value::is_object)
            })
            .ok_or_else(|| crate::completeness::unanswered(PLATFORM, tenant, "Graph"))?;
        let mut warnings = Vec::new();
        let completeness = crate::completeness::error_beside_rows(
            serde_json::from_slice::<Json>(&answer.body)
                .ok()
                .as_ref()
                .and_then(|body| body.get("error")),
        )
        .warn(&mut warnings);
        let truncated = rows.len() > request.limit;
        Ok(QueryOutcome {
            columns,
            rows: rows.into_iter().take(request.limit).collect(),
            truncated,
            completeness,
            warnings,
            vendor_query_id: None,
            sent: (sent != request.text.trim()).then_some(sent),
            language: Some("kql".into()),
        })
    }

    /// `validate query --live`'s check of one rule query: a search for one
    /// row, then the columns a custom detection needs.
    pub async fn check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
        now: jiff::Timestamp,
    ) -> Result<LiveCheck, ConnectorError> {
        let result = self.run(cx, &request.for_check(), now).await?;
        let returned: Vec<&str> = result.columns.iter().map(|c| c.name.as_str()).collect();
        let missing = missing_required_column_groups(&request.text, &returned);
        let errors = if missing.is_empty() {
            Vec::new()
        } else {
            vec![format!("the query's output lacks {}", missing.join("; "))]
        };
        Ok(LiveCheck {
            result: Some(result),
            errors,
            warnings: Vec::new(),
        })
    }
}

/// A hunting query answered with *answer*, not a 200, as an error that
/// names the status and Graph's `error.code` (#3425): a 403 is the app
/// registration's permission, not the query (the tenant's failure, #1658,
/// E8); a 5xx, a 408 or a 429 still there after the retries says nothing
/// about the query ([`crate::error::is_inconclusive`]); any other status is a
/// refusal of the query.
fn hunting_failure(answer: &Answer, tenant: &str) -> ConnectorError {
    let status = answer.status;
    let code = answer
        .error_code()
        .map(|code| format!(" ({code})"))
        .unwrap_or_default();
    let detail = answer
        .not_json_detail()
        .unwrap_or_else(|| error_message(answer));
    if status == 403 {
        return ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!(
                "Graph refused the hunting query with HTTP 403{code} on {tenant}: the app \
                 registration needs ThreatHunting.Read.All: {detail}"
            ),
        );
    }
    if crate::error::is_inconclusive(status) {
        return ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Graph answered the hunting query with HTTP {status}{code} on {tenant}"),
            Some(detail),
        );
    }
    ConnectorError::refused(
        PLATFORM,
        tenant,
        Some(status),
        format!("Graph refused the hunting query with HTTP {status}{code} on {tenant}"),
        Some(detail),
    )
}

/// *body* as `requests`' `json=` writes it.
fn json_body(cx: TenantContext<'_>, body: &Json) -> Result<Vec<u8>, ConnectorError> {
    serde_json::to_vec(body).map_err(|error| ConnectorError::Setup {
        platform: cx.tenant.label.platform.clone(),
        tenant: cx.tenant.label.tenant.clone(),
        message: format!("the request body cannot be written: {error}"),
    })
}

/// A page of Graph's list: the rules it holds and the `@odata.nextLink` it
/// names; `None` when the answer is not such a page
/// ([`crate::reply::listed_page`]).
fn page_of(answer: &Answer) -> Option<(Vec<Json>, Option<String>)> {
    let page = answer.json()?;
    crate::reply::listed_page(page.get("value"), page.get("@odata.nextLink"))
}

/// A list of the answer's objects, as a key of either case holds it: `null`
/// is a value, and a member of another type is not there.
type Listed<T> = Member<Lenient<Vec<Lenient<Option<T>>>>>;

/// An advanced hunting answer: Graph writes its keys in either case.
#[derive(Default, Deserialize)]
struct Hunt {
    #[serde(default)]
    schema: Listed<Obj<Field>>,
    #[serde(default, rename = "Schema")]
    schema_capitalised: Listed<Obj<Field>>,
    #[serde(default)]
    results: Listed<Object>,
    #[serde(default, rename = "Results")]
    results_capitalised: Listed<Object>,
}

/// A column of an advanced hunting answer's schema.
#[derive(Default, Deserialize)]
struct Field {
    #[serde(default)]
    name: Member,
    #[serde(default, rename = "Name")]
    name_capitalised: Member,
    #[serde(default, rename = "type")]
    kind: Member,
    #[serde(default, rename = "Type")]
    kind_capitalised: Member,
}

/// What an advanced hunting answer holds: its schema as columns and its
/// results as rows; `None` when the answer is not JSON.
fn result_of(answer: &Answer) -> Option<(Vec<QueryColumn>, Vec<Row>)> {
    let hunt: Hunt = answer.read()?;
    let columns = hunt
        .schema
        .get()
        .or_else(|| hunt.schema_capitalised.get())
        .map(|schema| {
            schema
                .0
                .iter()
                .filter_map(|column| column.0.as_ref())
                .map(|Obj(field)| {
                    let name = first_filled(field.name.get(), field.name_capitalised.get());
                    let kind = first_filled(field.kind.get(), field.kind_capitalised.get());
                    QueryColumn {
                        name: name.map_or_else(|| "null".to_owned(), Json::to_text),
                        kind: kind.map(Json::to_text),
                    }
                })
                .collect()
        })
        .unwrap_or_default();
    let rows = hunt
        .results
        .get()
        .or_else(|| hunt.results_capitalised.get())
        .map(|results| {
            results
                .0
                .iter()
                .filter_map(|row| row.0.as_ref())
                .filter(|row| !row.is_empty())
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    Some((columns, rows))
}

/// Graph's error answer.
#[derive(Default, Deserialize)]
struct ErrorBody {
    #[serde(default, deserialize_with = "object_or_none")]
    error: Option<ErrorDetail>,
}

/// The `error` of Graph's error answer.
#[derive(Default, Deserialize)]
struct ErrorDetail {
    #[serde(default)]
    message: Member,
}

/// The JSON of an error answer, else its text, else a note.
fn error_body_value(answer: &Answer) -> Json {
    answer.quotable_json().unwrap_or_else(|| {
        let text = answer.text();
        if text.is_empty() {
            Json::Str(format!("(empty body, HTTP {})", answer.status))
        } else {
            Json::Str(text)
        }
    })
}

/// The error answer's body as text.
fn error_body(answer: &Answer) -> String {
    Json::to_text(&error_body_value(answer))
}

/// Graph's `error.message` as text, or the body.
fn error_message(answer: &Answer) -> String {
    let said = answer
        .read::<ErrorBody>()
        .and_then(|body| body.error)
        .and_then(|error| {
            error
                .message
                .get()
                .filter(|message| message.is_filled())
                .map(|message| Json::to_text(&answer.quoted(message)))
        });
    said.unwrap_or_else(|| error_body(answer))
}

/// `first` when it holds a value, else `second` when it does.
fn first_filled<'j>(first: Option<&'j Json>, second: Option<&'j Json>) -> Option<&'j Json> {
    first
        .filter(|value| value.is_filled())
        .or(second)
        .filter(|value| value.is_filled())
}

pub use opentide_schema::objects::platform::microsoft_defender::required_columns::{
    DEFENDER_XDR_TABLES, defender_xdr_tables_in_query, missing_required_column_groups,
    required_column_groups,
};

impl MicrosoftDefender {
    /// What a deploy does before its first rule: the Entra ID sign-in
    /// ([`Deployer::open`], and [`Prober::probe`]'s first step).
    async fn open_tenant(&self, cx: TenantContext<'_>) -> Result<(), ConnectorError> {
        self.token(cx)
            .await
            .map(|_| ())
            .map_err(|error| error.into_connector(&cx.tenant.label.tenant))
    }
}

impl Prober for MicrosoftDefender {
    /// Opens the tenant as a deploy does (the Entra ID sign-in), then reads
    /// the first page of custom detection rules: `GET .../detectionRules`, the
    /// collection URL a listing starts from (the recorded listing's), which
    /// writes nothing and needs the token. No `$top`: no recording shows Graph
    /// accepting it on this beta collection, and a 400 would fail every tenant.
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move {
            let tenant = &cx.tenant.label.tenant;
            self.open_tenant(cx).await?;
            let answer = self
                .graph(
                    cx,
                    crate::transport::Method::GET,
                    DETECTION_RULES_ENDPOINT,
                    None,
                )
                .await
                .map_err(|error| error.into_connector(tenant))?;
            probe_verdict(
                PLATFORM,
                tenant,
                "reading the detection rules",
                answer.status,
            )
        })
    }
}

/// The event of a rule created after its `GET` (or `PATCH`) found none.
pub const RULE_CREATED: &str = "microsoft_defender_rule_created";
/// The event of a rule updated in place, disabled included. After a read,
/// its field `changed` names where the stored rule differed ([`changes`]).
/// A rule the tenant already holds is [`RULE_UNCHANGED`] instead.
pub const RULE_UPDATED: &str = "microsoft_defender_rule_updated";
/// The event of a rule deleted.
pub const RULE_DELETED: &str = "microsoft_defender_rule_deleted";
/// The warning of a DISABLEMENT that found no rule with the id on the
/// tenant: nothing is created (microsoft-defender-1.0, Diagnostics).
pub const RULE_ABSENT: &str = "microsoft_defender_rule_absent";
/// The failure of a create Graph refused with `409` while no rule has the
/// id: another rule most likely holds the display name or the alert title
/// (one an earlier opentide release created, under its bare uuid or in 0.x,
/// or one created by hand), which Graph keeps reserved for a disabled rule
/// too (#1886).
pub const RULE_CONFLICT: &str = "microsoft_defender_rule_conflict";
/// The failure of a `404` that is not the rule's not-found (`names_rule`):
/// a route's, or not JSON, under a DELETION, a retire or a DISABLEMENT's read
/// or `PATCH`. The rule may still run, so it is never read as gone or
/// absent: nothing is written and the rule fails on the tenant
/// (microsoft-defender 1.11).
pub const ROUTE_NOT_FOUND: &str = "microsoft_defender_route_not_found";

/// What one rule's deploy did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sent {
    /// Created: `POST` after a `404` on the `GET` or the `PATCH`.
    Created,
    /// Updated: `PATCH`, the first or the one after a `409` on the `POST`.
    Updated,
    /// Nothing written: the tenant already holds the rule as the body has
    /// it ([`changes`]).
    Unchanged,
    /// A DISABLEMENT found no rule (`404`): nothing to disable.
    Absent,
    /// Deleted: `DELETE` answered `2xx`.
    Deleted,
}

impl Sent {
    /// The event `opentide deploy` logs for it.
    pub const fn event(self) -> &'static str {
        match self {
            Self::Created => RULE_CREATED,
            Self::Updated => RULE_UPDATED,
            Self::Unchanged => RULE_UNCHANGED,
            Self::Absent => RULE_ABSENT,
            Self::Deleted => RULE_DELETED,
        }
    }
}

/// What one rule's deploy did, and where the stored rule differed from the
/// body when that was read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deployed {
    /// The calls' result.
    pub sent: Sent,
    /// The paths where the stored rule differed, in Graph's names
    /// ([`changes`]). Empty when no stored rule was compared: a create, a
    /// delete, or the `PATCH` after a `409` (a rule another run created).
    pub changed: Vec<String>,
}

impl Deployed {
    /// *sent*, with no stored rule compared.
    const fn just(sent: Sent) -> Self {
        Self {
            sent,
            changed: Vec::new(),
        }
    }
}

/// The members of a stored rule Graph writes itself, by path: never a
/// difference when the body does not send them (microsoft-defender-1.3,
/// Stored rule comparison, item 2). `detectorId`, `isEnabled`,
/// `lastRunDetails`, `category` and `mitreTechniques` are deprecated;
/// `contentProvenance` is not in the beta docs (#3426); Graph derives
/// `period` from the frequency and mirrors `entityMappings` into
/// `impactedAssets`; and a lookback the body does not send is the one Graph
/// fixes for the frequency.
const SERVER_MEMBERS: [&str; 16] = [
    "id",
    "createdBy",
    "createdDateTime",
    "lastModifiedBy",
    "lastModifiedDateTime",
    "detectorId",
    "isEnabled",
    "lastRunDetails",
    "contentProvenance",
    "schedule.period",
    "schedule.nextRunDateTime",
    "schedule.lookback",
    "queryCondition.lastModifiedDateTime",
    "detectionAction.alertTemplate.impactedAssets",
    "detectionAction.alertTemplate.category",
    "detectionAction.alertTemplate.mitreTechniques",
];

/// The members Graph answers in its own form of a duration (`P1D` for the
/// `PT24H` opentide sends, `PT0S` for near real time), compared by their
/// seconds.
const DURATIONS: [&str; 2] = ["schedule.frequency", "schedule.lookback"];

/// The lists Graph does not keep in order, compared as sets: the alert's
/// tactics (specifications `specs/drift.md`, Read endpoints).
const SETS: [&str; 1] = ["detectionAction.alertTemplate.tactics"];

/// The objects whose members a difference is named by: the rule's, and
/// those of its `queryCondition`, `schedule`, `detectionAction` and
/// `alertTemplate`. A value below them (an entity mapping, an automated
/// action, the scope's device groups) is named by the member that holds it,
/// `detectionAction.alertTemplate.entityMappings`, as the spec's example
/// does: one name per key of the block.
const NAMED: [&str; 5] = [
    "",
    "queryCondition",
    "schedule",
    "detectionAction",
    "detectionAction.alertTemplate",
];

/// Where the stored rule *held* (the `GET {base}/{id}` answer) differs from
/// *sent* (the update body), as dotted paths in Graph's names, in the body's
/// order then the stored rule's; empty when the tenant holds the rule as the
/// body has it (microsoft-defender-1.3, Stored rule comparison):
///
/// 1. every member sent has the same value stored (a list the same items in
///    order, a number by its value, a duration by its seconds), and a
///    member the stored rule lacks matches an empty value sent (`null`,
///    `false`, `""`, `[]`, `{}`);
/// 2. every member stored that the body does not send is empty or is one
///    Graph writes itself (`SERVER_MEMBERS`);
/// 3. a held `status: autoDisabled` is a difference at `status`, unless the
///    body sends `disabled`: Defender's own disable is a disabled rule
///    (`same_status`);
/// 4. the alert's tactics are the same items in any order (`SETS`).
///
/// What cannot be read is a difference, never a skipped write: a stored rule
/// that is not an object (an empty answer, a page) names every member the
/// body sends. (A body with no member would write nothing either.)
pub fn changes(held: &Json, sent: &Json) -> Vec<String> {
    let Some(sent) = sent.as_object() else {
        // The compiled body is always an object; anything else is not
        // compared, and the write sends it as it is.
        return vec![String::new()];
    };
    let mut changed = Vec::new();
    match held.as_object() {
        Some(held) => differences("", sent, held, &mut changed),
        None => changed.extend(sent.keys().cloned()),
    }
    changed
}

/// `path.key`, or `key` at the rule.
fn joined(path: &str, key: &str) -> String {
    if path.is_empty() {
        key.to_owned()
    } else {
        format!("{path}.{key}")
    }
}

/// The members of the object at *path* that differ, into *changed*: those of
/// a [`NAMED`] object one by one, any other value whole.
fn differences(path: &str, sent: &Object, held: &Object, changed: &mut Vec<String>) {
    for (key, value) in sent {
        let at = joined(path, key);
        let same = match held.get(key) {
            Some(Json::Object(have)) if NAMED.contains(&at.as_str()) => {
                if let Json::Object(value) = value {
                    differences(&at, value, have, changed);
                    continue;
                }
                false
            }
            Some(have) if DURATIONS.contains(&at.as_str()) => same_duration(value, have),
            Some(have) if at == "status" => same_status(value, have),
            Some(have) if SETS.contains(&at.as_str()) => same_set(value, have),
            Some(have) => same(value, have),
            None => is_empty(value),
        };
        if !same {
            changed.push(at);
        }
    }
    for (key, have) in held {
        let at = joined(path, key);
        if !sent.contains_key(key) && !SERVER_MEMBERS.contains(&at.as_str()) && !is_empty(have) {
            changed.push(at);
        }
    }
}

/// The rule's `status` as the tenant holds it: the one sent, or, for a rule
/// expected disabled (`disabled` is sent), the `autoDisabled` Defender gives a
/// rule that keeps failing, which is disabled too. A held `autoDisabled` is a
/// difference for a rule expected enabled, and its member is `status`
/// (specifications `specs/drift.md`, The unchanged check). One check for the
/// deploy and for `opentide drift`.
fn same_status(sent: &Json, held: &Json) -> bool {
    match (sent.as_str(), held.as_str()) {
        (Some("disabled"), Some("autoDisabled")) => true,
        _ => same(sent, held),
    }
}

/// Two lists with the same items in any order ([`same`] item by item). One
/// that is not a list on both sides is compared as [`same`] does.
fn same_set(sent: &Json, held: &Json) -> bool {
    match (sent, held) {
        (Json::Array(sent), Json::Array(held)) => {
            let found = |items: &[Json], item: &Json| items.iter().any(|other| same(item, other));
            sent.iter().all(|item| found(held, item)) && held.iter().all(|item| found(sent, item))
        }
        _ => same(sent, held),
    }
}

/// Two durations, by their seconds: `P1D` is `PT24H`. One that does not read
/// as a duration is a difference.
fn same_duration(sent: &Json, held: &Json) -> bool {
    let seconds = |value: &Json| {
        value
            .as_str()
            .and_then(|text| opentide_compile::duration::sentinel_seconds(text).ok())
    };
    match (seconds(sent), seconds(held)) {
        (Some(sent), Some(held)) => sent == held,
        _ => false,
    }
}

/// Whether the value sent is the one stored: the same scalar (a number by
/// its value, `5` and `5.0` alike), the same items in the same order, an
/// object whose members are the same (a member missing on one side matches
/// an empty value on the other), or both empty.
fn same(sent: &Json, held: &Json) -> bool {
    match (sent, held) {
        (Json::Object(sent), Json::Object(held)) => {
            sent.iter().all(|(key, value)| match held.get(key) {
                Some(have) => same(value, have),
                None => is_empty(value),
            }) && held
                .iter()
                .all(|(key, have)| sent.contains_key(key) || is_empty(have))
        }
        (Json::Array(sent), Json::Array(held)) => {
            sent.len() == held.len() && sent.iter().zip(held).all(|(sent, held)| same(sent, held))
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

/// Whether a value is what Graph answers for a member nobody set: `null`,
/// `false`, an empty string or list, or an object whose members are all
/// empty. The last is read through nested objects, as the comparison is: an
/// update sends `automatedActions` with every kind `[]`, and a tenant that
/// drops the empty kinds can drop the object that held them.
fn is_empty(value: &Json) -> bool {
    match value {
        Json::Null | Json::Bool(false) => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.values().all(is_empty),
        _ => false,
    }
}

/// Whether an answer is a success.
const fn succeeded(status: u16) -> bool {
    status >= 200 && status < 300
}

impl MicrosoftDefender {
    /// A rule's failure on the tenant: Graph refused `verb` with `answer`.
    fn refused(
        cx: TenantContext<'_>,
        verb: &str,
        id: &str,
        answer: &Answer,
    ) -> crate::connector::DeployError {
        let tenant = &cx.tenant.label.tenant;
        crate::connector::DeployError::rule(
            crate::connector::DeployFailure::new(
                "tenant_refused",
                format!(
                    "Graph refused to {verb} detection rule {id} on tenant {tenant}: HTTP {} ({})",
                    answer.status,
                    error_message(answer)
                ),
            )
            .with_status(answer.status)
            .with_field("platform", PLATFORM)
            .with_field("tenant", tenant.as_str())
            .with_field("detail", error_body(answer)),
        )
    }

    /// A `404` to *verb* that is not *id*'s not-found (`names_rule`): the
    /// route's, or not JSON, so never the rule gone or absent
    /// ([`ROUTE_NOT_FOUND`]).
    fn route_not_found(
        cx: TenantContext<'_>,
        verb: &str,
        id: &str,
        answer: &Answer,
    ) -> crate::connector::DeployError {
        let mut error = Self::refused(cx, verb, id, answer);
        error.failure.code = ROUTE_NOT_FOUND;
        error.failure.message.push_str(
            "; the answer is not Graph's JSON not-found naming the rule, so it is the \
             route's: the rule is kept",
        );
        error
    }

    /// One Graph call of a deploy; a failure to send fails the tenant.
    async fn send(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        url: &str,
        body: Option<&Json>,
    ) -> Result<Answer, crate::connector::DeployError> {
        self.graph(cx, method, url, body)
            .await
            .map_err(|error| error.into_connector(&cx.tenant.label.tenant).into())
    }

    /// The rule *id* as the tenant stores it: `GET {base}/{id}` (a `GET`, so
    /// the retry policy sends it again after a transient answer). `None` on
    /// `404`, the only signal that the rule is absent; a `200` whose body is
    /// not JSON is `Json::Null`, which [`changes`] reads as a difference.
    /// Any other answer fails the rule on the tenant, and nothing is written
    /// (microsoft-defender-1.3, Deploy). When *disabling* (a DISABLEMENT,
    /// which creates nothing), only the rule's not-found (`names_rule`) is
    /// `None`, and any other `404` is [`ROUTE_NOT_FOUND`]: a rule that may
    /// still run is never skipped as absent (microsoft-defender 1.11). An
    /// upsert's `404` goes on to the create whatever its body.
    async fn stored(
        &self,
        cx: TenantContext<'_>,
        id: &str,
        url: &str,
        disabling: bool,
    ) -> Result<Option<Json>, crate::connector::DeployError> {
        let answer = self
            .send(cx, crate::transport::Method::GET, url, None)
            .await?;
        match answer.status {
            200 => Ok(Some(answer.json().unwrap_or_default())),
            404 if !disabling || names_rule(&answer, id) => Ok(None),
            404 => Err(Self::route_not_found(cx, "read", id, &answer)),
            _ => Err(Self::refused(cx, "read", id, &answer)),
        }
    }

    /// An active status (microsoft-defender-1.3, Deploy): `GET {base}/{id}`
    /// first. A rule the tenant holds as *body* has it is
    /// [`Sent::Unchanged`], and nothing is written; any other stored rule
    /// gets `PATCH {base}/{id}` with *body*, and the outcome names where it
    /// differed. A `404` on the `GET`, or on that `PATCH` (the rule was
    /// deleted between the two), leads to `POST {base}` with the body and
    /// `id`; a `409` on that `POST` (the rule was created meanwhile) gets
    /// one more `PATCH`, never another `POST`. When that `PATCH` answers
    /// `404` too, no rule has the id and the `409` was another rule's
    /// display name: [`RULE_CONFLICT`]. *id* is the Defender rule id
    /// ([`opentide_compile::microsoft_defender::rule_id_of`]).
    pub async fn upsert(
        &self,
        cx: TenantContext<'_>,
        id: &str,
        body: &Json,
    ) -> Result<Deployed, crate::connector::DeployError> {
        self.upsert_with(cx, id, body, body).await
    }

    /// [`MicrosoftDefender::upsert`] whose create (after a `404`) sends
    /// `create_shape` where the update sends `body` (#1891: the update's
    /// explicit defaults are not the create's).
    pub async fn upsert_with(
        &self,
        cx: TenantContext<'_>,
        id: &str,
        body: &Json,
        create_shape: &Json,
    ) -> Result<Deployed, crate::connector::DeployError> {
        use crate::transport::Method;
        let url = opentide_compile::microsoft_defender::rule_url(id);
        if let Some(held) = self.stored(cx, id, &url, false).await? {
            let changed = changes(&held, body);
            if changed.is_empty() {
                return Ok(Deployed::just(Sent::Unchanged));
            }
            let answer = self.send(cx, Method::PATCH, &url, Some(body)).await?;
            if succeeded(answer.status) {
                return Ok(Deployed {
                    sent: Sent::Updated,
                    changed,
                });
            }
            if answer.status != 404 {
                return Err(Self::refused(cx, "update", id, &answer));
            }
        }
        let create = opentide_compile::microsoft_defender::create_body(id, create_shape);
        let answer = self
            .send(cx, Method::POST, DETECTION_RULES_ENDPOINT, Some(&create))
            .await?;
        if succeeded(answer.status) {
            return Ok(Deployed::just(Sent::Created));
        }
        if answer.status != 409 {
            return Err(Self::refused(cx, "create", id, &answer));
        }
        let conflict = answer;
        let answer = self.send(cx, Method::PATCH, &url, Some(body)).await?;
        if succeeded(answer.status) {
            return Ok(Deployed::just(Sent::Updated));
        }
        if answer.status == 404 {
            return Err(Self::conflict(cx, id, &conflict));
        }
        Err(Self::refused(cx, "update", id, &answer))
    }

    /// [`RULE_CONFLICT`]: Graph refused to create *id* with *answer*'s `409`,
    /// and no rule has the id.
    fn conflict(cx: TenantContext<'_>, id: &str, answer: &Answer) -> crate::connector::DeployError {
        let tenant = &cx.tenant.label.tenant;
        crate::connector::DeployError::rule(
            crate::connector::DeployFailure::new(
                RULE_CONFLICT,
                format!(
                    "Graph refused to create detection rule {id} on tenant {tenant}: HTTP {} \
                     ({}). No rule has this id, so another rule most likely holds its \
                     display name or alert title: one an earlier opentide release created \
                     (under the bare uuid in 1.0.0, or in 0.x), or one created by hand. \
                     Graph keeps them reserved for a disabled rule too: delete that rule in \
                     the Defender portal (or rename both its name and its alert title), \
                     then deploy again",
                    answer.status,
                    error_message(answer)
                ),
            )
            .with_status(answer.status)
            .with_field("platform", PLATFORM)
            .with_field("tenant", tenant.as_str())
            .with_field("detail", error_body(answer)),
        )
    }

    /// A DISABLEMENT: `GET {base}/{id}`, then, unless the tenant holds the
    /// rule as *body* (`status: disabled`) has it ([`Sent::Unchanged`]),
    /// `PATCH {base}/{id}` with *body*. The rule's not-found (`names_rule`)
    /// on either creates nothing and is [`Sent::Absent`]; any other `404` is
    /// [`ROUTE_NOT_FOUND`] (microsoft-defender 1.11).
    pub async fn disable(
        &self,
        cx: TenantContext<'_>,
        id: &str,
        body: &Json,
    ) -> Result<Deployed, crate::connector::DeployError> {
        let url = opentide_compile::microsoft_defender::rule_url(id);
        let Some(held) = self.stored(cx, id, &url, true).await? else {
            return Ok(Deployed::just(Sent::Absent));
        };
        let changed = changes(&held, body);
        if changed.is_empty() {
            return Ok(Deployed::just(Sent::Unchanged));
        }
        let answer = self
            .send(cx, crate::transport::Method::PATCH, &url, Some(body))
            .await?;
        match answer.status {
            status if succeeded(status) => Ok(Deployed {
                sent: Sent::Updated,
                changed,
            }),
            404 if names_rule(&answer, id) => Ok(Deployed::just(Sent::Absent)),
            404 => Err(Self::route_not_found(cx, "disable", id, &answer)),
            _ => Err(Self::refused(cx, "disable", id, &answer)),
        }
    }

    /// What a deploy of *body* to the rule *id* would do, read and never
    /// written (microsoft-defender-1.5, Dry run): `GET {base}/{id}` alone, a
    /// `GET`, so the retry policy sends it again after a transient answer.
    /// A `404` is [`Sent::Created`], or, for a *disabling* (DISABLEMENT)
    /// body, [`Sent::Absent`] when it is the rule's not-found and
    /// [`ROUTE_NOT_FOUND`] otherwise; a stored rule that is the body ([`changes`]) is
    /// [`Sent::Unchanged`]; any other is [`Sent::Updated`], with the paths a
    /// write would replace. Any other answer is the read's failure, as a
    /// deploy's (`tenant_refused`, verb `read`).
    ///
    /// # Errors
    ///
    /// The `GET` was not sent, or Graph answered it other than `200` or
    /// `404`.
    pub async fn preview(
        &self,
        cx: TenantContext<'_>,
        id: &str,
        body: &Json,
        disabling: bool,
    ) -> Result<Deployed, crate::connector::DeployError> {
        let url = opentide_compile::microsoft_defender::rule_url(id);
        let Some(held) = self.stored(cx, id, &url, disabling).await? else {
            return Ok(Deployed::just(if disabling {
                Sent::Absent
            } else {
                Sent::Created
            }));
        };
        let changed = changes(&held, body);
        Ok(if changed.is_empty() {
            Deployed::just(Sent::Unchanged)
        } else {
            Deployed {
                sent: Sent::Updated,
                changed,
            }
        })
    }

    /// The `DELETE` of the rule *permit* is for.
    async fn send_delete(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<Answer, crate::connector::DeployError> {
        let url = opentide_compile::microsoft_defender::rule_url(&permit.spend());
        self.send(cx, crate::transport::Method::DELETE, &url, None)
            .await
    }

    /// A DELETION: `DELETE {base}/{id}`, of the rule *permit* is for. The rule's not-found
    /// (`names_rule`: the rule already gone) is a failure with status `404`,
    /// which `opentide deploy` reports as skipped; any other `404` (an empty
    /// body, HTML, a route that echoes the URL) is the route's,
    /// [`ROUTE_NOT_FOUND`], and fails the rule (microsoft-defender 1.11,
    /// #4435).
    pub async fn delete(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<Deployed, crate::connector::DeployError> {
        let id = &permit.id().to_owned();
        let answer = self.send_delete(cx, permit).await?;
        // The rule's not-found after a copy of the `DELETE` that may have run
        // is that copy's work (#5153).
        if succeeded(answer.status)
            || (answer.status == 404 && answer.earlier_copy_may_have_run && names_rule(&answer, id))
        {
            return Ok(Deployed::just(Sent::Deleted));
        }
        if answer.status == 404 && !names_rule(&answer, id) {
            return Err(Self::route_not_found(cx, "delete", id, &answer));
        }
        Err(Self::refused(cx, "delete", id, &answer))
    }
}

impl Deployer for MicrosoftDefender {
    /// The Entra ID sign-in, once: the first rule's request reuses its token.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(self.open_tenant(cx))
    }

    /// One rule by its Defender rule id
    /// ([`opentide_compile::microsoft_defender::rule_id_of`] of
    /// `request.rule_id`, the rule's uuid or that id), with the compiled
    /// update body: [`MicrosoftDefender::upsert`] for a create or an update,
    /// [`MicrosoftDefender::disable`], [`MicrosoftDefender::delete`]. No id
    /// is recorded: `remote_id` is the rule id while the rule exists.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.clone();
            // A token Entra ID did not issue fails the tenant, whatever its
            // answer: the tenant signs in first (on its kept token, if any).
            self.token(cx).await.map_err(|error| {
                let mut failed = crate::connector::DeployError::from(error.into_connector(&tenant));
                failed.scope = crate::connector::DeployScope::Tenant;
                failed
            })?;
            let id = opentide_compile::microsoft_defender::rule_id_of(&request.rule_id);
            let body = || -> Result<Json, crate::connector::DeployError> {
                serde_json::from_slice(&request.body).map_err(|error| {
                    ConnectorError::Setup {
                        platform: PLATFORM.into(),
                        tenant: tenant.clone(),
                        message: format!("the compiled rule is not JSON: {error}"),
                    }
                    .into()
                })
            };
            let Deployed { sent, changed } = match request.operation {
                Operation::Create | Operation::Update => {
                    let update = body()?;
                    // A request built without a create body creates from the update's.
                    let create = match &request.create_body {
                        Some(bytes) => serde_json::from_slice(bytes).map_err(|error| {
                            crate::connector::DeployError::from(ConnectorError::Setup {
                                platform: PLATFORM.into(),
                                tenant: tenant.clone(),
                                message: format!("the compiled create is not JSON: {error}"),
                            })
                        })?,
                        None => update.clone(),
                    };
                    self.upsert_with(cx, &id, &update, &create).await?
                }
                Operation::Disable => self.disable(cx, &id, &body()?).await?,
                Operation::Delete => {
                    // The address opentide derives from the rule's uuid.
                    match request.cleared().permit(&id, Identity::Proven) {
                        Ok(permit) => self.delete(cx, permit).await?,
                        Err(why) => return kept_delete("Defender rule", &id, (&tenant, None), why),
                    }
                }
            };
            let mut warnings = Vec::new();
            if sent == Sent::Absent {
                warnings.push(DeployWarning::new(
                    RULE_ABSENT,
                    format!("rule {id} is not on tenant '{tenant}': nothing to disable"),
                ));
            }
            let mut event =
                crate::connector::DeployEvent::new(sent.event()).with_field("rule_id", id.clone());
            if !changed.is_empty() {
                // What the write replaced (microsoft-defender-1.3, Deploy):
                // a change made on the tenant is seen before it is gone.
                event = event.with_field("changed", changed.join(", "));
            }
            Ok(DeployOutcome {
                id_change: None,
                sysdig: None,
                sysdig_beside: None,
                events: vec![event],
                remote_id: matches!(sent, Sent::Created | Sent::Updated | Sent::Unchanged)
                    .then_some(id),
                operation: match sent {
                    Sent::Created => Operation::Create,
                    Sent::Deleted => Operation::Delete,
                    Sent::Updated | Sent::Unchanged | Sent::Absent => request.operation,
                },
                warnings,
                released: false,
            })
        })
    }

    /// A closed change's staging copy (microsoft-defender 1.9, retiring a
    /// closed pull request): `DELETE {base}/{id}`, with no read first, and
    /// only when *id* is opentide's own, `opentide-` and the lower-case uuid
    /// of the rule: the id is the proof, as Graph holds no other opentide
    /// object under it. The rule's not-found (`names_rule`) is gone, as a
    /// `DELETION`'s is; any other `404` is the route's and fails the copy
    /// with [`ROUTE_NOT_FOUND`] (microsoft-defender 1.11).
    ///
    /// # Errors
    ///
    /// Any other answer to the `DELETE` (the rule's failure: the caller
    /// keeps the binding), or a sign-in or send that fails (the tenant's).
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
}

impl MicrosoftDefender {
    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &crate::connector::StagedDelete,
    ) -> Result<crate::connector::Retired, crate::connector::DeployError> {
        use crate::connector::Retired;
        let id = request.id();
        let own = format!(
            "{}{}",
            opentide_compile::microsoft_defender::RULE_ID_PREFIX,
            request.uuid().to_ascii_lowercase()
        );
        if id != own {
            return Ok(Retired::Left(format!(
                "Defender rule {id:?} is not proven opentide's: retire deletes only {own}, \
                 the id deploy writes for the rule"
            )));
        }
        let tenant = cx.tenant.label.tenant.clone();
        self.token(cx).await.map_err(|error| {
            let mut failed = crate::connector::DeployError::from(error.into_connector(&tenant));
            failed.scope = crate::connector::DeployScope::Tenant;
            failed
        })?;
        let permit = match request.permit(&format!("Defender rule {id:?}"), &tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        let answer = self.send_delete(cx, permit).await?;
        match answer.status {
            status if succeeded(status) => Ok(Retired::Deleted),
            404 if names_rule(&answer, id) => {
                Ok(Retired::Gone.deleted_if(answer.earlier_copy_may_have_run))
            }
            404 => Err(Self::route_not_found(cx, "delete", id, &answer)),
            _ => Err(Self::refused(cx, "delete", id, &answer)),
        }
    }
}

/// What Graph does to a custom detection rule between the `PATCH` and the
/// `GET`, as [`changes`] reads it (`opentide drift`'s explanation): the
/// members Graph writes itself (`SERVER_MEMBERS`), a duration in its own
/// form (`P1D` for `PT24H`, `DURATIONS`), the tactics as a set, and an
/// object whose members are all empty as a member left out (`automatedActions`
/// with every kind `[]`). A `PATCH` keeps what it does not send, so a member
/// set by hand on the tenant is a difference, as [`changes`] has it.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &SERVER_MEMBERS,
    report_added: true,
    default: all_empty,
    omitted: all_empty,
    required: &[],
    null_is_absent: false,
    empties_equal: true,
    // `changes` reads a held `false` as empty, at the top level too.
    false_is_empty: true,
    durations: &DURATIONS,
    seconds: drift_seconds,
    sets: &SETS,
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    secrets: &[],
};

/// [`DRIFT`]'s defaults and omitted members: a value that is empty through
/// its nested objects ([`is_empty`]), as [`changes`] reads Graph's answer.
fn all_empty(_: &str, value: &Json) -> bool {
    is_empty(value)
}

/// [`DRIFT`]'s durations: an ISO 8601 duration's seconds, in opentide's form
/// or Graph's.
fn drift_seconds(text: &str) -> Option<i64> {
    opentide_compile::duration::sentinel_seconds(text)
        .ok()
        .and_then(|seconds| i64::try_from(seconds).ok())
}

/// Whether a `404` of the rule `id` is Graph's answer for a rule that does
/// not exist (microsoft-defender 1.11, the rule's not-found): a JSON object
/// whose `error.message` is a string that contains the id and not `/<id>`,
/// both compared case-insensitively. The request path ends in `/<id>`, so a
/// route's `404` that echoes the request URI or path (ASP.NET's `No HTTP
/// resource was found that matches the request URI '…'`, a proxy's `The
/// requested URL /beta/…/<id> was not found`) is not it, nor is an HTML or
/// other non-JSON body, nor one with no `error.message`: every rule of the
/// tenant would read alike behind that route.
fn names_rule(answer: &Answer, id: &str) -> bool {
    let Some(body) = answer.json() else {
        return false;
    };
    let Some(message) = body
        .get("error")
        .and_then(|error| error.get("message"))
        .and_then(Json::as_str)
    else {
        return false;
    };
    let message = message.to_lowercase();
    let id = id.to_lowercase();
    message.contains(&id) && !message.contains(&format!("/{id}"))
}

impl crate::connector::Auditor for MicrosoftDefender {
    /// The `GET {base}/{id}` a deploy makes before it writes, and the verdict
    /// of the deploy's own check ([`changes`]): the rule is in sync when a
    /// deploy would not write it. [`DRIFT`] lists the fields that differ. The
    /// rule's not-found (`names_rule`) is a missing rule; any other `404`,
    /// and a `401` or `403`, fail the tenant (microsoft-defender 1.11).
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        Box::pin(async move {
            use crate::connector::{AuditError, AuditFailure};
            self.open_tenant(cx).await?;
            let id = opentide_compile::microsoft_defender::rule_id_of(&request.rule_id);
            let url = opentide_compile::microsoft_defender::rule_url(&id);
            let answer = self
                .graph(cx, crate::transport::Method::GET, &url, None)
                .await
                .map_err(|error| AuditError::of(&error.into_connector(&cx.tenant.label.tenant)))?;
            let held = match answer.status {
                200 => Some(
                    answer
                        .json()
                        .ok_or(AuditError::new(AuditFailure::Unreadable))?,
                ),
                404 if names_rule(&answer, &id) => None,
                404 => return Err(AuditError::with_status(AuditFailure::Route, 404)),
                status => return Err(AuditError::answered(status)),
            };
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has
/// none): [`changes`] decides, [`DRIFT`] explains, each on the body of the
/// dry run's one write ([`crate::drift::sent_body`]) with its placeholders
/// replaced by what the tenant holds. A rule expected disabled
/// that the tenant does not hold is in sync: a DISABLEMENT creates nothing
/// (microsoft-defender-1.3, Deploy).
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
            !changes(
                held,
                &crate::drift::resolve_placeholders(crate::drift::sent_body(&request.body), held),
            )
            .is_empty()
        },
        |held| {
            let sent =
                crate::drift::resolve_placeholders(crate::drift::sent_body(&request.body), held);
            crate::drift::diff(&sent, held, &DRIFT)
        },
    )
}

impl QueryRunner for MicrosoftDefender {
    /// An advanced hunting query over the request's window; the 30-day
    /// retention is counted from now.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(
            async move { MicrosoftDefender::run(self, cx, request, jiff::Timestamp::now()).await },
        )
    }
}

impl LiveValidator for MicrosoftDefender {
    /// A search for one row over the request's window, then the columns a
    /// custom detection needs.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move { self.check(cx, request, jiff::Timestamp::now()).await })
    }
}

impl Platform for MicrosoftDefender {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::answer::answer_to_bearer;

    /// The `body` of a fixture under `tests/fixtures/microsoft_defender/`.
    fn golden(name: &str) -> Json {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/microsoft_defender")
            .join(name);
        let text = std::fs::read_to_string(path).unwrap();
        Json::parse(&text).unwrap().get("body").unwrap().clone()
    }

    /// The update golden's body, and the same rule as Graph stores it.
    fn update_and_stored() -> (Json, Json) {
        (
            golden("rule-microsoft-defender.update.api.json"),
            golden("rule-microsoft-defender.get.api.json"),
        )
    }

    /// *value* at the dotted *path* of *rule*, set (`Some`) or removed.
    fn edit(rule: &mut Json, path: &str, value: Option<Json>) {
        let (parent, key) = path.rsplit_once('.').unwrap_or(("", path));
        let mut at = rule;
        for step in parent.split('.').filter(|step| !step.is_empty()) {
            at = at.get_mut(step).unwrap();
        }
        let object = at.as_object_mut().unwrap();
        match value {
            Some(value) => {
                object.insert(key.to_owned(), value);
            }
            None => {
                object.shift_remove(key);
            }
        }
    }

    /// The spec's acceptance test (#3404): the fixture rule as Graph stores
    /// it, with every member Graph writes itself, its own duration forms and
    /// the empty kinds dropped, is the update golden's body.
    #[test]
    fn the_stored_fixture_rule_is_the_update_golden() {
        let (sent, held) = update_and_stored();
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
    }

    /// A held `autoDisabled` is a difference at `status` for a rule sent
    /// `enabled`, and is the disabled rule sent `disabled`: the check the
    /// deploy and `opentide drift` share (specifications `specs/drift.md`,
    /// The unchanged check).
    #[test]
    fn an_auto_disabled_rule_differs_unless_it_is_sent_disabled() {
        let (mut sent, mut held) = update_and_stored();
        edit(&mut held, "status", Some(Json::str("autoDisabled")));
        assert_eq!(changes(&held, &sent), ["status"]);
        edit(&mut sent, "status", Some(Json::str("disabled")));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        // Only Defender's own disable is the disabled rule: any other status
        // differs from a disabled one, and a disabled one from an enabled one.
        edit(&mut held, "status", Some(Json::str("enabled")));
        assert_eq!(changes(&held, &sent), ["status"]);
        edit(&mut held, "status", Some(Json::str("disabled")));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut sent, "status", Some(Json::str("enabled")));
        assert_eq!(changes(&held, &sent), ["status"]);
        edit(&mut sent, "status", Some(Json::str("autoDisabled")));
        edit(&mut held, "status", Some(Json::str("autoDisabled")));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
    }

    /// `changes` reads a held `false` as empty (`is_empty`), a member at the
    /// top level included, and the explanation agrees ([`DRIFT`]'s
    /// `false_is_empty`): a flag Graph answers `false` is no difference, one
    /// it answers `true` is.
    #[test]
    fn a_held_false_nobody_sent_is_empty_for_the_check_and_the_explanation() {
        let (sent, mut held) = update_and_stored();
        edit(&mut held, "someFlag", Some(Json::Bool(false)));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        assert!(crate::drift::diff(&sent, &held, &DRIFT).is_empty());
        edit(&mut held, "someFlag", Some(Json::Bool(true)));
        assert_eq!(changes(&held, &sent), ["someFlag"]);
        let found = crate::drift::diff(&sent, &held, &DRIFT);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].path, "someFlag");
    }

    /// Graph does not keep the tactics in order: a reordered list is the same
    /// rule for the deploy and for drift, a changed one is not.
    #[test]
    fn the_tactics_are_a_set() {
        let path = ["detectionAction", "alertTemplate", "tactics"].join(".");
        let (sent, mut held) = update_and_stored();
        let tactics = |rule: &Json| {
            rule.get("detectionAction")
                .and_then(|action| action.get("alertTemplate"))
                .and_then(|template| template.get("tactics"))
                .and_then(Json::as_array)
                .unwrap()
                .clone()
        };
        let mut reordered = tactics(&held);
        reordered.reverse();
        assert_ne!(reordered, tactics(&held));
        edit(&mut held, &path, Some(Json::Array(reordered.clone())));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        reordered.pop();
        edit(&mut held, &path, Some(Json::Array(reordered)));
        assert_eq!(changes(&held, &sent), std::slice::from_ref(&path));
        // The items inside a tactic stay as sent.
        edit(&mut held, &path, Some(Json::Array(tactics(&sent))));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
    }

    /// RFC 0024 §11.2 item 2: the update sends `recommendedActions: ""` for a
    /// block that dropped its recommendation, and [`changes`] is the verdict
    /// the deploy and a drift check share. A tenant that still holds the text
    /// differs; one that holds none (empty, `null` or the member dropped) does
    /// not; a changed text differs too.
    #[test]
    fn a_recommendation_is_compared_by_its_text_and_an_empty_one_is_none() {
        let path = "detectionAction.alertTemplate.recommendedActions";
        let (mut sent, mut held) = update_and_stored();
        let text = "Review the command line and isolate the device if it is malicious.";
        assert_eq!(
            held.get("detectionAction")
                .and_then(|action| action.get("alertTemplate"))
                .and_then(|template| template.get("recommendedActions"))
                .and_then(Json::as_str),
            Some(text)
        );
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut sent, path, Some(Json::str("")));
        assert_eq!(changes(&held, &sent), [path]);
        edit(&mut held, path, Some(Json::str("")));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut held, path, Some(Json::Null));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut held, path, None);
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut sent, path, Some(Json::str("New text.")));
        assert_eq!(changes(&held, &sent), [path]);
        edit(&mut held, path, Some(Json::str(text)));
        assert_eq!(changes(&held, &sent), [path]);
        edit(&mut held, path, Some(Json::str("New text.")));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
    }

    /// Graph stores 24 hours as `P1D` and near real time as `PT0S`: a
    /// duration is compared by its seconds, both ways.
    #[test]
    fn a_duration_is_compared_by_its_seconds() {
        let (mut sent, mut held) = update_and_stored();
        for (ours, graphs) in [("PT24H", "P1D"), ("PT0H", "PT0S"), ("PT1H", "PT60M")] {
            edit(&mut sent, "schedule.frequency", Some(Json::str(ours)));
            edit(&mut held, "schedule.frequency", Some(Json::str(graphs)));
            edit(&mut sent, "schedule.lookback", Some(Json::str(graphs)));
            edit(&mut held, "schedule.lookback", Some(Json::str(ours)));
            assert_eq!(changes(&held, &sent), Vec::<String>::new(), "{ours}");
        }
        // A different duration, or one that does not read as a duration
        // (even the same text), is a difference.
        edit(&mut held, "schedule.frequency", Some(Json::str("PT3H")));
        edit(&mut sent, "schedule.lookback", Some(Json::str("4 hours")));
        edit(&mut held, "schedule.lookback", Some(Json::str("4 hours")));
        assert_eq!(
            changes(&held, &sent),
            ["schedule.frequency", "schedule.lookback"]
        );
        // A duration is read only where the rule has one.
        edit(&mut sent, "schedule.lookback", Some(Json::str("PT4H")));
        edit(&mut held, "schedule.lookback", Some(Json::str("PT4H")));
        edit(&mut sent, "displayName", Some(Json::str("PT24H")));
        edit(&mut held, "displayName", Some(Json::str("P1D")));
        assert_eq!(changes(&held, &sent), ["displayName", "schedule.frequency"]);
    }

    /// A drift is named by its path in Graph's names; below the alert
    /// template a value is named whole, as the spec's example does.
    #[test]
    fn a_drift_names_its_paths() {
        let (sent, mut held) = update_and_stored();
        edit(&mut held, "schedule.frequency", Some(Json::str("PT3H")));
        let mappings = held
            .get_mut("detectionAction")
            .and_then(|action| action.get_mut("alertTemplate"))
            .and_then(|template| template.get_mut("entityMappings"))
            .and_then(|mappings| mappings.get_mut("hosts"))
            .unwrap();
        let Json::Array(hosts) = mappings else {
            panic!("hosts is a list")
        };
        hosts[0]
            .as_object_mut()
            .unwrap()
            .insert("nameColumn".into(), Json::str("HostName"));
        assert_eq!(
            changes(&held, &sent).join(", "),
            "schedule.frequency, detectionAction.alertTemplate.entityMappings"
        );
        // A member below the alert template that the body sends and Graph
        // dropped is named, as a list in another order is.
        let (sent, mut held) = update_and_stored();
        edit(
            &mut held,
            "detectionAction.automatedActions.isolateDevices",
            None,
        );
        edit(
            &mut held,
            "detectionAction.alertTemplate.tactics",
            Some(Json::Array(Vec::new())),
        );
        edit(&mut held, "queryCondition.queryText", Some(Json::str("x")));
        assert_eq!(
            changes(&held, &sent),
            [
                "queryCondition.queryText",
                "detectionAction.alertTemplate.tactics",
                "detectionAction.automatedActions",
            ]
        );
    }

    /// A member stored that the body does not send is a difference unless it
    /// is empty or one Graph writes itself; the lookback Graph fixes is one
    /// only when the body sends none.
    #[test]
    fn a_member_the_body_does_not_send_is_a_difference_unless_graph_writes_it() {
        let (mut sent, mut held) = update_and_stored();
        edit(&mut sent, "schedule.lookback", None);
        edit(&mut held, "schedule.lookback", Some(Json::str("PT12H")));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut sent, "schedule.lookback", Some(Json::str("PT4H")));
        assert_eq!(changes(&held, &sent), ["schedule.lookback"]);
        let (sent, mut held) = update_and_stored();
        for (path, value) in [
            ("id", Json::str("x")),
            ("createdBy", Json::str("x")),
            ("createdDateTime", Json::str("x")),
            ("lastModifiedBy", Json::str("x")),
            ("lastModifiedDateTime", Json::str("x")),
            ("detectorId", Json::str("x")),
            ("isEnabled", Json::Bool(true)),
            ("lastRunDetails", Json::str("x")),
            ("contentProvenance", Json::str("x")),
            ("schedule.period", Json::str("1H")),
            ("schedule.nextRunDateTime", Json::str("x")),
            ("queryCondition.lastModifiedDateTime", Json::str("x")),
            (
                "detectionAction.alertTemplate.impactedAssets",
                Json::str("x"),
            ),
            ("detectionAction.alertTemplate.category", Json::str("x")),
            (
                "detectionAction.alertTemplate.mitreTechniques",
                Json::str("x"),
            ),
            // Empty members of any kind.
            ("emptyText", Json::str("")),
            ("emptyFalse", Json::Bool(false)),
            ("emptyNull", Json::Null),
            ("schedule.emptyList", Json::Array(Vec::new())),
            ("schedule.emptyObject", Json::Object(Object::new())),
        ] {
            edit(&mut held, path, Some(value));
            assert_eq!(changes(&held, &sent), Vec::<String>::new(), "{path}");
        }
        // A server member's name elsewhere is no server member, and a
        // member set on the tenant only is named.
        for path in [
            "schedule.id",
            "queryCondition.period",
            "detectionAction.isEnabled",
            "detectionAction.alertTemplate.lastModifiedBy",
            "detectionAction.automatedActions.impactedAssets",
            "status2",
        ] {
            let (sent, mut held) = update_and_stored();
            edit(&mut held, path, Some(Json::Bool(true)));
            let named = if path.starts_with("detectionAction.automatedActions") {
                "detectionAction.automatedActions"
            } else {
                path
            };
            assert_eq!(changes(&held, &sent), [named], "{path}");
        }
        // Below a named object, a member stored only is a difference too.
        edit(
            &mut held,
            "detectionAction.alertTemplate.customDetails.Extra",
            Some(Json::str("Column")),
        );
        assert_eq!(
            changes(&held, &sent),
            ["detectionAction.alertTemplate.customDetails"]
        );
    }

    /// A member the stored rule lacks matches an empty value sent, and only
    /// an empty one; empty values match each other whatever their kind.
    #[test]
    fn a_missing_member_is_an_empty_value() {
        let (mut sent, mut held) = update_and_stored();
        for (path, value) in [
            ("schedule.none", Json::Null),
            ("schedule.no", Json::Bool(false)),
            ("schedule.blank", Json::str("")),
            ("schedule.list", Json::Array(Vec::new())),
            ("schedule.object", Json::Object(Object::new())),
        ] {
            edit(&mut sent, path, Some(value));
        }
        edit(
            &mut held,
            "detectionAction.alertTemplate.customDetails",
            Some(Json::Null),
        );
        edit(
            &mut sent,
            "detectionAction.alertTemplate.customDetails",
            Some(Json::Object(Object::new())),
        );
        // An object of empty members is empty too, through nested objects.
        let nested = Json::object([(
            "kinds",
            Json::object([
                ("none", Json::Array(Vec::new())),
                ("off", Json::Bool(false)),
            ]),
        )]);
        edit(&mut sent, "schedule.nested", Some(nested.clone()));
        edit(&mut held, "schedule.storedOnly", Some(nested));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut sent, "schedule.yes", Some(Json::Bool(true)));
        edit(&mut sent, "schedule.zero", Some(Json::Int(0)));
        assert_eq!(changes(&held, &sent), ["schedule.yes", "schedule.zero"]);
    }

    /// A list is the same items in the same order, each compared as a
    /// value is: an item Graph stores without a member sent empty, or with a
    /// number in another form, is the same item.
    #[test]
    fn a_list_is_compared_item_by_item() {
        let (mut sent, mut held) = update_and_stored();
        let item = |extra: Option<(&str, Json)>| {
            let mut members = vec![("deviceIdColumn", Json::str("DeviceId"))];
            members.extend(extra);
            Json::Array(vec![Json::object(members), Json::Int(5)])
        };
        let path = "detectionAction.alertTemplate.entityMappings.hosts";
        edit(
            &mut sent,
            path,
            Some(item(Some(("nameColumn", Json::Null)))),
        );
        let mut stored = item(None);
        if let Json::Array(items) = &mut stored {
            items[1] = Json::Float(5.0);
        }
        edit(&mut held, path, Some(stored));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        // Another order, or another length, is a difference.
        let mut reversed = item(None);
        if let Json::Array(items) = &mut reversed {
            items.reverse();
        }
        edit(&mut held, path, Some(reversed));
        assert_eq!(
            changes(&held, &sent),
            ["detectionAction.alertTemplate.entityMappings"]
        );
        edit(&mut held, path, Some(Json::Array(vec![Json::Int(5)])));
        assert_eq!(
            changes(&held, &sent),
            ["detectionAction.alertTemplate.entityMappings"]
        );
    }

    /// A number is compared by its value; other scalars by theirs.
    #[test]
    fn a_number_is_compared_by_its_value() {
        let (mut sent, mut held) = update_and_stored();
        edit(&mut sent, "schedule.count", Some(Json::Int(5)));
        edit(&mut held, "schedule.count", Some(Json::Float(5.0)));
        edit(&mut sent, "schedule.big", Some(Json::UInt(u64::MAX)));
        edit(&mut held, "schedule.big", Some(Json::UInt(u64::MAX)));
        assert_eq!(changes(&held, &sent), Vec::<String>::new());
        edit(&mut held, "schedule.count", Some(Json::Float(5.5)));
        edit(
            &mut held,
            "schedule.big",
            Some(Json::str("18446744073709551615")),
        );
        assert_eq!(changes(&held, &sent), ["schedule.count", "schedule.big"]);
        // Inside a value named whole too.
        let (sent, mut held) = update_and_stored();
        edit(
            &mut held,
            "detectionAction.incidentConfiguration.isExcludedFromIncidentCorrelation",
            Some(Json::Bool(false)),
        );
        assert_eq!(
            changes(&held, &sent),
            ["detectionAction.incidentConfiguration"]
        );
    }

    /// What cannot be read is a difference, never a skipped write.
    #[test]
    fn a_stored_rule_that_cannot_be_read_differs_everywhere() {
        let (sent, _) = update_and_stored();
        let every: Vec<String> = sent.as_object().unwrap().keys().cloned().collect();
        for held in [Json::Null, Json::str("<html>"), Json::Array(Vec::new())] {
            assert_eq!(changes(&held, &sent), every);
        }
        // A named object stored as something else is named.
        let (sent, mut held) = update_and_stored();
        edit(&mut held, "schedule", Some(Json::str("PT1H")));
        assert_eq!(changes(&held, &sent), ["schedule"]);
        let (mut sent, held) = update_and_stored();
        edit(&mut sent, "schedule", Some(Json::str("PT1H")));
        assert_eq!(changes(&held, &sent), ["schedule"]);
        // A body that is not an object is always written.
        assert_eq!(changes(&held, &Json::Null), [""]);
        assert_eq!(changes(&Json::Null, &Json::Null), [""]);
    }

    /// An answer with `body`, status `status`.
    fn answered(status: u16, body: &str) -> Answer {
        let mut answer = answer_to_bearer(body);
        answer.status = status;
        answer
    }

    /// A hunting query's failure names the status and `error.code`
    /// (#3425): a 403 is the tenant's, a 5xx, a 408 or a 429 inconclusive,
    /// any other status a refusal of the query.
    #[test]
    fn a_failed_hunting_query_is_named_by_its_status_and_code() {
        let failure = |status: u16, body: &str| hunting_failure(&answered(status, body), "lab");
        let unavailable = r#"{"error":{"code":"ServiceUnavailable","message":"Try later"}}"#;
        match failure(503, unavailable) {
            ConnectorError::Inconclusive {
                message,
                status,
                detail,
                ..
            } => assert_eq!(
                (message.as_str(), status, detail.as_deref()),
                (
                    "Graph answered the hunting query with HTTP 503 (ServiceUnavailable) on lab",
                    503,
                    Some("Try later")
                )
            ),
            other => panic!("{other:?}"),
        }
        let syntax = r#"{"error":{"code":"BadRequest","message":"Syntax error near 'whre'"}}"#;
        assert_eq!(
            failure(400, syntax).text(),
            "Graph refused the hunting query with HTTP 400 (BadRequest) on lab: Syntax error \
             near 'whre'"
        );
        assert!(matches!(
            failure(400, syntax),
            ConnectorError::Refused { .. }
        ));
        match failure(403, r#"{"error":{"code":"Forbidden","message":"no"}}"#) {
            ConnectorError::Authentication { message, .. } => assert_eq!(
                message,
                "Graph refused the hunting query with HTTP 403 (Forbidden) on lab: the app \
                 registration needs ThreatHunting.Read.All: no"
            ),
            other => panic!("{other:?}"),
        }
        for (status, inconclusive) in [
            (404, false),
            (407, false),
            (408, true),
            (429, true),
            (499, false),
            (500, true),
            (599, true),
        ] {
            assert_eq!(
                matches!(failure(status, "{}"), ConnectorError::Inconclusive { .. }),
                inconclusive,
                "{status}"
            );
        }
    }

    /// What the list reads of a page: the rules of `value` and the
    /// `@odata.nextLink`, none when it is absent, `null` or empty. Any other
    /// answer is no page: read as an empty or a last one, it would leave rules
    /// out in silence (#4803).
    #[test]
    fn a_page_gives_its_rules_and_its_link_and_anything_else_is_no_page() {
        let page = |body: &str| {
            page_of(&answered(200, body))
                .map(|(items, link)| (items.iter().map(Json::to_compact).collect::<Vec<_>>(), link))
        };
        assert_eq!(
            page(r#"{"value":[{"b":1,"a":2}],"@odata.nextLink":"https://x/y"}"#),
            Some((vec![r#"{"b":1,"a":2}"#.into()], Some("https://x/y".into())))
        );
        for last in [
            r#"{"value":[]}"#,
            r#"{"value":[],"@odata.nextLink":null}"#,
            r#"{"value":[],"@odata.nextLink":""}"#,
        ] {
            assert_eq!(page(last), Some((Vec::new(), None)), "{last}");
        }
        for body in [
            r#"{"value":[{},3]}"#,
            r#"{"value":{"a":1},"@odata.nextLink":""}"#,
            r#"{"value":"x","@odata.nextLink":5}"#,
            r#"{"value":null,"@odata.nextLink":null}"#,
            r#"{"value":[],"@odata.nextLink":[1]}"#,
            r#"{"nextLink":"https://x/y"}"#,
            "{}",
            "[1,2]",
            "null",
        ] {
            assert_eq!(page(body), None, "{body}");
        }
        assert_eq!(page("<html>"), None);
    }

    /// An advanced hunting answer's columns and rows, as Graph writes them
    /// in either case: the lower case key wins when it is there (even as
    /// `null`), a column is named by its filled `name` or `Name`, and a row
    /// that is empty or no object is no row.
    #[test]
    fn a_hunting_answer_reads_its_schema_and_results_in_either_case() {
        let result = |body: &str| {
            result_of(&answered(200, body)).map(|(columns, rows)| {
                (
                    columns
                        .into_iter()
                        .map(|column| (column.name, column.kind))
                        .collect::<Vec<_>>(),
                    rows.into_iter()
                        .map(|row| Json::Object(row).to_compact())
                        .collect::<Vec<_>>(),
                )
            })
        };
        let column = |name: &str, kind: &str| (name.to_owned(), Some(kind.to_owned()));
        assert_eq!(
            result(
                r#"{"Schema":[{"Name":"a","Type":"string"},{"name":"b","type":"long"},{"name":"","Name":"c","Type":"int"},{"name":"d"},{},"x",7],"Results":[{"a":"1"},{},"x",null,{"b":2,"a":1}]}"#
            ),
            Some((
                vec![
                    column("a", "string"),
                    column("b", "long"),
                    column("c", "int"),
                    ("d".to_owned(), None),
                    ("null".to_owned(), None),
                ],
                vec![r#"{"a":"1"}"#.to_owned(), r#"{"b":2,"a":1}"#.to_owned()]
            ))
        );
        // A key that is there, `null` included, hides the other case.
        assert_eq!(
            result(r#"{"schema":null,"Schema":[{"Name":"a"}],"results":null,"Results":[{"a":1}]}"#),
            Some((Vec::new(), Vec::new()))
        );
        assert_eq!(
            result(r#"{"schema":[{"name":null,"Name":"x","type":5}]}"#),
            Some((vec![("x".to_owned(), Some("5".to_owned()))], Vec::new()))
        );
        for body in [
            r#"{"Schema":"x","Results":"x"}"#,
            r#"{"Schema":{"a":1},"Results":{"a":1}}"#,
            "{}",
            "[1]",
            "null",
        ] {
            assert_eq!(result(body), Some((Vec::new(), Vec::new())), "{body}");
        }
        assert_eq!(result("<html>"), None);
    }

    /// Graph's `error.message` as text when `error` is an object that has a
    /// filled one, else the whole body (or the text of what is not JSON).
    #[test]
    fn an_error_says_its_message_or_the_body() {
        let message = |status: u16, body: &str| error_message(&answered(status, body));
        assert_eq!(message(400, r#"{"error":{"message":"bad"}}"#), "bad");
        assert_eq!(message(400, r#"{"error":{"message":5}}"#), "5");
        for body in [
            r#"{"error":{"message":""}}"#,
            r#"{"error":{"message":null}}"#,
            r#"{"error":{}}"#,
            r#"{"error":"bad"}"#,
            r#"{"error":[{"message":"bad"}]}"#,
            r#"{"b":1,"a":2}"#,
            "[1]",
        ] {
            assert_eq!(message(400, body), body, "{body}");
        }
        assert_eq!(message(502, "no json"), "no json");
        assert_eq!(message(502, ""), "(empty body, HTTP 502)");
    }

    #[test]
    fn graph_errors_do_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let answer = answer_to_bearer(&format!(
            r#"{{"error":{{"code":"X","message":"bad {TEST_BEARER}"}}}}"#
        ));
        assert_eq!(error_message(&answer), "bad ***");
        let shown = error_body(&answer);
        assert!(
            shown.contains("bad ***") && !shown.contains(TEST_BEARER),
            "{shown}"
        );
    }
}
