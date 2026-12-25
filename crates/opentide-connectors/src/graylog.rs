//! Graylog (graylog-1.0): event definitions through the REST API
//! (`/api/events/definitions`), the query check (`/api/search/validate`) and
//! the message search (`/api/search/messages`).
//!
//! Every call goes to `<url>/api/...` with `Accept:
//! application/json`, `X-Requested-By: opentide` and HTTP Basic
//! `<token>:token`. A 401 refuses the whole tenant; any other answer that is
//! not 2xx is this rule's failure.
//!
//! The connectors' retries are mounted ([`crate::retry::RetryPolicy`]), which
//! never send a `POST` again: a create that got no answer is not repeated,
//! because titles are not unique and a retry may create a second definition
//! (`graylog_create_unconfirmed`).
//!
//! Deploy reads `GET /api/` (the version; no permission needed) once per
//! tenant before any write and builds every body for that version ([`opentide_compile::graylog`]); before each
//! create and update, `POST /api/search/validate` checks the query, and a
//! query Graylog reports as `ERROR` is never saved. Deploy lists the tenant's
//! definitions only to find a rule with no recorded id by its opentide marker
//! before it creates it ([`crate::deploy::adopt`]), and never calls `/execute`.

use std::sync::OnceLock;
use std::time::Duration;

use opentide_compile::Json;
use opentide_compile::graylog::{
    self, CompiledDefinition, MINIMUM_VERSION, VALIDATE_PATH, Version, create_body, create_path,
    delete_path, update_body, update_path, validate_body,
};
use opentide_compile::json::Object;
use opentide_workspace::state::delete::DeletePermit;
use regex::Regex;
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, CodedError, Completeness, DeployError, DeployEvent, DeployFailure, DeployOutcome,
    DeployRequest, DeployWarning, Deployer, LiveCheck, LiveValidator, Operation, Platform, Prober,
    QueryColumn, QueryOutcome, QueryRequest, QueryRunner, Retired, Row, StagedDelete,
    TenantContext, TenantState,
};
use crate::deploy::adopt::{Listing, Sent, Target, looks_up_gone};
use crate::deploy::listing::{ListedRule, Listings};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::reply::{Lenient, Member, Obj, OtherType, lenient, object, text_or_none};
use crate::retry::RetryPolicy;

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Graylog.as_str();

/// The API's root: the node's `version`, for any caller. It needs no
/// permission, which `GET /api/system` (the server's overview, `system:read`)
/// does, so a token with only the permissions deploy documents reads the
/// version.
pub const ROOT_PATH: &str = "/api/";
/// The id of no event definition: Graylog gives a definition a `MongoDB`
/// `ObjectId`, which starts with the time it was made. What a read of it
/// answers says what the token may read ([`Client::reads_every_definition`]).
const NO_DEFINITION: &str = "000000000000000000000000";
/// The permission a deploy's lookup by marker, and `doctor --live`, need: held
/// whole, not for named definitions (`eventdefinitions:read:<id>`).
const READ_PERMISSION: &str = "eventdefinitions:read";
/// The message search.
pub const MESSAGES_PATH: &str = "/api/search/messages";
/// The header Graylog requires on every write.
pub const REQUESTED_BY: &str = "opentide";

/// The connect timeout and the read timeout of each request to the tenant;
/// with retries, a whole request can take longer.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

/// How a Graylog tenant is reached: 30 s, and the connectors' retries (a
/// create, a `POST`, that got no answer is never sent again).
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        timeout: REQUEST_TIMEOUT,
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

fn immutable_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern, tested below")]
    PATTERN.get_or_init(|| {
        Regex::new(
            r"(?i)immutable entity cannot be modified|non-deletable entity cannot be deleted|entity scope cannot be modified",
        )
        .expect("a valid pattern")
    })
}

fn in_use_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern, tested below")]
    PATTERN.get_or_init(|| {
        Regex::new(r"(?i)\bin use\b|\bdepend|\breferenced\b|\bused by\b").expect("a valid pattern")
    })
}

fn definition_id_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern, tested below")]
    PATTERN.get_or_init(|| Regex::new(r"^[0-9a-fA-F]{24}$").expect("a valid pattern"))
}

/// Whether *id* is a definition id in the one form Graylog writes: exactly 24
/// lower-case hex digits. A staging delete acts on no other
/// ([`Deployer::retire_staged`]): its caller compares ids as exact strings,
/// so a padded or upper-case variant of another rule's id must not reach it.
fn is_canonical_definition_id(id: &str) -> bool {
    id.len() == 24
        && id
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

/// A request that failed for this rule only: its method,
/// path and status, and Graylog's own message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApiError {
    /// The request's method.
    pub method: String,
    /// The request's path.
    pub path: String,
    /// The answer's status.
    pub status: u16,
    /// Graylog's `message`, when it sent one.
    pub message: String,
    /// Graylog's `errors`, each field with its messages, sorted by field.
    pub errors: Vec<(String, Vec<String>)>,
    /// An earlier copy of the request may have run
    /// ([`Answer::earlier_copy_may_have_run`]).
    pub earlier_copy_may_have_run: bool,
}

impl ApiError {
    /// Graylog's message, with each refused field's messages (`detail`).
    pub fn detail(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        if !self.message.is_empty() {
            parts.push(self.message.clone());
        }
        parts.extend(
            self.errors
                .iter()
                .map(|(name, messages)| format!("{name}: {}", messages.join("; "))),
        );
        if parts.is_empty() {
            "no detail given".to_owned()
        } else {
            parts.join(" | ")
        }
    }

    /// `404`.
    pub fn not_found(&self) -> bool {
        self.status == 404
    }

    /// Whether this is Graylog's answer for `definition_id` it does not
    /// have: a `404` whose message is the one `EventDefinitionsResource`'s
    /// `GET` words, `Event definition <id> doesn't exist` (in either case).
    /// The `404` of a route (a wrong address, a proxy) words another
    /// message, even one that quotes the id; any other status is not a
    /// missing definition, whatever its message.
    pub fn definition_missing(&self, definition_id: &str) -> bool {
        self.not_found()
            && self
                .message
                .eq_ignore_ascii_case(&format!("Event definition <{definition_id}> doesn't exist"))
    }

    /// Whether this is Graylog's answer for the notification `id` it does not
    /// have: a `404` whose message is the one `EventNotificationsResource`'s
    /// `GET` words, `Notification <id> doesn't exist`. The `404` of a route
    /// words another message.
    pub fn notification_missing(&self, id: &str) -> bool {
        self.not_found()
            && self
                .message
                .eq_ignore_ascii_case(&format!("Notification {id} doesn't exist"))
    }

    /// `403`.
    pub fn forbidden(&self) -> bool {
        self.status == 403
    }

    /// "Immutable entity cannot be modified", "Non-deletable entity cannot
    /// be deleted" or, from 7.x's update of a definition outside the default
    /// scope (HTTP 500), "Entity scope cannot be modified".
    pub fn immutable(&self) -> bool {
        immutable_pattern().is_match(&self.detail())
    }

    /// A `DELETE` refused because another definition depends on this one.
    pub fn in_use(&self) -> bool {
        self.method == "DELETE"
            && matches!(self.status, 400 | 409)
            && in_use_pattern().is_match(&self.detail())
    }

    /// A 400 with `{"errors": {<field>: [<message>]}}`: Graylog refused the
    /// body.
    pub fn invalid(&self) -> bool {
        self.status == 400 && !self.errors.is_empty()
    }

    /// The code the spec's failure table gives this answer.
    pub fn code(&self) -> &'static str {
        if self.immutable() {
            "graylog_definition_immutable"
        } else if self.in_use() {
            "graylog_definition_in_use"
        } else if self.forbidden() {
            "graylog_forbidden"
        } else if self.invalid() {
            "graylog_definition_invalid"
        } else {
            REQUEST_FAILED
        }
    }

    /// What the rule's failure says.
    pub fn reason(&self) -> String {
        match self.code() {
            "graylog_definition_immutable" => format!(
                "{}; deploy never changes a definition's scope",
                self.detail()
            ),
            "graylog_definition_in_use" => {
                format!("another definition depends on this one: {}", self.detail())
            }
            "graylog_forbidden" => format!(
                "{} {} was refused (HTTP 403): {}. The token's user needs \
                 eventdefinitions:create, read, edit and delete, and streams:read on every \
                 stream the definition names",
                self.method,
                self.path,
                self.detail()
            ),
            "graylog_definition_invalid" => self.detail(),
            _ => self.to_string(),
        }
    }
}

impl std::fmt::Display for ApiError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} {}: HTTP {}: {}",
            self.method,
            self.path,
            self.status,
            self.detail()
        )
    }
}

/// What failed: the rule ([`Failure::Rule`]) or the tenant.
#[derive(Debug)]
pub enum Failure {
    /// This rule's request failed; the run goes on to the next rule.
    Rule(ApiError),
    /// The tenant refused the token, runs a version opentide cannot deploy
    /// to, or could not be reached.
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
        Self::Rule(error)
    }
}

/// What Graylog answers to a call it refuses: a `message`, and `errors`, the
/// messages of each field by its name.
#[derive(Default, Deserialize)]
struct Refusal {
    #[serde(default)]
    message: Member,
    #[serde(default, deserialize_with = "object")]
    errors: Object,
}

/// Graylog's `errors` of an answer: each field's messages, by
/// field name.
fn errors_of(errors: &Object) -> Vec<(String, Vec<String>)> {
    let mut found: Vec<(String, Vec<String>)> = errors
        .iter()
        .map(|(name, messages)| {
            let messages = match messages {
                Json::Array(items) => items.iter().map(Json::to_text).collect(),
                other => vec![Json::to_text(other)],
            };
            (name.clone(), messages)
        })
        .collect();
    found.sort_by(|left, right| left.0.cmp(&right.0));
    found
}

/// Graylog's `message` and `errors` of an answer; a body that is not JSON is
/// described instead.
fn message_of(answer: &Answer) -> (String, Vec<(String, Vec<String>)>) {
    let Some(refusal) = answer.read::<Refusal>() else {
        let described = answer
            .not_json_detail()
            .unwrap_or_else(|| format!("HTTP {}", answer.status));
        return (described, Vec::new());
    };
    let message = refusal
        .message
        .get()
        .filter(|message| message.is_filled())
        .map(|message| Json::to_text(&answer.quoted(message)))
        .unwrap_or_default();
    let errors = match answer.quoted(&Json::Object(refusal.errors)) {
        Json::Object(errors) => errors_of(&errors),
        _ => Vec::new(),
    };
    (message, errors)
}

/// `error_type` values Graylog reports at WARNING level, each with its
/// opentide code (`WARNING_TYPES`).
pub const WARNING_TYPES: [(&str, &str); 3] = [
    ("UNKNOWN_FIELD", "graylog_unknown_field"),
    ("INVALID_VALUE_TYPE", "graylog_value_type"),
    ("INVALID_OPERATOR", "graylog_query_warning"),
];
/// Any other warning explanation.
pub const QUERY_WARNING: &str = "graylog_query_warning";
/// A query Graylog refuses.
pub const QUERY_INVALID: &str = "graylog_query_invalid";

/// One of the `explanations` of a validate answer: an object, or anything
/// else Graylog wrote, which a line quotes as JSON.
#[derive(Deserialize)]
#[serde(untagged)]
enum Explanation {
    /// An object: its title and message, at its line and column.
    Object(Obj<ExplanationFields>),
    /// Anything else.
    Other(Json),
}

/// What an explanation that is an object says.
#[derive(Default, Deserialize)]
struct ExplanationFields {
    #[serde(default)]
    error_title: Member,
    #[serde(default)]
    error_type: Member,
    #[serde(default)]
    error_message: Member,
    #[serde(default, deserialize_with = "lenient")]
    begin_line: Option<i64>,
    #[serde(default, deserialize_with = "lenient")]
    begin_column: Option<i64>,
}

/// A member's text as an explanation puts it in a line: trimmed, and nothing
/// for `null`, an empty value or a blank text.
fn line_part(member: &Member) -> Option<String> {
    member
        .get()
        .filter(|value| value.is_filled())
        .map(|value| Json::to_text(value).trim().to_owned())
        .filter(|text| !text.is_empty())
}

impl Explanation {
    /// The explanation as a line: its title (else its type) and message, at
    /// Graylog's line and column.
    fn text(&self) -> String {
        let fields = match self {
            Self::Object(Obj(fields)) => fields,
            Self::Other(other) => return Json::to_text(other),
        };
        let title = line_part(&fields.error_title).or_else(|| line_part(&fields.error_type));
        let message = line_part(&fields.error_message);
        let mut text = [title, message]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>()
            .join(": ");
        if text.is_empty() {
            "no detail given".clone_into(&mut text);
        }
        if let (Some(line), Some(column)) = (fields.begin_line, fields.begin_column) {
            text.push_str(&format!(" (line {line}, column {column})"));
        }
        text
    }

    /// Its `error_type` as text, empty when it names none.
    fn kind(&self) -> String {
        match self {
            Self::Object(Obj(fields)) => fields
                .error_type
                .get()
                .filter(|kind| kind.is_filled())
                .map(Json::to_text)
                .unwrap_or_default(),
            Self::Other(_) => String::new(),
        }
    }
}

/// What `/api/search/validate` answers.
#[derive(Default, Deserialize)]
struct VerdictAnswer {
    #[serde(default)]
    status: Member,
    #[serde(default, deserialize_with = "lenient")]
    explanations: Vec<Explanation>,
}

/// Graylog's verdict on a query (`/api/search/validate`): what refuses it,
/// and what it only warns of.
///
/// `status: ERROR` makes its explanations errors, but for the types Graylog
/// reports as warnings (`UNKNOWN_FIELD`, `INVALID_VALUE_TYPE`); an ERROR with
/// no other explanation is one error. A WARNING or INFO explanation is a
/// warning, whose `event` is its code.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Verdict {
    /// What makes the query invalid, one line each.
    pub errors: Vec<String>,
    /// What Graylog warns of, each with its opentide code.
    pub warnings: Vec<Warning>,
}

impl Verdict {
    /// The verdict a validate answer gives; nothing wrong for JSON of another
    /// shape.
    fn from_json(payload: &Json) -> Self {
        let answer: VerdictAnswer = crate::reply::read_json(payload);
        let status = answer
            .status
            .get()
            .filter(|status| status.is_filled())
            .map_or_else(
                || "OK".to_owned(),
                |status| Json::to_text(status).to_uppercase(),
            );
        let mut verdict = Self::default();
        for explanation in &answer.explanations {
            let kind = explanation.kind();
            let warning = WARNING_TYPES
                .iter()
                .find(|(name, _)| *name == kind)
                .map(|(_, code)| *code);
            if status == "ERROR" && warning.is_none() {
                verdict.errors.push(explanation.text());
            } else {
                verdict.warnings.push(Warning {
                    event: warning.unwrap_or(QUERY_WARNING),
                    detail: explanation.text(),
                });
            }
        }
        if status == "ERROR" && verdict.errors.is_empty() {
            verdict
                .errors
                .push("Graylog reports the query as ERROR".to_owned());
        }
        verdict
    }
}

/// What a create answers: the definition's id.
#[derive(Default, Deserialize)]
struct CreatedAnswer {
    #[serde(default, deserialize_with = "lenient")]
    id: Option<String>,
}

/// What a create that Graylog answered with JSON named.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Created {
    /// The 24-hex id of the definition, lower-cased; `None` when the answer
    /// names none.
    pub id: Option<String>,
}

impl Created {
    fn from_json(payload: &Json) -> Self {
        let answer: CreatedAnswer = crate::reply::read_json(payload);
        let id = answer
            .id
            .as_deref()
            .map(str::trim)
            .filter(|id| definition_id_pattern().is_match(id));
        Self {
            id: id.map(str::to_lowercase),
        }
    }
}

/// What `GET /api/` answers: the server's `version`, as the JSON it is.
#[derive(Default, Deserialize)]
struct System {
    #[serde(default)]
    version: Member,
}

/// The version a `/api/` answer names when Deploy supports it (6.3 and
/// later), else the text that says what it named: the text quoted, any other
/// value as JSON, `no version` for none.
fn supported_version(raw: Option<&Json>) -> Result<Version, String> {
    raw.and_then(Json::as_str)
        .and_then(graylog::parse_version)
        .filter(|version| *version >= MINIMUM_VERSION)
        .ok_or_else(|| {
            raw.map_or_else(
                || "no version".to_owned(),
                |raw| match raw {
                    Json::Str(text) => opentide_schema::configuration::repr::quote(text.as_str()),
                    other => other.to_compact(),
                },
            )
        })
}

/// One tenant's client.
#[derive(Debug, Clone, Copy)]
pub struct Client<'a> {
    cx: TenantContext<'a>,
}

impl<'a> Client<'a> {
    /// The tenant's client; its `url` and `token` are read when sent.
    pub fn new(cx: TenantContext<'a>) -> Self {
        Self { cx }
    }

    fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    fn setup_error(&self, message: String) -> ConnectorError {
        ConnectorError::Setup {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message,
        }
    }

    /// Sends one request; a 2xx answer is returned, a 401 refuses the
    /// tenant, any other status is the rule's [`ApiError`] (`request`).
    async fn send(
        &self,
        method: crate::transport::Method,
        path: &str,
        body: Option<&Json>,
        timeout: Option<Duration>,
    ) -> Result<Result<Answer, ApiError>, CodedError> {
        let base = self
            .cx
            .tenant
            .secret("url")?
            .expose()
            .trim_end_matches('/')
            .to_owned();
        let token = self.cx.tenant.secret("token")?;
        let mut builder = self
            .cx
            .http
            .request(method.clone(), &format!("{base}{path}"))
            .header("Accept", "application/json")
            .header("Content-Type", "application/json")
            .header("X-Requested-By", REQUESTED_BY)
            .basic_auth(token.expose(), Some("token"));
        if path == VALIDATE_PATH || path == MESSAGES_PATH || method == crate::transport::Method::GET
        {
            // A query's check or search, and a `GET`, write nothing
            // (`HttpClient::writes_taken`), so a 408, a 429 or a gateway's 502,
            // 503 or 504 is sent again (`crate::retry`, #3425).
            builder = builder.read_only().idempotent();
        }
        if let Some(timeout) = timeout {
            builder = builder.timeout(timeout);
        }
        if let Some(body) = body {
            builder = builder.body(
                serde_json::to_vec(body).map_err(|error| self.setup_error(error.to_string()))?,
            );
        }
        let request = builder
            .build()
            .map_err(|error| self.setup_error(error.describe()))?;
        let answer = Answer::fetch(self.cx.http, request, self.cx.cancel).await?;
        if answer.status == 401 {
            return Err(CodedError::new(
                TENANT_UNAUTHORIZED,
                ConnectorError::Authentication {
                    platform: PLATFORM.to_owned(),
                    tenant: self.tenant().to_owned(),
                    message: format!(
                        "{TENANT_UNAUTHORIZED}: tenant {} refused the access token: HTTP 401",
                        self.tenant()
                    ),
                    detail: None,
                    status: Some(401),
                },
            ));
        }
        if !(200..300).contains(&answer.status) {
            let (message, errors) = message_of(&answer);
            return Ok(Err(ApiError {
                method: method.as_str().to_owned(),
                path: path.to_owned(),
                status: answer.status,
                message,
                errors,
                earlier_copy_may_have_run: answer.earlier_copy_may_have_run,
            }));
        }
        Ok(Ok(answer))
    }

    /// The answer's JSON, or the rule's failure.
    fn json(
        answer: &Answer,
        method: &crate::transport::Method,
        path: &str,
    ) -> Result<Json, ApiError> {
        answer
            .json()
            .ok_or_else(|| Self::not_json(answer, method, path))
    }

    /// The rule's failure when an answer that should be JSON is not.
    fn not_json(answer: &Answer, method: &crate::transport::Method, path: &str) -> ApiError {
        ApiError {
            earlier_copy_may_have_run: false,
            method: method.as_str().to_owned(),
            path: path.to_owned(),
            status: answer.status,
            message: answer
                .not_json_detail()
                .unwrap_or_else(|| "not JSON".to_owned()),
            errors: Vec::new(),
        }
    }

    /// The server version (`GET /api/`), which deploy reads once per
    /// tenant before any write (`version`).
    ///
    /// A version below 6.3, or none, refuses the tenant
    /// (`graylog_version_unsupported`).
    pub async fn version(&self) -> Result<Result<Version, ApiError>, CodedError> {
        let method = crate::transport::Method::GET;
        let answer = match self.send(method.clone(), ROOT_PATH, None, None).await? {
            Ok(answer) => answer,
            Err(error) => return Ok(Err(error)),
        };
        let Some(system) = answer.read::<System>() else {
            return Ok(Err(Self::not_json(&answer, &method, ROOT_PATH)));
        };
        let raw = system.version.get().filter(|version| !version.is_null());
        match supported_version(raw) {
            Ok(version) => Ok(Ok(version)),
            Err(shown) => Err(CodedError::new(
                VERSION_UNSUPPORTED,
                ConnectorError::Refused {
                    platform: PLATFORM.to_owned(),
                    tenant: self.tenant().to_owned(),
                    message: format!(
                        "{VERSION_UNSUPPORTED}: tenant {} runs Graylog {shown}; opentide \
                             deploys to Graylog 6.3 and later",
                        self.tenant()
                    ),
                    detail: None,
                    status: Some(answer.status),
                },
            )),
        }
    }

    /// `POST /api/search/validate`: Graylog's verdict on a query, nothing
    /// saved (`validate_query`).
    pub async fn validate_query(
        &self,
        body: &Json,
        timeout: Option<Duration>,
    ) -> Result<Result<Verdict, ApiError>, CodedError> {
        let method = crate::transport::Method::POST;
        let answer = match self
            .send(method.clone(), VALIDATE_PATH, Some(body), timeout)
            .await?
        {
            Ok(answer) => answer,
            Err(error) => return Ok(Err(error)),
        };
        Ok(match Self::json(&answer, &method, VALIDATE_PATH) {
            Ok(payload) if payload.get("status").and_then(Json::as_str).is_some() => {
                Ok(Verdict::from_json(&payload))
            }
            Ok(_) => Err(ApiError {
                earlier_copy_may_have_run: false,
                method: method.as_str().to_owned(),
                path: VALIDATE_PATH.to_owned(),
                status: answer.status,
                message: "the answer holds no status".to_owned(),
                errors: Vec::new(),
            }),
            Err(error) => Err(error),
        })
    }

    /// `POST /api/search/messages`: rows for a query, read-only
    /// (`search_messages`).
    pub async fn search_messages(
        &self,
        body: &Json,
        timeout: Option<Duration>,
    ) -> Result<Result<Rows, ApiError>, CodedError> {
        let method = crate::transport::Method::POST;
        let answer = match self
            .send(method.clone(), MESSAGES_PATH, Some(body), timeout)
            .await?
        {
            Ok(answer) => answer,
            Err(error) => return Ok(Err(error)),
        };
        Ok(
            Self::json(&answer, &method, MESSAGES_PATH).and_then(|payload| {
                // A row that is no list is not Graylog's: the answer is not
                // read as the rows that are.
                let shaped = payload
                    .get("datarows")
                    .and_then(Json::as_array)
                    .is_some_and(|rows| rows.iter().all(|row| row.as_array().is_some()));
                Rows::from_json(&payload)
                    .filter(|_| shaped)
                    .ok_or_else(|| ApiError {
                        earlier_copy_may_have_run: false,
                        method: method.as_str().to_owned(),
                        path: MESSAGES_PATH.to_owned(),
                        status: answer.status,
                        message: "the answer holds no datarows".to_owned(),
                        errors: Vec::new(),
                    })
            }),
        )
    }

    /// `POST /api/events/definitions?schedule=true`; the definition the answer
    /// names (`create`).
    ///
    /// `Ok(None)` for a 2xx whose body is not JSON (empty, or a proxy's
    /// page): the definition may exist, so the caller reports it
    /// unconfirmed, never as a failed request a later run would create
    /// again.
    pub async fn create(
        &self,
        body: &Json,
    ) -> Result<Result<Option<Created>, ApiError>, CodedError> {
        let answer = match self
            .send(
                crate::transport::Method::POST,
                &create_path(),
                Some(body),
                None,
            )
            .await?
        {
            Ok(answer) => answer,
            Err(error) => return Ok(Err(error)),
        };
        Ok(Ok(answer
            .json()
            .map(|payload| Created::from_json(&payload))))
    }

    /// `GET /api/events/definitions/{id}`: the definition as the tenant holds
    /// it, read by `opentide drift` and before a deploy's delete. A `404` is
    /// the rule's [`ApiError`] ([`ApiError::definition_missing`] tells a
    /// definition that is gone from a route that is not there); a 2xx that is
    /// not JSON is an error with that status.
    pub async fn get(&self, definition_id: &str) -> Result<Result<Json, ApiError>, CodedError> {
        let method = crate::transport::Method::GET;
        let path = delete_path(definition_id);
        let answer = match self.send(method.clone(), &path, None, None).await? {
            Ok(answer) => answer,
            Err(error) => return Ok(Err(error)),
        };
        Ok(Self::json(&answer, &method, &path))
    }

    /// Whether the token may read every event definition: `GET
    /// /api/events/definitions/{id}` of an id no definition has
    /// ([`NO_DEFINITION`]). Graylog checks the permission before it looks the
    /// id up, so its own `404` ([`ApiError::definition_missing`]) means the
    /// token holds `eventdefinitions:read` whole, and a `403` that it holds
    /// none, or only that of named definitions (one shared with its user, or
    /// that its user made). Recorded from Graylog 6.3.5 and 7.2.2; 6.3.0,
    /// 7.0.16, 7.1.13 and 7.2.3 answer the same.
    ///
    /// The listing cannot say so: it answers `200` and leaves out, of
    /// `pagination.total` too, each definition the token may not read (#4472).
    ///
    /// Any other answer proves nothing, a `2xx` included, and is the error.
    async fn reads_every_definition(&self) -> Result<Result<(), ApiError>, CodedError> {
        let unproven = |status: u16, message: String| ApiError {
            earlier_copy_may_have_run: false,
            method: crate::transport::Method::GET.as_str().to_owned(),
            path: delete_path(NO_DEFINITION),
            status,
            message,
            errors: Vec::new(),
        };
        Ok(match self.get(NO_DEFINITION).await? {
            Err(error) if error.definition_missing(NO_DEFINITION) => Ok(()),
            Err(error) if error.forbidden() => Err(unproven(
                error.status,
                format!(
                    "the token's user may not read every event definition ({READ_PERMISSION}), \
                     and Graylog leaves the ones it may not read out of its listing: {}",
                    error.detail()
                ),
            )),
            Err(error) => Err(error),
            Ok(_) => Err(unproven(
                200,
                "an answer for an event definition that does not exist, so it does not say \
                 what the token may read"
                    .to_owned(),
            )),
        })
    }

    /// `GET /api/events/notifications/{id}`: whether Graylog holds the
    /// notification (`eventnotifications:read`). A `404` is the rule's
    /// [`ApiError`] ([`ApiError::notification_missing`] tells a notification
    /// that is not there from a route that is not).
    pub async fn notification(&self, id: &str) -> Result<Result<(), ApiError>, CodedError> {
        let path = format!("/api/events/notifications/{id}");
        Ok(self
            .send(crate::transport::Method::GET, &path, None, None)
            .await?
            .map(|_| ()))
    }

    /// `PUT /api/events/definitions/{id}?schedule=<enabled>` with the whole
    /// definition (`update`).
    pub async fn update(
        &self,
        definition_id: &str,
        body: &Json,
        enabled: bool,
    ) -> Result<Result<(), ApiError>, CodedError> {
        let path = update_path(definition_id, enabled);
        Ok(self
            .send(crate::transport::Method::PUT, &path, Some(body), None)
            .await?
            .map(|_| ()))
    }

    /// `DELETE /api/events/definitions/{id}`: any 2xx, 204 for an id Graylog
    /// does not have (`delete`).
    pub async fn delete(&self, permit: DeletePermit) -> Result<Result<(), ApiError>, CodedError> {
        let path = delete_path(&permit.spend());
        Ok(self
            .send(crate::transport::Method::DELETE, &path, None, None)
            .await?
            .map(|_| ()))
    }
}

/// The path of the definitions listing.
const DEFINITIONS_PATH: &str = "/api/events/definitions/paginated";

/// The member of the listing's answer that holds the page's definitions
/// (recorded from Graylog 6.3.5 and 7.2.2). `event_definitions` is the member
/// of another call, `GET /api/events/definitions` without `/paginated`.
const LISTING_MEMBER: &str = "elements";

/// Definitions asked for in one page of the listing (`per_page`).
pub const LISTING_PAGE_SIZE: usize = 100;

/// Pages a listing reads at most (5,000 definitions). A tenant that needs a
/// 51st page is a lookup failure, never a truncated listing: a marker missing
/// from half a list would be a rule created twice.
pub const LISTING_MAX_PAGES: usize = 50;

/// A rule with no recorded id found one definition of the tenant carrying
/// its marker, and adopted it (a log record at WARNING, not a deployment
/// warning; graylog-1.0 "Pull-request staging").
pub const RULE_ADOPTED: &str = "graylog_rule_adopted";
/// Several definitions of the tenant carry one rule's marker: the rule fails
/// and nothing is written.
pub const RULE_DUPLICATED: &str = "graylog_rule_duplicated";
/// The lookup by marker failed (a token that may not read every definition, a
/// refused or unreadable listing, a page
/// short of its total, or more than [`LISTING_MAX_PAGES`] pages): the rule
/// fails and nothing is created.
pub const RULE_LOOKUP_FAILED: &str = "graylog_rule_lookup_failed";
/// What adoption by marker raises on Graylog ([`crate::deploy::adopt`]).
pub const ADOPTION: crate::deploy::adopt::Codes = crate::deploy::adopt::Codes {
    product: "Graylog",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};

/// The first Graylog that keeps a definition's tags: from it the tag is the
/// marker (beside the description line), before it the description is.
const TAGS_FROM: Version = Version(7, 2, 0);

/// The members of an event definition the marker is read from.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Listed {
    id: String,
    tags: Vec<String>,
    description: String,
}

impl Listed {
    /// The definition's id (text, not empty), tags and description; `None`
    /// for a definition without an id.
    ///
    /// # Errors
    ///
    /// A definition that is no object, or whose id, tags, a tag or
    /// description is there in another type: it could be the one deploy looks
    /// for (#4825).
    fn of(definition: &Json) -> Result<Option<Self>, OtherType> {
        let definition = definition.as_object().ok_or(OtherType)?;
        let text = |key: &str| text_or_none(definition.get(key));
        let id = text("id")?.unwrap_or_default().trim().to_owned();
        let tags = match definition.get("tags") {
            None | Some(Json::Null) => Vec::new(),
            Some(Json::Array(tags)) => tags
                .iter()
                .map(|tag| tag.as_str().map(str::to_owned).ok_or(OtherType))
                .collect::<Result<_, _>>()?,
            Some(_) => return Err(OtherType),
        };
        let description = text("description")?.unwrap_or_default().to_owned();
        Ok((!id.is_empty()).then_some(Self {
            id,
            tags,
            description,
        }))
    }

    /// Whether the definition carries the marker of the rule *uuid* on a
    /// server of *version* (graylog-1.0 "Pull-request staging", "The
    /// listing", Match): the description's last non-empty line is
    /// `opentide: <uuid>` ([`opentide_compile::marker::description_marks`]);
    /// from 7.2 also a whole entry of `tags`, trimmed, is `opentide.<uuid>`.
    /// Compared exactly, the case included. A definition holding both is one
    /// candidate.
    fn marked(&self, uuid: &str, version: Version) -> bool {
        if uuid.is_empty() {
            return false;
        }
        if opentide_compile::marker::description_marks(&self.description, uuid) {
            return true;
        }
        let tag = format!("opentide.{uuid}");
        version >= TAGS_FROM && self.tags.iter().any(|held| held.trim() == tag)
    }
}

impl ListedRule for Listed {
    fn is(&self, id: &str) -> bool {
        self.id == id
    }
}

/// The marker of the rule *uuid* on a server of *version*, as a message
/// names it: the tag from 7.2, the description line before.
fn marker_text(uuid: &str, version: Version) -> String {
    if version >= TAGS_FROM {
        format!("the tag opentide.{uuid}")
    } else {
        format!(
            "the description line `{}`",
            opentide_compile::marker::description_line(uuid)
        )
    }
}

/// Why a listing did not end in a whole list: the failure of a call, or a
/// shortfall the seam ([`crate::deploy::adopt`]) reports as the rule's
/// `graylog_rule_lookup_failed`.
#[derive(Debug)]
enum Unlisted {
    /// A call failed.
    Failure(Failure),
    /// The [`LISTING_MAX_PAGES`]th page was read with more to read.
    Capped { read: usize },
    /// A page came back short, or empty, with fewer read than the total.
    Short { read: usize, total: usize },
}

impl From<Failure> for Unlisted {
    fn from(failure: Failure) -> Self {
        Self::Failure(failure)
    }
}

impl From<CodedError> for Unlisted {
    fn from(error: CodedError) -> Self {
        Self::Failure(error.into())
    }
}

impl From<ApiError> for Unlisted {
    fn from(error: ApiError) -> Self {
        Self::Failure(error.into())
    }
}

/// The failure of a *definition* holding fields that *tenant*'s Graylog
/// *version* does not take, or `None`.
fn unsupported(
    definition: &opentide_compile::json::Object,
    version: Version,
    tenant: &str,
) -> Option<DeployFailure> {
    let fields = graylog::unsupported_fields(definition, version);
    (!fields.is_empty()).then(|| {
        DeployFailure::new(
            FIELD_UNSUPPORTED,
            format!(
                "tenant {tenant} runs Graylog {version}, which does not take {} of the body, so \
                 nothing is sent; compile the rule for Graylog {version} (`opentide deploy` does)",
                fields.join(", ")
            ),
        )
    })
}

/// Keeps *tenant*'s listing of the run (in *listings*) in step with what
/// deploying *target* did: a definition recorded under *state* that is not
/// *target* (a create, or a definition gone created again) is added from
/// *compiled*, so a later lookup of its marker finds it rather than create a
/// second; *target* deleted is taken out, so a later lookup does not adopt a
/// definition that is no longer there; *target* answered not found (*gone*)
/// has the tenant listed again.
fn noted(
    listings: &Listings<Vec<Listed>>,
    tenant: &str,
    target: &str,
    (state, gone): (&IdChange, bool),
    compiled: &CompiledDefinition,
) {
    match state {
        IdChange::Record(id) if id != target => {
            // *target* is empty for a create; else the definition gone.
            listings.forget(tenant, target);
            // The definition as the listing shows it: the bare one, as the
            // update sends it (the create wraps it in `entity` from 7.0).
            if let Ok(Some(listed)) = Listed::of(&update_body(compiled, id)) {
                listings.record(tenant, id, listed);
            }
        }
        _ if gone => listings.doubt(tenant, target),
        IdChange::Forget => listings.forget(tenant, target),
        _ => {}
    }
}

/// The definitions the tenant holds, as a page of the listing counts them:
/// `pagination.total`. The `total` at the top of the answer is not read:
/// Graylog 6.3.5 answers `0` there whatever it holds (7.2.2 repeats
/// `pagination.total`), and a listing ended on it would miss every marker
/// past the first page.
fn total_of(body: &Json) -> Option<u64> {
    body.get("pagination")?.get("total")?.as_u64()
}

/// Every definition of the tenant, page by page (`page` from 1,
/// `per_page=100`, no filter), until the distinct definitions read reach the
/// largest `pagination.total` a page gave: one deleted or created while the
/// listing pages moves the others across pages, and a definition read twice,
/// or a total that fell, does not stand in for one never read. A page that
/// leaves the count below the total while short of [`LISTING_PAGE_SIZE`] (or empty) is a shortfall, not an end; an
/// answer that is not a page of definitions, or has no such total, fails; and
/// the [`LISTING_MAX_PAGES`]th page read short of the total is the cap.
///
/// The token is first shown to read every definition
/// ([`Client::reads_every_definition`]): the listing leaves out the ones it
/// may not read without a word, and the marked one could be among them.
async fn list_definitions(client: &Client<'_>) -> Result<Vec<Listed>, Unlisted> {
    let method = crate::transport::Method::GET;
    let failed = |path: &str, status: u16, message: &str| ApiError {
        earlier_copy_may_have_run: false,
        method: method.as_str().to_owned(),
        path: path.to_owned(),
        status,
        message: message.to_owned(),
        errors: Vec::new(),
    };
    client.reads_every_definition().await??;
    let mut found: Vec<Listed> = Vec::new();
    let mut census = crate::paging::Census::new();
    for page in 1..=LISTING_MAX_PAGES {
        let path = format!("{DEFINITIONS_PATH}?page={page}&per_page={LISTING_PAGE_SIZE}");
        let answer = client.send(method.clone(), &path, None, None).await??;
        let body = Client::json(&answer, &method, &path)?;
        let Some(Json::Array(items)) = body.get(LISTING_MEMBER) else {
            return Err(failed(
                &path,
                answer.status,
                "not a page of event definitions (no `elements` list)",
            )
            .into());
        };
        let Some(total) = total_of(&body) else {
            return Err(failed(
                &path,
                answer.status,
                "the answer has no `pagination.total` to end the listing on",
            )
            .into());
        };
        for item in items {
            let Ok(listed) = Listed::of(item) else {
                return Err(failed(
                    &path,
                    answer.status,
                    "the page lists an event definition whose id, tags or description can't be \
                     read",
                )
                .into());
            };
            let (counted, fresh) = census.item(listed.as_ref().map(|listed| listed.id.clone()));
            census = counted;
            if fresh {
                found.extend(listed);
            }
        }
        census = census.total(total);
        if census.whole() {
            return Ok(found);
        }
        if items.len() < LISTING_PAGE_SIZE {
            return Err(Unlisted::Short {
                read: census.held(),
                total: census.expected(),
            });
        }
    }
    Err(Unlisted::Capped {
        read: census.held(),
    })
}

/// The ids of the tenant's event definitions, as deploy lists them to find a
/// rule by its marker. Nothing is written.
///
/// # Errors
///
/// The listing failed, or did not come back whole (the rule's
/// `graylog_rule_lookup_failed`); a refused token or no answer is the
/// tenant's.
pub async fn listed_ids(client: &Client<'_>) -> Result<Vec<String>, DeployError> {
    let lookup_failed =
        |message: String| DeployError::rule(DeployFailure::new(RULE_LOOKUP_FAILED, message));
    match list_definitions(client).await {
        Ok(listed) => Ok(listed.into_iter().map(|definition| definition.id).collect()),
        Err(Unlisted::Capped { read }) => Err(lookup_failed(format!(
            "the listing stopped after {read} event definitions, with more to read"
        ))),
        Err(Unlisted::Short { read, total }) => Err(lookup_failed(format!(
            "the listing read {read} event definitions of the {total} its answers count"
        ))),
        Err(Unlisted::Failure(Failure::Rule(error))) => Err(lookup_failed(error.to_string())),
        Err(Unlisted::Failure(Failure::Tenant(error))) => Err(tenant_failure(error)),
    }
}

/// A lookup of one rule by its marker: the run's listings, the rule's
/// `metadata.uuid` and the tenant's version.
#[derive(Clone, Copy)]
struct Lookup<'a> {
    listings: &'a Listings<Vec<Listed>>,
    uuid: &'a str,
    version: Version,
}

impl Lookup<'_> {
    /// What the lookup read: the ids of the tenant's definitions that carry
    /// the rule's marker, in listing order, from the run's listing (taken now
    /// when there is none), as the seam reads it
    /// ([`crate::deploy::adopt::Listing`]): [`Listing::StillListed`] when the
    /// tenant still lists *gone*, the recorded id it answered not found
    /// ([`Listings::proving`]).
    ///
    /// # Errors
    ///
    /// A refused or unreadable listing is the rule's (the seam makes it
    /// `graylog_rule_lookup_failed`); a refused token or no answer is the
    /// tenant's.
    async fn listing(
        &self,
        client: &Client<'_>,
        gone: Option<&str>,
        located: impl Fn(DeployFailure) -> DeployFailure,
    ) -> Result<Listing, DeployError> {
        let listed = self
            .listings
            .proving(client.tenant(), gone, || list_definitions(client));
        match listed.await {
            Ok(None) => Ok(Listing::StillListed),
            Ok(Some(listed)) => Ok(Listing::Complete(
                listed
                    .iter()
                    .filter(|definition| definition.marked(self.uuid, self.version))
                    .map(|definition| definition.id.clone())
                    .collect(),
            )),
            Err(Unlisted::Capped { read }) => Ok(Listing::Capped { read }),
            Err(Unlisted::Short { read, total }) => Ok(Listing::Short { read, total }),
            Err(Unlisted::Failure(Failure::Rule(error))) => Err(DeployError::rule(located(
                DeployFailure::new(RULE_LOOKUP_FAILED, error.to_string()),
            ))),
            Err(Unlisted::Failure(Failure::Tenant(error))) => Err(tenant_failure(error)),
        }
    }
}

/// What a deploy does to the definition on the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// No id is recorded: create the definition.
    Create,
    /// The recorded id: update it (or unschedule it).
    Update(String),
    /// The recorded id, under a DELETION status: delete it.
    Delete(DeletePermit),
}

/// One rule to deploy to one tenant.
#[derive(Clone, Debug, PartialEq)]
pub struct RuleDeploy {
    /// What to do.
    pub action: Action,
    /// The definition `opentide-compile` built for the tenant's version.
    pub compiled: CompiledDefinition,
    /// Whether the block's status is a DISABLEMENT: the definition is saved
    /// unscheduled, and its query is not checked (graylog-1.1), so a rule
    /// stays disableable after Graylog starts refusing its query.
    pub disable: bool,
    /// Why deployment state cannot take a definition created again, when it
    /// cannot: an unmarked definition the tenant lost is then not created
    /// again. (A marked one's refusal is the deployer's, [`marked`].)
    ///
    /// [`marked`]: RuleDeploy::marked
    pub recreate_refusal: Option<String>,
    /// Whether the request names the rule's uuid, its marker (RFC 0041): a
    /// recorded definition found gone is then reported gone
    /// ([`RuleOutcome::gone`]) for the deployer to look up by its marker
    /// (row 3b). A request with none keeps the by-id answer: forgotten under
    /// a DISABLEMENT or a deletion, else created again
    /// (`graylog_definition_recreated`) unless *recreate_refusal* says it
    /// cannot be.
    pub marked: bool,
}

/// What deployment state makes of a deploy: the one enum the by-id
/// connectors share (#2939).
pub use crate::deploy::outcome::IdChange;

/// A warning a deploy raises.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    /// The event (`graylog_definition_recreated`, `graylog_query_warning`).
    pub event: &'static str,
    /// What happened.
    pub detail: String,
}

/// A rule's failure: its code and what it says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleFailure {
    /// The code (`graylog_request_failed`, `graylog_query_invalid`,
    /// `graylog_create_unconfirmed`).
    pub code: &'static str,
    /// What it says.
    pub reason: String,
    /// The answer's status, when there was one.
    pub status: Option<u16>,
    /// What the tenant said, when it is worth logging on its own.
    pub detail: Option<String>,
}

/// What a deploy of one rule did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleOutcome {
    /// The deployment-state change.
    pub state: IdChange,
    /// Warnings raised.
    pub warnings: Vec<Warning>,
    /// The rule's failure.
    pub failure: Option<RuleFailure>,
    /// What was logged on success (`graylog_definition_created`,
    /// `_updated`, `_deleted`) and the definition's id.
    pub event: Option<(&'static str, String)>,
    /// The definition the rule was sent to by id is not on the tenant
    /// (Graylog's own `404`), and nothing was written: the caller looks it
    /// up by its marker, then creates it again or adopts the one found
    /// ([`crate::deploy::adopt`]).
    pub gone: bool,
}

impl RuleOutcome {
    fn new() -> Self {
        Self {
            state: IdChange::Keep,
            warnings: Vec::new(),
            failure: None,
            event: None,
            gone: false,
        }
    }
}

fn failed(error: &ApiError) -> RuleFailure {
    RuleFailure {
        code: error.code(),
        reason: error.reason(),
        status: Some(error.status),
        detail: None,
    }
}

/// Deploys one rule. A rule's failure is in the
/// outcome; an `Err` is the tenant's (a refused token, an unsupported
/// version, an unreachable tenant), which stops the tenant.
///
/// A recorded definition the tenant lost is reported as [`RuleOutcome::gone`],
/// with a warning that says what the caller does about it (it looks the rule
/// up by its marker, then adopts or creates: [`Deployer::deploy`]).
pub async fn deploy_rule(
    cx: TenantContext<'_>,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, CodedError> {
    let client = Client::new(cx);
    let mut outcome = RuleOutcome::new();
    match run(&client, rule, &mut outcome).await {
        Ok(()) => Ok(outcome),
        Err(Failure::Rule(error)) => {
            outcome.failure = Some(failed(&error));
            Ok(outcome)
        }
        Err(Failure::Tenant(error)) => Err(error),
    }
}

/// The members of an event definition Graylog writes itself: its id, the
/// scheduling it keeps beside the definition (`state`, `storage`,
/// `scheduler`, `matched_at`), when it was last saved and where it came from.
/// Graylog-1.0 forbids sending the last six; only the top level of the
/// definition is read this way, since the names under `field_spec` are the
/// rule's own.
const SERVER_FIELDS: [&str; 7] = [
    "id",
    "state",
    "storage",
    "scheduler",
    "updated_at",
    "matched_at",
    "_entity_source",
];

/// The members whose items are a set, by path: Graylog's tags and ATT&CK ids,
/// and the streams and stream categories an aggregation reads, which it keeps
/// as sets and answers sorted (a rule that lists them in another order is not
/// drifted).
const SETS: [&str; 4] = [
    "tags",
    "tactics_techniques",
    "config.streams",
    "config.stream_categories",
];

/// Whether the definition the tenant *holds* is what a `PUT` of *expected*, with
/// `?schedule=<enabled>`, would leave, so that deploying it changes nothing.
///
/// A `PUT` replaces the whole definition, so every member of *expected* has
/// the same value on the tenant, and every other member the tenant holds is
/// one Graylog writes itself (`SERVER_FIELDS`) or is empty (`null`, `""`,
/// `[]`, `{}`). A member opentide sent once and no longer sends keeps its value
/// until a write replaces it: the definition is then not unchanged. Numbers
/// compare by value (`5` and `5.0`), lists in order but for `SETS`, and a
/// member the tenant answers empty equals one opentide leaves out (Graylog
/// returns a `count` series without a field as `"field": null`). What Graylog
/// writes on a series the deploy leaves out is no difference
/// (`without_series_defaults`).
///
/// The scheduling is the `?schedule` of the `PUT`, not a member of its body:
/// the tenant's `state` must be `ENABLED` when `enabled`, `DISABLED` otherwise.
/// A definition that answers no `state` (or another word) is not known to be
/// scheduled as wanted, and is not unchanged, so a disablement is never
/// skipped. `state` is never read from *expected*, whose members are the body of
/// a `PUT` ([`update_body`], aliases resolved): `enabled` alone decides it.
#[must_use]
pub fn unchanged(held: &Json, expected: &Json, enabled: bool) -> bool {
    let wanted = if enabled { "ENABLED" } else { "DISABLED" };
    held.get("state").and_then(Json::as_str) == Some(wanted)
        && same_object(expected, &without_series_defaults(held, expected), "")
}

/// What Graylog writes on a series a deploy leaves out, per function (the
/// series classes of `org.graylog.plugins.views.search.searchtypes.pivot.series`,
/// the same on 6.3 and 7.2): an `avg` series gets `whole_number: false`, a
/// `percentage` series `strategy: COUNT`. No other function adds a member
/// (`count`, `card`, `sum`, `min`, `max`, `stddev`, `variance`, `sumofsquares`,
/// `latest` and `percentile` are answered as sent).
fn is_series_default(function: &str, member: &str, value: &Json) -> bool {
    match (function, member, value) {
        ("avg", "whole_number", Json::Bool(false)) => true,
        ("percentage", "strategy", Json::Str(strategy)) => strategy == "COUNT",
        _ => false,
    }
}

/// *held* without the defaults Graylog wrote on its series
/// ([`is_series_default`]) where the series *sent* at the same place leaves the
/// member out. A member the deploy sends is compared as a value, and so is one
/// on another function's series or with another value (`strategy: SUM`,
/// `whole_number: true`).
fn without_series_defaults(held: &Json, sent: &Json) -> Json {
    let mut held = held.clone();
    let sent = sent.get("config").and_then(|config| config.get("series"));
    let series = held
        .get_mut("config")
        .and_then(|config| config.get_mut("series"));
    if let (Some(Json::Array(sent)), Some(Json::Array(series))) = (sent, series) {
        for (sent, held) in sent.iter().zip(series.iter_mut()) {
            let defaults: Vec<String> =
                match (held.get("type").and_then(Json::as_str), held.as_object()) {
                    (Some(function), Some(members)) => members
                        .iter()
                        .filter(|(member, value)| {
                            sent.get(member).is_none() && is_series_default(function, member, value)
                        })
                        .map(|(member, _)| member.clone())
                        .collect(),
                    _ => Vec::new(),
                };
            if let Some(members) = held.as_object_mut() {
                for member in defaults {
                    members.shift_remove(&member);
                }
            }
        }
    }
    held
}

/// Whether *held* has what *sent* has and nothing more: an object's members one
/// by one (the definition itself, whose members Graylog also writes, has the
/// empty path `at`; elsewhere `at` is the object's path as the drift report
/// prints it).
fn same_object(sent: &Json, held: &Json, at: &str) -> bool {
    let (Some(sent), Some(held)) = (sent.as_object(), held.as_object()) else {
        return false;
    };
    let top = at.is_empty();
    let below = |key: &str| {
        if top {
            key.to_owned()
        } else {
            format!("{at}.{key}")
        }
    };
    sent.iter()
        .filter(|(key, _)| !(top && *key == "state"))
        .all(|(key, value)| match held.get(key) {
            Some(have) if SETS.contains(&below(key).as_str()) => same_set(value, have),
            Some(have) => same(value, have, &below(key)),
            None => is_empty(value),
        })
        && held.iter().all(|(key, have)| {
            sent.contains_key(key)
                || (top && SERVER_FIELDS.contains(&key.as_str()))
                || is_empty(have)
                || is_default(&below(key), have)
        })
}

/// The value Graylog writes for a member a deploy leaves out, at `path` (as
/// the drift report prints it): an aggregation's `config.event_limit` is `0`
/// (a filter keeps the limit it was sent), and each template provider of the
/// `field_spec` gets `exclude_empty_fields: true`. Recorded from Graylog
/// 7.2.2. Only a member the deploy does not send is excused: a deploy that
/// sends either with another value is compared as a value, and a tenant that
/// holds another value (`event_limit: 7`) is a difference.
fn is_default(path: &str, value: &Json) -> bool {
    match value {
        Json::Int(0) => path == "config.event_limit",
        Json::Float(float) => *float == 0.0 && path == "config.event_limit",
        Json::Bool(true) => {
            path.starts_with("field_spec.")
                && path.contains(".providers[")
                && path.ends_with("].exclude_empty_fields")
        }
        _ => false,
    }
}

/// Whether a member sent and the one held are the same value.
fn same(sent: &Json, held: &Json, at: &str) -> bool {
    match (sent, held) {
        (Json::Object(_), Json::Object(_)) => same_object(sent, held, at),
        (Json::Array(sent), Json::Array(held)) => {
            sent.len() == held.len()
                && sent
                    .iter()
                    .zip(held)
                    .enumerate()
                    .all(|(index, (sent, held))| same(sent, held, &format!("{at}[{index}]")))
        }
        (Json::Int(whole), Json::Float(float)) | (Json::Float(float), Json::Int(whole)) => {
            #[expect(
                clippy::cast_precision_loss,
                reason = "the definition's numbers are small: milliseconds, limits, thresholds"
            )]
            let whole = *whole as f64;
            (whole - float).abs() < f64::EPSILON
        }
        _ => sent == held,
    }
}

/// Whether two lists hold the same items, in any order.
fn same_set(sent: &Json, held: &Json) -> bool {
    let (Json::Array(sent), Json::Array(held)) = (sent, held) else {
        return same(sent, held, "");
    };
    sent.iter().all(|item| held.contains(item)) && held.iter().all(|item| sent.contains(item))
}

/// Whether a value is what Graylog answers for a member left out.
fn is_empty(value: &Json) -> bool {
    match value {
        Json::Null => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.is_empty(),
        _ => false,
    }
}

async fn run(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let definition_id = match &rule.action {
        Action::Delete(permit) => {
            let definition_id = &permit.id().to_owned();
            // Graylog answers the `DELETE` of an id it does not have with
            // `204`, so only a read tells a definition gone already from one
            // deleted (#3849). Only Graylog's own "doesn't exist", which
            // names the definition, is gone; any other `404` is the route's
            // and fails the rule.
            match client.get(definition_id).await? {
                Ok(_) => {}
                Err(error) if error.definition_missing(definition_id) => {
                    outcome.state = IdChange::Forget;
                    outcome.event = Some((crate::connector::RULE_GONE, definition_id.clone()));
                    // Row 3b: a marked rule is looked up by its marker, and a
                    // copy found is deleted in its place.
                    outcome.gone = rule.marked;
                    return Ok(());
                }
                Err(error) => return Err(Failure::Rule(error)),
            }
            match client.delete(permit.clone()).await? {
                // Gone after a copy of the `DELETE` that may have run: that
                // copy deleted it (#5153).
                Err(error)
                    if error.earlier_copy_may_have_run
                        && error.definition_missing(definition_id) => {}
                deleted => deleted?,
            }
            outcome.state = IdChange::Forget;
            outcome.event = Some(("graylog_definition_deleted", definition_id.clone()));
            return Ok(());
        }
        Action::Create => None,
        Action::Update(definition_id) => Some(definition_id.clone()),
    };
    let enabled = !rule.disable;
    // A DISABLEMENT skips the query check (graylog-1.1): an unscheduled
    // definition never runs its query.
    if enabled && !query_accepted(client, &rule.compiled, outcome).await? {
        return Ok(());
    }
    // Graylog saves a definition that notifies an id it does not hold (#4019):
    // ask first, so that nothing is written. Not under a DISABLEMENT, which
    // stays possible after a notification is deleted.
    if enabled
        && let Some(failure) =
            unknown_notifications(client, &rule.compiled, &mut outcome.warnings).await?
    {
        outcome.failure = Some(failure);
        return Ok(());
    }
    let Some(definition_id) = definition_id else {
        return create(client, rule, outcome).await;
    };
    update(client, rule, outcome, &definition_id).await
}

/// The update (or unscheduling) of the definition *definition_id*, after the
/// checks of its body. Graylog 6.3 rewrites a definition of another scope
/// (its own) and 7.x answers HTTP 500 "Entity scope cannot be modified.": the
/// scope is read first and an update never sent for one (#4021). A definition
/// Graylog no longer holds is [`gone`].
async fn update(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
    definition_id: &str,
) -> Result<(), Failure> {
    match client.get(definition_id).await? {
        Ok(held) => {
            if let Some(scope) = foreign_scope(&held) {
                outcome.failure = Some(immutable_scope(definition_id, &scope));
                return Ok(());
            }
        }
        Err(error) if error.definition_missing(definition_id) => {
            return gone(client, rule, outcome).await;
        }
        Err(error) => return Err(Failure::Rule(error)),
    }
    let body = update_body(&rule.compiled, definition_id);
    match client.update(definition_id, &body, !rule.disable).await? {
        Ok(()) => {
            outcome.event = Some(("graylog_definition_updated", definition_id.to_owned()));
            Ok(())
        }
        Err(error) if error.not_found() => gone(client, rule, outcome).await,
        Err(error) => Err(Failure::Rule(error)),
    }
}

/// The scope of a definition Graylog holds when it is not the default one
/// opentide writes (`DEFAULT`): Graylog's own definitions are in another
/// (`ILLUMINATE`, `NON_DELETABLE_SYSTEM`...), and a definition that names no
/// scope is the default's.
fn foreign_scope(held: &Json) -> Option<String> {
    match held.get("_scope") {
        Some(Json::Str(scope)) if scope != "DEFAULT" => Some(scope.clone()),
        _ => None,
    }
}

/// The failure of an update that would change a definition of another scope.
fn immutable_scope(definition_id: &str, scope: &str) -> RuleFailure {
    RuleFailure {
        code: "graylog_definition_immutable",
        reason: format!(
            "definition {definition_id} is in the scope {scope}, not DEFAULT (Graylog's own \
             definitions are not); deploy never changes a definition's scope, so it was not \
             updated"
        ),
        status: None,
        detail: None,
    }
}

/// The ids of the notifications the definition names, each once, in order.
fn notification_ids_of(compiled: &CompiledDefinition) -> Vec<String> {
    let mut ids: Vec<String> = Vec::new();
    if let Some(Json::Array(entries)) = compiled.definition.get("notifications") {
        for id in entries
            .iter()
            .filter_map(|entry| entry.get("notification_id").and_then(Json::as_str))
        {
            if !ids.iter().any(|seen| seen == id) {
                ids.push(id.to_owned());
            }
        }
    }
    ids
}

/// The failure of a definition that names notifications Graylog does not hold,
/// as Graylog would answer a body it refused (`graylog_definition_invalid`,
/// the field `notifications`), or `None` when none is known to be missing. Only
/// Graylog's own "doesn't exist" says one is. A notification that cannot be
/// read (a `403` for want of `eventnotifications:read`, which the documented
/// least privilege does not include; a route's `404`; a `5xx`) does not stop
/// the deploy, which stays possible without that permission, but is never
/// skipped silently: the rule's `warnings` get one
/// [`NOTIFICATION_UNCHECKED`], naming each such id and why, and Graylog
/// alone checks them.
async fn unknown_notifications(
    client: &Client<'_>,
    compiled: &CompiledDefinition,
    warnings: &mut Vec<Warning>,
) -> Result<Option<RuleFailure>, Failure> {
    let mut missing: Vec<String> = Vec::new();
    let mut unchecked: Vec<(String, u16)> = Vec::new();
    for id in notification_ids_of(compiled) {
        // An id that is no 24-hex id is not put in a path.
        if !definition_id_pattern().is_match(&id) {
            continue;
        }
        match client.notification(&id).await? {
            Ok(()) => {}
            Err(error) if error.notification_missing(&id) => missing.push(id),
            // Any other answer does not say the notification is missing:
            // Graylog decides when it saves the definition.
            Err(error) => unchecked.push((id, error.status)),
        }
    }
    if let Some(warning) = notifications_unchecked(&unchecked) {
        warnings.push(warning);
    }
    if missing.is_empty() {
        return Ok(None);
    }
    let detail = missing
        .iter()
        .map(|id| format!("Notification {id} doesn't exist"))
        .collect::<Vec<_>>()
        .join("; ");
    Ok(Some(RuleFailure {
        code: "graylog_definition_invalid",
        reason: format!("notifications: {detail}; nothing is saved"),
        status: None,
        detail: None,
    }))
}

/// The warning for notifications that could not be read, each with the status
/// Graylog answered, or `None` when there are none.
fn notifications_unchecked(unchecked: &[(String, u16)]) -> Option<Warning> {
    if unchecked.is_empty() {
        return None;
    }
    let ids = unchecked
        .iter()
        .map(|(id, status)| match status {
            403 => format!("{id} (HTTP 403: the token lacks `eventnotifications:read`)"),
            status => format!("{id} (HTTP {status})"),
        })
        .collect::<Vec<_>>()
        .join(", ");
    Some(Warning {
        event: NOTIFICATION_UNCHECKED,
        detail: format!(
            "could not read the notification(s) the definition names: {ids}; opentide does not \
             check that they exist, and Graylog will not check them either, so an id Graylog \
             does not hold is saved without an error; grant `eventnotifications:read` \
             to check them before saving"
        ),
    })
}

/// Graylog's verdict on the query, before anything is saved: `false` on
/// `ERROR`.
async fn query_accepted(
    client: &Client<'_>,
    compiled: &CompiledDefinition,
    outcome: &mut RuleOutcome,
) -> Result<bool, Failure> {
    let verdict = client
        .validate_query(&validate_body(compiled), None)
        .await??;
    outcome.warnings.extend(verdict.warnings);
    let errors = verdict.errors;
    if errors.is_empty() {
        return Ok(true);
    }
    outcome.failure = Some(RuleFailure {
        code: QUERY_INVALID,
        reason: format!(
            "Graylog refuses the query, so nothing is saved: {}",
            errors.join("; ")
        ),
        status: None,
        detail: None,
    });
    Ok(false)
}

async fn create(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let compiled = &rule.compiled;
    let answer = match client.create(&create_body(compiled)).await {
        Ok(Ok(answer)) => answer,
        Ok(Err(error)) => return Err(Failure::Rule(error)),
        // No answer: the create may have happened. Titles are not unique, so
        // a retry could create a second definition; it is never retried.
        Err(error)
            if matches!(
                *error.error,
                ConnectorError::Unreachable { .. }
                    | ConnectorError::Timeout { .. }
                    | ConnectorError::Answer { .. }
            ) =>
        {
            outcome.failure = Some(create_unconfirmed(compiled, &error.to_string()));
            return Ok(());
        }
        Err(error) => return Err(Failure::Tenant(error)),
    };
    let Some(definition_id) = answer.and_then(|created| created.id) else {
        outcome.failure = Some(RuleFailure {
            code: "graylog_create_unconfirmed",
            reason: format!(
                "the create of {} answered no 24-hex id, so Graylog may have saved the \
                 definition without opentide knowing its id. It carries {}: the next deploy \
                 finds it by that marker and adopts it, or creates it if Graylog kept none",
                opentide_schema::configuration::repr::quote(&compiled.title),
                marker_text(&compiled.uuid, compiled.version),
            ),
            status: None,
            detail: None,
        });
        return Ok(());
    };
    outcome.state = IdChange::Record(definition_id.clone());
    outcome.event = Some(("graylog_definition_created", definition_id));
    Ok(())
}

/// The bound definition is gone (Graylog's own `404`, on the scope read or on
/// the update), and nothing was written. A [`marked`](RuleDeploy::marked)
/// rule's outcome says so ([`RuleOutcome::gone`]): the caller looks the rule
/// up by its marker, in every run, and adopts the one found, or creates it
/// again (`graylog_definition_recreated`) or, under a DISABLEMENT, forgets
/// the id (the seam's `external_id_missing`). An unmarked one keeps the by-id
/// answer: forgotten under a DISABLEMENT (`graylog_definition_missing`), else
/// created again here, unless its *recreate_refusal* says it cannot be.
async fn gone(
    client: &Client<'_>,
    rule: &RuleDeploy,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    if rule.disable {
        outcome.state = IdChange::Forget;
    }
    if rule.marked {
        outcome.gone = true;
        return Ok(());
    }
    if rule.disable {
        outcome.warnings.push(Warning {
            event: "graylog_definition_missing",
            detail: "the recorded definition no longer exists on the tenant; its id is removed"
                .to_owned(),
        });
        return Ok(());
    }
    outcome.warnings.push(Warning {
        event: "graylog_definition_recreated",
        detail: "the recorded definition no longer exists on the tenant; creating it again"
            .to_owned(),
    });
    if let Some(refusal) = &rule.recreate_refusal {
        outcome.failure = Some(RuleFailure {
            code: REQUEST_FAILED,
            reason: refusal.clone(),
            status: None,
            detail: None,
        });
        return Ok(());
    }
    Box::pin(create(client, rule, outcome)).await
}

/// What a create that got no answer reports: the definition may exist with an
/// id opentide does not know, and a retry could create a second one
/// (`graylog_create_unconfirmed`). It is not sent again in the run; the next
/// run finds the definition by its marker and adopts it.
pub fn create_unconfirmed(compiled: &CompiledDefinition, detail: &str) -> RuleFailure {
    RuleFailure {
        code: "graylog_create_unconfirmed",
        reason: format!(
            "the create of {} got no answer, so Graylog may have saved the definition with an \
             id opentide does not know. It was not sent again, since titles are not unique and a \
             second create could make a copy. The definition carries {}: the next deploy finds \
             it by that marker and adopts it, or creates it if Graylog kept none",
            opentide_schema::configuration::repr::quote(&compiled.title),
            marker_text(&compiled.uuid, compiled.version),
        ),
        status: None,
        detail: Some(detail.to_owned()),
    }
}

// --- queries ---------------------------------------------------------------------

/// Fields every search asks for before 7.2, where Graylog returns only the
/// fields it is asked for.
pub const BASE_FIELDS: [&str; 3] = ["timestamp", "source", "message"];
/// Graylog's placeholder for a field a message does not have.
pub const MISSING: &str = "-";

fn query_field_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern, tested below")]
    PATTERN.get_or_init(|| {
        Regex::new(r"(?:^|[^\w.@\\-])(?:_exists_:)?([A-Za-z0-9_@-]+(?:\.[A-Za-z0-9_@-]+)*):")
            .expect("a valid pattern")
    })
}

fn stream_id_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    #[expect(clippy::expect_used, reason = "a literal pattern, tested below")]
    PATTERN.get_or_init(|| Regex::new(r"^[0-9a-f]{24}$").expect("a valid pattern"))
}

/// The `fields` a search asks for: none on 7.2+, where Graylog returns every
/// field (`requested_fields`).
///
/// Before 7.2 Graylog returns only the fields it is asked for: the message's
/// timestamp, source and message, and the fields the query names. On 6.3 and
/// 7.0, Graylog splits a requested name on `.`, so a dotted field is not
/// asked for.
pub fn requested_fields(query: &str, version: Version) -> Option<Vec<String>> {
    if version >= Version(7, 2, 0) {
        return None;
    }
    let mut fields: Vec<String> = BASE_FIELDS
        .iter()
        .map(|field| (*field).to_owned())
        .collect();
    for captures in query_field_pattern().captures_iter(query) {
        let Some(name) = captures.get(1).map(|name| name.as_str()) else {
            continue;
        };
        if name == "_exists_" || fields.iter().any(|field| field == name) {
            continue;
        }
        if name.contains('.') && version < Version(7, 1, 0) {
            continue;
        }
        fields.push(name.to_owned());
    }
    Some(fields)
}

/// Stream ids for `aliases` (or the tenant's `streams` when there are none),
/// from the tenant's `stream_ids` table (`resolve_streams`).
///
/// A 24-hex value is a stream id already. An alias the tenant does not define
/// is `graylog_alias_unknown`.
pub fn resolve_streams(
    cx: TenantContext<'_>,
    aliases: &[String],
) -> Result<Vec<String>, ConnectorError> {
    let names: Vec<String> = if aliases.is_empty() {
        cx.tenant.strings("streams")
    } else {
        aliases.to_vec()
    };
    let table = cx.tenant.table("stream_ids");
    let id_of = |name: &str| {
        table
            .iter()
            .find(|(alias, _)| alias == name)
            .map(|(_, id)| id.clone())
    };
    let unknown: Vec<&str> = names
        .iter()
        .map(String::as_str)
        .filter(|name| id_of(name).is_none() && !stream_id_pattern().is_match(name))
        .collect();
    if !unknown.is_empty() {
        return Err(ConnectorError::Refused {
            platform: PLATFORM.to_owned(),
            tenant: cx.tenant.label.tenant.clone(),
            message: format!(
                "graylog_alias_unknown: stream alias(es) {} are not in tenant {}'s stream_ids \
                 table",
                unknown.join(", "),
                cx.tenant.label.tenant
            ),
            detail: None,
            // Found in the tenant's setup before any request.
            status: None,
        });
    }
    Ok(names
        .iter()
        .map(|name| id_of(name).unwrap_or_else(|| name.clone()))
        .collect())
}

/// What `/api/search/messages` answers.
#[derive(Default, Deserialize)]
struct RowsAnswer {
    /// Each column an object; anything else is not one.
    #[serde(default, deserialize_with = "lenient")]
    schema: Vec<Lenient<Option<Obj<SchemaEntry>>>>,
    /// Each row a list of cells; anything else is not a row.
    #[serde(default, deserialize_with = "lenient")]
    datarows: Vec<Lenient<Option<Vec<Json>>>>,
}

/// One column of the `schema`.
#[derive(Default, Deserialize)]
struct SchemaEntry {
    #[serde(default)]
    field: Member,
    #[serde(default)]
    name: Member,
    #[serde(default, rename = "type", deserialize_with = "lenient")]
    kind: Option<String>,
}

/// The columns and rows of a `/api/search/messages` answer: a value
/// Graylog left out (`-`) or null is not in its row.
#[derive(Debug, Clone, PartialEq)]
pub struct Rows {
    /// Whether rows may be missing.
    pub completeness: Completeness,
    /// The columns, in the answer's order.
    pub columns: Vec<QueryColumn>,
    /// The rows, each by column name.
    pub rows: Vec<Row>,
}

impl Rows {
    /// The rows an answer holds; `None` for JSON without a `datarows` list.
    fn from_json(payload: &Json) -> Option<Self> {
        payload.get("datarows")?.as_array()?;
        let answer: RowsAnswer = crate::reply::read_json(payload);
        let columns: Vec<QueryColumn> = answer
            .schema
            .into_iter()
            .filter_map(|entry| entry.0)
            .map(|Obj(entry)| QueryColumn {
                name: entry
                    .field
                    .get()
                    .filter(|name| name.is_filled())
                    .or_else(|| entry.name.get())
                    .map(Json::to_text)
                    .unwrap_or_default(),
                kind: entry.kind,
            })
            .collect();
        let rows = answer
            .datarows
            .into_iter()
            .filter_map(|datarow| datarow.0)
            .map(|values| {
                let mut row = Row::new();
                for (column, value) in columns.iter().zip(values) {
                    if value.is_null() || value.as_str() == Some(MISSING) {
                        continue;
                    }
                    row.insert(column.name.clone(), value);
                }
                row
            })
            .collect();
        Some(Self {
            completeness: crate::completeness::listed_errors(
                payload.get("errors").and_then(Json::as_array),
            ),
            columns,
            rows,
        })
    }
}

/// A query's check or search Graylog answered with *error*: a server error,
/// or a 408 or 429 still there after the retries, says nothing about the
/// query ([`ConnectorError::Inconclusive`], #3425); any other is a refusal.
fn refused(tenant: &str, error: &ApiError) -> ConnectorError {
    if crate::error::is_inconclusive(error.status) {
        return ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            error.status,
            format!("Graylog answered HTTP {} on {tenant}", error.status),
            Some(error.detail()),
        );
    }
    // A 2xx is here only because its body was not the answer's.
    if (200..300).contains(&error.status) {
        return crate::completeness::not_understood(
            PLATFORM,
            tenant,
            format!("Graylog did not answer the query on {tenant}"),
            Some(error.detail()),
        );
    }
    ConnectorError::Refused {
        platform: PLATFORM.to_owned(),
        tenant: tenant.to_owned(),
        message: format!("Graylog refused the query on {tenant}"),
        detail: Some(error.detail()),
        status: Some(error.status),
    }
}

/// The platform: a deployer, a live validator and a query runner.
#[derive(Debug, Default)]
pub struct Graylog {
    /// The tenants' listings of the run, which a rule with no recorded id is
    /// looked up in by its marker ([`Deployer::begin`] forgets a tenant's).
    listings: Listings<Vec<Listed>>,
}

impl Graylog {
    /// The platform; its deployer reads the tenant's version before each
    /// rule, unless the request carries it ([`Deployer::begin`]).
    pub fn new() -> Self {
        Self::default()
    }

    /// The tenant's version (`GET /api/`), read as [`Deployer::deploy`]
    /// reads it before a rule, for a caller that reads it once per tenant and
    /// then deploys on it ([`Deployer::begin`]), as `opentide deploy`
    /// does: the rules it compiles depend on it.
    ///
    /// # Errors
    ///
    /// A [`DeployError`] of scope [`crate::connector::DeployScope::Tenant`], as the deploy's own
    /// read fails: a version read Graylog refuses (`graylog_forbidden`,
    /// `graylog_request_failed`, with the answer's status and `detail`), a
    /// version below 6.3 ([`VERSION_UNSUPPORTED`]), a refused token
    /// ([`TENANT_UNAUTHORIZED`]), or no answer (the connector error it came
    /// from is [`DeployError::connector`]).
    pub async fn read_version(cx: TenantContext<'_>) -> Result<Version, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        tenant_version(cx).await.map_err(|failure| match failure {
            Failure::Rule(error) => DeployError::tenant(
                failed_with(&error)
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant),
            ),
            Failure::Tenant(error) => tenant_failure(error),
        })
    }
}

/// A version opentide cannot deploy to, or no version (a tenant's failure).
pub const VERSION_UNSUPPORTED: &str = "graylog_version_unsupported";
/// Notifications a definition names that deploy could not read (a warning).
pub const NOTIFICATION_UNCHECKED: &str = "graylog_notification_unchecked";
/// A version that does not revoke access tokens reliably (a warning).
pub const VERSION_VULNERABLE: &str = "graylog_version_vulnerable";
/// A token Graylog refuses (a tenant's failure).
pub const TENANT_UNAUTHORIZED: &str = crate::tenant_codes::GRAYLOG.unauthorized;
/// A refused request (a tenant's answer no other code covers).
pub const REQUEST_FAILED: &str = crate::tenant_codes::GRAYLOG.request_failed;
/// A body that carries fields the tenant's version does not take.
pub const FIELD_UNSUPPORTED: &str = "graylog_field_unsupported_version";

/// The tenant's `url` and `token`: what [`Deployer::open`] and
/// [`Prober::probe`] resolve before they send anything.
fn resolve(cx: TenantContext<'_>) -> Result<(), ConnectorError> {
    cx.tenant.secret("url")?;
    cx.tenant.secret("token").map(|_| ())
}

impl Prober for Graylog {
    /// The credentials resolved as a deploy resolves them (Graylog has no
    /// sign-in), then the read that says whether the token may read every
    /// event definition (`Client::reads_every_definition`), which every
    /// deploy needs. Neither the root ([`ROOT_PATH`]), which answers anyone,
    /// nor the definitions listing, which answers `200` and an empty page to
    /// a token that may read none, says so. A 401 is `authentication_failed`,
    /// a 403 too; any answer but Graylog's own 404 `tenant_refused`.
    fn probe<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        crate::connector::probing(async move {
            resolve(cx)?;
            let tenant = &cx.tenant.label.tenant;
            let Err(error) = Client::new(cx).reads_every_definition().await? else {
                return Ok(());
            };
            if error.forbidden() {
                return crate::connector::probe_verdict(
                    PLATFORM,
                    tenant,
                    &format!("reading every event definition, which needs {READ_PERMISSION}"),
                    error.status,
                );
            }
            Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                Some(error.status),
                format!(
                    "{PLATFORM} tenant '{tenant}' answered HTTP {} to {} {}, not Graylog's own \
                     404 for an event definition that does not exist: check the tenant's url",
                    error.status, error.method, error.path
                ),
                None,
            ))
        })
    }
}

impl Deployer for Graylog {
    /// The tenant's `url` and `token`: nothing is sent. `opentide deploy`
    /// then reads the version, once, before any write.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { resolve(cx) })
    }

    /// The tenant opened, and its version read, once, before any rule
    /// ([`Graylog::read_version`]): the state is that [`Version`], which the
    /// caller compiles its rules for and hands back on each request
    /// ([`DeployRequest::with_state`]), so a deploy reads it no more. A
    /// failure is the tenant's, before any rule is sent.
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<TenantState, DeployError>> {
        Box::pin(async move {
            resolve(cx).map_err(|error| {
                let mut failed = DeployError::from(error);
                failed.scope = crate::connector::DeployScope::Tenant;
                failed
            })?;
            // A run never answers with an older run's listing.
            self.listings.invalidate(&cx.tenant.label.tenant);
            Ok(TenantState::of(Self::read_version(cx).await?))
        })
    }

    /// One rule, from the compiled create body alone (a delete needs none):
    /// the definition is read back from it (flat, or wrapped in `entity`),
    /// then the tenant's version is read, as `opentide deploy` reads it
    /// before any write, unless the request carries the version
    /// [`Deployer::begin`] read ([`DeployRequest::state`]). A body that carries fields the version
    /// does not take ([`graylog::unsupported_fields`]: `deploy_plan`
    /// compiles for 7.2) fails the rule before any write
    /// ([`FIELD_UNSUPPORTED`]), since Graylog would drop them; one that fits
    /// is sent in the shape the version takes (6.3 flat, 7.x wrapped in
    /// `entity`). A version that does not revoke access tokens reliably is
    /// the outcome's `graylog_version_vulnerable` warning, as `opentide
    /// deploy` warns of it. What was done is the outcome's event
    /// (`graylog_definition_created`, `graylog_definition_updated`,
    /// `graylog_definition_deleted`, each with its `definition_id`).
    ///
    /// A rule Graylog refuses fails with its own code (`graylog_query_invalid`,
    /// `graylog_request_failed`, `graylog_create_unconfirmed`, ...), the
    /// answer's status and its `detail`, or the request's recreate refusal;
    /// [`DeployError::partial`] keeps the warnings raised before the
    /// failure. A version read Graylog refuses (`graylog_forbidden`,
    /// `graylog_request_failed`), a version below 6.3
    /// ([`VERSION_UNSUPPORTED`]), a refused token ([`TENANT_UNAUTHORIZED`])
    /// or no answer fail the tenant. [`deploy_rule`] takes the compiled
    /// definition itself.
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
            let definition = definition_of(request).map_err(|error| error.refusal(tenant))?;
            let version = match request.state.get::<Version>().copied() {
                Some(version) => version,
                None => Self::read_version(cx).await?,
            };
            if let Some(failure) = unsupported(&definition, version, tenant) {
                return Err(DeployError::rule(located(failure)));
            }
            // The rule's marker, as the lookup reads it: the rule's uuid the
            // request names when it adopts, else the one `opentide deploy`
            // gave it. A request that names none (a hand-built one) is
            // looked up by nothing, and the body's own marker names the
            // definition in a message.
            let marker = if request.adopt {
                Some(request.rule_id.as_str())
            } else {
                request.uuid.as_deref()
            };
            let compiled = compiled_of(definition, request, marker, version);
            let lookup = Lookup {
                listings: &self.listings,
                uuid: marker.unwrap_or(&request.rule_id),
                version,
            };
            let client = Client::new(cx);
            let find = |gone: Option<String>| {
                let (lookup, client) = (&lookup, &client);
                async move { lookup.listing(client, gone.as_deref(), located).await }
            };
            let was_gone = std::sync::atomic::AtomicBool::new(false);
            let sent = std::sync::atomic::AtomicBool::new(false);
            let apply = |target: Target| async {
                let first = !sent.swap(true, std::sync::atomic::Ordering::Relaxed);
                let target_is_create = target == Target::Create;
                let target_id = target.id().unwrap_or_default().to_owned();
                let (action, rule_id) = match target {
                    Target::Create => (Action::Create, request.rule_id.clone()),
                    Target::Delete(permit) => {
                        let id = permit.id().to_owned();
                        (Action::Delete(permit), id)
                    }
                    Target::Existing(id) => (Action::Update(id.clone()), id),
                };
                let rule = RuleDeploy {
                    action,
                    compiled: compiled.clone(),
                    disable: request.operation == Operation::Disable,
                    recreate_refusal: request
                        .recreate_refusal
                        .as_ref()
                        .map(|refusal| refusal.message.clone())
                        .filter(|message| !message.is_empty()),
                    marked: marker.is_some(),
                };
                let mut outcome = deploy_rule(cx, &rule).await.map_err(tenant_failure)?;
                // One the seam is about to look up is left for that lookup to
                // judge (#4507).
                if !(outcome.gone && looks_up_gone(request, &target_id)) {
                    noted(
                        &self.listings,
                        tenant,
                        &target_id,
                        (&outcome.state, outcome.gone),
                        &compiled,
                    );
                }
                let gone = outcome.gone;
                if gone {
                    was_gone.store(true, std::sync::atomic::Ordering::Relaxed);
                }
                // The definition the recorded id named is gone, and the one
                // the marker did not find is created again.
                if target_is_create && was_gone.load(std::sync::atomic::Ordering::Relaxed) {
                    outcome.warnings.push(Warning {
                        event: "graylog_definition_recreated",
                        detail: "the recorded definition no longer exists on the tenant; \
                                 creating it again"
                            .to_owned(),
                    });
                }
                let done = reported(
                    outcome,
                    &rule_id,
                    request,
                    first.then_some(version),
                    located,
                )?;
                Ok(if gone {
                    Sent::Gone(done)
                } else {
                    Sent::Done(done)
                })
            };
            // A DISABLEMENT whose definition is gone and found nowhere else
            // is the seam's `external_id_missing`, its id forgotten.
            crate::deploy::adopt::deploy(&ADOPTION, (tenant, request), find, apply).await
        })
    }

    /// A pull request's staging copy, deleted once its ownership is checked
    /// (deployment-state "The ownership check", graylog-1.0 "Pull-request
    /// staging").
    ///
    /// The id is used exactly as given: one that is not 24 lower-case hex
    /// digits, untrimmed, is [`Retired::Left`], with nothing sent. The
    /// definition is read by its id
    /// (`GET /api/events/definitions/{id}`), since Graylog answers the
    /// `DELETE` of an id it does not have with `204`: Graylog's own `404`
    /// ([`ApiError::definition_missing`]) is [`Retired::Gone`], with no
    /// `DELETE`. One of another scope than `DEFAULT` (Graylog's own, which an
    /// update of an adopted definition refuses too) is [`Retired::Left`]. So
    /// is one that does not carry the marker of the rule, as adoption
    /// reads it on the tenant's version (`GET /api/`: the tag
    /// `opentide.<uuid>` from 7.2, or the description's last line
    /// `opentide: <uuid>`). Then the `DELETE`, whose own
    /// "doesn't exist" is [`Retired::Gone`] too. A `displaced` copy
    /// ([`StagedDelete::displaced`]) is read the same, its scope checked and
    /// its marker not.
    /// A copy deleted or gone leaves the run's listing, so a later adoption in
    /// the run never finds it.
    ///
    /// # Errors
    ///
    /// A read that fails or is not the definition, or a `DELETE` Graylog
    /// refuses, is the rule's failure, with the code of its answer
    /// ([`ApiError::code`]): nothing is deleted on a failed read. A refused
    /// token, no answer, or a version read that fails stops the tenant.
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

impl Graylog {
    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let id = request.id();
        if !is_canonical_definition_id(id) {
            return Ok(Retired::Left(format!(
                "{id:?} is not a Graylog definition id (24 lower-case hex digits)"
            )));
        }
        let failed = |error: &ApiError| {
            DeployError::rule(
                DeployFailure::new(
                    error.code(),
                    format!(
                        "{}; definition {id} of tenant {tenant:?} is left for the next run",
                        error.reason()
                    ),
                )
                .with_status(error.status)
                .with_field("platform", PLATFORM)
                .with_field("tenant", tenant),
            )
        };
        let client = Client::new(cx);
        let held = match client.get(id).await.map_err(tenant_failure)? {
            Ok(held) => held,
            Err(error) if error.definition_missing(id) => {
                self.listings.doubt(tenant, id);
                return Ok(Retired::Gone);
            }
            Err(error) => return Err(failed(&error)),
        };
        // A `2xx` that is not this definition (a proxy's `{}`) proves
        // nothing: nothing is deleted on it.
        let Some(listed) = Listed::of(&held)
            .ok()
            .flatten()
            .filter(|listed| listed.id == id)
        else {
            return Err(failed(&ApiError {
                earlier_copy_may_have_run: false,
                method: crate::transport::Method::GET.as_str().to_owned(),
                path: delete_path(id),
                status: 200,
                message: "not the event definition asked for".to_owned(),
                errors: Vec::new(),
            }));
        };
        if let Some(scope) = foreign_scope(&held) {
            return Ok(Retired::Left(format!(
                "Graylog definition {id} is of scope {scope}, not the DEFAULT scope opentide writes"
            )));
        }
        if request.marker_required() {
            let version = Self::read_version(cx).await?;
            if !listed.marked(request.uuid(), version) {
                return Ok(Retired::Left(format!(
                    "Graylog definition {id} does not carry the marker of its rule, {}",
                    marker_text(request.uuid(), version)
                )));
            }
        }
        let permit = match request.permit(&format!("Graylog definition {id}"), tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        let retired = match client.delete(permit).await.map_err(tenant_failure)? {
            Ok(()) => Retired::Deleted,
            Err(error) if error.definition_missing(id) => {
                Retired::Gone.deleted_if(error.earlier_copy_may_have_run)
            }
            Err(error) => return Err(failed(&error)),
        };
        if matches!(retired, Retired::Gone) {
            self.listings.doubt(tenant, id);
        } else {
            self.listings.forget(tenant, id);
        }
        Ok(retired)
    }
}

/// The definition the request carries, as the deploy of one rule reads it:
/// its title, and the uuid of the rule (*marker*, else the body's own).
fn compiled_of(
    definition: opentide_compile::json::Object,
    request: &DeployRequest,
    marker: Option<&str>,
    version: Version,
) -> CompiledDefinition {
    CompiledDefinition {
        uuid: marker
            .map(str::to_owned)
            .or_else(|| rule_uuid(&definition, &request.rule_id))
            .unwrap_or_else(|| request.rule_id.clone()),
        title: definition
            .get("title")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned(),
        version,
        definition,
        warnings: Vec::new(),
        unresolved: Vec::new(),
    }
}

/// What a deploy of the rule to the definition *definition_id* (the one it
/// was sent to, or the rule's uuid for a create) reports: its outcome, or
/// its failure with what it did before. *version* is the tenant's when the
/// outcome is the first of the rule's requests.
fn reported(
    outcome: RuleOutcome,
    definition_id: &str,
    request: &DeployRequest,
    version: Option<Version>,
    located: impl Fn(DeployFailure) -> DeployFailure,
) -> Result<DeployOutcome, DeployError> {
    // The version's own warning is raised by the first request of the rule
    // only: a rule sent twice (its recorded id, then the one adopted) warns
    // once.
    let warnings = match version {
        Some(version) => deploy_warnings(version, outcome.warnings),
        None => outcome
            .warnings
            .into_iter()
            .map(|warning| DeployWarning::new(warning.event, warning.detail))
            .collect(),
    };
    let mut done =
        DeployOutcome::with_id_change(outcome.state.clone(), definition_id, request.operation)
            .with_warnings(warnings);
    done.events = outcome
        .event
        .into_iter()
        .map(|(name, id)| DeployEvent::new(name).with_field("definition_id", id))
        .collect();
    let Some(failure) = outcome.failure else {
        return Ok(done);
    };
    let mut failed = located(DeployFailure::new(failure.code, failure.reason));
    if let Some(status) = failure.status {
        failed = failed.with_status(status);
    }
    let failed = match failure.detail {
        Some(detail) => failed.with_field("detail", detail),
        None => failed,
    };
    // A failure leaves no id to record: only the warnings before it.
    done.remote_id = None;
    done.events.clear();
    Err(DeployError::rule(failed).with_partial(done))
}

/// Why a deploy request's body holds no event definition: its text is the
/// refusal the deploy reports.
#[derive(Debug, thiserror::Error)]
enum DefinitionError {
    /// The body is not JSON.
    #[error("the compiled body is not JSON: {0}")]
    NotJson(serde_json::Error),
    /// The body, or its `entity`, is not an object.
    #[error("the compiled body carries no event definition")]
    NoDefinition,
}

impl DefinitionError {
    /// The tenant's refusal of the rule, in this error's words.
    fn refusal(&self, tenant: &str) -> DeployError {
        DeployError::from(ConnectorError::refused(
            PLATFORM,
            tenant,
            None,
            self.to_string(),
            None,
        ))
    }
}

/// The definition a request's body carries (flat, or wrapped in `entity`),
/// without the `share_request` a 6.3 create body has beside it; a delete
/// reads nothing from its body, as `opentide deploy`'s.
fn definition_of(
    request: &DeployRequest,
) -> Result<opentide_compile::json::Object, DefinitionError> {
    if request.operation == Operation::Delete {
        return Ok(opentide_compile::json::Object::new());
    }
    let body: Json = serde_json::from_slice(&request.body).map_err(DefinitionError::NotJson)?;
    let Some(Json::Object(definition)) = body.get("entity").or(Some(&body)) else {
        return Err(DefinitionError::NoDefinition);
    };
    let mut definition = definition.clone();
    definition.shift_remove("share_request");
    Ok(definition)
}

/// The rule's UUID, read from the body: from its marker tag `opentide.<uuid>`
/// (7.2 and later), which compile writes first, so a block's own tag naming
/// another rule, which comes after it, is never read as this rule's (`rule_id`
/// itself when its tag is there, a create's); before 7.2 from the description's
/// last line, `opentide: <uuid>`. `None` for a body with neither.
fn rule_uuid(definition: &opentide_compile::json::Object, rule_id: &str) -> Option<String> {
    if let Some(Json::Array(tags)) = definition.get("tags") {
        let tags: Vec<&str> = tags.iter().filter_map(Json::as_str).collect();
        let own = format!("opentide.{rule_id}").to_lowercase();
        if tags.contains(&own.as_str()) {
            return Some(rule_id.to_owned());
        }
        if let Some(uuid) = tags
            .first()
            .and_then(|tag| tag.strip_prefix("opentide."))
            .and_then(opentide_core::ids::canonical)
        {
            return Some(uuid);
        }
    }
    definition
        .get("description")
        .and_then(Json::as_str)
        .and_then(opentide_compile::marker::description_uuid)
        .map(str::to_owned)
}

/// The tenant's version (`GET /api/`).
async fn tenant_version(cx: TenantContext<'_>) -> Result<Version, Failure> {
    Ok(Client::new(cx).version().await??)
}

/// A refused version read: `graylog_forbidden` or `graylog_request_failed`,
/// with the answer's status and `detail`.
fn failed_with(error: &ApiError) -> DeployFailure {
    let code = if error.forbidden() {
        "graylog_forbidden"
    } else {
        REQUEST_FAILED
    };
    DeployFailure::new(code, error.reason())
        .with_status(error.status)
        .with_field("detail", error.detail())
}

/// A tenant's failure, with its own code when the request that raised it
/// names one ([`VERSION_UNSUPPORTED`], [`TENANT_UNAUTHORIZED`]): each of its
/// rules would fail the same way.
fn tenant_failure(error: CodedError) -> DeployError {
    error.into_tenant_failure()
}

/// What a deploy on a tenant running `version` raised: the warning of a
/// version that does not revoke access tokens reliably (as `opentide deploy`
/// warns `graylog_version_vulnerable`), then the rule's.
fn deploy_warnings(version: Version, raised: Vec<Warning>) -> Vec<DeployWarning> {
    let vulnerable = opentide_compile::graylog::is_vulnerable(version).then(|| {
        DeployWarning::new(
            VERSION_VULNERABLE,
            format!(
                "Graylog {version} does not revoke access tokens reliably ({}); upgrade to \
                 6.3.12, 7.0.16, 7.1.12 or later",
                opentide_compile::graylog::ADVISORY
            ),
        )
    });
    vulnerable
        .into_iter()
        .chain(
            raised
                .into_iter()
                .map(|warning| DeployWarning::new(warning.event, warning.detail)),
        )
        .collect()
}

impl LiveValidator for Graylog {
    /// `POST /api/search/validate` over the request's window: the query is
    /// parsed against the streams' field mappings and no search runs.
    /// `ERROR` explanations refuse the query;
    /// `WARNING` and `INFO` ones are the check's warnings, each with
    /// Graylog's line and column.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move {
            let client = Client::new(cx);
            let mut body = opentide_compile::json::Object::new();
            body.insert("query".into(), request.text.clone().into());
            body.insert(
                "streams".into(),
                Json::Array(
                    resolve_streams(cx, &request.index)?
                        .into_iter()
                        .map(Json::Str)
                        .collect(),
                ),
            );
            let mut timerange = opentide_compile::json::Object::new();
            timerange.insert("type".into(), "relative".into());
            timerange.insert("range".into(), Json::Int(request.window.seconds()));
            body.insert("timerange".into(), Json::Object(timerange));
            let verdict = client
                .validate_query(&Json::Object(body), Some(request.timeout))
                .await?
                .map_err(|error| refused(&cx.tenant.label.tenant, &error))?;
            let Verdict { errors, warnings } = verdict;
            if !errors.is_empty() {
                return Err(ConnectorError::Refused {
                    platform: PLATFORM.to_owned(),
                    tenant: cx.tenant.label.tenant.clone(),
                    message: format!("Graylog refused the query on {}", cx.tenant.label.tenant),
                    detail: Some(errors.join("; ")),
                    // The validation's answer was a success that lists the
                    // query's errors: no error status.
                    status: None,
                });
            }
            Ok(LiveCheck {
                result: None,
                errors: Vec::new(),
                warnings: warnings
                    .into_iter()
                    .map(|warning| format!("{}: {}", warning.event, warning.detail))
                    .collect(),
            })
        })
    }
}

impl QueryRunner for Graylog {
    /// `POST /api/search/messages`, which reads messages and saves nothing: the
    /// newest rows first, one more than the limit to tell a cut, and `--index` as stream aliases.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move {
            let client = Client::new(cx);
            let streams = resolve_streams(cx, &request.index)?;
            let mut body = opentide_compile::json::Object::new();
            body.insert("query".into(), request.text.clone().into());
            body.insert(
                "streams".into(),
                Json::Array(streams.into_iter().map(Json::Str).collect()),
            );
            let mut timerange = opentide_compile::json::Object::new();
            timerange.insert("type".into(), "absolute".into());
            timerange.insert(
                "from".into(),
                crate::connector::utc_z(request.window.start).into(),
            );
            timerange.insert(
                "to".into(),
                crate::connector::utc_z(request.window.end).into(),
            );
            body.insert("timerange".into(), Json::Object(timerange));
            body.insert(
                "size".into(),
                Json::Int(i64::try_from(request.limit.saturating_add(1)).unwrap_or(i64::MAX)),
            );
            body.insert("sort".into(), "timestamp".into());
            body.insert("sort_order".into(), "desc".into());
            let version = client
                .version()
                .await?
                .map_err(|error| refused(&cx.tenant.label.tenant, &error))?;
            if let Some(fields) = requested_fields(&request.text, version) {
                body.insert(
                    "fields".into(),
                    Json::Array(fields.into_iter().map(Json::Str).collect()),
                );
            }
            let Rows {
                columns,
                rows,
                completeness,
            } = client
                .search_messages(&Json::Object(body), Some(request.timeout))
                .await?
                .map_err(|error| refused(&cx.tenant.label.tenant, &error))?;
            let truncated = rows.len() > request.limit;
            let mut warnings = Vec::new();
            let completeness = completeness.warn(&mut warnings);
            Ok(QueryOutcome {
                columns,
                rows: rows.into_iter().take(request.limit).collect(),
                truncated,
                completeness,
                warnings,
                vendor_query_id: None,
                sent: None,
                language: Some("lucene".to_owned()),
            })
        })
    }
}

impl Platform for Graylog {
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
        Some(crate::backtest::graylog::shared())
    }

    /// A definition with no recorded id is looked up by its opentide marker
    /// (the tag on 7.2 and later, the description line on any version)
    /// before a create (graylog-1.1, Pull-request staging).
    fn adopts_by_marker(&self) -> bool {
        true
    }
}

// ---------------------------------------------------------------------------
// Drift.
// ---------------------------------------------------------------------------

/// What Graylog does to a definition between the write and the read, as
/// [`explain`] reads it (`opentide drift`'s explanation of what
/// [`unchanged`] rejects): a `PUT` replaces the whole definition, so a member
/// the tenant holds and no deploy sends is reported; Graylog's own members
/// (`SERVER_FIELDS`) are never a difference, the tags and ATT&CK ids are
/// sets (`SETS`), and a member the tenant answers empty equals one opentide
/// leaves out. No member of a definition carries a credential (stream and
/// notification ids are identifiers, not secrets), so none is redacted.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &SERVER_FIELDS,
    report_added: true,
    false_is_empty: false,
    default: is_default,
    omitted: crate::drift::no_default,
    required: &[],
    null_is_absent: false,
    empties_equal: false,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &SETS,
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    secrets: &[],
};

/// The definition `body` carries, as [`update_body`] sends it but for its
/// `id` (the address, which Graylog writes itself): a create body's `entity`
/// when it has one (7.0 and later), else the body itself, without the
/// `share_request` beside the definition. `None` when the body is no object.
pub fn expected_definition(body: &Json) -> Option<Json> {
    let entity = body
        .get("entity")
        .filter(|entity| entity.as_object().is_some());
    let Json::Object(object) = entity.unwrap_or(body) else {
        return None;
    };
    let mut definition = object.clone();
    definition.shift_remove("share_request");
    definition.shift_remove("id");
    Some(Json::Object(definition))
}

/// The definition a `GET /api/events/definitions/{id}` answered, in the shape
/// [`unchanged`] takes: the bare definition, with the `state` it keeps
/// beside it. `None` for a read the auditor cannot interpret (not an object,
/// or a `state` that is neither `ENABLED` nor `DISABLED`): such a rule is
/// never in sync.
pub fn held_definition(answer: &Json) -> Option<Json> {
    let state = answer.get("state").and_then(Json::as_str)?;
    (answer.as_object().is_some() && matches!(state, "ENABLED" | "DISABLED"))
        .then(|| answer.clone())
}

/// The fields [`unchanged`] rejects, each at its path with both values
/// ([`DRIFT`]); the scheduling is a difference at `state`. `expected` is
/// [`expected_definition`] with its placeholders resolved.
pub fn explain(held: &Json, expected: &Json, enabled: bool) -> Vec<crate::drift::Difference> {
    let wanted = if enabled { "ENABLED" } else { "DISABLED" };
    let mut found = Vec::new();
    let state = held.get("state").and_then(Json::as_str);
    if state != Some(wanted) {
        found.push(crate::drift::Difference {
            path: "state".to_owned(),
            kind: crate::drift::Kind::Changed,
            expected: Some(Json::Str(wanted.to_owned())),
            observed: state.map(|state| Json::Str(state.to_owned())),
        });
    }
    let mut sent = expected.clone();
    if let Json::Object(members) = &mut sent {
        // The scheduling is the `?schedule` of the `PUT`, not a member.
        members.shift_remove("state");
    }
    let held = without_series_defaults(held, &sent);
    found.extend(crate::drift::diff(&sent, &held, &DRIFT));
    found
}

/// The verdict on the definition the tenant holds (`held`, `None` when it has
/// none): [`unchanged`], the deploy's own check, decides; [`explain`] lists
/// the fields. A rule expected disabled is in sync when the tenant holds it
/// disabled or does not hold it: Graylog's disable creates nothing for a
/// definition it does not find (the deploy's `recreate`).
pub fn audit_held(
    request: &crate::connector::AuditRequest,
    held: Option<&Json>,
) -> crate::connector::Audit {
    use crate::connector::{Audit, AuditState, Expect};
    if request.expect == Expect::Present && request.disabled && held.is_none() {
        return Audit {
            found: None,
            state: AuditState::InSync,
            differences: Vec::new(),
            held: None,
        };
    }
    let enabled = !request.disabled;
    let resolved = |held: &Json| {
        expected_definition(&request.body)
            .map(|expected| crate::drift::resolve_placeholders(&expected, held))
    };
    Audit::of(
        request.expect,
        held,
        |held| resolved(held).is_none_or(|expected| !unchanged(held, &expected, enabled)),
        |held| resolved(held).map_or_else(Vec::new, |expected| explain(held, &expected, enabled)),
    )
}

/// What a failed read is, by its class and status alone.
fn audit_error(error: &CodedError) -> crate::connector::AuditError {
    use crate::connector::{AuditError, AuditFailure};
    if error.code == Some(TENANT_UNAUTHORIZED) {
        return AuditError::with_status(AuditFailure::Authentication, 401);
    }
    AuditError::of(&error.error)
}

impl crate::connector::Auditor for Graylog {
    /// `GET /api/events/definitions/{id}`, the definition as the tenant holds
    /// it, and the verdict of the deploy's own check ([`unchanged`]).
    /// A `404` naming the definition is missing; a `401`, a `403` or a `404`
    /// that names none (the route) fails the tenant, and a read that is not a
    /// definition is unreadable.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        use crate::connector::{AuditError, AuditFailure};
        Box::pin(async move {
            // The id is one path segment: a definition's id is 24 hex digits.
            if !definition_id_pattern().is_match(&request.rule_id) {
                return Err(AuditError::new(AuditFailure::Refused));
            }
            let read = Client::new(cx)
                .get(&request.rule_id)
                .await
                .map_err(|error| audit_error(&error))?;
            let held = match read {
                Ok(answer) => {
                    Some(held_definition(&answer).ok_or_else(|| AuditError::answered(200))?)
                }
                Err(error) if error.definition_missing(&request.rule_id) => None,
                Err(error) if error.not_found() => {
                    return Err(AuditError::with_status(AuditFailure::Route, 404));
                }
                Err(error) => return Err(AuditError::answered(error.status)),
            };
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Only Graylog's own defaults are excused: `config.event_limit: 0` and a
    /// template provider's `exclude_empty_fields: true` under `field_spec`,
    /// each part of that path needed.
    #[test]
    fn only_graylogs_own_defaults_are_excused() {
        let limit = "config.event_limit";
        assert!(is_default(limit, &Json::Int(0)));
        assert!(is_default(limit, &Json::Float(0.0)));
        assert!(!is_default(limit, &Json::Int(7)));
        assert!(!is_default(limit, &Json::Float(7.0)));
        assert!(!is_default("config.limit", &Json::Int(0)));
        assert!(!is_default("config.limit", &Json::Float(0.0)));
        let excluded = "field_spec.state.providers[0].exclude_empty_fields";
        assert!(is_default(excluded, &Json::Bool(true)));
        assert!(!is_default(excluded, &Json::Bool(false)));
        assert!(!is_default(excluded, &Json::Int(0)));
        for path in [
            "config.state.providers[0].exclude_empty_fields",
            "field_spec.state.templates[0].exclude_empty_fields",
            "field_spec.state.providers[0].require_values",
        ] {
            assert!(!is_default(path, &Json::Bool(true)), "{path}");
        }
    }

    /// A request body with no event definition is refused with the text the
    /// deploy has always reported; a delete reads nothing from its body.
    #[test]
    fn a_body_with_no_definition_is_refused_in_words() {
        let request = |operation, body: &str| DeployRequest::new("r", operation, body);
        let refused = |body: &str| {
            definition_of(&request(Operation::Create, body))
                .unwrap_err()
                .to_string()
        };
        assert!(refused("{").starts_with("the compiled body is not JSON: "));
        assert_eq!(
            refused("[]"),
            "the compiled body carries no event definition"
        );
        assert!(
            definition_of(&request(Operation::Delete, "{"))
                .unwrap()
                .is_empty()
        );
        let wrapped = request(
            Operation::Create,
            r#"{"entity": {"title": "t"}, "share_request": {}}"#,
        );
        assert_eq!(definition_of(&wrapped).unwrap().len(), 1);
    }

    /// A query Graylog answered with a server error, or a 408 or 429 still
    /// there after the retries, is inconclusive; any other status refuses it
    /// (#3425).
    #[test]
    fn a_server_error_to_a_query_is_inconclusive() {
        let error = |status| ApiError {
            earlier_copy_may_have_run: false,
            method: "POST".into(),
            path: VALIDATE_PATH.into(),
            status,
            message: "busy".into(),
            errors: Vec::new(),
        };
        let unavailable = refused("lab", &error(503));
        assert_eq!(unavailable.text(), "Graylog answered HTTP 503 on lab: busy");
        assert!(
            matches!(
                unavailable,
                ConnectorError::Inconclusive { status: 503, .. }
            ),
            "{unavailable:?}"
        );
        let bad = refused("lab", &error(400));
        assert_eq!(bad.text(), "Graylog refused the query on lab: busy");
        assert!(matches!(bad, ConnectorError::Refused { .. }), "{bad:?}");
        for (status, inconclusive) in [
            (407, false),
            (408, true),
            (429, true),
            (499, false),
            (500, true),
        ] {
            assert_eq!(
                matches!(
                    refused("lab", &error(status)),
                    ConnectorError::Inconclusive { .. }
                ),
                inconclusive,
                "{status}"
            );
        }
    }

    #[test]
    fn a_refused_call_does_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let answer = answer_to_bearer(&format!(
            r#"{{"message":"bad {TEST_BEARER}","errors":{{"query":["{TEST_BEARER} is wrong"]}}}}"#
        ));
        let (message, errors) = message_of(&answer);
        assert_eq!(message, "bad ***");
        let shown = format!("{errors:?}");
        assert!(
            shown.contains("*** is wrong") && !shown.contains(TEST_BEARER),
            "{shown}"
        );
    }

    fn answer(status: u16, body: &str) -> Answer {
        Answer {
            earlier_copy_may_have_run: false,
            status,
            content_type: Some("application/json".to_owned()),
            body: body.as_bytes().to_vec(),
            elapsed: Duration::from_millis(5),
            credentials: crate::answer::Credentials::default(),
        }
    }

    /// What a refused call's body says: its message, and its errors as lines.
    fn said(body: &str) -> (String, Vec<String>) {
        let (message, errors) = message_of(&answer(400, body));
        (
            message,
            errors
                .into_iter()
                .map(|(field, messages)| format!("{field}: {}", messages.join(" | ")))
                .collect(),
        )
    }

    #[test]
    fn the_message_of_a_refusal_is_the_text_of_what_is_filled() {
        for (message, expected) in [
            (r#""m""#, "m"),
            (r#""""#, ""),
            ("null", ""),
            ("[]", ""),
            ("{}", ""),
            ("7", "7"),
            ("false", "false"),
            (r#"["a",1]"#, r#"["a",1]"#),
            (r#"{"a":1}"#, r#"{"a":1}"#),
        ] {
            let body = format!(r#"{{"message":{message}}}"#);
            assert_eq!(said(&body), (expected.to_owned(), Vec::new()), "{body}");
        }
        for body in ["{}", "[1]", "null", "7", r#""x""#] {
            assert_eq!(said(body), (String::new(), Vec::new()), "{body}");
        }
    }

    #[test]
    fn the_errors_of_a_refusal_are_the_texts_of_each_field_sorted_by_name() {
        assert_eq!(
            said(
                r#"{"message":"m","errors":{
                    "title":["a","b"], "config.query":"bad", "alpha":7, "null":null,
                    "empty":[], "mixed":["x",1,null,["y"]], "obj":{"k":1}}}"#
            ),
            (
                "m".to_owned(),
                vec![
                    "alpha: 7".to_owned(),
                    "config.query: bad".to_owned(),
                    "empty: ".to_owned(),
                    r#"mixed: x | 1 | null | ["y"]"#.to_owned(),
                    "null: null".to_owned(),
                    r#"obj: {"k":1}"#.to_owned(),
                    "title: a | b".to_owned(),
                ]
            )
        );
        for errors in ["[]", r#"["a"]"#, r#""x""#, "null", "7", "true"] {
            let body = format!(r#"{{"errors":{errors}}}"#);
            assert_eq!(said(&body), (String::new(), Vec::new()), "{body}");
        }
    }

    #[test]
    fn a_refusal_that_is_not_json_is_described() {
        for body in [
            "",
            "<html><title>Bad gateway</title></html>",
            r#"{"message":"m"} x"#,
        ] {
            let (message, errors) = message_of(&answer(502, body));
            assert!(!message.is_empty(), "{body}");
            assert!(errors.is_empty(), "{body}");
        }
        assert!(
            message_of(&answer(502, ""))
                .0
                .starts_with("HTTP 502 with an empty body")
        );
    }

    #[test]
    fn the_version_is_a_text_from_6_3_and_what_else_is_shown_as_it_is() {
        let json = |text: &str| serde_json::from_str::<Json>(text).unwrap();
        for (raw, expected) in [
            (r#""6.3.0""#, Ok(Version(6, 3, 0))),
            (r#""7.0.1+abc""#, Ok(Version(7, 0, 1))),
            (r#""6.2.9""#, Err(r#""6.2.9""#)),
            (r#""soon""#, Err(r#""soon""#)),
            (r#""""#, Err(r#""""#)),
            ("7", Err("7")),
            ("6.3", Err("6.3")),
            ("true", Err("true")),
            (r#"["6.3.0"]"#, Err(r#"["6.3.0"]"#)),
            (r#"{"a":"6.3.0"}"#, Err(r#"{"a":"6.3.0"}"#)),
        ] {
            assert_eq!(
                supported_version(Some(&json(raw))),
                expected.map_err(str::to_owned),
                "{raw}"
            );
        }
        assert_eq!(supported_version(None), Err("no version".to_owned()));
    }

    fn api(method: &str, status: u16, message: &str) -> ApiError {
        ApiError {
            earlier_copy_may_have_run: false,
            method: method.to_owned(),
            path: "/api/events/definitions/x".to_owned(),
            status,
            message: message.to_owned(),
            errors: Vec::new(),
        }
    }

    #[test]
    fn the_failure_table() {
        assert_eq!(
            api("PUT", 400, "Immutable entity cannot be modified").code(),
            "graylog_definition_immutable"
        );
        assert_eq!(
            api("DELETE", 400, "Non-deletable entity cannot be deleted").code(),
            "graylog_definition_immutable"
        );
        // 7.x answers an update of a definition of another scope with a 500 (#4021).
        assert_eq!(
            api("PUT", 500, "Entity scope cannot be modified.").code(),
            "graylog_definition_immutable"
        );
        assert_eq!(
            api("DELETE", 409, "the definition is in use").code(),
            "graylog_definition_in_use"
        );
        // Only a DELETE is "in use".
        assert_eq!(
            api("PUT", 409, "the definition is in use").code(),
            "graylog_request_failed"
        );
        assert_eq!(api("PUT", 403, "no").code(), "graylog_forbidden");
        let mut invalid = api("POST", 400, "");
        invalid.errors = vec![("config.query".to_owned(), vec!["bad".to_owned()])];
        assert_eq!(invalid.code(), "graylog_definition_invalid");
        assert_eq!(invalid.detail(), "config.query: bad");
        assert_eq!(api("POST", 500, "").code(), "graylog_request_failed");
        assert_eq!(api("POST", 500, "").detail(), "no detail given");
        assert_eq!(
            api("POST", 500, "").to_string(),
            "POST /api/events/definitions/x: HTTP 500: no detail given"
        );
    }

    #[test]
    fn verdicts() {
        let (errors, warnings) = verdict_of(r#"{"status": "OK"}"#);
        assert!(errors.is_empty() && warnings.is_empty());
        let (errors, warnings) = verdict_of(
            r#"{"status": "ERROR", "explanations": [
                {"error_type": "QUERY_PARSING_ERROR", "error_title": "Cannot parse",
                 "error_message": "unexpected `*`", "begin_line": 1, "begin_column": 7},
                {"error_type": "UNKNOWN_FIELD", "error_message": "no such field"}]}"#,
        );
        assert_eq!(
            errors,
            ["Cannot parse: unexpected `*` (line 1, column 7)".to_owned()]
        );
        assert_eq!(
            warnings,
            [(
                "graylog_unknown_field",
                "UNKNOWN_FIELD: no such field".to_owned()
            )]
        );
        // An ERROR with no explanation of its own is still one error.
        let (errors, _) = verdict_of(r#"{"status": "ERROR"}"#);
        assert_eq!(errors, ["Graylog reports the query as ERROR".to_owned()]);
        // A WARNING status makes every explanation a warning.
        let (errors, warnings) = verdict_of(
            r#"{"status": "WARNING", "explanations": [{"error_type": "INVALID_OPERATOR"}]}"#,
        );
        assert!(errors.is_empty());
        assert_eq!(
            warnings,
            [("graylog_query_warning", "INVALID_OPERATOR".to_owned())]
        );
    }

    #[test]
    fn created_ids() {
        assert_eq!(
            id_of(Some(r#"{"id": " 65F1C0DE2A3B4C5D6E7F8091 "}"#)).as_deref(),
            Some("65f1c0de2a3b4c5d6e7f8091")
        );
        assert_eq!(id_of(Some(r#"{"id": "short"}"#)), None);
        assert_eq!(id_of(Some("{}")), None);
        assert_eq!(id_of(None), None);
    }

    #[test]
    fn requested_fields_before_7_2() {
        let query = "EventID:1 AND winlog.event_data.User:bob AND _exists_:source";
        assert_eq!(requested_fields(query, Version(7, 2, 0)), None);
        assert_eq!(
            requested_fields(query, Version(7, 1, 0)).unwrap(),
            [
                "timestamp",
                "source",
                "message",
                "EventID",
                "winlog.event_data.User"
            ]
        );
        assert_eq!(
            requested_fields(query, Version(6, 3, 0)).unwrap(),
            ["timestamp", "source", "message", "EventID"]
        );
    }

    #[test]
    fn rows_leave_out_what_graylog_left_out() {
        let (columns, rows) = rows_of(
            r#"{"schema": [{"field": "timestamp", "type": "date"}, {"field": "source"},
                           {"field": "user"}],
                "datarows": [["2026-01-01T00:00:00Z", "host-1", "-"],
                             ["2026-01-02T00:00:00Z", "host-2", "bob"], "not a row"]}"#,
        );
        assert_eq!(columns.len(), 3);
        assert_eq!(columns[0].1.as_deref(), Some("date"));
        assert_eq!(rows.len(), 2);
        assert!(!rows[0].contains("user"));
        assert!(rows[1].contains(r#""user":"bob""#));
    }

    /// A block whose own tags already hold `opentide` and another rule's
    /// `opentide.<uuid>` does not lend the definition that rule's UUID: the
    /// fallback reads this rule's (#2655).
    #[test]
    fn a_block_tag_naming_another_rule_is_not_read_as_this_one() {
        let this = "0000000a-0000-4000-8003-00000000000b";
        let other = "11111111-1111-4111-8111-111111111111";
        let block = ["opentide".to_owned(), format!("opentide.{other}")];
        let tags = opentide_compile::graylog::tags_kernel(this, &block, &["extra".to_owned()]);
        let mut definition = opentide_compile::json::Object::new();
        definition.insert(
            "tags".into(),
            Json::Array(tags.into_iter().map(Json::Str).collect()),
        );
        assert_eq!(
            rule_uuid(&definition, "definition-id").as_deref(),
            Some(this)
        );
    }

    /// The first tag is read as any UUID spelling
    /// and returned canonical (lower case, hyphenated), as a rule's UUID is
    /// recorded; one that is no UUID names nothing.
    #[test]
    fn the_rule_uuid_from_a_tag_is_canonical() {
        let with_tags = |tags: &[&str]| {
            let mut definition = opentide_compile::json::Object::new();
            definition.insert(
                "tags".into(),
                Json::Array(
                    tags.iter()
                        .map(|tag| Json::Str((*tag).to_owned()))
                        .collect(),
                ),
            );
            definition
        };
        let canonical = "0000000a-0000-4000-8003-00000000000b";
        for written in [
            canonical,
            "0000000A-0000-4000-8003-00000000000B",
            "{0000000a-0000-4000-8003-00000000000b}",
            " 0000000a-0000-4000-8003-00000000000b",
            "uuid:0000000a00004000800300000000000b",
        ] {
            let tag = format!("opentide.{written}");
            assert_eq!(
                rule_uuid(&with_tags(&[&tag, "opentide"]), "other").as_deref(),
                Some(canonical),
                "{tag}"
            );
        }
        assert_eq!(
            rule_uuid(&with_tags(&["opentide.é-not-a-uuid", "opentide"]), "other"),
            None
        );
        // Before 7.2 the body has no tags: the description's last line is it.
        let mut described = with_tags(&[]);
        described.insert(
            "description".into(),
            Json::Str(format!("Text.\n\nopentide: {canonical}")),
        );
        assert_eq!(rule_uuid(&described, "other").as_deref(), Some(canonical));
        described.insert(
            "description".into(),
            Json::Str(format!("opentide: {canonical}\n\nText.")),
        );
        assert_eq!(rule_uuid(&described, "other"), None);
    }

    #[test]
    fn an_unconfirmed_create_names_the_title_and_the_tag() {
        let definition = {
            let mut definition = opentide_compile::json::Object::new();
            definition.insert(
                "tags".into(),
                Json::Array(vec![Json::Str("opentide.u".to_owned())]),
            );
            definition
        };
        let compiled = CompiledDefinition {
            uuid: "u".to_owned(),
            title: "A rule".to_owned(),
            version: Version(7, 2, 0),
            definition,
            warnings: Vec::new(),
            unresolved: Vec::new(),
        };
        let failure = create_unconfirmed(&compiled, "connection reset");
        assert_eq!(failure.code, "graylog_create_unconfirmed");
        assert!(
            failure
                .reason
                .contains("the create of \"A rule\" got no answer")
                && failure.reason.contains("carries the tag opentide.u:")
                && failure
                    .reason
                    .contains("the next deploy finds it by that marker and adopts it"),
            "{}",
            failure.reason
        );
        assert_eq!(failure.detail.as_deref(), Some("connection reset"));
    }

    /// A definition's marker, by version (graylog-1.0 "Pull-request staging",
    /// the match): exact, whole, and the description's last line.
    #[test]
    fn a_listed_definition_is_marked_by_the_tag_from_7_2_and_the_line_always() {
        const U: &str = "abcdef01-0000-4000-8003-00000000005a";
        let listed = |tags: &[&str], description: &str| Listed {
            id: "a".to_owned(),
            tags: tags.iter().map(|tag| (*tag).to_owned()).collect(),
            description: description.to_owned(),
        };
        let tag = format!("opentide.{U}");
        let line = format!("Text.\n\nopentide: {U}");
        let tagged = listed(&[&tag], "");
        let lined = listed(&[], &line);
        for (what, definition, v72, v71) in [
            ("tag", &tagged, true, false),
            ("line", &lined, true, true),
            ("both", &listed(&[&tag], &line), true, true),
            (
                "padded tag",
                &listed(&[&format!(" {tag}\t")], ""),
                true,
                false,
            ),
            ("neither", &listed(&["opentide"], "opentide"), false, false),
            (
                "upper tag",
                &listed(&[&tag.to_uppercase()], ""),
                false,
                false,
            ),
            (
                "tag substring",
                &listed(&[&format!("x{tag}")], ""),
                false,
                false,
            ),
            (
                "tag longer",
                &listed(&[&format!("{tag}0")], ""),
                false,
                false,
            ),
            (
                "line not last",
                &listed(&[], &format!("opentide: {U}\nx")),
                false,
                false,
            ),
            (
                "line longer",
                &listed(&[], &format!("opentide: {U}0")),
                false,
                false,
            ),
            (
                "line upper",
                &listed(&[], &format!("opentide: {}", U.to_uppercase())),
                false,
                false,
            ),
        ] {
            assert_eq!(definition.marked(U, Version(7, 2, 0)), v72, "{what} on 7.2");
            assert_eq!(definition.marked(U, Version(7, 3, 0)), v72, "{what} on 7.3");
            assert_eq!(
                definition.marked(U, Version(7, 1, 99)),
                v71,
                "{what} on 7.1"
            );
            assert_eq!(definition.marked(U, Version(6, 3, 0)), v71, "{what} on 6.3");
        }
        assert!(!tagged.marked("", Version(7, 2, 0)));
        assert!(!listed(&["opentide."], "").marked("", Version(7, 2, 0)));
    }

    /// The page's total is `pagination.total`: 6.3.5's `0` at the top is not
    /// the total, and an answer with only that one has none.
    #[test]
    fn the_total_is_the_paginations() {
        let body = |text: &str| serde_json::from_str::<Json>(text).unwrap();
        assert_eq!(total_of(&body(r#"{"pagination": {"total": 9}}"#)), Some(9));
        assert_eq!(
            total_of(&body(r#"{"total": 0, "pagination": {"total": 106}}"#)),
            Some(106)
        );
        assert_eq!(total_of(&body(r#"{"total": 7}"#)), None);
        assert_eq!(total_of(&body(r#"{"total": 7, "pagination": {}}"#)), None);
        assert_eq!(total_of(&body(r#"{"pagination": {"total": "7"}}"#)), None);
        assert_eq!(total_of(&body(r#"{"pagination": {"count": 7}}"#)), None);
    }

    fn json_of(text: &str) -> Json {
        serde_json::from_str::<Json>(text).unwrap()
    }

    /// `(errors, warnings)` of a validate answer, as the client reads it.
    fn verdict_of(text: &str) -> (Vec<String>, Vec<(&'static str, String)>) {
        let verdict = Verdict::from_json(&json_of(text));
        (
            verdict.errors,
            verdict
                .warnings
                .into_iter()
                .map(|warning| (warning.event, warning.detail))
                .collect(),
        )
    }

    /// The columns' `(name, type)` and the rows of a messages answer, as
    /// the client reads them (a row as its compact JSON).
    fn rows_of(text: &str) -> (Vec<(String, Option<String>)>, Vec<String>) {
        let Rows { columns, rows, .. } = Rows::from_json(&json_of(text)).unwrap();
        (
            columns
                .into_iter()
                .map(|column| (column.name, column.kind))
                .collect(),
            rows.into_iter()
                .map(|row| Json::Object(row).to_compact())
                .collect(),
        )
    }

    /// The id a create's answer names, as the client reads it.
    fn id_of(text: Option<&str>) -> Option<String> {
        text.map(json_of)
            .and_then(|payload| Created::from_json(&payload).id)
    }

    /// A verdict reads `status` as text in upper case and each explanation as
    /// its title or type and its message; one that is no object is its text.
    #[test]
    fn a_verdict_reads_odd_answers_as_it_always_did() {
        let warn = |code: &'static str, text: &str| (code, text.to_owned());
        // Not an object, or no usable members: no findings.
        for body in ["[]", "null", "7", r#""ERROR""#, "{}", r#"{"status":null}"#] {
            assert_eq!(verdict_of(body), (vec![], vec![]), "{body}");
        }
        // Status is any value's text, upper-cased; an empty one is OK.
        assert_eq!(
            verdict_of(r#"{"status":"error"}"#).0,
            ["Graylog reports the query as ERROR"]
        );
        assert_eq!(verdict_of(r#"{"status":""}"#), (vec![], vec![]));
        assert_eq!(
            verdict_of(r#"{"status":5,"explanations":[{}]}"#).1,
            [warn(QUERY_WARNING, "no detail given")]
        );
        assert_eq!(
            verdict_of(r#"{"status":["ERROR"],"explanations":[{"error_title":"t"}]}"#).1,
            [warn(QUERY_WARNING, "t")]
        );
        // Explanations that are not a list are none; a list's odd members
        // are their text.
        assert_eq!(
            verdict_of(r#"{"status":"ERROR","explanations":{"error_title":"t"}}"#).0,
            ["Graylog reports the query as ERROR"]
        );
        let (errors, warnings) = verdict_of(
            r#"{"status":"ERROR","explanations":["plain",7,null,[1,"a"],{"error_type":"UNKNOWN_FIELD"},
                {"error_title":" Title ","error_type":"X","error_message":"m"},
                {"error_type":"X","error_message":" "},{"error_title":"","error_type":"Y"},
                {"error_title":3,"error_message":true}]}"#,
        );
        assert_eq!(
            errors,
            [
                "plain",
                "7",
                "null",
                r#"[1,"a"]"#,
                "Title: m",
                "X",
                "Y",
                "3: true"
            ]
        );
        assert_eq!(warnings, [warn("graylog_unknown_field", "UNKNOWN_FIELD")]);
        // Line and column are named only when both are whole numbers.
        let line = |members: &str| {
            verdict_of(&format!(
                r#"{{"status":"ERROR","explanations":[{{"error_title":"t",{members}}}]}}"#
            ))
            .0
            .remove(0)
        };
        assert_eq!(
            line(r#""begin_line":1,"begin_column":2"#),
            "t (line 1, column 2)"
        );
        assert_eq!(
            line(r#""begin_line":-1,"begin_column":0"#),
            "t (line -1, column 0)"
        );
        for odd in [
            r#""begin_line":1"#,
            r#""begin_column":2"#,
            r#""begin_line":1.0,"begin_column":2"#,
            r#""begin_line":"1","begin_column":2"#,
            r#""begin_line":null,"begin_column":2"#,
            r#""begin_line":18446744073709551615,"begin_column":2"#,
        ] {
            assert_eq!(line(odd), "t", "{odd}");
        }
        // Another status makes each explanation a warning, by its type.
        let (errors, warnings) = verdict_of(
            r#"{"status":"INFO","explanations":[{"error_type":"INVALID_VALUE_TYPE","error_message":"v"},{"error_type":5}]}"#,
        );
        assert!(errors.is_empty());
        assert_eq!(
            warnings,
            [
                warn("graylog_value_type", "INVALID_VALUE_TYPE: v"),
                warn(QUERY_WARNING, "5")
            ]
        );
    }

    /// A create names its definition by the first 24 hex digits it can read:
    /// trimmed, lower-cased, and only as a string.
    #[test]
    fn a_create_reads_odd_answers_as_it_always_did() {
        let id = "65f1c0de2a3b4c5d6e7f8091";
        assert_eq!(
            id_of(Some(&format!(r#"{{"id":"{id}"}}"#))).as_deref(),
            Some(id)
        );
        assert_eq!(
            id_of(Some(&format!(r#"{{"id":"\t{}\n"}}"#, id.to_uppercase()))).as_deref(),
            Some(id)
        );
        for body in [
            "[]",
            "null",
            "7",
            r#""65f1c0de2a3b4c5d6e7f8091""#,
            "{}",
            r#"{"id":null}"#,
            r#"{"id":65}"#,
            r#"{"id":["65f1c0de2a3b4c5d6e7f8091"]}"#,
            r#"{"id":"65f1c0de2a3b4c5d6e7f80910"}"#,
            r#"{"id":"65f1c0de2a3b4c5d6e7f809"}"#,
            r#"{"id":"65f1c0de2a3b4c5d6e7f809g"}"#,
            r#"{"id":"65f1c0de-2a3b-4c5d-6e7f"}"#,
            r#"{"id":""}"#,
            r#"{"ID":"65f1c0de2a3b4c5d6e7f8091"}"#,
        ] {
            assert_eq!(id_of(Some(body)), None, "{body}");
        }
        assert_eq!(id_of(None), None);
        // The last of a repeated key.
        assert_eq!(
            id_of(Some(&format!(r#"{{"id":"x","id":"{id}"}}"#))).as_deref(),
            Some(id)
        );
    }

    /// Rows are read by the schema's `field` (else `name`) and `type`, a
    /// value left out (`-`, `null`) is not in its row, and what is not a
    /// schema entry or a row is skipped.
    #[test]
    fn rows_read_odd_answers_as_they_always_did() {
        // No `datarows` list is no search answer, never 0 rows.
        for body in ["[]", "null", "7", "{}", r#"{"schema":5,"datarows":5}"#] {
            assert_eq!(Rows::from_json(&json_of(body)), None, "{body}");
        }
        assert_eq!(rows_of(r#"{"datarows":[]}"#), (vec![], vec![]));
        // Rows without a schema are empty rows.
        assert_eq!(
            rows_of(r#"{"datarows":[["a"],[],"x",7,null,{"a":1}]}"#),
            (vec![], vec!["{}".to_owned(), "{}".to_owned()])
        );
        let (columns, rows) = rows_of(
            r#"{"schema":[{"field":"a","type":"string"},"skip",{"name":"b","type":5},
                {"field":"","name":"c"},{"field":7},{"field":null,"name":"d"},{"type":"x"},[],null,
                {"field":["z",1],"type":null}],
               "datarows":[["1",2,3.50,"4","-","6",null,"8"],"x",[null],["-"],[]]}"#,
        );
        assert_eq!(
            columns,
            [
                ("a".to_owned(), Some("string".to_owned())),
                ("b".to_owned(), None),
                ("c".to_owned(), None),
                ("7".to_owned(), None),
                ("d".to_owned(), None),
                (String::new(), Some("x".to_owned())),
                (r#"["z",1]"#.to_owned(), None),
            ]
        );
        assert_eq!(
            rows,
            [
                r#"{"a":"1","b":2,"c":3.5,"7":"4","":"6"}"#.to_owned(),
                "{}".to_owned(),
                "{}".to_owned(),
                "{}".to_owned()
            ]
        );
        // The last of a repeated column name wins, in its first place.
        assert_eq!(
            rows_of(
                r#"{"schema":[{"field":"a"},{"field":"b"},{"field":"a"}],"datarows":[[1,2,3]]}"#
            )
            .1,
            [r#"{"a":3,"b":2}"#]
        );
    }

    /// A definition as `PUT` sends it (`update_body`), and as Graylog answers a
    /// `GET` of it after saving it scheduled: the same members, and the ones
    /// Graylog writes itself.
    const SENT: &str = r#"{
        "_scope": "DEFAULT", "id": "65f1c0de2a3b4c5d6e7f8091", "title": "T",
        "description": "d", "priority": 3, "alert": true,
        "tags": ["opentide", "a"], "tactics_techniques": ["T1059", "TA0002"],
        "config": {"type": "aggregation-v1", "query": "q", "streams": ["s1", "s2"],
                   "series": [{"id": "count-", "type": "count"}],
                   "search_within_ms": 900000, "execute_every_ms": 300000,
                   "use_cron_scheduling": false},
        "field_spec": {"state": {"data_type": "string", "providers": []}},
        "notification_settings": {"grace_period_ms": 0, "backlog_size": 0},
        "notifications": [{"notification_id": "n1"}]
    }"#;

    fn held_with(change: impl FnOnce(&mut serde_json::Value)) -> Json {
        let mut held: serde_json::Value = serde_json::from_str(SENT).unwrap();
        held["state"] = "ENABLED".into();
        held["storage"] = serde_json::json!([]);
        held["updated_at"] = "2026-12-13T10:00:00.000Z".into();
        held["scheduler"] = serde_json::json!({"is_scheduled": true});
        held["matched_at"] = serde_json::Value::Null;
        held["_entity_source"] = serde_json::json!({"x": 1});
        change(&mut held);
        serde_json::from_value(held).unwrap()
    }

    fn unchanged_with(change: impl FnOnce(&mut serde_json::Value), enabled: bool) -> bool {
        unchanged(&held_with(change), &json_of(SENT), enabled)
    }

    #[test]
    fn a_definition_held_as_sent_is_unchanged_whatever_graylog_wrote_itself() {
        assert!(unchanged_with(|_| {}, true));
        // Every member Graylog writes itself is ignored, with any value.
        assert!(unchanged_with(
            |held| {
                held["updated_at"] = "2030-01-01T00:00:00.000Z".into();
                held["storage"] = serde_json::json!([{"x": 1}]);
                held["scheduler"] = serde_json::json!({"is_scheduled": false});
                held["matched_at"] = "2026-01-01T00:00:00.000Z".into();
                held["_entity_source"] = serde_json::json!({"y": 2});
            },
            true
        ));
        assert!(!unchanged(
            &json_of(r#"{"title": "T"}"#),
            &json_of(r#"{"title": "T"}"#),
            true
        ));
    }

    #[test]
    fn the_scheduling_is_the_tenants_state() {
        assert!(!unchanged_with(
            |held| held["state"] = "DISABLED".into(),
            true
        ));
        assert!(unchanged_with(
            |held| held["state"] = "DISABLED".into(),
            false
        ));
        assert!(!unchanged_with(|_| {}, false));
        // No state, or a word that is none of the two: not known to be as wanted.
        assert!(!unchanged_with(
            |held| held["state"] = "PAUSED".into(),
            true
        ));
        assert!(!unchanged_with(
            |held| held["state"] = serde_json::Value::Null,
            false
        ));
        let mut bare = held_with(|_| {});
        bare.as_object_mut().unwrap().shift_remove("state");
        assert!(!unchanged(&bare, &json_of(SENT), true));
        assert!(!unchanged(&bare, &json_of(SENT), false));
    }

    #[test]
    fn a_state_in_the_expected_body_is_not_read() {
        let mut expected = json_of(SENT);
        expected
            .as_object_mut()
            .unwrap()
            .insert("state".into(), "DISABLED".into());
        // The tenant's state must match `enabled`, whatever the body says.
        assert!(unchanged(&held_with(|_| {}), &expected, true));
        assert!(!unchanged(&held_with(|_| {}), &expected, false));
        expected
            .as_object_mut()
            .unwrap()
            .insert("state".into(), "ENABLED".into());
        assert!(unchanged(
            &held_with(|held| held["state"] = "DISABLED".into()),
            &expected,
            false
        ));
    }

    #[test]
    fn each_member_sent_that_differs_is_a_difference() {
        type Change = fn(&mut serde_json::Value);
        let cases: &[(&str, Change)] = &[
            ("title", |held: &mut serde_json::Value| {
                held["title"] = "U".into();
            }),
            ("description", |held| held["description"] = "e".into()),
            ("priority", |held| held["priority"] = 2.into()),
            ("alert", |held| held["alert"] = false.into()),
            ("_scope", |held| held["_scope"] = "ILLUSTRATE".into()),
            ("id", |held| held["id"] = "65f1c0de2a3b4c5d6e7f0000".into()),
            ("query", |held| held["config"]["query"] = "r".into()),
            ("type", |held| held["config"]["type"] = "other".into()),
            ("streams", |held| {
                held["config"]["streams"] = serde_json::json!(["s2", "s3"]);
            }),
            ("series", |held| {
                held["config"]["series"][0]["type"] = "avg".into();
            }),
            ("window", |held| {
                held["config"]["search_within_ms"] = 1.into();
            }),
            ("every", |held| {
                held["config"]["execute_every_ms"] = 1.into();
            }),
            ("cron", |held| {
                held["config"]["use_cron_scheduling"] = true.into();
            }),
            ("field_spec", |held| {
                held["field_spec"]["state"]["data_type"] = "number".into();
            }),
            ("grace", |held| {
                held["notification_settings"]["grace_period_ms"] = 1.into();
            }),
            ("backlog", |held| {
                held["notification_settings"]["backlog_size"] = 1.into();
            }),
            ("notifications", |held| {
                held["notifications"][0]["notification_id"] = "n2".into();
            }),
            ("tags", |held| {
                held["tags"] = serde_json::json!(["opentide"]);
            }),
            ("techniques", |held| {
                held["tactics_techniques"] = serde_json::json!(["T1059"]);
            }),
        ];
        for (name, change) in cases {
            assert!(!unchanged_with(change, true), "{name}");
        }
    }

    #[test]
    fn a_member_sent_that_the_tenant_lacks_is_a_difference_unless_it_is_empty() {
        for member in ["title", "priority", "alert", "tags", "config"] {
            let mut held = held_with(|_| {});
            held.as_object_mut().unwrap().shift_remove(member);
            assert!(!unchanged(&held, &json_of(SENT), true), "{member}");
        }
        let sent = json_of(
            r#"{"title": "T", "remediation_steps": "", "tags": [], "x": {}, "y": null, "z": 0}"#,
        );
        let held = json_of(r#"{"title": "T", "state": "ENABLED", "z": 0}"#);
        assert!(unchanged(&held, &sent, true));
        for member in [r#""z": 1"#, r#""z": false"#, r#""x": 0"#] {
            let held = json_of(&format!(
                r#"{{"title": "T", "state": "ENABLED", {member}}}"#
            ));
            assert!(!unchanged(&held, &sent, true), "{member}");
        }
        // A sent member the tenant does not hold is a difference when it has a value.
        let sent = json_of(r#"{"title": "T", "summary": "s"}"#);
        assert!(!unchanged(
            &json_of(r#"{"title": "T", "state": "ENABLED"}"#),
            &sent,
            true
        ));
        let sent = json_of(r#"{"title": "T", "flag": false}"#);
        assert!(!unchanged(
            &json_of(r#"{"title": "T", "state": "ENABLED"}"#),
            &sent,
            true
        ));
        let sent = json_of(r#"{"title": "T", "n": 0}"#);
        assert!(!unchanged(
            &json_of(r#"{"title": "T", "state": "ENABLED"}"#),
            &sent,
            true
        ));
    }

    #[test]
    fn a_member_the_tenant_holds_that_the_body_no_longer_sends_is_a_difference() {
        // A PUT replaces the definition: the held value would be dropped.
        let sent = json_of(r#"{"title": "T"}"#);
        for extra in [
            r#""event_summary_template": "s""#,
            r#""remediation_steps": "r""#,
            r#""tags": ["x"]"#,
            r#""config": {"query": "q"}"#,
            r#""alert": true"#,
            r#""priority": 0"#,
        ] {
            let held = json_of(&format!(r#"{{"title": "T", "state": "ENABLED", {extra}}}"#));
            assert!(!unchanged(&held, &sent, true), "{extra}");
        }
        // Empty ones are what Graylog answers for a member left out.
        let held = json_of(
            r#"{"title": "T", "state": "ENABLED", "remediation_steps": null, "tags": [],
                "config": {}, "description": ""}"#,
        );
        assert!(unchanged(&held, &sent, true));
    }

    #[test]
    fn the_names_under_field_spec_are_the_rules_own() {
        // `state` and `id` are Graylog's at the top, not an event field's name.
        let sent = json_of(r#"{"field_spec": {"a": {}}}"#);
        let held = json_of(
            r#"{"state": "ENABLED", "field_spec": {"a": {}, "state": {"data_type": "string"}}}"#,
        );
        assert!(!unchanged(&held, &sent, true));
        let held = json_of(r#"{"state": "ENABLED", "config": {"id": "x", "updated_at": "t"}}"#);
        assert!(!unchanged(&held, &json_of(r#"{"config": {}}"#), true));
    }

    #[test]
    fn numbers_are_the_same_by_value() {
        assert!(unchanged_with(
            |held| {
                held["priority"] = serde_json::json!(3.0);
                held["config"]["search_within_ms"] = serde_json::json!(900_000.0);
            },
            true
        ));
        assert!(!unchanged_with(
            |held| held["priority"] = serde_json::json!(3.5),
            true
        ));
        assert!(!unchanged_with(|held| held["priority"] = "3".into(), true));
        let sent = json_of(r#"{"x": 5.0}"#);
        assert!(unchanged(
            &json_of(r#"{"state": "ENABLED", "x": 5}"#),
            &sent,
            true
        ));
        assert!(!unchanged(
            &json_of(r#"{"state": "ENABLED", "x": 6}"#),
            &sent,
            true
        ));
        assert!(!unchanged(
            &json_of(r#"{"state": "ENABLED", "x": 5.1}"#),
            &sent,
            true
        ));
    }

    #[test]
    fn a_count_series_graylog_answers_with_a_null_field_is_unchanged() {
        assert!(unchanged_with(
            |held| held["config"]["series"][0]["field"] = serde_json::Value::Null,
            true
        ));
        assert!(!unchanged_with(
            |held| held["config"]["series"][0]["field"] = "f".into(),
            true
        ));
    }

    #[test]
    fn tags_and_techniques_are_sets_and_every_other_list_is_in_order() {
        assert!(unchanged_with(
            |held| {
                held["tags"] = serde_json::json!(["a", "opentide"]);
                held["tactics_techniques"] = serde_json::json!(["TA0002", "T1059"]);
            },
            true
        ));
        assert!(!unchanged_with(
            |held| held["tags"] = serde_json::json!(["opentide", "a", "b"]),
            true
        ));
        assert!(!unchanged_with(
            |held| held["tags"] = serde_json::json!(["opentide", "b"]),
            true
        ));
        assert!(!unchanged_with(
            |held| held["tags"] = "opentide".into(),
            true
        ));
        // Streams and categories are sets too (Graylog answers them sorted); a
        // longer or shorter list, or another item, differs.
        assert!(unchanged_with(
            |held| held["config"]["streams"] = serde_json::json!(["s2", "s1"]),
            true
        ));
        assert!(!unchanged_with(
            |held| held["config"]["streams"] = serde_json::json!(["s1"]),
            true
        ));
        assert!(!unchanged_with(
            |held| held["config"]["streams"] = serde_json::json!(["s1", "s2", "s3"]),
            true
        ));
        assert!(!unchanged_with(
            |held| held["config"]["streams"] = serde_json::json!(["s1", "s3"]),
            true
        ));
        // A set named under `config` is no set.
        let sent = json_of(r#"{"config": {"tags": ["a", "b"]}}"#);
        let held = json_of(r#"{"state": "ENABLED", "config": {"tags": ["b", "a"]}}"#);
        assert!(!unchanged(&held, &sent, true));
    }

    /// A definition sent with streams and categories in the order the block
    /// lists them, which Graylog answers sorted (#4017).
    #[test]
    fn streams_and_categories_in_another_order_are_in_sync() {
        let sent = json_of(
            r#"{"title": "T", "config": {"streams": ["s2", "s1"],
                "stream_categories": ["windows", "linux"]}}"#,
        );
        let held = json_of(
            r#"{"state": "ENABLED", "title": "T", "config": {"streams": ["s1", "s2"],
                "stream_categories": ["linux", "windows"]}}"#,
        );
        assert!(unchanged(&held, &sent, true));
        assert!(explain(&held, &sent, true).is_empty());
        for (member, other) in [
            ("streams", r#"["s1", "s3"]"#),
            ("stream_categories", r#"["linux"]"#),
        ] {
            let mut changed = held.clone();
            changed
                .get_mut("config")
                .unwrap()
                .as_object_mut()
                .unwrap()
                .put(member.to_owned(), json_of(other));
            assert!(!unchanged(&changed, &sent, true), "{member}");
            let found = explain(&changed, &sent, true);
            assert_eq!(found.len(), 1, "{member}");
            assert_eq!(found[0].path, format!("config.{member}"));
        }
    }

    /// Graylog writes `whole_number: false` on an `avg` series and `strategy:
    /// COUNT` on a `percentage` one (#4016); no other function adds a member.
    #[test]
    fn what_graylog_writes_on_a_series_is_no_difference_but_only_there() {
        let sent = json_of(
            r#"{"title": "T", "config": {"series": [
                {"id": "count-", "type": "count"},
                {"id": "avg-b", "type": "avg", "field": "b"},
                {"id": "percentage-u", "type": "percentage", "field": "u"},
                {"id": "sum-b", "type": "sum", "field": "b"},
                {"id": "percentile-b-95", "type": "percentile", "field": "b", "percentile": 95.0}]}}"#,
        );
        let held_of = |change: &dyn Fn(&mut serde_json::Value)| {
            let mut held: serde_json::Value = serde_json::from_str(
                r#"{"state": "ENABLED", "title": "T", "config": {"series": [
                    {"id": "count-", "type": "count", "field": null},
                    {"id": "avg-b", "type": "avg", "field": "b", "whole_number": false},
                    {"id": "percentage-u", "type": "percentage", "field": "u", "strategy": "COUNT"},
                    {"id": "sum-b", "type": "sum", "field": "b"},
                    {"id": "percentile-b-95", "type": "percentile", "field": "b",
                     "percentile": 95.0}]}}"#,
            )
            .unwrap();
            change(&mut held);
            serde_json::from_value::<Json>(held).unwrap()
        };
        let held = held_of(&|_| {});
        assert!(unchanged(&held, &sent, true));
        assert!(explain(&held, &sent, true).is_empty());
        for (what, at, member, value, path) in [
            (
                "a whole avg",
                1,
                "whole_number",
                serde_json::json!(true),
                "whole_number",
            ),
            (
                "a summed percentage",
                2,
                "strategy",
                serde_json::json!("SUM"),
                "strategy",
            ),
            (
                "a whole sum",
                3,
                "whole_number",
                serde_json::json!(false),
                "whole_number",
            ),
            (
                "a strategy on a sum",
                3,
                "strategy",
                serde_json::json!("COUNT"),
                "strategy",
            ),
            (
                "a strategy on an avg",
                1,
                "strategy",
                serde_json::json!("COUNT"),
                "strategy",
            ),
            (
                "a whole number on a percentage",
                2,
                "whole_number",
                serde_json::json!(false),
                "whole_number",
            ),
        ] {
            let changed = held_of(&|held| held["config"]["series"][at][member] = value.clone());
            assert!(!unchanged(&changed, &sent, true), "{what}");
            let found = explain(&changed, &sent, true);
            assert_eq!(found.len(), 1, "{what}: {found:?}");
            assert_eq!(
                found[0].path,
                format!("config.series[{at}].{path}"),
                "{what}"
            );
        }
        // What the deploy sends is compared as a value, whatever Graylog's default is.
        let sent_whole = json_of(
            r#"{"title": "T", "config": {"series": [
                {"id": "avg-b", "type": "avg", "field": "b", "whole_number": true}]}}"#,
        );
        let held_default = json_of(
            r#"{"state": "ENABLED", "title": "T", "config": {"series": [
                {"id": "avg-b", "type": "avg", "field": "b", "whole_number": false}]}}"#,
        );
        assert!(!unchanged(&held_default, &sent_whole, true));
        assert_eq!(explain(&held_default, &sent_whole, true).len(), 1);
    }

    #[test]
    fn what_is_not_an_object_is_not_unchanged() {
        assert!(!unchanged(&json_of("[]"), &json_of("{}"), true));
        assert!(!unchanged(
            &json_of(r#"{"state": "ENABLED"}"#),
            &json_of("[]"),
            true
        ));
        assert!(!unchanged(&json_of("null"), &json_of("{}"), true));
        assert!(unchanged(
            &json_of(r#"{"state": "ENABLED"}"#),
            &json_of("{}"),
            true
        ));
    }
    #[test]
    fn the_expected_definition_is_the_update_body_without_its_address() {
        let flat = json_of(r#"{"title": "T", "id": "x", "share_request": null}"#);
        let wrapped = json_of(r#"{"entity": {"title": "T"}, "share_request": null}"#);
        let bare = json_of(r#"{"title": "T"}"#);
        assert_eq!(expected_definition(&flat), Some(bare.clone()));
        assert_eq!(expected_definition(&wrapped), Some(bare));
        // An `entity` that is no object is a member of a flat body.
        assert_eq!(
            expected_definition(&json_of(r#"{"entity": 1, "share_request": null}"#)),
            Some(json_of(r#"{"entity": 1}"#))
        );
        for body in ["null", "[]", r#""text""#, "3"] {
            assert_eq!(expected_definition(&json_of(body)), None, "{body}");
        }
    }

    #[test]
    fn a_read_is_a_definition_only_with_a_state_graylog_keeps() {
        for state in ["ENABLED", "DISABLED"] {
            let read = json_of(&format!(r#"{{"id": "x", "state": "{state}"}}"#));
            assert_eq!(held_definition(&read), Some(read));
        }
        for read in [
            "{}",
            r#"{"state": "enabled"}"#,
            r#"{"state": "PAUSED"}"#,
            r#"{"state": null}"#,
            r#"{"state": 1}"#,
            "[]",
            r#""ENABLED""#,
            "null",
        ] {
            assert_eq!(held_definition(&json_of(read)), None, "{read}");
        }
    }

    /// A definition is missing on Graylog's own `404` for its id, in either
    /// case; never on another status with those words, another message that
    /// quotes the id (a route's), or another id.
    #[test]
    fn a_definition_is_missing_on_graylogs_own_404_for_it() {
        const ID: &str = "65f1c0de2a3b4c5d6e7f8091";
        let words = "Event definition <65F1C0DE2A3B4C5D6E7F8091> doesn't exist";
        let gone = api("GET", 404, words);
        assert!(gone.definition_missing(ID));
        assert!(!gone.definition_missing("65f1c0de2a3b4c5d6e7f8092"));
        assert!(!gone.definition_missing("65f1c0de2a3b4c5d6e7f809"));
        assert!(!gone.definition_missing(""));
        for status in [400, 403, 500] {
            assert!(
                !api("GET", status, words).definition_missing(ID),
                "{status}"
            );
        }
        for message in [
            "HTTP 404 Not Found",
            "no route GET /api/events/definitions/65f1c0de2a3b4c5d6e7f8091",
            "Event definition <65f1c0de2a3b4c5d6e7f8091> doesn't exist (proxy)",
            "HTTP 404 with a body that is not JSON (\"Event definition \
             <65f1c0de2a3b4c5d6e7f8091> doesn't exist\")",
        ] {
            assert!(
                !api("GET", 404, message).definition_missing(ID),
                "{message}"
            );
        }
    }

    fn request(body: &str, disabled: bool) -> crate::connector::AuditRequest {
        crate::connector::AuditRequest {
            uuid: None,
            rule_id: "65f1c0de2a3b4c5d6e7f8091".into(),
            expect: crate::connector::Expect::Present,
            disabled,
            body: json_of(body),
            compiled: None,
        }
    }

    /// The verdict is `unchanged` on the definition the body carries, wrapped
    /// or not, and the differences are non-empty exactly when it rejects.
    #[test]
    fn the_drift_verdict_is_unchanged_and_the_explanation_follows_it() {
        use crate::connector::AuditState;
        let body = format!(r#"{{"entity": {SENT}, "share_request": null}}"#);
        // (held state, member changed by hand, the rule should be enabled, verdict)
        for (held_state, change, enabled, state) in [
            ("ENABLED", None, true, AuditState::InSync),
            ("DISABLED", None, false, AuditState::InSync),
            ("DISABLED", None, true, AuditState::Drifted),
            ("ENABLED", None, false, AuditState::Drifted),
            ("ENABLED", Some(("priority", 1)), true, AuditState::Drifted),
        ] {
            let held = held_with(|held| {
                held["state"] = held_state.into();
                if let Some((member, value)) = change {
                    held[member] = value.into();
                }
            });
            let audit = audit_held(&request(&body, !enabled), Some(&held));
            let writes = !unchanged(&held, &json_of(SENT), enabled);
            assert_eq!(audit.state, state);
            assert_eq!(!audit.differences.is_empty(), writes);
            assert_eq!(audit.state == AuditState::InSync, !writes);
        }
    }

    #[test]
    fn a_disabled_rule_is_in_sync_absent_and_missing_when_it_should_be_enabled() {
        use crate::connector::{AuditState, Expect};
        let body = format!(r#"{{"entity": {SENT}, "share_request": null}}"#);
        assert_eq!(
            audit_held(&request(&body, true), None).state,
            AuditState::InSync
        );
        assert_eq!(
            audit_held(&request(&body, false), None).state,
            AuditState::Missing
        );
        let mut gone = request(&body, true);
        gone.expect = Expect::Absent;
        assert_eq!(audit_held(&gone, None).state, AuditState::InSync);
        assert_eq!(
            audit_held(&gone, Some(&held_with(|_| {}))).state,
            AuditState::Lingering
        );
    }

    /// A body that is no definition is never read as in sync.
    #[test]
    fn a_body_that_is_no_definition_is_drifted_never_in_sync() {
        let audit = audit_held(&request("null", false), Some(&held_with(|_| {})));
        assert_eq!(audit.state, crate::connector::AuditState::Drifted);
    }
    /// A `false` is a value, as `unchanged` takes it: the explanation lists
    /// what the check rejects, at the top level and below.
    #[test]
    fn a_false_member_the_check_rejects_is_a_difference() {
        use crate::connector::AuditState;
        let body = format!(r#"{{"entity": {SENT}, "share_request": null}}"#);
        for (name, change) in [
            (
                "held-only, top",
                (|h: &mut serde_json::Value| h["muted"] = false.into()) as fn(&mut _),
            ),
            ("held-only, nested", |h| h["config"]["muted"] = false.into()),
            ("sent false, held lacks it", |h| {
                h["config"]
                    .as_object_mut()
                    .unwrap()
                    .remove("use_cron_scheduling");
            }),
        ] {
            let held = held_with(change);
            let audit = audit_held(&request(&body, false), Some(&held));
            assert_eq!(audit.state, AuditState::Drifted, "{name}");
            assert_eq!(
                audit.differences.len(),
                1,
                "{name}: {:?}",
                audit.differences
            );
        }
    }

    /// A definition recorded under another id than the one sent to is added
    /// to the kept listing; one recorded under the id sent to is there
    /// already, and is not listed twice.
    #[tokio::test]
    async fn the_kept_listing_takes_a_definition_recorded_under_a_new_id_once() {
        let compiled = CompiledDefinition {
            uuid: "u1".into(),
            title: "t".into(),
            version: Version(7, 2, 0),
            definition: Object::from_iter([("description".into(), "new".into())]),
            warnings: Vec::new(),
            unresolved: Vec::new(),
        };
        let listed = |id: &str, description: &str| Listed {
            id: id.into(),
            tags: Vec::new(),
            description: description.into(),
        };
        let kept_after = async |target: &str, state: &IdChange| {
            let listings = Listings::default();
            let read = async || {
                let kept = listings.get("lab", || async {
                    Ok::<_, std::convert::Infallible>(vec![listed("d1", "held")])
                });
                Vec::clone(&*kept.await.unwrap())
            };
            assert_eq!(read().await, [listed("d1", "held")]);
            noted(&listings, "lab", target, (state, false), &compiled);
            read().await
        };
        assert_eq!(
            kept_after("d1", &IdChange::Record("d1".into())).await,
            [listed("d1", "held")]
        );
        assert_eq!(
            kept_after("d1", &IdChange::Record("d2".into())).await,
            [listed("d2", "new")]
        );
    }
}
