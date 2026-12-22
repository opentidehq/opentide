//! HarfangLab EDR (UC-4.2, #832): the Sigma rules and YARA files a deploy
//! sends, and the telemetry searches `opentide query` runs.
//!
//! Every request carries the `Token` header. A Sigma rule is put by the
//! rule's UUID and created with `POST` when the tenant answers 404, and so
//! is a YARA file, whose created body carries the UUID as its `id`; a delete
//! goes to the endpoint of the rule's kind, by the same UUID ([`Client`]).
//! Each rule's kind picks its endpoint: every tenant takes Sigma rules and
//! YARA files (platform-harfanglab 1.6). A query reads one telemetry source filtered by
//! `field=value` words ([`parse_telemetry_query`]). HarfangLab has no live
//! validation (`supported: false`) and no query language for a rule:
//! `opentide query` runs a telemetry search, never a rule's query (no
//! `--rule`).
//!
//! The rule bodies are `opentide-compile`'s (`harfanglab::compile`), as
//! bytes. HarfangLab keeps no deployment state: a rule is known by its UUID.
//!
//! [`unchanged`] says whether the rule a tenant holds (a `GET` at [`rule_path`]) is the one a deploy
//! would write: the function a drift check calls. The deploy itself reads nothing.
//!
//! The drift read-back is [`HarfangLab`]'s `Auditor`: one `GET` at [`rule_path`], whose verdict is
//! [`unchanged`] and whose explanation is the kind's [`drift`] profile. [`expectation`] is the one conversion, from
//! the dry run's body to the kind and the compiled rule `unchanged` takes.

pub mod compare;

use compare::Compared;

use opentide_compile::Json;
use opentide_compile::json::Object;
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, DeployOutcome, DeployRequest, Deployer, Operation, Platform, Prober, QueryOutcome,
    QueryRequest, QueryRunner, Row, TenantContext, TimeWindow, columns_of, flatten, probe_verdict,
};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::reply::{Lenient, Member, lenient};
use crate::retry::RetryPolicy;

/// The platform's identifier.
pub const PLATFORM: &str = "harfanglab";

/// The Sigma rules endpoint, after the tenant's URL.
const SIGMA: &str = "/api/data/threat_intelligence/SigmaRule/";
/// The YARA files endpoint.
const YARA: &str = "/api/data/threat_intelligence/YaraFile/";

/// Telemetry sources a query may name, and the API path that serves each
/// (`TELEMETRY_SOURCES`).
pub const TELEMETRY_SOURCES: [(&str, &str); 8] = [
    ("processes", "/api/data/telemetry/Processes/"),
    ("binary", "/api/data/telemetry/Binary/"),
    ("network", "/api/data/telemetry/Network/"),
    ("eventlog", "/api/data/telemetry/FullEventLog/"),
    ("dns", "/api/data/telemetry/DNSResolution/"),
    (
        "windows_authentications",
        "/api/data/telemetry/authentication/AuthenticationWindows/",
    ),
    (
        "linux_authentications",
        "/api/data/telemetry/authentication/AuthenticationLinux/",
    ),
    (
        "macos_authentications",
        "/api/data/telemetry/authentication/AuthenticationMacos/",
    ),
];

/// Filters the runner sets itself from the window and the limit.
const RESERVED: [&str; 5] = [
    "limit",
    "offset",
    "@event_create_date__gte",
    "@event_create_date__lte",
    "ordering",
];

/// How a HarfangLab tenant is reached when nothing else says: 120 s and
/// the connectors' retries.
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// The kind of a rule, which its block names: it picks the endpoint.
pub use opentide_compile::harfanglab::Kind;

/// The code of a deploy request whose body is not `{"kind": .., "rule": ..}`.
pub const REQUEST_INVALID: &str = "harfanglab_request_invalid";

/// The path, after the tenant's URL, of the rule *rule_id* (its UUID) of *kind*: the one address a
/// create's `PUT`, a delete and a read of it use, so that a caller that reads the rule back (a drift
/// check) asks for the object a deploy wrote. Pure: nothing is sent.
///
/// # Errors
///
/// *rule_id* is empty, `.` or `..`, which no path segment can carry.
pub fn rule_path(kind: Kind, rule_id: &str) -> Result<String, opentide_compile::path::NotASegment> {
    Ok(format!(
        "{}{}/",
        if kind == Kind::Sigma { SIGMA } else { YARA },
        opentide_compile::path::seg(rule_id)?
    ))
}

/// A member a body writes, compared as it is.
const fn exact(key: &'static str) -> Compared {
    Compared {
        key,
        final_newlines: false,
        kept: false,
    }
}

/// An override a body sends only when the rule sets it: left out, the tenant
/// keeps whatever it holds (#4208).
const fn kept(key: &'static str) -> Compared {
    Compared {
        key,
        final_newlines: false,
        kept: true,
    }
}

/// What a Sigma rule's body writes and the tenant keeps on the rule, each compared by
/// [`unchanged`]: a `content` without the newlines that end it, which the tenant strips (#4208,
/// HarfangLab 6.3.25). Every other member the tenant answers (`id`, dates, counters) is its own
/// and never compared; `overwrite` is the write's flag, which no read returns.
pub const SIGMA_PROFILE: [Compared; 10] = [
    exact("name"),
    Compared {
        key: "content",
        final_newlines: true,
        kept: false,
    },
    exact("source_id"),
    exact("enabled"),
    exact("global_state"),
    exact("hl_status"),
    exact("block_on_agent"),
    exact("quarantine_on_agent"),
    kept("rule_confidence_override"),
    kept("rule_level_override"),
];

/// What a YARA file's body writes and the tenant keeps on the file: a Sigma rule's members but
/// `enabled`, which the tenant does not let a YARA file change and the body does not send (#4209);
/// `block_on_agent` and `quarantine_on_agent`, which the body sends. The file's `id` is the
/// address the read was made at, not a member compared.
pub const YARA_PROFILE: [Compared; 9] = [
    exact("name"),
    Compared {
        key: "content",
        final_newlines: true,
        kept: false,
    },
    exact("source_id"),
    exact("global_state"),
    exact("hl_status"),
    exact("block_on_agent"),
    exact("quarantine_on_agent"),
    kept("rule_confidence_override"),
    kept("rule_level_override"),
];

/// The members [`unchanged`] compares for a rule of *kind*.
pub const fn profile(kind: Kind) -> &'static [Compared] {
    match kind {
        Kind::Sigma => &SIGMA_PROFILE,
        Kind::Yara => &YARA_PROFILE,
    }
}

/// Whether the rule the tenant holds (*held*, the answer of the `GET` at [`rule_path`]) is the one
/// a deploy would write (*expected*, the compiled body of a Sigma rule or a YARA file of *kind*,
/// never the request's `{"kind", "rule"}` envelope), so that a drift check says the rule is in
/// sync. Pure: nothing is sent.
///
/// Both are objects, and every member of the kind's [`profile`] agrees: the same `null`
/// (a member missing is `null`), boolean, whole number or text, a `content` without its final
/// newlines. Any other value, and a member answered in another form (`"true"` for `true`), is a
/// difference; a member outside the profile (the tenant's own, `id`, `overwrite`, a YARA file's
/// `enabled`) never is. Proved for every profile ([`compare`]).
pub fn unchanged(kind: Kind, held: &Json, expected: &Json) -> bool {
    compare::unchanged(profile(kind), held, expected)
}

/// The keys of a profile, as [`crate::drift::Profile::owned`] lists them.
const SIGMA_KEYS: [&str; 10] = [
    "name",
    "content",
    "source_id",
    "enabled",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
    "rule_confidence_override",
    "rule_level_override",
];

/// The keys of [`YARA_PROFILE`].
const YARA_KEYS: [&str; 9] = [
    "name",
    "content",
    "source_id",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
    "rule_confidence_override",
    "rule_level_override",
];

/// What HarfangLab does to a Sigma rule between the write and the read, as [`crate::drift::diff`]
/// lists it (`opentide drift`'s explanation of [`unchanged`], which alone decides): only the
/// members of [`SIGMA_PROFILE`] are compared, the tenant's own (`id`, dates, counters) never; a
/// member the body leaves out that the tenant holds is a difference; a `null` is a member left
/// out; `content` is compared without its final newlines. No member is a secret, a duration or a
/// set.
pub const SIGMA_DRIFT: crate::drift::Profile = drift_profile(&SIGMA_KEYS, &SIGMA_REQUIRED);

/// [`SIGMA_DRIFT`] for a YARA file: the members of [`YARA_PROFILE`], `enabled` not among them.
pub const YARA_DRIFT: crate::drift::Profile = drift_profile(&YARA_KEYS, &YARA_REQUIRED);

/// A sent member the tenant does not answer is a difference even when its value is empty
/// (`false`), as [`unchanged`] has it; `source_id` alone may be sent `null`.
const SIGMA_REQUIRED: [&str; 9] = [
    "name",
    "content",
    "enabled",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
    "rule_confidence_override",
    "rule_level_override",
];

/// [`SIGMA_REQUIRED`] for a YARA file.
const YARA_REQUIRED: [&str; 8] = [
    "name",
    "content",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
    "rule_confidence_override",
    "rule_level_override",
];

/// The drift profile of a kind that compares *owned* and requires *required*.
const fn drift_profile(
    owned: &'static [&'static str],
    required: &'static [&'static str],
) -> crate::drift::Profile {
    crate::drift::Profile {
        owned: Some(owned),
        server: &[],
        report_added: false,
        default: crate::drift::no_default,
        omitted: crate::drift::no_default,
        required,
        null_is_absent: true,
        empties_equal: false,
        // A held `false` that no body sends is a value: `unchanged` rejects any member of the
        // profile the body leaves out that the tenant holds, `false` included.
        false_is_empty: false,
        durations: &[],
        seconds: crate::drift::no_seconds,
        sets: &[],
        trim_end: false,
        final_newlines: &["content"],
        kept: &["rule_confidence_override", "rule_level_override"],
        secrets: &[],
    }
}

/// The drift profile of a rule of *kind*.
pub const fn drift(kind: Kind) -> &'static crate::drift::Profile {
    match kind {
        Kind::Sigma => &SIGMA_DRIFT,
        Kind::Yara => &YARA_DRIFT,
    }
}

/// The kind and the compiled rule a drift expectation holds, or `None` for a body that names no
/// kind: what `opentide deploy --dry-run` shows for a tenant (`[{"method", "url", "body"}]`, one
/// write, the kind read from the endpoint of its `url`, a delete's `body` `null`), or a deploy
/// request's body (`{"kind", "rule"}`). The rule is what [`unchanged`] takes as *expected*.
/// Pure: nothing is sent.
pub fn expectation(body: &Json) -> Option<(Kind, Json)> {
    if let Some(kind) = body
        .get("kind")
        .and_then(Json::as_str)
        .and_then(Kind::parse)
    {
        return Some((kind, body.get("rule").cloned().unwrap_or(Json::Null)));
    }
    let [write] = body.as_array()?.as_slice() else {
        return None;
    };
    let url = write.get("url")?.as_str()?;
    let kind = if url.contains(SIGMA) {
        Kind::Sigma
    } else if url.contains(YARA) {
        Kind::Yara
    } else {
        return None;
    };
    Some((kind, write.get("body").cloned().unwrap_or(Json::Null)))
}

/// The rule a tenant's `200` answer holds, or `None` when the answer is not a rule the auditor can
/// read: not JSON, not an object, or with no `name` and `content` text (a list page, an error
/// document). Such an answer is `unreadable`, never a rule that differs.
fn held_rule(answer: &Answer) -> Option<Json> {
    let held = answer.json()?;
    let text = |member: &str| held.get(member).and_then(Json::as_str).is_some();
    (text("name") && text("content")).then_some(held)
}

/// Whether a `404` answers for the rule: the JSON document `{"detail": "..."}` of a REST framework
/// that found no such object. Any other `404` (a page, an empty answer) is the route's, which
/// every rule of the tenant would read alike.
fn is_rule_not_found(answer: &Answer) -> bool {
    answer
        .json()
        .is_some_and(|body| body.get("detail").and_then(Json::as_str).is_some())
}

fn refused(
    cx: TenantContext<'_>,
    status: Option<u16>,
    message: String,
    detail: Option<String>,
) -> ConnectorError {
    ConnectorError::Refused {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message,
        detail,
        status,
    }
}

fn setup(cx: TenantContext<'_>, message: String) -> ConnectorError {
    ConnectorError::Setup {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message,
    }
}

/// The console's `url` and `api_token`, resolved: what a deploy's open and a
/// connectivity probe both start with.
fn resolve(cx: TenantContext<'_>) -> Result<(), ConnectorError> {
    Client::new(cx).base()?;
    cx.tenant.secret("api_token").map(|_| ())
}

/// One tenant's client.
#[derive(Debug, Clone, Copy)]
pub struct Client<'a> {
    cx: TenantContext<'a>,
}

impl<'a> Client<'a> {
    /// The tenant's client; its `url` and `api_token` are read when sent.
    pub fn new(cx: TenantContext<'a>) -> Self {
        Self { cx }
    }

    fn base(&self) -> Result<String, ConnectorError> {
        Ok(self
            .cx
            .tenant
            .secret("url")?
            .expose()
            .trim_end_matches('/')
            .to_owned())
    }

    /// A request with the service's headers.
    fn request(
        &self,
        method: crate::transport::Method,
        url: &str,
    ) -> Result<crate::transport::RequestBuilder, ConnectorError> {
        let token = self.cx.tenant.secret("api_token")?;
        Ok(self
            .cx
            .http
            .request(method, url)
            .secret_header("Authorization", format!("Token {}", token.expose()))
            .header("Content-Type", "application/json"))
    }

    async fn send(
        &self,
        builder: crate::transport::RequestBuilder,
    ) -> Result<Answer, ConnectorError> {
        let request = builder
            .build()
            .map_err(|error| setup(self.cx, error.describe()))?;
        Answer::fetch(self.cx.http, request, self.cx.cancel).await
    }

    /// An answer that is not the one expected: a 401
    /// refuses the token, so the tenant ([`ConnectorError::Authentication`],
    /// #1701); a 403 is the token's permissions, any other the rule's
    /// refusal.
    fn http_error(&self, answer: &Answer, failed: &str) -> ConnectorError {
        let tenant = &self.cx.tenant.label.tenant;
        let message = match answer.status {
            401 => {
                return ConnectorError::Authentication {
                    platform: PLATFORM.to_owned(),
                    tenant: tenant.clone(),
                    message: format!(
                        "HarfangLab tenant {tenant} refused the API token (HTTP 401): check the \
                         api_token"
                    ),
                    detail: Some(answer.text()).filter(|text| !text.trim().is_empty()),
                    status: Some(answer.status),
                };
            }
            403 => format!(
                "HarfangLab tenant {tenant} forbids it (HTTP 403): check the API token's permissions"
            ),
            status => format!("{failed} on HarfangLab tenant {tenant} (HTTP {status})"),
        };
        refused(self.cx, Some(answer.status), message, Some(answer.text()))
    }

    /// The URL of the rule *rule_id* of *kind* ([`rule_path`]).
    fn rule_url(&self, kind: Kind, rule_id: &str) -> Result<String, ConnectorError> {
        let path = rule_path(kind, rule_id).map_err(|error| ConnectorError::Refused {
            platform: self.cx.tenant.label.platform.clone(),
            tenant: self.cx.tenant.label.tenant.clone(),
            message: error.to_string(),
            detail: None,
            // Never sent: the tenant answered nothing.
            status: None,
        })?;
        Ok(format!("{}{path}", self.base()?))
    }

    fn endpoint(&self, kind: Kind) -> Result<String, ConnectorError> {
        Ok(format!(
            "{}{}",
            self.base()?,
            if kind == Kind::Sigma { SIGMA } else { YARA }
        ))
    }

    /// Puts the Sigma rule *rule_id* (the rule's UUID) from its compiled
    /// *body*, and creates it with `POST` when the tenant answers 404.
    pub async fn put_sigma_rule(&self, rule_id: &str, body: &[u8]) -> Result<(), ConnectorError> {
        self.put_rule(Kind::Sigma, rule_id, body).await
    }

    /// Puts the YARA file *rule_id* (the rule's UUID, also the `id` of *body*)
    /// from its compiled *body*, and creates it with `POST` when the tenant
    /// answers 404: the file is then held under the id a delete addresses.
    pub async fn put_yara_rule(&self, rule_id: &str, body: &[u8]) -> Result<(), ConnectorError> {
        self.put_rule(Kind::Yara, rule_id, body).await
    }

    /// Puts the rule *rule_id* of *kind* at its own address, and creates it
    /// with `POST` to the kind's endpoint when the tenant answers 404.
    async fn put_rule(&self, kind: Kind, rule_id: &str, body: &[u8]) -> Result<(), ConnectorError> {
        let endpoint = self.endpoint(kind)?;
        let put = self
            .send(
                self.request(
                    crate::transport::Method::PUT,
                    &self.rule_url(kind, rule_id)?,
                )?
                .body(body.to_vec()),
            )
            .await?;
        if put.status == 200 {
            return Ok(());
        }
        let answer = if put.status == 404 {
            let posted = self
                .send(
                    self.request(crate::transport::Method::POST, &endpoint)?
                        .body(body.to_vec()),
                )
                .await?;
            if matches!(posted.status, 200 | 201) {
                return Ok(());
            }
            posted
        } else {
            put
        };
        Err(self.http_error(
            &answer,
            if kind == Kind::Sigma {
                "Could not create or update the Sigma rule"
            } else {
                "Could not create or update the YARA file"
            },
        ))
    }

    /// Reads the rule *rule_id* of *kind* at its own address ([`rule_path`]): the one request a
    /// drift check makes, whose answer the caller reads.
    pub async fn read_rule(&self, kind: Kind, rule_id: &str) -> Result<Answer, ConnectorError> {
        let url = self.rule_url(kind, rule_id)?;
        self.send(self.request(crate::transport::Method::GET, &url)?)
            .await
    }

    /// Deletes the rule *rule_id* of *kind*: `true` for a 200 or 204 (it was
    /// deleted), `false` for the vendor's own 404 (the tenant does not hold it).
    pub async fn delete_rule(&self, kind: Kind, rule_id: &str) -> Result<bool, ConnectorError> {
        let url = self.rule_url(kind, rule_id)?;
        let answer = self
            .send(self.request(crate::transport::Method::DELETE, &url)?)
            .await?;
        if matches!(answer.status, 200 | 204) {
            return Ok(true);
        }
        // Only the vendor's own "no such rule" is already gone; any other 404
        // (a page, an empty answer) is the route's.
        if answer.status == 404 && is_rule_not_found(&answer) {
            return Ok(false);
        }
        Err(self.http_error(&answer, &format!("Could not delete rule {rule_id}")))
    }

    /// One read of the Sigma rules, a page of one (`opentide doctor --live`):
    /// the token's credentials are what the tenant checks, nothing is written.
    pub async fn probe(&self) -> Result<(), ConnectorError> {
        let url = format!("{}?limit=1", self.endpoint(Kind::Sigma)?);
        let answer = self
            .send(self.request(crate::transport::Method::GET, &url)?)
            .await?;
        probe_verdict(
            PLATFORM,
            &self.cx.tenant.label.tenant,
            "reading the Sigma rules",
            answer.status,
        )
    }

    /// A telemetry search: the source's filters, the window, newest first, one row past
    /// the limit.
    pub async fn telemetry(
        &self,
        source: &str,
        filters: &[(String, String)],
        request: &QueryRequest,
    ) -> Result<QueryOutcome, ConnectorError> {
        let path = TELEMETRY_SOURCES
            .iter()
            .find(|(name, _)| *name == source)
            .map_or("", |(_, path)| path);
        let gte = TimeWindow::utc_z(request.window.start);
        let lte = TimeWindow::utc_z(request.window.end);
        let limit = request.limit.saturating_add(1).to_string();
        let mut params: Vec<(&str, &str)> = filters
            .iter()
            .filter(|(field, _)| !RESERVED.contains(&field.as_str()))
            .map(|(field, value)| (field.as_str(), value.as_str()))
            .collect();
        params.extend([
            ("@event_create_date__gte", gte.as_str()),
            ("@event_create_date__lte", lte.as_str()),
            ("ordering", "-@event_create_date"),
            ("limit", limit.as_str()),
            ("offset", "0"),
        ]);
        let url = format!(
            "{}{path}?{}",
            self.base()?,
            url::form_urlencoded::Serializer::new(String::new())
                .extend_pairs(params)
                .finish()
        );
        let answer = self
            .send(
                self.request(crate::transport::Method::GET, &url)?
                    .timeout(request.timeout),
            )
            .await?;
        let tenant = &self.cx.tenant.label.tenant;
        if answer.status != 200 {
            let detail = answer
                .not_json_detail()
                .or_else(|| Some(answer.text_head(500)).filter(|text| !text.is_empty()));
            return Err(refused(
                self.cx,
                Some(answer.status),
                format!(
                    "HarfangLab refused the telemetry search on {tenant} (HTTP {})",
                    answer.status
                ),
                detail,
            ));
        }
        let Some((rows, count)) = search_of(&answer) else {
            return Err(refused(
                self.cx,
                // The answer was a `200`: it is the client's finding that it
                // is not the search's JSON.
                None,
                format!("HarfangLab did not answer the telemetry search on {tenant} with JSON"),
                answer.not_json_detail(),
            ));
        };
        let truncated =
            rows.len() > request.limit || count.is_some_and(|count| count > request.limit);
        let kept: Vec<Row> = rows.into_iter().take(request.limit).collect();
        Ok(QueryOutcome {
            columns: columns_of(&kept),
            rows: kept,
            truncated,
            language: Some("telemetry".to_owned()),
            ..QueryOutcome::default()
        })
    }
}

/// What a telemetry search answers.
#[derive(Default, Deserialize)]
struct Search {
    /// The events found, the objects among them.
    #[serde(default, deserialize_with = "lenient")]
    results: Vec<Lenient<Option<Object>>>,
    /// How many there are in all.
    #[serde(default)]
    count: Member,
}

/// What a telemetry search answers: its `results` (the objects among them,
/// flattened into rows) and the `count` of everything it found when it is a
/// non-negative integer; `None` when the answer is not JSON.
fn search_of(answer: &Answer) -> Option<(Vec<Row>, Option<usize>)> {
    let search: Search = answer.read()?;
    let rows = search
        .results
        .iter()
        .filter_map(|result| result.0.as_ref())
        .map(flatten)
        .collect();
    let count = match search.count.get() {
        Some(Json::Int(count)) => usize::try_from(*count).ok(),
        _ => None,
    };
    Some((rows, count))
}

/// Why a telemetry query is refused: its text is the refusal a query run
/// reports.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TelemetryQueryError {
    /// The text holds every private-use character, so none can stand in for
    /// a backslash.
    #[error("cannot read the telemetry query: it holds every private-use character")]
    Unreadable,
    /// A quotation is not closed.
    #[error("cannot read the telemetry query: No closing quotation")]
    UnclosedQuotation,
    /// The query is empty or starts with a word that is no telemetry source.
    #[error("a HarfangLab query starts with a telemetry source")]
    NoSource,
    /// A word after the source that is not `field=value`.
    #[error("'{0}' is not a field=value filter")]
    NotAFilter(String),
    /// A field the command's own options set.
    #[error("{0} is set from --since, --from, --to and --limit")]
    Reserved(String),
}

/// `(source, filters)` of `SOURCE field=value ...` (`parse_telemetry_query`).
///
/// The words are split as a shell splits them (the `shlex` crate): quotes
/// group, and a backslash is part of the word, as in a Windows path, not an
/// escape. A word that starts with `#` starts a comment.
///
/// # Errors
///
/// [`TelemetryQueryError`]: why the text is no source with filters.
pub fn parse_telemetry_query(
    text: &str,
) -> Result<(String, Vec<(String, String)>), TelemetryQueryError> {
    // shlex reads a backslash as an escape; a private-use character the
    // text does not hold stands in for each one while it splits.
    let stand_in = ('\u{E000}'..='\u{F8FF}')
        .find(|candidate| !text.contains(*candidate))
        .ok_or(TelemetryQueryError::Unreadable)?;
    let words = shlex::split(&text.replace('\\', &stand_in.to_string()))
        .ok_or(TelemetryQueryError::UnclosedQuotation)?;
    let words: Vec<String> = words
        .into_iter()
        .map(|word| word.replace(stand_in, "\\"))
        .collect();
    let Some((first, rest)) = words.split_first() else {
        return Err(TelemetryQueryError::NoSource);
    };
    let source = first.to_lowercase();
    if !TELEMETRY_SOURCES.iter().any(|(name, _)| *name == source) {
        return Err(TelemetryQueryError::NoSource);
    }
    let mut filters: Vec<(String, String)> = Vec::new();
    for word in rest {
        let Some((field, value)) = word.split_once('=').filter(|(field, _)| !field.is_empty())
        else {
            return Err(TelemetryQueryError::NotAFilter(word.clone()));
        };
        if RESERVED.contains(&field) {
            return Err(TelemetryQueryError::Reserved(field.to_owned()));
        }
        // A field named twice keeps its place and takes the last value.
        match filters.iter_mut().find(|(known, _)| known == field) {
            Some(entry) => value.clone_into(&mut entry.1),
            None => filters.push((field.to_owned(), value.to_owned())),
        }
    }
    Ok((source, filters))
}

/// The sources a query may name, as a refusal's detail lists them.
pub fn sources_detail() -> String {
    let names: Vec<&str> = TELEMETRY_SOURCES.iter().map(|(name, _)| *name).collect();
    format!("one of: {}; then field=value filters", names.join(", "))
}

/// The platform: a deployer of Sigma rules and YARA files, each to the
/// endpoint of its own kind, and the telemetry runner. No live validator.
#[derive(Debug, Default)]
pub struct HarfangLab;

impl Prober for HarfangLab {
    /// Resolves the console's `url` and `api_token` as a deploy does, then
    /// reads one Sigma rule (`GET <url>/api/data/threat_intelligence/SigmaRule/?limit=1`).
    /// HarfangLab has no sign-in of its own: the token is the credential.
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move {
            resolve(cx)?;
            Client::new(cx).probe().await
        })
    }
}

impl Deployer for HarfangLab {
    /// The console's `url` and `api_token`: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { resolve(cx) })
    }

    /// Puts a Sigma rule or a YARA file by its UUID (creating it on a 404), by
    /// the kind *request*'s body names; a delete removes it from that kind's
    /// endpoint. *request*'s `rule_id` is the rule's UUID, its body
    /// `{"kind": "Sigma" | "YARA", "rule": <the compiled rule>}`
    /// (`opentide_compile::harfanglab::request_body`; a delete's names the
    /// kind alone). Nothing is kept in deployment state.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            let client = Client::new(cx);
            let (kind, rule) = read_request(request)?;
            // A delete of a rule the tenant does not hold deleted nothing:
            // the sender skips it ([`RULE_GONE`]), it is not a delete.
            let mut gone = false;
            match (request.operation, kind) {
                (Operation::Delete, kind) => {
                    gone = !client.delete_rule(kind, &request.rule_id).await?;
                }
                (_, Kind::Sigma) => client.put_sigma_rule(&request.rule_id, &rule).await?,
                (_, Kind::Yara) => client.put_yara_rule(&request.rule_id, &rule).await?,
            }
            Ok(DeployOutcome {
                id_change: None,
                sysdig: None,
                events: if gone {
                    vec![crate::connector::DeployEvent::new(
                        crate::connector::RULE_GONE,
                    )]
                } else {
                    Vec::new()
                },
                remote_id: None,
                operation: request.operation,
                warnings: Vec::new(),
            })
        })
    }
}

/// The kind a request's body names and the rule it carries, byte for byte
/// as compiled: `{"kind": "Sigma" | "YARA", "rule": {...}}`, a delete's
/// without `rule`. Any other body fails the rule ([`REQUEST_INVALID`]).
fn read_request(request: &DeployRequest) -> Result<(Kind, Vec<u8>), crate::connector::DeployError> {
    let invalid = |reason: &str| {
        crate::connector::DeployError::rule(crate::connector::DeployFailure::new(
            REQUEST_INVALID,
            format!(
                "A HarfangLab deploy request's body is {{\"kind\": \"Sigma\" or \"YARA\", \"rule\": \
                 <the compiled rule>}}: {reason}"
            ),
        ))
    };
    if request.body.is_empty() {
        return Err(invalid(
            "it is empty; a HarfangLab delete names its kind too: {\"kind\": \"Sigma\" or \"YARA\"}",
        ));
    }
    let fields: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
        serde_json::from_slice(&request.body).map_err(|_| invalid("not JSON"))?;
    let kind = match fields.get("kind") {
        None => return Err(invalid("no kind")),
        Some(kind) => serde_json::from_str::<String>(kind.get())
            .ok()
            .and_then(|kind| Kind::parse(&kind))
            .ok_or_else(|| invalid("kind is not \"Sigma\" or \"YARA\""))?,
    };
    let rule = match fields.get("rule").map(|rule| rule.get()) {
        Some(rule) if rule != "null" => rule.as_bytes().to_vec(),
        _ if request.operation == Operation::Delete => Vec::new(),
        _ => return Err(invalid("no rule")),
    };
    Ok((kind, rule))
}

impl QueryRunner for HarfangLab {
    /// A telemetry search; a query that names no source, or a filter that is
    /// not `field=value`, is refused before any request.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move {
            let (source, filters) = parse_telemetry_query(&request.text).map_err(|error| {
                let detail = (error == TelemetryQueryError::NoSource).then(sources_detail);
                // Refused before any request: no answer.
                refused(cx, None, error.to_string(), detail)
            })?;
            cx.tenant.secret("url")?;
            cx.tenant.secret("api_token")?;
            Client::new(cx).telemetry(&source, &filters, request).await
        })
    }
}

impl Platform for HarfangLab {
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

    fn auditor(&self) -> Option<&dyn crate::connector::Auditor> {
        Some(self)
    }
}

impl crate::connector::Auditor for HarfangLab {
    /// `GET` of the rule at its kind's endpoint by its uuid ([`rule_path`]), and the verdict of
    /// [`unchanged`]. A `404` that names the rule (`is_rule_not_found`) is a missing rule; any
    /// other is the route's. A `200` that is no rule (`held_rule`) is unreadable.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        Box::pin(async move {
            use crate::connector::{AuditError, AuditFailure, Expect};
            let unreadable = AuditError::new(AuditFailure::Unreadable);
            let (kind, rule) = expectation(&request.body).ok_or(unreadable)?;
            if request.expect == Expect::Present && rule.as_object().is_none() {
                return Err(unreadable);
            }
            let answer = Client::new(cx).read_rule(kind, &request.rule_id).await?;
            let held = match answer.status {
                200 => Some(held_rule(&answer).ok_or(unreadable)?),
                404 if is_rule_not_found(&answer) => None,
                404 => return Err(AuditError::with_status(AuditFailure::Route, 404)),
                status => return Err(AuditError::answered(status)),
            };
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has none): [`unchanged`]
/// decides, the kind's [`drift`] profile explains. A body that names no rule is a difference (uncertain is changed).
pub fn audit_held(
    request: &crate::connector::AuditRequest,
    held: Option<&Json>,
) -> crate::connector::Audit {
    let expected = |held: &Json| {
        expectation(&request.body)
            .map(|(kind, rule)| (kind, crate::drift::resolve_placeholders(&rule, held)))
    };
    crate::connector::Audit::of(
        request.expect,
        held,
        |held| expected(held).is_none_or(|(kind, rule)| !unchanged(kind, held, &rule)),
        |held| {
            expected(held).map_or_else(Vec::new, |(kind, rule)| {
                crate::drift::diff(&rule, held, drift(kind))
            })
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A rule's address is one function of its kind and uuid, the same for the put, the delete and
    /// a read-back (#3574): the uuid is one encoded segment under its kind's endpoint.
    #[test]
    fn a_rule_is_addressed_by_its_uuid_under_its_kinds_endpoint() {
        let uuid = "00000000-0000-4000-8005-000000000603";
        assert_eq!(
            rule_path(Kind::Yara, uuid).unwrap(),
            "/api/data/threat_intelligence/YaraFile/00000000-0000-4000-8005-000000000603/"
        );
        assert_eq!(
            rule_path(Kind::Sigma, uuid).unwrap(),
            "/api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8005-000000000603/"
        );
        assert_eq!(
            rule_path(Kind::Yara, "a/b?c#d").unwrap(),
            "/api/data/threat_intelligence/YaraFile/a%2Fb%3Fc%23d/"
        );
        for refused in ["", ".", ".."] {
            assert!(rule_path(Kind::Yara, refused).is_err(), "{refused:?}");
        }
    }

    /// A search answer's rows and count: the objects of `results`, flattened,
    /// and a `count` that is a non-negative integer; nothing for the rest.
    #[test]
    fn a_search_answer_reads_its_results_and_its_count() {
        let search = |body: &str| {
            let mut answer = crate::answer::answer_to_bearer(body);
            answer.status = 200;
            search_of(&answer).map(|(rows, count)| {
                (
                    rows.into_iter()
                        .map(|row| Json::Object(row).to_compact())
                        .collect::<Vec<_>>(),
                    count,
                )
            })
        };
        assert_eq!(
            search(r#"{"count":5,"results":[{"a":{"b":1},"c":[2]},"x",null,{"d":3}]}"#),
            Some((
                vec![r#"{"a.b":1,"c":[2]}"#.to_owned(), r#"{"d":3}"#.to_owned()],
                Some(5)
            ))
        );
        for count in ["-1", "1.5", "null", r#""5""#, "true", "[1]", "{}"] {
            assert_eq!(
                search(&format!(r#"{{"count":{count},"results":[]}}"#)),
                Some((Vec::new(), None)),
                "{count}"
            );
        }
        for body in [
            r#"{"results":"x"}"#,
            r#"{"results":{"a":1}}"#,
            r#"{"results":null}"#,
            "{}",
            "[1]",
            "null",
        ] {
            assert_eq!(search(body), Some((Vec::new(), None)), "{body}");
        }
        assert_eq!(search("<html>"), None);
    }

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap()
    }

    /// The Sigma rule a deploy sends, and the rule as the tenant answers a read of it: the same
    /// members, and those the tenant writes itself.
    const SENT: &str = r#"{"name":"R","content":"title: R\n","source_id":"src-1","enabled":true,
        "global_state":"block","hl_status":"testing","block_on_agent":true,
        "quarantine_on_agent":false,"rule_confidence_override":"strong",
        "rule_level_override":"high","overwrite":true}"#;
    const HELD: &str = r#"{"id":"u-1","name":"R","content":"title: R\n","source_id":"src-1",
        "enabled":true,"global_state":"block","hl_status":"testing","block_on_agent":true,
        "quarantine_on_agent":false,"rule_confidence_override":"strong",
        "rule_level_override":"high","creation_date":"2026-12-01T00:00:00Z",
        "last_update":"2026-12-02T00:00:00Z","hits":4,"rule_level":"high"}"#;

    /// `SENT` with `key` set to `value` (`None` removes it).
    fn sent_with(key: &str, value: Option<Json>) -> Json {
        let Json::Object(mut sent) = json(SENT) else {
            unreachable!()
        };
        match value {
            Some(value) => sent.insert(key.to_owned(), value),
            None => sent.shift_remove(key),
        };
        Json::Object(sent)
    }

    fn held_with(key: &str, value: Option<Json>) -> Json {
        let Json::Object(mut held) = json(HELD) else {
            unreachable!()
        };
        match value {
            Some(value) => held.insert(key.to_owned(), value),
            None => held.shift_remove(key),
        };
        Json::Object(held)
    }

    /// A Sigma rule's verdict.
    fn sigma(held: &Json, expected: &Json) -> bool {
        unchanged(Kind::Sigma, held, expected)
    }

    /// The rule the tenant holds as the body has it is unchanged, whatever the tenant adds: its
    /// ids, dates and counters, and `overwrite`, which the write sends and no read returns.
    #[test]
    fn a_rule_held_as_sent_is_sigma() {
        assert!(sigma(&json(HELD), &json(SENT)));
        assert!(sigma(&json(SENT), &json(SENT)));
        // A YARA file's `id` is the address the read was made at.
        assert!(sigma(&json(HELD), &sent_with("id", Some("another".into()))));
        assert!(sigma(&json(HELD), &sent_with("overwrite", None)));
    }

    /// Each member sent that the tenant holds otherwise is a difference.
    #[test]
    fn each_member_sent_that_differs_is_a_change() {
        for (key, value) in [
            ("name", "R2"),
            ("content", "title: R\n "),
            ("source_id", "src-2"),
            ("global_state", "alert"),
            ("hl_status", "stable"),
            ("rule_confidence_override", "weak"),
            ("rule_level_override", "low"),
        ] {
            assert!(
                !sigma(&json(HELD), &sent_with(key, Some(value.into()))),
                "{key}"
            );
        }
        for key in ["enabled", "block_on_agent", "quarantine_on_agent"] {
            let flipped = !matches!(json(SENT).get(key), Some(Json::Bool(true)));
            assert!(
                !sigma(&json(HELD), &sent_with(key, Some(Json::Bool(flipped)))),
                "{key}"
            );
            // The member is held as another kind of value.
            assert!(
                !sigma(&held_with(key, Some("true".into())), &json(SENT)),
                "{key}"
            );
        }
    }

    /// A member sent that the tenant does not answer is a difference, unless it is `null`.
    #[test]
    fn a_member_the_tenant_lacks_is_a_change_unless_sent_null() {
        for key in [
            "name",
            "content",
            "source_id",
            "enabled",
            "global_state",
            "hl_status",
            "block_on_agent",
            "quarantine_on_agent",
            "rule_confidence_override",
            "rule_level_override",
        ] {
            assert!(!sigma(&held_with(key, None), &json(SENT)), "{key}");
        }
        // A `source_id` sent `null` (a tenant that sets none) must be held missing or `null`.
        let sent = sent_with("source_id", Some(Json::Null));
        assert!(sigma(&held_with("source_id", None), &sent));
        assert!(sigma(&held_with("source_id", Some(Json::Null)), &sent));
        assert!(!sigma(&json(HELD), &sent));
        assert!(!crate::drift::diff(&sent, &json(HELD), drift(Kind::Sigma)).is_empty());
    }

    /// An override the body leaves out or sends `null` (one the author did not set) is not the
    /// deploy's to set, so whatever the tenant holds there (a stale override) is never a
    /// difference (#4208); sent, it is compared.
    #[test]
    fn an_override_the_body_leaves_out_is_never_a_difference() {
        for key in ["rule_confidence_override", "rule_level_override"] {
            let stale = held_with(key, Some(Json::Str("stale".into())));
            for sent in [sent_with(key, None), sent_with(key, Some(Json::Null))] {
                for kind in [Kind::Sigma, Kind::Yara] {
                    assert!(unchanged(kind, &json(HELD), &sent), "{key}");
                    assert!(unchanged(kind, &held_with(key, None), &sent), "{key}");
                    assert!(unchanged(kind, &stale, &sent), "{key}");
                    assert!(
                        crate::drift::diff(&sent, &stale, drift(kind)).is_empty(),
                        "{key}"
                    );
                }
            }
            // Sent, it is compared.
            assert!(!sigma(&stale, &json(SENT)), "{key}");
        }
    }

    /// Any other member the body leaves out (a `source_id` the repository does not set) is a
    /// difference while the tenant holds a value there, and is explained.
    #[test]
    fn any_other_member_the_body_leaves_out_is_a_change_while_held() {
        for key in ["source_id", "quarantine_on_agent", "name"] {
            let sent = sent_with(key, None);
            assert!(!sigma(&json(HELD), &sent), "{key}");
            assert!(sigma(&held_with(key, None), &sent), "{key}");
            assert!(sigma(&held_with(key, Some(Json::Null)), &sent), "{key}");
            let found = crate::drift::diff(&sent, &json(HELD), drift(Kind::Sigma));
            let paths: Vec<&str> = found.iter().map(|found| found.path.as_str()).collect();
            assert_eq!(paths, [key]);
        }
    }

    /// A value compared by a profile: a whole number by its value, a text, a boolean and `null`
    /// exactly; anything else (a fraction, a list, an object) is a difference, even against itself.
    #[test]
    fn whole_numbers_compare_by_value_and_anything_else_uncertain_is_a_change() {
        const A: [Compared; 1] = [exact("a")];
        let same =
            |held: &str, expected: &str| compare::unchanged(&A, &json(held), &json(expected));
        assert!(same(r#"{"a":5}"#, r#"{"a":5}"#));
        assert!(same(
            r#"{"a":9223372036854775808}"#,
            r#"{"a":9223372036854775808}"#
        ));
        assert!(same(r#"{"a":"x"}"#, r#"{"a":"x"}"#));
        assert!(same(r#"{"a":false}"#, r#"{"a":false}"#));
        assert!(same(r#"{"a":null}"#, "{}"));
        assert!(same("{}", r#"{"a":null}"#));
        // Whichever variant holds a whole number.
        assert!(compare::unchanged(
            &A,
            &Json::object([("a", Json::UInt(7))]),
            &Json::object([("a", Json::Int(7))])
        ));
        assert!(compare::unchanged(
            &A,
            &Json::object([("a", Json::Int(7))]),
            &Json::object([("a", Json::UInt(7))])
        ));
        assert!(!compare::unchanged(
            &A,
            &Json::object([("a", Json::Int(-1))]),
            &Json::object([("a", Json::UInt(u64::MAX))])
        ));
        assert!(!compare::unchanged(
            &A,
            &Json::object([("a", Json::UInt(u64::MAX))]),
            &Json::object([("a", Json::Int(-1))])
        ));
        for (held, expected) in [
            (r#"{"a":73}"#, r#"{"a":74}"#),
            (r#"{"a":1}"#, r#"{"a":"1"}"#),
            (r#"{"a":1}"#, r#"{"a":true}"#),
            (r#"{"a":true}"#, r#"{"a":false}"#),
            (r#"{"a":"x"}"#, r#"{"a":"X"}"#),
            (r#"{"a":null}"#, r#"{"a":"x"}"#),
            ("{}", r#"{"a":false}"#),
            // Uncertain is changed: no profile member holds one, so none is compared.
            (r#"{"a":73.0}"#, r#"{"a":73}"#),
            (r#"{"a":1.5}"#, r#"{"a":1.5}"#),
            (r#"{"a":[1,2]}"#, r#"{"a":[1,2]}"#),
            (r#"{"a":{}}"#, r#"{"a":{}}"#),
        ] {
            assert!(!same(held, expected), "{held} {expected}");
        }
        // A member outside the profile is never compared; one the body leaves out or sends
        // `null` must be held so, unless it is kept, whatever is held there.
        assert!(same(r#"{"b":1}"#, r#"{"b":2}"#));
        assert!(!same(r#"{"a":0}"#, "{}"));
        assert!(!same(r#"{"a":"x"}"#, r#"{"a":null}"#));
        const KEPT: [Compared; 1] = [kept("a")];
        let kept_same =
            |held: &str, expected: &str| compare::unchanged(&KEPT, &json(held), &json(expected));
        assert!(kept_same(r#"{"a":0}"#, "{}"));
        assert!(kept_same(r#"{"a":"x"}"#, r#"{"a":null}"#));
        assert!(!kept_same(r#"{"a":"x"}"#, r#"{"a":"y"}"#));
    }

    /// The tenant answers a `content` without the newlines that end it (#4208): they are not a
    /// difference, for a Sigma rule and a YARA file; anything else about the text is, and so is a
    /// final newline on a member that keeps it.
    #[test]
    fn a_content_is_compared_without_its_final_newlines_only() {
        for kind in [Kind::Sigma, Kind::Yara] {
            let sent = sent_with("content", Some("title: R\n".into()));
            let held = |content: &str| held_with("content", Some(content.into()));
            for content in ["title: R", "title: R\n", "title: R\n\n"] {
                assert!(
                    unchanged(kind, &held(content), &sent),
                    "{kind:?} {content:?}"
                );
            }
            let bare = sent_with("content", Some("title: R".into()));
            assert!(unchanged(kind, &held("title: R\n\n"), &bare), "{kind:?}");
            for content in [
                "title: R ",
                "title: R\r\n",
                "title: R\r",
                "\ntitle: R",
                "title:\nR",
                "title: S",
                "title: ",
                "",
                "title: R\n x",
            ] {
                assert!(
                    !unchanged(kind, &held(content), &sent),
                    "{kind:?} {content:?}"
                );
            }
            // A text of newlines alone is an empty text.
            let empty = sent_with("content", Some("\n".into()));
            assert!(unchanged(kind, &held(""), &empty), "{kind:?}");
            assert!(!unchanged(kind, &held("x"), &empty), "{kind:?}");
            // `name` keeps its final newline.
            assert!(
                !unchanged(kind, &held_with("name", Some("R\n".into())), &json(SENT)),
                "{kind:?}"
            );
        }
    }

    /// A YARA file compares its own members: never `enabled`, which its body does not send and
    /// the tenant does not let it change (#4209); `block_on_agent` and `quarantine_on_agent`,
    /// which it sends.
    #[test]
    fn a_yara_file_never_compares_enabled() {
        let sent = sent_with("enabled", None);
        for enabled in [
            Some(Json::Bool(true)),
            Some(Json::Bool(false)),
            None,
            Some("x".into()),
        ] {
            assert!(
                unchanged(Kind::Yara, &held_with("enabled", enabled.clone()), &sent),
                "{enabled:?}"
            );
        }
        // A Sigma rule compares `enabled` when the body sends it.
        for enabled in [Some(Json::Bool(false)), None, Some("x".into())] {
            assert!(
                !sigma(&held_with("enabled", enabled.clone()), &json(SENT)),
                "{enabled:?}"
            );
        }
        for key in ["block_on_agent", "quarantine_on_agent"] {
            let flipped = !matches!(json(SENT).get(key), Some(Json::Bool(true)));
            assert!(
                !unchanged(
                    Kind::Yara,
                    &held_with(key, Some(Json::Bool(flipped))),
                    &sent
                ),
                "{key}"
            );
            assert!(
                !unchanged(Kind::Yara, &held_with(key, None), &sent),
                "{key}"
            );
        }
        // Each profile lists each key once, and what the drift profile owns is what it compares.
        for kind in [Kind::Sigma, Kind::Yara] {
            let keys: Vec<&str> = profile(kind).iter().map(|member| member.key).collect();
            assert_eq!(drift(kind).owned, Some(keys.as_slice()), "{kind:?}");
            let unique: std::collections::BTreeSet<&str> = keys.iter().copied().collect();
            assert_eq!(unique.len(), keys.len(), "{kind:?}");
            let newline: Vec<&str> = profile(kind)
                .iter()
                .filter(|member| member.final_newlines)
                .map(|member| member.key)
                .collect();
            assert_eq!(newline, drift(kind).final_newlines, "{kind:?}");
            // Every member owned but `source_id` is required.
            let required: Vec<&str> = keys
                .iter()
                .copied()
                .filter(|key| *key != "source_id")
                .collect();
            assert_eq!(drift(kind).required, required.as_slice(), "{kind:?}");
        }
        assert_eq!(
            profile(Kind::Sigma)
                .iter()
                .map(|m| m.key)
                .collect::<Vec<_>>(),
            [
                "name",
                "content",
                "source_id",
                "enabled",
                "global_state",
                "hl_status",
                "block_on_agent",
                "quarantine_on_agent",
                "rule_confidence_override",
                "rule_level_override"
            ]
        );
        assert_eq!(
            profile(Kind::Yara)
                .iter()
                .map(|m| m.key)
                .collect::<Vec<_>>(),
            [
                "name",
                "content",
                "source_id",
                "global_state",
                "hl_status",
                "block_on_agent",
                "quarantine_on_agent",
                "rule_confidence_override",
                "rule_level_override"
            ]
        );
    }

    /// What cannot be read as an object is a difference, on either side.
    #[test]
    fn what_cannot_be_read_is_a_change() {
        for held in ["null", "[]", "\"x\"", "1"] {
            assert!(!sigma(&json(held), &json(SENT)), "{held}");
        }
        for sent in ["null", "[]", "\"x\""] {
            assert!(!sigma(&json(HELD), &json(sent)), "{sent}");
        }
        // Two empty objects agree on every member: each is `null` on both sides.
        assert!(sigma(&json("{}"), &json("{}")));
        assert!(unchanged(Kind::Yara, &json("{}"), &json("{}")));
    }

    fn writes(url: &str, body: &str) -> Json {
        json(&format!(
            r#"[{{"method":"PUT","url":"{url}","body":{body}}}]"#
        ))
    }

    /// The dry run's body, and a deploy request's, give the kind and the rule `unchanged` takes;
    /// anything else names no rule.
    #[test]
    fn an_expectation_is_the_kind_and_the_rule_of_the_dry_runs_body() {
        let sigma = "https://h.invalid/api/data/threat_intelligence/SigmaRule/u/";
        let yara = "https://h.invalid/api/data/threat_intelligence/YaraFile/u/";
        assert_eq!(
            expectation(&writes(sigma, r#"{"name":"R"}"#)),
            Some((Kind::Sigma, json(r#"{"name":"R"}"#)))
        );
        assert_eq!(
            expectation(&writes(yara, r#"{"name":"R"}"#)),
            Some((Kind::Yara, json(r#"{"name":"R"}"#)))
        );
        // A deletion names the kind by its address, and has no rule.
        assert_eq!(
            expectation(&writes(yara, "null")),
            Some((Kind::Yara, Json::Null))
        );
        assert_eq!(
            expectation(&json(r#"{"kind":"YARA","rule":{"name":"R"}}"#)),
            Some((Kind::Yara, json(r#"{"name":"R"}"#)))
        );
        assert_eq!(
            expectation(&json(r#"{"kind":"Sigma"}"#)),
            Some((Kind::Sigma, Json::Null))
        );
        for body in [
            writes("https://h.invalid/api/other/", "{}"),
            json("[]"),
            json(&format!(
                "[{{\"url\":\"{sigma}\"}},{{\"url\":\"{sigma}\"}}]"
            )),
            json(r#"[{"method":"PUT"}]"#),
            json(r#"{"kind":"Falco","rule":{}}"#),
            json("null"),
            json(r#""SigmaRule""#),
        ] {
            assert_eq!(expectation(&body), None, "{}", body.to_compact());
        }
    }

    /// A member the body leaves out that the tenant holds, even as `false`, is a difference
    /// ([`unchanged`] rejects it), and the profile explains it there.
    #[test]
    fn a_false_held_for_a_member_the_body_leaves_out_is_a_difference() {
        let expected = json(r#"{"name":"R"}"#);
        let held = json(r#"{"name":"R","enabled":false,"hits":0,"source_id":null}"#);
        assert!(!sigma(&held, &expected));
        let found = crate::drift::diff(&expected, &held, drift(Kind::Sigma));
        let paths: Vec<&str> = found.iter().map(|found| found.path.as_str()).collect();
        assert_eq!(paths, ["enabled"]);
        // Sent and held `false`, it is compared and explained.
        let expected = json(r#"{"name":"R","enabled":true}"#);
        assert!(!sigma(&held, &expected));
        let found = crate::drift::diff(&expected, &held, drift(Kind::Sigma));
        let paths: Vec<&str> = found.iter().map(|found| found.path.as_str()).collect();
        assert_eq!(paths, ["enabled"]);
    }

    fn pairs(words: &[(&str, &str)]) -> Vec<(String, String)> {
        words
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect()
    }

    #[test]
    fn telemetry_queries_are_read_as_words() {
        assert_eq!(
            parse_telemetry_query(r#"Processes a=1 'b=x y' c="C:\Windows\cmd.exe" a=2"#).unwrap(),
            (
                "processes".to_owned(),
                pairs(&[("a", "2"), ("b", "x y"), ("c", r"C:\Windows\cmd.exe")])
            )
        );
        assert_eq!(
            parse_telemetry_query(r"dns name=a\b").unwrap().1,
            pairs(&[("name", r"a\b")])
        );
        assert_eq!(
            parse_telemetry_query("dns x=1 # a comment").unwrap().1,
            pairs(&[("x", "1")])
        );
        // The source the refusal lists is told by the variant, not the text.
        for query in ["", "registry key=x"] {
            assert_eq!(
                parse_telemetry_query(query).unwrap_err(),
                TelemetryQueryError::NoSource,
                "{query}"
            );
        }
        for (query, message) in [
            ("", "a HarfangLab query starts with a telemetry source"),
            (
                "registry key=x",
                "a HarfangLab query starts with a telemetry source",
            ),
            ("processes cmd.exe", "'cmd.exe' is not a field=value filter"),
            ("processes =x", "'=x' is not a field=value filter"),
            (
                "processes limit=5",
                "limit is set from --since, --from, --to and --limit",
            ),
            (
                "processes 'open",
                "cannot read the telemetry query: No closing quotation",
            ),
        ] {
            assert_eq!(
                parse_telemetry_query(query).unwrap_err().to_string(),
                message,
                "{query}"
            );
        }
    }
}
