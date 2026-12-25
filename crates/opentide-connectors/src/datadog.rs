//! Datadog Cloud SIEM (RFC `docs/internal/rfc-datadog-cloud-siem.md` §8):
//! detection rules through the v2 Security Monitoring API, and searches
//! through Logs Search.
//!
//! One [`Session`] serves one tenant: every request carries the tenant's
//! `DD-API-KEY` and `DD-APPLICATION-KEY` and goes to `https://api.<site>`
//! (or the tenant's `api_url`). A `401` or a `403` stops the tenant
//! (`datadog_tenant_unauthorized`); a `409` on a `PUT` is Datadog's answer
//! to a stale `version` (`datadog_concurrent_modification`).
//!
//! **Rate limits.** A `429` is waited out for the seconds its
//! `X-RateLimit-Reset` gives and the same request sent again, at most three
//! times ([`MAX_RATE_LIMITED`]): a `429` means Datadog did not take the
//! request, so even a create may be resent. A reset more than 120 seconds
//! away ([`MAX_RATE_LIMIT_WAIT`]) is not waited for. Either way the rule
//! fails `datadog_rate_limited`. No transport-level retry is mounted, so the
//! two never stack; a `GET` or a `DELETE` that got a gateway's `502`, `503`
//! or `504`, or that could not connect, is sent again on the shared policy's
//! waits ([`RetryPolicy::standard`]). A `POST` and a `PUT` (which carries the
//! `version`) are sent once. A create that got no answer, or a `5xx`, is
//! looked for (#3433): the org's custom rules are listed (by a listing begun
//! after the create failed, #5354) and matched by the rule's
//! `opentide_uuid:<uuid>` tag. None: the create is sent once more. One: its
//! id is recorded, as a create's, with `datadog_create_confirmed`. More
//! than one: the rule fails `datadog_rule_duplicated`, naming them. A
//! listing that fails keeps the rule `datadog_create_unconfirmed`.
//!
//! **Deploy** (§8.2, §8.3). Every write is planned from deployment state:
//!
//! - no stored id: `POST /rules/validation`, then `POST /rules`, whose `id`
//!   is recorded;
//! - a stored id: `GET /rules/{id}`, then, only when a property opentide
//!   owns differs from the compiled body ([`differences`]), validation and a
//!   `PUT` with the `version` the `GET` returned; an unchanged rule is sent
//!   nothing (the shared `rule_unchanged` event);
//! - a DISABLEMENT is that same update, with `isEnabled: false`;
//! - a DELETION: `GET`, then `DELETE /rules/{id}`.
//!
//! A rule the `GET` finds gone (`404`, or `isDeleted: true`) is created again
//! (`datadog_rule_recreated`), or forgotten under a DISABLEMENT or a
//! DELETION (`datadog_rule_missing`). Datadog's `404` body does not name the
//! rule, so before a rule is forgotten a `404` (to the `GET`, the `PUT` or
//! the `DELETE`) is confirmed against the org's listing, taken after it: the
//! rule is gone only when that complete listing lacks its id; otherwise it
//! fails and keeps its id (#3849). A default rule (`isDefault: true`) is
//! never changed (`datadog_rule_default`).
//!
//! The bodies are `opentide-compile`'s (`datadog::compile_rule`).

use crate::segment::seg;
use std::sync::Arc;
use std::time::Duration;

use opentide_compile::Json;
use opentide_compile::datadog::{LOGS_SEARCH_PATH, RULES_PATH, VALIDATION_PATH, search_body};
use opentide_compile::json::Object;
use opentide_workspace::state::delete::DeletePermit;
use serde::Deserialize;
use vstd::prelude::*;

use crate::Secret;
use crate::answer::Answer;
use crate::connector::{
    BoxFuture, Completeness, DeployError, DeployFailure, DeployOutcome, DeployRequest, Deployer,
    LiveCheck, LiveValidator, Platform, Prober, QueryOutcome, QueryRequest, QueryRunner, Retired,
    Row, StagedDelete, TenantContext, columns_of, flatten,
};
use crate::error::ConnectorError;
use crate::http::{HttpSettings, SendFailure};
use crate::pace::{Clock, SystemClock};
use crate::reply::{Lenient, Member, Obj, lenient, object, object_or_none};
use crate::retry::{Ended, RetryPolicy, Step};

mod body;
mod deploy;
mod listed;
mod read;

use crate::deploy::listed::Why;
use crate::deploy::ours::Staged;
use crate::deploy::steps::{Ask, Rule};
use crate::wire::{Call, Carrier, Line};
use deploy::{Cleaned, Unclean};
use listed::{Place, Unlisted};

pub use body::{update_body, with_defaults};
pub use read::LISTING_PAGE;

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Datadog.as_str();

/// The longest `X-RateLimit-Reset` waited for.
pub const MAX_RATE_LIMIT_WAIT: Duration = Duration::from_secs(120);
/// The wait when a `429` names no reset.
pub const DEFAULT_RATE_LIMIT_WAIT: Duration = Duration::from_secs(10);

/// Resends of one request before it fails, whatever their reason (a
/// rate limit, a gateway, a connection): the standard policy's.
#[verus_verify]
pub const MAX_RATE_LIMITED: u32 = 3;

/// [`MAX_RATE_LIMIT_WAIT`] in nanoseconds.
#[verus_verify]
pub const MAX_RATE_LIMIT_WAIT_NANOS: u128 = 120_000_000_000;

/// [`DEFAULT_RATE_LIMIT_WAIT`] in nanoseconds.
#[verus_verify]
pub const DEFAULT_RATE_LIMIT_WAIT_NANOS: u128 = 10_000_000_000;

/// What a `429` leads to.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RateLimited {
    /// Wait this many nanoseconds, then send the request again (when a
    /// resend is left).
    Wait(u128),
    /// The reset is this many nanoseconds away, more than a deploy waits.
    TooLong(u128),
}

/// What a `429` whose `X-RateLimit-Reset` asked `reset` nanoseconds (when
/// it read) leads to: a wait is at most [`MAX_RATE_LIMIT_WAIT_NANOS`].
#[verus_spec(r =>
    ensures
        ({
            let wait = match reset {
                Some(asked) => asked,
                None => DEFAULT_RATE_LIMIT_WAIT_NANOS,
            };
            &&& wait <= MAX_RATE_LIMIT_WAIT_NANOS ==> r == RateLimited::Wait(wait)
            &&& wait > MAX_RATE_LIMIT_WAIT_NANOS ==> r == RateLimited::TooLong(wait)
        }),
        r matches RateLimited::Wait(w) ==> w <= MAX_RATE_LIMIT_WAIT_NANOS,
)]
pub(crate) fn rate_limited(reset: Option<u128>) -> RateLimited {
    let wait = match reset {
        Some(asked) => asked,
        None => DEFAULT_RATE_LIMIT_WAIT_NANOS,
    };
    if wait > MAX_RATE_LIMIT_WAIT_NANOS {
        RateLimited::TooLong(wait)
    } else {
        RateLimited::Wait(wait)
    }
}

// The kernel's nanoseconds are the constants it names, and one request's
// resends are the standard policy's.
const _: () = assert!(RetryPolicy::standard().max_retries == MAX_RATE_LIMITED);
const _: () = assert!(MAX_RATE_LIMIT_WAIT.as_nanos() == MAX_RATE_LIMIT_WAIT_NANOS);
const _: () = assert!(DEFAULT_RATE_LIMIT_WAIT.as_nanos() == DEFAULT_RATE_LIMIT_WAIT_NANOS);

/// What a `403` means on Datadog once the keys are valid ones, as a refused
/// tenant's message and its advice say (#3415).
pub const FORBIDDEN_HINT: &str = "Datadog answers 403 for a key it does not know, for an \
     application key without the scopes opentide uses (security_monitoring_rules_read, \
     security_monitoring_rules_write, logs_read_data), and on the rules API while Cloud SIEM is \
     not activated in the organisation (Security > Cloud SIEM in Datadog)";

/// A `401` or a `403`: a refused key, a missing scope, or Cloud SIEM not
/// activated in the organisation.
pub const UNAUTHORIZED: &str = "datadog_tenant_unauthorized";
/// DNS, TLS or a timeout.
pub const UNREACHABLE: &str = "datadog_tenant_unreachable";
/// A `site` outside the known list, with no `api_url`.
pub const SITE: &str = "datadog_site";
/// A `429` after the retries.
pub const RATE_LIMITED: &str = "datadog_rate_limited";
/// A `400` from validation or a write.
pub const RULE_INVALID: &str = "datadog_rule_invalid";
/// A create that got no answer, or a `5xx`, that the listing could not
/// settle: the listing failed, or the create sent once more went unanswered
/// too.
pub const CREATE_UNCONFIRMED: &str = "datadog_create_unconfirmed";
/// A create that got no answer, or a `5xx`, whose rule the listing found:
/// its id is recorded.
pub const CREATE_CONFIRMED: &str = "datadog_create_confirmed";
/// More than one rule of the org holds the rule's `opentide_uuid` tag,
/// found before a create (adoption) or after an unconfirmed one.
pub const RULE_DUPLICATED: &str = "datadog_rule_duplicated";
/// A rule with no recorded id found one custom rule holding its
/// `opentide_uuid` tag, whose id is recorded (RFC 0041, datadog-1.0 1.6).
pub const RULE_ADOPTED: &str = "datadog_rule_adopted";
/// The listing that looks a rule up by its `opentide_uuid` tag failed: the
/// rule fails, and nothing is created.
pub const RULE_LOOKUP_FAILED: &str = "datadog_rule_lookup_failed";
/// What adoption by marker raises on Datadog ([`crate::deploy::adopt`]).
pub const ADOPTION: crate::deploy::adopt::Codes = crate::deploy::adopt::Codes {
    product: "Datadog",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};
/// The rules of one tenant deployed at once (#3415): their requests go
/// together, and each rule is reported in plan order.
pub const RULES_AT_ONCE: usize = 4;
/// The most pages of the org's listing read: a listing longer than
/// [`LISTING_PAGE`] times this fails.
#[verus_verify]
pub const LISTING_PAGES: usize = 1000;
/// A `409` on a `PUT`: the rule changed since the `GET` (Datadog's
/// `ConcurrentModification`).
#[verus_verify]
pub const CONCURRENT_MODIFICATION: &str = "datadog_concurrent_modification";
/// The stored id is gone (on DELETION or DISABLEMENT).
pub const RULE_MISSING: &str = "datadog_rule_missing";
/// The event of a rule created (a create, or a rule created again).
#[verus_verify]
pub const RULE_CREATED: &str = "datadog_rule_created";

/// The event of a rule updated.
#[verus_verify]
const RULE_UPDATED: &str = "datadog_rule_updated";

/// The event of a rule turned off.
#[verus_verify]
const RULE_DISABLED: &str = "datadog_rule_disabled";

/// The event of a rule deleted.
#[verus_verify]
const RULE_DELETED: &str = "datadog_rule_deleted";
/// The stored id was gone, and deploy created a new rule.
pub const RULE_RECREATED: &str = "datadog_rule_recreated";
/// The stored id is a default rule: opentide never changes one.
pub const RULE_DEFAULT: &str = "datadog_rule_default";
/// A rule that is no longer `third_party` still holds its third-party cases.
pub const THIRD_PARTY_CASES_KEPT: &str = "datadog_third_party_cases_kept";
/// Any other answer Datadog gave a rule's request.
pub const REQUEST_FAILED: &str = "datadog_request_failed";

/// The properties of a rule opentide writes, and compares (RFC §8.2).
pub const OWNED: [&str; 12] = [
    "name",
    "isEnabled",
    "queries",
    "cases",
    "thirdPartyCases",
    "options",
    "schedulingOptions",
    "calculatedFields",
    "message",
    "tags",
    "groupSignalsBy",
    "hasExtendedTitle",
];

/// The connect timeout and the read timeout of each request to the tenant;
/// with retries, a whole request can take longer.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

/// How a Datadog tenant is reached: 30 s and no transport retries (the
/// session waits out rate limits itself, and a create is never sent twice).
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        timeout: REQUEST_TIMEOUT,
        ..HttpSettings::default()
    }
}

// ---------------------------------------------------------------------------
// Errors.
// ---------------------------------------------------------------------------

/// The tenant cannot take any request: a refused key, an unknown site, no
/// answer. It stops the tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TenantError {
    /// [`UNAUTHORIZED`], [`SITE`] or [`UNREACHABLE`].
    pub code: &'static str,
    /// What happened.
    pub message: String,
}

impl TenantError {
    /// The HTTP status of the answer that refused the tenant: [`UNAUTHORIZED`]'s
    /// message ends its first clause `: HTTP <status>` (`Session::refused`),
    /// and this reads it back; `None` for an error that is no answer
    /// ([`SITE`]).
    pub fn http_status(&self) -> Option<u16> {
        let (_, after) = self.message.split_once(": HTTP ")?;
        let digits: String = after.chars().take_while(char::is_ascii_digit).collect();
        digits.parse().ok()
    }
}

impl std::fmt::Display for TenantError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// A request that failed for this rule or query only.
#[derive(Clone, Debug, PartialEq)]
pub struct ApiError {
    /// What was asked (`PUT /api/v2/security_monitoring/rules/<id>`).
    pub action: String,
    /// The HTTP status.
    pub status: u16,
    /// Datadog's reason.
    pub detail: String,
    /// Datadog's `errors[]`, each as text.
    pub errors: Vec<String>,
}

impl ApiError {
    fn new(action: impl Into<String>, status: u16, detail: impl Into<String>) -> Self {
        Self {
            action: action.into(),
            status,
            detail: detail.into(),
            errors: Vec::new(),
        }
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
    /// Datadog's rate limit held after the waits it allows.
    RateLimited(String),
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

/// The [`ApiError`] a non-2xx answer reports, with Datadog's reasons read
/// from each of the three shapes its APIs answer (#3410):
///
/// - `{"error": {"code", "message", "details": [{"code", "message",
///   "target"}]}}` (the rule API's validation, create and update): each
///   detail's `message`, after the block's field its `target` names
///   ([`block_path`]), else after the `target` as Datadog wrote it; the
///   `message` (else the `code`) when there are no details;
/// - `{"title", "detail"}` (some `4xx`): the `detail`, else the `title`;
/// - `{"errors": [...]}`: each entry, a text or an object's `detail`,
///   `title` or `message` (else its JSON).
///
/// Every text is read from the answer with the request's credentials masked.
pub fn api_error(action: &str, answer: &Answer) -> ApiError {
    let mut error = ApiError::new(action, answer.status, "");
    if let Some(body) = answer.quotable_json() {
        error.errors = reasons(&body)
            .into_iter()
            .filter(|text| !text.trim().is_empty())
            .collect();
    }
    error.detail = if error.errors.is_empty() {
        answer
            .not_json_detail()
            .filter(|detail| !detail.is_empty())
            .or_else(|| Some(answer.text_head(500)).filter(|text| !text.is_empty()))
            .unwrap_or_else(|| reason(answer.status))
    } else {
        error.errors.join("; ")
    };
    error
}

/// The first of `keys` whose value in `fields` holds something, as text.
fn first_text(fields: &Object, keys: &[&str]) -> Option<String> {
    keys.iter()
        .find_map(|key| fields.get(*key).filter(|value| value.is_filled()))
        .map(Json::to_text)
}

/// The reasons of a refusal's body, in the first of [`api_error`]'s shapes
/// that holds any; none for a body of another shape.
fn reasons(body: &Json) -> Vec<String> {
    let Json::Object(fields) = body else {
        return Vec::new();
    };
    if let Some(Json::Array(errors)) = fields.get("errors") {
        let entries: Vec<String> = errors
            .iter()
            .map(|entry| match entry {
                Json::Object(entry) => first_text(entry, &["detail", "title", "message"])
                    .unwrap_or_else(|| Json::Object(entry.clone()).to_compact()),
                other => other.to_text(),
            })
            .collect();
        if entries.iter().any(|entry| !entry.trim().is_empty()) {
            return entries;
        }
    }
    match fields.get("error") {
        Some(Json::Object(error)) => {
            let details: Vec<String> = match error.get("details") {
                Some(Json::Array(details)) => details.iter().filter_map(detail_text).collect(),
                _ => Vec::new(),
            };
            if !details.is_empty() {
                return details;
            }
            if let Some(message) = first_text(error, &["message", "code"]) {
                return vec![message];
            }
        }
        Some(Json::Str(message)) if !message.trim().is_empty() => return vec![message.clone()],
        _ => {}
    }
    first_text(fields, &["detail", "title"])
        .into_iter()
        .collect()
}

/// One entry of `error.details[]`: its `message` (else its `code`), after the
/// field its `target` names; `None` when it says nothing.
fn detail_text(detail: &Json) -> Option<String> {
    let Json::Object(detail) = detail else {
        return Some(detail.to_text()).filter(|text| !text.trim().is_empty() && text != "null");
    };
    let message = first_text(detail, &["message", "code"])?;
    Some(match detail.get("target").map(Json::to_text) {
        Some(target) if !target.trim().is_empty() && target != "null" => {
            let at = block_path(&target).unwrap_or_else(|| target.trim().to_owned());
            format!("{at}: {message}")
        }
        _ => message,
    })
}

/// The block's field (`configurations.datadog`) that a rule API `target`
/// names, as the block writes it (`evaluationWindow` is `detection.window`,
/// `cases[1].condition` is `cases.1.condition`); `None` for a target no
/// field of the block writes, which a message keeps as Datadog wrote it. The
/// mapping is presentational: it points the reader at the line to change.
/// A target under `options` or under a method's options
/// (`options.newValueOptions.forgetAfter`) is read as its last property.
pub fn block_path(target: &str) -> Option<String> {
    let mut segments: Vec<&str> = Vec::new();
    for part in target.trim().split('.') {
        // `cases[0]` is `cases`, then `0`.
        let mut pieces = part.split('[');
        segments.push(pieces.next()?);
        // An index that is not a number names no field: the match below
        // takes only a number where a list's index goes.
        for index in pieces {
            segments.push(index.strip_suffix(']')?);
        }
    }
    let first = segments.first().copied()?;
    if first == "options" {
        segments.remove(0);
        if segments.first().is_some_and(|options| {
            matches!(
                *options,
                "newValueOptions"
                    | "anomalyDetectionOptions"
                    | "impossibleTravelOptions"
                    | "thirdPartyRuleOptions"
                    | "thirdPartyOptions"
                    | "sequenceDetectionOptions"
            )
        }) {
            segments.remove(0);
        }
    }
    let index = |text: &str| text.bytes().all(|byte| byte.is_ascii_digit()) && !text.is_empty();
    match segments.as_slice() {
        [property] => top_level_path(property).map(str::to_owned),
        [list @ ("cases" | "queries"), at] if index(at) => Some(format!("{list}.{at}")),
        ["thirdPartyCases", at] if index(at) => Some(format!("cases.{at}")),
        ["rootQueries", at] if index(at) => Some(format!("queries.{at}")),
        ["rootQueries", at, property] if index(at) => {
            let field = match *property {
                "query" => "query",
                "groupByFields" => "group_by",
                _ => return None,
            };
            Some(format!("queries.{at}.{field}"))
        }
        ["steps", at] if index(at) => Some(format!("detection.steps.{at}")),
        ["steps", at, property] if index(at) => {
            let field = match *property {
                "name" => "name",
                "condition" => "condition",
                "evaluationWindow" => "window",
                _ => return None,
            };
            Some(format!("detection.steps.{at}.{field}"))
        }
        // A transition's child is the step after it, whose `within` it is.
        ["stepTransitions", at, ..] => {
            let child = at.parse::<usize>().ok()?.checked_add(1)?;
            Some(format!("detection.steps.{child}.within"))
        }
        ["schedulingOptions", property] => {
            let field = match *property {
                "rrule" => "rrule",
                "timezone" => "timezone",
                "start" => "start",
                _ => return None,
            };
            Some(format!("schedule.{field}"))
        }
        ["calculatedFields", at] if index(at) => Some(format!("calculated_fields.{at}")),
        ["calculatedFields", at, property] if index(at) => {
            let field = match *property {
                "name" => "name",
                "expression" => "expression",
                _ => return None,
            };
            Some(format!("calculated_fields.{at}.{field}"))
        }
        [list @ ("cases" | "thirdPartyCases"), at, property] if index(at) => {
            let field = match *property {
                "query" if *list == "thirdPartyCases" => "query",
                "condition" => "condition",
                "name" => "name",
                "status" => "severity",
                "notifications" => "notify",
                _ => return None,
            };
            Some(format!("cases.{at}.{field}"))
        }
        ["queries", at, property] if index(at) => {
            let field = match *property {
                "query" => "query",
                "name" => "name",
                "dataSource" => "from",
                "groupByFields" => "group_by",
                "hasOptionalGroupByFields" => "keep_missing_groups",
                "distinctFields" => "count_distinct",
                "metrics" | "metric" => return Some(format!("queries.{at}")),
                _ => return None,
            };
            Some(format!("queries.{at}.{field}"))
        }
        _ => None,
    }
}

/// The block's field a rule property or option outside a list writes.
fn top_level_path(property: &str) -> Option<&'static str> {
    Some(match property {
        "queries" => "queries",
        "cases" => "cases",
        "message" => "message",
        "tags" => "tags",
        "detectionMethod" => "detection.method",
        "evaluationWindow" => "detection.window",
        "learningDuration" | "baselineUserLocationsDuration" => "detection.learning",
        "baselineUserLocations" => "detection.baseline_user_locations",
        "learningThreshold" | "learningMethod" => "detection.learning_threshold",
        "forgetAfter" => "detection.forget_after",
        "bucketDuration" => "detection.bucket",
        "detectionTolerance" => "detection.tolerance",
        "detectIpTransition" => "detection.detect_ip_transitions",
        "keepAlive" => "signal.keep_alive",
        "maxSignalDuration" => "signal.max_duration",
        "groupSignalsBy" => "signal.group_by",
        "decreaseCriticalityBasedOnEnv" => "signal.downgrade_non_production",
        "hasExtendedTitle" => "signal.group_in_notification_title",
        "thirdPartyCases" => "cases",
        "steps" | "stepTransitions" => "detection.steps",
        "defaultStatus" => "detection.default_severity",
        "signalTitleTemplate" => "detection.signal_title",
        "defaultNotifications" => "detection.default_notify",
        "rootQueries" => "queries",
        "schedulingOptions" => "schedule",
        "calculatedFields" => "calculated_fields",
        _ => return None,
    })
}

/// The status's reason phrase.
fn reason(status: u16) -> String {
    crate::transport::StatusCode::from_u16(status)
        .ok()
        .and_then(|status| status.canonical_reason())
        .unwrap_or_default()
        .to_owned()
}

/// An answer and the rate-limit header the client reads.
#[derive(Clone, Debug)]
pub struct Reply {
    /// The answer.
    pub answer: Answer,
    /// `X-RateLimit-Reset`: the seconds until the rate-limit window resets.
    pub reset: Option<String>,
}

/// The wait an `X-RateLimit-Reset` asks for: whole seconds, as Datadog's
/// rate-limits page documents; `None` when it is not a number.
pub fn rate_limit_reset(value: &str) -> Option<Duration> {
    let seconds: f64 = value.trim().parse().ok()?;
    if !seconds.is_finite() || seconds < 0.0 {
        return None;
    }
    // A reset too large for a `Duration` is past any wait a deploy takes.
    Some(Duration::try_from_secs_f64(seconds).unwrap_or(Duration::MAX))
}

// ---------------------------------------------------------------------------
// The session.
// ---------------------------------------------------------------------------

/// A tenant's setup value, or `None` when it is unset or empty.
fn setting(cx: TenantContext<'_>, key: &str) -> Option<String> {
    cx.tenant
        .secret(key)
        .ok()
        .map(|value| value.expose().to_owned())
        .filter(|value| !value.is_empty())
}

/// The API base URL of a tenant: `api_url`, else `https://api.<site>`; a
/// site outside the known list with no `api_url` is [`SITE`].
pub fn base_url(cx: TenantContext<'_>) -> Result<String, TenantError> {
    let site = setting(cx, "site");
    let api_url = setting(cx, "api_url");
    opentide_schema::configuration::models::datadog_base_url(site.as_deref(), api_url.as_deref())
        .ok_or_else(|| TenantError {
            code: SITE,
            message: format!(
                "tenant {}: {} is not a Datadog site ({}); set site, or api_url for another site \
                 or a proxy",
                cx.tenant.label.tenant,
                site.map_or_else(
                    || "no site".to_owned(),
                    |site| opentide_schema::configuration::repr::quote(&site)
                ),
                opentide_schema::configuration::models::DATADOG_SITES.join(", ")
            ),
        })
}

/// One tenant's client.
pub struct Session<'a> {
    cx: TenantContext<'a>,
    base: String,
    api_key: Secret,
    application_key: Secret,
    clock: Arc<dyn Clock>,
}

impl std::fmt::Debug for Session<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Session")
            .field("tenant", &self.tenant())
            .field("base", &self.base)
            .finish_non_exhaustive()
    }
}

impl<'a> Session<'a> {
    /// The tenant's session; waits on `clock`. An unset `$DD_API_KEY` is
    /// refused here, never sent.
    ///
    /// # Errors
    ///
    /// A [`Failure::NoAnswer`] holding the missing credential, or a
    /// [`Failure::Tenant`] for a site that is not one.
    pub fn new(cx: TenantContext<'a>, clock: Arc<dyn Clock>) -> Result<Self, Failure> {
        let api_key = cx.tenant.secret("api_key")?.clone();
        let application_key = cx.tenant.secret("app_key")?.clone();
        Ok(Self {
            cx,
            base: base_url(cx)?,
            api_key,
            application_key,
            clock,
        })
    }

    /// The tenant's name.
    pub fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    /// The API base URL.
    pub fn base(&self) -> &str {
        &self.base
    }

    /// One request, with `429`s waited out and a `GET`'s or `DELETE`'s
    /// transient failures retried. A `401` and a `403` stop the tenant;
    /// every other answer is the caller's to judge.
    pub async fn request(
        &self,
        method: &crate::transport::Method,
        path: &str,
        body: Option<&Json>,
        timeout: Option<Duration>,
    ) -> Result<Reply, Failure> {
        let bytes =
            body.map(serde_json::to_vec)
                .transpose()
                .map_err(|error| ConnectorError::Setup {
                    platform: PLATFORM.to_owned(),
                    tenant: self.tenant().to_owned(),
                    message: error.to_string(),
                })?;
        self.sent(method, path, bytes, timeout).await
    }

    /// [`Self::request`], the body as the bytes to send.
    async fn sent(
        &self,
        method: &crate::transport::Method,
        path: &str,
        bytes: Option<Vec<u8>>,
        timeout: Option<Duration>,
    ) -> Result<Reply, Failure> {
        let action = format!("{method} {path}");
        let url = format!("{}{path}", self.base);
        let retried_on_failure = matches!(
            *method,
            crate::transport::Method::GET | crate::transport::Method::DELETE
        );
        // The sends are `Resends::next`'s, proved: at most
        // `MAX_RATE_LIMITED + 1`, whatever answers come, a rate limit's
        // refusal resent whatever the method, a connection that was never
        // made or a gateway's answer only for a `GET` or a `DELETE`; and
        // every wait is at most `MAX_RATE_LIMIT_WAIT`.
        let mut sends = RetryPolicy::standard().resends(retried_on_failure);
        let mut last = None;
        // Whether an earlier send may have run: a `429` or a connection never
        // made was not taken, a gateway's answer or a connection dropped once
        // sent may hide a request that was (#3911, #5153).
        let mut may_have_run = false;
        loop {
            match sends.next(last.take()) {
                Step::Send { .. } => {
                    let builder = self.builder(method, path, &url, bytes.as_deref(), timeout);
                    let mut reply = match self.fetch(builder).await {
                        Ok(reply) => reply,
                        Err(SendFailure {
                            error: error @ ConnectorError::Unreachable { .. },
                            unsent,
                        }) if retried_on_failure => {
                            may_have_run |= !unsent;
                            last = Some((Ended::NotSent, Err(error)));
                            continue;
                        }
                        Err(failed) => return Err(failed.error.into()),
                    };
                    reply.answer.earlier_copy_may_have_run = may_have_run;
                    let status = reply.answer.status;
                    may_have_run |= crate::retry::answer_may_have_run(status);
                    let ended = if status == 429 {
                        let reset = reply.reset.as_deref().and_then(rate_limit_reset);
                        // The decision is `self::rate_limited`'s, proved.
                        match self::rate_limited(reset.map(crate::deadline::nanos)) {
                            RateLimited::TooLong(wait) => {
                                return Err(Failure::RateLimited(format!(
                                    "{action}: Datadog's rate limit resets in {}s, more than the \
                                     {}s a deploy waits",
                                    crate::deadline::duration(wait).as_secs(),
                                    MAX_RATE_LIMIT_WAIT.as_secs()
                                )));
                            }
                            RateLimited::Wait(wait) => Ended::RateLimited {
                                retry_after: Some(wait),
                            },
                        }
                    } else if retried_on_failure && matches!(status, 502..=504) {
                        Ended::Answer {
                            status,
                            retry_after: None,
                        }
                    } else {
                        return self.judged(reply, &action);
                    };
                    last = Some((ended, Ok(reply)));
                }
                Step::Wait(wait) => {
                    self.clock
                        .sleep(crate::deadline::duration(wait), self.cx.cancel)
                        .await?;
                }
                Step::Stop(Err(error)) => return Err(error.into()),
                Step::Stop(Ok(reply)) if reply.answer.status == 429 => {
                    return Err(Failure::RateLimited(format!(
                        "{action}: still rate limited after {} resends",
                        sends.retried()
                    )));
                }
                Step::Stop(Ok(reply)) => return self.judged(reply, &action),
            }
        }
    }

    /// The answer to a request, judged: a `401` or a `403` stops the tenant,
    /// whatever the method (#3410: a stale `version` is a `409`, never a
    /// `401`); every other answer is the caller's to judge.
    fn judged(&self, reply: Reply, action: &str) -> Result<Reply, Failure> {
        if crate::error::refuses_credential(reply.answer.status) {
            return Err(self.refused(&reply, action).into());
        }
        Ok(reply)
    }

    /// One attempt's request: the keys, the body, and whether it writes.
    fn builder(
        &self,
        method: &crate::transport::Method,
        path: &str,
        url: &str,
        bytes: Option<&[u8]>,
        timeout: Option<Duration>,
    ) -> crate::transport::RequestBuilder {
        let mut builder = self
            .cx
            .http
            .request(method.clone(), url)
            .header("Accept", "application/json")
            .secret_header("DD-API-KEY", self.api_key.expose())
            .secret_header("DD-APPLICATION-KEY", self.application_key.expose());
        if let Some(bytes) = bytes {
            builder = builder
                .header("Content-Type", "application/json")
                .body(bytes.to_vec());
        }
        if path == LOGS_SEARCH_PATH
            || path == VALIDATION_PATH
            || *method == crate::transport::Method::GET
        {
            // A search, a validation and a read write no rule.
            builder = builder.read_only();
        }
        if let Some(timeout) = timeout {
            builder = builder.timeout(timeout);
        }
        builder
    }

    async fn fetch(&self, builder: crate::transport::RequestBuilder) -> Result<Reply, SendFailure> {
        // Whether the request left: one that could not be built did not, and
        // an answer that does not read whole came after it did.
        let failed = |unsent: bool| move |error: ConnectorError| SendFailure { error, unsent };
        let request = builder
            .build()
            .map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: error.describe(),
            })
            .map_err(failed(true))?;
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = self.cx.http.send_or_unsent(request, self.cx.cancel).await?;
        let elapsed = started.elapsed();
        let header = |name: &str| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let reset = header("x-ratelimit-reset");
        let content_type = header("content-type");
        let status = response.status().as_u16();
        let body = self
            .cx
            .http
            .bytes(response, self.cx.cancel)
            .await
            .map_err(failed(false))?;
        Ok(Reply {
            answer: Answer::new(status, content_type, body, elapsed, &credentials),
            reset,
        })
    }

    fn refused(&self, reply: &Reply, what: &str) -> TenantError {
        let detail = api_error(what, &reply.answer).detail;
        let mut message = format!(
            "tenant {} refused {what}: HTTP {}",
            self.tenant(),
            reply.answer.status
        );
        if !detail.trim().is_empty() {
            message.push_str(&format!(" ({})", detail.trim()));
        }
        if reply.answer.status == 403 {
            message.push_str(&format!(": {FORBIDDEN_HINT}"));
        }
        TenantError {
            code: UNAUTHORIZED,
            message,
        }
    }

    /// `GET /security_monitoring/rules/{id}`: the rule, or `None` when it is
    /// gone (`404`, or `isDeleted: true`).
    pub async fn get_rule(&self, rule_id: &str) -> Result<Option<Object>, Failure> {
        self.read_rule(rule_id, true).await
    }

    /// [`Self::get_rule`], where a `404` is the rule's gone (`gone_on_404`)
    /// or an [`ApiError`] (drift: Datadog's `404` body does not name the id,
    /// so it cannot be told from a route's).
    async fn read_rule(&self, rule_id: &str, gone_on_404: bool) -> Result<Option<Object>, Failure> {
        Ok(self
            .read_held(rule_id, gone_on_404)
            .await?
            .filter(|rule| rule.get("isDeleted") != Some(&Json::Bool(true))))
    }

    /// [`Self::read_rule`], with a rule read `isDeleted: true` returned as
    /// Datadog holds it, so its `id` can be compared first.
    async fn read_held(&self, rule_id: &str, gone_on_404: bool) -> Result<Option<Object>, Failure> {
        let path = format!("{RULES_PATH}/{}", seg(&self.cx.tenant.label, rule_id)?);
        let action = format!("GET {path}");
        let reply = self
            .request(&crate::transport::Method::GET, &path, None, None)
            .await?;
        if reply.answer.status == 404 && gone_on_404 {
            return Ok(None);
        }
        if reply.answer.status >= 300 {
            return Err(api_error(&action, &reply.answer).into());
        }
        match reply.answer.json() {
            Some(Json::Object(rule)) => Ok(Some(rule)),
            _ => Err(ApiError::new(action, reply.answer.status, "the answer is not a rule").into()),
        }
    }

    /// `POST /security_monitoring/rules/validation`: `Ok` when Datadog
    /// accepts the body (any 2xx), an [`ApiError`] with its `errors[]`
    /// otherwise.
    pub async fn validate_rule(&self, body: &Json) -> Result<(), Failure> {
        let action = format!("POST {VALIDATION_PATH}");
        let reply = self
            .request(
                &crate::transport::Method::POST,
                VALIDATION_PATH,
                Some(body),
                None,
            )
            .await?;
        if reply.answer.status >= 300 {
            return Err(api_error(&action, &reply.answer).into());
        }
        // Datadog answers 204: another 2xx that says something is not its
        // verdict.
        // <https://docs.datadoghq.com/api/latest/security-monitoring/validate-a-detection-rule.md>
        if reply.answer.status != 204 && !reply.answer.text().trim().is_empty() {
            return Err(ApiError::new(
                action,
                reply.answer.status,
                "the answer is not the validation's",
            )
            .into());
        }
        Ok(())
    }

    /// `GET /security_monitoring/rules`, page after page: the org's custom
    /// rules (a default rule or one deleted is left out), with their tags.
    ///
    /// The listing ends when the distinct rules read reach the largest
    /// `meta.page.total_count` a page gave, never on a short page alone: a page
    /// that comes back short before that total, or an answer without it, fails,
    /// as does an org of more than [`LISTING_PAGE`] times [`LISTING_PAGES`]
    /// rules.
    pub async fn list_rules(&self) -> Result<Vec<Listed>, Failure> {
        let held = listed::list(Line::new(self), &self.place())
            .await
            .map_err(unlisted)?;
        Ok(held
            .into_rules()
            .into_iter()
            .map(|rule| Listed {
                id: rule.id,
                tags: rule.uuids,
            })
            .collect())
    }

    /// The org, its rules at *at*, for a deploy that keeps its listings under
    /// *key* in *kept*.
    fn org<'o>(&'o self, at: &'o Place, kept: &'o Listings, key: &'o str) -> deploy::Org<'o> {
        deploy::Org {
            line: Line::new(self),
            at,
            kept,
            key,
            label: &self.cx.tenant.label,
        }
    }

    /// Where the org's rules are.
    fn place(&self) -> Place {
        Place {
            base: self.base.clone(),
        }
    }

    /// `POST /logs/events/search`; the answer whatever its status.
    pub async fn search(&self, body: &Json, timeout: Option<Duration>) -> Result<Reply, Failure> {
        self.request(
            &crate::transport::Method::POST,
            LOGS_SEARCH_PATH,
            Some(body),
            timeout,
        )
        .await
    }
}

/// A custom rule of the org's listing: its id and its tags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listed {
    /// The rule's id.
    pub id: String,
    /// Its tags, as Datadog holds them.
    pub tags: Vec<String>,
}

impl Carrier<Failure> for Session<'_> {
    // unproved(library): the request goes out by reqwest, which Verus does not read;
    // `a_call_is_the_request_on_the_network` holds that it is the call byte for byte
    fn carry(&self, call: Call) -> BoxFuture<'_, Result<Answer, Failure>> {
        Box::pin(async move {
            // Every address of a call is one of the API's (`Place`).
            let path = call.url.strip_prefix(&self.base).unwrap_or(&call.url);
            let reply = self
                .sent(&call.verb.method(), path, call.body, None)
                .await?;
            Ok(reply.answer)
        })
    }
}

/// Why the org's rules are not listed, as the failure of the page's `GET`.
fn unlisted(why: Unlisted) -> Failure {
    let action = format!(
        "GET {RULES_PATH}?page%5Bsize%5D={LISTING_PAGE}&page%5Bnumber%5D={}",
        why.page
    );
    let failed =
        |status: u16, why: String| -> Failure { ApiError::new(action.clone(), status, why).into() };
    match why.why {
        Why::Failed(failure) => failure,
        Why::Refused(answer) => api_error(&action, &answer).into(),
        Why::Unreadable(answer) => failed(answer.status, not_a_listing(&answer).to_owned()),
        Why::Repeated(status, _) => failed(status, "the listing named a page twice".to_owned()),
        Why::Short {
            status,
            held,
            expected,
        } => failed(
            status,
            format!("the listing read {held} rules of the {expected} its answers count"),
        ),
        Why::Capped => ApiError::new(
            format!("GET {RULES_PATH}"),
            200,
            format!(
                "the org holds more than {} rules, more than deploy lists",
                LISTING_PAGE * LISTING_PAGES
            ),
        )
        .into(),
    }
}

/// What makes *answer* no page of the listing ([`read::listed_page`]).
fn not_a_listing(answer: &Answer) -> &'static str {
    let body = answer.json();
    let Some((body, items)) = body
        .as_ref()
        .and_then(|body| Some((body, read::items(body)?)))
    else {
        return "the answer is not a list of rules";
    };
    if read::total(body).is_none() {
        return "the answer has no meta.page.total_count to end the listing on";
    }
    for rule in items {
        if !matches!(rule, Json::Object(_)) {
            return "a listed rule is not an object";
        }
        let vendors = read::is_true(rule, "isDefault") || read::is_true(rule, "isDeleted");
        if !vendors && read::rule_tags(rule).is_err() {
            return "a listed rule's tags are not a list";
        }
    }
    "a listed rule has no id"
}

/// Whether *id* may be retired: at most 64 bytes of `a`-`z`, `0`-`9` and
/// `-`, not empty, with no `-` at either end. Datadog documents no id format,
/// but the planner compares ids as exact strings, so a variant of another
/// rule's id (padded, upper case, a list, a path) must never reach a
/// `DELETE`; a refused id only leaves a copy behind.
fn is_retirable_rule_id(id: &str) -> bool {
    (1..=64).contains(&id.len())
        && id
            .bytes()
            .all(|byte| matches!(byte, b'a'..=b'z' | b'0'..=b'9' | b'-'))
        && !id.starts_with('-')
        && !id.ends_with('-')
}

/// The org's listings a run took, one a tenant, by name and base URL (#3433).
/// A listing settles a create, or a `404`, only when it was begun after it
/// ([`Listings::after`](crate::deploy::listing::Listings::after)): one begun
/// earlier may miss the rule the create made, and sending it once more would
/// make two.
#[derive(Default)]
pub struct Listings(crate::deploy::listing::Listings<listed::Held>);

impl std::fmt::Debug for Listings {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Listings").finish_non_exhaustive()
    }
}

// ---------------------------------------------------------------------------
// The comparison (RFC §8.2).
// ---------------------------------------------------------------------------

/// Whether a value is what Datadog answers for a property left out: `false`,
/// an empty list, text or object, or null.
fn default_like(value: &Json) -> bool {
    match value {
        Json::Null | Json::Bool(false) | Json::Int(0) => true,
        Json::Float(number) => *number == 0.0,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(fields) => fields.is_empty(),
        _ => false,
    }
}

/// Whether two numbers, or two values, are the same.
fn same_scalar(ours: &Json, theirs: &Json) -> bool {
    match (ours, theirs) {
        (Json::Int(a), Json::Float(b)) | (Json::Float(b), Json::Int(a)) => {
            #[expect(
                clippy::cast_precision_loss,
                reason = "the API's numbers are small: windows, durations, tolerances"
            )]
            let a = *a as f64;
            (a - b).abs() < f64::EPSILON
        }
        (Json::Str(a), Json::Str(b)) => a.trim_end() == b.trim_end(),
        _ => ours == theirs,
    }
}

/// Whether the rule's value covers ours: an object's keys are ours (a key
/// we leave out is not compared, one Datadog leaves out equals our
/// default), a list's items are in order.
fn covers(ours: &Json, theirs: Option<&Json>) -> bool {
    let Some(theirs) = theirs.filter(|value| !value.is_null()) else {
        return default_like(ours);
    };
    match (ours, theirs) {
        (Json::Object(ours), Json::Object(theirs)) => ours
            .iter()
            .all(|(key, value)| covers(value, theirs.get(key))),
        (Json::Array(ours), Json::Array(theirs)) => {
            ours.len() == theirs.len()
                && ours
                    .iter()
                    .zip(theirs)
                    .all(|(ours, theirs)| covers(ours, Some(theirs)))
        }
        _ => same_scalar(ours, theirs),
    }
}

/// The tags of a value, as a set.
fn tag_set(value: Option<&Json>) -> std::collections::BTreeSet<String> {
    match value {
        Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
        _ => std::collections::BTreeSet::new(),
    }
}

/// The properties opentide owns ([`OWNED`]) whose value on the tenant's rule
/// differs from the compiled body, in [`OWNED`]'s order: empty when the rule
/// is unchanged. Tags are a set; queries and cases keep their order; a
/// property the body leaves out equals Datadog's default, and what the
/// answer adds (`id`, `version`, `defaultTags`, …) is not compared. An
/// anomaly rule's `evaluationWindow` is not compared either: Datadog stores
/// 1800 on every anomaly rule it creates, whatever was sent, and an older
/// rule keeps its own (#3409), so comparing it would update the rule on
/// every deploy. A third-party rule's `queries` and `cases` are Datadog's,
/// derived from its `thirdPartyCases` (RFC 0031), and not compared.
pub fn differences(compiled: &Json, stored: &Object) -> Vec<&'static str> {
    let (compiled, third_party) = compared(compiled);
    let compiled = &compiled;
    OWNED
        .iter()
        .copied()
        .filter(|key| !(third_party && matches!(*key, "queries" | "cases")))
        .filter(|key| {
            let ours = compiled.get(key);
            let theirs = stored.get(*key);
            if *key == "tags" {
                return tag_set(ours) != tag_set(theirs);
            }
            match ours {
                Some(ours) => !covers(ours, theirs),
                None => theirs.is_some_and(|theirs| !default_like(theirs)),
            }
        })
        .collect()
}

/// The compiled body as [`differences`] reads it: Datadog's defaults written
/// in ([`with_defaults`]), an anomaly rule without its `evaluationWindow`,
/// and whether the rule is a third-party rule (whose `queries` and `cases`
/// are Datadog's).
fn compared(compiled: &Json) -> (Json, bool) {
    let mut compiled = with_defaults(compiled);
    let method = compiled
        .get("options")
        .and_then(|options| options.get("detectionMethod"))
        .and_then(Json::as_str)
        .map(str::to_owned);
    if method.as_deref() == Some("anomaly_detection")
        && let Some(Json::Object(options)) = compiled.get_mut("options")
    {
        options.shift_remove("evaluationWindow");
    }
    (compiled, method.as_deref() == Some("third_party"))
}

/// The deploy's unchanged check (RFC 0031 section 8.2): the owned properties
/// a deploy would send because the tenant's rule (`stored`) differs, empty
/// when the deploy skips the write. A DISABLEMENT compares `isEnabled` alone:
/// the rule is turned off and nothing else. Any other rule is
/// [`differences`] of the compiled `body`.
///
/// The deploy calls this before it writes, and `opentide drift` calls the
/// same function for its verdict ([`crate::connector::Audit::of`]).
pub fn unchanged_check(body: &Json, disable: bool, stored: &Object) -> Vec<&'static str> {
    if disable {
        if stored.get("isEnabled") == Some(&Json::Bool(false)) {
            Vec::new()
        } else {
            vec!["isEnabled"]
        }
    } else {
        differences(body, stored)
    }
}

/// The fields [`unchanged_check`] rejects, each at its path with both values
/// ([`DRIFT`]): `opentide drift`'s explanation of a rule the deploy would
/// write. The expected side is the body as [`differences`] reads it
/// (`compared`); a DISABLEMENT expects `isEnabled: false` and nothing
/// else ([`DRIFT_DISABLED`]).
pub fn explain(body: &Json, disable: bool, stored: &Object) -> Vec<crate::drift::Difference> {
    let mut held = Json::Object(stored.clone());
    if disable {
        let mut expected = Object::new();
        expected.insert("isEnabled".into(), Json::Bool(false));
        return crate::drift::diff(&Json::Object(expected), &held, &DRIFT_DISABLED);
    }
    let (mut expected, third_party) = compared(body);
    if third_party {
        for key in ["queries", "cases"] {
            if let Json::Object(fields) = &mut expected {
                fields.shift_remove(key);
            }
            if let Json::Object(fields) = &mut held {
                fields.shift_remove(key);
            }
        }
    }
    crate::drift::diff(&expected, &held, &DRIFT)
}

// ---------------------------------------------------------------------------
// Deploy.
// ---------------------------------------------------------------------------

/// What a deploy does to the rule on the tenant.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq)]
pub struct RuleDeploy {
    /// What to do.
    pub action: Action,
    /// The compiled body (`compile_rule`).
    pub body: Json,
    /// Whether the block's status is a DISABLEMENT.
    pub disable: bool,
    /// Why deployment state cannot take a rule created again, when it cannot
    /// (`deployment_state_unpersisted`): the code and the message. A recorded
    /// rule the tenant lost is then not created again.
    pub recreate_refusal: Option<(&'static str, String)>,
    /// Whether the request names the rule's uuid, its tag (RFC 0041): a
    /// recorded rule found gone is then reported gone
    /// ([`RuleOutcome::gone`]) for the deployer to look up by its tag (row
    /// 3b). A request with none keeps the by-id answer: forgotten under a
    /// DISABLEMENT or a deletion, else created again
    /// ([`RULE_RECREATED`]) unless *recreate_refusal* says it cannot be.
    pub marked: bool,
}

/// What deployment state makes of a deploy: the one enum the by-id
/// connectors share (#2939).
pub use crate::deploy::outcome::IdChange;

/// A warning or an error a deploy raises, with its log fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    /// The code (`datadog_rule_invalid`).
    pub code: &'static str,
    /// What happened.
    pub message: String,
    /// More fields of the log line (`errors`, `detail`, `changed`).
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleOutcome {
    /// The deployment-state change.
    pub state: IdChange,
    /// What was done (`datadog_rule_created`, `_updated`, `_disabled`,
    /// `_deleted`, or `rule_unchanged`), with the rule id, and the properties an
    /// update changed.
    pub done: Option<(&'static str, String)>,
    /// The properties an update sent because they differed.
    pub changed: Vec<&'static str>,
    /// The calls made, in order (`GET`, `POST validation`, `PUT`, …), for the
    /// tests and the log.
    pub calls: Vec<&'static str>,
    /// Warnings raised.
    pub warnings: Vec<Event>,
    /// The rule's failure.
    pub failure: Option<Event>,
    /// The recorded rule an update was sent to is gone (a `404`, or
    /// `isDeleted`), and nothing was written: the deployer looks it up by its
    /// tag, then adopts a copy or creates it again
    /// ([`crate::deploy::adopt::Sent::Gone`]).
    pub gone: bool,
}

/// A failure that stops the tenant: its code and its text.
#[derive(Debug)]
pub struct TenantFailure {
    /// [`UNAUTHORIZED`], [`SITE`] or [`UNREACHABLE`].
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
                status: error.http_status(),
            },
            Failure::Api(error) => Self {
                code: UNREACHABLE,
                message: error.to_string(),
                error: None,
                status: Some(error.status),
            },
            Failure::RateLimited(message) => Self {
                code: RATE_LIMITED,
                message,
                error: None,
                status: Some(429),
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

/// The failure of a rule's request Datadog answered: a `400` is
/// [`RULE_INVALID`] with Datadog's `errors[]`.
fn failed(error: &ApiError) -> Event {
    if error.status == 400 {
        let mut event = Event::new(RULE_INVALID, error.to_string());
        if !error.errors.is_empty() {
            event = event.with(
                "errors",
                Json::Array(error.errors.iter().cloned().map(Json::Str).collect()).to_compact(),
            );
        }
        event
    } else {
        Event::new(REQUEST_FAILED, error.to_string())
    }
}

/// A rule's failure from a call: Datadog's answer or its rate limit fail the
/// rule (`Ok(Some)`); anything else stops the tenant (`Err`).
fn rule_failure(failure: Failure) -> Result<Event, Failure> {
    match failure {
        Failure::Api(error) => Ok(failed(&error)),
        Failure::RateLimited(message) => Ok(Event::new(RATE_LIMITED, message)),
        other => Err(other),
    }
}

/// Deploys one rule. A rule's failure is in the outcome; an `Err` stops the
/// tenant: a refused key, no answer to a request other than a create.
pub async fn deploy_rule(
    session: &Session<'_>,
    rule: &RuleDeploy,
) -> Result<RuleOutcome, TenantFailure> {
    deploy_rule_with(session, rule, &Listings::default()).await
}

/// [`deploy_rule`], an unconfirmed create looked for in *listings* (the
/// run's).
pub async fn deploy_rule_with(
    session: &Session<'_>,
    rule: &RuleDeploy,
    listings: &Listings,
) -> Result<RuleOutcome, TenantFailure> {
    let key = listing_key(session);
    let at = session.place();
    let org = session.org(&at, listings, &key);
    deploy::alone(&org, rule).await.map_err(TenantFailure::of)
}

/// Whether *rule* holds third-party cases.
fn holds_third_party_cases(rule: &Json) -> bool {
    matches!(rule.get("thirdPartyCases"), Some(Json::Array(cases)) if !cases.is_empty())
}

/// The rule *uuid*'s `opentide_uuid:<uuid>` tag, as compile writes it.
#[must_use]
pub fn marker(uuid: &str) -> String {
    deploy::marker(uuid)
}

/// The key of *session*'s tenant in [`Listings`].
fn listing_key(session: &Session<'_>) -> String {
    format!("{}\n{}", session.tenant(), session.base())
}

// ---------------------------------------------------------------------------
// Validation of a rule (`validate query --live` on a block).
// ---------------------------------------------------------------------------

/// `POST /rules/validation` with a block's compiled body: Datadog's
/// `errors[]` are the check's errors (`datadog_rule_invalid`).
///
/// # Errors
///
/// A refused key ([`ConnectorError::Authentication`]), or a tenant that does
/// not answer.
pub async fn check_rule(session: &Session<'_>, body: &Json) -> Result<LiveCheck, ConnectorError> {
    let tenant = session.tenant().to_owned();
    match session.validate_rule(body).await {
        Ok(()) => Ok(LiveCheck::default()),
        Err(Failure::Api(error)) if error.status == 400 => Ok(LiveCheck {
            errors: if error.errors.is_empty() {
                vec![format!("{RULE_INVALID}: {}", error.detail)]
            } else {
                error
                    .errors
                    .iter()
                    .map(|error| format!("{RULE_INVALID}: {error}"))
                    .collect()
            },
            ..LiveCheck::default()
        }),
        // Any other answer, or a rate limit that outlasts the waits, fails
        // this rule only, never a pass.
        Err(Failure::Api(error)) => Ok(LiveCheck {
            errors: vec![format!("{REQUEST_FAILED}: {error}")],
            ..LiveCheck::default()
        }),
        Err(Failure::RateLimited(message)) => Ok(LiveCheck {
            errors: vec![format!("{RATE_LIMITED}: {message}")],
            ..LiveCheck::default()
        }),
        Err(failure) => Err(connector_error(failure, &tenant, "validate the rule")),
    }
}

/// A [`Failure`] as the live check and the query runner report it.
fn connector_error(failure: Failure, tenant: &str, what: &str) -> ConnectorError {
    match failure {
        Failure::Tenant(error) if error.code == UNAUTHORIZED => {
            ConnectorError::authentication(PLATFORM, tenant, error.http_status(), error.to_string())
        }
        Failure::Tenant(error) => ConnectorError::refused(
            PLATFORM,
            tenant,
            error.http_status(),
            error.to_string(),
            None,
        ),
        Failure::Api(error) => ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(error.status),
            format!(
                "Datadog could not {what} on {tenant} (HTTP {})",
                error.status
            ),
            Some(error.detail),
        ),
        Failure::RateLimited(message) => ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(429),
            format!("{RATE_LIMITED}: {message}"),
            None,
        ),
        Failure::NoAnswer(error) => error,
    }
}

// ---------------------------------------------------------------------------
// Logs Search: the query runner and the live check of a search.
// ---------------------------------------------------------------------------

/// A Logs Search page: its events, and the cursor of the next page.
#[derive(Default, Deserialize)]
struct Page {
    /// Each event that is an object (the rest hold no row).
    #[serde(default, deserialize_with = "lenient")]
    data: Vec<Lenient<Option<Obj<LogEvent>>>>,
    #[serde(default, deserialize_with = "object")]
    meta: Meta,
}

/// One event of a [`Page`].
#[derive(Default, Deserialize)]
struct LogEvent {
    #[serde(default)]
    id: Member,
    #[serde(default, deserialize_with = "object_or_none")]
    attributes: Option<Object>,
}

/// The `meta` of a [`Page`].
#[derive(Default, Deserialize)]
struct Meta {
    #[serde(default, deserialize_with = "object")]
    page: Cursor,
}

/// The `meta.page` of a [`Page`].
#[derive(Default, Deserialize)]
struct Cursor {
    #[serde(default, deserialize_with = "lenient")]
    after: Option<String>,
}

/// The rows of a Logs Search page: each event's attributes, flattened, its
/// nested `attributes` (the log's own) under their names; and the cursor of
/// the next page.
fn page_rows(page: &Page) -> (Vec<Row>, Option<String>) {
    let rows = page
        .data
        .iter()
        .filter_map(|event| event.0.as_ref())
        .filter_map(|Obj(event)| {
            let attributes = event.attributes.as_ref()?;
            let mut row = Row::new();
            if let Some(id) = event.id.get() {
                row.insert("id".into(), id.clone());
            }
            for (key, value) in attributes {
                match (key.as_str(), value) {
                    ("attributes", Json::Object(inner)) => {
                        for (name, value) in flatten(inner) {
                            row.insert(format!("@{name}"), value);
                        }
                    }
                    _ => {
                        row.insert(key.clone(), value.clone());
                    }
                }
            }
            Some(row)
        })
        .collect();
    let cursor = page
        .meta
        .page
        .after
        .clone()
        .filter(|cursor| !cursor.is_empty());
    (rows, cursor)
}

/// One Logs Search page, or why it has none. A `400` refuses the
/// query with Datadog's message.
async fn search(
    session: &Session<'_>,
    body: &Json,
    timeout: Duration,
) -> Result<(Page, Completeness), ConnectorError> {
    let tenant = session.tenant().to_owned();
    let refused = |status: u16, message: String, detail: Option<String>| {
        ConnectorError::refused(PLATFORM, &tenant, Some(status), message, detail)
    };
    let reply = match session.search(body, Some(timeout)).await {
        Ok(reply) => reply,
        Err(failure) => return Err(connector_error(failure, &tenant, "run the search")),
    };
    let action = format!("POST {LOGS_SEARCH_PATH}");
    match reply.answer.status {
        200 => {
            let page = reply.answer.read::<Page>().ok_or_else(|| {
                crate::completeness::not_understood(
                    PLATFORM,
                    &tenant,
                    format!("Datadog did not answer the search with JSON on {tenant}"),
                    None,
                )
            })?;
            let said = crate::completeness::listing(
                &reply.answer.body,
                "/data",
                serde_json::Value::is_object,
            )
            .filter(|said| crate::completeness::datadog_cursor(said).is_some())
            .ok_or_else(|| crate::completeness::unanswered(PLATFORM, &tenant, "Datadog"))?;
            Ok((page, crate::completeness::datadog(&said)))
        }
        400 => Err(refused(
            400,
            format!("Datadog refused the query on {tenant}"),
            Some(api_error(&action, &reply.answer).detail),
        )),
        status => Err(refused(
            status,
            format!("Datadog answered HTTP {status} to the search on {tenant}"),
            Some(api_error(&action, &reply.answer).detail),
        )),
    }
}

/// Runs `request` through Logs Search: pages by `meta.page.after` until it
/// holds one event more than the limit (so a cut search reads `truncated`),
/// whatever the limit at most [`MAX_QUERY_LIMIT`]` + 1`, the cap `opentide
/// query --limit` and the SDK share with every platform (#3416). `--index`
/// names the indexes.
///
/// [`MAX_QUERY_LIMIT`]: crate::connector::MAX_QUERY_LIMIT
///
/// # Errors
///
/// A query Datadog refuses, a refused key, a tenant that does not answer.
pub async fn run_query(
    session: &Session<'_>,
    request: &QueryRequest,
) -> Result<QueryOutcome, ConnectorError> {
    let limit = request.limit.min(crate::connector::MAX_QUERY_LIMIT);
    let wanted = limit.saturating_add(1);
    let mut rows: Vec<Row> = Vec::new();
    // Read on only after a page that brought rows, while fewer than `wanted`
    // are held (`paging::Rows`, proved): at most `wanted` pages, whatever
    // the cursor says.
    let mut pager = crate::paging::Rows::new(wanted);
    let mut seen = crate::paging::Seen::new();
    let mut cursor: Option<String> = None;
    // Partial when any page read says so.
    let mut completeness = Completeness::Complete;
    loop {
        let body = search_body(
            &request.text,
            request.window.start,
            request.window.end,
            pager.left(),
            &request.index,
            cursor.as_deref(),
        );
        let (read, said) = search(session, &body, request.timeout).await?;
        if !said.is_complete() {
            completeness = said;
        }
        let (page, next) = page_rows(&read);
        // An event is held once by its `id` (`paging::Seen`, proved: an id
        // is new once): one the cursor brings again is dropped.
        let mut brought = 0;
        for row in page {
            let fresh = match row.get("id") {
                Some(Json::Str(id)) => {
                    let fresh;
                    (seen, fresh) = seen.first_time(id.clone());
                    fresh
                }
                _ => true,
            };
            if fresh {
                rows.push(row);
                brought += 1;
            }
        }
        match next {
            Some(next) if pager.page(brought, true, false).1 => cursor = Some(next),
            _ => break,
        }
    }
    let shown: Vec<Row> = rows.iter().take(limit).cloned().collect();
    let mut warnings = Vec::new();
    let completeness = completeness.warn(&mut warnings);
    Ok(QueryOutcome {
        columns: columns_of(&shown),
        truncated: rows.len() > shown.len(),
        rows: shown,
        completeness,
        warnings,
        vendor_query_id: None,
        sent: None,
        language: Some("datadog".to_owned()),
    })
}

/// One event over the request's window: whether Logs Search accepts the
/// query (profile `search`, RFC §8.2). A `200` passes, a `400` refuses the
/// query with Datadog's message.
///
/// # Errors
///
/// As [`run_query`].
pub async fn check_query(
    session: &Session<'_>,
    request: &QueryRequest,
) -> Result<LiveCheck, ConnectorError> {
    let body = search_body(
        &request.text,
        request.window.start,
        request.window.end,
        1,
        &request.index,
        None,
    );
    let (page, completeness) = search(session, &body, request.timeout).await?;
    let (rows, _) = page_rows(&page);
    Ok(LiveCheck {
        result: Some(QueryOutcome {
            columns: columns_of(&rows),
            rows,
            truncated: false,
            completeness,
            warnings: Vec::new(),
            vendor_query_id: None,
            sent: None,
            language: Some("datadog".to_owned()),
        }),
        ..LiveCheck::default()
    })
}

/// The window a search is checked over: the minute before `end`.
pub fn check_window(end: jiff::Timestamp) -> crate::connector::TimeWindow {
    let start = end
        .checked_sub(jiff::SignedDuration::from_mins(
            opentide_compile::datadog::LIVE_WINDOW_MINUTES,
        ))
        .unwrap_or(end);
    crate::connector::TimeWindow { start, end }
}

// ---------------------------------------------------------------------------
// The platform.
// ---------------------------------------------------------------------------

/// The platform: a deployer, a prober, a live validator and a query runner.
pub struct Datadog {
    clock: Arc<dyn Clock>,
    /// The org's listings of the run, by tenant (#3433).
    listings: Listings,
    /// The custom rules `opentide drift` listed to tell a rule that is gone
    /// from a route's `404`: one listing per tenant per run, cleared by
    /// [`Auditor::begin_run`](crate::connector::Auditor::begin_run).
    audit_lists: std::sync::Mutex<AuditLists>,
    /// The read-only backtester (`opentide backtest`), paced for this process.
    backtest: crate::backtest::datadog::DatadogBacktest,
}

/// [`Datadog::audit_lists`]: each tenant's (by name) behind a lock a read
/// holds while it asks the tenant, so two audits of one tenant list it once.
/// `None` until read; a failure is kept as the listing.
type AuditLists = std::collections::BTreeMap<
    String,
    Arc<tokio::sync::Mutex<Option<Result<Arc<Vec<Listed>>, crate::connector::AuditError>>>>,
>;

impl std::fmt::Debug for Datadog {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Datadog").finish_non_exhaustive()
    }
}

impl Default for Datadog {
    fn default() -> Self {
        Self::with_clock(Arc::new(SystemClock::default()))
    }
}

impl Datadog {
    /// The platform, waiting on tokio's clock.
    pub fn new() -> Self {
        Self::default()
    }

    /// The platform, waiting on `clock` (a test's).
    pub fn with_clock(clock: Arc<dyn Clock>) -> Self {
        Self {
            backtest: crate::backtest::datadog::DatadogBacktest::new(Arc::clone(&clock)),
            clock,
            listings: Listings::default(),
            audit_lists: std::sync::Mutex::default(),
        }
    }

    /// The tenant's key in [`Listings`], once its keys and site resolve.
    ///
    /// # Errors
    ///
    /// The tenant's failure to resolve them.
    fn opened(&self, cx: TenantContext<'_>) -> Result<String, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        match self.session(cx) {
            Ok(session) => Ok(listing_key(&session)),
            Err(Failure::NoAnswer(error)) => Err(error),
            Err(failure) => Err(TenantFailure::of(failure).into_error(&tenant)),
        }
    }

    /// A session for `cx`.
    ///
    /// # Errors
    ///
    /// As [`Session::new`].
    pub fn session<'a>(&self, cx: TenantContext<'a>) -> Result<Session<'a>, Failure> {
        Session::new(cx, Arc::clone(&self.clock))
    }

    fn connected<'a>(&self, cx: TenantContext<'a>) -> Result<Session<'a>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        self.session(cx)
            .map_err(|failure| connector_error(failure, &tenant, "connect"))
    }
}

impl Prober for Datadog {
    /// `GET /security_monitoring/rules?page[size]=1`, a read that changes
    /// nothing. A refused key is `authentication_failed`; any other non-2xx
    /// answer is `tenant_refused`.
    fn probe<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        crate::connector::probing(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let session = self.connected(cx)?;
            let status = match session
                .request(
                    &crate::transport::Method::GET,
                    &format!("{RULES_PATH}?page%5Bsize%5D=1"),
                    None,
                    None,
                )
                .await
            {
                Ok(reply) => reply.answer.status,
                Err(failure) => return Err(connector_error(failure, tenant, "list the rules")),
            };
            crate::connector::probe_verdict(PLATFORM, tenant, "listing the detection rules", status)
        })
    }
}

impl Deployer for Datadog {
    /// The tenant's keys and its site, resolved once before its first rule.
    fn open<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        crate::connector::opening(async move { self.opened(cx).map(|_| ()) })
    }

    /// [`open`](Deployer::open), and the run's start on the tenant: the
    /// listings an earlier run took there, and their failures, are forgotten,
    /// so a lookup by tag reads the tenant as it is now (RFC 0041).
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<crate::connector::TenantState, DeployError>> {
        Box::pin(async move {
            let mut key = String::new();
            crate::connector::opening(async {
                key = self.opened(cx)?;
                Ok(())
            })
            .await?;
            self.listings.0.invalidate(&key);
            Ok(crate::connector::TenantState::none())
        })
    }

    /// One rule from the compiled body: a disable turns the
    /// rule off, a
    /// delete takes no body. What was done is the outcome's event
    /// (`datadog_rule_created`, `_updated`, `_disabled`, `_deleted`,
    /// or `rule_unchanged`, with its `rule_id`). A rule Datadog refuses fails with its
    /// own code ([`RULE_INVALID`], [`RULE_DEFAULT`], [`RATE_LIMITED`], …); a
    /// refused key or no answer fails the tenant.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let session = match self.session(cx) {
                Ok(session) => session,
                Err(Failure::NoAnswer(error)) => return Err(DeployError::from(error)),
                Err(failure) => return Err(tenant_error(tenant, TenantFailure::of(failure))),
            };
            let (at, key) = (session.place(), listing_key(&session));
            let ask = Ask::of(request);
            let rule = Rule {
                codes: &ADOPTION,
                tenant,
                request,
                ask: &ask,
            };
            deploy::deploy(&session.org(&at, &self.listings, &key), rule).await
        })
    }

    /// A pull request's staging copy, deleted once its ownership is checked
    /// (deployment-state "The ownership check", datadog-1.0 "Retiring a closed
    /// pull request").
    ///
    /// The id is used exactly as given: one that is not 1 to 64 of `a`-`z`,
    /// `0`-`9` and `-`, with no `-` at either end, is [`Retired::Left`], with
    /// nothing sent. The rule is read by its id
    /// (`GET /api/v2/security_monitoring/rules/{id}`): one read
    /// `isDeleted: true`, or a `404` once the org's listing lacks the id
    /// (a route answers `404` too, #3849), is [`Retired::Gone`], with no
    /// `DELETE`. A rule read `isDefault: true` is [`Retired::Left`]: a
    /// default rule is never deleted. So is one whose
    /// `tags` do not hold the rule's `opentide_uuid:<uuid>` tag
    /// ([`marker`]), except for a `displaced` copy
    /// ([`StagedDelete::displaced`]). Then the `DELETE`, whose `404` is
    /// confirmed the same way: [`Retired::Gone`], or [`Retired::Deleted`]
    /// when it answered a `DELETE` whose earlier copy may have run. A copy deleted or gone leaves the run's
    /// listing, so a later adoption in the run never finds it.
    ///
    /// # Errors
    ///
    /// A read that fails or answers another rule, a `404` the listing does
    /// not confirm, or a `DELETE` Datadog refuses, is the rule's failure ([`RULE_INVALID`] for a `400`,
    /// [`RATE_LIMITED`], else [`REQUEST_FAILED`]): nothing is deleted on a
    /// failed read. A refused key (`401`, `403`) or no answer stops the
    /// tenant.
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

/// A staging delete's failure on rule *id*: the rule's, or, for a refused
/// key or no answer, the tenant's.
fn retire_failed(tenant: &str, id: &str, failure: Failure) -> DeployError {
    let status = match &failure {
        Failure::Api(error) => Some(error.status),
        Failure::RateLimited(_) => Some(429),
        Failure::Tenant(_) | Failure::NoAnswer(_) => None,
    };
    let event = match rule_failure(failure) {
        Ok(event) => event,
        Err(failure) => return tenant_error(tenant, TenantFailure::of(failure)),
    };
    let mut failure = DeployFailure::new(
        event.code,
        format!(
            "{}; rule {id} of tenant {tenant:?} is left for the next run",
            event.message
        ),
    )
    .with_field("platform", PLATFORM)
    .with_field("tenant", tenant);
    if let Some(status) = status {
        failure = failure.with_status(status);
    }
    for (key, value) in event.fields {
        failure = failure.with_field(key, value);
    }
    DeployError::rule(failure)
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

impl Datadog {
    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let id = request.id();
        if !is_retirable_rule_id(id) {
            return Ok(Retired::Left(format!(
                "{id:?} is not a Datadog rule id opentide retires (at most 64 of a-z, 0-9 and \
                 -, with no - at either end)"
            )));
        }
        let failed = |failure: Failure| retire_failed(tenant, id, failure);
        let session = match self.session(cx) {
            Ok(session) => session,
            Err(Failure::NoAnswer(error)) => return Err(DeployError::from(error)),
            Err(failure) => return Err(tenant_error(tenant, TenantFailure::of(failure))),
        };
        let (at, key) = (session.place(), listing_key(&session));
        let copy = Staged {
            id,
            uuid: request.uuid(),
            marked: request.marker_required(),
            clearance: request.cleared(),
        };
        let org = session.org(&at, &self.listings, &key);
        let left = |why: String| Ok(Retired::Left(why));
        match deploy::retire(&org, &copy).await {
            Ok(Cleaned::Absent) => Ok(Retired::Gone),
            Ok(Cleaned::Deleted) => Ok(Retired::Deleted),
            Ok(Cleaned::Default) => left(format!(
                "Datadog rule {id} is a default rule (isDefault: true), which opentide never \
                 deletes"
            )),
            Ok(Cleaned::Unmarked) => left(format!(
                "Datadog rule {id} does not carry the marker of its rule, the tag {}",
                marker(request.uuid())
            )),
            Ok(Cleaned::Kept(why)) => left(crate::connector::refused_delete(
                &format!("Datadog rule {id}"),
                tenant,
                why,
            )),
            Err(Unclean::Failed(failure)) => Err(failed(failure)),
            // A `404`, which a route answers too, is gone only once the org's
            // listing lacks the id, as a deploy confirms one (#3849).
            Err(Unclean::Unsure(verb, shown)) => Err(failed(
                ApiError::new(
                    format!("{verb} {}", deploy::path_of(&org, id)),
                    404,
                    format!(
                        "HTTP 404, which a route answers too, so Datadog rule {id} is not known \
                         gone: {shown}"
                    ),
                )
                .into(),
            )),
        }
    }
}

impl LiveValidator for Datadog {
    /// A search (profile `search`: a `.datadog` file, a hunt), checked by
    /// Logs Search. A block's rule is validated whole ([`check_rule`]).
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move { check_query(&self.connected(cx)?, request).await })
    }
}

impl QueryRunner for Datadog {
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move { run_query(&self.connected(cx)?, request).await })
    }
}

impl Platform for Datadog {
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

    /// A rule with no recorded id is looked up by its `opentide:<uuid>` tag
    /// before a create (datadog-1.0, Pull-request staging).
    fn adopts_by_marker(&self) -> bool {
        true
    }
}

/// What Datadog does to a rule between the write and the read, as
/// [`differences`] reads it (`opentide drift`'s explanation): only the
/// members opentide owns ([`OWNED`]) are compared, tags as a set, a member
/// Datadog leaves out (or answers `null`) equals its zero value, a string's
/// trailing whitespace is Datadog's, and what Datadog adds inside a member
/// (`hasOptionalGroupByFields`, ...) is never a difference, since an update
/// sends the member whole.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: Some(&OWNED),
    server: &[],
    report_added: false,
    default: drift_default,
    omitted: drift_default,
    required: &[],
    null_is_absent: true,
    empties_equal: false,
    false_is_empty: true,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &["tags"],
    trim_end: true,
    final_newlines: &[],
    kept: &[],
    // A message carries the notification handles (`@slack-...`, an address,
    // a pager service) of whoever edited it: a report says only that it
    // changed.
    secrets: &["message"],
};

/// What a DISABLEMENT compares: `isEnabled`, which the tenant always answers.
pub const DRIFT_DISABLED: crate::drift::Profile = crate::drift::Profile {
    owned: Some(&["isEnabled"]),
    required: &["isEnabled"],
    ..DRIFT
};

/// [`DRIFT`]'s defaults: Datadog's zero values ([`default_like`]).
fn drift_default(_: &str, value: &Json) -> bool {
    default_like(value)
}

/// What a failed call is, by its class and status alone.
fn audit_error(failure: Failure) -> crate::connector::AuditError {
    use crate::connector::{AuditError, AuditFailure};
    match failure {
        Failure::NoAnswer(error) => AuditError::of(&error),
        Failure::Tenant(error) if error.code == UNAUTHORIZED => AuditError {
            code: None,
            class: AuditFailure::Authentication,
            status: error.http_status(),
        },
        Failure::Tenant(_) => AuditError::new(AuditFailure::Setup),
        // Datadog's `404` body does not name the rule id (its public API
        // reference gives only `{"errors": [...]}`), so a rule that is gone
        // reads like a wrong site or path: the route's, never `missing`.
        Failure::Api(error) if error.status == 404 => {
            AuditError::with_status(AuditFailure::Route, 404)
        }
        Failure::Api(error) => AuditError::answered(error.status),
        Failure::RateLimited(_) => AuditError::with_status(AuditFailure::Unavailable, 429),
    }
}

impl Datadog {
    /// Whether the org's custom rules, listed once per tenant for the run,
    /// hold `rule_id`. A listing that did not complete is its error for every
    /// rule, never an absence.
    async fn lists(
        &self,
        session: &Session<'_>,
        tenant: &str,
        rule_id: &str,
    ) -> Result<bool, crate::connector::AuditError> {
        let slot = Arc::clone(
            self.audit_lists
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .entry(tenant.to_owned())
                .or_default(),
        );
        let mut listing = slot.lock().await;
        if listing.is_none() {
            *listing = Some(session.list_rules().await.map(Arc::new).map_err(|failure| {
                let error = audit_error(failure);
                if error.stops_the_tenant() {
                    error
                } else {
                    // A listing that cannot be read proves nothing:
                    // the `404` stays the route's.
                    crate::connector::AuditError::with_status(
                        crate::connector::AuditFailure::Route,
                        404,
                    )
                }
            }));
        }
        match listing.as_ref() {
            Some(Ok(rules)) => Ok(rules.iter().any(|listed| listed.id == rule_id)),
            Some(Err(error)) => Err(*error),
            None => Err(crate::connector::AuditError::new(
                crate::connector::AuditFailure::Crashed,
            )),
        }
    }
}

impl crate::connector::Auditor for Datadog {
    /// Forgets every listing: a run never answers with an older run's.
    fn begin_run(&self) {
        self.audit_lists
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
    }

    /// `GET /security_monitoring/rules/{id}`, the read a deploy makes before
    /// it updates, and the verdict of the deploy's own check
    /// ([`unchanged_check`]), the DISABLEMENT case included. [`explain`]
    /// lists the fields that differ. `isDeleted: true` is a rule that is
    /// gone. Datadog's `404` body does not name the rule (its API reference
    /// gives only `{"errors": [...]}`), so a `404` proves nothing alone: the
    /// org's custom rules are listed (once per tenant per run) and the rule
    /// is gone only when that complete listing lacks its id. A listing that
    /// holds it, or that fails, leaves the `404` the route's (`not_reached`).
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        Box::pin(async move {
            let session = self.session(cx).map_err(audit_error)?;
            let held = match session.read_rule(&request.rule_id, false).await {
                Ok(held) => held.map(Json::Object),
                Err(Failure::Api(error)) if error.status == 404 => {
                    let tenant = cx.tenant.label.tenant.as_str();
                    if self.lists(&session, tenant, &request.rule_id).await? {
                        return Err(crate::connector::AuditError::with_status(
                            crate::connector::AuditFailure::Route,
                            404,
                        ));
                    }
                    None
                }
                Err(failure) => return Err(audit_error(failure)),
            };
            Ok(audit_held(request, held.as_ref()))
        })
    }
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has
/// none): [`unchanged_check`] decides, [`explain`] lists the fields. A rule
/// expected disabled that the tenant does not hold is in sync: Datadog's
/// disable creates nothing for a rule it does not find (`gone`: a warning and
/// the binding forgotten).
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
            held.as_object().is_none_or(|stored| {
                let body = crate::drift::resolve_placeholders(&request.body, held);
                !unchanged_check(&body, request.disabled, stored).is_empty()
            })
        },
        |held| {
            held.as_object().map_or_else(Vec::new, |stored| {
                let body = crate::drift::resolve_placeholders(&request.body, held);
                explain(&body, request.disabled, stored)
            })
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::deploy::listed::Next;

    /// A page of one *rule*, and the total 7.
    fn page_of(rule: &str) -> Answer {
        answer(
            200,
            &format!(r#"{{"data": [{rule}], "meta": {{"page": {{"total_count": 7}}}}}}"#),
        )
    }

    #[test]
    fn a_listing_keeps_the_custom_rules_with_an_id() {
        let read = |rule: &str| {
            let page = read::listed_page(&page_of(rule).json()?)?;
            assert_eq!((page.next, page.total), (Next::End, Some(7)), "{rule}");
            let rules = page.rules.into_iter().map(|rule| (rule.id, rule.uuids));
            Some((rules.collect::<Vec<_>>(), page.others))
        };
        let one = |tags: &[&str]| {
            let tags = tags.iter().map(|tag| (*tag).to_owned()).collect();
            Some((vec![("a".to_owned(), tags)], Vec::new()))
        };
        assert_eq!(
            read(r#"{"id": " a ", "tags": [" x:1", 3, "opentide_uuid:u"]}"#),
            one(&["x:1", "opentide_uuid:u"])
        );
        for untagged in [
            r#"{"id": "a"}"#,
            r#"{"id": "a", "tags": null}"#,
            r#"{"id": "a", "isDefault": false, "isDeleted": false}"#,
        ] {
            assert_eq!(read(untagged), one(&[]), "{untagged}");
        }
        for left_out in [
            r#"{"id": "a", "isDefault": true}"#,
            r#"{"id": "a", "isDeleted": true}"#,
        ] {
            // The total counts it too.
            let expected = Some((Vec::new(), vec!["a".to_owned()]));
            assert_eq!(read(left_out), expected, "{left_out}");
        }
    }

    #[test]
    fn a_page_that_cannot_be_read_says_why() {
        for (rule, why) in [
            (r#"{"id": " "}"#, "a listed rule has no id"),
            (r#"{"tags": []}"#, "a listed rule has no id"),
            (r#"{"isDefault": true}"#, "a listed rule has no id"),
            (r#"["a"]"#, "a listed rule is not an object"),
            (
                r#"{"id": "a", "tags": "x:1"}"#,
                "a listed rule's tags are not a list",
            ),
        ] {
            let page = page_of(rule);
            assert_eq!(read::listed_page(&page.json().unwrap()), None, "{rule}");
            assert_eq!(not_a_listing(&page), why, "{rule}");
        }
        for (body, why) in [
            ("x", "the answer is not a list of rules"),
            (r#"{"data": {}}"#, "the answer is not a list of rules"),
            (
                r#"{"data": [], "meta": {"page": {"total_count": -1}}}"#,
                "the answer has no meta.page.total_count to end the listing on",
            ),
        ] {
            assert_eq!(not_a_listing(&answer(200, body)), why, "{body}");
        }
    }

    #[test]
    fn a_full_page_goes_on_until_the_total() {
        let rules: Vec<String> = (0..LISTING_PAGE)
            .map(|n| format!(r#"{{"id":"{n}"}}"#))
            .collect();
        let page = read::listed_page(&page_of(&rules.join(",")).json().unwrap()).unwrap();
        assert_eq!(page.next, Next::Counted);
    }

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap_or(Json::Null)
    }

    fn object(text: &str) -> Object {
        match json(text) {
            Json::Object(fields) => fields,
            _ => Object::new(),
        }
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

    /// What `api_error` makes of a body: its entries, and its detail.
    fn refusal(body: &str) -> (Vec<String>, String) {
        let error = api_error("a", &answer(400, body));
        (error.errors, error.detail)
    }

    #[test]
    fn an_errors_entry_is_its_detail_title_or_message_else_its_json() {
        let entries = |errors: &str| refusal(&format!(r#"{{"errors":{errors}}}"#)).0;
        assert_eq!(
            entries(r#"["a","b"]"#),
            ["a", "b"],
            "strings are the entries"
        );
        for (entry, expected) in [
            (r#"{"detail":"d","title":"t","message":"m"}"#, "d"),
            (r#"{"detail":"","title":"t","message":"m"}"#, "t"),
            (r#"{"detail":null,"title":[],"message":"m"}"#, "m"),
            (r#"{"detail":7}"#, "7"),
            (r#"{"detail":["a",1]}"#, r#"["a",1]"#),
            (r#"{"detail":{"a":1},"title":"t"}"#, r#"{"a":1}"#),
            (r#"{"code":5}"#, r#"{"code":5}"#),
            (
                r#"{"detail":"","title":null}"#,
                r#"{"detail":"","title":null}"#,
            ),
            ("7", "7"),
            ("true", "true"),
            ("[1,2]", "[1,2]"),
        ] {
            assert_eq!(entries(&format!("[{entry}]")), [expected], "{entry}");
        }
        // An entry with no text is no entry.
        assert_eq!(entries(r#"["", "  ", "a", {}]"#), ["a", "{}"]);
        assert_eq!(entries(r#"[null]"#), ["null"]);
    }

    #[test]
    fn a_refusal_without_entries_says_the_body() {
        for body in [
            r#"{"errors":"x"}"#,
            r#"{"errors":{}}"#,
            r#"{"errors":null}"#,
            r#"{"errors":[]}"#,
            r#"{"errors":["",""]}"#,
            r#"{"message":"m"}"#,
            "[1]",
            "null",
            "7",
            r#""x""#,
        ] {
            assert_eq!(refusal(body), (Vec::new(), body.to_owned()), "{body}");
        }
        let (entries, detail) = refusal(r#"{"errors":["a",{"title":"t"}]}"#);
        assert_eq!((entries.len(), detail.as_str()), (2, "a; t"));
        let empty = api_error("a", &answer(503, "")).detail;
        assert!(empty.starts_with("HTTP 503 with an empty body"), "{empty}");
    }

    #[test]
    fn the_bearer_is_masked_in_every_entry_an_error_copies() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        for body in [
            format!(r#"{{"errors":["for {TEST_BEARER}"]}}"#),
            format!(r#"{{"errors":[{{"detail":"for {TEST_BEARER}"}}]}}"#),
            format!(r#"{{"errors":[{{"code":"{TEST_BEARER}"}}]}}"#),
        ] {
            let error = api_error("a", &answer_to_bearer(&body));
            let shown = format!("{error} {:?}", error.errors);
            assert!(!shown.contains(TEST_BEARER), "{body}: {shown}");
            assert!(shown.contains("***"), "{body}: {shown}");
        }
    }

    /// What a Logs Search page makes of a body: its rows, as compact JSON, and its cursor.
    fn page_in(body: &str) -> (Vec<String>, Option<String>) {
        let (rows, cursor) = page_rows(&crate::reply::read::<Page>(body.as_bytes()).unwrap());
        (
            rows.iter()
                .map(|row| Json::Object(row.clone()).to_compact())
                .collect(),
            cursor,
        )
    }

    #[test]
    fn a_page_is_the_events_that_have_attributes() {
        assert_eq!(
            page_in(
                r#"{"data":[
                    {"id":"e1","type":"log","attributes":{"host":"h","attributes":{"user":{"id":3},"ok":true},"tags":["a"]}},
                    {"id":"e2"},
                    {"id":"e3","attributes":null},
                    {"id":"e4","attributes":[1]},
                    {"id":"e5","attributes":"x"},
                    3, null, "x", [1],
                    {"id":null,"attributes":{}},
                    {"id":7,"attributes":{"attributes":5}},
                    {"attributes":{"b":1,"a":2}}
                ]}"#
            ).0,
            [
                r#"{"id":"e1","host":"h","@user.id":3,"@ok":true,"tags":["a"]}"#,
                r#"{"id":null}"#,
                r#"{"id":7,"attributes":5}"#,
                r#"{"b":1,"a":2}"#,
            ]
        );
        for data in ["{}", r#""x""#, "null", "7", "true"] {
            assert_eq!(
                page_in(&format!(r#"{{"data":{data}}}"#)).0,
                Vec::<String>::new(),
                "{data}"
            );
        }
        for body in ["[]", "null", "7", r#""x""#, r#"[{"data":[]}]"#] {
            assert_eq!(page_in(body), (Vec::new(), None), "{body}");
        }
    }

    #[test]
    fn the_cursor_is_a_text_that_is_not_empty() {
        for (meta, expected) in [
            (r#"{"page":{"after":"c1"}}"#, Some("c1")),
            (r#"{"page":{"after":""}}"#, None),
            (r#"{"page":{"after":null}}"#, None),
            (r#"{"page":{"after":7}}"#, None),
            (r#"{"page":{"after":["c"]}}"#, None),
            (r#"{"page":{}}"#, None),
            (r#"{"page":"x"}"#, None),
            (r#"{"page":[{"after":"c"}]}"#, None),
            ("[1]", None),
            (r#""x""#, None),
            ("null", None),
        ] {
            assert_eq!(
                page_in(&format!(r#"{{"meta":{meta}}}"#)).1.as_deref(),
                expected,
                "{meta}"
            );
        }
    }

    #[test]
    fn an_unchanged_rule_has_no_differences() {
        let compiled = json(
            r#"{"name": "r", "type": "log_detection", "isEnabled": true,
                "queries": [{"name": "a", "query": "x", "dataSource": "logs",
                             "aggregation": "count", "groupByFields": [], "distinctFields": []}],
                "cases": [{"name": "", "status": "high", "condition": "a > 1", "notifications": []}],
                "options": {"detectionMethod": "threshold", "evaluationWindow": 300,
                            "keepAlive": 3600, "maxSignalDuration": 86400,
                            "decreaseCriticalityBasedOnEnv": false},
                "hasExtendedTitle": false, "message": "m", "tags": ["a:1", "b:2"]}"#,
        );
        // What Datadog answers: more keys, defaults, tags in another order.
        let stored = object(
            r#"{"id": "abc-123", "version": 3, "name": "r", "isEnabled": true,
                "isDefault": false, "createdAt": 1, "defaultTags": ["x:y"],
                "queries": [{"name": "a", "query": "x", "dataSource": "logs",
                             "aggregation": "count", "groupByFields": [],
                             "hasOptionalGroupByFields": false, "index": "",
                             "metrics": []}],
                "cases": [{"name": "", "status": "high", "condition": "a > 1",
                           "notifications": [], "actions": []}],
                "options": {"detectionMethod": "threshold", "evaluationWindow": 300.0,
                            "keepAlive": 3600, "maxSignalDuration": 86400,
                            "decreaseCriticalityBasedOnEnv": false,
                            "newValueOptions": {"forgetAfter": 7}},
                "message": "m\n", "tags": ["b:2", "a:1"], "filters": [],
                "type": "log_detection"}"#,
        );
        assert_eq!(differences(&compiled, &stored), Vec::<&str>::new());
        // `opentide drift` agrees with the deploy: nothing to report.
        let held = Json::Object(stored);
        assert_eq!(
            crate::drift::diff(&with_defaults(&compiled), &held, &DRIFT),
            Vec::new()
        );
    }

    #[test]
    fn each_owned_property_that_differs_is_named() {
        let compiled = json(
            r#"{"name": "r", "isEnabled": true, "queries": [{"query": "x"}],
                "cases": [{"status": "high"}], "options": {"keepAlive": 3600},
                "message": "m", "tags": ["a"], "hasExtendedTitle": true}"#,
        );
        let stored = object(
            r#"{"name": "s", "isEnabled": false, "queries": [{"query": "y"}],
                "cases": [{"status": "high"}, {"status": "low"}],
                "options": {"keepAlive": 60}, "message": "n", "tags": ["a", "b"],
                "groupSignalsBy": ["@usr.id"], "hasExtendedTitle": false}"#,
        );
        assert_eq!(
            differences(&compiled, &stored),
            vec![
                "name",
                "isEnabled",
                "queries",
                "cases",
                "options",
                "message",
                "tags",
                "groupSignalsBy",
                "hasExtendedTitle"
            ]
        );
        // `opentide drift` names the same members, each at its path.
        let held = Json::Object(stored);
        let found = crate::drift::diff(&with_defaults(&compiled), &held, &DRIFT);
        let mut tops: Vec<String> = found
            .iter()
            .map(|difference| {
                difference
                    .path
                    .split(['.', '['])
                    .next()
                    .unwrap_or_default()
                    .to_owned()
            })
            .collect();
        tops.dedup();
        assert_eq!(
            tops,
            vec![
                "name",
                "isEnabled",
                "queries",
                "cases",
                "options",
                "message",
                "tags",
                "hasExtendedTitle",
                "groupSignalsBy"
            ]
        );
    }

    /// An anomaly rule as opentide compiles it, and as Datadog answers it
    /// once created (#3409, read back from a live organisation): the window
    /// it stores is 1800 whatever was sent, and the defaults of
    /// `anomalyDetectionOptions` filled in.
    fn anomaly(window: i64) -> (Json, Object) {
        let compiled = json(&format!(
            r#"{{"name": "r", "type": "log_detection", "isEnabled": true,
                "queries": [{{"name": "failed", "query": "source:sshd", "dataSource": "logs",
                             "aggregation": "count", "groupByFields": [], "distinctFields": []}}],
                "cases": [{{"name": "", "status": "low", "condition": "failed > 0.99",
                           "notifications": []}}],
                "options": {{"detectionMethod": "anomaly_detection", "evaluationWindow": {window},
                            "keepAlive": 3600, "maxSignalDuration": 86400,
                            "decreaseCriticalityBasedOnEnv": false,
                            "anomalyDetectionOptions": {{}}}},
                "hasExtendedTitle": false, "message": "m", "tags": ["a:1"]}}"#
        ));
        let stored = object(
            r#"{"id": "ks2-z1a-sj2", "version": 2, "name": "r", "isEnabled": true,
                "isDefault": false, "isDeleted": false,
                "queries": [{"query": "source:sshd", "groupByFields": [],
                             "hasOptionalGroupByFields": false, "distinctFields": [],
                             "aggregation": "count", "name": "failed", "dataSource": "logs"}],
                "options": {"evaluationWindow": 1800, "detectionMethod": "anomaly_detection",
                            "maxSignalDuration": 86400, "keepAlive": 3600,
                            "anomalyDetectionOptions": {"bucketDuration": 300,
                                "learningDuration": 24, "detectionTolerance": 5,
                                "instantaneousBaseline": false,
                                "instantaneousBaselineTimeoutMinutes": 30},
                            "decreaseCriticalityBasedOnEnv": false},
                "cases": [{"name": "", "status": "low", "notifications": [],
                           "condition": "failed > 0.99"}],
                "tags": ["a:1"], "hasExtendedTitle": false, "type": "log_detection",
                "filters": [], "groupSignalsBy": [], "message": "m"}"#,
        );
        (compiled, stored)
    }

    #[test]
    fn an_anomaly_rule_datadog_stored_with_its_own_window_is_unchanged() {
        for window in [300, 900, 1800, 3600] {
            let (compiled, stored) = anomaly(window);
            assert_eq!(
                differences(&compiled, &stored),
                Vec::<&str>::new(),
                "{window}"
            );
        }
        // An existing rule keeps the window it holds: still unchanged.
        let (compiled, mut stored) = anomaly(1800);
        if let Some(Json::Object(options)) = stored.get_mut("options") {
            options.insert("evaluationWindow".into(), Json::Int(3600));
        }
        assert_eq!(differences(&compiled, &stored), Vec::<&str>::new());
    }

    #[test]
    fn an_anomaly_option_changed_on_the_tenant_is_a_difference() {
        for (key, value) in [
            ("instantaneousBaseline", Json::Bool(true)),
            ("instantaneousBaselineTimeoutMinutes", Json::Int(60)),
            ("bucketDuration", Json::Int(1800)),
            ("learningDuration", Json::Int(168)),
            ("detectionTolerance", Json::Int(3)),
        ] {
            let (compiled, mut stored) = anomaly(1800);
            if let Some(Json::Object(options)) = stored.get_mut("options")
                && let Some(Json::Object(method)) = options.get_mut("anomalyDetectionOptions")
            {
                method.insert(key.into(), value);
            }
            assert_eq!(differences(&compiled, &stored), ["options"], "{key}");
        }
        // Another method's window is still compared.
        let (mut compiled, stored) = anomaly(1800);
        if let Some(Json::Object(options)) = compiled.get_mut("options") {
            options.insert("detectionMethod".into(), Json::str("threshold"));
            options.insert("evaluationWindow".into(), Json::Int(300));
        }
        assert_eq!(differences(&compiled, &stored), ["options"]);
    }

    /// A method's options in a body, as compact JSON.
    fn at(body: &Json, method: &str) -> String {
        body.get("options")
            .and_then(|options| options.get(method))
            .map(Json::to_compact)
            .unwrap_or_default()
    }

    #[test]
    fn the_defaults_written_in_are_datadogs() {
        let (compiled, _) = anomaly(1800);
        let filled = with_defaults(&compiled);
        assert_eq!(
            at(&filled, "anomalyDetectionOptions"),
            r#"{"instantaneousBaseline":false,"bucketDuration":300,"learningDuration":24,"detectionTolerance":5,"instantaneousBaselineTimeoutMinutes":30}"#
        );
        // What the block sets is kept.
        let set = json(
            r#"{"options": {"newValueOptions": {"forgetAfter": 7, "learningThreshold": 1,
                "instantaneousBaseline": true},
                "anomalyDetectionOptions": {"bucketDuration": 1800}}}"#,
        );
        let filled = with_defaults(&set);
        assert_eq!(
            at(&filled, "newValueOptions"),
            r#"{"forgetAfter":7,"learningThreshold":1,"instantaneousBaseline":true,"instantaneousBaselineTimeoutMinutes":30}"#
        );
        assert_eq!(
            filled
                .get("options")
                .and_then(|options| options.get("anomalyDetectionOptions"))
                .and_then(|method| method.get("bucketDuration")),
            Some(&Json::Int(1800))
        );
        // A rule of no method has none.
        let plain = with_defaults(&json(r#"{"options": {"keepAlive": 60}}"#));
        assert_eq!(
            plain
                .get("options")
                .map(Json::to_compact)
                .unwrap_or_default(),
            r#"{"keepAlive":60}"#
        );
    }

    #[test]
    fn a_new_value_rule_datadog_stored_with_its_defaults_is_unchanged() {
        let compiled = json(
            r#"{"name": "r", "isEnabled": true,
                "options": {"detectionMethod": "new_value", "keepAlive": 3600,
                            "maxSignalDuration": 86400,
                            "newValueOptions": {"forgetAfter": 7, "learningMethod": "duration",
                                                "learningDuration": 7}}}"#,
        );
        let stored = object(
            r#"{"name": "r", "isEnabled": true,
                "options": {"evaluationWindow": 0, "detectionMethod": "new_value",
                            "maxSignalDuration": 86400, "keepAlive": 3600,
                            "newValueOptions": {"forgetAfter": 7, "learningDuration": 7,
                                "learningThreshold": 0, "learningMethod": "duration",
                                "instantaneousBaseline": false,
                                "instantaneousBaselineTimeoutMinutes": 30}}}"#,
        );
        assert_eq!(differences(&compiled, &stored), Vec::<&str>::new());
        let mut edited = stored.clone();
        if let Some(Json::Object(options)) = edited.get_mut("options")
            && let Some(Json::Object(method)) = options.get_mut("newValueOptions")
        {
            method.insert("learningThreshold".into(), Json::Int(1));
        }
        assert_eq!(differences(&compiled, &edited), ["options"]);
    }

    #[test]
    fn a_target_is_the_block_field_it_names() {
        for (target, path) in [
            ("evaluationWindow", Some("detection.window")),
            ("options.evaluationWindow", Some("detection.window")),
            (
                "options.newValueOptions.learningThreshold",
                Some("detection.learning_threshold"),
            ),
            ("learningThreshold", Some("detection.learning_threshold")),
            ("learningMethod", Some("detection.learning_threshold")),
            ("learningDuration", Some("detection.learning")),
            (
                "baselineUserLocations",
                Some("detection.baseline_user_locations"),
            ),
            ("baselineUserLocationsDuration", Some("detection.learning")),
            ("forgetAfter", Some("detection.forget_after")),
            ("bucketDuration", Some("detection.bucket")),
            ("detectionTolerance", Some("detection.tolerance")),
            (
                "detectIpTransition",
                Some("detection.detect_ip_transitions"),
            ),
            ("detectionMethod", Some("detection.method")),
            ("keepAlive", Some("signal.keep_alive")),
            ("maxSignalDuration", Some("signal.max_duration")),
            ("groupSignalsBy", Some("signal.group_by")),
            (
                "decreaseCriticalityBasedOnEnv",
                Some("signal.downgrade_non_production"),
            ),
            (
                "hasExtendedTitle",
                Some("signal.group_in_notification_title"),
            ),
            ("tags", Some("tags")),
            ("message", Some("message")),
            ("cases", Some("cases")),
            ("queries", Some("queries")),
            ("cases[0]", Some("cases.0")),
            ("queries[12]", Some("queries.12")),
            ("cases[0].condition", Some("cases.0.condition")),
            // A dotted index reads as a bracketed one.
            ("cases.0.condition", Some("cases.0.condition")),
            ("cases.x.condition", None),
            ("queries.1x", None),
            ("queries[x].query", None),
            ("cases[1].name", Some("cases.1.name")),
            ("cases[2].status", Some("cases.2.severity")),
            ("cases[3].notifications", Some("cases.3.notify")),
            ("queries[1].query", Some("queries.1.query")),
            ("queries[1].name", Some("queries.1.name")),
            ("queries[1].dataSource", Some("queries.1.from")),
            ("queries[1].groupByFields", Some("queries.1.group_by")),
            (
                "queries[1].hasOptionalGroupByFields",
                Some("queries.1.keep_missing_groups"),
            ),
            (
                "queries[1].distinctFields",
                Some("queries.1.count_distinct"),
            ),
            ("queries[1].metrics", Some("queries.1")),
            ("queries[1].metric", Some("queries.1")),
            (" tags ", Some("tags")),
            // Unknown, or not a target: the caller keeps Datadog's text.
            ("queries[1].aggregation", None),
            ("cases[0].actions", None),
            ("cases[x].condition", None),
            ("cases[].condition", None),
            ("cases[0", None),
            ("cases[0][1]", None),
            ("filters", None),
            ("options", None),
            ("options.newValueOptions", None),
            ("newValueOptions.forgetAfter", None),
            ("", None),
            ("name", None),
        ] {
            assert_eq!(block_path(target).as_deref(), path, "{target:?}");
        }
    }

    #[test]
    fn a_detail_reads_its_message_after_its_target() {
        let text = |detail: &str| detail_text(&json(detail));
        assert_eq!(
            text(r#"{"code":"c","message":"m","target":"tags"}"#).as_deref(),
            Some("tags: m")
        );
        assert_eq!(
            text(r#"{"code":"c","target":"x[1]"}"#).as_deref(),
            Some("x[1]: c")
        );
        assert_eq!(text(r#"{"message":"m","target":""}"#).as_deref(), Some("m"));
        assert_eq!(
            text(r#"{"message":"m","target":null}"#).as_deref(),
            Some("m")
        );
        assert_eq!(
            text(r#"{"message":"m","target":7}"#).as_deref(),
            Some("7: m")
        );
        assert_eq!(text(r#"{"target":"tags"}"#), None);
        assert_eq!(text(r#""plain""#).as_deref(), Some("plain"));
        assert_eq!(text("null"), None);
        assert_eq!(text(r#""  ""#), None);
    }

    #[test]
    fn a_refusal_is_read_in_the_first_shape_that_holds_a_reason() {
        let read = |body: &str| reasons(&json(body));
        // `errors[]` first, while it says something.
        assert_eq!(
            read(r#"{"errors":["a"],"error":{"message":"b"},"detail":"c"}"#),
            ["a"]
        );
        assert_eq!(
            read(r#"{"errors":[""],"error":{"message":"b"},"detail":"c"}"#),
            ["b"]
        );
        assert_eq!(
            read(r#"{"error":{"details":[],"message":"b"},"detail":"c"}"#),
            ["b"]
        );
        assert_eq!(read(r#"{"error":{"details":"x","code":"C"}}"#), ["C"]);
        assert_eq!(read(r#"{"error":{}, "title":"t"}"#), ["t"]);
        assert_eq!(read(r#"{"error":"e"}"#), ["e"]);
        assert_eq!(read(r#"{"error":" ","detail":"d"}"#), ["d"]);
        assert_eq!(read(r#"{"error":7,"detail":"d","title":"t"}"#), ["d"]);
        assert_eq!(read(r#"{"detail":"","title":"t"}"#), ["t"]);
        assert!(read(r#"{"message":"m"}"#).is_empty());
        assert!(read("[1]").is_empty());
    }

    #[test]
    fn the_rate_limit_reset_is_seconds() {
        assert_eq!(rate_limit_reset("12"), Some(Duration::from_secs(12)));
        assert_eq!(rate_limit_reset(" 0 "), Some(Duration::ZERO));
        assert_eq!(rate_limit_reset("-1"), None);
        assert_eq!(rate_limit_reset("soon"), None);
    }

    #[test]
    fn a_refused_tenants_status_is_read_back_from_its_message() {
        let error = |code, message: &str| TenantError {
            code,
            message: message.to_owned(),
        };
        assert_eq!(
            error(
                UNAUTHORIZED,
                "tenant eu refused read the rule: HTTP 403 (denied): a hint"
            )
            .http_status(),
            Some(403)
        );
        assert_eq!(
            error(UNAUTHORIZED, "tenant eu refused x: HTTP 401").http_status(),
            Some(401)
        );
        assert_eq!(error(SITE, "tenant eu: no site").http_status(), None);
        assert_eq!(
            error(UNAUTHORIZED, "tenant eu refused x: HTTP abc").http_status(),
            None
        );
    }

    /// A tenant that refused the credentials is an authentication failure;
    /// any other failure of the tenant (no site) is a refusal, with its status.
    #[test]
    fn only_a_refused_credential_is_an_authentication_failure() {
        let tenant = |code, message: &str| {
            Failure::Tenant(TenantError {
                code,
                message: message.to_owned(),
            })
        };
        let refused = connector_error(
            tenant(UNAUTHORIZED, "tenant eu refused x: HTTP 401"),
            "eu",
            "run the search",
        );
        assert!(
            matches!(&refused, ConnectorError::Authentication { tenant, status: Some(401), .. } if tenant == "eu"),
            "{refused:?}"
        );
        let no_site = connector_error(tenant(SITE, "tenant eu: no site"), "eu", "run the search");
        assert!(
            matches!(&no_site, ConnectorError::Refused { tenant, status: None, message, .. }
                if tenant == "eu" && message == "datadog_site: tenant eu: no site"),
            "{no_site:?}"
        );
    }

    /// The method, the address and every byte of the body of what a deploy
    /// sends are the call's, and one call is one request.
    #[test]
    fn a_call_is_the_request_on_the_network() {
        use crate::credentials::Mode;
        use crate::wire::Verb;
        use crate::{Environment, HttpClient, Tenant};
        use wiremock::{Mock, MockServer, ResponseTemplate, matchers::any};

        let body = b"{ \"a\" :1.0, \"a\":\"\\u00e9\" }\n\x00\xff".to_vec();
        let received = crate::runtime::block_on(async {
            let api = MockServer::start().await;
            Mock::given(any())
                .respond_with(ResponseTemplate::new(400).set_body_string("no"))
                .mount(&api)
                .await;
            let setup = toml::from_str(&format!(
                "api_url = \"{}\"\napi_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n",
                api.uri()
            ))
            .unwrap();
            let env = Environment::from_pairs([
                ("DD_API_KEY", "an-api-key"),
                ("DD_APP_KEY", "an-application-key"),
            ]);
            let settings = http_defaults();
            let tenant =
                Tenant::from_setup(PLATFORM, "t", &setup, &env, Mode::Required, &settings).unwrap();
            let http = HttpClient::new(&tenant.label, &settings, &env, None).unwrap();
            let cancel = tokio_util::sync::CancellationToken::new();
            let cx = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            let session = Session::new(cx, Arc::new(SystemClock::default())).unwrap();
            let verbs = [Verb::Get, Verb::Post, Verb::Put, Verb::Delete];
            for (verb, body) in verbs
                .into_iter()
                .flat_map(|verb| [(verb, None), (verb, Some(body.clone()))])
            {
                let call = Call {
                    verb,
                    url: format!("{}/rules/7?page=1&q=a+b%2Bc", session.base()),
                    body,
                };
                let answer = session.carry(call).await.unwrap();
                assert_eq!((answer.status, answer.text().as_ref()), (400, "no"));
            }
            api.received_requests().await.unwrap()
        })
        .unwrap();
        let got: Vec<_> = received
            .iter()
            .map(|request| {
                assert_eq!(request.url.path(), "/rules/7");
                assert_eq!(request.url.query(), Some("page=1&q=a+b%2Bc"));
                assert_eq!(request.headers["DD-API-KEY"], "an-api-key");
                (request.method.as_str(), request.body.as_slice())
            })
            .collect();
        let sent: Vec<_> = ["GET", "POST", "PUT", "DELETE"]
            .into_iter()
            .flat_map(|verb| [(verb, &b""[..]), (verb, body.as_slice())])
            .collect();
        assert_eq!(got, sent);
    }
}
