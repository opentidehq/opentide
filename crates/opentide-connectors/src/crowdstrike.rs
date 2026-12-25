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
//!
//! [`unchanged`] says whether a rule the tenant answers a read with already
//! holds what an update would write (a pure function). An update or a
//! disable reads the rule first (`GET ?ids=`) and sends nothing when it
//! holds what the `PATCH` would write ([`update_is_unchanged`], the same
//! check drift calls); a rule the read does not list is written as before,
//! and a read that fails fails the rule, never falling through to the write.

use std::sync::Arc;
use std::time::Duration;

use crate::segment::seg;
use opentide_compile::Json;
use opentide_compile::json::Object;
use opentide_compile::marker::{self, Marked};
use opentide_workspace::state::delete::{DeletePermit, Identity, Reason};
use serde::Deserialize;
use serde::de::DeserializeOwned;
use tokio_util::sync::CancellationToken;

use crate::Secret;
use crate::answer::Answer;
use crate::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, BoxFuture, DELETE_PASSES, DELETE_UNDECIDED,
    Deletion, DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, DeployScope,
    DeployWarning, Deployer, Operation, Platform, Prober, QueryOutcome, QueryRequest, QueryRunner,
    RULE_UNCHANGED, Retired, Row, StagedDelete, TenantContext, columns_of, flatten, kept_undeleted,
    probe_verdict, refused_naming, undecided,
};
use crate::deploy::adopt::{self, Codes, Listing, Sent, Target};
use crate::deploy::listing::Listings;
use crate::deploy::outcome::IdChange;
use crate::drift::path::{self, Segment};
use crate::drift::{Difference, Kind, Profile, shown};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::reply::{Lenient, Member, Obj, lenient};
use crate::retry::RetryPolicy;
use crate::token::{Issued, TokenCache, lifetime};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Crowdstrike.as_str();

/// The repository a search reads when `--index` names none: every event
/// Falcon holds.
pub const DEFAULT_REPOSITORY: &str = "search-all";

/// The correlation rules endpoint, after the cloud's API.
const RULES: &str = "/correlation-rules/entities/rules/v1";

/// The correlation rule ids endpoint, after the cloud's API (what a probe
/// lists, one id).
const RULE_IDS: &str = "/correlation-rules/queries/rules/v1";

/// The event of an update that deleted a rule and created it again because
/// the block no longer sets the `stop_on` the tenant holds (#3580): a
/// `PATCH` cannot clear a bound. Its fields are `rule_id`, the id the rule
/// had, `new_rule_id`, the id the create gave it (deployment state records
/// it) and `reason`.
pub const RULE_RECREATED: &str = "crowdstrike_rule_recreated";

/// The event of a rule whose stop bound the run left on the tenant, though its
/// block no longer sets one (row 3c): its id (`rule_id`) and the bound
/// (`stop_on`). [`kept_stop`] reads it back.
pub const STOP_BOUND_KEPT: &str = "crowdstrike_stop_bound_kept";

/// The warning of a recreation whose `DELETE` went through and whose create
/// failed (#3580): the rule is gone from the tenant, so the id deployment
/// state holds names nothing and is forgotten
/// ([`crate::deploy::outcome::StateChange::of_partial`]); the next deploy
/// creates the rule.
pub const RULE_DELETED: &str = "crowdstrike_rule_deleted";

/// The event of a rule found by its opentide marker and adopted (#4228): a
/// rule with no recorded id, or a recorded rule the tenant lost. Its
/// `rule_id` is the adopted rule's id, which deployment state records.
pub const RULE_ADOPTED: &str = "crowdstrike_rule_adopted";

/// The failure of a rule whose opentide marker several rules on the tenant
/// carry (#4228): nothing is written; its `ids` field lists them.
pub const RULE_DUPLICATED: &str = "crowdstrike_rule_duplicated";

/// The failure of a rule the tenant's rules could not be listed for, to look
/// it up by its opentide marker (#4228): nothing is written, never a create.
pub const RULE_LOOKUP_FAILED: &str = "crowdstrike_rule_lookup_failed";

/// What adoption by marker raises on CrowdStrike.
pub const CODES: Codes = Codes {
    product: "CrowdStrike",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};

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
            Some(status),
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
            Some(status),
            format!(
                "The token endpoint of {tenant} answered HTTP {status} and issued no token: the \
                 tenant refused the request, which says nothing about the credentials"
            ),
            None,
        ),
    }
}

/// [`sign_in`], with the refusal told by [`token_refusal`] when *probing*.
pub(crate) async fn sign_in_as(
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
        let message = format!(
            "Cannot authenticate against {tenant} (HTTP {})",
            answer.status
        );
        // The token endpoint refusing the credentials (400, 401, 403) is the
        // tenant's credentials refused, not one request's refusal.
        if matches!(answer.status, 400 | 401 | 403) {
            return Err(ConnectorError::authentication(
                PLATFORM,
                tenant,
                Some(answer.status),
                message,
            ));
        }
        return Err(refused(cx, Some(answer.status), message, None));
    }
    // The answer is a bearer credential: never logged nor quoted.
    match issued_of(&answer) {
        Some(issued) => Ok(issued),
        None => Err(refused(
            cx,
            Some(answer.status),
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
    events: Option<Vec<Lenient<Option<Object>>>>,
    #[serde(default, deserialize_with = "lenient")]
    messages: Vec<Json>,
    #[serde(default, deserialize_with = "lenient")]
    warnings: Vec<Json>,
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
        .flatten()
        .filter_map(|event| event.0.as_ref())
        .map(flatten)
        .collect()
}

/// The messages of a finished search, each as text (an object's `message`).
fn messages_of(status: &Status) -> Vec<String> {
    status
        .warnings
        .iter()
        .chain(&status.messages)
        .map(|item| match item {
            Json::Object(object) => object
                .get("message")
                .map_or_else(|| Json::to_text(item), Json::to_text),
            other => Json::to_text(other),
        })
        .collect()
}

/// Members whose empty value, `""` or `null`, is the same as the tenant
/// holding none: an update sends them empty to clear them (`PATCH` keeps a
/// field it omits, [`opentide_compile::crowdstrike::update_rule`]). Not
/// `operation.stop_on`: no update sends it empty, so a tenant that holds one
/// set that the update does not send holds a difference, which a deploy removes
/// by deleting the rule and creating it again ([`recreation`], #3580).
const CLEARED: [&str; 2] = ["tactic", "technique"];

/// Whether the member *key*, held as *value*, of the object at *path* is one
/// an update that does not send it leaves as the tenant has it, with no
/// difference: the schedule's `start_on`, and a `stop_on` held empty.
/// CrowdStrike requires a rule to have a start, so a block with no start
/// bound cannot clear the one the tenant holds, and the compiler sends none:
/// the tenant's value satisfies "no start bound" (#3580). A `stop_on` the
/// tenant holds set is a difference, which a deploy removes by deleting the
/// rule and creating it again ([`recreation`]); one held empty is no stop at
/// all. A member the update does send is compared as any member.
fn kept_by_tenant(path: &str, key: &str, value: &Json) -> bool {
    path == "operation" && (key == "start_on" || (key == "stop_on" && is_empty(value)))
}

/// The members Falcon writes itself, at the rule's top level: a rule the
/// tenant holds with them is no different for it. Every other member the
/// tenant holds that the update does not send is a difference.
const WRITTEN_BY_FALCON: [&str; 7] = [
    "id",
    "rule_id",
    "created_on",
    "last_updated_on",
    "version",
    "user_id",
    "user_uuid",
];

/// Whether the rule the tenant answers a read with (*held*, one item of
/// `resources`) already holds what the update *expected* would write.
///
/// Every member *expected* sends must be what the tenant holds, and the
/// tenant must hold no other member than `WRITTEN_BY_FALCON`'s, so a form
/// the read gives that is not known (a member this function does not name)
/// is a difference, never a pass. The rule's `id` is the key, not a field. A
/// `CLEARED` member sent as `""` or `null` is held empty or not at all.
/// Numbers are compared by value (`70` is `70.0`), `@every` and `lookback`
/// durations by their length (`1h` is `60m` is `1h0m`), `start_on` and
/// `stop_on` by the instant they name; text that does not read as one is the
/// same only as itself. The `comment` is compared like any member: a tenant
/// that does not report it holds a rule that differs. A *held* or an
/// *expected* that is not an object is never unchanged.
#[must_use]
pub fn unchanged(held: &Json, expected: &Json) -> bool {
    match (held, expected) {
        (Json::Object(held), Json::Object(expected)) => {
            expected
                .iter()
                .filter(|(key, _)| key.as_str() != "id")
                .all(|(key, value)| holds(key, value, held.get(key)))
                && held.keys().all(|key| {
                    expected.contains_key(key) || WRITTEN_BY_FALCON.contains(&key.as_str())
                })
        }
        _ => false,
    }
}

/// Whether the tenant's *held* value (`None`: no such member) is what
/// *expected* writes at *path*.
fn holds(path: &str, expected: &Json, held: Option<&Json>) -> bool {
    if CLEARED.contains(&path) && is_empty(expected) {
        return held.is_none_or(is_empty);
    }
    let Some(held) = held else {
        return false;
    };
    match (expected, held) {
        (Json::Object(expected), Json::Object(held)) => {
            expected
                .iter()
                .all(|(key, value)| holds(&format!("{path}.{key}"), value, held.get(key)))
                && held.iter().all(|(key, value)| {
                    expected.contains_key(key) || kept_by_tenant(path, key, value)
                })
        }
        (Json::Str(expected), Json::Str(held)) => match path {
            "operation.schedule.definition" => same_duration(
                expected.strip_prefix("@every ").unwrap_or(expected),
                held.strip_prefix("@every ").unwrap_or(held),
            ),
            "search.lookback" => same_duration(expected, held),
            "operation.start_on" | "operation.stop_on" => same_instant(expected, held),
            _ => expected == held,
        },
        _ => match (number(expected), number(held)) {
            (Some(expected), Some(held)) => expected == held,
            _ => expected == held,
        },
    }
}

/// `null`, `""`, `[]` and `{}`.
fn is_empty(value: &Json) -> bool {
    match value {
        Json::Null => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.is_empty(),
        _ => false,
    }
}

/// A number as text, `70.0` as `70`, so `70` and `70.0` are one value.
fn number(value: &Json) -> Option<String> {
    match value {
        Json::Int(_) | Json::UInt(_) | Json::Float(_) => {
            let text = value.to_compact();
            Some(text.strip_suffix(".0").map_or(text.clone(), str::to_owned))
        }
        _ => None,
    }
}

/// Two Go durations (`1h0m`, `90m`, `30s`) by their length; text that is
/// not a Go duration on both sides is the same only when it is the same
/// text.
fn same_duration(sent: &str, held: &str) -> bool {
    match (nanoseconds(sent), nanoseconds(held)) {
        (Some(sent), Some(held)) => sent == held,
        _ => sent == held,
    }
}

/// The length of a Go duration (`1h30m`, `500ms`): integer amounts with the
/// units `ns`, `us`, `µs`, `ms`, `s`, `m` and `h`, at least one.
fn nanoseconds(text: &str) -> Option<u128> {
    let mut rest = text;
    let mut total: u128 = 0;
    let mut any = false;
    while !rest.is_empty() {
        let digits = rest
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len());
        let amount: u128 = rest.get(..digits)?.parse().ok()?;
        rest = rest.get(digits..)?;
        let unit = rest
            .find(|c: char| c.is_ascii_digit())
            .unwrap_or(rest.len());
        let scale: u128 = match rest.get(..unit)? {
            "ns" => 1,
            "us" | "\u{b5}s" | "\u{3bc}s" => 1_000,
            "ms" => 1_000_000,
            "s" => 1_000_000_000,
            "m" => 60_000_000_000,
            "h" => 3_600_000_000_000,
            _ => return None,
        };
        total = total.checked_add(amount.checked_mul(scale)?)?;
        rest = rest.get(unit..)?;
        any = true;
    }
    any.then_some(total)
}

/// Two timestamps by the instant they name; text that is not a timestamp on
/// both sides is the same only when it is the same text.
fn same_instant(sent: &str, held: &str) -> bool {
    match (
        sent.parse::<jiff::Timestamp>(),
        held.parse::<jiff::Timestamp>(),
    ) {
        (Ok(sent), Ok(held)) => sent == held,
        _ => sent == held,
    }
}

/// The rule the tenant answered a read of *rule_id* with, as drift reads
/// it: `Ok(Some(rule))` the item of `resources` whose `id` or `rule_id` is
/// *rule_id*; `Ok(None)` a rule the tenant does not hold: a 200 whose
/// `resources` omit the id with no `errors` or with only errors of code
/// `404`, or a 404 whose `errors` name the id. A 404 that does not name it
/// is the route's ([`AuditFailure::Route`]); a body that is not the
/// `resources`/`errors` envelope (an `errors` that is no list among them,
/// #5366), an item that is not an object, two items for one id, or an omitted
/// id the answer also lists another error for is unreadable, never a pass
/// (RFC 0024: uncertain is changed).
///
/// CrowdStrike's own Terraform provider documents both readings (#3849): the
/// read of a deleted rule answers `200` with a `404` error in `errors`, and
/// a rule's `id` is the id of its version, which changes on every `PATCH`,
/// while `rule_id` is the one the `?ids=` of a read, an update and a delete
/// take ([`correlation_rule_resource.go`][tf]).
///
/// [tf]: https://github.com/CrowdStrike/terraform-provider-crowdstrike/blob/main/internal/correlation_rules/correlation_rule_resource.go
///
/// # Errors
///
/// The [`AuditError`] the answer is.
pub fn held_rule(
    status: u16,
    body: Option<&Json>,
    rule_id: &str,
) -> Result<Option<Json>, AuditError> {
    let errors = body
        .and_then(|body| body.get("errors"))
        .filter(|errors| !matches!(errors, Json::Null));
    let listed = errors.and_then(Json::as_array);
    match status {
        200..=299 => {
            let unreadable = || AuditError::with_status(AuditFailure::Unreadable, status);
            // An error in another form than a list is one all the same.
            if errors.is_some() && listed.is_none() {
                return Err(unreadable());
            }
            let resources = body
                .and_then(|body| body.get("resources"))
                .and_then(Json::as_array)
                .ok_or_else(unreadable)?;
            let mut named = Vec::new();
            for item in resources {
                let Json::Object(object) = item else {
                    return Err(unreadable());
                };
                let is_the_rule =
                    |key: &str| object.get(key).and_then(Json::as_str) == Some(rule_id);
                if is_the_rule("id") || is_the_rule("rule_id") {
                    named.push(item);
                }
            }
            match (named.as_slice(), listed) {
                ([one], _) => Ok(Some((*one).clone())),
                ([], None) => Ok(None),
                ([], Some(errors)) if errors.iter().all(not_found_error) => Ok(None),
                _ => Err(unreadable()),
            }
        }
        404 => {
            let names_the_rule = listed.is_some_and(|errors| {
                errors.iter().any(|error| {
                    error
                        .get("message")
                        .and_then(Json::as_str)
                        .is_some_and(|message| names_id(message, rule_id))
                })
            });
            if names_the_rule {
                Ok(None)
            } else {
                Err(AuditError::with_status(AuditFailure::Route, 404))
            }
        }
        other => Err(AuditError::answered(other)),
    }
}

/// Whether *text* names the rule *rule_id* as a whole: no letter, digit, `_`
/// or `-` before or after it, so `rule ab-12 not found` does not name `b-1`.
fn names_id(text: &str, rule_id: &str) -> bool {
    let bytes = text.as_bytes();
    let part = |byte: Option<&u8>| byte.is_some_and(|byte| is_id_byte(*byte));
    !rule_id.is_empty()
        && text.match_indices(rule_id).any(|(start, found)| {
            !part(start.checked_sub(1).and_then(|at| bytes.get(at)))
                && !part(bytes.get(start + found.len()))
        })
}

/// A byte a Falcon rule id is made of: an ASCII letter or digit, `_`, `-`.
fn is_id_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-')
}

/// Whether *id* is a Falcon rule id as recorded: one or more letters,
/// digits, `_` and `-`, nothing else (crowdstrike-1.0 keeps it verbatim and
/// names no other shape; Falcon's are hex).
fn is_rule_id(id: &str) -> bool {
    !id.is_empty() && id.bytes().all(is_id_byte)
}

/// Whether an item of an answer's `errors` is CrowdStrike's "not found":
/// its `code` is `404`.
fn not_found_error(error: &Json) -> bool {
    error.get("code").and_then(Json::as_i64) == Some(404)
}

/// The `status` CrowdStrike gives a rule while its delete runs: deletes run
/// in the background, and a rule being deleted refuses a `DELETE` (`409`).
const DELETING: &str = "deleting";

/// How long a deploy waits before it reads again a rule the tenant lists as
/// being deleted ([`Session::delete_detection_rule`]); doubled for each
/// read after.
const DELETING_PAUSE: Duration = Duration::from_millis(500);

/// Why the read of a rule after its delete does not confirm it gone
/// ([`confirms_gone`], #3849).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotGone {
    /// The tenant still lists the rule with `status` `deleting`: its
    /// background delete has not finished, and may still fail.
    Deleting,
    /// The tenant still lists the rule, in another status.
    Held,
    /// The read answered otherwise: what it showed.
    Unread(String),
}

impl std::fmt::Display for NotGone {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Deleting => f.write_str("the tenant still lists the rule (deleting)"),
            Self::Held => f.write_str("the tenant still lists the rule"),
            Self::Unread(shown) => f.write_str(shown),
        }
    }
}

/// Whether the read of *rule_id* (`GET ?ids=`) that answered `status` with
/// `body` confirms the rule gone (#3849): a 2xx that lists no item for it
/// ([`held_rule`]: none, or only errors of code `404`). Only a 2xx confirms:
/// it proves the route, the token and the cloud right, where a `404` may be
/// a route's, whatever its words. A rule listed `deleting` is still held:
/// its background delete may fail, as CrowdStrike's Terraform provider
/// reads it (it waits while a rule is `deleting`).
///
/// # Errors
///
/// What the read showed instead, for the failure's detail: the rule being
/// deleted ([`NotGone::Deleting`]) or otherwise held, an answer that is not
/// a 2xx, or a 2xx that is not CrowdStrike's envelope.
pub fn confirms_gone(status: u16, body: Option<&Json>, rule_id: &str) -> Result<(), NotGone> {
    if !(200..300).contains(&status) {
        return Err(NotGone::Unread(format!(
            "reading the rule back answered HTTP {status}, which does not show it gone"
        )));
    }
    match held_rule(status, body, rule_id) {
        Ok(None) => Ok(()),
        Ok(Some(held)) if held.get("status").and_then(Json::as_str) == Some(DELETING) => {
            Err(NotGone::Deleting)
        }
        Ok(Some(_)) => Err(NotGone::Held),
        Err(_) => Err(NotGone::Unread(format!(
            "reading the rule back answered HTTP {status} without a readable list of rules"
        ))),
    }
}

/// The rule an update would send for *request*, in the form [`unchanged`]
/// takes: the compiled body's rule with the remote id, `tactic` and
/// `technique` as the deploy's PATCH sends them. The body is the dry run's
/// one write ([`crate::drift::sent_body`]); that write's body is an update's
/// one-rule list or a create's rule alone. `None` for a body that is
/// neither, and for a rule expected disabled whose body does not say
/// `inactive`: the comparison is then changed, never a pass.
pub fn sent_by_update(request: &AuditRequest, held: &Json) -> Option<Json> {
    let body = crate::drift::resolve_placeholders(crate::drift::sent_body(&request.body), held);
    let rule = match &body {
        Json::Array(items) if items.len() == 1 => items.first()?.clone(),
        Json::Object(_) => body.clone(),
        _ => return None,
    };
    if request.disabled && rule.get("status").and_then(Json::as_str) != Some("inactive") {
        return None;
    }
    // The deploy's own shape of an update.
    Some(opentide_compile::crowdstrike::update_rule(
        &rule,
        &request.rule_id,
    ))
}

/// The fields of *held* that [`unchanged`] rejects against *expected*, each
/// where it is: the walk of [`unchanged`] and `holds`, which it asks for
/// every member. A member the tenant holds that the update does not send
/// and Falcon does not write is [`Kind::Added`].
pub fn differences(held: &Json, expected: &Json) -> Vec<Difference> {
    let (Json::Object(held), Json::Object(expected)) = (held, expected) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (key, value) in expected.iter().filter(|(key, _)| key.as_str() != "id") {
        explain(
            &[Segment::Key(key.clone())],
            key,
            value,
            held.get(key),
            &mut found,
        );
    }
    for (key, value) in held.iter().filter(|(key, _)| {
        !expected.contains_key(*key) && !WRITTEN_BY_FALCON.contains(&key.as_str())
    }) {
        found.push(added(&[Segment::Key(key.clone())], value));
    }
    found
}

fn explain(
    at: &[Segment],
    dotted: &str,
    expected: &Json,
    held: Option<&Json>,
    found: &mut Vec<Difference>,
) {
    if holds(dotted, expected, held) {
        return;
    }
    let profile = Profile::default();
    match (expected, held) {
        (Json::Object(sent), Some(Json::Object(there))) => {
            for (key, value) in sent {
                let mut deeper = at.to_vec();
                deeper.push(Segment::Key(key.clone()));
                explain(
                    &deeper,
                    &format!("{dotted}.{key}"),
                    value,
                    there.get(key),
                    found,
                );
            }
            for (key, value) in there.iter().filter(|(key, value)| {
                !sent.contains_key(*key) && !kept_by_tenant(dotted, key, value)
            }) {
                let mut deeper = at.to_vec();
                deeper.push(Segment::Key(key.clone()));
                found.push(added(&deeper, value));
            }
        }
        (_, None) => found.push(Difference {
            path: path::join(at),
            kind: Kind::Missing,
            expected: Some(shown(&profile, at, expected)),
            observed: None,
        }),
        (_, Some(held)) => found.push(Difference {
            path: path::join(at),
            kind: Kind::Changed,
            expected: Some(shown(&profile, at, expected)),
            observed: Some(shown(&profile, at, held)),
        }),
    }
}

fn added(at: &[Segment], held: &Json) -> Difference {
    Difference {
        path: path::join(at),
        kind: Kind::Added,
        expected: None,
        observed: Some(shown(&Profile::default(), at, held)),
    }
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has
/// none): [`unchanged`] decides, on the rule an update would send
/// ([`sent_by_update`]); [`differences`] lists the fields. A rule
/// expected disabled is in sync when it is gone too: a disable creates
/// nothing (deployment-state row 3b, #4695).
pub fn audit_held(request: &AuditRequest, held: Option<&Json>) -> Audit {
    if held.is_none() && request.expect == crate::connector::Expect::Present && request.disabled {
        return Audit {
            found: None,
            state: crate::connector::AuditState::InSync,
            differences: Vec::new(),
            held: None,
        };
    }
    Audit::of(
        request.expect,
        held,
        |held| !sent_by_update(request, held).is_some_and(|sent| unchanged(held, &sent)),
        |held| sent_by_update(request, held).map_or_else(Vec::new, |sent| differences(held, &sent)),
    )
}

/// The one rule of an update *body* (the one-rule list a deploy `PATCH`es,
/// with the id): `None` for a body that is not a one-rule list.
fn one_rule(body: &[u8]) -> Option<Json> {
    match serde_json::from_slice::<Json>(body) {
        Ok(Json::Array(items)) => <[Json; 1]>::try_from(items).ok().map(|[rule]| rule),
        _ => None,
    }
}

/// Whether the update *body* a deploy would `PATCH` (the one-rule list with
/// the id) writes nothing the tenant's *held* rule does not already hold:
/// [`unchanged`], the check drift calls, on the one rule of the list. A body
/// that is not a one-rule list is never unchanged: it is written.
pub fn update_is_unchanged(body: &[u8], held: &Json) -> bool {
    one_rule(body).is_some_and(|rule| unchanged(held, &rule))
}

/// The schedule bound `key` (`start_on` or `stop_on`) *rule* sets: its text,
/// `None` when the rule has none (absent, `null` or empty).
fn bound<'a>(rule: &'a Json, key: &str) -> Option<&'a str> {
    rule.get("operation")?
        .get(key)?
        .as_str()
        .filter(|text| !text.is_empty())
}

/// The body of the create that replaces the rule the update *body* writes,
/// when the update takes away a `stop_on` the tenant's *held* rule has set:
/// `None` for any other update, which a `PATCH` writes.
///
/// A `PATCH` cannot clear a bound once set, and CrowdStrike's own Terraform
/// provider documents that removing a set `stop_on` takes a destroy and a
/// create, so the deploy deletes the rule and creates it again (#3580). The
/// create body is the update's rule as
/// [`opentide_compile::crowdstrike::update_rule`] made it, taken back:
/// without its `id`, and without the `tactic` and `technique` it sends as `""`
/// to clear them (a create omits what the block does not set).
pub fn recreation(body: &[u8], held: &Json) -> Option<Vec<u8>> {
    let rule = one_rule(body)?;
    if bound(&rule, "stop_on").is_some() || bound(held, "stop_on").is_none() {
        return None;
    }
    created_from(rule)
}

/// The body of the create the one rule of an update makes: the rule without
/// its `id`, and without the `tactic` and `technique` an update sends as `""`
/// to clear them, nor a `stop_on` that is `null` or empty. `None` when the
/// rule is not an object.
fn created_from(mut rule: Json) -> Option<Vec<u8>> {
    let no_stop = bound(&rule, "stop_on").is_none();
    let object = rule.as_object_mut()?;
    crate::deploy::body::unset(object, "id");
    // A stop that is `null` or empty is no stop: a create does not take it.
    if no_stop && let Some(operation) = object.get_mut("operation").and_then(Json::as_object_mut) {
        operation.shift_remove("stop_on");
    }
    for key in ["tactic", "technique"] {
        if object.get(key).and_then(Json::as_str) == Some("") {
            crate::deploy::body::unset(object, key);
        }
    }
    serde_json::to_vec(&rule).ok()
}

/// The body of a 2xx answer as the object type `T`: its default where it is
/// JSON of another shape, and `None` for a body that is not JSON.
fn object_of<T: DeserializeOwned + Default>(answer: &Answer) -> Option<T> {
    answer.read()
}

/// The rule ids a page of the listing holds, and the rules one read takes.
const LIST_PAGE: usize = 100;

/// The most pages of ids one listing takes (10,000 rules); a listing not at
/// its end after them fails.
const LIST_PAGE_CAP: usize = 100;

/// The ids of one answer of the rule-ids listing (`resources`, each an id)
/// and `meta.pagination.total` when it names one; `None` when the answer
/// has no `resources` list of ids.
fn listed_ids(body: &Json) -> Option<(Vec<String>, Option<i64>)> {
    let ids = body
        .get("resources")?
        .as_array()?
        .iter()
        .map(|id| id.as_str().map(str::to_owned))
        .collect::<Option<Vec<String>>>()?;
    let total = body
        .get("meta")
        .and_then(|meta| meta.get("pagination"))
        .and_then(|pagination| pagination.get("total"))
        .and_then(Json::as_i64);
    Some((ids, total))
}

/// Whether the listing ends with a page of *taken* ids, *census* the ids read
/// in all: `Some(true)` it ends, `Some(false)` it goes on, `None` it cannot be
/// read to its end (a short page, or an empty one, before the largest total
/// the tenant reported). The listing ends on the total, never on a short page
/// alone (crowdstrike-1.0, Paging): a `limit` the tenant capped silently
/// would otherwise read as the whole listing.
fn listing_ends(taken: usize, census: &crate::paging::Census) -> Option<bool> {
    if census.whole() {
        Some(true)
    } else if taken < LIST_PAGE {
        None
    } else {
        Some(false)
    }
}

/// The rules of an answer to a read of rules (`resources`), each with its
/// `rule_id` (what a deploy records) and the opentide marker its description
/// ends with, beside its version `id` when it has one. `None` when the answer
/// has no `resources` list, or an item has no text `rule_id` or a
/// `description` that is there but is no text (#4825).
fn marked_rules(body: &Json) -> Option<Vec<(Marked, Option<String>)>> {
    body.get("resources")?
        .as_array()?
        .iter()
        .map(|resource| {
            let id = resource.get("rule_id").and_then(Json::as_str)?;
            let version = resource.get("id").and_then(Json::as_str).map(str::to_owned);
            let description = crate::reply::text_or_none(resource.get("description"))
                .ok()?
                .unwrap_or_default();
            let marked = Marked {
                id: id.to_owned(),
                uuids: opentide_compile::marker::description_uuid(description)
                    .map(str::to_owned)
                    .into_iter()
                    .collect(),
            };
            Some((marked, version))
        })
        .collect()
}

/// *ids* in the batches one read takes, at most [`LIST_PAGE`] each.
fn batches(ids: &[String]) -> std::slice::Chunks<'_, String> {
    ids.chunks(LIST_PAGE)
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
                Some(answer.status),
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
                Some(answer.status),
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
            Some(answer.status),
            format!(
                "Was not able to update rule with id {rule_id} against tenant {} - Error Code {}",
                self.cx.tenant.label.tenant, answer.status
            ),
            Some(answer.text()),
        ))
    }

    /// The rules endpoint with `?ids=` *rule_id*.
    fn ids_url(&self, rule_id: &str) -> String {
        format!(
            "{}{RULES}?{}",
            self.base,
            url::form_urlencoded::Serializer::new(String::new())
                .extend_pairs([("ids", rule_id)])
                .finish()
        )
    }

    /// Reads the rule *rule_id* (`GET ?ids=`, one id) as drift does:
    /// [`held_rule`] of the answer. Nothing is written.
    pub async fn get_rules(&self, rule_id: &str) -> Result<Option<Json>, AuditError> {
        let answer = self.read_rule(rule_id).await?;
        held_rule(answer.status, answer.json().as_ref(), rule_id)
    }

    /// The rules the tenant holds with the opentide marker their
    /// descriptions end with (#4233): the rule ids are paged
    /// (`GET queries/rules/v1?limit=100&offset=<n>`, no filter), `n` the ids
    /// read so far, and each page's rules are read
    /// (`GET entities/rules/v1?ids=…`). The listing ends when the distinct ids
    /// read reach the largest `meta.pagination.total` a page gave
    /// ([`crate::paging::Census`]), never on a short page alone. Nothing is
    /// written.
    ///
    /// # Errors
    ///
    /// A request that fails or is answered other than 2xx; an answer
    /// without a `resources` list, a rule without a text `rule_id`, or one
    /// that lacks an id asked for; a page short of the reported total; a
    /// listing not at its end after 100 pages; a page that names no
    /// `meta.pagination.total`, or a negative one.
    pub async fn list_marked(&self) -> Result<Vec<Marked>, ConnectorError> {
        let tenant = &self.cx.tenant.label.tenant;
        // The rows read, repeated ones too: the offset of the next page.
        let mut read = 0_usize;
        let mut census = crate::paging::Census::new();
        let mut marked: Vec<Marked> = Vec::new();
        let mut pages = crate::paging::Pages::new(LIST_PAGE_CAP);
        while pages.take() {
            let url = format!("{}{RULE_IDS}?limit={LIST_PAGE}&offset={read}", self.base);
            let what = "listing the correlation rule ids";
            let answer = self.listed(&url, what).await?;
            let (ids, total) = answer
                .json()
                .as_ref()
                .and_then(listed_ids)
                .ok_or_else(|| self.unreadable(&answer, what))?;
            read += ids.len();
            // No total, or a negative one, leaves the listing's end unknown.
            let Some(total) = total.and_then(|total| u64::try_from(total).ok()) else {
                return Err(refused(
                    self.cx,
                    Some(answer.status),
                    format!(
                        "The listing of the correlation rule ids of tenant {tenant} named no \
                         readable meta.pagination.total, so its end is unknown"
                    ),
                    Some(answer.text()),
                ));
            };
            census = census.total(total);
            let taken = ids.len();
            let mut unread = Vec::with_capacity(taken);
            for id in ids {
                let (counted, fresh) = census.item(Some(id.clone()));
                census = counted;
                if fresh {
                    unread.push(id);
                }
            }
            let ends = listing_ends(taken, &census).ok_or_else(|| {
                refused(
                    self.cx,
                    Some(answer.status),
                    format!(
                        "The listing of the correlation rule ids of tenant {tenant} ended at {} of {} ids",
                        census.held(),
                        census.expected()
                    ),
                    Some(answer.text()),
                )
            })?;
            for batch in batches(&unread) {
                let query = batch
                    .iter()
                    .fold(
                        url::form_urlencoded::Serializer::new(String::new()),
                        |mut query, id| {
                            query.append_pair("ids", id);
                            query
                        },
                    )
                    .finish();
                let what = "reading the correlation rules";
                let answer = self
                    .listed(&format!("{}{RULES}?{query}", self.base), what)
                    .await?;
                let rules = answer
                    .json()
                    .as_ref()
                    .and_then(marked_rules)
                    .ok_or_else(|| self.unreadable(&answer, what))?;
                // A rule asked for is read when an item names it, by its
                // `rule_id` or its `id`, as [`held_rule`] reads one rule.
                if let Some(missing) = batch.iter().find(|id| {
                    !rules
                        .iter()
                        .any(|(rule, version)| rule.id == **id || version.as_deref() == Some(id))
                }) {
                    return Err(refused(
                        self.cx,
                        Some(answer.status),
                        format!(
                            "The read of the correlation rules of tenant {tenant} holds no rule {missing}"
                        ),
                        Some(answer.text()),
                    ));
                }
                marked.extend(rules.into_iter().map(|(rule, _)| rule));
            }
            if ends {
                return Ok(marked);
            }
        }
        Err(refused(
            self.cx,
            None,
            format!(
                "the correlation rule listing of tenant {tenant} is not at its end after {LIST_PAGE_CAP} pages"
            ),
            None,
        ))
    }

    /// The answer of the `GET` of *url*, when it is a 2xx.
    async fn listed(&self, url: &str, what: &str) -> Result<Answer, ConnectorError> {
        let answer = self
            .call(crate::transport::Method::GET, url, None, self.cx.cancel)
            .await?;
        if (200..300).contains(&answer.status) {
            return Ok(answer);
        }
        Err(refused(
            self.cx,
            Some(answer.status),
            format!(
                "Was not able to list rules ({what}) against tenant {} - Error Code {}",
                self.cx.tenant.label.tenant, answer.status
            ),
            Some(answer.text()),
        ))
    }

    fn unreadable(&self, answer: &Answer, what: &str) -> ConnectorError {
        refused(
            self.cx,
            Some(answer.status),
            format!(
                "The answer of {what} against tenant {} holds no readable list",
                self.cx.tenant.label.tenant
            ),
            Some(answer.text()),
        )
    }

    /// A session on *base* instead of the cloud's own, signed in at once:
    /// the address of a stand-in tenant in tests.
    ///
    /// # Errors
    ///
    /// The sign-in's.
    pub async fn connect_at(
        cx: TenantContext<'a>,
        base: &'static str,
    ) -> Result<Self, ConnectorError> {
        let session = Self {
            cx,
            base,
            tokens: Arc::new(TokenCache::new()),
        };
        session
            .tokens
            .token(&cx.tenant.label, base, || sign_in(cx, base))
            .await?;
        Ok(session)
    }

    /// The `GET ?ids=` of the rule *rule_id*, unread.
    async fn read_rule(&self, rule_id: &str) -> Result<Answer, ConnectorError> {
        self.call(
            crate::transport::Method::GET,
            &self.ids_url(rule_id),
            None,
            self.cx.cancel,
        )
        .await
    }

    /// Reads the rule *rule_id* before a deploy writes it, as [`held_rule`]
    /// does: `Ok(None)` when the tenant holds no such rule. A read the tenant
    /// refuses or answers with something unreadable fails the rule with the
    /// HTTP status, never the vendor's text: the write does not follow it.
    async fn read_before_update(&self, rule_id: &str) -> Result<Option<Json>, ConnectorError> {
        let answer = self.read_rule(rule_id).await?;
        held_rule(answer.status, answer.json().as_ref(), rule_id).map_err(|error| {
            refused(
                self.cx,
                error.status,
                format!(
                    "Was not able to read rule with id {rule_id} against tenant {} before \
                     updating it - {}",
                    self.cx.tenant.label.tenant,
                    error.reason()
                ),
                None,
            )
        })
    }

    /// Deletes the rule *permit* is for (`delete_detection_rule`: `DELETE ?ids=`,
    /// 200), and says what came of it ([`Deletion`]). A `DELETE` answered
    /// `404` (CrowdStrike's for a rule it does not hold, and a route's) or
    /// `409` (a rule being deleted) is followed by a read of the rule
    /// (`GET ?ids=`, as drift reads it): only a read that confirms it gone
    /// ([`confirms_gone`]) makes it gone. A rule the read lists `deleting` is
    /// read again, after a pause, [`DELETE_PASSES`] reads in all; else the
    /// `DELETE`'s refusal fails the rule, with what the last read showed
    /// (#3849).
    pub async fn delete_detection_rule(
        &self,
        permit: DeletePermit,
    ) -> Result<Deletion, ConnectorError> {
        let rule_id = permit.spend();
        let rule_id = rule_id.as_str();
        let url = self.ids_url(rule_id);
        let answer = self
            .call(crate::transport::Method::DELETE, &url, None, self.cx.cancel)
            .await?;
        if answer.status == 200 {
            return Ok(Deletion::Deleted);
        }
        let mut detail = "Verify API permission, and check if the rule was not already removed \
                          from the console"
            .to_owned();
        if matches!(answer.status, 404 | 409) {
            let mut pause = DELETING_PAUSE;
            let mut reads = 1;
            let shown = loop {
                let read = self
                    .call(crate::transport::Method::GET, &url, None, self.cx.cancel)
                    .await?;
                match confirms_gone(read.status, read.json().as_ref(), rule_id) {
                    Ok(()) => {
                        return Ok(Deletion::confirmed_gone(answer.earlier_copy_may_have_run));
                    }
                    Err(NotGone::Deleting) if reads < DELETE_PASSES => {}
                    Err(NotGone::Deleting) => {
                        break format!("{} after {DELETE_PASSES} reads", NotGone::Deleting);
                    }
                    Err(shown) => break shown.to_string(),
                }
                tokio::select! {
                    biased;
                    () = self.cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
                    () = tokio::time::sleep(pause) => {}
                }
                pause *= 2;
                reads += 1;
            };
            detail = format!("{detail}; {shown}");
        }
        Err(refused(
            self.cx,
            Some(answer.status),
            format!(
                "Was not able to delete rule with ID {rule_id} against tenant {} - Error Code {}",
                self.cx.tenant.label.tenant, answer.status
            ),
            Some(detail),
        ))
    }

    /// Deletes the rule *permit* is for and creates it again from *create*, the
    /// body of the create that replaces it ([`recreation`]), returning the
    /// new rule's id. A delete that fails fails the rule with the tenant's
    /// refusal and nothing is created: the rule is still there. A create that
    /// fails after the delete went through fails the rule too, with a
    /// message that says the rule was deleted and must be deployed again, and
    /// a partial that makes deployment state forget the id of the deleted
    /// rule ([`RULE_DELETED`]): the next deploy creates the rule.
    async fn recreate(
        &self,
        permit: DeletePermit,
        create: &[u8],
    ) -> Result<String, crate::connector::DeployError> {
        let rule_id = permit.id().to_owned();
        self.delete_detection_rule(permit).await?;
        match self.create_detection_rule(create).await {
            Ok(created) => Ok(created),
            Err(error) => {
                let mut failed = crate::connector::DeployError::from(error);
                let said = format!(
                    "rule {rule_id} was deleted from tenant {} to remove its stop bound and was \
                     not created again: deploy it again to create it",
                    self.cx.tenant.label.tenant
                );
                failed.failure.message = format!("{}; {said}", failed.failure.message);
                let partial = DeployOutcome::new(None, Operation::Update)
                    .with_warnings(vec![DeployWarning::new(RULE_DELETED, said)]);
                Err(failed.with_partial(partial))
            }
        }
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
            .map_err(|error| refused(self.cx, None, error.to_string(), None))?;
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
                Some(started.status),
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
        // Events none of which is an object are not 0 rows.
        if status
            .events
            .as_ref()
            .is_none_or(|events| !events.is_empty() && rows.is_empty())
        {
            return Err(crate::completeness::unanswered(
                PLATFORM,
                tenant,
                "Next-Gen SIEM",
            ));
        }
        let mut warnings = messages_of(&status);
        let completeness = crate::completeness::crowdstrike(
            progress_of(&status).0
                // An event that is no object is a row not shown.
                || status.events.as_ref().is_some_and(|events| events.len() > rows.len()),
            !status.messages.is_empty() || !status.warnings.is_empty(),
        )
        .warn(&mut warnings);
        let kept: Vec<Row> = rows.iter().take(request.limit).cloned().collect();
        Ok(QueryOutcome {
            columns: columns_of(&kept),
            truncated: rows.len() > request.limit,
            rows: kept,
            completeness,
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
            // A poll always says whether the job is done.
            if status.done.get().is_none() {
                return Err(crate::completeness::unanswered(
                    PLATFORM,
                    tenant,
                    "Next-Gen SIEM",
                ));
            }
            if cancelled {
                return Err(refused(
                    self.cx,
                    Some(answer.status),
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
        if crate::error::refuses_credential(answer.status) {
            let needs = if answer.status == 403 {
                "the API client needs the NGSIEM: Read and Write scopes".to_owned()
            } else {
                answer.text_head(500)
            };
            return Err(ConnectorError::authentication(
                PLATFORM,
                tenant,
                Some(answer.status),
                format!(
                    "Next-Gen SIEM could not {action} on {tenant} (HTTP {}): {needs}",
                    answer.status
                ),
            ));
        }
        // A 3xx is a refusal too: a redirect the client could not follow.
        if !(200..300).contains(&answer.status) {
            let detail = answer
                .not_json_detail()
                .or_else(|| Some(answer.text_head(500)).filter(|text| !text.is_empty()));
            return Err(refused(
                self.cx,
                Some(answer.status),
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
                Some(answer.status),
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
#[derive(Debug)]
pub struct Crowdstrike {
    tokens: Arc<TokenCache>,
    /// Each tenant's marked rules, listed once a run for adoption by marker
    /// (#4228). A registry, so a run, has its own platform.
    marked: Listings<Vec<Marked>>,
    /// The API's address when it is not the tenant's cloud: a stand-in's, in
    /// tests ([`Crowdstrike::at`]).
    base: Option<&'static str>,
    /// The read-only backtester (`Platform::backtester`), on the same tokens.
    backtest: crate::backtest::crowdstrike::CrowdstrikeBacktest,
}

impl Default for Crowdstrike {
    fn default() -> Self {
        Self::with_tokens(Arc::default())
    }
}

impl Crowdstrike {
    /// A platform with no token yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// A platform whose tokens are kept in *tokens*.
    pub fn with_tokens(tokens: Arc<TokenCache>) -> Self {
        Self {
            backtest: crate::backtest::crowdstrike::CrowdstrikeBacktest::new(Arc::clone(&tokens)),
            tokens,
            marked: Listings::default(),
            base: None,
        }
    }

    /// A platform that sends its deploys to *base* instead of the tenant's
    /// cloud: the address of a stand-in tenant in tests.
    #[must_use]
    pub fn at(base: &'static str) -> Self {
        Self {
            base: Some(base),
            ..Self::default()
        }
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
            base: match self.base {
                Some(base) => base,
                None => base_api(cx)?,
            },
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

    /// A run of deploys to the tenant starts: its marker listing from an
    /// earlier run is forgotten, so this run lists the tenant afresh (an SDK
    /// connection begins again once its tenant state is stale); then
    /// [`Deployer::open`].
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

    /// Creates (`POST`), updates or disables (`PATCH` of the compiled
    /// one-rule list, after a read of the rule: nothing is sent when the
    /// tenant holds what it would write) or deletes (`DELETE ?ids=`) one rule; the remote id
    /// is the created rule's, or *request*'s for an update. The tenant is
    /// signed in first (on its kept token, if any): a sign-in that fails,
    /// whatever the answer, fails the tenant, as `opentide deploy` stops it,
    /// since no rule can deploy without a token.
    ///
    /// A request that adopts ([`DeployRequest::adopt`], #4228) looks the rule
    /// up by its opentide marker first, over one listing of the tenant's
    /// rules per tenant per run ([`adopt::deploy`]): the one rule found is
    /// updated (or disabled, or deleted) by its id, which is recorded
    /// ([`RULE_ADOPTED`]); several fail [`RULE_DUPLICATED`]; a listing that
    /// fails fails [`RULE_LOOKUP_FAILED`], or the tenant when it fails the way
    /// that stops it. Nothing is written in either case. A recorded rule the
    /// tenant does not hold is looked up the same way, by the seam, before
    /// anything is written (row 3b): never created again here.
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
            // An adoption names the rule by its UUID; any other request by
            // its recorded id, its UUID being the request's own
            // ([`DeployRequest::uuid`]): a request that names none is never
            // looked up.
            let uuid = if request.adopt {
                request.rule_id.clone()
            } else {
                request.uuid.clone().unwrap_or_default()
            };
            let tenant = cx.tenant.label.tenant.as_str();
            let forget = |id: &str| self.marked.forget(tenant, id);
            // A recorded rule's marker that is not a UUID names no rule, but the
            // listing still says whether the recorded id is gone.
            let lookup =
                (marker::is_uuid(&uuid) || !request.adopt && request.uuid.is_some()).then(|| {
                    Lookup {
                        marked: &self.marked,
                        tenant,
                        uuid: &uuid,
                        bound: &request.bound_elsewhere,
                    }
                });
            let find = |gone: Option<String>| {
                let (lookup, session) = (&lookup, &session);
                async move {
                    match lookup {
                        Some(lookup) => lookup.listing(session, gone.as_deref()).await,
                        None => Err(unmarked(request, tenant)),
                    }
                }
            };
            let apply = |target: Target| async {
                let addressed = target.id().map(str::to_owned);
                let sent = apply(&session, request, target).await;
                match (&addressed, &sent) {
                    // The rule this run created is found by its marker for
                    // the rest of the run.
                    (None, Ok(Sent::Done(done))) => {
                        if let (Some(id), Some(lookup)) = (&done.remote_id, &lookup) {
                            lookup.created(id);
                        }
                    }
                    // A rule the run deleted is never found again in the run
                    // (a delete then a create of the same rule on one SDK
                    // connection); one answered not found is listed again.
                    (Some(id), Ok(Sent::Gone(_))) => {
                        if lookup.is_none() || !adopt::looks_up_gone(request, id) {
                            self.marked.doubt(tenant, id);
                        }
                    }
                    // A rule recreated (a stop bound the block no longer sets,
                    // [`recreation`]) is deleted and made again under a new
                    // id: the run finds the new one, never the deleted.
                    (Some(id), Ok(Sent::Done(done))) if matches!(&done.id_change, Some(IdChange::Record(new)) if new != id) =>
                    {
                        forget(id);
                        if let (Some(IdChange::Record(new)), Some(lookup)) =
                            (&done.id_change, &lookup)
                        {
                            lookup.created(new);
                        }
                    }
                    (Some(id), Ok(Sent::Done(_))) if request.operation == Operation::Delete => {
                        forget(id);
                    }
                    _ => {}
                }
                sent
            };
            adopt::deploy(&CODES, (tenant, request), find, apply).await
        })
    }

    /// A pull request's staging copy, deleted once its ownership is checked
    /// (deployment-state "The ownership check", crowdstrike-1.0 "Inflight id
    /// record"). An id that is not a Falcon rule id exactly as passed (one or
    /// more letters, digits, `_` and `-`: no padding, no comma) is
    /// [`Retired::Left`], with nothing sent. The tenant is then signed in, as
    /// for a deploy. The rule is read by its id
    /// (`GET entities/rules/v1?ids=<id>`, [`held_rule`]): one the read does
    /// not find is [`Retired::Gone`]; one whose description's last non-empty
    /// line is not the marker `opentide: <uuid>`, compared exactly, is
    /// [`Retired::Left`]. Then the delete a deploy makes
    /// ([`Session::delete_detection_rule`]): a `404` or `409` the read-back
    /// confirms gone is [`Retired::Gone`]. A `displaced` copy
    /// ([`StagedDelete::displaced`]) is deleted without the read. A copy
    /// deleted or gone leaves the run's listing, so a later adoption in the
    /// run never finds it.
    ///
    /// # Errors
    ///
    /// A read that fails or cannot be read ([`RULE_LOOKUP_FAILED`]: nothing is
    /// deleted) or a delete the tenant refuses is the rule's failure; refused
    /// credentials (a sign-in that fails, a `401` or `403` on the read or the
    /// delete) or no answer stop the tenant.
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

impl Crowdstrike {
    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        // Only the exact id the caller checked is acted on, and only one: an id
        // that is padded, or holds anything but letters, digits, `_` and `-`
        // (a comma would name a second rule in `?ids=`), is left, never
        // normalised.
        let id = request.id();
        if !is_rule_id(id) {
            return Ok(Retired::Left(format!(
                "{id:?} is not a CrowdStrike rule id"
            )));
        }
        self.sign_in(cx).await.map_err(|error| {
            let mut failed = DeployError::from(error);
            failed.scope = DeployScope::Tenant;
            failed
        })?;
        let session = self.session(cx)?;
        if request.marker_required() {
            let Some(rule) = read_staged(&session, id).await? else {
                self.marked.doubt(tenant, id);
                return Ok(Retired::Gone);
            };
            let description = rule.get("description").and_then(Json::as_str);
            if !description.is_some_and(|text| marker::description_marks(text, request.uuid())) {
                return Ok(Retired::Left(format!(
                    "CrowdStrike rule {id} does not carry the marker \"{}{}\"",
                    marker::DESCRIPTION_MARKER,
                    request.uuid()
                )));
            }
        }
        let permit = match request.permit(&format!("CrowdStrike rule {id}"), tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        let deleted = session.delete_detection_rule(permit).await;
        let gone = deleted.map_err(|error| {
            // A `403` refuses the credentials; a `401` already did: it gets a
            // new token and one resend, and a second is the credentials'
            // refusal ([`ConnectorError::Authentication`]).
            let credentials = matches!(
                &error,
                ConnectorError::Refused {
                    status: Some(403),
                    ..
                }
            );
            let mut failed = DeployError::from(error);
            if credentials {
                failed.scope = DeployScope::Tenant;
            }
            failed
        })?;
        if gone == Deletion::AlreadyGone {
            self.marked.doubt(tenant, id);
            Ok(Retired::Gone)
        } else {
            self.marked.forget(tenant, id);
            Ok(Retired::Deleted)
        }
    }
}

/// The rule *id* read by its id for a staging retire (`GET ?ids=<id>`,
/// [`held_rule`]): `None` when the tenant does not hold it.
///
/// # Errors
///
/// [`RULE_LOOKUP_FAILED`], the rule's failure, for a read refused or that
/// cannot be read; the tenant's for refused credentials (`401`, `403`), a
/// `404` that is the route's, or no answer.
async fn read_staged(session: &Session<'_>, id: &str) -> Result<Option<Json>, DeployError> {
    let tenant = session.cx.tenant.label.tenant.as_str();
    let answer = session.read_rule(id).await.map_err(DeployError::from)?;
    held_rule(answer.status, answer.json().as_ref(), id).map_err(|error| {
        let mut failure = DeployFailure::new(
            RULE_LOOKUP_FAILED,
            format!(
                "CrowdStrike rule {id} of tenant {tenant:?} could not be read ({}); it is left \
                 for the next run",
                error.reason()
            ),
        )
        .with_field("platform", PLATFORM)
        .with_field("tenant", tenant);
        failure.status = error.status;
        if error.stops_the_tenant() {
            DeployError::tenant(failure)
        } else {
            DeployError::rule(failure)
        }
    })
}

/// The lookup by opentide marker (a description's last line
/// `opentide: <uuid>`) of one rule on one tenant, over the run's listing of
/// that tenant.
struct Lookup<'s> {
    marked: &'s Listings<Vec<Marked>>,
    tenant: &'s str,
    uuid: &'s str,
    /// The ids bound to other rules ([`DeployRequest::bound_elsewhere`]):
    /// never this rule's, whatever marker they carry.
    bound: &'s [String],
}

impl Lookup<'_> {
    /// The ids of the rules that carry the marker, in listing order, but the
    /// ids bound to other rules. The run's listing is read once and kept; a
    /// listing that failed is not, so the next lookup lists again.
    /// [`Listing::StillListed`] when the tenant still lists *gone*, the
    /// recorded id it answered not found ([`Listings::proving`]).
    ///
    /// # Errors
    ///
    /// [`RULE_LOOKUP_FAILED`] as the rule's failure when the listing failed;
    /// the tenant's failure when the listing failed as a deploy's own calls
    /// fail the tenant (the credentials refused, the tenant unreachable).
    async fn listing(
        &self,
        session: &Session<'_>,
        gone: Option<&str>,
    ) -> Result<Listing, DeployError> {
        let tenant = self.tenant;
        let listing = self
            .marked
            .proving(tenant, gone, || session.list_marked())
            .await
            .map_err(|error| {
                let reason = error.to_string();
                let failed = DeployError::from(error);
                if failed.scope == DeployScope::Tenant {
                    return failed;
                }
                DeployError::rule(
                    DeployFailure::new(
                        RULE_LOOKUP_FAILED,
                        format!(
                            "the CrowdStrike correlation rules of tenant {tenant:?} could not be \
                             listed ({reason})"
                        ),
                    )
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant),
                )
            })?;
        let Some(listing) = listing else {
            return Ok(Listing::StillListed);
        };
        Ok(Listing::Complete(
            marker::ids_marked(&listing, self.uuid)
                .into_iter()
                .filter(|id| !self.bound.iter().any(|bound| bound == id))
                .map(str::to_owned)
                .collect(),
        ))
    }

    /// Adds the rule this run just created, *id*, to the run's listing under
    /// the lookup's marker, so a later lookup of the rule in the run finds it
    /// rather than creating it again.
    fn created(&self, id: &str) {
        let marked = Marked {
            id: id.to_owned(),
            uuids: marker::is_uuid(self.uuid)
                .then(|| self.uuid.to_owned())
                .into_iter()
                .collect(),
        };
        self.marked.record(self.tenant, id, marked);
    }
}

/// Why a request whose UUID names no marker is not looked up: an adoption is
/// decided by its marker alone, so it fails [`RULE_LOOKUP_FAILED`] and
/// nothing is written. Never an empty listing, which would say the tenant was
/// read (a recorded rule answered not found is looked for by its id instead).
fn unmarked(request: &DeployRequest, tenant: &str) -> DeployError {
    DeployError::rule(
        DeployFailure::new(
            RULE_LOOKUP_FAILED,
            format!(
                "{:?} is not a UUID, so no marker can name it",
                request.rule_id
            ),
        )
        .with_field("platform", PLATFORM)
        .with_field("tenant", tenant),
    )
}

/// *body* as the update of the rule *id*: a create's rule (an adoption sends
/// the create body) becomes the one-rule list
/// ([`opentide_compile::crowdstrike::update_rule`]); an update's list takes
/// *id* as its rule's id. A body that is neither is sent as it is.
fn update_body(body: &[u8], id: &str) -> Vec<u8> {
    let rule = match serde_json::from_slice::<Json>(body) {
        Ok(rule @ Json::Object(_)) => opentide_compile::crowdstrike::update_rule(&rule, id),
        Ok(Json::Array(mut items)) if items.len() == 1 => {
            let mut rule = items.remove(0);
            match &mut rule {
                Json::Object(object) if object.get("id").and_then(Json::as_str) != Some(id) => {
                    object.insert("id".into(), id.into());
                }
                _ => return body.to_vec(),
            }
            rule
        }
        _ => return body.to_vec(),
    };
    serde_json::to_vec(&Json::Array(vec![rule])).unwrap_or_else(|_| body.to_vec())
}

/// *body* as the create of its rule: an update's one-rule list (a recorded
/// rule the tenant lost, created again) becomes the rule without its `id`
/// ([`created_from`]); a create's rule, or a body that is neither, is sent as
/// it is.
fn create_body(body: &[u8]) -> Vec<u8> {
    one_rule(body)
        .and_then(created_from)
        .unwrap_or_else(|| body.to_vec())
}

/// *body* with the stop bound *stop* in its rule's schedule: what a run that
/// keeps the bound the tenant holds ([`STOP_BOUND_KEPT`]) sends, and what the
/// rule is held to once it has. *body* is a create's rule, an update's
/// one-rule list, or the dry run's one write of either
/// ([`crate::drift::sent_body`]); any other is returned as it is.
#[must_use]
pub fn with_stop(body: &Json, stop: &str) -> Json {
    match body {
        Json::Array(items) => match items.as_slice() {
            [write] if write.get("url").is_some() && write.get("body").is_some() => {
                let mut write = write.clone();
                if let Json::Object(members) = &mut write
                    && let Some(sent) = members.get_mut("body")
                {
                    *sent = with_stop(sent, stop);
                }
                Json::Array(vec![write])
            }
            [rule @ Json::Object(_)] => Json::Array(vec![with_stop(rule, stop)]),
            _ => body.clone(),
        },
        Json::Object(_) => {
            let mut rule = body.clone();
            if let Json::Object(members) = &mut rule
                && let Some(Json::Object(operation)) = members.get_mut("operation")
            {
                operation.insert("stop_on".into(), stop.into());
            }
            rule
        }
        _ => body.clone(),
    }
}

/// The stop bound the deploy *done* left on the tenant's rule though the block
/// no longer sets one ([`STOP_BOUND_KEPT`]).
#[must_use]
pub fn kept_stop(done: &DeployOutcome) -> Option<&str> {
    let kept = (done.events.iter()).find(|event| event.name == STOP_BOUND_KEPT)?;
    let mut fields = kept.fields.iter();
    fields
        .find(|(key, _)| key == "stop_on")
        .map(|(_, stop)| stop.as_str())
}

/// The warning for the rule *id* of *tenant*, updated but for the stop bound
/// its block no longer sets; whether the deployment shard names it (*bound*).
fn stop_kept(tenant: &str, id: &str, bound: bool) -> DeployWarning {
    let whose = if bound {
        "the deployment shard binds this id for production"
    } else {
        "no deployment shard says it is not production's"
    };
    DeployWarning::new(
        opentide_compile::state_plan::SHARD_KEPT,
        format!(
            "rule {id} on tenant {:?} keeps its stop bound: removing one takes deleting the rule \
             and creating it again, {whose}, and this run cannot persist state. The rest of the \
             rule is as the block says; the next production run (--strategy RELEASE on the default branch) \
             creates the rule again.",
            tenant.trim()
        ),
    )
}

/// Whether *request* may delete the rule *id* to create it again without its
/// stop bound: the permit, or `None` with why the bound stays among
/// *warnings*. The rest of the update is sent either way.
///
/// Row 3c (deployment-state 1.45): the rule production's binding names keeps
/// its id in a run that cannot persist state, as does any rule while
/// production's binding is not written, and any found by its marker: the shard
/// this run reads may be older than production's rule (#4895). For the same
/// reason a rule recorded under another id than the shard's is the change's own
/// only while the tenant holds the shard's.
///
/// # Errors
///
/// The shard's rule cannot be read, or nobody can say whose *id* is
/// ([`DELETE_UNDECIDED`]): nothing was sent.
async fn permit_to_recreate(
    session: &Session<'_>,
    request: &DeployRequest,
    id: &str,
    warnings: &mut Vec<DeployWarning>,
) -> Result<Option<DeletePermit>, DeployError> {
    let tenant = session.cx.tenant.label.tenant.as_str();
    let by_marker = request.adopt || id != request.rule_id;
    let bound = request.shard_bound.as_deref();
    let is_bound = bound == Some(id);
    let kept = request.keep_bound.is_some()
        && match bound {
            Some(bound) if !is_bound && !by_marker => {
                session.read_before_update(bound).await?.is_none()
            }
            _ => true,
        };
    if kept {
        warnings.push(stop_kept(tenant, id, is_bound));
        return Ok(None);
    }
    // Made again for every change that uses it, disabled or not.
    let replacing = request.cleared().on_account_of(Reason::Replaced);
    match replacing.permit(id, Identity::Recorded) {
        Ok(permit) => Ok(Some(permit)),
        // Nobody can say whose it is: not a bound kept on purpose.
        Err(why) if undecided(why) => {
            let what = format!("nothing was sent: CrowdStrike rule {id}");
            Err(DeployError::rule(DeployFailure::new(
                DELETE_UNDECIDED,
                refused_naming(&what, (tenant, request.bound_unknown.as_deref()), why),
            )))
        }
        // As the row above, of a rule the clearance keeps.
        Err(why) => {
            let what = format!(
                "rule {id} keeps its stop bound: removing one takes deleting the rule and \
                 creating it again, and that rule"
            );
            warnings.push(kept_undeleted(&what, tenant, why));
            Ok(None)
        }
    }
}

/// *request* sent to *target* (the rule found by its marker, or a create):
/// what [`Deployer::deploy`] reports. A recorded rule the tenant does not
/// hold is [`Sent::Gone`], nothing written: [`adopt::deploy`] looks it up by
/// its marker (row 3b), then adopts it, creates it again or reports it gone.
async fn apply(
    session: &Session<'_>,
    request: &DeployRequest,
    target: Target,
) -> Result<Sent, DeployError> {
    let mut events = Vec::new();
    let mut warnings = Vec::new();
    let mut id_change = None;
    let remote_id = match target {
        Target::Create => Some(
            session
                .create_detection_rule(&create_body(&request.body))
                .await?,
        ),
        Target::Delete(permit) => {
            let id = permit.id().to_owned();
            let deletion = session.delete_detection_rule(permit).await?;
            if deletion != Deletion::Deleted {
                if deletion == Deletion::AlreadyGone {
                    events.push(
                        DeployEvent::new(crate::connector::RULE_GONE).with_field("rule_id", id),
                    );
                }
                return Ok(Sent::Gone(DeployOutcome {
                    id_change: None,
                    sysdig: None,
                    sysdig_beside: None,
                    events,
                    remote_id: None,
                    operation: request.operation,
                    warnings: Vec::new(),
                    released: false,
                }));
            }
            None
        }
        Target::Existing(mut id) => {
            // Read before writing: a rule the tenant already holds as the
            // update would write it is not written (`unchanged`), so its
            // modification time stays.
            let held = session.read_before_update(&id).await?;
            if held.is_none() && (request.adopt || request.uuid.is_some()) {
                // Nothing written: the seam looks the rule up. A request
                // that names no rule UUID (the SDK's) is never looked up: its
                // update is written as before, and the tenant answers it.
                return Ok(Sent::Gone(DeployOutcome::new(None, request.operation)));
            }
            let mut body = update_body(&request.body, &id);
            let recreated = held.as_ref().and_then(|held| recreation(&body, held));
            let removes_stop = recreated.is_some();
            let recreated = match recreated {
                Some(create) => permit_to_recreate(session, request, &id, &mut warnings)
                    .await?
                    .map(|permit| (permit, create)),
                None => None,
            };
            // The rule is sent, compared and later verified with the bound the
            // run leaves on it: a difference the run chose is none (#4839).
            let left = held.as_ref().and_then(|held| bound(held, "stop_on"));
            if let Some(stop) = left.filter(|_| removes_stop && recreated.is_none()) {
                if let Ok(sent) = serde_json::from_slice::<Json>(&body) {
                    body = serde_json::to_vec(&with_stop(&sent, stop)).unwrap_or(body);
                }
                events.push(
                    DeployEvent::new(STOP_BOUND_KEPT)
                        .with_field("rule_id", id.as_str())
                        .with_field("stop_on", stop),
                );
            }
            if let Some((permit, create)) = recreated {
                // A stop bound the block no longer sets cannot be cleared by
                // a `PATCH`: delete the rule, create it again, and hand its
                // new id to deployment state.
                let created = session.recreate(permit, &create).await?;
                events.push(
                    DeployEvent::new(RULE_RECREATED)
                        .with_field("rule_id", id)
                        .with_field("new_rule_id", created.clone())
                        .with_field("reason", "a stop bound was removed"),
                );
                id_change = Some(IdChange::Record(created.clone()));
                id = created;
            } else if held
                .as_ref()
                .is_some_and(|held| update_is_unchanged(&body, held))
            {
                events.push(DeployEvent::new(RULE_UNCHANGED).with_field("rule_id", id.as_str()));
            } else {
                session.update_detection_rule(&id, &body).await?;
            }
            Some(id)
        }
    };
    Ok(Sent::Done(DeployOutcome {
        id_change,
        sysdig: None,
        sysdig_beside: None,
        events,
        remote_id,
        operation: request.operation,
        warnings,
        released: false,
    }))
}

impl crate::connector::Auditor for Crowdstrike {
    /// `GET /correlation-rules/entities/rules/v1?ids=` for the one rule, on
    /// the tenant's token, and the verdict of [`unchanged`]. A rule the read
    /// omits is missing, expected disabled or not.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        Box::pin(async move {
            self.sign_in(cx).await?;
            let session = self.session(cx)?;
            let held = session.get_rules(&request.rule_id).await?;
            Ok(audit_held(request, held.as_ref()))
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
                    None,
                    "a Next-Gen SIEM search reads one repository: pass --index once".to_owned(),
                    Some(format!("got {}", request.index.join(", "))),
                ));
            }
            self.session(cx)?.search(request).await
        })
    }
}

impl Platform for Crowdstrike {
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

    fn prober(&self) -> Option<&dyn Prober> {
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

    use crate::connector::AuditState;
    use serde_json::json;

    fn parsed(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    fn held_of(status: u16, text: &str) -> Result<Option<Json>, AuditError> {
        held_rule(status, Some(&parsed(text)), "r1")
    }

    const MARKED: &str = "00000000-0000-4000-8003-000000000051";
    /// A marker held in another case is read as held, so it is not ours.
    const UPPER: &str = "00000000-0000-4000-8003-00000000005A";

    /// #4233: an adoption's create body, or an update's list, is sent as the
    /// update of the rule found.
    #[test]
    fn a_body_is_the_update_of_the_rule_it_is_sent_to() {
        let sent = |body: &[u8], id: &str| -> serde_json::Value {
            serde_json::from_slice(&update_body(body, id)).unwrap()
        };
        // A create's rule becomes the one-rule list, the id last, the
        // tactic and technique cleared.
        assert_eq!(
            sent(br#"{"name": "n", "tactic": "TA0002"}"#, "held"),
            json!([{"name": "n", "tactic": "TA0002", "technique": "", "id": "held"}])
        );
        // An update's list is sent to the rule found: its id is replaced.
        assert_eq!(
            sent(br#"[{"name": "n", "id": "stale"}]"#, "held"),
            json!([{"name": "n", "id": "held"}])
        );
        assert_eq!(
            sent(br#"[{"name": "n"}]"#, "held"),
            json!([{"name": "n", "id": "held"}])
        );
        // An update already to the rule is the bytes it was.
        let same = br#"[ {"name":"n", "id":"held"} ]"#;
        assert_eq!(update_body(same, "held"), same);
        // Anything else is sent as it is.
        for body in [
            &br#"[{"id": "a"}, {"id": "b"}]"#[..],
            br#"[]"#,
            br#"[7]"#,
            br#"7"#,
            b"not json",
            b"",
        ] {
            assert_eq!(update_body(body, "held"), body);
        }
    }

    /// A recorded rule the tenant lost is created again from the update's
    /// rule: no `id`, no tactic or technique sent as `""`, a stop kept when
    /// the rule sets one and dropped when it is empty.
    #[test]
    fn an_update_is_the_create_of_its_rule_without_what_only_an_update_sends() {
        let made = |body: &[u8]| -> serde_json::Value {
            serde_json::from_slice(&create_body(body)).unwrap()
        };
        assert_eq!(
            made(br#"[{"name":"n","tactic":"","technique":"","id":"stale"}]"#),
            json!({"name": "n"})
        );
        assert_eq!(
            made(br#"[{"name":"n","tactic":"TA0002","technique":"T1059","id":"stale"}]"#),
            json!({"name": "n", "tactic": "TA0002", "technique": "T1059"})
        );
        assert_eq!(
            made(br#"[{"name":"n","operation":{"stop_on":"2030-01-01T00:00:00Z"},"id":"s"}]"#),
            json!({"name": "n", "operation": {"stop_on": "2030-01-01T00:00:00Z"}})
        );
        assert_eq!(
            made(br#"[{"name":"n","operation":{"stop_on":"","start_on":"x"},"id":"s"}]"#),
            json!({"name": "n", "operation": {"start_on": "x"}})
        );
        assert_eq!(
            made(br#"[{"name":"n","operation":{"stop_on":null},"id":"s"}]"#),
            json!({"name": "n", "operation": {}})
        );
        // A create's rule and anything else is sent as it is.
        for body in [
            &br#"{"name": "n", "id": "kept"}"#[..],
            br#"[{"id": "a"}, {"id": "b"}]"#,
            br#"[]"#,
            br#"[7]"#,
            b"not json",
            b"",
        ] {
            assert_eq!(create_body(body), body);
        }
    }

    /// #4233: each rule is the `rule_id` (not the version `id`) and the
    /// marker UUID its description ends with; an item without a text `rule_id`
    /// makes the answer unreadable.
    #[test]
    fn a_rule_is_its_rule_id_and_the_markers_of_its_description() {
        let body = parsed(&format!(
            r#"{{"resources":[
              {{"id":"v1","rule_id":"a","description":"Finds X.\nopentide: {MARKED}"}},
              {{"id":"v2","rule_id":"b","description":"mentions opentide: {MARKED} in words"}},
              {{"id":"v3","rule_id":"c"}},
              {{"rule_id":"d","description":"opentide: {MARKED}\nopentide: {MARKED}\n\n"}},
              {{"rule_id":"f","description":"opentide: {MARKED}\nmore text"}},
              {{"rule_id":"e","description":"opentide: {UPPER}"}}
            ]}}"#
        ));
        let m = |id: &str, uuids: &[&str]| Marked {
            id: id.to_owned(),
            uuids: uuids.iter().map(|u| (*u).to_owned()).collect(),
        };
        let rules: Vec<Marked> = marked_rules(&body)
            .unwrap()
            .into_iter()
            .map(|(rule, _)| rule)
            .collect();
        assert_eq!(
            rules,
            vec![
                m("a", &[MARKED]),
                m("b", &[]),
                m("c", &[]),
                m("d", &[MARKED]),
                m("f", &[]),
                m("e", &[UPPER]),
            ]
        );
        assert_eq!(
            marked_rules(&parsed(r#"{"resources":[]}"#)).unwrap(),
            vec![]
        );
        // The version `id` is kept beside the rule, for the check that every
        // id asked for was read.
        assert_eq!(
            marked_rules(&parsed(
                r#"{"resources":[{"id":"v1","rule_id":"r1"},{"rule_id":"r2"}]}"#
            ))
            .unwrap()
            .into_iter()
            .map(|(rule, version)| (rule.id, version))
            .collect::<Vec<_>>(),
            vec![
                ("r1".to_owned(), Some("v1".to_owned())),
                ("r2".to_owned(), None)
            ]
        );
        for bad in [
            r#"{"resources":{}}"#,
            r#"{"errors":[]}"#,
            "[]",
            r#"{"resources":[{"id":"v"}]}"#,
            r#"{"resources":[{"rule_id":7}]}"#,
            r#"{"resources":[{"rule_id":"a"},"x"]}"#,
            r#"{"resources":[{"rule_id":"a","description":["x"]}]}"#,
        ] {
            assert!(marked_rules(&parsed(bad)).is_none(), "{bad}");
        }
    }

    #[test]
    fn a_page_of_ids_is_its_resources_and_the_total_it_names() {
        assert_eq!(
            listed_ids(&parsed(
                r#"{"resources":["a","b"],"meta":{"pagination":{"total":5,"offset":0}}}"#
            )),
            Some((vec!["a".to_owned(), "b".to_owned()], Some(5)))
        );
        assert_eq!(
            listed_ids(&parsed(r#"{"resources":[]}"#)),
            Some((vec![], None))
        );
        assert_eq!(
            listed_ids(&parsed(r#"{"resources":["a"],"meta":{}}"#)),
            Some((vec!["a".to_owned()], None))
        );
        assert_eq!(listed_ids(&parsed(r#"{"resources":["a",1]}"#)), None);
        assert_eq!(listed_ids(&parsed(r#"{"resources":"a"}"#)), None);
        assert_eq!(listed_ids(&parsed(r#"{"meta":{}}"#)), None);
    }

    /// The listing ends on the total, never on a short page alone.
    #[test]
    fn a_listing_ends_on_the_total_never_on_a_short_page_alone() {
        let ends = |taken: usize, read: usize, total: u64| {
            let mut census = crate::paging::Census::new().total(total);
            for id in 0..read {
                census = census.item(Some(format!("rule-{id}"))).0;
            }
            listing_ends(taken, &census)
        };
        assert_eq!(ends(100, 100, 101), Some(false));
        assert_eq!(ends(100, 100, 100), Some(true));
        assert_eq!(ends(100, 200, 199), Some(true));
        assert_eq!(ends(2, 102, 102), Some(true));
        assert_eq!(ends(2, 102, 103), None);
        assert_eq!(ends(99, 99, 100), None);
        assert_eq!(ends(0, 0, 0), Some(true));
        assert_eq!(ends(0, 0, 1), None);
    }

    /// The reads take at most 100 ids: 101 are a batch of 100 and one.
    #[test]
    fn ids_are_read_in_batches_of_at_most_a_hundred() {
        let ids = |n: usize| (0..n).map(|i| format!("id{i}")).collect::<Vec<_>>();
        let sizes = |n: usize| batches(&ids(n)).map(<[String]>::len).collect::<Vec<_>>();
        assert_eq!(sizes(0), Vec::<usize>::new());
        assert_eq!(sizes(1), vec![1]);
        assert_eq!(sizes(99), vec![99]);
        assert_eq!(sizes(100), vec![100]);
        assert_eq!(sizes(101), vec![100, 1]);
        assert_eq!(sizes(200), vec![100, 100]);
        let all = ids(101);
        let second: Vec<&String> = batches(&all).nth(1).unwrap().iter().collect();
        assert_eq!(second, vec![&"id100".to_owned()]);
    }

    /// A rule read back with the marker is unchanged; one deployed before
    /// the marker, without it, differs so the next update adds it.
    #[test]
    fn a_rule_read_back_with_the_marker_is_unchanged_and_without_it_is_not() {
        let marked = format!("D\n\nopentide: {MARKED}");
        let expected = with(&sent(), "description", Some(marked.clone().into()));
        let with_marker = with(&held(), "description", Some(marked.into()));
        assert!(unchanged(&with_marker, &expected));
        assert!(differences(&with_marker, &expected).is_empty());
        // Deployed before: the tenant holds "D", the update sends the marker.
        assert!(!unchanged(&held(), &expected));
        let found = differences(&held(), &expected);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].path, "description");
        // The marker removed on the tenant is drift too.
        assert!(!unchanged(&with_marker, &sent()));
    }

    #[test]
    fn held_rule_reads_only_the_item_of_the_id() {
        let one = held_of(200, r#"{"resources":[{"id":"r1","name":"a"}],"errors":[]}"#);
        assert_eq!(one.unwrap().unwrap().get("name"), Some(&"a".into()));
        let omitted = |text| held_of(200, text).unwrap();
        assert_eq!(omitted(r#"{"resources":[],"errors":[]}"#), None);
        assert_eq!(omitted(r#"{"resources":[],"errors":null}"#), None);
        assert_eq!(omitted(r#"{"resources":[]}"#), None);
        assert_eq!(omitted(r#"{"resources":[{"id":"r2"}]}"#), None);
        // CrowdStrike's read of a deleted rule: `200` with a `404` error,
        // one or more of them (#3849).
        assert_eq!(
            omitted(r#"{"resources":[],"errors":[{"code":404,"message":"not found"}]}"#),
            None
        );
        assert_eq!(
            omitted(r#"{"resources":[],"errors":[{"code":404},{"code":404}]}"#),
            None
        );
        // The rule by its `rule_id`, its `id` a version's (#3849); an item
        // of another rule whose version id is not this one is not it.
        let by_rule_id = held_of(
            200,
            r#"{"resources":[{"id":"v7","rule_id":"r1","name":"b"}],"errors":[]}"#,
        );
        assert_eq!(by_rule_id.unwrap().unwrap().get("name"), Some(&"b".into()));
        assert_eq!(
            omitted(r#"{"resources":[{"id":"v7","rule_id":"r2"}],"errors":[]}"#),
            None
        );
        // Not the envelope, an item that is no object, two items for one id,
        // an omitted id with an error listed that is not a `404`: unreadable,
        // never a pass.
        for text in [
            r#"[]"#,
            r#"{"errors":[]}"#,
            r#"{"resources":{"id":"r1"}}"#,
            r#"{"resources":["r1"]}"#,
            r#"{"resources":[{"id":"r1"},{"id":"r1"}]}"#,
            r#"{"resources":[{"id":"r1"},{"id":"v2","rule_id":"r1"}]}"#,
            r#"{"resources":[],"errors":[{"code":403,"message":"denied"}]}"#,
            r#"{"resources":[],"errors":[{"code":404},{"code":500}]}"#,
            r#"{"resources":[],"errors":[{"code":"404"}]}"#,
            r#"{"resources":[],"errors":[{"message":"not found"}]}"#,
            // An error in any form, not only a list of them.
            r#"{"resources":[],"errors":{"code":404,"message":"denied"}}"#,
            r#"{"resources":[],"errors":{}}"#,
            r#"{"resources":[],"errors":"denied"}"#,
            r#"{"resources":[{"id":"r1"}],"errors":{"message":"x"}}"#,
        ] {
            let error = held_of(200, text).unwrap_err();
            assert_eq!(error.class, AuditFailure::Unreadable, "{text}");
        }
        assert_eq!(
            held_rule(200, None, "r1").unwrap_err().class,
            AuditFailure::Unreadable
        );
    }

    #[test]
    fn held_rule_404_is_missing_only_when_it_names_the_rule() {
        let named = r#"{"errors":[{"code":404,"message":"rule r1 was not found"}]}"#;
        assert_eq!(held_of(404, named).unwrap(), None);
        for text in [
            r#"{"errors":[{"code":404,"message":"rule r10 was not found"}]}"#.replace("r10", "x"),
            r#"{"errors":[]}"#.to_owned(),
            r#"{"errors":[{"code":404}]}"#.to_owned(),
        ] {
            let error = held_of(404, &text).unwrap_err();
            assert_eq!(error.class, AuditFailure::Route, "{text}");
        }
        assert_eq!(
            held_rule(404, None, "r1").unwrap_err(),
            AuditError::with_status(AuditFailure::Route, 404)
        );
        let status = |status| held_rule(status, None, "r1").unwrap_err();
        assert_eq!(status(401).class, AuditFailure::Authentication);
        assert_eq!(status(403).class, AuditFailure::Authentication);
        assert_eq!(status(429).class, AuditFailure::Unavailable);
        assert_eq!(status(503).class, AuditFailure::Unavailable);
    }

    /// Only a 2xx confirms a rule gone (#3849): one that lists no item for
    /// it. A rule listed `deleting` is still held, told apart from one in
    /// another status; a `404`, even one naming the rule, any other status,
    /// and a body that is not the envelope do not confirm it, and say so.
    #[test]
    fn a_rule_is_confirmed_gone_only_by_a_2xx_that_does_not_hold_it() {
        let gone = |status, text: &str| confirms_gone(status, Some(&parsed(text)), "r1");
        for (status, text) in [
            (200, r#"{"resources":[],"errors":[]}"#),
            (
                200,
                r#"{"resources":[],"errors":[{"code":404,"message":"x"}]}"#,
            ),
            (299, r#"{"resources":[{"id":"r2"}]}"#),
        ] {
            assert_eq!(gone(status, text), Ok(()), "{status} {text}");
        }
        for text in [
            r#"{"resources":[{"id":"r1","status":"deleting"}]}"#,
            r#"{"resources":[{"id":"v2","rule_id":"r1","status":"deleting"}]}"#,
        ] {
            assert_eq!(gone(200, text), Err(NotGone::Deleting), "{text}");
        }
        let named = r#"{"resources":[],"errors":[{"code":404,"message":"rule r1 not found"}]}"#;
        for status in [199, 300, 404, 409, 500] {
            assert_eq!(
                gone(status, named),
                Err(NotGone::Unread(format!(
                    "reading the rule back answered HTTP {status}, which does not show it gone"
                ))),
                "{status}"
            );
        }
        for text in [
            r#"{"resources":[{"id":"r1","status":"active"}]}"#,
            r#"{"resources":[{"id":"r1","status":"Deleting"}]}"#,
            r#"{"resources":[{"id":"r1"}]}"#,
        ] {
            assert_eq!(gone(200, text), Err(NotGone::Held), "{text}");
        }
        let unreadable = Err(NotGone::Unread(
            "reading the rule back answered HTTP 200 without a readable list of rules".to_owned(),
        ));
        assert_eq!(gone(200, r#"{"errors":[]}"#), unreadable);
        assert_eq!(
            gone(200, r#"{"resources":[],"errors":[{"code":403}]}"#),
            unreadable
        );
        assert_eq!(confirms_gone(200, None, "r1"), unreadable);
    }

    /// What a read that does not confirm a rule gone says.
    #[test]
    fn a_read_that_does_not_confirm_gone_says_what_it_showed() {
        assert_eq!(
            NotGone::Deleting.to_string(),
            "the tenant still lists the rule (deleting)"
        );
        assert_eq!(NotGone::Held.to_string(), "the tenant still lists the rule");
        assert_eq!(NotGone::Unread("x y".into()).to_string(), "x y");
    }

    fn audit_request(body: &str, expect: crate::connector::Expect, disabled: bool) -> AuditRequest {
        AuditRequest {
            uuid: None,
            rule_id: "r1".into(),
            expect,
            disabled,
            body: parsed(body),
            compiled: None,
        }
    }

    #[test]
    fn the_update_the_read_is_compared_with_is_the_deploys_and_never_guessed() {
        let rule = r#"{"name":"n","status":"active"}"#;
        let request =
            |body: &str, disabled| audit_request(body, crate::connector::Expect::Present, disabled);
        let held = Json::Null;
        // A create's rule, and an update's list, give the update's rule.
        let from_create = sent_by_update(&request(rule, false), &held).unwrap();
        assert_eq!(from_create.get("id"), Some(&"r1".into()));
        assert_eq!(from_create.get("tactic"), Some(&"".into()));
        let list = format!("[{rule}]");
        assert_eq!(
            sent_by_update(&request(&list, false), &held),
            Some(from_create)
        );
        // Anything else is no expectation.
        for body in ["null", "[]", &format!("[{rule},{rule}]"), "\"x\""] {
            assert_eq!(sent_by_update(&request(body, false), &held), None, "{body}");
        }
        // Expected disabled, the body must say `inactive`.
        assert_eq!(sent_by_update(&request(rule, true), &held), None);
        assert!(sent_by_update(&request(r#"{"status":"inactive"}"#, true), &held).is_some());
    }

    #[test]
    fn an_uninterpretable_expectation_is_drifted_never_in_sync() {
        use crate::connector::Expect;
        let held = parsed(r#"{"name":"n","status":"active","tactic":"","technique":""}"#);
        let present = audit_request(r#"{"name":"n","status":"active"}"#, Expect::Present, false);
        assert_eq!(audit_held(&present, Some(&held)).state, AuditState::InSync);
        let broken = audit_request("null", Expect::Present, false);
        let audited = audit_held(&broken, Some(&held));
        assert_eq!(audited.state, AuditState::Drifted);
        assert!(audited.differences.is_empty());
        // Absent rules: expected present is missing, or in sync when expected
        // disabled (a disable creates nothing, #4695); expected gone and absent
        // is in sync, expected gone and held is lingering.
        for (disabled, state) in [(false, AuditState::Missing), (true, AuditState::InSync)] {
            let body = r#"{"status":"inactive"}"#;
            let absent = audit_request(body, Expect::Present, disabled);
            assert_eq!(audit_held(&absent, None).state, state);
        }
        let gone = audit_request("null", Expect::Absent, false);
        assert_eq!(audit_held(&gone, None).state, AuditState::InSync);
        assert_eq!(audit_held(&gone, Some(&held)).state, AuditState::Lingering);
    }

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

    fn parse(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    /// The rule as the read answers it: the members the deploy sends, and
    /// the ones Falcon writes itself (ids, timestamps, a version, a creator,
    /// a state, an `expires_on`, an unsent search member).
    fn held() -> Json {
        parse(
            r#"{"id":"cs-1","rule_id":"r-1","name":"N","description":"D","customer_id":"abc",
            "severity":70,"status":"active","tactic":"TA0002","technique":"T1059",
            "search":{"outcome":"detection","filter":"a=b","lookback":"1h0m",
            "trigger_mode":"summary"},
            "operation":{"schedule":{"definition":"@every 1h0m"},"start_on":"2025-04-15T19:00:00Z",
            "stop_on":"2026-01-01T10:00:00Z"},
            "comment":"c","created_on":"2025-01-01T00:00:00Z","last_updated_on":"2025-02-01T00:00:00Z",
            "version":4,"user_id":"u","user_uuid":"uu"}"#,
        )
    }

    /// The update the deploy sends for [`held`], its durations written
    /// another way (`1h` for `1h0m`, `60m` for `1h`).
    fn sent() -> Json {
        parse(
            r#"{"name":"N","description":"D","customer_id":"abc","severity":70,
            "search":{"outcome":"detection","filter":"a=b","lookback":"1h","trigger_mode":"summary"},
            "operation":{"schedule":{"definition":"@every 60m"},"start_on":"2025-04-15T19:00:00Z",
            "stop_on":"2026-01-01T10:00:00Z"},
            "status":"active","tactic":"TA0002","technique":"T1059","comment":"c","id":"cs-1"}"#,
        )
    }

    /// *base* with the member at *path* (dot-separated) set to *value*, or
    /// removed for `None`.
    fn with(base: &Json, path: &str, value: Option<Json>) -> Json {
        fn walk(node: &mut Json, path: &[&str], value: Option<Json>) {
            let Json::Object(object) = node else {
                panic!("not an object at {path:?}")
            };
            let (key, rest) = path.split_first().unwrap();
            if rest.is_empty() {
                match value {
                    Some(value) => {
                        object.insert((*key).to_owned(), value);
                    }
                    None => {
                        object.shift_remove(*key);
                    }
                }
            } else {
                walk(object.get_mut(*key).unwrap(), rest, value);
            }
        }
        let mut copy = base.clone();
        walk(&mut copy, &path.split('.').collect::<Vec<_>>(), value);
        copy
    }

    #[test]
    fn a_rule_held_as_expected_is_unchanged_whatever_falcon_writes_itself() {
        assert!(unchanged(&held(), &sent()));
        // The id of the update is its key, not a field.
        assert!(unchanged(
            &held(),
            &with(&sent(), "id", Some("other".into()))
        ));
        // The members Falcon writes itself take any value.
        for path in [
            "id",
            "rule_id",
            "created_on",
            "last_updated_on",
            "version",
            "user_id",
            "user_uuid",
        ] {
            assert!(
                unchanged(&with(&held(), path, Some("changed".into())), &sent()),
                "{path}"
            );
            assert!(
                unchanged(&with(&held(), path, None), &sent()),
                "{path} absent"
            );
        }
    }

    #[test]
    fn a_member_the_tenant_holds_that_is_not_expected_nor_falcons_is_a_difference() {
        for path in [
            "state",
            "mitre_attack",
            "search.extra",
            "operation.expires_on",
            "operation.schedule.extra",
        ] {
            assert!(
                !unchanged(&with(&held(), path, Some("x".into())), &sent()),
                "{path}"
            );
            // Even held empty: its form is not known.
            assert!(
                !unchanged(&with(&held(), path, Some("".into())), &sent()),
                "{path} empty"
            );
        }
    }

    #[test]
    fn each_member_sent_that_the_tenant_holds_differently_is_a_difference() {
        for (path, value) in [
            ("name", "N2"),
            ("description", "D2"),
            ("customer_id", "abd"),
            ("status", "inactive"),
            ("tactic", "TA0003"),
            ("technique", "T1060"),
            ("search.outcome", "incident"),
            ("search.filter", "a=c"),
            ("search.trigger_mode", "verbose"),
            ("search.lookback", "2h"),
            ("operation.schedule.definition", "@every 2h"),
            ("operation.start_on", "2025-04-15T19:00:01Z"),
            ("operation.stop_on", "2026-01-01T10:00:01Z"),
            ("comment", "other"),
        ] {
            assert!(
                !unchanged(&held(), &with(&sent(), path, Some(value.into()))),
                "{path}"
            );
        }
        assert!(!unchanged(
            &held(),
            &with(&sent(), "severity", Some(Json::Int(90)))
        ));
    }

    #[test]
    fn a_member_sent_that_the_tenant_does_not_hold_is_a_difference() {
        for path in [
            "name",
            "description",
            "customer_id",
            "severity",
            "status",
            "search",
            "search.filter",
            "search.lookback",
            "operation.schedule.definition",
            "operation.start_on",
            "tactic",
        ] {
            assert!(!unchanged(&with(&held(), path, None), &sent()), "{path}");
        }
        // A sent `search` the tenant holds as a string is not the same value.
        assert!(!unchanged(
            &with(&held(), "search", Some("x".into())),
            &sent()
        ));
    }

    #[test]
    fn a_cleared_member_is_the_same_as_one_the_tenant_holds_empty_or_not_at_all() {
        let clears = |path: &str| with(&sent(), path, Some("".into()));
        for path in ["tactic", "technique"] {
            // Sent as `""`: held absent, `null` or `""` is unchanged; held set is not.
            assert!(
                unchanged(&with(&held(), path, None), &clears(path)),
                "{path} absent"
            );
            assert!(
                unchanged(&with(&held(), path, Some(Json::Null)), &clears(path)),
                "{path} null"
            );
            assert!(
                unchanged(&with(&held(), path, Some("".into())), &clears(path)),
                "{path} empty"
            );
            assert!(!unchanged(&held(), &clears(path)), "{path} set");
            // Sent as `null`, the same.
            let nulled = with(&sent(), path, Some(Json::Null));
            assert!(
                unchanged(&with(&held(), path, None), &nulled),
                "{path} null sent"
            );
            assert!(!unchanged(&held(), &nulled), "{path} null sent, held set");
        }
        // A member sent set that the tenant holds empty is a difference.
        assert!(!unchanged(
            &with(&held(), "tactic", Some("".into())),
            &sent()
        ));
        // Only those two members are cleared by an empty value: an empty
        // name is not the absent one.
        assert!(!unchanged(
            &with(&held(), "name", None),
            &with(&sent(), "name", Some("".into()))
        ));
    }

    /// A `stop_on` the tenant holds set that the update does not send is a
    /// difference (a `PATCH` cannot clear it: a deploy recreates the rule,
    /// [`recreation`]); held empty or not at all it is none.
    #[test]
    fn a_stop_the_tenant_holds_that_the_update_does_not_send_is_a_difference() {
        let expected = with(&sent(), "operation.stop_on", None);
        assert!(!unchanged(&held(), &expected), "held set");
        assert_eq!(
            differences(&held(), &expected)
                .iter()
                .map(|difference| (difference.path.as_str(), difference.kind))
                .collect::<Vec<_>>(),
            [("operation.stop_on", Kind::Added)]
        );
        for form in [Json::Null, "".into()] {
            let held = with(&held(), "operation.stop_on", Some(form.clone()));
            assert!(unchanged(&held, &expected), "{form:?}");
            assert_eq!(differences(&held, &expected), Vec::new(), "{form:?}");
        }
        let held = with(&held(), "operation.stop_on", None);
        assert!(unchanged(&held, &expected), "held none");
        assert_eq!(differences(&held, &expected), Vec::new(), "held none");
    }

    /// The compiler sends no `start_on` for a block with no start, and the
    /// tenant requires one: whatever it holds is no difference (#3580). One
    /// the update sends is compared as any member.
    #[test]
    fn a_start_the_tenant_holds_that_the_update_does_not_send_is_no_difference() {
        let expected = with(&sent(), "operation.start_on", None);
        for held in [
            self::held(),
            with(&self::held(), "operation.start_on", Some(Json::Null)),
            with(&self::held(), "operation.start_on", Some("".into())),
            with(&self::held(), "operation.start_on", None),
        ] {
            assert!(unchanged(&held, &expected), "{held:?}");
            assert_eq!(differences(&held, &expected), Vec::new(), "{held:?}");
        }
        // Only the start is the tenant's: a member next to it, and a start
        // the update sends, still count.
        let other = with(
            &self::held(),
            "operation.schedule.definition",
            Some("@every 2h".into()),
        );
        assert!(!unchanged(&other, &expected));
        assert!(!unchanged(
            &with(
                &self::held(),
                "operation.start_on",
                Some("2025-04-15T19:00:01Z".into())
            ),
            &sent()
        ));
        // Not a `start_on` of another object, nor a `stop_on` held set.
        let nested = with(
            &self::held(),
            "search.start_on",
            Some("2025-04-15T19:00:00Z".into()),
        );
        assert!(!unchanged(&nested, &expected));
        assert!(!unchanged(
            &self::held(),
            &with(&expected, "operation.stop_on", None)
        ));
    }

    #[test]
    fn numbers_are_compared_by_value() {
        let by = |severity: Json| unchanged(&held(), &with(&sent(), "severity", Some(severity)));
        assert!(by(Json::Int(70)));
        assert!(by(Json::Float(70.0)));
        assert!(!by(Json::Float(70.5)));
        assert!(!by(Json::Int(7)));
        // The tenant's `70.0` is `70`; a number is not its text.
        assert!(unchanged(
            &with(&held(), "severity", Some(Json::Float(70.0))),
            &sent()
        ));
        assert!(!by("70".into()));
    }

    #[test]
    fn durations_are_compared_by_their_length() {
        let definition = |text: &str| {
            unchanged(
                &held(),
                &with(&sent(), "operation.schedule.definition", Some(text.into())),
            )
        };
        for same in [
            "@every 1h0m",
            "@every 1h",
            "@every 60m",
            "@every 3600s",
            "@every 59m60s",
            "@every 3600000ms",
        ] {
            assert!(definition(same), "{same}");
        }
        for different in ["@every 2h", "@every 1h1s", "@every 1m", "@every 1"] {
            assert!(!definition(different), "{different}");
        }
        // The same text that is no duration on either side is the same.
        let odd = |held: &str, sent: &str| {
            unchanged(
                &with(&self::held(), "search.lookback", Some(held.into())),
                &with(&self::sent(), "search.lookback", Some(sent.into())),
            )
        };
        assert!(odd("soon", "soon"));
        assert!(!odd("soon", "later"));
        assert!(!odd("1h", "soon"));
        assert!(!odd("", "1h"));
        assert!(!odd("1h", ""));
        let lookback = |text: &str| {
            unchanged(
                &with(&held(), "search.lookback", Some("90m".into())),
                &with(&sent(), "search.lookback", Some(text.into())),
            )
        };
        assert!(lookback("1h30m"));
        assert!(lookback("5400s"));
        assert!(!lookback("1h31m"));
    }

    #[test]
    fn a_go_duration_is_integer_amounts_with_units() {
        for (text, nanoseconds) in [
            ("1ns", 1),
            ("1us", 1_000),
            ("1\u{b5}s", 1_000),
            ("1\u{3bc}s", 1_000),
            ("1ms", 1_000_000),
            ("1s", 1_000_000_000),
            ("1m", 60_000_000_000),
            ("1h", 3_600_000_000_000),
            ("1h30m15s", 5_415_000_000_000),
            ("0s", 0),
        ] {
            assert_eq!(super::nanoseconds(text), Some(nanoseconds), "{text}");
        }
        for text in [
            "",
            "h",
            "1",
            "1d",
            "1.5h",
            "-1h",
            "1h 30m",
            "1hh",
            "99999999999999999999999999999999999999h",
        ] {
            assert_eq!(super::nanoseconds(text), None, "{text}");
        }
    }

    #[test]
    fn instants_are_compared_by_the_moment_they_name() {
        let start = |text: &str| {
            unchanged(
                &held(),
                &with(&sent(), "operation.start_on", Some(text.into())),
            )
        };
        assert!(start("2025-04-15T19:00:00Z"));
        assert!(start("2025-04-15T19:00:00.000Z"));
        assert!(start("2025-04-15T21:00:00+02:00"));
        assert!(!start("2025-04-15T19:00:01Z"));
        // Text that is no timestamp is the same only as itself.
        let held_text = |held: &str, sent: &str| {
            unchanged(
                &with(&self::held(), "operation.start_on", Some(held.into())),
                &with(&self::sent(), "operation.start_on", Some(sent.into())),
            )
        };
        assert!(held_text("someday", "someday"));
        assert!(!held_text("someday", "sometime"));
        assert!(!held_text("2025-04-15T19:00:00Z", "someday"));
    }

    #[test]
    fn the_comment_is_compared_like_any_member() {
        assert!(!unchanged(&with(&held(), "comment", None), &sent()));
        assert!(!unchanged(
            &with(&held(), "comment", Some("other".into())),
            &sent()
        ));
    }

    /// The deploy's `PATCH` body is a one-rule list: its rule is what
    /// [`unchanged`] compares, and anything else is written.
    #[test]
    fn an_update_body_is_unchanged_only_as_a_one_rule_list_the_tenant_holds() {
        let list = |items: &[&Json]| {
            serde_json::to_vec(&Json::Array(
                items.iter().map(|item| (*item).clone()).collect(),
            ))
            .unwrap()
        };
        let (held, sent) = (held(), sent());
        assert!(update_is_unchanged(&list(&[&sent]), &held));
        let other = with(&sent, "name", Some("another".into()));
        assert!(!update_is_unchanged(&list(&[&other]), &held));
        assert!(!update_is_unchanged(&list(&[]), &held));
        assert!(!update_is_unchanged(&list(&[&sent, &sent]), &held));
        // The rule alone (a create's body), not a list; and what is not JSON.
        assert!(!update_is_unchanged(
            &serde_json::to_vec(&sent).unwrap(),
            &held
        ));
        assert!(!update_is_unchanged(b"not json", &held));
        assert!(!update_is_unchanged(b"", &held));
    }

    /// A removed `stop_on` the tenant holds is recreated: the create body is
    /// the update's rule without its `id` and without the `""` it sends to
    /// clear a `tactic` or `technique` the block does not set, in the
    /// update's key order; any other update is written.
    #[test]
    fn a_removed_stop_is_recreated_from_the_update_as_a_create_body() {
        let list = |rule: &Json| serde_json::to_vec(&Json::Array(vec![rule.clone()])).unwrap();
        let text = |body: Option<Vec<u8>>| String::from_utf8(body.unwrap()).unwrap();
        let no_stop = with(&sent(), "operation.stop_on", None);
        let create = r#"{"name":"N","description":"D","customer_id":"abc","severity":70,"search":{"outcome":"detection","filter":"a=b","lookback":"1h","trigger_mode":"summary"},"operation":{"schedule":{"definition":"@every 60m"},"start_on":"2025-04-15T19:00:00Z"},"status":"active","tactic":"TA0002","technique":"T1059","comment":"c"}"#;
        assert_eq!(text(recreation(&list(&no_stop), &held())), create);
        // `null` is no stop, and so is an empty one.
        for form in [Json::Null, "".into()] {
            let body = with(&sent(), "operation.stop_on", Some(form));
            assert_eq!(text(recreation(&list(&body), &held())), create);
        }
        // A tactic and a technique sent as `""` are not in a create; one set is.
        let cleared = with(
            &with(&no_stop, "tactic", Some("".into())),
            "technique",
            Some("".into()),
        );
        let bare = create.replace(r#","tactic":"TA0002","technique":"T1059""#, "");
        assert_eq!(text(recreation(&list(&cleared), &held())), bare);
        let kept = with(&no_stop, "tactic", Some("".into()));
        assert_eq!(
            text(recreation(&list(&kept), &held())),
            create.replace(r#""tactic":"TA0002","#, "")
        );
        // Not a removed stop: the update sends one (held or not), or the
        // tenant holds none.
        assert_eq!(recreation(&list(&sent()), &held()), None);
        assert_eq!(
            recreation(&list(&sent()), &with(&held(), "operation.stop_on", None)),
            None
        );
        for form in [Json::Null, "".into()] {
            let held = with(&held(), "operation.stop_on", Some(form));
            assert_eq!(recreation(&list(&no_stop), &held), None);
        }
        assert_eq!(
            recreation(&list(&no_stop), &with(&held(), "operation", None)),
            None
        );
        // Not an update of one rule.
        assert_eq!(
            recreation(&serde_json::to_vec(&no_stop).unwrap(), &held()),
            None
        );
        assert_eq!(
            recreation(
                &serde_json::to_vec(&Json::Array(Vec::new())).unwrap(),
                &held()
            ),
            None
        );
        let two = serde_json::to_vec(&Json::Array(vec![no_stop.clone(), no_stop])).unwrap();
        assert_eq!(recreation(&two, &held()), None);
        assert_eq!(recreation(b"not json", &held()), None);
    }

    #[test]
    fn a_rule_or_an_update_that_is_not_an_object_is_never_unchanged() {
        assert!(!unchanged(&Json::Null, &sent()));
        assert!(!unchanged(&Json::Array(vec![held()]), &sent()));
        assert!(!unchanged(&held(), &Json::Null));
        assert!(!unchanged(&held(), &Json::Array(vec![sent()])));
        // An update that sends nothing but its id holds only what Falcon writes.
        assert!(!unchanged(&held(), &parse(r#"{"id":"cs-1"}"#)));
        assert!(unchanged(
            &parse(r#"{"id":"cs-1","version":2}"#),
            &parse(r#"{"id":"cs-1"}"#)
        ));
    }
}
