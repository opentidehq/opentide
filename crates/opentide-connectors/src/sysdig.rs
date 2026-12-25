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
//! Writes follow sysdig-1.1's write safety (RFC 0028, #3450), what the tenant was seen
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
//!   then [`RATE_LIMITED`]. A `GET` or a `DELETE` a gateway answered (`502`,
//!   `503`, `504`) is sent again too; a `POST` or a `PUT` never is.
//! - A rule that, after the same normalisation, is the one compiled is sent
//!   no `PUT` (sysdig-1.1, Unchanged rules).
//! - The policies are listed at most once per tenant run ([`PolicyIndex`],
//!   the run's [`TenantState`]); every later read is by id.
//!
//! Sysdig's Terraform provider (`draios/terraform-provider-sysdig`) also
//! retries `429` on every method; it does not read `X-RateLimit-Reset`.
//!
//! The body is `opentide-compile`'s (`sysdig::compile_body`): the Falco rule
//! with its block's macros and lists expanded into the condition, as Falco's
//! loader expands them.

use std::collections::BTreeSet;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use crate::segment::seg;
use opentide_compile::Json;
use opentide_compile::json::Object;
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity, Reason};
use opentide_workspace::state::sysdig::{OffTenant, Recorded, Replaced, SysdigBinding};
use serde::Deserialize;
use serde::de::IgnoredAny;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, DELETE_UNDECIDED, DeployError, DeployEvent, DeployFailure, DeployOutcome,
    DeployRequest, DeployScope, DeployWarning, Deployer, Operation, Platform, Prober,
    RULE_UNCHANGED, Retired, StagedDelete, TenantContext, TenantState, refused_naming, undecided,
};
use crate::deploy::adopt;
use crate::deploy::listing::lists;
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::pace::{Clock, SystemClock};
use crate::reply::{Lenient, Member, Obj};
use crate::retry::{Ended, RetryPolicy, Step};

mod definitions;
pub mod kinds;
mod preflight;

pub use definitions::{
    BASE_MISSING as FALCO_BASE_MISSING, BindingChange, CHANGED as FALCO_CHANGED, Content,
    DefinitionAction, DefinitionDeploy, DefinitionFinish, DefinitionOutcome,
    ENTRY_ADOPTED as FALCO_ENTRY_ADOPTED, ENTRY_DUPLICATED as FALCO_ENTRY_DUPLICATED,
    ENTRY_LOOKUP_FAILED as FALCO_ENTRY_LOOKUP_FAILED, FAILED as FALCO_FAILED,
    IN_USE as FALCO_IN_USE, MANAGED as FALCO_MANAGED, NAME_TAKEN as FALCO_NAME_TAKEN,
    OVERWRITTEN as FALCO_OVERWRITTEN, RECREATED as FALCO_RECREATED, RETIRABLE as FALCO_RETIRABLE,
    RETIRE_SKIPPED as FALCO_RETIRE_SKIPPED, Retire, StagedRetire, Staging as FalcoStaging,
    UNVERIFIED as FALCO_UNVERIFIED, held_content as falco_held_content,
    unchanged as falco_unchanged,
};
pub use opentide_workspace::sysdig_falco::identifiers;

pub use preflight::{
    Finding, POLICY_DISABLED, POLICY_MANAGED, POLICY_MISSING, POLICY_RENAMED, POLICY_TYPE_MISMATCH,
    RULE_NAME_TAKEN, SetupPolicy, audit,
};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Sysdig.as_str();

/// Custom Falco rules.
const RULES: &str = "/api/secure/rules";
/// The rules of a name, Sysdig's and custom (`?name=`): the preflight's name
/// check.
const RULE_GROUPS: &str = "/api/secure/rules/groups";
/// Runtime policies.
const POLICIES: &str = "/api/v2/policies";

/// The connect timeout and the read timeout of each request to the tenant;
/// with retries, a whole request can take longer.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

/// Resends of a request the tenant refused for its rate limit, or a gateway
/// answered: the standard policy's (`Client::send`).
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
/// The client itself waits out a `429`, whatever the method, and resends a
/// `GET` or a `DELETE` a gateway answered (`502`, `503`, `504`).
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

/// A rule write Sysdig refused with a `400`, from its server-side validation
/// (sysdig-1.1, Failure handling and Error bodies): [`SOURCE_MANAGED_ONLY`]
/// for a custom rule of a source only Sysdig writes, else [`RULE_INVALID`]
/// with Sysdig's message as given. Any other answer is the caller's.
fn refused_rule(action: &str, answer: &Answer) -> Result<(), ApiError> {
    if answer.status != 400 {
        return Ok(());
    }
    let message = api_error(answer);
    let code = if message
        .to_lowercase()
        .contains("can not be created in or modified by individual updates")
    {
        SOURCE_MANAGED_ONLY
    } else {
        RULE_INVALID
    };
    Err(ApiError {
        code,
        status: Some(400),
        message: format!("{action}: Sysdig refused the rule (HTTP 400): {message}"),
    })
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
pub(crate) fn rate_limit_wait(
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
pub(crate) fn reset_wait(value: &str, now: jiff::Timestamp) -> Option<Duration> {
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
/// ([`tenant_state`]): each policy's `id`, `name`, `type` and `ruleNames`,
/// the rule names kept in step with the run's own policy writes (sysdig-1.1,
/// Write safety: every later decision uses the list plus the run's writes).
/// Every read and write after the listing is by id. A request without it
/// lists once for its own rule.
#[derive(Debug, Default)]
pub struct PolicyIndex {
    listed: Mutex<Option<Arc<Vec<Object>>>>,
    /// The policy ids already reported `sysdig_policy_renamed` in this run:
    /// each once a tenant run, not once a rule.
    renamed: Mutex<std::collections::BTreeSet<String>>,
    /// The policy ids already warned `sysdig_policy_disabled` in this run:
    /// each once a tenant run, not once a rule.
    disabled: Mutex<std::collections::BTreeSet<String>>,
    /// The policies a read-back read by id (`GET /api/v2/policies/{id}`),
    /// once a tenant run: `None` for one the tenant answered `404` for.
    read: Mutex<std::collections::BTreeMap<String, Option<Object>>>,
    /// The answers of the rule-name lookups (`GET
    /// /api/secure/rules/groups?name=`) that were lists of rules, by name,
    /// once a tenant run (sysdig-1.1, Pull-request staging: two rules that
    /// share a name read it once); a failed lookup is not kept, a create of
    /// the run drops its name's, since the name may be taken now, and a
    /// delete drops them all, since it may free a name.
    lookups: Mutex<std::collections::BTreeMap<String, Arc<Json>>>,
    /// The ids the run created, each with the rule it was created for: to
    /// every other rule it is bound elsewhere, though deployment state did
    /// not say so when its request was made.
    created: Mutex<std::collections::BTreeMap<String, String>>,
}

impl PolicyIndex {
    /// The answer kept for the rule-name lookup of *name*, if any.
    fn looked_up(&self, name: &str) -> Option<Arc<Json>> {
        let lookups = self.lookups.lock().unwrap_or_else(PoisonError::into_inner);
        lookups.get(name).cloned()
    }

    /// Forgets the kept lookup of *name*: a create of that name was sent.
    fn forget_lookup(&self, name: &str) {
        self.lookups
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .remove(name);
    }

    /// Notes that the run created rule *id* for the rule *owner*.
    fn note_created(&self, id: &str, owner: &str) {
        self.created
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(id.to_owned(), owner.to_owned());
    }

    /// The ids the run created for rules other than *owner*.
    fn created_for_others(&self, owner: &str) -> Vec<String> {
        self.created
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .iter()
            .filter(|(_, created_for)| *created_for != owner)
            .map(|(id, _)| id.clone())
            .collect()
    }

    /// Forgets every kept lookup: a rule was deleted, which may have freed a
    /// name.
    fn forget_lookups(&self) {
        self.lookups
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
    }

    /// Keeps *answer* as the lookup of *name*, unless another rule kept one
    /// first; the answer kept.
    fn keep_lookup(&self, name: &str, answer: Json) -> Arc<Json> {
        let mut lookups = self.lookups.lock().unwrap_or_else(PoisonError::into_inner);
        Arc::clone(
            lookups
                .entry(name.to_owned())
                .or_insert_with(|| Arc::new(answer)),
        )
    }

    fn lock(&self) -> MutexGuard<'_, Option<Arc<Vec<Object>>>> {
        self.listed.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The listing, when the run has one.
    fn held(&self) -> Option<Arc<Vec<Object>>> {
        self.lock().clone()
    }

    /// Keeps *listed* as the run's listing, unless another rule kept one
    /// first; the listing kept.
    fn keep(&self, listed: Vec<Object>) -> Arc<Vec<Object>> {
        Arc::clone(self.lock().get_or_insert_with(|| Arc::new(listed)))
    }

    /// Notes that the policy *id* holds *names* now (a write of this run, or
    /// the read just before one).
    fn note(&self, id: &str, names: &[Json]) {
        let mut held = self.lock();
        let Some(listed) = held.as_mut() else {
            return;
        };
        for policy in Arc::make_mut(listed) {
            if policy.get("id").map(Json::to_text).as_deref() == Some(id) {
                policy.insert("ruleNames".into(), Json::Array(names.to_vec()));
            }
        }
    }
}

/// A tenant run's state: its [`PolicyIndex`], empty until a rule needs it.
pub fn tenant_state() -> TenantState {
    TenantState::of(PolicyIndex::default())
}

/// What a listed policy is kept as: its `id`, `name`, `type` and
/// `ruleNames` (which reconcile, delete and prune read, #3448), whether
/// Sysdig manages it (`isDefault`, `templateId`), and whether it is
/// `enabled`.
fn summary(policy: &Object) -> Object {
    let mut kept = Object::new();
    for key in [
        "id",
        "name",
        "type",
        "ruleNames",
        "isDefault",
        "templateId",
        "enabled",
    ] {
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
}

impl<'n> Edit<'n> {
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
        }
    }

    /// The rule a join adds.
    fn joined(self) -> Option<&'n str> {
        match self {
            Edit::Join(rule) => Some(rule),
            Edit::Leave(_) => None,
        }
    }

    /// The edit once it landed on the policy *id* named *name*, for a
    /// [`DEPLOY_PARTIAL`] message.
    fn landed(self, id: &str, name: &str) -> String {
        match self {
            Edit::Join(_) => format!("joined policy {id} ('{name}')"),
            Edit::Leave(_) => format!("left policy {id} ('{name}')"),
        }
    }

    /// The edit, for a message.
    fn describe(self) -> String {
        match self {
            Edit::Join(rule) => format!("adding rule '{rule}'"),
            Edit::Leave(rule) => format!("removing rule '{rule}'"),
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
    /// The writes of the rule being deployed that landed, in order: what a
    /// [`DEPLOY_PARTIAL`] failure lists ([`Client::deploy`] empties it).
    landed: Arc<std::sync::Mutex<Vec<String>>>,
    /// Whether the last request that failed may have reached the tenant: its
    /// connection was made, then lost or not answered
    /// ([`crate::http::HttpClient::send_or_unsent`]). A create that may have
    /// is [`CREATE_UNCONFIRMED`], not the tenant's failure.
    unanswered: Arc<std::sync::atomic::AtomicBool>,
    /// Whether the last [`Client::edit_policy`] sent a write that landed, or
    /// may have: a join that then fails is recorded all the same.
    policy_written: Arc<std::sync::atomic::AtomicBool>,
    /// The policies this deploy put a rule in, or may have, as the policy's id
    /// and the rule's name: deployment state records those (#4783).
    put_in: Arc<Mutex<BTreeSet<(String, String)>>>,
    /// Whether a `401` or `403` is returned as the answer it is, not as the
    /// tenant's refusal: the read-back reports its status
    /// ([`Client::auditing`]).
    raw_refusals: bool,
    /// The ids on the tenant bound to other rules, for a request that names
    /// its rule's marker ([`DeployRequest::bound_elsewhere`]); `None` for one
    /// that does not, whose tuning is not looked for by name.
    elsewhere: Option<BTreeSet<String>>,
    /// The ids the inflight id records retire ([`DeployRequest::retiring`]):
    /// in [`Client::elsewhere`], yet bound by none, so a tuning under one
    /// holds its name.
    retiring: BTreeSet<String>,
    /// The ids deployment state binds as tunings, every rule's, this one's
    /// included ([`DeployRequest::tunings_bound`]), and those the run
    /// created for other rules: a binding names its tuning (sysdig-1.1, line
    /// 591), so none takes a tuning's name, unless it is also in
    /// [`Client::retiring`].
    tunings: BTreeSet<String>,
    /// The tunings the rule may take back, by id and name
    /// ([`DeployRequest::tunings_listed`]).
    listed: Vec<(String, String)>,
    /// The displaced rules the rule may take back, by id
    /// ([`DeployRequest::rules_displaced`]).
    displaced: Vec<(String, Recorded)>,
    /// What deployment state knows of the policies the rule was put in, by id
    /// ([`DeployRequest::policies_known`]).
    known: Vec<(String, Recorded)>,
    /// The rule's marker tag, for a request that names it: a replacement
    /// looks the new name up by it before it creates.
    marker: Option<String>,
    /// The rule this client deploys (its uuid, when the request names one),
    /// which the ids it creates are noted under.
    owner: String,
    /// Why [`Client::elsewhere`] is not known to be whole
    /// ([`DeployRequest::bound_unknown`]): no rule is then adopted.
    unknown: Option<String>,
    /// Row 3c ([`DeployRequest::keep_bound`]): the rule deployment state binds
    /// stays as it is, so a rename does not retire it; the warning's code.
    /// `None` otherwise.
    kept: Option<&'static str>,
    /// What the deletes the deploy decides itself (a replacement's, a take
    /// back's) are decided on: the request's
    /// ([`DeployRequest::clearance`]), else the caller's word.
    clearance: Clearance,
    /// With [`Client::kept`]: the id the shard binds on the tenant
    /// ([`DeployRequest::shard_bound`]), `None` when not known.
    shard_bound: Option<String>,
    /// Whether that id is only the record's word for it
    /// ([`DeployRequest::shard_unwritten`]).
    shard_unwritten: bool,
    /// With [`Client::kept`]: the rule the shard's binding still replaces
    /// ([`DeployRequest::shard_replaces`]).
    shard_replaces: Option<String>,
    /// The id the inflight id record binds ([`DeployRequest::record_bound`]).
    record_bound: Option<String>,
    /// With [`Client::kept`]: the other changes the record's binding lists
    /// ([`DeployRequest::shared_with`]).
    shared_with: Vec<String>,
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
            landed: Arc::default(),
            unanswered: Arc::default(),
            policy_written: Arc::default(),
            put_in: Arc::default(),
            raw_refusals: false,
            elsewhere: None,
            retiring: BTreeSet::new(),
            tunings: BTreeSet::new(),
            listed: Vec::new(),
            displaced: Vec::new(),
            known: Vec::new(),
            marker: None,
            owner: String::new(),
            unknown: None,
            kept: None,
            shard_bound: None,
            shard_unwritten: false,
            shard_replaces: None,
            record_bound: None,
            shared_with: Vec::new(),
            clearance: Clearance::by_caller(),
        }
    }

    /// Whether this run keeps production's rule with no shard to say which one
    /// it is.
    const fn unwritten(&self) -> bool {
        self.kept.is_some() && self.shard_unwritten
    }

    /// The same client for a run that keeps the rule deployment state binds
    /// (row 3c, the request's [`DeployRequest::keep_bound`]), *shard_bound*
    /// the id the shard binds there, when known, and *shared_with* the other
    /// changes the record's binding lists.
    #[must_use]
    fn keeping(mut self, request: &DeployRequest) -> Self {
        self.kept = Some(SHARD_KEPT);
        self.shard_bound.clone_from(&request.shard_bound);
        self.shard_unwritten = request.shard_unwritten;
        self.shard_replaces.clone_from(&request.shard_replaces);
        self.record_bound.clone_from(&request.record_bound);
        self.shared_with.clone_from(&request.shared_with);
        self
    }

    /// The same client for a request that names its rule's marker, the
    /// rule's *uuid*: *bound* are the ids bound to other rules on the tenant,
    /// which, with those the run created for other rules, no rule is adopted
    /// from; *tunings* are the ids deployment state binds as tunings, this
    /// rule's included, which, with those the run created for other rules,
    /// no tuning's name is taken by; *retiring* are the ids no binding names,
    /// which still hold a tuning's name; *unknown* says why they are not all
    /// known.
    #[must_use]
    fn marked(
        mut self,
        uuid: &str,
        bound: &[String],
        tunings: &[String],
        retiring: &[String],
        unknown: Option<&str>,
    ) -> Self {
        self.retiring = retiring.iter().cloned().collect();
        uuid.clone_into(&mut self.owner);
        self.marker = Some(opentide_compile::sysdig::marker_tag(uuid));
        self.unknown = unknown.map(str::to_owned);
        let created = self.policies.created_for_others(uuid);
        self.tunings = tunings.iter().chain(&created).cloned().collect();
        self.elsewhere = Some(bound.iter().cloned().chain(created).collect());
        self
    }

    /// The same client for a read-back, which keeps a `401` or `403` as an
    /// answer, to report its status.
    #[must_use]
    fn auditing(mut self) -> Self {
        self.raw_refusals = true;
        self
    }

    /// Notes a write of the rule that landed.
    fn landed(&self, write: String) {
        if let Ok(mut landed) = self.landed.lock() {
            landed.push(write);
        }
    }

    /// Whether a write landed since the last [`Self::take_landed`].
    fn has_landed(&self) -> bool {
        self.landed.lock().is_ok_and(|landed| !landed.is_empty())
    }

    /// The writes that landed since the last call, which empties the list.
    fn take_landed(&self) -> Vec<String> {
        self.landed
            .lock()
            .map(|mut landed| std::mem::take(&mut *landed))
            .unwrap_or_default()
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
    /// method (then [`RATE_LIMITED`]), and resending a `GET` or a `DELETE`
    /// answered `502`, `503` or `504` (sysdig-1.1, Failure handling); at most
    /// [`MAX_RATE_LIMITED`] resends in all. A 401 or 403 refuses the tenant.
    /// *action* names the request in a failure.
    async fn send(
        &self,
        method: &crate::transport::Method,
        path: &str,
        body: Option<&[u8]>,
        action: &str,
    ) -> Result<Answer, Failure> {
        let gateway_retried = matches!(
            *method,
            crate::transport::Method::GET | crate::transport::Method::DELETE
        );
        // The sends are `Resends::next`'s, proved: at most
        // `MAX_RATE_LIMITED + 1`, a resend only after a rate limit's refusal
        // or, for a `GET` or a `DELETE`, a gateway's answer; every wait at
        // most `MAX_BACKOFF`.
        let mut sends = RetryPolicy::standard().resends(gateway_retried);
        let mut last = None;
        let mut may_have_run = false;
        loop {
            match sends.next(last.take()) {
                Step::Send { .. } => {
                    let mut reply = self.fetch(method.clone(), path, body).await?;
                    let status = reply.answer.status;
                    reply.answer.earlier_copy_may_have_run = may_have_run;
                    may_have_run |= crate::retry::answer_may_have_run(status);
                    let ended = if status == 429 {
                        let wait = rate_limit_wait(
                            reply.retry_after.as_deref(),
                            reply.reset.as_deref(),
                            jiff::Timestamp::now(),
                        )
                        .unwrap_or(crate::deadline::nanos(DEFAULT_RATE_LIMIT_WAIT));
                        Ended::RateLimited {
                            retry_after: Some(wait),
                        }
                    } else if matches!(status, 502..=504) {
                        // Resent only for a `GET` or a `DELETE`: `Resends`
                        // stops a `POST` or a `PUT` here.
                        Ended::Answer {
                            status,
                            retry_after: None,
                        }
                    } else {
                        return Ok(self.judged(reply.answer)?);
                    };
                    last = Some((ended, reply));
                }
                Step::Wait(wait) => {
                    self.clock
                        .sleep(crate::deadline::duration(wait), self.cx.cancel)
                        .await?;
                }
                Step::Stop(reply) if reply.answer.status == 429 => {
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
                Step::Stop(reply) => return Ok(self.judged(reply.answer)?),
            }
        }
    }

    /// A 401 or 403 refuses the tenant; any other answer is the caller's.
    fn judged(&self, answer: Answer) -> Result<Answer, ConnectorError> {
        if matches!(answer.status, 401 | 403) && !self.raw_refusals {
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
                status: Some(answer.status),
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
        // applied the first names a stale version. A `429`, and a gateway's
        // answer to a `GET` or a `DELETE`, are the client's to send again
        // (`send`): the transport resends only a request that never left.
        request.set_idempotent(false);
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        self.unanswered
            .store(false, std::sync::atomic::Ordering::Relaxed);
        let response = match self.cx.http.send_or_unsent(request, self.cx.cancel).await {
            Ok(response) => response,
            Err(failed) => {
                self.unanswered
                    .store(!failed.unsent, std::sync::atomic::Ordering::Relaxed);
                return Err(failed.error);
            }
        };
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
        // A status with no whole body is no answer either: the tenant may have
        // taken the request.
        let body = self.cx.http.bytes(response, self.cx.cancel).await;
        self.unanswered
            .store(body.is_err(), std::sync::atomic::Ordering::Relaxed);
        let body = body?;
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

    /// Creates a rule from its *body* (`create_rule`). A create is sent once
    /// (sysdig-1.1, Failure handling): one that got no answer, an answer that
    /// cannot be read, or a `5xx` is [`CREATE_UNCONFIRMED`], since Sysdig may
    /// have created it; a `400` is [`RULE_INVALID`] (or
    /// [`SOURCE_MANAGED_ONLY`]).
    async fn create_rule(&self, body: &[u8]) -> Result<Json, Failure> {
        let action = "create rule";
        let unconfirmed = |status: Option<u16>, why: String| ApiError {
            code: CREATE_UNCONFIRMED,
            status,
            message: format!(
                "{action}: {why}; Sysdig may have created the rule, so it is not sent again \
                 (the lookup before the create cannot see it). If it did, the next deploy \
                 finds it by its opentide marker tag and adopts it: there is nothing to \
                 delete or record by hand"
            ),
        };
        let answer = match self
            .send(&crate::transport::Method::POST, RULES, Some(body), action)
            .await
        {
            Ok(answer) => answer,
            Err(Failure::Tenant(
                error @ (ConnectorError::Timeout { .. } | ConnectorError::Answer { .. }),
            )) => return Err(unconfirmed(None, format!("no answer ({error})")).into()),
            // A connection lost once the request was on its way (`connection
            // closed before message completed`): Sysdig may have taken it.
            Err(Failure::Tenant(error @ ConnectorError::Unreachable { .. }))
                if self.unanswered.load(std::sync::atomic::Ordering::Relaxed) =>
            {
                return Err(unconfirmed(None, format!("no answer ({error})")).into());
            }
            Err(failure) => return Err(failure),
        };
        if answer.status >= 500 {
            return Err(unconfirmed(
                Some(answer.status),
                format!("HTTP {}: {}", answer.status, api_error(&answer)),
            )
            .into());
        }
        refused_rule(action, &answer)?;
        Ok(Self::json(&answer, action)?)
    }

    /// The rules that hold *name*, Sysdig's and custom (`GET
    /// /api/secure/rules/groups?name=`, matched as written): the
    /// preflight's name check.
    async fn rules_named(&self, name: &str) -> Result<Json, Failure> {
        let action = format!("look up rule name '{name}'");
        let query = url::form_urlencoded::Serializer::new(String::new())
            .append_pair("name", name)
            .finish();
        let answer = self
            .send(
                &crate::transport::Method::GET,
                &format!("{RULE_GROUPS}?{query}"),
                None,
                &action,
            )
            .await?;
        Ok(Self::json(&answer, &action)?)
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
        refused_rule(&action, &answer)?;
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
        self.landed(format!("rule {rule_id} updated"));
        Ok(taken)
    }

    /// The permit to delete the rule *rule_id*, which deployment state or the
    /// rule's marker names, for *reason*.
    ///
    /// # Errors
    ///
    /// The rule's failure without one, [`SHARD_KEPT`], or [`DELETE_UNDECIDED`]
    /// when state does not say whose it is: asked before anything is written.
    fn permit(&self, rule_id: &str, reason: Reason) -> Result<DeletePermit, Failure> {
        let clearance = self.clearance.clone().on_account_of(reason);
        let permit = clearance.permit(rule_id, Identity::Recorded);
        permit.map_err(|why| {
            let what = format!("Sysdig rule {rule_id}");
            let unread = self.unknown.as_deref();
            Failure::Rule(ApiError {
                code: if undecided(why) {
                    DELETE_UNDECIDED
                } else {
                    SHARD_KEPT
                },
                status: None,
                message: refused_naming(&what, (&self.cx.tenant.label.tenant, unread), why),
            })
        })
    }

    /// Whether another rule may take the place of the rule *rule_id*, asked
    /// before the first write of the replacement.
    ///
    /// # Errors
    ///
    /// As [`Client::permit`].
    fn may_replace(&self, rule_id: &str) -> Result<(), Failure> {
        self.permit(rule_id, Reason::Replaced).map(drop)
    }

    /// Deletes the rule *permit* is for; one already gone (404) is not an
    /// error (`delete_rule`).
    async fn delete_rule(&self, permit: DeletePermit) -> Result<(), Failure> {
        let rule_id = permit.spend();
        let rule_id = rule_id.as_str();
        let action = format!("delete rule {rule_id}");
        let answer = self
            .send(
                &crate::transport::Method::DELETE,
                &self.rule_path(rule_id)?,
                None,
                &action,
            )
            .await?;
        if answer.status == 400
            && api_error(&answer)
                .to_lowercase()
                .contains("still being used by policies")
        {
            return Err(Failure::Rule(ApiError {
                code: RULE_IN_USE,
                status: Some(400),
                message: format!(
                    "{action}: a policy still holds the rule (HTTP 400: {}): it joined the rule \
                     after the policies were read; deploy again",
                    api_error(&answer)
                ),
            }));
        }
        if answer.status != 404 && answer.status >= 300 {
            return Err(http_failure(&action, &answer).into());
        }
        self.policies.forget_lookups();
        self.landed(format!("rule {rule_id} deleted"));
        Ok(())
    }

    /// The tenant's runtime policies, listed once for the run
    /// ([`PolicyIndex`]): a list, or one wrapped in `policies` or `data`.
    async fn listed_policies(&self) -> Result<Arc<Vec<Object>>, Failure> {
        if let Some(listed) = self.policies.held() {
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
        Ok(self.policies.keep(listed))
    }

    /// The path of the policy *id*.
    fn policy_path(&self, id: &str) -> Result<String, ConnectorError> {
        Ok(format!("{POLICIES}/{}", seg(&self.cx.tenant.label, id)?))
    }

    /// The policy *id* as the tenant holds it now (`GET
    /// /api/v2/policies/{id}`), or `None` when it is gone (`404`).
    async fn read_policy(&self, id: &str, name: &str) -> Result<Option<Object>, Failure> {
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
            return Ok(None);
        }
        match Self::json(&answer, &action)? {
            Json::Object(policy) => Ok(Some(policy)),
            _ => Err(ApiError::request(
                Some(answer.status),
                format!("{action}: the response is not a policy"),
            )
            .into()),
        }
    }

    /// The policy *id* as the tenant holds it now; one gone is
    /// `sysdig_policy_missing`.
    async fn get_policy(&self, id: &str, name: &str) -> Result<Object, Failure> {
        self.read_policy(id, name).await?.ok_or_else(|| {
            ApiError {
                code: POLICY_MISSING,
                status: Some(404),
                message: format!(
                    "no runtime policy named '{name}' on tenant {}; create it in Sysdig \
                     Secure, or change the block's or the tenant's policies",
                    self.tenant()
                ),
            }
            .into()
        })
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
        if answer.status == 400 {
            let message = api_error(&answer);
            if message
                .to_lowercase()
                .contains("refers to a rule that does not exist")
            {
                return Err(ApiError {
                    code: POLICY_TYPE_MISMATCH,
                    status: Some(400),
                    message: format!(
                        "{action}: HTTP 400: {message}: the rule's source does not join this \
                         policy's type, or the rule was deleted meanwhile"
                    ),
                }
                .into());
            }
        }
        Self::json(&answer, &action)?;
        Ok(Put::Taken)
    }

    /// Whether the last [`Client::edit_policy`] wrote the policy, or may have.
    fn wrote_policy(&self) -> bool {
        (self.policy_written).load(std::sync::atomic::Ordering::SeqCst)
    }

    fn joins(&self) -> MutexGuard<'_, BTreeSet<(String, String)>> {
        self.put_in.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether this deploy put the rule *name* in the policy *id*, or may have.
    fn has_put_in(&self, id: i64, name: &str) -> bool {
        self.joins().contains(&(id.to_string(), name.to_owned()))
    }

    /// Applies *edit* to the policy *id*: read just before the `PUT` (with
    /// the `version` read), read back after. A read-back without the edit, or
    /// a `409`, is tried once more, then [`POLICY_WRITE_CONFLICT`]. Nothing is
    /// written when the policy already is as the edit wants. A policy gone
    /// (`404`) is `sysdig_policy_missing` for a join; a leave counts it as
    /// left (sysdig-1.1, Reconcile). The run's listing notes what the policy
    /// holds after.
    async fn edit_policy(&self, id: &str, name: &str, edit: Edit<'_>) -> Result<(), Failure> {
        let wrote = |wrote| (self.policy_written).store(wrote, std::sync::atomic::Ordering::SeqCst);
        wrote(false);
        let mut seen = None;
        for _ in 0..2 {
            let policy = match edit {
                Edit::Join(_) => self.get_policy(id, name).await?,
                Edit::Leave(_) => match self.read_policy(id, name).await? {
                    Some(policy) => policy,
                    None => return Ok(()),
                },
            };
            let Some(names) = edit.apply(&rule_names(&policy)) else {
                self.policies.note(id, &rule_names(&policy));
                return Ok(());
            };
            let put = self
                .update_policy(id, &with_rule_names(&policy, names, edit.joined()))
                .await;
            // Taken, or neither taken nor refused for certain: a gateway's
            // answer, or none.
            let may_have_landed = match &put {
                Ok(Put::Taken) => true,
                Ok(Put::Stale) => false,
                Err(Failure::Rule(error)) => !matches!(error.status, Some(400..=499)),
                Err(Failure::Tenant(_)) => {
                    self.unanswered.load(std::sync::atomic::Ordering::Relaxed)
                }
            };
            if may_have_landed {
                wrote(true);
                if let Edit::Join(rule) = edit {
                    self.joins().insert((id.to_owned(), rule.to_owned()));
                }
            }
            match put? {
                Put::Stale => seen = Some("the tenant refused the version read (HTTP 409)"),
                Put::Taken => {
                    let back = match edit {
                        Edit::Join(_) => self.get_policy(id, name).await?,
                        // Gone after the write: left as well.
                        Edit::Leave(_) => match self.read_policy(id, name).await? {
                            Some(back) => back,
                            // The leave landed, then the policy was deleted.
                            None => {
                                self.landed(edit.landed(id, name));
                                return Ok(());
                            }
                        },
                    };
                    if edit.apply(&rule_names(&back)).is_none() {
                        self.policies.note(id, &rule_names(&back));
                        self.landed(edit.landed(id, name));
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
/// `None` when it was (sysdig-1.1, Write safety): its `version` must be
/// higher than the one sent, and it must hold the rule sent, after the
/// normalisation [`changed`] applies.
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
    let fields = changed(sent, answer);
    let (last, rest) = fields.split_last()?;
    Some(if rest.is_empty() {
        format!("its {last} is not the one sent")
    } else {
        format!("its {} and {last} are not the ones sent", rest.join(", "))
    })
}

/// Whether the rule *held* is the rule *sent*, as far as a deploy compares
/// them (`changed`): a deploy sends no `PUT` for such a rule
/// (sysdig-1.1, Unchanged rules), and `opentide drift` calls this same
/// function for its verdict.
#[must_use]
pub fn unchanged(sent: &Json, held: &Json) -> bool {
    changed(sent, held).is_empty()
}

/// The fields where the rule *held* differs from the rule *sent*, after
/// sysdig-1.1's normalisation (Write safety), which the write check and the
/// unchanged rule share: `name`, `description`, `details.condition.condition`
/// and `details.output` as text, trailing white space ignored; `tags` as a
/// set; `details.append` and `details.ruleType` as sent; `details.source`
/// absent as `syscall`; `details.priority` without case, `info` as
/// `informational`; `description` absent as empty; `details.exceptions`
/// absent as none, each by name, with Falco's default `comps` and `values`;
/// `details.minimumEngineVersion` absent as unset. The exceptions and the
/// engine version are always compared, since the body leaves them out when
/// unset (specifications#138); any other key *sent* leaves out (a tuning's
/// `output`, `priority` and `source`) is not, nor is what the tenant adds
/// (`id`, `version`, `origin`, `details.description`, a condition's
/// `components`, ...).
fn changed(sent: &Json, held: &Json) -> Vec<&'static str> {
    let mut fields = Vec::new();
    if sent.get("name").is_some() && text(sent.get("name")) != text(held.get("name")) {
        fields.push("name");
    }
    // A tuning sends an empty description, which Sysdig may keep as none.
    if sent.get("description").is_some()
        && text(sent.get("description")).unwrap_or_default()
            != text(held.get("description")).unwrap_or_default()
    {
        fields.push("description");
    }
    if let Some(tags) = sent.get("tags")
        && !same_set(tags, held.get("tags"))
    {
        fields.push("tags");
    }
    let Some(details) = sent.get("details") else {
        return fields;
    };
    let held = held.get("details");
    let at = |key: &str| held.and_then(|details| details.get(key));
    for (key, field) in [
        ("append", "details.append"),
        ("ruleType", "details.ruleType"),
    ] {
        if let Some(value) = details.get(key)
            && at(key) != Some(value)
        {
            fields.push(field);
        }
    }
    if let Some(source) = details.get("source")
        && source_named(Some(source)) != source_named(at("source"))
    {
        fields.push("details.source");
    }
    if let Some(condition) = details.get("condition") {
        let held = at("condition").and_then(|held| held.get("condition"));
        if condition.get("condition").is_some() && text(condition.get("condition")) != text(held) {
            fields.push("details.condition.condition");
        }
    }
    if details.get("output").is_some() && text(details.get("output")) != text(at("output")) {
        fields.push("details.output");
    }
    if let Some(priority) = details.get("priority")
        && priority_of(Some(priority)) != priority_of(at("priority"))
    {
        fields.push("details.priority");
    }
    // Always compared, for a rule and a tuning alike: the body leaves both
    // out when unset, and a rule that dropped its last exception or its
    // engine version must still be sent (specifications#138).
    if exceptions_of(details.get("exceptions")) != exceptions_of(at("exceptions")) {
        fields.push("details.exceptions");
    }
    if set(details.get("minimumEngineVersion")) != set(at("minimumEngineVersion")) {
        fields.push("details.minimumEngineVersion");
    }
    fields
}

/// A text field, trailing white space ignored.
fn text(value: Option<&Json>) -> Option<&str> {
    value.and_then(Json::as_str).map(str::trim_end)
}

/// A rule's source: absent (or not text) is `syscall`.
fn source_named(value: Option<&Json>) -> &str {
    value.and_then(Json::as_str).unwrap_or("syscall")
}

/// A value, `null` read as absent.
fn set(value: Option<&Json>) -> Option<&Json> {
    value.filter(|value| !value.is_null())
}

/// Whether *held* holds the same items as the list *sent*, in any order.
fn same_set(sent: &Json, held: Option<&Json>) -> bool {
    let items = |value: Option<&Json>| match value {
        Some(Json::Array(items)) => items.clone(),
        _ => Vec::new(),
    };
    let (sent, held) = (items(Some(sent)), items(held));
    sent.iter().all(|item| held.contains(item)) && held.iter().all(|item| sent.contains(item))
}

/// A priority, lower case, `info` read as `informational`.
fn priority_of(value: Option<&Json>) -> Option<String> {
    let priority = value.and_then(Json::as_str)?.trim().to_ascii_lowercase();
    Some(if priority == "info" {
        "informational".to_owned()
    } else {
        priority
    })
}

/// A rule's exceptions by name, each with Falco's defaults filled in: `comps`
/// `=` for each of a list of `fields` (`in` for a single field), `values`
/// none. Absent is none.
fn exceptions_of(value: Option<&Json>) -> Vec<(Json, Json, Json, Json)> {
    let Some(Json::Array(exceptions)) = value else {
        return Vec::new();
    };
    let mut normal: Vec<(Json, Json, Json, Json)> = exceptions
        .iter()
        .map(|exception| {
            let fields = exception.get("fields").cloned().unwrap_or(Json::Null);
            let comps = match exception.get("comps").filter(|comps| !comps.is_null()) {
                Some(comps) => comps.clone(),
                None => match &fields {
                    Json::Array(fields) => Json::Array(vec![Json::from("="); fields.len()]),
                    _ => Json::from("in"),
                },
            };
            let values = exception
                .get("values")
                .filter(|values| !values.is_null())
                .cloned()
                .unwrap_or(Json::Array(Vec::new()));
            let name = exception.get("name").cloned().unwrap_or(Json::Null);
            (name, fields, comps, values)
        })
        .collect();
    normal.sort_by_key(|(name, ..)| name.to_text());
    normal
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
    /// The body `opentide-compile` built (`api_body`), as bytes.
    pub body: Vec<u8>,
    /// The rule's name on Sysdig: the body's, or for a delete the name
    /// deployment state recorded.
    pub name: String,
    /// Whether the block tunes a rule Sysdig ships (`append`): a tuning
    /// joins no policy, and is deleted rather than disabled.
    pub tuning: bool,
    /// Whether the block's status is a DISABLEMENT.
    pub disable: bool,
    /// The policies the block names (`policies`): the desired policies
    /// (sysdig-1.1, Policy resolution). Empty with [`RuleDeploy::by_type`].
    pub policies: Vec<String>,
    /// Set when the block names none: the tenant setup's listed policy ids
    /// (decimal text) and the policy type the rule's source joins. The
    /// desired policies are those of them whose type on the tenant, in the
    /// run's one policy listing, is that type; the listing is read when the
    /// rule is deployed, after the rule itself when it is updated.
    pub by_type: Option<ByType>,
    /// What deployment state records beside the id: the policies the rule
    /// was put in, which reconcile leaves when they are no longer desired.
    /// `None` when state records no binding: none was recorded, so nothing
    /// is left.
    pub recorded: Option<Recorded>,
    /// Why deployment state cannot take a rule created again, when it
    /// cannot: a recorded
    /// rule the tenant lost is then not created again.
    pub recreate_refusal: Option<String>,
}

/// The tenant's listed policies a rule joins by their type
/// ([`RuleDeploy::by_type`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByType {
    /// The policy ids the tenant setup lists, as decimal text, in order.
    pub listed: Vec<String>,
    /// The policy type the rule's source joins (`falco` for `syscall`).
    pub kind: String,
}

/// What deployment state makes of a deploy: the one enum the by-id
/// connectors share (#2939).
pub use crate::deploy::outcome::IdChange;

/// A warning a deploy raises.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    /// The event (`sysdig_rule_recreated`, `sysdig_rule_missing`,
    /// `sysdig_policy_unrecorded`, `sysdig_policy_disabled`).
    pub event: &'static str,
    /// What happened.
    pub detail: String,
}

/// What a deploy of one rule did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleOutcome {
    /// The deployment-state change, made whether a later request failed
    /// or not (the create is recorded before the policies are joined).
    pub state: IdChange,
    /// The binding to record beside the id, as far as the deploy got: the
    /// rule's name and the policies that hold it as deploy recorded them
    /// (sysdig-1.1, Deployment state). `None` leaves the binding as it was.
    pub binding: Option<Recorded>,
    /// Warnings raised.
    pub warnings: Vec<Warning>,
    /// The rule's failure (`sysdig_request_failed`).
    pub failure: Option<ApiError>,
    /// The replacement still pending after the deploy (sysdig-1.1,
    /// Replacement): the recorded binding's `replaces` until it is finished,
    /// a new one when a rename's old rule is not retired yet, `None` once
    /// retired. [`Client::deploy`] writes it into [`RuleOutcome::binding`].
    pub replaces: Option<Replaced>,
    /// The rule's writes that landed, in order (`rule 42 created`, `joined
    /// policy 7 ('Name')`): with a failure, a partial deploy
    /// ([`DEPLOY_PARTIAL`]).
    pub landed: Vec<String>,
    /// A delete found the rule gone from Sysdig already (its read answered
    /// `404` and the rule-name lookup lists no rule of its id) and wrote
    /// nothing (#3849): its deploy is [`RULE_GONE`](crate::connector::RULE_GONE).
    pub gone: bool,
    /// The recorded rule is not on the tenant (its read answered `404`) and
    /// nothing was written, for a deploy made with [`Stance::Probe`]: the
    /// caller looks the rule up by its marker before creating it again.
    pub lost: bool,
    /// The ids of the rules a replacement found under its new name by the
    /// rule's marker: the one it took instead of creating a rule
    /// ([`RULE_ADOPTED`]), or the several it failed on ([`RULE_DUPLICATED`]).
    pub marked: Vec<String>,
    /// The rules a finished replacement retired and those the tenant answered
    /// not found for: the inflight id record lists none of them for a cleanup.
    pub ended: OffTenant,
    /// Row 3c kept a rule to disable that a replacement would have created:
    /// nothing was written ([`RULE_KEPT`]).
    pub kept: bool,
    /// The rule the shard binds, taken back from a rule of this change whose
    /// record binding is released (sysdig-1.1 1.28, a take back).
    pub released: Option<String>,
    /// The policies a take back put the shard's rule in, with that rule's id,
    /// whether it ended or failed: the run cannot write the shard, so the
    /// inflight id record keeps them (#4780).
    pub beside: Option<SysdigBinding>,
}

/// What a deploy does with a recorded rule the tenant lost (its read answers
/// `404`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stance {
    /// As a request that names no marker always has: create it again (a rule
    /// to disable is forgotten), raising [`RULE_RECREATED`].
    Plain,
    /// Write nothing and say so ([`RuleOutcome::lost`]): sysdig-1.1, Lifecycle,
    /// looks the rule up by its marker first. A rule to disable whose
    /// replacement is pending is looked up by the deploy itself, which then
    /// retires the old rule.
    Probe,
    /// Create the rule again after that lookup found no copy: the rule of
    /// the lost id (the one held) does not hold the name, and the policies
    /// recorded for it are reconciled.
    Again(String),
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
        self.deploy_as(rule, &Stance::Plain).await
    }

    /// [`Client::deploy`], with *stance* on a recorded rule the tenant lost.
    ///
    /// # Errors
    ///
    /// The tenant's failure, as [`Client::deploy`].
    pub async fn deploy_as(
        &self,
        rule: &RuleDeploy,
        stance: &Stance,
    ) -> Result<RuleOutcome, ConnectorError> {
        // A rule replaces nothing of its own id: the old rule found by its
        // marker in place of a new one the tenant lost is not retired.
        let pending = rule
            .recorded
            .as_ref()
            .and_then(|recorded| recorded.replaces.clone())
            .filter(|old| !matches!(&rule.action, Action::Update(id) if *id == old.id));
        let mut outcome = RuleOutcome {
            state: IdChange::Keep,
            binding: None,
            warnings: Vec::new(),
            failure: None,
            replaces: pending.clone(),
            landed: Vec::new(),
            gone: false,
            lost: false,
            marked: Vec::new(),
            ended: OffTenant::default(),
            kept: false,
            released: None,
            beside: None,
        };
        self.take_landed();
        (self.policy_written).store(false, std::sync::atomic::Ordering::SeqCst);
        self.joins().clear();
        let ran = match check_exclusions(self, rule).await {
            Ok(()) => run(self, rule, stance, &mut outcome).await,
            Err(failure) => Err(failure),
        };
        outcome.landed = self.take_landed();
        // A run that keeps the old rule can come back to it (a rename taken
        // back): a rule replaces nothing of its own id.
        if let IdChange::Record(id) = &outcome.state {
            outcome.replaces.take_if(|old| old.id == *id);
        }
        // The pending replacement travels in the binding: one the deploy
        // finished or began changes the binding even when nothing else did.
        if outcome.binding.is_none()
            && outcome.replaces != pending
            && outcome.state != IdChange::Forget
        {
            outcome.binding.clone_from(&rule.recorded);
        }
        if let Some(binding) = &mut outcome.binding {
            binding.replaces.clone_from(&outcome.replaces);
        }
        match ran {
            Ok(()) => Ok(outcome),
            Err(Failure::Rule(error)) => {
                outcome.failure = Some(error);
                Ok(outcome)
            }
            // The tenant failed after a write of the rule landed (a create,
            // whose id is kept, or an update), or as a policy's may have
            // (#4783): the rule's failure, a partial
            // deploy; the tenant stops at the next rule's first request.
            Err(Failure::Tenant(error))
                if matches!(outcome.state, IdChange::Record(_))
                    || !outcome.landed.is_empty()
                    || self.wrote_policy() =>
            {
                outcome.failure = Some(ApiError {
                    code: tenant_code(&error).unwrap_or(REQUEST_FAILED),
                    status: None,
                    message: error.to_string(),
                });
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

/// *rule* with the policies it joins by type chosen from the run's listing
/// ([`RuleDeploy::by_type`]); `None` when it names its own policies.
async fn with_policies_by_type(
    client: &Client<'_>,
    rule: &RuleDeploy,
) -> Result<Option<RuleDeploy>, Failure> {
    let Some(by_type) = &rule.by_type else {
        return Ok(None);
    };
    // A tenant that lists none has nothing to read the types of.
    let listing = if by_type.listed.is_empty() {
        Arc::default()
    } else {
        client.listed_policies().await?
    };
    Ok(Some(RuleDeploy {
        policies: joined_ids(&by_type.listed, &listing, &by_type.kind),
        ..rule.clone()
    }))
}

#[expect(
    clippy::too_many_lines,
    reason = "the lifecycle's rows (sysdig-1.1, Lifecycle), read in order"
)]
async fn run(
    client: &Client<'_>,
    rule: &RuleDeploy,
    stance: &Stance,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    // An update reads the rule first: a rule the tenant lost to disable
    // needs no policy, and the listing the tenant's policies are resolved
    // from is the run's, read once.
    let remote = match &rule.action {
        Action::Update(rule_id) => Some(client.get_rule(rule_id).await?),
        _ => None,
    };
    // A recorded rule the tenant lost, to be looked up by its marker before
    // anything is written (sysdig-1.1, Lifecycle). A rule to disable whose
    // replacement is pending is looked up below, where the old rule is
    // retired too.
    if *stance == Stance::Probe
        && matches!(remote, Some(None))
        && (outcome.replaces.is_none() || !rule.disable)
    {
        outcome.lost = true;
        return Ok(());
    }
    let resolved = with_policies_by_type(client, rule).await?;
    let rule = resolved.as_ref().unwrap_or(rule);
    // A policy that is no id is refused before any write (sysdig-1.1).
    let policies = policies(rule);
    let wanted = policy_refs(policies)?;
    // A rule to run in no policy never alerts: one that names none (the
    // block's, else the tenant's) is refused before any write; a tuning
    // joins none, and a rule to disable leaves its policies.
    if policies.is_empty()
        && !rule.tuning
        && !rule.disable
        && !matches!(rule.action, Action::Delete(_))
    {
        return Err(ApiError {
            code: POLICY_REQUIRED,
            status: None,
            message: format!(
                "sysdig_policy_required: the rule '{}' names no runtime policy, and the tenant \
                 lists no policy of the type its source joins; Sysdig runs only the rules a \
                 policy holds. Name its policy ids in the block's `policies`, or list a policy \
                 of that type in the tenant's `[[tenants.setup.policies]]`; nothing was changed",
                rule.name
            ),
        }
        .into());
    }
    if let (Action::Create, Stance::Again(lost)) = (&rule.action, stance)
        && displaces_shared(client, lost, None)
    {
        outcome.binding.clone_from(&rule.recorded);
        outcome.warnings.push(record_shared(client, rule, lost));
        return Ok(());
    }
    let rule_id = match &rule.action {
        Action::Delete(permit) => {
            let rule_id = permit.id();
            // Row 3c: neither the bound rule nor one it replaces is deleted
            // or unbound.
            if let Some(event) = client.kept {
                outcome
                    .warnings
                    .push(shard_kept(event, rule_id, &rule.name));
                // Nothing deleted: reported kept, its id not forgotten (#4725).
                outcome.kept = true;
                return Ok(());
            }
            // A pending replacement's old rule is retired first, so that a
            // delete or a prune of an unfinished replacement leaves no rule
            // running (sysdig-1.1, Delete and prune).
            if let Some(old) = outcome.replaces.clone() {
                let old_permit = client.permit(&old.id, Reason::Asked)?;
                retire(client, old_permit, &old.name, old.tuning, Read::None).await?;
                outcome.replaces = None;
            }
            // A rule Sysdig no longer has leaves no policy and is sent no
            // `DELETE`: its policies may hold its name for another rule.
            // Its read says so (#3849); a rule the read found that the lookup
            // of its name does not list fails with nothing written
            // (sysdig-1.25).
            if confirmed_gone(client, rule_id, &rule.name).await?
                || retire(client, permit.clone(), &rule.name, rule.tuning, Read::Found).await?
                    == Held::Gone
            {
                outcome.gone = !client.has_landed();
            }
            outcome.state = IdChange::Forget;
            return Ok(());
        }
        Action::Create if matches!(stance, Stance::Again(_)) => {
            outcome.warnings.push(Warning {
                event: RULE_RECREATED,
                detail: "the recorded rule no longer exists on the tenant; creating it again"
                    .to_owned(),
            });
            let recorded = rule
                .recorded
                .as_ref()
                .map_or(&[][..], |recorded| recorded.policies.as_slice());
            let bound = match stance {
                Stance::Again(lost) => Some(lost.as_str()),
                _ => None,
            };
            create(client, rule, &wanted, bound, recorded, outcome).await?;
            // A replacement whose new rule was lost goes on with this one.
            return finish(client, rule, (&rule.name, rule.tuning), outcome).await;
        }
        Action::Create => return create(client, rule, &wanted, None, &[], outcome).await,
        Action::Update(rule_id) => rule_id,
    };
    let Some(remote) = remote.flatten() else {
        // The rule a pending replacement created is gone: a rule to disable
        // retires the old one too, else the rule created again takes the
        // policies, then the old one is retired.
        if rule.disable {
            // Row 3b: a rule the tenant still lists is not known to be gone
            // (#4507); else a copy that carries the marker is disabled in its
            // place, before the old rule is retired. A tuning cannot be
            // disabled, so none is taken: the one replaced is retired, and the
            // record goes on listing its own.
            if *stance == Stance::Probe {
                refuse_still_listed(client, rule, rule_id).await?;
            }
            outcome.ended.gone.push(rule_id.clone());
            if !rule.tuning
                && let Some(copy) = marked_copy(client, rule, rule_id, outcome).await?
            {
                update_copy(client, rule, &copy).await?;
                // Nor is the rule it replaced known to be production's rather
                // than this one ([`leave_pending`]).
                outcome
                    .replaces
                    .take_if(|old| old.id == copy || client.unwritten());
                outcome.state = IdChange::Record(copy);
                let recorded = rule
                    .recorded
                    .as_ref()
                    .map_or(&[][..], |recorded| recorded.policies.as_slice());
                reconcile(client, rule, recorded, outcome).await?;
                return finish(client, rule, (&rule.name, rule.tuning), outcome).await;
            }
            finish(client, rule, (&rule.name, rule.tuning), outcome).await?;
            return recreate(client, rule, &wanted, rule_id, outcome).await;
        }
        outcome.ended.gone.push(rule_id.clone());
        recreate(client, rule, &wanted, rule_id, outcome).await?;
        return finish(client, rule, (&rule.name, rule.tuning), outcome).await;
    };
    let held = remote
        .get("name")
        .and_then(Json::as_str)
        .unwrap_or(&rule.name)
        .to_owned();
    // Whether the rule held is a tuning: read from the binding, never from
    // the tenant (sysdig-1.1, Delete and prune).
    let held_tuning = rule
        .recorded
        .as_ref()
        .is_some_and(|recorded| recorded.tuning);
    // A rule another open change also lists is neither joined to this block's
    // policies nor replaced.
    let old = Replaced::new(rule_id.as_str(), held.as_str()).with_tuning(held_tuning);
    if shared_unwritten(client, rule, &old) {
        outcome.warnings.push(left_shared(client, rule, &old));
        return Ok(());
    }
    if let Some(kept) = shared_replacement(client, rule, &old, outcome.replaces.as_ref()).cloned() {
        // Back under the shard rule's name, the shard's rule is taken again,
        // unless it is gone: another would then be made in its place (but for
        // a tuning to disable, which is never made).
        let back = kept.name == rule.name && kept.tuning == rule.tuning;
        let gone =
            back && !(rule.disable && rule.tuning) && client.get_rule(&kept.id).await?.is_none();
        if gone {
            refuse_still_listed(client, rule, &kept.id).await?;
        }
        if gone || !back {
            outcome.warnings.push(left_shared(client, rule, &old));
            return Ok(());
        }
    }
    // A tuning to disable is deleted: one another change uses too stays for
    // it, told before anything is written.
    if rule.disable && rule.tuning && client.kept.is_none() {
        let clearance = client.clearance.clone().on_account_of(Reason::Asked);
        if let Err(why) = clearance.permit(rule_id, Identity::Recorded)
            && !undecided(why)
        {
            let what = format!("Sysdig tuning {rule_id}");
            outcome.warnings.push(Warning {
                event: SHARD_KEPT,
                detail: refused_naming(&what, (&client.cx.tenant.label.tenant, None), why),
            });
            outcome.kept = true;
            return Ok(());
        }
    }
    // The shard's rule taken back (sysdig-1.1 1.28): the replacement pending
    // is undone, not finished, so this change's rule joins nothing more.
    let back = taking_back(client, rule, outcome.replaces.as_ref(), rule_id);
    // A pending replacement is finished before anything else, unless that
    // would retire the one rule that runs before the block's has joined its
    // policies: it is then undone, and the block replaces the old rule.
    if back.is_none() {
        if let Some((kept, remote)) = still_running(client, rule, &old, outcome).await? {
            return undo(client, rule, &old, (kept, &remote), outcome).await;
        }
        finish(client, rule, (&held, held_tuning), outcome).await?;
    }
    // A disabled tuning back under the shard's tuning's name: the shard's is
    // kept (its removal is a `DELETION` of a binding the shard holds), and
    // this change's own is retired.
    if let Some(back) = back.as_deref().filter(|_| rule.disable && rule.tuning) {
        return take_back(client, rule, back, &old, outcome).await;
    }
    if rule.disable && rule.tuning {
        // A tuning cannot be disabled: it is removed, with its binding. A
        // block that became a tuning in the same change still holds a rule of
        // its own, which policies hold: it is retired (out of them, then
        // deleted), as the replacement then the delete would leave it.
        // Row 3c: the rule bound stays, with its binding.
        if let Some(event) = client.kept {
            outcome.warnings.push(shard_kept(event, rule_id, &held));
            // Nothing written: reported kept, not disabled (#4549).
            outcome.kept = true;
            return Ok(());
        }
        let permit = client.permit(rule_id, Reason::Asked)?;
        retire(client, permit, &held, held_tuning, Read::Found).await?;
        outcome.state = IdChange::Forget;
        return Ok(());
    }
    // Sysdig keeps a rule's name on update (a `PUT` with a new name answers
    // `200` and keeps the old one), so a rename is a replacement; so is a
    // block that becomes a tuning or stops being one (sysdig-1.1 1.8).
    if held != rule.name || held_tuning != rule.tuning {
        return replace(client, rule, old, outcome).await;
    }
    let body = update_body(rule, rule_id, &remote)?;
    // Preflight, before the first write (sysdig-1.1).
    check_policies(client, rule, &wanted, outcome).await?;
    // An unchanged rule is sent no `PUT` (sysdig-1.1, Unchanged rules); its
    // policies are still reconciled.
    if !unchanged(&body, &remote) {
        client.update_rule(rule_id, &body).await?;
    }
    let recorded = rule
        .recorded
        .as_ref()
        .map_or(&[][..], |recorded| recorded.policies.as_slice());
    reconcile(client, rule, recorded, outcome).await
}

/// The warning of a removal row 3c held back: rule *rule_id*, named *name*.
fn shard_kept(event: &'static str, rule_id: &str, name: &str) -> Warning {
    Warning {
        event,
        detail: format!(
            "this run cannot persist state, so it keeps rule {rule_id} ('{name}'), which \
             deployment state binds: nothing was written, and the production run removes it \
             after merge"
        ),
    }
}

/// The `PUT` of the compiled body over the rule *rule_id* the tenant holds as
/// *remote*: with its id and the `version` read.
fn update_body(rule: &RuleDeploy, rule_id: &str, remote: &Json) -> Result<Json, ApiError> {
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
                .map_or_else(|_| Json::Str(rule_id.to_owned()), Json::Int)
        });
        crate::deploy::body::set(object, "id", id);
        if let Some(version) = remote.get("version") {
            crate::deploy::body::set(object, "version", version.clone());
        }
    }
    Ok(body)
}

/// The preflight's policy checks ([`preflight::check_policies`]) of the
/// policies *wanted* for *rule*, from the run's one listing, and a
/// [`POLICY_DISABLED`] warning for each that is not enabled (a rule to
/// disable, which leaves them, is not warned); nothing is listed when the
/// rule joins none.
async fn check_policies(
    client: &Client<'_>,
    rule: &RuleDeploy,
    wanted: &[PolicyRef],
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    if wanted.is_empty() {
        return Ok(());
    }
    let listed = client.listed_policies().await?;
    preflight::check_policies(&listed, wanted, &source_of(&rule.body), client.tenant())?;
    if !rule.disable {
        // Once a tenant run for each policy, never once a rule.
        let fresh: Vec<PolicyRef> = {
            let mut seen = client
                .policies
                .disabled
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            wanted
                .iter()
                .filter(|policy| {
                    let PolicyRef::Id(id) = policy;
                    seen.insert(id.to_string())
                })
                .cloned()
                .collect()
        };
        outcome.warnings.extend(
            preflight::disabled(&listed, &fresh, client.tenant())
                .into_iter()
                .map(|detail| Warning {
                    event: POLICY_DISABLED,
                    detail,
                }),
        );
    }
    Ok(())
}

/// The preflight's name check ([`preflight::check_name`]) before *rule* is
/// created; the rule *bound* in deployment state does not count. The lookup is
/// the run's, kept by name ([`named_answer`]). A tuning shares its base rule's
/// name, which is no clash: it is not checked, but, for a request that names
/// its marker (a create, or a replacement), against the custom tunings of its
/// name no binding names ([`preflight::check_tuning_name`]). A binding, this
/// rule's or another's, names its tuning (sysdig-1.1, line 591); an id a
/// record lists under `duplicates` or `displaced` is no binding, so
/// production's replacement fails on its own rename's duplicate
/// (deployment-state, line 386).
async fn check_name(
    client: &Client<'_>,
    rule: &RuleDeploy,
    bound: Option<&str>,
) -> Result<(), Failure> {
    if rule.tuning && client.elsewhere.is_none() {
        return Ok(());
    }
    let answer = named_answer(client, &rule.name).await?;
    let Some(rules) = preflight::rules_of(&answer) else {
        return Err(ApiError::request(
            None,
            format!(
                "look up rule name '{}': the response is not a list of rules",
                rule.name
            ),
        )
        .into());
    };
    if rule.tuning {
        // A tuning a binding names (any rule's, this one's included) shares
        // the name; another rule's binding that is not a tuning, or an id a
        // record retires, does not make one bound.
        let named: BTreeSet<String> = client
            .tunings
            .difference(&client.retiring)
            .cloned()
            .collect();
        return Ok(preflight::check_tuning_name(
            &rules,
            &rule.name,
            &named,
            client.tenant(),
        )?);
    }
    Ok(preflight::check_name(
        &rules,
        &rule.name,
        bound,
        client.tenant(),
    )?)
}

/// The preflight of a tuning whose exclusions compare with `glob`: the rule it
/// tunes is no `windows` one on the tenant, where such a pattern matches
/// nothing and the exclusion would hide nothing without a word. Its source at
/// compile is the snapshot's, which may be older than the rule
/// ([`preflight::check_exclusions`]).
async fn check_exclusions(client: &Client<'_>, rule: &RuleDeploy) -> Result<(), Failure> {
    let written = matches!(rule.action, Action::Create | Action::Update(_));
    if !rule.tuning || rule.disable || !written || !preflight::globs_exclusions(&rule.body) {
        return Ok(());
    }
    let answer = named_answer(client, &rule.name).await?;
    let rules = preflight::rules_of(&answer).ok_or_else(|| unidentified(&rule.name))?;
    Ok(preflight::check_exclusions(
        &rules,
        &rule.name,
        client.tenant(),
    )?)
}

/// The answer of `GET /api/secure/rules/groups?name=` for *name*, one request
/// a run and name, kept in *client*'s [`PolicyIndex`] (sysdig-1.1, Pull-request
/// staging). Only a 2xx answer that is JSON is kept; what is in it is for the
/// caller to read.
async fn named_answer(client: &Client<'_>, name: &str) -> Result<Arc<Json>, Failure> {
    if let Some(kept) = client.policies.looked_up(name) {
        return Ok(kept);
    }
    let answer = client.rules_named(name).await?;
    // Only a list is kept: any other answer is a failed lookup.
    if matches!(answer, Json::Array(_)) {
        return Ok(client.policies.keep_lookup(name, answer));
    }
    Ok(Arc::new(answer))
}

/// The lookup by marker of a rule with no binding ([`adopt::deploy`]'s
/// `find`): the ids [`marked_ids`] answers. A tuning carries no marker and is
/// not looked for by one: *marker* `None` finds only a tuning the rule's own
/// record lists ([`listed_tuning`]), and sends nothing when it lists none (a
/// create checks the name by itself, [`check_name`]).
/// [`Listing::StillListed`](adopt::Listing::StillListed) when the tenant still
/// lists *gone*, the recorded id it answered not found, by the name or by
/// *recorded*, the name it was deployed under; a tuning too.
///
/// # Errors
///
/// As [`marked_ids`], which [`adopt::deploy`] reports as
/// [`RULE_LOOKUP_FAILED`].
async fn find_marked(
    client: &Client<'_>,
    name: &str,
    marker: Option<&str>,
    gone: Option<(&str, Option<&str>)>,
) -> Result<adopt::Listing, Failure> {
    if let Some((gone, recorded)) = gone
        && still_named(client, name, recorded, gone).await?
    {
        return Ok(adopt::Listing::StillListed);
    }
    let ids = match marker {
        Some(marker) => marked_ids(client, name, marker).await?,
        None => listed_tuning(client, name).await?.into_iter().collect(),
    };
    Ok(adopt::Listing::Complete(ids))
}

/// Whether the tenant still lists the rule *gone*, which it answered not
/// found, under the name *name* or the one it was deployed under, *recorded*
/// (#4507): asked afresh when the kept lookup of a name holds it, since that
/// may predate the rule's deletion.
///
/// # Errors
///
/// As [`marked_ids`].
async fn still_named(
    client: &Client<'_>,
    name: &str,
    recorded: Option<&str>,
    gone: &str,
) -> Result<bool, Failure> {
    let former = recorded.filter(|recorded| *recorded != name);
    for name in std::iter::once(name).chain(former) {
        let kept = client.policies.looked_up(name).is_some();
        let mut listed = named_ids(client, name).await?;
        if kept && lists(&listed, |id| id == gone) {
            client.policies.forget_lookup(name);
            listed = named_ids(client, name).await?;
        }
        if lists(&listed, |id| id == gone) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The ids of the rules the tenant lists for *name*, whatever their tags.
///
/// # Errors
///
/// As [`marked_ids`].
async fn named_ids(client: &Client<'_>, name: &str) -> Result<Vec<String>, Failure> {
    let answer = named_answer(client, name).await?;
    let rules = preflight::named_rules(&answer).ok_or_else(|| unidentified(name))?;
    Ok(rules.into_iter().map(|(id, _, _)| id).collect())
}

/// The failure of a lookup of *name* whose answer cannot be read as rules.
fn unidentified(name: &str) -> Failure {
    ApiError::request(
        None,
        format!(
            "look up rule name '{name}': the response is not a list of rules, each with an id \
             and tags"
        ),
    )
    .into()
}

/// The ids of the rules named *name* that carry *marker*, or that the rule's
/// own record lists as displaced by that name, and are not bound elsewhere
/// ([`preflight::candidates`]).
///
/// # Errors
///
/// The tenant's failure, or the rule's: a failed request, or an answer that
/// is not a list of objects each with an `id` and a `tags` list (never read as
/// "none").
async fn marked_ids(client: &Client<'_>, name: &str, marker: &str) -> Result<Vec<String>, Failure> {
    let answer = named_answer(client, name).await?;
    let rules = preflight::identified_rules(&answer).ok_or_else(|| unidentified(name))?;
    let elsewhere = client.elsewhere.clone().unwrap_or_default();
    let displaced = (client.displaced.iter())
        .filter(|(_, held)| held.name == name)
        .map(|(id, _)| id.as_str())
        .collect();
    Ok(preflight::candidates(
        &rules, name, marker, &displaced, &elsewhere,
    ))
}

/// The tuning of the rule *name* that the rule being deployed takes back: one
/// its own record lists under `duplicates` by that name (deployment-state
/// 1.39), which no other rule holds and which the tenant holds as a custom
/// tuning of the name. The first when the record lists several: the rest stay
/// listed. Nothing is sent when it lists none.
///
/// # Errors
///
/// As [`marked_ids`].
async fn listed_tuning(client: &Client<'_>, name: &str) -> Result<Option<String>, Failure> {
    let elsewhere = client.elsewhere.clone().unwrap_or_default();
    let listed: BTreeSet<&str> = client
        .listed
        .iter()
        .filter(|(id, held)| held == name && !elsewhere.contains(id))
        .map(|(id, _)| id.as_str())
        .collect();
    if listed.is_empty() {
        return Ok(None);
    }
    let answer = named_answer(client, name).await?;
    let rules = preflight::identified_rules(&answer).ok_or_else(|| unidentified(name))?;
    Ok(preflight::custom_tunings(&rules, name)
        .into_iter()
        .find(|id| listed.contains(id.as_str())))
}

/// [`RULE_LOOKUP_FAILED`] for *client*'s rule: *why*. Nothing was written.
fn lookup_failed(client: &Client<'_>, status: Option<u16>, why: &str) -> Failure {
    ApiError {
        code: RULE_LOOKUP_FAILED,
        status,
        message: format!(
            "the lookup of rule {} by its opentide marker failed, so nothing was written: {why}",
            client.owner
        ),
    }
    .into()
}

/// Checks that the tenant no longer lists *rule_id*, the recorded id of
/// *rule* it answered not found ([`still_named`]), where the deploy looks the
/// rule up by itself.
///
/// # Errors
///
/// [`RULE_LOOKUP_FAILED`] when it does, or when the lookup failed; the
/// tenant's failure. Nothing was written.
async fn refuse_still_listed(
    client: &Client<'_>,
    rule: &RuleDeploy,
    rule_id: &str,
) -> Result<(), Failure> {
    let recorded = rule.recorded.as_ref().map(|held| held.name.as_str());
    match still_named(client, &rule.name, recorded, rule_id).await {
        Ok(false) => Ok(()),
        Ok(true) => Err(lookup_failed(
            client,
            None,
            &format!(
                "the tenant answered not found for Sysdig rule {rule_id}, the one recorded, but \
                 still lists it, so it is not known to be gone and its id is kept. Check that the \
                 token can change that rule, then deploy again."
            ),
        )),
        Err(Failure::Rule(error)) => Err(lookup_failed(client, error.status, &error.message)),
        Err(tenant) => Err(tenant),
    }
}

/// The rule a replacement of rule *old_id* takes as its new one instead of
/// creating it: the one rule of the new name that carries the marker, as a
/// run that could not record it (row 3c) left it; for a tuning, which carries
/// none, the one its record lists ([`listed_tuning`]). `None` for a request
/// that names no marker, or when there is no such rule.
/// What carries it is kept in *outcome* ([`RuleOutcome::marked`]).
///
/// # Errors
///
/// [`RULE_LOOKUP_FAILED`] when the lookup failed or the ids bound elsewhere
/// are not known, [`RULE_DUPLICATED`] when several rules carry the marker;
/// the tenant's failure. Nothing was written.
async fn marked_copy(
    client: &Client<'_>,
    rule: &RuleDeploy,
    old_id: &str,
    outcome: &mut RuleOutcome,
) -> Result<Option<String>, Failure> {
    let Some(marker) = client.marker.as_deref() else {
        return Ok(None);
    };
    // Sends nothing for a tuning with none listed, whatever is known of the
    // other rules' ids.
    if rule.tuning && client.listed.is_empty() {
        return Ok(None);
    }
    let failed = |status, why: &str| lookup_failed(client, status, why);
    if let Some(why) = &client.unknown {
        return Err(failed(
            None,
            &format!("the ids other rules bind on this tenant are not known ({why})"),
        ));
    }
    let found = if rule.tuning {
        listed_tuning(client, &rule.name)
            .await
            .map(|id| id.into_iter().collect())
    } else {
        marked_ids(client, &rule.name, marker).await
    };
    let mut ids: Vec<String> = match found {
        Ok(ids) => ids,
        Err(Failure::Rule(error)) => return Err(failed(error.status, &error.message)),
        Err(tenant) => return Err(tenant),
    };
    let mut seen = BTreeSet::new();
    ids.retain(|id| id != old_id && seen.insert(id.clone()));
    outcome.marked.clone_from(&ids);
    match ids.as_slice() {
        [] => Ok(None),
        [_] => Ok(ids.pop()),
        several => Err(ApiError {
            code: RULE_DUPLICATED,
            status: None,
            message: format!(
                "{} Sysdig rules on this tenant carry the opentide marker of rule {}: {}. \
                 Nothing was written. Delete all but one of them, or all of them, and deploy \
                 again.",
                several.len(),
                client.owner,
                several.join(", ")
            ),
        }
        .into()),
    }
}

/// Brings the rule *rule_id*, found by its marker, to the compiled body: read,
/// and sent a `PUT` when it differs.
async fn update_copy(client: &Client<'_>, rule: &RuleDeploy, rule_id: &str) -> Result<(), Failure> {
    let Some(remote) = client.get_rule(rule_id).await? else {
        return Err(ApiError {
            code: RULE_LOOKUP_FAILED,
            status: Some(404),
            message: format!(
                "the Sysdig rule {rule_id} carries the opentide marker of rule {}, but the \
                 tenant answered not found when it was read. Nothing was written; deploy again.",
                client.owner
            ),
        }
        .into());
    };
    let body = update_body(rule, rule_id, &remote)?;
    if !unchanged(&body, &remote) {
        client.update_rule(rule_id, &body).await?;
    }
    Ok(())
}

/// The `source` of a compiled rule *body* (`details.source`), else
/// `syscall`, the source Sysdig stores a rule without.
fn source_of(body: &[u8]) -> String {
    serde_json::from_slice::<Json>(body)
        .ok()
        .and_then(|body| {
            body.get("details")
                .and_then(|details| details.get("source"))
                .and_then(Json::as_str)
                .map(str::to_owned)
        })
        .unwrap_or_else(|| opentide_core::sysdig::DEFAULT_SOURCE.to_owned())
}

/// Creates *rule*, after the preflight: its policies (*wanted*), then its
/// name, free but for the rule *bound* in deployment state. Its policies are
/// then reconciled against *recorded*: none for a new rule; for one created
/// again, the policies its binding recorded, which hold the new rule by its
/// name (Sysdig policies hold rules by name).
async fn create(
    client: &Client<'_>,
    rule: &RuleDeploy,
    wanted: &[PolicyRef],
    bound: Option<&str>,
    recorded: &[i64],
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    check_policies(client, rule, wanted, outcome).await?;
    check_name(client, rule, bound).await?;
    let id = create_rule_id(client, rule).await?;
    // Recorded at once, in no policy: a join that fails leaves a binding the
    // next deploy updates (sysdig-1.1, Lifecycle).
    outcome.state = IdChange::Record(id);
    outcome.binding = Some(binding(rule, BTreeSet::new()));
    reconcile(client, rule, recorded, outcome).await
}

/// The policies a rule joins on this deploy: none for a tuning or a rule
/// to disable.
fn joins(rule: &RuleDeploy) -> &[String] {
    if rule.disable { &[] } else { policies(rule) }
}

/// Creates the rule from its compiled body, and the id the tenant gave it.
async fn create_rule_id(client: &Client<'_>, rule: &RuleDeploy) -> Result<String, Failure> {
    let created = client.create_rule(&rule.body).await;
    // Created, refused or unconfirmed: the name may be taken now.
    client.policies.forget_lookup(&rule.name);
    let created = created?;
    // An id that is blank names no rule, as for the other by-id connectors
    // (#2939).
    let id = created
        .get("id")
        .filter(|id| !id.is_null())
        .map(Json::to_text)
        .filter(|id| !id.trim().is_empty())
        .ok_or_else(|| {
            ApiError::request(
                None,
                "create rule: the response carries no rule id".to_owned(),
            )
        })?;
    client.landed(created_write(&id));
    client.policies.note_created(&id, &client.owner);
    Ok(id)
}

/// The write [`RuleOutcome::landed`] lists for the create of rule *id*.
fn created_write(id: &str) -> String {
    format!("rule {id} created")
}

/// The steps of a replacement still to do, in order. A step that fails
/// keeps its own code; its message says what the next deploy finishes, and
/// the deploy reports it as [`DEPLOY_PARTIAL`] with the writes that landed
/// ([`partial_failure`]).
struct Steps(std::collections::VecDeque<String>);

impl Steps {
    /// The replacement's steps *todo*, none done.
    fn new(todo: Vec<String>) -> Self {
        Self(todo.into())
    }

    /// The next step is done.
    fn next(&mut self) {
        self.0.pop_front();
    }

    /// *failure*, its message naming the steps not done. A tenant's failure
    /// is the tenant's, but *after_create* (the new rule is on the tenant):
    /// it is then the rule's, as [`Client::deploy`] keeps it, with the steps
    /// named too.
    fn unfinished(&self, failure: Failure, after_create: bool) -> Failure {
        let mut error = match failure {
            Failure::Rule(error) => error,
            Failure::Tenant(error) if after_create => ApiError {
                code: tenant_code(&error).unwrap_or(REQUEST_FAILED),
                status: None,
                message: error.to_string(),
            },
            Failure::Tenant(error) => return Failure::Tenant(error),
        };
        if !self.0.is_empty() {
            let todo: Vec<&str> = self.0.iter().map(String::as_str).collect();
            error.message = format!(
                "{}; the replacement still has to {}",
                error.message,
                todo.join(", then ")
            );
        }
        Failure::Rule(error)
    }
}

/// The policies *rule* joins as their ids and names, read from the run's
/// listing: none for a tuning or a rule to disable. A rule to run always
/// names one ([`run`] refuses one that names none, `sysdig_policy_required`),
/// so retiring the old rule never leaves the detection in no policy
/// (sysdig-1.1, Replacement).
async fn replacement_targets(
    client: &Client<'_>,
    rule: &RuleDeploy,
) -> Result<Vec<(i64, String)>, Failure> {
    let joins = joins(rule);
    if joins.is_empty() {
        return Ok(Vec::new());
    }
    named(client, joins).await
}

/// The steps that retire *old*: leave its policies (not for a tuning, whose
/// policies hold the tuned rule), then delete it.
fn retire_steps(old: &Replaced) -> Vec<String> {
    let mut steps = Vec::new();
    if !old.tuning {
        steps.push(format!(
            "remove '{}' from the policies that hold it",
            old.name
        ));
    }
    steps.push(format!("delete rule {}", old.id));
    steps
}

/// Replaces the rule *old_id*, which the tenant holds as *old_name*, with a
/// rule under the block's name (sysdig-1.1, Replacement): a rule of that name
/// that carries the marker ([`marked_copy`]) becomes the new rule, else the
/// name is checked free; the policies are found before any write; the new
/// rule is created, or the one found updated (and recorded with the old one as `replaces`), joins each
/// desired policy, read back; only then is the old rule retired: out of
/// every policy that holds it, then deleted, and `replaces` dropped. A step
/// that fails after the create is [`DEPLOY_PARTIAL`], and the next deploy
/// finishes the replacement ([`finish`]). A run that keeps the bound rule
/// (row 3c) replaces no rule to disable by one it would create
/// ([`keep_disabled`]).
async fn replace(
    client: &Client<'_>,
    rule: &RuleDeploy,
    old: Replaced,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    // Preflight, before any write: the policies, then the new name, free but
    // for the rule being replaced (a tuning shares its base rule's name: only
    // a custom tuning of it that no binding names holds it).
    let wanted = policy_refs(joins(rule))?;
    check_policies(client, rule, &wanted, outcome).await?;
    // Row 3c: the rule the pending replacement keeps, when the block is back
    // under its name, is the one taken again, unless it is gone.
    let back = outcome
        .replaces
        .as_ref()
        .filter(|_| client.kept.is_some())
        .filter(|kept| kept.name == rule.name && kept.tuning == rule.tuning)
        .map(|kept| kept.id.clone());
    let back = match back {
        Some(id) if client.get_rule(&id).await?.is_none() => {
            refuse_still_listed(client, rule, &id).await?;
            outcome.ended.gone.push(id);
            None
        }
        back => back,
    };
    // sysdig-1.1 1.28: the shard's rule taken back from this change's own,
    // which the record binds with `replaces` the shard's id.
    if back.is_some()
        && let Some(back) = taking_back(client, rule, outcome.replaces.as_ref(), &old.id)
    {
        return take_back(client, rule, &back, &old, outcome).await;
    }
    let copy = match back {
        Some(id) => Some(id),
        None => marked_copy(client, rule, &old.id, outcome).await?,
    };
    if copy.is_none() {
        check_name(client, rule, Some(&old.id)).await?;
    }
    if let Some(event) = client.kept.filter(|_| rule.disable && copy.is_none()) {
        return keep_disabled(client, event, rule, &old, outcome).await;
    }
    if displaces_shared(client, &old.id, copy.as_deref()) {
        // The binding the run went by, the shard's: this change leaves an
        // older one of the record all the same.
        outcome.binding.clone_from(&rule.recorded);
        outcome.warnings.push(record_shared(client, rule, &old.id));
        return Ok(());
    }
    // Asked before the first write: a rule that cannot be retired is not
    // replaced, rather than left beside its replacement.
    if client.kept.is_none() {
        client.may_replace(&old.id)?;
    }
    // The rule this change made under an earlier name is not retired here (row
    // 3c): under a marked rule that takes its place in the binding, it leaves
    // its policies (#4535).
    let leaves = rule.disable && !old.tuning && own_replacement(client, &old, outcome).is_some();
    let targets = replacement_targets(client, rule).await?;
    let mut todo: Vec<String> = targets
        .iter()
        .map(|(id, name)| format!("add the new rule to policy '{name}' ({id})"))
        .collect();
    let left = leaves.then_some(&old.name);
    let copied = (copy.is_some() && rule.disable).then_some(&rule.name);
    todo.extend(
        left.into_iter()
            .chain(copied)
            .map(|name| format!("remove '{name}' from the policies that hold it")),
    );
    if client.kept.is_none() {
        todo.extend(retire_steps(&old));
    }
    let mut steps = Steps::new(todo);
    let new_id = match &copy {
        Some(id) => {
            update_copy(client, rule, id).await?;
            id.clone()
        }
        None => create_rule_id(client, rule).await?,
    };
    if leaves {
        leave_earlier(client, rule, &old, &mut steps, outcome).await?;
    }
    // Recorded at once, the old rule pending: a step that fails leaves a
    // binding the next deploy finishes from. A rule created is in no policy;
    // one found is in those deployment state knows of.
    outcome.state = IdChange::Record(new_id);
    let known = policies_of(client, rule, outcome);
    outcome.binding = Some(binding(rule, known.clone()));
    leave_pending(client, rule, &old, copy.is_some(), outcome);
    // A rule found may be in policies already: one to disable leaves them.
    if copy.is_some() && rule.disable {
        let recorded = rule
            .recorded
            .as_ref()
            .map_or(&[][..], |recorded| recorded.policies.as_slice());
        reconcile(client, rule, recorded, outcome)
            .await
            .map_err(|failure| steps.unfinished(failure, true))?;
        steps.next();
    }
    let switched = Switch {
        name: &rule.name,
        targets: &targets,
        old: &old,
        held: known.clone(),
        resuming: false,
        found: copy.is_some(),
    };
    switched
        .run(client, rule, &mut steps, outcome)
        .await
        .map_err(|failure| steps.unfinished(failure, true))?;
    if leaves {
        note_left(client, &old, outcome);
    }
    leave_undesired(client, rule, &known, &targets, outcome).await
}

/// Names *old*, the rule a replacement leaves pending, in the binding.
///
/// Row 3c: the old rule stays bound where it is, and the binding names it, so
/// a rerun takes the new one. One already pending is the rule the shard binds:
/// it stays the one named, whatever this run renames since. (A run that
/// persists finished it before this, so none is pending there.) One the
/// shard's own unfinished replacement names is not.
///
/// While no shard says which rule is production's, one *found* by its marker
/// may be as well as the old one: the binding claims neither, and the record
/// lists what it named before under `duplicates`, for the cleanup, which reads
/// what production deploys (#4883). A tuning carries no marker: one found is
/// from this record's own list, so the old rule is still the one to keep.
fn leave_pending(
    client: &Client<'_>,
    rule: &RuleDeploy,
    old: &Replaced,
    found: bool,
    outcome: &mut RuleOutcome,
) {
    if found && !rule.tuning && client.unwritten() {
        let earlier = outcome.replaces.take();
        outcome
            .warnings
            .push(either_kept(rule, old, earlier.as_ref()));
    } else if client.kept.is_none()
        || outcome.replaces.is_none()
        || client.shard_bound.as_deref() == Some(old.id.as_str())
    {
        outcome.replaces = Some(old.clone());
    }
}

/// The warning of a rename to a rule found by its marker while no shard binds
/// the block's: *old* and the rule it replaced, *earlier*, stay too, since any
/// of them may be production's.
fn either_kept(rule: &RuleDeploy, old: &Replaced, earlier: Option<&Replaced>) -> Warning {
    let beside: Vec<String> = [Some(old), earlier]
        .into_iter()
        .flatten()
        .map(|kept| format!("rule {} ('{}')", kept.id, kept.name))
        .collect();
    Warning {
        event: SHARD_KEPT,
        detail: format!(
            "the rule is renamed to '{}', which the tenant already holds with this rule's \
             marker, and no deployment state says which rule is production's: this run cannot \
             persist state, so it leaves {}. `opentide deploy retire-staging` deletes what production does \
             not deploy",
            rule.name,
            beside.join(" and ")
        ),
    }
}

/// Takes the rule a replacement found out of the policies it is *known* to be
/// in and the block does not name (*targets*, those it does). One to disable
/// has left them all already.
async fn leave_undesired(
    client: &Client<'_>,
    rule: &RuleDeploy,
    known: &BTreeSet<i64>,
    targets: &[(i64, String)],
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let desired = |id: &i64| targets.iter().any(|(target, _)| target == id);
    if rule.disable || known.iter().all(desired) {
        return Ok(());
    }
    let known: Vec<i64> = known.iter().copied().collect();
    reconcile(client, rule, &known, outcome).await
}

/// The rule the shard binds, when a run that keeps it takes it back
/// (sysdig-1.1 1.28): the block is back under the name (and the kind) of
/// *replaces*, the replacement pending on the record binding of *own*, and
/// that rule is the one the shard binds. `None` otherwise, and whenever the
/// shard's id is not known.
fn taking_back(
    client: &Client<'_>,
    rule: &RuleDeploy,
    replaces: Option<&Replaced>,
    own: &str,
) -> Option<String> {
    replaces
        .filter(|_| client.kept.is_some())
        .filter(|kept| kept.name == rule.name && kept.tuning == rule.tuning)
        .filter(|kept| client.shard_bound.as_deref() == Some(kept.id.as_str()) && kept.id != own)
        .map(|kept| kept.id.clone())
}

/// Joins the rule taken back, *back*, which deployment state knows to be in
/// the policies *held*, to those the block names (*targets*), then takes it out
/// of the others, as an update of the rule does: another open change may have
/// put it there (#4855). A tuning is in no policy. What holds the rule is kept
/// in [`RuleOutcome::beside`] after every write, and is the answer.
async fn rejoin(
    client: &Client<'_>,
    rule: &RuleDeploy,
    (back, mut held): (&str, BTreeSet<i64>),
    targets: &[(i64, String)],
    steps: &mut Steps,
    outcome: &mut RuleOutcome,
) -> Result<BTreeSet<i64>, Failure> {
    let mut record = |held: &BTreeSet<i64>| {
        outcome.beside =
            (!rule.tuning).then(|| SysdigBinding::new(back, binding(rule, held.clone())));
    };
    for (id, policy) in targets {
        let joined = client
            .edit_policy(&id.to_string(), policy, Edit::Join(&rule.name))
            .await;
        // One that held it already and no state names was a person's: it is
        // production's to adopt, as for an update of the shard's rule.
        if client.has_put_in(*id, &rule.name) {
            held.insert(*id);
            record(&held);
        }
        joined?;
        steps.next();
    }
    if rule.tuning || rule.disable {
        return Ok(held);
    }
    let wanted: BTreeSet<i64> = targets.iter().map(|(target, _)| *target).collect();
    let known = &held | &wanted;
    leave(client, rule, &held - &wanted, &mut held, record).await?;
    unrecorded(client, rule, &known, outcome).await?;
    Ok(held)
}

/// A block back under the name of the rule the shard binds, *back*, in a run
/// that keeps it, whose record binding, *own*, is a rule of this change with
/// `replaces` *back* (sysdig-1.1 1.28, #4534): *back* is taken again, updated
/// (or disabled) and joined to the desired policies, and out of the others
/// deployment state names for it (or out of them all), then
/// *own* is retired as a replacement's old rule is (out of every policy that
/// holds its name, then deleted; a tuning only deleted), and the record's
/// binding released ([`RuleOutcome::released`]): the shard binds the rule. A rule
/// another open change also holds is theirs too: it is left, with
/// [`RULE_SHARED`], and only this change leaves the binding. While the
/// shard's own binding still replaces a rule, *own* may be the one that runs:
/// it is left where it is, in its policies, with [`SHARD_KEPT`] (sysdig-1.1
/// 1.31), and the record lists it unless the shard names it. While no shard
/// binds the rule ([`Client::unwritten`]), the record binds *back* in the
/// place of *own*, with the policies it is in. If *own* may be production's
/// there (a merged change lists it too), it is left as well, for the staging
/// cleanup to decide on by what production deploys ([`either_kept`]). A step that
/// fails leaves the binding as it was, so the rerun comes back here.
async fn take_back(
    client: &Client<'_>,
    rule: &RuleDeploy,
    back: &str,
    own: &Replaced,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let shared = !client.shared_with.is_empty();
    let unfinished = client.shard_replaces.as_deref();
    let left = shared || unfinished.is_some();
    // Asked before the first write.
    let productions = match client.may_replace(&own.id) {
        _ if left => false,
        Err(Failure::Rule(why)) if client.unwritten() && why.code == SHARD_KEPT => true,
        asked => {
            asked?;
            false
        }
    };
    let retires = !left && !productions;
    let targets = if rule.disable {
        Vec::new()
    } else {
        replacement_targets(client, rule).await?
    };
    let mut todo: Vec<String> = targets
        .iter()
        .map(|(id, name)| format!("add rule {back} to policy '{name}' ({id})"))
        .collect();
    if retires {
        todo.extend(retire_steps(own));
    }
    let mut steps = Steps::new(todo);
    // A disabled tuning of the shard's is not written: its removal is a
    // `DELETION` of a binding the shard holds, the production run's.
    let kept_tuning = rule.disable && rule.tuning;
    let taken = async {
        if kept_tuning {
            if let Some(event) = client.kept {
                outcome.warnings.push(shard_kept(event, back, &rule.name));
            }
        } else {
            update_copy(client, rule, back).await?;
        }
        let mut held = known_policies(client, back, &rule.name);
        if rule.disable && !rule.tuning {
            let recorded: Vec<i64> = rule
                .recorded
                .iter()
                .flat_map(|recorded| recorded.policies.iter().copied())
                .chain(held)
                .collect();
            let left = reconcile(client, rule, &recorded, outcome).await;
            outcome.beside = (outcome.binding.clone()).map(|left| SysdigBinding::new(back, left));
            left?;
            held = BTreeSet::new();
        }
        let held = rejoin(client, rule, (back, held), &targets, &mut steps, outcome).await?;
        if retires {
            retire_replaced(client, rule, own, &rule.name, false, &mut steps, outcome).await?;
        }
        Ok(held)
    }
    .await;
    // The binding stays as recorded until the take back ends: a failure
    // leaves it for the rerun.
    outcome.binding = None;
    let held = taken.map_err(|failure| steps.unfinished(failure, client.has_landed()))?;
    if client.unwritten() && !left {
        // No shard binds the rule, and nothing else would name it or the
        // policies it is in: the record binds it, as for any rule taken over
        // before production wrote its shard.
        outcome.state = IdChange::Record(back.to_owned());
        outcome.binding = Some(binding(rule, held));
        outcome.beside = None;
        outcome.replaces = None;
        if productions {
            outcome.warnings.push(either_kept(rule, own, None));
        } else {
            outcome.ended.retired.push(own.id.clone());
        }
        return Ok(());
    }
    outcome.warnings.extend(own_left(client, back, own));
    outcome.released = Some(back.to_owned());
    Ok(())
}

/// The warning of a take back of *back* that leaves this change's *own* rule on
/// the tenant; `None` when it was retired.
fn own_left(client: &Client<'_>, back: &str, own: &Replaced) -> Option<Warning> {
    if let Some(old) = client.shard_replaces.as_deref() {
        let why = if old == own.id {
            "which that binding still replaces: the production run retires it after merge"
                .to_owned()
        } else {
            format!(
                "while that binding still replaces rule {old}: the staging cleanup deletes it \
                 once production has finished"
            )
        };
        return Some(Warning {
            event: SHARD_KEPT,
            detail: format!(
                "the rule is back under the name of rule {back}, which deployment state binds, \
                 and this run cannot persist state, so it leaves rule {} ('{}'), {why}",
                own.id, own.name
            ),
        });
    }
    if client.shared_with.is_empty() {
        return None;
    }
    Some(Warning {
        event: RULE_SHARED,
        detail: format!(
            "the rule is back under the name of rule {back}, which deployment state binds, \
                 but rule {} ('{}'), which this change created, is listed by {} too: it is left \
                 to {}, and this change no longer lists it",
            own.id,
            own.name,
            client.shared_with.join(", "),
            if client.shared_with.len() == 1 {
                "it"
            } else {
                "them"
            },
        ),
    })
}

/// The shard's rule, *pending* of the binding, when the block no longer has
/// the name or kind of *old*, a rule this change shares: the inflight id
/// record binds it with `replaces` the shard's rule and lists another open
/// change (sysdig-1.1 1.29). `None` for a block that keeps *old*'s.
fn shared_replacement<'r>(
    client: &Client<'_>,
    rule: &RuleDeploy,
    old: &Replaced,
    pending: Option<&'r Replaced>,
) -> Option<&'r Replaced> {
    pending.filter(|kept| {
        client.kept.is_some()
            && !client.shared_with.is_empty()
            && client.shard_bound.as_deref() == Some(kept.id.as_str())
            && kept.id != old.id
            && (old.name != rule.name || old.tuning != rule.tuning)
    })
}

/// Whether the block has another name or kind than *old*, the one rule the
/// open changes share while no shard binds it ([`Client::unwritten`]). Nothing
/// says then which rule is production's, and the record holds one binding a
/// tenant: a change that took another rule, by a rename or by coming back to
/// the one *old* replaced, would leave the list of the rule the others use, or
/// they that of theirs, and the cleanup of one would delete it (#4943).
fn shared_unwritten(client: &Client<'_>, rule: &RuleDeploy, old: &Replaced) -> bool {
    client.unwritten()
        && !client.shared_with.is_empty()
        && client.record_bound.as_deref() == Some(old.id.as_str())
        && (old.name != rule.name || old.tuning != rule.tuning)
}

/// Whether a new rule for *old*, the one the shard binds (renamed, or gone
/// from the tenant), would take the place of another open change's staging
/// copy in the inflight id record: the record binds a rule that change made before production moved on to *old*,
/// so this run went by the shard (sysdig-1.1 1.29). The record holds one
/// binding a tenant: the other's would go to `duplicates`, for the cleanup.
/// Not so when the record binds *old* too, which the shard keeps; and *new*,
/// the rule found under the block's name, may be that copy, which the two then
/// share.
fn displaces_shared(client: &Client<'_>, old: &str, new: Option<&str>) -> bool {
    client.kept.is_some()
        && !client.shared_with.is_empty()
        && client.shard_bound.as_deref() == Some(old)
        && client.record_bound.as_deref() != Some(old)
        && (new.is_none() || new != client.record_bound.as_deref())
}

/// The warning of a rename [`displaces_shared`] refuses: nothing was
/// written, and what the author can do.
fn record_shared(client: &Client<'_>, rule: &RuleDeploy, old: &str) -> Warning {
    let others = client.shared_with.join(", ");
    Warning {
        event: RULE_SHARED,
        detail: format!(
            "'{}' was not deployed in place of rule {old}: {others} holds this rule's one staging \
             copy on this tenant, which it would replace, so nothing was written. {}",
            rule.name,
            until_closed(&others),
        ),
    }
}

/// What the author of a block that waits for the other changes can do. The
/// record lists a merged change as open until a production run folds it.
fn until_closed(others: &str) -> String {
    format!(
        "To deploy the new name here, wait until {others} is merged or closed, or close it, then \
         run this deploy again (a merged one counts as open until production's next run); the \
         production run after this change merges deploys it in any case"
    )
}

/// The warning of a rename that is not made, since *old*, which it would
/// replace, is another open change's staging copy too: listed under
/// `duplicates` it would be the cleanup's to delete while that change is
/// open. Nothing was written, and the binding stays as it is
/// ([`StateChange::None`](crate::deploy::outcome::StateChange::None)). It
/// says what the author can do.
fn left_shared(client: &Client<'_>, rule: &RuleDeploy, old: &Replaced) -> Warning {
    let others = client.shared_with.join(", ");
    Warning {
        event: RULE_SHARED,
        detail: format!(
            "the name '{}' was not deployed: the rule stands on this tenant as rule {} \
             ('{}'), which {others} uses too, so nothing was written. {}",
            rule.name,
            old.id,
            old.name,
            until_closed(&others),
        ),
    }
}

/// The shard's rule, when *old* is a rule this change made in its place: the
/// pending `replaces` of a record binding. `None` when *old* is the rule the
/// shard binds, which may carry a replacement of its own, while the shard's
/// binding does (*old* may then be the rule that runs, sysdig-1.1 1.31), or
/// when the shard's id is not known.
fn own_replacement(client: &Client<'_>, old: &Replaced, outcome: &RuleOutcome) -> Option<Replaced> {
    outcome
        .replaces
        .clone()
        .filter(|_| client.shard_bound.as_deref().is_some_and(|id| id != old.id))
        .filter(|_| client.shard_replaces.is_none())
}

/// Takes *old*, a rule to disable whose block has another name now, out of
/// its policies under the name the tenant holds it by. Not for a tuning: the
/// policies that hold its name hold the rule it tunes.
async fn leave_held(
    client: &Client<'_>,
    rule: &RuleDeploy,
    old: &Replaced,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let held = RuleDeploy {
        name: old.name.clone(),
        tuning: false,
        ..rule.clone()
    };
    let recorded = rule
        .recorded
        .as_ref()
        .map_or(&[][..], |recorded| recorded.policies.as_slice());
    reconcile(client, &held, recorded, outcome).await
}

/// Takes *old*, the rule this change made under an earlier name, out of its
/// policies, before the marked rule found takes its place in the binding. The
/// binding stays as recorded until then: a failure leaves the rerun every
/// policy either rule has to leave.
async fn leave_earlier(
    client: &Client<'_>,
    rule: &RuleDeploy,
    old: &Replaced,
    steps: &mut Steps,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let left = leave_held(client, rule, old, outcome).await;
    outcome.binding = None;
    if let Err(failure) = left {
        // Not adopted yet: no event says it is.
        outcome.marked.clear();
        return Err(steps.unfinished(failure, client.has_landed()));
    }
    steps.next();
    Ok(())
}

/// Adds to the warning of the shard's rule kept that *old* is disabled
/// ([`leave_earlier`]).
fn note_left(client: &Client<'_>, old: &Replaced, outcome: &mut RuleOutcome) {
    let kept = (outcome.warnings.iter_mut())
        .rev()
        .find(|warning| Some(warning.event) == client.kept);
    if let Some(warning) = kept {
        warning.detail = format!(
            "{}; rule {} ('{}'), which this change made before, is disabled",
            warning.detail, old.id, old.name
        );
    }
}

/// A rule to disable that row 3c would replace by creating a rule in no policy,
/// which the run could not record (sysdig-1.26; deployment-state 1.35, row
/// 3c): none is created, and the name has been checked free. When *old* is
/// the rule the shard binds, or that is not known, nothing is written: a
/// shard binding may carry a replacement of its own (a production replacement
/// not yet finished), and the shard's rule stays in its policies. Otherwise,
/// with a replacement pending, *old* is the rule an earlier run of this change
/// made, recorded with the shard's rule as `replaces`: it leaves its policies
/// under the name it holds. A tuning leaves none: the policies that hold its
/// name hold the rule it tunes.
async fn keep_disabled(
    client: &Client<'_>,
    event: &'static str,
    rule: &RuleDeploy,
    old: &Replaced,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let change = if old.name == rule.name {
        "no longer a tuning".to_owned()
    } else {
        format!("renamed to '{}'", rule.name)
    };
    // The change's own rule: a record binding, which a pending replacement of
    // the shard's rule names; never the shard's rule itself, nor any while the
    // shard's binding still replaces one.
    let own = own_replacement(client, old, outcome);
    // A tuning the change made leaves no policy: nothing is written for it
    // either.
    outcome.kept = own.is_none() || old.tuning;
    let detail = match own {
        None => format!(
            "the rule is disabled and {change}, and this run cannot persist state, so it keeps \
             rule {} ('{}'), which deployment state {}: nothing was written; the production \
             run retires it after merge",
            old.id,
            old.name,
            if client.shard_replaces.as_deref() == Some(old.id.as_str()) {
                "still replaces"
            } else {
                "binds"
            }
        ),
        Some(bound) => {
            let done = if old.tuning {
                "nothing was written".to_owned()
            } else {
                leave_held(client, rule, old, outcome).await?;
                format!("it disables rule {} ('{}') instead", old.id, old.name)
            };
            format!(
                "the rule is disabled and {change}, and this run cannot persist state, so it \
                 creates no further rule: {done}; it keeps rule {} ('{}'), which deployment \
                 state binds, and the production run retires it after merge",
                bound.id, bound.name
            )
        }
    };
    outcome.warnings.push(Warning { event, detail });
    Ok(())
}

/// The rule the replacement pending in *outcome* retires, and what the tenant
/// holds of it, when finishing that replacement by *held*, the rule bound,
/// would leave the block's detection in no policy until the block's own rule
/// is made (sysdig-1.1, Replacement, "in zero policies"; #4627). The block is
/// no longer of *held*'s kind (a tuning, or not), so [`finish`] joins *held*
/// to nothing, while the old rule still runs and *held* runs nowhere it does
/// not. `None` when finishing loses nothing: *held* is of the block's kind,
/// the block is disabled, the old rule is out of its policies or gone, or the
/// run keeps it anyway (row 3c).
async fn still_running(
    client: &Client<'_>,
    rule: &RuleDeploy,
    held: &Replaced,
    outcome: &RuleOutcome,
) -> Result<Option<(Replaced, Json)>, Failure> {
    let Some(old) = outcome.replaces.clone() else {
        return Ok(None);
    };
    if client.kept.is_some() || rule.disable || held.tuning == rule.tuning {
        return Ok(None);
    }
    // A tuning runs while it is on the tenant, in place of another tuning too.
    if held.tuning && old.tuning {
        return Ok(None);
    }
    let listed = client.listed_policies().await?;
    if !outlives(&old, held, &listed) {
        return Ok(None);
    }
    // Not found while the tenant still lists it: not known to be gone.
    let Some(remote) = client.get_rule(&old.id).await? else {
        return if still_named(client, &old.name, None, &old.id).await? {
            Err(lookup_failed(
                client,
                None,
                &format!(
                    "the tenant answered not found for Sysdig rule {}, which the pending \
                     replacement retires, but still lists it, so it is not known to be gone. \
                     Check that the token can read that rule, then deploy again.",
                    old.id
                ),
            ))
        } else {
            Ok(None)
        };
    };
    Ok(Some((old, remote)))
}

/// Whether *old*, the rule a pending replacement retires, still runs, and
/// *held*, the one that replaces it, runs in no policy *old* is not in
/// (*listed*, the tenant's policies). A tuning runs in none of its own: the
/// policies that hold its name hold the rule it tunes.
fn outlives(old: &Replaced, held: &Replaced, listed: &[Object]) -> bool {
    let places = |of: &Replaced| -> BTreeSet<i64> {
        if of.tuning {
            return BTreeSet::new();
        }
        holding(listed, &of.name)
            .into_iter()
            .map(|(id, _)| id)
            .collect()
    };
    let old_places = places(old);
    (old.tuning || !old_places.is_empty()) && places(held).is_subset(&old_places)
}

/// Undoes the replacement of *kept*, which the tenant holds as *remote* and
/// which still runs ([`still_running`]), by *held*, the rule bound: once the
/// block's own preflight passes, *held* is retired and *kept* is bound again.
/// The block then updates *kept*, under its name and kind, or replaces it, so
/// that it runs until the block's rule has joined its policies. A step that
/// fails before *held* is deleted leaves the binding as recorded; one after it
/// leaves *kept* bound. Which policies deployment state had recorded for
/// *kept* is not known any more: those the block does not name are reported,
/// and left ([`reconcile`]).
async fn undo(
    client: &Client<'_>,
    rule: &RuleDeploy,
    held: &Replaced,
    (kept, remote): (Replaced, &Json),
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let same = kept.name == rule.name && kept.tuning == rule.tuning;
    let wanted = policy_refs(joins(rule))?;
    check_policies(client, rule, &wanted, outcome).await?;
    if !same
        && marked_copy(client, rule, &kept.id, outcome)
            .await?
            .is_none()
    {
        check_name(client, rule, Some(&kept.id)).await?;
    }
    // Asked before the first write, of the rule replaced next as well.
    if !same {
        client.may_replace(&kept.id)?;
    }
    // Not adopted yet: no event says it is.
    outcome.marked.clear();
    let body = update_body(rule, &kept.id, remote)?;
    let steps = Steps::new(retire_steps(held));
    let permit = client.permit(&held.id, Reason::Replaced)?;
    retire(client, permit, &held.name, held.tuning, Read::Found)
        .await
        .map_err(|failure| steps.unfinished(failure, client.has_landed()))?;
    outcome.ended.retired.push(held.id.clone());
    let recorded = Recorded::new(kept.name.clone(), Vec::new()).with_tuning(kept.tuning);
    outcome.state = IdChange::Record(kept.id.clone());
    outcome.binding = Some(recorded.clone());
    outcome.replaces = None;
    let rule = &RuleDeploy {
        recorded: Some(recorded),
        ..rule.clone()
    };
    if !same {
        return replace(client, rule, kept, outcome).await;
    }
    if !unchanged(&body, remote) {
        client.update_rule(&kept.id, &body).await?;
    }
    reconcile(client, rule, &[], outcome).await
}

/// Finishes the replacement pending in *outcome* (the recorded binding's
/// `replaces`):
/// the rule the binding names, which the tenant holds as *name*, joins
/// each desired policy that still lacks it, and only when every join has
/// landed is the old rule retired (sysdig-1.1, Replacement). A *tuning* joins
/// none, whatever the block is now: its name is the tuned rule's, which would
/// start to run (#4626). Nor does a rule the block has another name or kind
/// than, in a run that keeps it (row 3c): [`replace`] follows, whose rule joins
/// them, and nothing is retired between the two. The rule may be production's,
/// and the binding of the rule that takes its place would not say where it was
/// put. Nothing is done without one pending.
async fn finish(
    client: &Client<'_>,
    rule: &RuleDeploy,
    (name, tuning): (&str, bool),
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let Some(old) = outcome.replaces.clone() else {
        return Ok(());
    };
    // The preflight again (sysdig-1.1, Replacement): a desired policy that
    // became Sysdig-managed or of another type is refused before any write.
    let retiring = if client.kept.is_none() {
        // Asked before the first write.
        client.may_replace(&old.id)?;
        retire_steps(&old)
    } else {
        Vec::new()
    };
    let pending = Steps::new(retiring.clone());
    let targets = async {
        let wanted = policy_refs(joins(rule))?;
        check_policies(client, rule, &wanted, outcome).await?;
        let renamed = name != rule.name || tuning != rule.tuning;
        if tuning || (client.kept.is_some() && renamed) {
            return Ok(Vec::new());
        }
        replacement_targets(client, rule).await
    }
    .await
    .map_err(|failure| pending.unfinished(failure, false))?;
    let mut todo: Vec<String> = targets
        .iter()
        .map(|(id, policy)| format!("add '{name}' to policy '{policy}' ({id})"))
        .collect();
    todo.extend(retiring);
    let mut steps = Steps::new(todo);
    let recorded: BTreeSet<i64> = rule
        .recorded
        .as_ref()
        .map(|recorded| recorded.policies.iter().copied().collect())
        .unwrap_or_default();
    let switched = Switch {
        name,
        targets: &targets,
        old: &old,
        held: recorded,
        resuming: true,
        found: !outcome.marked.is_empty(),
    };
    switched
        .run(client, rule, &mut steps, outcome)
        .await
        .map_err(|failure| steps.unfinished(failure, false))
}

/// A replacement's switch from *old* to the rule named *name*: each join of
/// *targets*, read back ([`Client::edit_policy`]) and recorded in the
/// binding as it lands (*held*: what the binding records already), then the
/// old rule's retire, and `replaces` dropped.
struct Switch<'s> {
    /// The new rule's name.
    name: &'s str,
    /// The desired policies to join, as ids and names.
    targets: &'s [(i64, String)],
    /// The rule retired.
    old: &'s Replaced,
    /// The policies the binding records for the new rule already.
    held: BTreeSet<i64>,
    /// Whether this finishes a pending replacement: the binding's recorded
    /// policies are then the new rule's, not the old rule's, so a policy
    /// holding the old rule is not reported as joined by hand.
    resuming: bool,
    /// Whether the new rule was found by its marker, not created.
    found: bool,
}

impl Switch<'_> {
    /// Runs the switch, marking each step done in *steps*.
    async fn run(
        mut self,
        client: &Client<'_>,
        rule: &RuleDeploy,
        steps: &mut Steps,
        outcome: &mut RuleOutcome,
    ) -> Result<(), Failure> {
        let adopts = !of_the_shard(client, rule, outcome);
        for (id, policy) in self.targets {
            let joined = client
                .edit_policy(&id.to_string(), policy, Edit::Join(self.name))
                .await;
            // As in `reconcile`: recorded once the write may have landed.
            if client.has_put_in(*id, self.name) || (joined.is_ok() && adopts) {
                self.held.insert(*id);
                outcome.binding = Some(binding_named(self.name, rule, self.held.clone()));
            }
            joined?;
            steps.next();
        }
        // Row 3c: a run that cannot persist state keeps the rule deployment
        // state binds on a tenant that accepts RELEASE, and the replacement
        // stays pending; production retires it.
        if let Some(event) = client.kept {
            let kept = outcome.replaces.as_ref();
            // None is pending once the block is back under its name. A pending
            // replacement the block renames again is reported once, by that
            // rename (`replace`), which keeps or disables this rule; a rename
            // back to the kept rule's name reports nothing else, so it is
            // reported here (sysdig-1.26).
            let renamed_again = self.resuming && rule.name != self.name;
            if let Some(kept) = kept
                .filter(|kept| kept.name != self.name && !(renamed_again && rule.name != kept.name))
            {
                outcome.warnings.push(Warning {
                    event,
                    detail: format!(
                        "the rule is renamed to '{}', and this run cannot persist state, so it \
                         keeps rule {} ('{}'), which deployment state binds: the rule '{}' {} \
                         beside it, and the production run retires the old one after merge",
                        self.name,
                        kept.id,
                        kept.name,
                        self.name,
                        if self.found || self.resuming {
                            "stays"
                        } else {
                            "was created"
                        }
                    ),
                });
            }
            return Ok(());
        }
        // Every join has landed and been read back: the old rule may leave
        // its policies now, and never before.
        retire_replaced(
            client,
            rule,
            self.old,
            self.name,
            !self.resuming,
            steps,
            outcome,
        )
        .await?;
        outcome.ended.retired.push(self.old.id.clone());
        outcome.replaces = None;
        Ok(())
    }
}

/// A replacement's retire of *old* ([`retire`]'s steps, each marked in
/// *steps*). A rule the name's lookup no longer lists is gone already: it is
/// retired with nothing written. Else, once no other rule but tunings holds
/// its name ([`name_held_alone`]), out of every listed policy that holds it (neither
/// when the old rule is a tuning, as the binding's `replaces_tuning` says),
/// then deleted. A policy neither recorded for the block nor
/// desired held the old rule by hand: its membership is not carried to the
/// rule named *new*, and is reported with [`POLICY_UNRECORDED`].
async fn retire_replaced(
    client: &Client<'_>,
    rule: &RuleDeploy,
    old: &Replaced,
    new: &str,
    report_unrecorded: bool,
    steps: &mut Steps,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let permit = client.permit(&old.id, Reason::Replaced)?;
    if !old.tuning {
        if name_held_alone(client, &old.id, &old.name, Read::None).await? == Held::Gone {
            return Ok(());
        }
        let wanted = policy_refs(policies(rule))?;
        let recorded = rule
            .recorded
            .as_ref()
            .map_or(&[][..], |recorded| recorded.policies.as_slice());
        let known = known_policies(client, &old.id, &old.name);
        let listed = client.listed_policies().await?;
        for (id, name) in holding(&listed, &old.name) {
            let known = recorded.contains(&id)
                || known.contains(&id)
                || wanted.iter().any(|PolicyRef::Id(wanted)| *wanted == id);
            if report_unrecorded && !known {
                outcome.warnings.push(Warning {
                    event: POLICY_UNRECORDED,
                    detail: format!(
                        "policy '{name}' ({id}) held the old rule '{}', which deployment state \
                         does not record for this block: the rule '{new}' was not added to it",
                        old.name
                    ),
                });
            }
            client
                .edit_policy(&id.to_string(), &name, Edit::Leave(&old.name))
                .await?;
        }
        steps.next();
    }
    client.delete_rule(permit).await?;
    steps.next();
    Ok(())
}

/// The binding of *rule*, recorded in *held*: a tuning's says so
/// (deployment-state 1.15).
fn binding(rule: &RuleDeploy, held: BTreeSet<i64>) -> Recorded {
    Recorded::new(rule.name.clone(), held.into_iter().collect::<Vec<i64>>())
        .with_tuning(rule.tuning)
}

/// [`binding`] under the name *name* (the rule the tenant holds, which a
/// pending replacement finishes under).
fn binding_named(name: &str, rule: &RuleDeploy, held: BTreeSet<i64>) -> Recorded {
    Recorded::new(name, held.into_iter().collect::<Vec<i64>>()).with_tuning(rule.tuning)
}

/// Brings the rule's policy membership to what the block wants (sysdig-1.1,
/// Reconcile and Disable), recording in `outcome.binding` after every write
/// what holds the rule, so a failure part-way records what landed:
///
/// - a rule to run joins each desired policy that lacks it, then leaves
///   each policy *recorded* and no longer desired; it records the desired
///   ones, adopting a membership made by hand (but for the shard's rule in a
///   run that cannot write the shard, [`of_the_shard`]);
/// - a rule to disable leaves every policy recorded or desired, and records
///   none;
/// - a policy that holds the rule and is neither recorded nor desired was
///   joined by hand: it is left alone and named by `sysdig_policy_unrecorded`.
///
/// A tuning joins and leaves no policy, and records none. What any other entry
/// of deployment state names for this rule counts as *recorded* too
/// ([`known_policies`]): an earlier run put it there.
async fn reconcile(
    client: &Client<'_>,
    rule: &RuleDeploy,
    recorded: &[i64],
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    let wanted = policies(rule);
    let desired = if wanted.is_empty() {
        Vec::new()
    } else {
        named(client, wanted).await?
    };
    let desired_ids: BTreeSet<i64> = desired.iter().map(|(id, _)| *id).collect();
    // A tuning's name is its base rule's: it leaves no policy, which would
    // take the base rule out, and records none.
    let recorded: BTreeSet<i64> = if rule.tuning {
        BTreeSet::new()
    } else {
        let known = policies_of(client, rule, outcome);
        recorded.iter().copied().chain(known).collect()
    };
    // A membership a person made in the shard's rule is production's to adopt:
    // the change may close, and the rule must then stay in the policy.
    let adopts = !of_the_shard(client, rule, outcome);
    let mut held = recorded.clone();
    outcome.binding = Some(binding(rule, held.clone()));
    let leaving: BTreeSet<i64> = if rule.disable {
        recorded.union(&desired_ids).copied().collect()
    } else {
        for (id, name) in &desired {
            let joined = client
                .edit_policy(&id.to_string(), name, Edit::Join(&rule.name))
                .await;
            // Recorded whether the read that confirms it answered or not: the
            // write may have landed (#4783).
            if client.has_put_in(*id, &rule.name) || (joined.is_ok() && adopts) {
                held.insert(*id);
                outcome.binding = Some(binding(rule, held.clone()));
            }
            joined?;
        }
        recorded.difference(&desired_ids).copied().collect()
    };
    leave(client, rule, leaving, &mut held, |held| {
        outcome.binding = Some(binding(rule, held.clone()));
    })
    .await?;
    if !rule.tuning {
        let known: BTreeSet<i64> = recorded.union(&desired_ids).copied().collect();
        unrecorded(client, rule, &known, outcome).await?;
    }
    Ok(())
}

/// Takes the rule out of the policies *leaving*, and each out of *held*, which
/// *record* is told after every one.
async fn leave(
    client: &Client<'_>,
    rule: &RuleDeploy,
    leaving: BTreeSet<i64>,
    held: &mut BTreeSet<i64>,
    mut record: impl FnMut(&BTreeSet<i64>),
) -> Result<(), Failure> {
    if leaving.is_empty() {
        return Ok(());
    }
    let listed = client.listed_policies().await?;
    for id in leaving {
        // A policy the tenant no longer lists was deleted: it counts as left,
        // as one that answers `404` does.
        if let Some(name) = policy_named(&listed, id) {
            client
                .edit_policy(&id.to_string(), &name, Edit::Leave(&rule.name))
                .await?;
        }
        held.remove(&id);
        record(held);
    }
    Ok(())
}

/// Whether the rule that *rule* is now is the one the shard binds, in a run
/// that cannot write the shard.
fn of_the_shard(client: &Client<'_>, rule: &RuleDeploy, outcome: &RuleOutcome) -> bool {
    let ((IdChange::Record(id), _) | (_, Action::Update(id))) = (&outcome.state, &rule.action)
    else {
        return false;
    };
    client.kept.is_some() && client.shard_bound.as_ref() == Some(id)
}

/// The policies deployment state knows the rule that *rule* is now to be in,
/// beside its binding's: the one this run records, else the one it updates.
/// None for a tuning, whose name is the tuned rule's.
fn policies_of(client: &Client<'_>, rule: &RuleDeploy, outcome: &RuleOutcome) -> BTreeSet<i64> {
    if rule.tuning {
        return BTreeSet::new();
    }
    match (&outcome.state, &rule.action) {
        (IdChange::Record(id), _) | (_, Action::Update(id)) => {
            known_policies(client, id, &rule.name)
        }
        _ => BTreeSet::new(),
    }
}

/// The policies deployment state knows the rule *id*, named *name*, to be in
/// ([`DeployRequest::policies_known`]): an earlier run put it there, whichever
/// file recorded it (#4780, #4781).
fn known_policies(client: &Client<'_>, id: &str, name: &str) -> BTreeSet<i64> {
    client
        .known
        .iter()
        .chain(&client.displaced)
        .filter(|(listed, held)| listed == id && held.name == name)
        .flat_map(|(_, held)| held.policies.iter().copied())
        .collect()
}

/// The name of the listed policy *id*, `None` when the tenant does not list
/// it.
fn policy_named(listed: &[Object], id: i64) -> Option<String> {
    listed
        .iter()
        .find(|policy| policy.get("id").and_then(Json::as_i64) == Some(id))
        .map(|policy| policy.get("name").map(Json::to_text).unwrap_or_default())
}

/// The listed policies whose rule names hold *name*, as `(id, name)`.
fn holding(listed: &[Object], name: &str) -> Vec<(i64, String)> {
    listed
        .iter()
        .filter(|policy| {
            rule_names(policy)
                .iter()
                .any(|held| held.as_str() == Some(name))
        })
        .filter_map(|policy| {
            Some((
                policy.get("id").and_then(Json::as_i64)?,
                policy.get("name").map(Json::to_text).unwrap_or_default(),
            ))
        })
        .collect()
}

/// `sysdig_policy_unrecorded` for each listed policy that holds the rule and
/// is not *known* (recorded or desired): joined by hand.
/// Deploy leaves it alone; for a rule disabled, the rule still runs there.
async fn unrecorded(
    client: &Client<'_>,
    rule: &RuleDeploy,
    known: &BTreeSet<i64>,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    // Nothing to compare against before anything was listed: a rule in no
    // policy recorded or desired has no listing to read, and is not sent one.
    if known.is_empty() && client.policies.held().is_none() {
        return Ok(());
    }
    let listed = client.listed_policies().await?;
    let others: Vec<String> = holding(&listed, &rule.name)
        .into_iter()
        .filter(|(id, _)| !known.contains(id))
        .map(|(id, name)| format!("{id} ('{name}')"))
        .collect();
    if others.is_empty() {
        return Ok(());
    }
    let detail = if rule.disable {
        format!(
            "the rule '{}' is still active in policies deployment state does not record, which \
             deploy leaves alone: {}; remove it there by hand to stop it",
            rule.name,
            others.join(", ")
        )
    } else {
        format!(
            "the rule is also in policies deployment state does not record, which deploy \
             leaves alone: {}",
            others.join(", ")
        )
    };
    outcome.warnings.push(Warning {
        event: POLICY_UNRECORDED,
        detail,
    });
    Ok(())
}

/// Retires the rule *permit* is for, named *name* (sysdig-1.25, Retire one rule):
/// once no other rule but tunings holds *name* ([`name_held_alone`]), it
/// leaves every listed policy whose rule names hold *name*, whether or not
/// deployment state records it (Sysdig refuses to delete a rule a policy
/// holds), then is deleted; a policy or a rule already gone counts as done.
/// A rule the lookup of *name* no longer lists is retired already
/// ([`Held::Gone`]) when no read found it (*read*); after a read that did, it
/// fails. Either way nothing is written. A tuning is neither looked up nor
/// leaves a policy: the policies that hold its name hold the rule it tunes. A
/// rule with no name known is in no policy.
async fn retire(
    client: &Client<'_>,
    permit: DeletePermit,
    name: &str,
    tuning: bool,
    read: Read,
) -> Result<Held, Failure> {
    let rule_id = permit.id();
    if !tuning && !name.is_empty() {
        if name_held_alone(client, rule_id, name, read).await? == Held::Gone {
            return Ok(Held::Gone);
        }
        let listed = client.listed_policies().await?;
        for (id, policy) in holding(&listed, name) {
            client
                .edit_policy(&id.to_string(), &policy, Edit::Leave(name))
                .await?;
        }
    }
    client.delete_rule(permit).await?;
    Ok(Held::Alone)
}

/// Whether the rule *rule_id* named *name*, to delete, is gone from Sysdig
/// already, confirmed by the tenant itself (#3849): its read (`GET
/// /api/secure/rules/{id}`) answers `404`, which a route answers too, and
/// the rule-name lookup the preflight makes (`GET
/// /api/secure/rules/groups?name=`) answers a 2xx list in which no rule has
/// the id. Nothing is written either way. A 2xx read is the rule held; a
/// rule whose name is not known cannot be looked up, and is not confirmed
/// gone (its delete runs as before). A `404` read while the lookup still
/// lists the id points at the read's path, not at an absent rule, so the
/// rule fails with nothing written: the `DELETE` on that same path would
/// take its own `404` for done.
///
/// # Errors
///
/// The read's other answers, the lookup's failure, a lookup that is not a
/// list of rules each with an `id`, and a lookup that still lists the id:
/// the rule's failure (nothing written).
async fn confirmed_gone(client: &Client<'_>, rule_id: &str, name: &str) -> Result<bool, Failure> {
    if name.is_empty() {
        return Ok(false);
    }
    let action = format!("read rule {rule_id}");
    let answer = client
        .send(
            &crate::transport::Method::GET,
            &client.rule_path(rule_id)?,
            None,
            &action,
        )
        .await?;
    match answer.status {
        200..=299 => return Ok(false),
        404 => {}
        _ => return Err(http_failure(&action, &answer).into()),
    }
    confirm_unlisted(client, rule_id, name).await?;
    Ok(true)
}

/// After a `404` to the read of rule *rule_id* named *name*: `Ok` when the
/// rule-name lookup answers a list in which no rule has the id, so the rule
/// is gone (#3849).
///
/// # Errors
///
/// The lookup's failure, a lookup that is not a list of rules each with an
/// `id`, and a lookup that still lists the id: the rule's failure.
async fn confirm_unlisted(client: &Client<'_>, rule_id: &str, name: &str) -> Result<(), Failure> {
    let looked_up = client.rules_named(name).await?;
    let unreadable = || {
        Failure::from(ApiError::request(
            None,
            format!(
                "look up rule name '{name}' to confirm rule {rule_id} gone: the response is not \
                 a list of rules with their ids"
            ),
        ))
    };
    let rules = preflight::rules_of(&looked_up).ok_or_else(unreadable)?;
    let mut held = false;
    for listed in rules {
        let id = listed.get("id").map(Json::to_text).ok_or_else(unreadable)?;
        held |= id == rule_id;
    }
    if held {
        return Err(Failure::from(ApiError::request(
            Some(404),
            format!("read rule {rule_id} answered 404, but the rule-name lookup still lists it"),
        )));
    }
    Ok(())
}

/// Whether *id* is a Sysdig rule id as a binding holds it: a canonical
/// decimal integer (sysdig-1.1, the binding object), so no sign, space or
/// leading zero.
fn is_canonical_rule_id(id: &str) -> bool {
    id.bytes().all(|byte| byte.is_ascii_digit())
        && id
            .parse::<i64>()
            .is_ok_and(|number| number.to_string() == id)
}

/// Why the *rule* read for *request* is not the copy to delete (sysdig-1.1,
/// "The inflight id record"), or `None` when it is: a custom rule of the
/// binding's kind and of exactly its *name*, and, for a rule the marker is
/// required of, carrying its marker tag. A tuning carries no marker.
fn not_the_copy(rule: &Object, name: &str, request: &StagedDelete) -> Option<String> {
    let id = request.id();
    if preflight::sysdig_own(rule) {
        return Some(format!(
            "Sysdig rule {id} is Sysdig's own (origin Sysdig), which opentide never deletes"
        ));
    }
    if preflight::appends(rule) != request.is_tuning() {
        let kinds = if request.is_tuning() {
            "a rule, not the tuning"
        } else {
            "a tuning, not the rule"
        };
        return Some(format!("Sysdig rule {id} is {kinds} the record binds"));
    }
    if rule.get("name").and_then(Json::as_str) != Some(name) {
        return Some(format!("Sysdig rule {id} is not named {name:?}"));
    }
    if request.marker_required() && !request.is_tuning() {
        let tag = opentide_compile::sysdig::marker_tag(request.uuid());
        if !preflight::carries(rule, &tag) {
            return Some(format!(
                "Sysdig rule {id} does not carry the marker of its rule, the tag {tag}"
            ));
        }
    }
    None
}

/// The recorded rule is gone from Sysdig (404): create it again, as a
/// create would; one to disable is forgotten.
async fn recreate(
    client: &Client<'_>,
    rule: &RuleDeploy,
    wanted: &[PolicyRef],
    bound: &str,
    outcome: &mut RuleOutcome,
) -> Result<(), Failure> {
    if rule.disable {
        outcome.warnings.push(Warning {
            event: "sysdig_rule_missing",
            detail: "the recorded rule no longer exists on the tenant; its id is removed"
                .to_owned(),
        });
        outcome.state = IdChange::Forget;
        return Ok(());
    }
    outcome.warnings.push(Warning {
        event: RULE_RECREATED,
        detail: "the recorded rule no longer exists on the tenant; creating it again".to_owned(),
    });
    if let Some(refusal) = &rule.recreate_refusal {
        return Err(ApiError::request(None, refusal.clone()).into());
    }
    let recorded = rule
        .recorded
        .as_ref()
        .map_or(&[][..], |recorded| recorded.policies.as_slice());
    create(client, rule, wanted, Some(bound), recorded, outcome).await
}

/// A policy a request or a tenant setup names: a Sysdig policy id
/// (sysdig-1.1). The preflight (`preflight`) reads policies this way.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicyRef {
    /// A Sysdig policy id.
    Id(i64),
}

/// The decimal text a Sysdig policy id travels as in a request
/// ([`DeployRequest::policies`]): the one form, so an id never compares
/// unequal to itself as `7` and `"7"`.
pub fn policy_id_text(id: i64) -> String {
    id.to_string()
}

/// A request's policy read strictly (sysdig-1.1): only canonical decimal
/// text of an id of at least 1 (no sign, no leading zeros, no white space,
/// within `i64`) is an id. Any other text (`0`, `-1`, `007`, ` 7`, `1e3`,
/// `1.5`, one past `i64::MAX`, a name) is `sysdig_policy_id`, as the block's
/// own `0` or `"p"` is.
fn policy_ref(item: &str) -> Result<i64, ApiError> {
    let canonical = !item.is_empty()
        && !item.starts_with('0')
        && item.bytes().all(|byte| byte.is_ascii_digit());
    if canonical && let Ok(id) = item.parse::<i64>() {
        return Ok(id);
    }
    Err(ApiError {
        code: POLICY_ID,
        status: None,
        message: format!(
            "sysdig_policy_id: policy '{item}' is not a Sysdig policy id: an integer of at \
             least 1, written as decimal digits with no sign, leading zero or space"
        ),
    })
}

/// Each policy a rule names, read by [`policy_ref`]; the first refused fails
/// the rule (`sysdig_policy_id`).
fn policy_refs(names: &[String]) -> Result<Vec<PolicyRef>, ApiError> {
    names
        .iter()
        .map(|item| policy_ref(item).map(PolicyRef::Id))
        .collect()
}

/// The policies named by id ([`policy_refs`]), each as its id and name, from
/// the run's one listing; `sysdig_policy_missing` for those the tenant
/// lacks.
async fn named(client: &Client<'_>, names: &[String]) -> Result<Vec<(i64, String)>, Failure> {
    let wanted = policy_refs(names)?;
    let listed = client.listed_policies().await?;
    let find = |policy: &PolicyRef| preflight::find(&listed, policy);
    let missing: Vec<String> = wanted
        .iter()
        .filter(|policy| find(policy).is_none())
        .map(|PolicyRef::Id(id)| format!("with id {id}"))
        .collect();
    if !missing.is_empty() {
        return Err(ApiError {
            code: POLICY_MISSING,
            status: None,
            message: format!(
                "no runtime policy {} on tenant {}; create it in Sysdig Secure, or change the \
                 block's or the tenant's policies",
                missing.join(", "),
                client.tenant()
            ),
        }
        .into());
    }
    Ok(wanted
        .iter()
        .filter_map(find)
        .filter_map(|policy| {
            Some((
                policy.get("id").and_then(Json::as_i64)?,
                policy.get("name").map(Json::to_text).unwrap_or_default(),
            ))
        })
        .collect())
}

/// A policy's rule names; none when it has no `ruleNames`.
fn rule_names(policy: &Object) -> Vec<Json> {
    match policy.get("ruleNames") {
        Some(Json::Array(names)) => names.clone(),
        _ => Vec::new(),
    }
}

/// *policy* with *names* as its rule names, in their place, and its `rules`
/// (`[{ruleName, enabled}]`) kept in step when it has them (sysdig-1.1): the
/// rule *joined* is `{ruleName, enabled: true}`, whatever entry it had; an
/// entry of another name kept stays as it was; a name gone is dropped. Every
/// other property, `version` included, is sent as read.
fn with_rule_names(policy: &Object, names: Vec<Json>, joined: Option<&str>) -> Object {
    let mut updated = policy.clone();
    if let Some(Json::Array(rules)) = policy.get("rules") {
        let entry = |name: &Json| {
            let held = rules
                .iter()
                .find(|rule| rule.get("ruleName") == Some(name))
                .filter(|_| name.as_str() != joined);
            held.cloned().unwrap_or_else(|| {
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
    /// The policies each tenant lists, read once for the run's read-backs
    /// ([`PolicyIndex`]), by tenant name: a drift run asks for them once a
    /// tenant, never once a rule. A deploy has its own ([`tenant_state`]).
    audited: Mutex<std::collections::BTreeMap<String, Arc<PolicyIndex>>>,
    /// The policies each tenant lists for `retire-staging`, by tenant name:
    /// listed once a tenant run (sysdig-1.1, Write safety), kept in step
    /// with the run's own policy writes, and dropped when
    /// [`begin`](Deployer::begin) opens the tenant again.
    retiring: Mutex<std::collections::BTreeMap<String, Arc<PolicyIndex>>>,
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
        Self {
            clock,
            audited: Mutex::default(),
            retiring: Mutex::default(),
        }
    }

    /// The policy index the staging retires of *tenant* share in this run.
    fn retire_index(&self, tenant: &str) -> Arc<PolicyIndex> {
        let mut held = self.retiring.lock().unwrap_or_else(PoisonError::into_inner);
        Arc::clone(held.entry(tenant.to_owned()).or_default())
    }

    /// The policy listing the read-backs of *tenant* share.
    fn audit_index(&self, tenant: &str) -> Arc<PolicyIndex> {
        let mut held = self.audited.lock().unwrap_or_else(PoisonError::into_inner);
        Arc::clone(held.entry(tenant.to_owned()).or_default())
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

    /// The tenant setup's `policies` against the tenant's, from one `GET
    /// /api/v2/policies` (sysdig-1.1, Tenant setup): each exists, is not
    /// Sysdig-managed and is enabled ([`audit`]), with its `name` label read
    /// against the tenant's (`setup_policies`); and each event source of
    /// `sources` (the rules of the workspace that join the tenant's policies
    /// by type) has a listed policy of the type it joins
    /// ([`POLICY_REQUIRED`]). Nothing is written.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Vec<crate::connector::SetupFinding>>, DeployError>> {
        Box::pin(async move {
            let entries = setup_policies(cx.tenant)
                .map_err(|refused| rule_failure((refused, None), &cx.tenant.label.tenant))?;
            if entries.is_empty() && sources.is_empty() {
                return Ok(Some(Vec::new()));
            }
            let index = PolicyIndex::default();
            let client = Client::new(cx, &index).with_clock(Arc::clone(&self.clock));
            let listed = match client.listed_policies().await {
                Ok(listed) => listed,
                Err(Failure::Tenant(error)) => return Err(tenant_failure(error)),
                Err(Failure::Rule(error)) => {
                    return Err(rule_failure((error, None), &cx.tenant.label.tenant));
                }
            };
            let mut found = audit(&listed, &entries);
            found.extend(required(&listed, &entries, sources));
            Ok(Some(found))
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
        Box::pin(async move {
            // A new tenant run lists the policies afresh for its retires.
            self.retiring
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .remove(&cx.tenant.label.tenant);
            self.open(cx).await?;
            let index = PolicyIndex::default();
            // sysdig-1.1, Tenant policy checks: before the first rule write,
            // each policy the tenant setup lists exists and is not
            // Sysdig-managed, from the run's one listing. A failure is the
            // tenant's, reported once, and nothing is sent to it.
            let entries = setup_policies(cx.tenant).map_err(|refused| {
                tenant_scoped(rule_failure((refused, None), &cx.tenant.label.tenant))
            })?;
            if !entries.is_empty() {
                let client = Client::new(cx, &index).with_clock(Arc::clone(&self.clock));
                let listed = match client.listed_policies().await {
                    Ok(listed) => listed,
                    Err(Failure::Tenant(error)) => return Err(tenant_failure(error)),
                    Err(Failure::Rule(error)) => {
                        return Err(tenant_scoped(rule_failure(
                            (error, None),
                            &cx.tenant.label.tenant,
                        )));
                    }
                };
                let errors: Vec<_> = audit(&listed, &entries)
                    .into_iter()
                    .filter(|finding| finding.error)
                    .collect();
                if let Some(first) = errors.first() {
                    let named: Vec<String> = errors
                        .iter()
                        .map(|finding| format!("{}: {}", finding.code, finding.message))
                        .collect();
                    let failure = DeployFailure::new(
                        first.code,
                        format!(
                            "tenant setup of {}: {}; nothing was sent to the tenant. Correct \
                             `[[tenants.setup.policies]]`",
                            cx.tenant.label.tenant,
                            named.join("; ")
                        ),
                    )
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", cx.tenant.label.tenant.as_str());
                    return Err(tenant_scoped(DeployError::rule(failure)));
                }
            }
            Ok(TenantState::of(index))
        })
    }

    /// One rule. A create, update or disable reads its name and whether it
    /// is a tuning from the compiled body (`name`, `details.append`); a
    /// [`Operation::Disable`] disables. Its runtime policies are the
    /// request's ([`DeployRequest::policies`]: the block's), else the
    /// tenant's (its setup's `policies`), as `opentide deploy` chooses them,
    /// reconciled against the binding ([`DeployRequest::recorded`]); an
    /// update whose binding's `tuning` differs from the body's is refused
    /// before any write. A recorded rule the tenant lost is created again
    /// and its new id returned, unless the request refuses it
    /// ([`DeployRequest::recreate_refusal`]). A delete takes the name and
    /// whether the rule is a tuning from its binding, with no `GET`; only a
    /// delete with neither binding nor body reads the rule. A created rule's
    /// id is the [`RULE_CREATED`] event.
    ///
    /// A rule Sysdig refuses fails with [`REQUEST_FAILED`] and its status
    /// ([`RATE_LIMITED`], [`POLICY_WRITE_CONFLICT`] or [`RULE_WRITE_DROPPED`]
    /// for a write that did not land), or the refusal's code; its [`DeployError::partial`] keeps the id of a
    /// rule created before the failure (its policies refused) and the
    /// warnings raised (`sysdig_rule_recreated` before a refused recreate).
    /// Refused credentials or an unreachable tenant fail the tenant, except
    /// after a create: the rule is on the tenant, so it fails as a
    /// [`DEPLOY_PARTIAL`] whose `cause` is the tenant's code, keeping its id
    /// (the next rule's request stops the tenant).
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
            // A request that names its rule's marker (`opentide deploy`'s)
            // is found by it before it is created, and a rule it lost is
            // looked up before it is created again (sysdig-1.1, Pull-request
            // staging); any other is sent to its id, or created, as ever.
            let marked = request.adopt || request.uuid.is_some();
            let mut client = Client::new(cx, index).with_clock(Arc::clone(&self.clock));
            if marked {
                client = client.marked(
                    marker_uuid(request),
                    &request.bound_elsewhere,
                    &request.tunings_bound,
                    &request.retiring,
                    request.bound_unknown.as_deref(),
                );
            }
            client.listed = tunings_listed(request);
            client.displaced.clone_from(&request.rules_displaced);
            client.known.clone_from(&request.policies_known);
            client.clearance = request.cleared();
            if request.keep_bound.is_some() {
                client = client.keeping(request);
            }
            let mut body: Option<Json> = serde_json::from_slice(&request.body).ok();
            let delete = request.operation == Operation::Delete;
            let (name, tuning) = match &request.recorded {
                // A delete or a prune decides from the binding, with no
                // `GET` (deployment-state 1.15): the name it was deployed
                // under, which a block renamed in the same change no longer
                // gives, and whether it is a tuning, whose name is the tuned
                // rule's.
                Some(recorded) if delete => (recorded.name.clone(), recorded.tuning),
                _ => {
                    if delete && identity(body.as_ref()).0.is_empty() {
                        // A request addressed to the rule's uuid names its
                        // rule by its body alone: there is no id to read.
                        if request.adopt {
                            return Err(rule_failure(
                                (
                                    ApiError {
                                        code: RULE_LOOKUP_FAILED,
                                        status: None,
                                        message: format!(
                                            "the request to remove rule {} carries no body, so \
                                             the name to look it up by is not known; nothing was \
                                             written",
                                            request.rule_id
                                        ),
                                    },
                                    None,
                                ),
                                tenant,
                            ));
                        }
                        // A delete with no binding and no body (the SDK's)
                        // reads the rule for its name and whether it is a
                        // tuning.
                        body = match client.get_rule(&request.rule_id).await {
                            Ok(body) => body,
                            Err(Failure::Tenant(error)) => return Err(tenant_failure(error)),
                            Err(Failure::Rule(error)) => {
                                return Err(rule_failure((error, None), tenant));
                            }
                        };
                    }
                    identity(body.as_ref())
                }
            };
            // The block's policies, else the tenant's for the rule's policy
            // type (sysdig-1.1, Policy resolution).
            let kind = policy_type_of(body.as_ref());
            let (policies, by_type) = requested_policies(cx.tenant, request, kind, &name);
            let refusal = request
                .recreate_refusal
                .as_ref()
                .filter(|refusal| !refusal.message.is_empty());
            let sender = Sender {
                cx,
                request,
                client,
                index,
                name,
                tuning,
                policies,
                by_type,
                kind,
                refusal,
                tenant,
                lost: std::sync::atomic::AtomicBool::new(false),
            };
            if !marked {
                let target = match addressed(request, tenant) {
                    Ok(target) => target,
                    Err(kept) => return *kept,
                };
                return match sender.apply(target).await? {
                    adopt::Sent::Done(done) | adopt::Sent::Gone(done) => Ok(done),
                };
            }
            let sender = &sender;
            let find = |gone: Option<String>| async move {
                let tag = sender.client.marker.as_deref().filter(|_| !sender.tuning);
                let recorded = request.recorded.as_ref().map(|held| held.name.as_str());
                let gone = gone.as_deref().map(|id| (id, recorded));
                match find_marked(&sender.client, &sender.name, tag, gone).await {
                    Ok(listing) => Ok(listing),
                    Err(Failure::Tenant(error)) => Err(tenant_failure(error)),
                    Err(Failure::Rule(error)) => Err(rule_failure((error, None), tenant)),
                }
            };
            let apply = |target: adopt::Target| sender.apply(target);
            adopt::deploy(&ADOPTION, (tenant, request), find, apply).await
        })
    }

    /// Deletes the staging copy of a rule a closed pull request left
    /// (sysdig-1.1, "The inflight id record"). The request's id must be a
    /// canonical decimal integer and its binding's name known, else the copy
    /// is left and nothing is sent. `GET /api/secure/rules/{id}` must then
    /// answer a rule that is not Sysdig's own, is a tuning exactly when the
    /// binding is one, has the binding's name, and, for a rule, carries its
    /// marker tag (not asked of a `displaced` id); any other is left with
    /// nothing written. A rule then leaves every listed policy that holds
    /// its name and is deleted; a tuning is only deleted. A `404` to the
    /// read, which a route answers too, is gone only when the rule-name
    /// lookup lacks the id (#3849). The rules the binding `replaces` are the
    /// caller's to pass, each as a request of its own.
    ///
    /// # Errors
    ///
    /// A read that fails or answers another rule, a `404` the lookup does
    /// not confirm, or a policy write or `DELETE` Sysdig refuses
    /// ([`RULE_IN_USE`] for a rule a policy still holds), is the rule's
    /// failure. A refused token (`401`, `403`) or no answer stops the
    /// tenant.
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        Box::pin(self.retire_copy(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }
}

impl Sysdig {
    /// [`Deployer::retire_staged`].
    async fn retire_copy(
        &self,
        cx: TenantContext<'_>,
        request: &StagedDelete,
    ) -> Result<Retired, DeployError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let id = request.id();
        if !is_canonical_rule_id(id) {
            return Ok(Retired::Left(format!(
                "{id:?} is not a Sysdig rule id (a canonical decimal integer)"
            )));
        }
        let Some(name) = request.name().filter(|name| !name.is_empty()) else {
            return Ok(Retired::Left(format!(
                "the record names no rule for Sysdig rule {id}, so it is not known to be the copy"
            )));
        };
        // The tenant run's one listing, kept in step with its writes.
        let policies = self.retire_index(tenant);
        let client = Client::new(cx, &policies).with_clock(Arc::clone(&self.clock));
        match retire_checked(&client, name, request).await {
            Ok(retired) => Ok(retired),
            Err(Failure::Tenant(error)) => Err(tenant_failure(error)),
            Err(Failure::Rule(mut error)) => {
                error.message = format!(
                    "{}; rule {id} of tenant {tenant:?} is left for the next run",
                    error.message
                );
                Err(rule_failure((error, None), tenant))
            }
        }
    }
}

/// Reads the copy *request* names, checks it is the one, then retires it
/// ([`retire`]).
async fn retire_checked(
    client: &Client<'_>,
    name: &str,
    request: &StagedDelete,
) -> Result<Retired, Failure> {
    let id = request.id();
    let Some(answer) = client.get_rule(id).await? else {
        confirm_unlisted(client, id, name).await?;
        return Ok(Retired::Gone);
    };
    // A `2xx` that is not this rule, or not all of it (a proxy's `{}`, a
    // rule without the `details` and `tags` every Sysdig rule is read with,
    // a tuning's `tags: []` included), proves nothing: nothing is written
    // on it.
    let rule = answer
        .as_object()
        .filter(|rule| {
            rule.get("id").map(Json::to_text).as_deref() == Some(id)
                && rule
                    .get("name")
                    .and_then(Json::as_str)
                    .is_some_and(|name| !name.is_empty())
                && matches!(rule.get("details"), Some(Json::Object(_)))
                && matches!(rule.get("tags"), Some(Json::Array(_)))
        })
        .ok_or_else(|| {
            ApiError::request(
                Some(200),
                format!("read rule {id}: the answer is not the rule asked for"),
            )
        })?;
    if let Some(reason) = not_the_copy(rule, name, request) {
        return Ok(Retired::Left(reason));
    }
    let tenant = &client.cx.tenant.label.tenant;
    let permit = match request.permit(&format!("Sysdig rule {id}"), tenant) {
        Ok(permit) => permit,
        Err(left) => return Ok(left),
    };
    Ok(
        match retire(client, permit, name, request.is_tuning(), Read::Found).await? {
            Held::Alone => Retired::Deleted,
            Held::Gone => Retired::Gone,
        },
    )
}

/// Whether a read of the rule to retire answered it just before its retire
/// (sysdig-1.25, Retire one rule step 1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Read {
    /// No read: a pending replacement's old rule.
    None,
    /// A read answered the rule: a lookup that does not list it disagrees,
    /// and proves nothing.
    Found,
}

/// What step 1 of Retire one rule finds of the rule to retire.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Held {
    /// The rule is listed under its name, and no other rule but tunings is:
    /// it may leave its policies.
    Alone,
    /// The lookup of its name does not list it, and no read found it: it is
    /// retired already, so no policy is left and no `DELETE` is sent.
    Gone,
}

/// Step 1 of Retire one rule (sysdig-1.25, Delete and prune), before rule
/// *rule_id* leaves the policies that hold its *name*: [`Held::Gone`] when
/// the rule-name lookup lists no rule of the id and no read found it (*read*
/// [`Read::None`]), else [`Held::Alone`] when
/// it lists no other rule of that name but tunings (`details.append`
/// `true`). Policies hold rules by name, and that Sysdig refuses a second
/// rule of one name is not verified, so leaving them would take that rule's
/// detection out of them. A rule listed without a `name` counts as holding
/// it, since the lookup was by that name. The lookup is sent for every
/// retire, never read from or kept in the [`PolicyIndex`]: the index
/// outlives a run (the SDK keeps one across deploys), and a rule of the name
/// made in Sysdig since a kept answer would be missed.
///
/// # Errors
///
/// [`RULE_LOOKUP_FAILED`] for a lookup that fails, or is not a list of rules
/// each with an `id` and, where it has one, a `name` string, or does not list
/// a rule its read found;
/// [`RULE_NAME_TAKEN`] naming the ids of another rule of the name, Sysdig's
/// own included: the rule's failure, the rule neither taken out of its
/// policies nor deleted. A refused token or an unreachable tenant is the
/// tenant's.
async fn name_held_alone(
    client: &Client<'_>,
    rule_id: &str,
    name: &str,
    read: Read,
) -> Result<Held, Failure> {
    let lookup_failed = |status: Option<u16>, why: &str| -> Failure {
        ApiError {
            code: RULE_LOOKUP_FAILED,
            status,
            message: format!(
                "look up rule name '{name}' before rule {rule_id} leaves its policies: {why}; \
                 rule {rule_id} was not taken out of its policies or deleted"
            ),
        }
        .into()
    };
    let looked_up = match client.rules_named(name).await {
        Ok(answer) => answer,
        Err(Failure::Rule(error)) => return Err(lookup_failed(error.status, &error.message)),
        Err(tenant) => return Err(tenant),
    };
    let unreadable = || {
        lookup_failed(
            None,
            "the response is not a list of rules, each with its id (and a name that is text)",
        )
    };
    let rules = preflight::named_rules(&looked_up).ok_or_else(unreadable)?;
    if !rules.iter().any(|(id, ..)| id == rule_id) {
        return match read {
            Read::None => Ok(Held::Gone),
            Read::Found => Err(lookup_failed(
                None,
                &format!("its read found rule {rule_id}, but the lookup does not list it"),
            )),
        };
    }
    let others: Vec<String> = rules
        .into_iter()
        .filter(|(id, listed_name, listed)| {
            id != rule_id
                && listed_name.is_none_or(|listed| listed == name)
                && !preflight::appends(listed)
        })
        .map(|(id, ..)| id)
        .collect();
    if others.is_empty() {
        return Ok(Held::Alone);
    }
    Err(ApiError {
        code: RULE_NAME_TAKEN,
        status: None,
        message: format!(
            "rule {rule_id} shares the name '{name}' with rule(s) {}, which the policies that \
             hold the name hold too: rule {rule_id} was not taken out of its policies or \
             deleted, so as not to take them out. Delete or rename the other custom rule in \
             Sysdig; when it is Sysdig's own, take the name out of those policies, delete rule \
             {rule_id} in Sysdig, then add the name back to them for Sysdig's rule",
            others.join(", ")
        ),
    }
    .into())
}

/// The tunings *request*'s rule may take back, by id and name: those it lists
/// ([`DeployRequest::tunings_listed`]), and the one its pending replacement
/// retires, which is its own too. That one is taken again when the rule that
/// replaced it is gone, as a rule is by its marker.
fn tunings_listed(request: &DeployRequest) -> Vec<(String, String)> {
    let replaced = (request.recorded.as_ref())
        .and_then(|recorded| recorded.replaces.as_ref())
        .filter(|old| old.tuning)
        .map(|old| (old.id.clone(), old.name.clone()));
    (request.tunings_listed.iter().cloned())
        .chain(replaced)
        .collect()
}

/// The rule's UUID, its marker: the request's own for a lookup, else the one
/// it names ([`DeployRequest::uuid`]).
fn marker_uuid(request: &DeployRequest) -> &str {
    if request.adopt {
        &request.rule_id
    } else {
        request.uuid.as_deref().unwrap_or(&request.rule_id)
    }
}

/// One rule's request to one tenant, which [`adopt::deploy`] applies to the
/// targets it decides.
struct Sender<'a, 'r> {
    cx: TenantContext<'a>,
    request: &'r DeployRequest,
    client: Client<'a>,
    index: &'a PolicyIndex,
    /// The rule's name on Sysdig (a tuning's `append_to_rule`).
    name: String,
    tuning: bool,
    policies: Vec<String>,
    by_type: Option<ByType>,
    /// The policy type the rule's source joins.
    kind: &'static str,
    refusal: Option<&'r DeployFailure>,
    tenant: &'r str,
    /// Whether the rule the request was sent to is not on the tenant: the
    /// create that follows it creates the rule again.
    lost: std::sync::atomic::AtomicBool,
}

impl Sender<'_, '_> {
    /// The request applied to *target*: [`Sent::Gone`](adopt::Sent::Gone)
    /// when a rule it was sent to by id is not on the tenant and nothing was
    /// written.
    async fn apply(&self, target: adopt::Target) -> Result<adopt::Sent, DeployError> {
        use std::sync::atomic::Ordering;
        let request = self.request;
        let sent_to_recorded =
            !request.adopt && target.id().is_some_and(|id| id == request.rule_id);
        // A rule found is of the kind it was looked up as (a marker, or a
        // tuning the record lists), whatever a stale binding says of the rule
        // it replaces in state. A tuning needs a binding to say so: a rule
        // with none is not held as one.
        let recorded = match &target {
            adopt::Target::Existing(_) | adopt::Target::Delete(_) if !sent_to_recorded => request
                .recorded
                .clone()
                .or_else(|| self.tuning.then(|| Recorded::new(&*self.name, Vec::new())))
                .map(|mut recorded| {
                    // Which rule is production's is not known any more once
                    // one is found by its marker ([`leave_pending`]).
                    if !self.tuning && self.client.unwritten() {
                        recorded.replaces = None;
                    }
                    recorded.with_tuning(self.tuning)
                }),
            _ => request.recorded.clone(),
        };
        let (action, rule_id, operation, stance) = match target {
            adopt::Target::Create => {
                let again = self.lost.load(Ordering::SeqCst);
                (
                    Action::Create,
                    request.rule_id.clone(),
                    Operation::Create,
                    if again {
                        Stance::Again(request.rule_id.clone())
                    } else {
                        Stance::Plain
                    },
                )
            }
            adopt::Target::Delete(permit) => {
                let id = permit.id().to_owned();
                (Action::Delete(permit), id, Operation::Delete, Stance::Plain)
            }
            adopt::Target::Existing(id) => {
                // A create sent to a rule found updates it.
                let operation = match request.operation {
                    Operation::Create => Operation::Update,
                    other => other,
                };
                let stance = if self.client.elsewhere.is_some() {
                    Stance::Probe
                } else {
                    Stance::Plain
                };
                (Action::Update(id.clone()), id, operation, stance)
            }
        };
        let rule = RuleDeploy {
            action,
            body: request.body.clone(),
            name: self.name.clone(),
            tuning: self.tuning,
            disable: request.operation == Operation::Disable,
            policies: self.policies.clone(),
            by_type: self.by_type.clone(),
            recorded,
            recreate_refusal: self.refusal.map(|refusal| refusal.message.clone()),
        };
        let mut outcome = self
            .client
            .deploy_as(&rule, &stance)
            .await
            .map_err(tenant_failure)?;
        if outcome.lost {
            if sent_to_recorded && request.operation == Operation::Update {
                self.lost.store(true, Ordering::SeqCst);
            }
            // Under a DISABLEMENT, one found nowhere else is the seam's
            // `external_id_missing`, its id forgotten.
            let gone = DeployOutcome::with_id_change(
                if operation == Operation::Disable {
                    IdChange::Forget
                } else {
                    IdChange::Keep
                },
                &rule_id,
                operation,
            );
            return Ok(adopt::Sent::Gone(gone));
        }
        // Sent as a create, or to a copy, in place of the recorded rule: that
        // rule is gone (row 3b).
        if !sent_to_recorded && !request.adopt && request.operation != Operation::Create {
            outcome.ended.gone.push(request.rule_id.clone());
        }
        // A delete that finds its rule gone is done (sysdig-1.1, Lifecycle: a
        // `DELETE` that answers `404` succeeds and removes the binding): its
        // read and the lookup by name that confirmed it already looked.
        self.reported(outcome, &rule_id, operation)
            .map(adopt::Sent::Done)
    }

    /// What a deploy to the rule *rule_id* (the id it was sent to, or the
    /// rule's uuid for a create) came to: its outcome, or its failure with
    /// what it did before.
    fn reported(
        &self,
        outcome: RuleOutcome,
        rule_id: &str,
        operation: Operation,
    ) -> Result<DeployOutcome, DeployError> {
        let request = self.request;
        let (cx, tenant) = (self.cx, self.tenant);
        let recorded = match &outcome.state {
            IdChange::Record(id) => Some(id.clone()),
            IdChange::Keep | IdChange::Forget => None,
        };
        let bound = match &outcome.state {
            IdChange::Record(id) => Some(id.clone()),
            IdChange::Keep => Some(rule_id.to_owned()),
            IdChange::Forget => None,
        };
        let mut done = DeployOutcome::with_id_change(outcome.state.clone(), rule_id, operation)
            .with_warnings({
                let mut warnings: Vec<DeployWarning> = outcome
                    .warnings
                    .iter()
                    .map(|warning| DeployWarning::new(warning.event, warning.detail.clone()))
                    .collect();
                if request.policies.is_none() {
                    warnings.extend(renamed(cx.tenant, self.kind, self.index));
                }
                warnings
            })
            .with_events(events(request, rule_id, &outcome, recorded.as_deref()));
        done.sysdig = bound
            .zip(outcome.binding)
            .map(|(id, recorded)| (SysdigBinding::new(id, recorded), outcome.ended));
        done.sysdig_beside = outcome.beside.map(Box::new);
        // A binding released to the shard is written nowhere: the shard's
        // stays as it is, and its rule is the one deployed (sysdig-1.1 1.28).
        if let Some(back) = outcome.released {
            done.remote_id = Some(back);
            done.released = true;
        }
        let Some(failure) = outcome.failure else {
            return Ok(done);
        };
        let duplicated = failure.code == RULE_DUPLICATED;
        let mut error = match self.refusal {
            Some(refusal) if refusal.message == failure.message => DeployError::rule(
                refusal
                    .clone()
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant),
            ),
            _ => rule_failure(partial_failure(failure, &outcome.landed), tenant),
        };
        if duplicated {
            let ids = outcome.marked.join(",");
            error.failure = error.failure.with_field("ids", ids);
        }
        let mut partial = done;
        partial.remote_id = recorded;
        Err(error.with_partial(partial))
    }
}

/// The events of a deploy of *request* that ended in *outcome*, *recorded*
/// the id it created: [`RULE_CREATED`], [`RULE_UNCHANGED`] for an update that
/// held the rule as requested, [`RULE_GONE`](crate::connector::RULE_GONE)
/// for a delete that found it gone (#3849).
fn events(
    request: &DeployRequest,
    rule_id: &str,
    outcome: &RuleOutcome,
    recorded: Option<&str>,
) -> Vec<DeployEvent> {
    let adopted = match outcome.marked.as_slice() {
        [id] => Some(id.as_str()),
        _ => None,
    };
    adopted
        .map(|id| DeployEvent::new(RULE_ADOPTED).with_field("rule_id", id))
        .into_iter()
        .chain(
            recorded
                .filter(|_| adopted.is_none())
                .filter(|id| outcome.landed.contains(&created_write(id)))
                .map(|id| DeployEvent::new(RULE_CREATED).with_field("rule_id", id)),
        )
        .chain(held_as_requested(request, outcome).then(|| DeployEvent::new(RULE_UNCHANGED)))
        .chain(outcome.kept.then(|| DeployEvent::new(RULE_KEPT)))
        .chain(
            outcome.gone.then(|| {
                DeployEvent::new(crate::connector::RULE_GONE).with_field("rule_id", rule_id)
            }),
        )
        .collect()
}

/// Whether an update wrote nothing and left its binding as recorded (#3548):
/// no rule `PUT`, no policy edit, and the rule's binding (its name, its
/// policies) as deployment state holds it, so the tenant already held the
/// rule as requested ([`RULE_UNCHANGED`]). A rule created, replaced, disabled
/// or failed is never unchanged.
fn held_as_requested(request: &DeployRequest, outcome: &RuleOutcome) -> bool {
    request.operation == Operation::Update
        && outcome.failure.is_none()
        && outcome.landed.is_empty()
        && outcome.state == IdChange::Keep
        && !(outcome.warnings.iter()).any(|warning| warning.event == RULE_SHARED)
        && request.recorded.is_some()
        && outcome.binding == request.recorded
}

/// The target of a *request* that names no marker: its id as it is, or a
/// create. The outcome that keeps the rule when its delete has no permit.
// unproved(pending #5277)
fn addressed(
    request: &DeployRequest,
    tenant: &str,
) -> Result<adopt::Target, Box<Result<DeployOutcome, DeployError>>> {
    if request.operation == Operation::Create {
        return Ok(adopt::Target::Create);
    }
    let id = request.rule_id.as_str();
    adopt::Target::addressed(&ADOPTION, (tenant, request), id, Identity::Recorded)
}

/// The policies a request names, else the tenant's listed ones to resolve by
/// type ([`RuleDeploy::by_type`]); none for a rule with no name.
fn requested_policies(
    tenant: &crate::Tenant,
    request: &DeployRequest,
    kind: &str,
    name: &str,
) -> (Vec<String>, Option<ByType>) {
    // No name to find in a policy: the rule is in none of them.
    if name.is_empty() {
        return (Vec::new(), None);
    }
    match request.policies.clone() {
        Some(policies) => (policies, None),
        None => (
            Vec::new(),
            Some(ByType {
                listed: listed_ids(tenant).to_vec(),
                kind: kind.to_owned(),
            }),
        ),
    }
}

/// The event a created rule's id is logged with.
pub const RULE_CREATED: &str = "sysdig_rule_created";

/// The event of a rule to disable that row 3c kept, nothing written for it
/// (deployment-state, Deploy decisions): `opentide deploy` reports its row
/// as kept, not disabled.
pub use crate::connector::RULE_KEPT;

/// The code of a rule Sysdig refused, or answered without what it needs.
pub const REQUEST_FAILED: &str = crate::tenant_codes::SYSDIG.request_failed;

/// The code of a policy given as text that is not a Sysdig policy id's
/// canonical form (sysdig-1.1): `0`, `-1`, `007`, a name and the like.
pub const POLICY_ID: &str = "sysdig_policy_id";

/// The code of a request still refused for the tenant's rate limit after
/// [`MAX_RATE_LIMITED`] resends.
pub const RATE_LIMITED: &str = "sysdig_rate_limited";

/// The code of a policy join or leave that did not hold: the policy changed
/// between its read and its write, and once more on the retry.
pub const POLICY_WRITE_CONFLICT: &str = "sysdig_policy_write_conflict";

/// The code of a rule update the tenant did not apply: answered `200`
/// without a higher `version` or without the body sent, or `409`.
pub const RULE_WRITE_DROPPED: &str = "sysdig_rule_write_dropped";

/// The code of a delete Sysdig refused because a policy still holds the
/// rule (`400`, `still being used by policies`): a policy joined it after
/// the policies were read (sysdig-1.1, Delete and prune).
pub const RULE_IN_USE: &str = "sysdig_rule_in_use";

/// The warning naming the policies that hold a rule and that deployment
/// state does not record: deploy leaves them alone (sysdig-1.1, Reconcile).
pub const POLICY_UNRECORDED: &str = "sysdig_policy_unrecorded";

/// A rule to run that names no runtime policy, the block's or the tenant's
/// (sysdig-1.1, Policy resolution): refused before any write.
pub const POLICY_REQUIRED: &str = "sysdig_policy_required";

/// The warning of a rename that kept the rule deployment state binds (row 3c,
/// [`DeployRequest::keep_bound`]).
const SHARD_KEPT: &str = "deployment_state_shard_kept";

/// The warning of a recorded rule the tenant lost, created again.
pub const RULE_RECREATED: &str = "sysdig_rule_recreated";

/// The warning of a rule of this change another open change also holds: left
/// to it when the block is back under the shard rule's name, and not replaced
/// when the block is renamed again (sysdig-1.1 1.28 and 1.29).
pub use crate::connector::RULE_SHARED;

/// The event of a rule with no binding that deploy found on the tenant by its
/// name and marker tag and adopted instead of creating (raised by
/// [`adopt::deploy`], logged at `WARNING` without raising the run's warnings).
pub const RULE_ADOPTED: &str = "sysdig_rule_adopted";

/// The code of a rule that adoption found several candidates for on the
/// tenant: it fails, every id named, nothing written.
pub const RULE_DUPLICATED: &str = "sysdig_rule_duplicated";

/// The code of a rule-name lookup that failed (an HTTP error, or an answer
/// that is not a list of objects each with an `id`): the rule fails with
/// nothing written, never a create.
pub const RULE_LOOKUP_FAILED: &str = "sysdig_rule_lookup_failed";

/// What adoption by marker raises on Sysdig ([`adopt`]).
pub const ADOPTION: adopt::Codes = adopt::Codes {
    product: "Sysdig",
    adopted: RULE_ADOPTED,
    duplicated: RULE_DUPLICATED,
    lookup_failed: RULE_LOOKUP_FAILED,
};

/// The code of a create that got no answer, or a `5xx`: Sysdig may have
/// created the rule, so it is not sent again.
pub const CREATE_UNCONFIRMED: &str = "sysdig_create_unconfirmed";

/// The code of a rule Sysdig's server-side validation refused (`400` on a
/// create or an update), with Sysdig's message.
pub const RULE_INVALID: &str = "sysdig_rule_invalid";

/// The code of a custom rule of a source only Sysdig writes, which Sysdig
/// refused (`400 ... can not be created in or modified by individual
/// updates`).
pub const SOURCE_MANAGED_ONLY: &str = "sysdig_source_managed_only";

/// The code of a rule some of whose writes landed and some did not; its
/// `cause` field is the code of the write that failed.
pub const DEPLOY_PARTIAL: &str = "sysdig_deploy_partial";

/// The code of a tenant that refused the API token (`401`, `403`): the
/// tenant stops.
pub const TENANT_UNAUTHORIZED: &str = crate::tenant_codes::SYSDIG.unauthorized;

/// The code of a tenant that could not be reached (DNS, TLS, a timeout):
/// the tenant stops.
pub const TENANT_UNREACHABLE: &str = crate::tenant_codes::SYSDIG.unreachable;

/// A tenant's failure from [`deploy_rule`]: refused credentials
/// ([`TENANT_UNAUTHORIZED`]), an unreachable tenant ([`TENANT_UNREACHABLE`]),
/// or the connector error's own code. Each of its rules would fail the same
/// way.
fn tenant_failure(error: ConnectorError) -> DeployError {
    let code = tenant_code(&error);
    let mut failed = DeployError::from(error);
    failed.scope = DeployScope::Tenant;
    if let Some(code) = code {
        failed.failure.code = code;
    }
    failed
}

/// `error`, failing the tenant: each of its rules would fail the same way.
fn tenant_scoped(mut error: DeployError) -> DeployError {
    error.scope = DeployScope::Tenant;
    error
}

/// A rule's failure, under its code ([`REQUEST_FAILED`] and the others), with
/// the status Sysdig answered.
fn rule_failure((error, cause): (ApiError, Option<&'static str>), tenant: &str) -> DeployError {
    let mut failure = DeployFailure::new(error.code, error.message)
        .with_field("platform", PLATFORM)
        .with_field("tenant", tenant);
    if let Some(cause) = cause {
        failure = failure.with_field("cause", cause);
    }
    if let Some(status) = error.status {
        failure = failure.with_status(status);
    }
    DeployError::rule(failure)
}

/// The Sysdig code of a tenant's failure: [`TENANT_UNAUTHORIZED`] for a
/// refused token, [`TENANT_UNREACHABLE`] for a tenant that could not be
/// reached; `None` keeps the connector error's own.
fn tenant_code(error: &ConnectorError) -> Option<&'static str> {
    match error {
        ConnectorError::Refused { .. } | ConnectorError::Authentication { .. } => {
            Some(TENANT_UNAUTHORIZED)
        }
        ConnectorError::Unreachable { .. } | ConnectorError::Timeout { .. } => {
            Some(TENANT_UNREACHABLE)
        }
        ConnectorError::Cancelled => Some(INTERRUPTED),
        _ => None,
    }
}

/// The code of a run stopped by Ctrl-C, as the connector errors name it.
const INTERRUPTED: &str = "interrupted";

/// *failure* as a partial deploy ([`DEPLOY_PARTIAL`]) when some of the rule's
/// writes *landed* before it (sysdig-1.1, Diagnostics): the message lists
/// what landed and what did not, and the failure's own code is its `cause`.
/// With nothing landed, the failure as it is.
fn partial_failure(failure: ApiError, landed: &[String]) -> (ApiError, Option<&'static str>) {
    if landed.is_empty() {
        return (failure, None);
    }
    let cause = failure.code;
    (
        ApiError {
            code: DEPLOY_PARTIAL,
            status: failure.status,
            message: format!(
                "applied: {}; not applied ({cause}): {}; the next deploy finishes it",
                landed.join(", "),
                failure.message
            ),
        },
        Some(cause),
    )
}

/// The tenant setup's listed policy ids, as decimal text, in file order
/// ([`crate::Tenant::from_setup`] keeps `[[tenants.setup.policies]]` as one
/// list of id texts and one table of `name` labels).
fn listed_ids(tenant: &crate::Tenant) -> &[String] {
    tenant.list("policies")
}

/// The tenant's listed policies a rule of policy type `kind` joins
/// (sysdig-1.1, Policy resolution): each id of `listed` whose policy on the
/// tenant, in the run's one `listing`, has that type; in the setup's order.
/// A policy the tenant does not list (or lists without a type) is of no
/// type, and is joined by no rule: `doctor --live` reports it
/// (`sysdig_policy_missing`).
fn joined_ids(listed: &[String], listing: &[Object], kind: &str) -> Vec<String> {
    listed
        .iter()
        .filter(|id| {
            listing
                .iter()
                .rev()
                .find(|held| held.get("id").map(Json::to_text).as_deref() == Some(id.as_str()))
                .and_then(|held| held.get("type"))
                .and_then(Json::as_str)
                == Some(kind)
        })
        .cloned()
        .collect()
}

/// [`joined_ids`] of the tenant setup's listed policies.
fn joined(tenant: &crate::Tenant, listing: &[Object], kind: &str) -> Vec<String> {
    joined_ids(listed_ids(tenant), listing, kind)
}

/// Every policy of the tenant setup's `[[tenants.setup.policies]]`, as
/// `opentide doctor --live` audits them ([`audit`]): each id with its
/// `name` label. An id the configuration check would refuse is
/// `sysdig_policy_id`.
fn setup_policies(tenant: &crate::Tenant) -> Result<Vec<SetupPolicy>, ApiError> {
    let labels = tenant.table("policies");
    let mut entries = Vec::new();
    for id in listed_ids(tenant) {
        let policy = PolicyRef::Id(policy_ref(id)?);
        let label = labels
            .iter()
            .find(|(labelled, _)| labelled == id)
            .map(|(_, label)| label.clone());
        entries.push(SetupPolicy { policy, label });
    }
    Ok(entries)
}

/// `sysdig_policy_required` for each event source of `sources` that joins
/// the tenant's policies by type, when none of the setup's `entries` has the
/// type it joins in the tenant's `listed` policies (`doctor --live`).
fn required(
    listed: &[Object],
    entries: &[SetupPolicy],
    sources: &[String],
) -> Vec<crate::connector::SetupFinding> {
    let types: BTreeSet<&str> = entries
        .iter()
        .filter_map(|entry| preflight::find(listed, &entry.policy))
        .map(|policy| {
            policy
                .get("type")
                .and_then(Json::as_str)
                .unwrap_or_default()
        })
        .collect();
    sources
        .iter()
        .filter_map(|source| {
            let kind = opentide_core::sysdig::policy_type(source)?;
            (!types.contains(kind)).then(|| crate::connector::SetupFinding {
                code: POLICY_REQUIRED,
                error: true,
                message: format!(
                    "a rule of source '{source}' joins no policy: the tenant setup lists no \
                     policy of type '{kind}' that the tenant has"
                ),
            })
        })
        .collect()
}

/// The policy type a rule joins: its `details.source`'s
/// ([`opentide_core::sysdig::policy_type`]), `falco` for a body that names
/// none (`syscall`).
fn policy_type_of(rule: Option<&Json>) -> &'static str {
    let source = rule
        .and_then(|rule| rule.get("details"))
        .and_then(|details| details.get("source"))
        .and_then(Json::as_str)
        .unwrap_or(opentide_core::sysdig::DEFAULT_SOURCE);
    opentide_core::sysdig::policy_type(source).unwrap_or("falco")
}

/// `sysdig_policy_renamed`, for each policy of the tenant setup a rule of
/// policy type `kind` joins whose `name` label differs from the tenant's name
/// for it, read from the run's listing when the run made one (never a
/// request of its own), once a tenant run: deploy addresses the policy by id,
/// and carries on. A `description` is never compared.
fn renamed(tenant: &crate::Tenant, kind: &str, index: &PolicyIndex) -> Vec<DeployWarning> {
    let Some(listed) = index.held() else {
        return Vec::new();
    };
    let joins = joined(tenant, &listed, kind);
    tenant
        .table("policies")
        .iter()
        .filter(|(id, _)| joins.contains(id))
        .filter_map(|(id, label)| {
            let held = listed
                .iter()
                .find(|policy| policy.get("id").map(Json::to_text).as_deref() == Some(id))?;
            let name = held.get("name").map(Json::to_text).unwrap_or_default();
            let first = policy_renamed(&name, label)
                && index
                    .renamed
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .insert(id.clone());
            first.then(|| {
                DeployWarning::new(
                    POLICY_RENAMED,
                    format!(
                        "policy {id} is named '{name}' on tenant {}, not '{label}' as the tenant \
                         setup labels it; it is still addressed by its id",
                        tenant.label.tenant
                    ),
                )
            })
        })
        .collect()
}

/// Whether the tenant's name for a policy is not the `name` label of its
/// tenant setup (`sysdig_policy_renamed`): the check the deploy warns by and
/// `opentide drift` calls for `sysdig_policy_name`.
#[must_use]
pub fn policy_renamed(held: &str, label: &str) -> bool {
    held != label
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

/// What `opentide drift` makes of a rule's read-back. The verdict is
/// `changed`, the check the deploy skips an unchanged `PUT` by; this profile
/// only prints the values of the fields it names ([`differences`]), so that
/// the differences can never disagree with the verdict. A Falco rule holds no
/// secret and Sysdig writes no member the check reads, so nothing is ignored,
/// defaulted, redacted or compared as a set here.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &[],
    report_added: false,
    default: crate::drift::no_default,
    omitted: crate::drift::no_default,
    required: &[],
    null_is_absent: true,
    empties_equal: false,
    false_is_empty: true,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &[],
    trim_end: true,
    final_newlines: &[],
    kept: &[],
    secrets: &[],
};

/// The value at the dotted *field* of *value*.
fn value_at<'a>(value: &'a Json, field: &str) -> Option<&'a Json> {
    field
        .split('.')
        .try_fold(value, |value, key| value.get(key))
        .filter(|value| !value.is_null())
}

/// The fields of *held* that `changed` names against *sent*, each as a
/// [`Difference`](crate::drift::Difference): the walk of the deploy's own
/// check, so these are non-empty exactly when it rejects the rule.
#[must_use]
pub fn differences(sent: &Json, held: &Json) -> Vec<crate::drift::Difference> {
    use crate::drift::path::Segment;
    use crate::drift::{Difference, Kind, path, shown};
    changed(sent, held)
        .into_iter()
        .map(|field| {
            let at: Vec<Segment> = field
                .split('.')
                .map(|key| Segment::Key(key.to_owned()))
                .collect();
            let (expected, observed) = (value_at(sent, field), value_at(held, field));
            let kind = match (expected, observed) {
                (Some(_), None) => Kind::Missing,
                (None, Some(_)) => Kind::Added,
                _ => Kind::Changed,
            };
            Difference {
                path: path::join(&at),
                kind,
                expected: expected.map(|value| shown(&DRIFT, &at, value)),
                observed: observed.map(|value| shown(&DRIFT, &at, value)),
            }
        })
        .collect()
}

/// Whether *body*, the compiled rule, is a tuning (`details.append`): its
/// disable deletes it (sysdig-1.1, Disable), so it is expected absent.
fn is_tuning(body: &Json) -> bool {
    body.get("details")
        .and_then(|details| details.get("append"))
        .and_then(Json::as_bool)
        == Some(true)
}

/// The verdict on the rule the tenant answered (`held`, `None` when it has
/// none), against *request*'s compiled body: the deploy's own unchanged check
/// (`changed`) decides, and a rule to disable must also be held by none of
/// the policies deployment state records for it (*holding*: those that do),
/// since a disable leaves them all (sysdig-1.1, Reconcile). A tuning's
/// disable deletes it, so it is expected absent; any other rule that is gone
/// is in sync when disabled, as the disable creates nothing for a rule it
/// does not find.
#[must_use]
pub fn audit_held(
    request: &crate::connector::AuditRequest,
    held: Option<&Json>,
    holding: &[i64],
) -> crate::connector::Audit {
    use crate::connector::{Audit, Expect};
    let body = held.map_or_else(
        || request.body.clone(),
        |held| crate::drift::resolve_placeholders(&request.body, held),
    );
    let tuning = is_tuning(&body);
    let expect = if request.disabled && tuning {
        Expect::Absent
    } else {
        request.expect
    };
    let holding: &[i64] = if request.disabled && !tuning {
        holding
    } else {
        &[]
    };
    // A disable creates nothing for a rule it does not find (`recreate`): a
    // rule to disable that is gone is as the deploy would leave it.
    if request.disabled && held.is_none() {
        return Audit {
            found: None,
            state: crate::connector::AuditState::InSync,
            differences: Vec::new(),
            held: None,
        };
    }
    Audit::of(
        expect,
        held,
        |held| !unchanged(&body, held) || !holding.is_empty(),
        |held| {
            let mut found = differences(&body, held);
            if !holding.is_empty() {
                found.push(crate::drift::Difference {
                    path: "policies".to_owned(),
                    kind: crate::drift::Kind::Added,
                    expected: None,
                    observed: Some(Json::Array(
                        holding.iter().map(|id| Json::Int(*id)).collect(),
                    )),
                });
            }
            found
        },
    )
}

/// Whether *text* names the id *id*: it holds it as a whole number, not as
/// part of a longer one.
fn names_id(text: &str, id: &str) -> bool {
    let bytes = text.as_bytes();
    text.match_indices(id).any(|(at, _)| {
        let before = at.checked_sub(1).and_then(|at| bytes.get(at));
        let after = bytes.get(at + id.len());
        !before.is_some_and(u8::is_ascii_digit) && !after.is_some_and(u8::is_ascii_digit)
    })
}

/// What a failed call is, by its class and status alone.
fn audit_error(failure: Failure) -> crate::connector::AuditError {
    use crate::connector::{AuditError, AuditFailure};
    match failure {
        Failure::Tenant(error) => AuditError::of(&error),
        Failure::Rule(error) => error.status.map_or(
            AuditError::new(AuditFailure::Unreadable),
            AuditError::answered,
        ),
    }
}

impl Client<'_> {
    /// The rule *rule_id* for a read-back: `Ok(None)` when Sysdig answers
    /// `404` and the answer names the id (a `404` that does not is the
    /// route's, [`AuditFailure::Route`]); a refusal (`401`, `403`), any other
    /// status and a body that is no rule object are failures of the read.
    async fn read_rule(&self, rule_id: &str) -> Result<Option<Json>, crate::connector::AuditError> {
        use crate::connector::AuditError;
        let path = self.rule_path(rule_id).map_err(AuditError::from)?;
        self.read_object(&path, rule_id, &format!("read rule {rule_id}"))
            .await
    }

    /// The object at *path*, whose id is *id*, for a read-back: `Ok(None)`
    /// when Sysdig answers `404` and the answer names the id (a `404` that
    /// does not is the route's, [`AuditFailure::Route`]); a refusal (`401`,
    /// `403`), any other status and a body that is no object are failures of
    /// the read.
    async fn read_object(
        &self,
        path: &str,
        id: &str,
        action: &str,
    ) -> Result<Option<Json>, crate::connector::AuditError> {
        use crate::connector::{AuditError, AuditFailure};
        let answer = self
            .send(&crate::transport::Method::GET, path, None, action)
            .await
            .map_err(audit_error)?;
        match answer.status {
            200..=299 => match answer.json() {
                Some(object @ Json::Object(_)) => Ok(Some(object)),
                _ => Err(AuditError::with_status(
                    AuditFailure::Unreadable,
                    answer.status,
                )),
            },
            404 if names_id(&api_error(&answer), id) => Ok(None),
            404 => Err(AuditError::with_status(AuditFailure::Route, 404)),
            other => Err(AuditError::answered(other)),
        }
    }

    /// Which of the *recorded* policies the tenant's one listing shows
    /// holding the rule *name*. A policy the listing lacks was deleted and
    /// holds nothing; one listed without `ruleNames` cannot be read.
    async fn holding(
        &self,
        recorded: &[i64],
        name: &str,
    ) -> Result<Vec<i64>, crate::connector::AuditError> {
        use crate::connector::{AuditError, AuditFailure};
        if recorded.is_empty() {
            return Ok(Vec::new());
        }
        let listed = self.listed_policies().await.map_err(audit_error)?;
        held_by_recorded(&listed, recorded, name)
            .ok_or_else(|| AuditError::new(AuditFailure::Unreadable))
    }
}

/// Which of the *recorded* policies *listed* holds the rule *name*. A policy
/// the listing lacks was deleted and holds nothing; `None` when one is listed
/// without `ruleNames`, which cannot be read.
#[must_use]
pub fn held_by_recorded(listed: &[Object], recorded: &[i64], name: &str) -> Option<Vec<i64>> {
    let mut holding = Vec::new();
    for id in recorded {
        let Some(policy) = listed
            .iter()
            .find(|policy| policy.get("id").and_then(Json::as_i64) == Some(*id))
        else {
            continue;
        };
        let Some(Json::Array(names)) = policy.get("ruleNames") else {
            return None;
        };
        if names.iter().any(|held| held.as_str() == Some(name)) {
            holding.push(*id);
        }
    }
    Some(holding)
}

impl crate::connector::Auditor for Sysdig {
    /// Forgets the policy listings an earlier run read, so a second run
    /// never answers with the first one's.
    fn begin_run(&self) {
        self.audited
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
    }

    /// A read-back without deployment state's record of the rule
    /// (`audit_recorded` with none).
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        self.audit_recorded(cx, request, None)
    }

    /// `GET /api/secure/rules/{id}`, the read a deploy makes before it
    /// updates, and the verdict of the deploy's own check (`changed`).
    /// A rule to disable is also read against the tenant's one policy listing
    /// (`GET /api/v2/policies`): it must be held by none of the policies
    /// *recorded* for it. Without a record a rule to disable cannot be judged
    /// and is unreadable, never in sync. Nothing is written.
    fn audit_recorded<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
        recorded: Option<&'a Recorded>,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        use crate::connector::{AuditError, AuditFailure};
        Box::pin(async move {
            resolve(cx).map_err(AuditError::from)?;
            let index = self.audit_index(&cx.tenant.label.tenant);
            let client = Client::new(cx, &index)
                .with_clock(Arc::clone(&self.clock))
                .auditing();
            let held = client.read_rule(&request.rule_id).await?;
            let tuning = is_tuning(&request.body);
            let holding = match (&held, request.disabled && !tuning) {
                (Some(held), true) => {
                    let Some(recorded) = recorded else {
                        return Err(AuditError::new(AuditFailure::Unreadable));
                    };
                    let Some(name) = held.get("name").and_then(Json::as_str) else {
                        return Err(AuditError::new(AuditFailure::Unreadable));
                    };
                    client.holding(&recorded.policies, name).await?
                }
                _ => Vec::new(),
            };
            Ok(audit_held(request, held.as_ref(), &holding))
        })
    }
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

    fn auditor(&self) -> Option<&dyn crate::connector::Auditor> {
        Some(self)
    }

    fn kind_auditor(&self) -> Option<&dyn crate::connector::KindAuditor> {
        Some(self)
    }

    /// A rule with no recorded id is looked up by its `opentide_uuid:<uuid>`
    /// tag, listed by its name, before a create (sysdig-1.1, Pull-request
    /// staging).
    fn adopts_by_marker(&self) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `doctor --live` audits `[[tenants.setup.policies]]` by id, each id
    /// with its own `name` label (none when the setup gives none).
    #[test]
    fn the_setup_policies_are_read_with_their_labels() {
        let setup: Object = toml::from_str(
            "url = \"https://s\"\npolicies = [{ id = 9, description = \"d\" }, { id = 7, name = \
             \"runtime\" }, { id = 8, name = \"second\" }]\n",
        )
        .unwrap();
        let tenant = crate::Tenant::from_setup(
            "sysdig",
            "lab",
            &setup,
            &crate::Environment::from_pairs([("UNUSED", "")]),
            crate::credentials::Mode::Counting,
            &HttpSettings::default(),
        )
        .unwrap();
        let entry = |id: i64, label: Option<&str>| SetupPolicy {
            policy: PolicyRef::Id(id),
            label: label.map(str::to_owned),
        };
        assert_eq!(
            setup_policies(&tenant).unwrap(),
            [
                entry(9, None),
                entry(7, Some("runtime")),
                entry(8, Some("second")),
            ]
        );
    }

    /// A rule of a policy type joins the listed policies of the setup whose
    /// type on the tenant it is, in the setup's order, and no other: not an
    /// id the tenant does not list.
    #[test]
    fn a_rule_joins_the_listed_policies_of_its_type() {
        let setup: Object = toml::from_str(
            "url = \"https://s\"\npolicies = [{ id = 1 }, { id = 2 }, { id = 3 }, { id = 4 }]\n",
        )
        .unwrap();
        let tenant = crate::Tenant::from_setup(
            "sysdig",
            "lab",
            &setup,
            &crate::Environment::from_pairs([("UNUSED", "")]),
            crate::credentials::Mode::Counting,
            &HttpSettings::default(),
        )
        .unwrap();
        let listing: Vec<Object> = [
            json(r#"{"id": 1, "type": "falco"}"#),
            json(r#"{"id": 2, "type": "awscloudtrail"}"#),
            json(r#"{"id": 3, "type": "falco"}"#),
            json(r#"{"id": 9, "type": "falco"}"#),
        ]
        .into_iter()
        .map(|policy| policy.as_object().cloned().unwrap())
        .collect();
        assert_eq!(joined(&tenant, &listing, "falco"), ["1", "3"]);
        assert_eq!(joined(&tenant, &listing, "awscloudtrail"), ["2"]);
        assert!(joined(&tenant, &listing, "okta").is_empty());
    }

    /// An update is unchanged ([`RULE_UNCHANGED`], #3548) only when it wrote
    /// nothing, failed nothing, kept its id and left the binding deployment
    /// state records as it was: each condition failing alone, the others
    /// holding, makes it a change.
    #[test]
    fn only_an_update_that_wrote_nothing_and_kept_its_binding_is_unchanged() {
        let recorded = Recorded::new("Shell in container", [7]);
        let request = |operation: Operation, recorded: Option<Recorded>| {
            DeployRequest::new("42", operation, Vec::new()).with_recorded(recorded)
        };
        let held = RuleOutcome {
            state: IdChange::Keep,
            binding: Some(recorded.clone()),
            warnings: Vec::new(),
            failure: None,
            replaces: None,
            landed: Vec::new(),
            gone: false,
            marked: Vec::new(),
            kept: false,
            lost: false,
            ended: OffTenant::default(),
            released: None,
            beside: None,
        };
        let update = request(Operation::Update, Some(recorded.clone()));
        assert!(held_as_requested(&update, &held));

        // Not an update, all else held.
        for operation in [Operation::Create, Operation::Disable, Operation::Delete] {
            assert!(
                !held_as_requested(&request(operation, Some(recorded.clone())), &held),
                "{operation:?}"
            );
        }
        // The update failed, wrote nothing.
        let failed = RuleOutcome {
            failure: Some(ApiError {
                code: REQUEST_FAILED,
                status: Some(500),
                message: "refused".to_owned(),
            }),
            ..held.clone()
        };
        assert!(!held_as_requested(&update, &failed));
        // A write landed.
        let wrote = RuleOutcome {
            landed: vec!["joined policy 7 ('Runtime')".to_owned()],
            ..held.clone()
        };
        assert!(!held_as_requested(&update, &wrote));
        // The id changed.
        for state in [IdChange::Record("43".to_owned()), IdChange::Forget] {
            let moved = RuleOutcome {
                state: state.clone(),
                ..held.clone()
            };
            assert!(!held_as_requested(&update, &moved), "{state:?}");
        }
        // Nothing recorded for the rule, and the deploy records nothing.
        let unbound = RuleOutcome {
            binding: None,
            ..held.clone()
        };
        assert!(!held_as_requested(
            &request(Operation::Update, None),
            &unbound
        ));
        // The binding moved: other policies hold the rule.
        let rebound = RuleOutcome {
            binding: Some(Recorded::new("Shell in container", [7, 8])),
            ..held.clone()
        };
        assert!(!held_as_requested(&update, &rebound));
    }

    /// `doctor --live` asks for each event source of the workspace's rules a
    /// listed policy the tenant has of the type it joins.
    #[test]
    fn each_source_needs_a_listed_policy_of_its_type_on_the_tenant() {
        let listing: Vec<Object> = [
            json(r#"{"id": 1, "type": "falco"}"#),
            json(r#"{"id": 2, "type": "okta"}"#),
        ]
        .into_iter()
        .map(|policy| policy.as_object().cloned().unwrap())
        .collect();
        let entry = |id: i64| SetupPolicy {
            policy: PolicyRef::Id(id),
            label: None,
        };
        let sources = |names: &[&str]| -> Vec<String> {
            names.iter().map(|name| (*name).to_owned()).collect()
        };
        let codes = |found: Vec<crate::connector::SetupFinding>| -> Vec<(&'static str, bool)> {
            found.into_iter().map(|f| (f.code, f.error)).collect()
        };
        // A syscall rule joins the falco policy 1; an okta rule the okta one.
        assert!(
            required(
                &listing,
                &[entry(1), entry(2)],
                &sources(&["syscall", "okta"])
            )
            .is_empty()
        );
        // An awscloudtrail rule has none; a tenant listing nothing has none.
        let found = required(
            &listing,
            &[entry(1)],
            &sources(&["syscall", "awscloudtrail"]),
        );
        assert_eq!(codes(found.clone()), [(POLICY_REQUIRED, true)]);
        assert_eq!(
            found[0].message,
            "a rule of source 'awscloudtrail' joins no policy: the tenant setup lists no policy \
             of type 'awscloudtrail' that the tenant has"
        );
        assert_eq!(
            codes(required(&listing, &[], &sources(&["syscall"]))),
            [(POLICY_REQUIRED, true)]
        );
        // A listed id the tenant lacks is of no type; a source Sysdig does not
        // run is the model's finding; no source, nothing to ask.
        assert_eq!(
            codes(required(&listing, &[entry(9)], &sources(&["syscall"]))).len(),
            1
        );
        assert!(required(&listing, &[entry(1)], &sources(&["aws_cloudtrail"])).is_empty());
        assert!(required(&listing, &[], &[]).is_empty());
    }

    fn answer(status: u16, body: &str) -> Answer {
        Answer {
            earlier_copy_may_have_run: false,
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
        assert_eq!(Edit::Join("a").joined(), Some("a"));
        assert_eq!(Edit::Leave("a").joined(), None);
        assert_eq!(Edit::Join("a").describe(), "adding rule 'a'");
        assert_eq!(Edit::Leave("a").describe(), "removing rule 'a'");
    }

    /// A rule `PUT`'s answer: a higher `version`, and what was sent, after
    /// sysdig-1.1's normalisation (what the tenant adds, a dropped empty
    /// `components`, a `syscall` source left out, a priority in upper case).
    #[test]
    fn a_rule_answer_is_checked_for_its_version_and_what_was_sent() {
        let sent = json(
            r#"{"id":42,"version":7,"name":"r","description":"d","tags":["a","b"],
                "details":{"ruleType":"FALCO","append":false,"source":"syscall","output":"o",
                "priority":"notice","condition":{"condition":"c","components":[]},
                "exceptions":[{"name":"e","fields":["proc.name"],"values":[["x"]]}],
                "minimumEngineVersion":null}}"#,
        );
        let taken = json(
            r#"{"id":42,"version":8,"name":"r ","description":"d","tags":["b","a"],
                "origin":"Secure UI","details":{"ruleType":"FALCO","append":false,
                "output":"o\n","priority":"NOTICE","condition":{"condition":"c"},
                "description":"d","exceptions":[{"name":"e","fields":["proc.name"],
                "comps":["="],"values":[["x"]]}]}}"#,
        );
        assert_eq!(dropped(&sent, &taken), None);
        let with = |path: &[&str], value: Option<Json>| {
            let mut answer = taken.clone();
            let mut at = &mut answer;
            for key in &path[..path.len() - 1] {
                let Json::Object(object) = at else { panic!() };
                at = object.get_mut(*key).unwrap();
            }
            let Json::Object(object) = at else { panic!() };
            match value {
                Some(value) => {
                    object.insert(path[path.len() - 1].into(), value);
                }
                None => {
                    object.shift_remove(path[path.len() - 1]);
                }
            }
            answer
        };
        assert_eq!(
            dropped(&sent, &with(&["version"], Some(Json::Int(7)))).as_deref(),
            Some("version 7, not higher than the version 7 sent")
        );
        assert_eq!(
            dropped(&sent, &with(&["version"], None)).as_deref(),
            Some("no version, for the version 7 sent")
        );
        for (path, value, field) in [
            (&["name"][..], Some("old".into()), "name"),
            (&["description"][..], Some("x".into()), "description"),
            (&["tags"][..], Some(json(r#"["a"]"#)), "tags"),
            (
                &["details", "append"][..],
                Some(Json::Bool(true)),
                "details.append",
            ),
            (&["details", "ruleType"][..], None, "details.ruleType"),
            (
                &["details", "source"][..],
                Some("k8s_audit".into()),
                "details.source",
            ),
            (
                &["details", "condition", "condition"][..],
                Some("c2".into()),
                "details.condition.condition",
            ),
            (
                &["details", "output"][..],
                Some("p".into()),
                "details.output",
            ),
            (
                &["details", "priority"][..],
                Some("WARNING".into()),
                "details.priority",
            ),
            (&["details", "exceptions"][..], None, "details.exceptions"),
            (
                &["details", "minimumEngineVersion"][..],
                Some(Json::Int(3)),
                "details.minimumEngineVersion",
            ),
        ] {
            assert_eq!(
                dropped(&sent, &with(path, value)),
                Some(format!("its {field} is not the one sent")),
                "{field}"
            );
        }
        assert_eq!(
            dropped(&sent, &with(&["details", "source"], Some("syscall".into()))),
            None
        );
        let mut both = with(&["description"], Some("x".into()));
        if let Json::Object(object) = &mut both {
            object.insert("tags".into(), json("[]"));
        }
        assert_eq!(
            dropped(&sent, &both).as_deref(),
            Some("its description and tags are not the ones sent")
        );
        // Not compared: what the tenant adds, and what the body leaves out.
        assert_eq!(
            dropped(&json(r#"{"name":"r"}"#), &json(r#"{"name":"r","x":1}"#)),
            None
        );
    }

    /// An empty description sent is the tenant's none; exceptions and the
    /// engine version are compared though the body leaves them out
    /// (specifications#138).
    #[test]
    fn exceptions_and_the_engine_version_are_compared_when_left_out() {
        assert_eq!(dropped(&json(r#"{"description":""}"#), &json("{}")), None);
        // Exceptions and the engine version are compared though the body
        // leaves them out (specifications#138): the tenant must hold none.
        let bare = json(r#"{"details":{"ruleType":"FALCO"}}"#);
        let held = |details: &str| {
            json(&format!(
                r#"{{"details":{{"ruleType":"FALCO",{details}}}}}"#
            ))
        };
        assert_eq!(
            changed(
                &bare,
                &held(r#""exceptions":[{"name":"e","fields":["a"]}]"#)
            ),
            ["details.exceptions"]
        );
        assert_eq!(
            changed(&bare, &held(r#""minimumEngineVersion":17"#)),
            ["details.minimumEngineVersion"]
        );
        assert_eq!(
            changed(
                &bare,
                &held(r#""exceptions":[],"minimumEngineVersion":null"#)
            ),
            Vec::<&str>::new()
        );
    }

    /// The normalisations one at a time: a priority `info` is
    /// `informational`; an exception's absent `comps` is `=` for each of a
    /// list of fields and `in` for one field, its absent `values` none, and
    /// exceptions compare by name in any order; no exceptions is none.
    #[test]
    fn the_normalisation_reads_priorities_and_exceptions_as_falco_does() {
        assert_eq!(
            priority_of(Some(&"INFO".into())),
            Some("informational".to_owned())
        );
        assert_eq!(
            priority_of(Some(&" Notice ".into())),
            Some("notice".to_owned())
        );
        assert_eq!(priority_of(None), None);
        let one = |text: &str| exceptions_of(Some(&json(text)));
        assert_eq!(
            one(r#"[{"name":"e","fields":["a","b"]}]"#),
            one(r#"[{"name":"e","fields":["a","b"],"comps":["=","="],"values":[]}]"#)
        );
        assert_eq!(
            one(r#"[{"name":"e","fields":"a","comps":null,"values":null}]"#),
            one(r#"[{"name":"e","fields":"a","comps":"in","values":[]}]"#)
        );
        assert_ne!(
            one(r#"[{"name":"e","fields":["a"]}]"#),
            one(r#"[{"name":"e","fields":["a"],"comps":["in"]}]"#)
        );
        assert_eq!(
            one(r#"[{"name":"b","fields":["x"]},{"name":"a","fields":["y"]}]"#),
            one(r#"[{"name":"a","fields":["y"]},{"name":"b","fields":["x"]}]"#)
        );
        assert_eq!(exceptions_of(None), Vec::new());
        assert_eq!(one("[]"), Vec::new());
        assert_eq!(one("{}"), Vec::new());
        assert!(same_set(&json(r#"["a","a"]"#), Some(&json(r#"["a"]"#))));
        assert!(!same_set(&json(r#"["a"]"#), Some(&json(r#"["a","b"]"#))));
        assert!(!same_set(&json(r#"["a"]"#), None));
        assert_eq!(source_named(None), "syscall");
        assert_eq!(set(Some(&Json::Null)), None);
        assert_eq!(text(Some(&"a \n".into())), Some("a"));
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
            Json::Object(with_rule_names(&policy, names(&["a", "c"]), None)),
            json(
                r#"{"id":7,"version":2,"ruleNames":["a","c"],
                    "rules":[{"ruleName":"a","enabled":false},{"ruleName":"c","enabled":true}]}"#
            )
        );
        // The rule joined is enabled, whatever entry the policy kept for it.
        assert_eq!(
            Json::Object(with_rule_names(&policy, names(&["a", "b"]), Some("a"))),
            json(
                r#"{"id":7,"version":2,"ruleNames":["a","b"],
                    "rules":[{"ruleName":"a","enabled":true},{"ruleName":"b","enabled":true}]}"#
            )
        );
        let Json::Object(bare) = json(r#"{"id":7,"ruleNames":["a"]}"#) else {
            panic!()
        };
        assert_eq!(
            Json::Object(with_rule_names(&bare, names(&["b"]), Some("b"))),
            json(r#"{"id":7,"ruleNames":["b"]}"#)
        );
    }

    #[test]
    fn the_resends_are_the_standard_policys_and_the_platform_prints_its_name() {
        assert_eq!(RetryPolicy::standard().max_retries, MAX_RATE_LIMITED);
        assert_eq!(format!("{:?}", Sysdig::default()), "Sysdig { .. }");
    }

    /// A request's policy is an id only as canonical decimal text of at least
    /// 1 that fits in `i64`; any other text, numeric or a name, is
    /// `sysdig_policy_id`, naming it.
    #[test]
    fn a_policy_id_is_canonical_decimal_text() {
        assert_eq!(policy_ref("7"), Ok(7));
        assert_eq!(policy_ref("20000001"), Ok(20_000_001));
        assert_eq!(policy_ref("9223372036854775807"), Ok(i64::MAX));
        for refused in [
            "0",
            "-1",
            "+1",
            "007",
            " 7",
            "7 ",
            "1e3",
            "1.5",
            ".5",
            "9223372036854775808",
            "18446744073709551615",
            "opentide managed detections",
            "",
            "7a",
            "2024-12-a",
        ] {
            let error = policy_ref(refused).unwrap_err();
            assert_eq!(error.code, POLICY_ID, "{refused}");
            assert!(
                error
                    .message
                    .starts_with(&format!("sysdig_policy_id: policy '{refused}'")),
                "{refused}: {}",
                error.message
            );
        }
        assert_eq!(policy_id_text(7), "7");
        let refused = policy_refs(&["7".to_owned(), "007".to_owned()]).unwrap_err();
        assert_eq!(refused.code, POLICY_ID);
        assert_eq!(policy_refs(&["7".to_owned()]).unwrap(), [PolicyRef::Id(7)]);
    }

    #[test]
    fn a_listed_policy_keeps_its_id_name_type_and_rule_names() {
        let Json::Object(policy) =
            json(r#"{"id":7,"name":"p","type":"falco","ruleNames":["a"],"version":2}"#)
        else {
            panic!()
        };
        assert_eq!(
            Json::Object(summary(&policy)),
            json(r#"{"id":7,"name":"p","type":"falco","ruleNames":["a"]}"#)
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
