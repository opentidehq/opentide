//! The traits a platform implements, and the registry of platforms.
//!
//! A platform is a [`Platform`]: its identifier and the capabilities it has,
//! each a trait of its own, so a platform that cannot validate a query live
//! (CrowdStrike, Bitdefender, Sysdig) has no [`LiveValidator`] rather than
//! one that pretends. Every operation takes a [`TenantContext`] (the tenant,
//! its client, the run's cancellation) and returns a [`ConnectorError`] on
//! failure. The methods return boxed futures so a registry holds platforms
//! as trait objects; UC-4.2 to UC-4.4 implement them, and UC-4.5 adds the
//! Python plugin hook ([`crate::plugin`]): a plugin is a [`Platform`] too,
//! registered after the built-in ones, with a [`ConfigurationCheck`] of its
//! own for its block of a rule's `configurations`.

use std::any::Any;
use std::future::Future;
use std::panic::{RefUnwindSafe, UnwindSafe};
use std::pin::Pin;
use std::sync::Arc;
use std::time::Duration;

use tokio_util::sync::CancellationToken;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity, Refusal};

use crate::deploy::outcome::IdChange;
use crate::error::ConnectorError;
use crate::{HttpClient, Tenant};

/// A future a connector returns.
pub type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;

/// What every operation on one tenant receives.
#[derive(Clone, Copy, Debug)]
pub struct TenantContext<'a> {
    /// The tenant.
    pub tenant: &'a Tenant,
    /// Its client.
    pub http: &'a HttpClient,
    /// Fires when the run is cancelled.
    pub cancel: &'a CancellationToken,
}

/// What a deploy does to one rule on one tenant.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// The rule is new there.
    Create,
    /// The rule is there and changes.
    Update,
    /// The rule is there and is turned off.
    Disable,
    /// The rule is removed.
    Delete,
}

/// What [`Deployer::begin`] read of a tenant, which the tenant's deploys then
/// use: Graylog's version, which the rules are compiled for and which its
/// deploy would otherwise read again before every rule. Opaque to the caller,
/// who hands it back on each [`DeployRequest`] ([`DeployRequest::with_state`])
/// and reads it by type ([`TenantState::get`]) where it needs the fact itself
/// (the platform's own module says which type it holds). Most platforms hold
/// none. The state is plain data (unwind-safe), so a request that carries it
/// stays so.
#[derive(Clone, Default)]
pub struct TenantState(Option<Shared>);

/// The state, shared and read-only: only a [`RefUnwindSafe`] value is put in
/// ([`TenantState::of`]), so it is unwind-safe whatever the erased type.
#[derive(Clone)]
struct Shared(Arc<dyn Any + Send + Sync>);

impl UnwindSafe for Shared {}
impl RefUnwindSafe for Shared {}

impl TenantState {
    /// No state: the tenant needs nothing read before its first rule.
    pub fn none() -> Self {
        Self(None)
    }

    /// The state *value*.
    pub fn of<T: Any + Send + Sync + RefUnwindSafe>(value: T) -> Self {
        Self(Some(Shared(Arc::new(value))))
    }

    /// The state as a `T`, when it is one.
    pub fn get<T: Any>(&self) -> Option<&T> {
        self.0.as_ref().and_then(|state| state.0.downcast_ref())
    }
}

impl std::fmt::Debug for TenantState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(if self.0.is_some() {
            "TenantState(..)"
        } else {
            "TenantState(none)"
        })
    }
}

impl PartialEq for TenantState {
    /// The same state: both none, or one read shared.
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(&left.0, &right.0),
            _ => false,
        }
    }
}

/// Which of a renamed rule's earlier names a deployer may delete once it has
/// written the rule under its name now ([`DeployRequest::rename_cleanup`]):
/// a Splunk rename's cleanup (#1657), in a run that cannot persist state
/// (deployment 1.21, splunk-1.0 1.10, "Pull-request staging", #4587).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum RenameCleanup {
    /// Every earlier name the cleanup finds: a run that persists state.
    #[default]
    All,
    /// None, on a tenant that accepts `RELEASE`, in a run that cannot
    /// persist state: an earlier name is production's, left with
    /// `deployment_state_shard_kept`, except *own*, the name the inflight id
    /// record binds for this change alone, which the record moves to its
    /// `duplicates` for the staging cleanup.
    Nothing {
        /// The earlier name this change alone recorded, if any.
        own: Option<String>,
    },
    /// Only *names*, on a `PREVIEW`-only tenant in a pull or merge request
    /// run: the name the inflight id record binds for this change alone, and
    /// those under its `duplicates`, which are the cleanup's to delete. Every
    /// other earlier name is left with `splunk_renamed_search_kept`.
    Only {
        /// The earlier names the run may delete.
        names: Vec<String>,
    },
    /// As [`RenameCleanup::Nothing`], on a tenant whose backend another
    /// tenant that accepts `RELEASE` reaches, or may reach (deployment-state
    /// 1.45, #4606).
    NothingShared {
        /// The earlier name this change alone recorded, if any.
        own: Option<String>,
        /// How the two tenants stand to each other, as the warning says it.
        shared: String,
    },
    /// Every earlier name but *name*, the copy that an open pull or merge
    /// request staged: a run that persists state retires the rule, and
    /// production's saved search has another name (#4794).
    Except {
        /// The name the inflight id record binds for *holder*.
        name: String,
        /// The open pull or merge request.
        holder: String,
    },
}

/// One compiled rule to deploy (the body `opentide-compile` built).
///
/// `#[non_exhaustive]`: build one with [`DeployRequest::new`],
/// [`DeployRequest::delete`], [`DeployRequest::with_policies`],
/// [`DeployRequest::at`] and [`DeployRequest::refusing_recreate`].
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct DeployRequest {
    /// The rule's identifier on the platform (its UUID or name).
    pub rule_id: String,
    /// What to do.
    pub operation: Operation,
    /// The request body, as `opentide-compile` wrote it: bytes, so the key
    /// order and layout the platform receives are the compiled ones.
    pub body: Vec<u8>,
    /// The body of the create a platform that updates first falls back to
    /// when the rule is absent (Microsoft Defender, #1891: its update sends
    /// explicit defaults a create omits). `None` creates from `body`.
    pub create_body: Option<Vec<u8>>,
    /// The body the dry run shows for `body`, where it differs only in values
    /// the send writes itself (`<send-time:…>`; Splunk's `current` schedule,
    /// #3606). A platform's unchanged check reads it where it has one, so a
    /// send-time value is never compared. `None`: `body` has none.
    pub dry_body: Option<Vec<u8>>,
    /// Sysdig's runtime policies for the rule, each a Sysdig policy id as
    /// canonical decimal text (`"101"`, sysdig-1.1;
    /// [`DeployRequest::with_policy_ids`] writes them from integers): `None`
    /// takes the tenant's listed policies (its setup's
    /// `[[tenants.setup.policies]]`) whose type on the tenant is the policy
    /// type of the rule's source, `Some` exactly these, as
    /// `opentide deploy` takes a block's own `policies` first (a deploy
    /// plan's Sysdig entry carries them). Any other text, a policy name
    /// included, fails the rule with `sysdig_policy_id` before any write.
    /// Other platforms
    /// read none.
    pub policies: Option<Vec<String>>,
    /// What deployment state records for the rule beside its id, on Sysdig
    /// (sysdig-1.1, Deployment state): the name it was deployed under and
    /// the policies deploy put it in, which it reconciles against. `None`
    /// when the rule has no binding: no policy is left. Other platforms read
    /// none.
    pub recorded: Option<opentide_workspace::state::sysdig::Recorded>,
    /// The time the deploy runs at, which a platform stamps on what it
    /// writes (Carbon Black Cloud's report `timestamp`): `None` is now. A run
    /// reads one clock for every rule, and a test fixes it.
    pub now: Option<jiff::Timestamp>,
    /// Why the rule must not be created again when the tenant lost it:
    /// `opentide deploy` sets it when deployment state cannot record the new
    /// id (`deployment_state_ignored`, `deployment_state_unpersisted`). A
    /// platform that finds a recorded rule gone then fails the rule with this
    /// failure instead of creating it. Sysdig's, Exabeam's, Bitdefender's,
    /// Graylog's and Google SecOps's failure keeps its `*_recreated` warning, raised
    /// before the refusal, in [`DeployError::partial`], as `opentide deploy`
    /// logs it; the other platforms' carry no warning yet. `None` creates it
    /// again.
    pub recreate_refusal: Option<DeployFailure>,
    /// Whether the rule has no recorded id on the tenant, on a platform that
    /// adopts by marker (#4228): the deployer first looks the rule up there by
    /// its opentide marker ([`crate::deploy::adopt`]). None found, `operation`
    /// goes ahead as asked: a create is sent, a disable or a delete finds
    /// nothing to remove (`external_id_missing`). One found, it is adopted:
    /// a create updates it, a disable or a delete applies to it, and its id
    /// is recorded as a create's. Several fail the rule
    /// (`<platform>_rule_duplicated`), and a lookup that fails fails it too:
    /// nothing is written either way. `rule_id` is then the rule's UUID,
    /// never a vendor id. `false` for a rule with a recorded id, and on a
    /// platform that does not adopt.
    pub adopt: bool,
    /// The rule's canonical `metadata.uuid`, its opentide marker, when
    /// `rule_id` is a vendor id: a platform that adopts looks the rule up by
    /// it when the rule it was sent to is gone
    /// ([`crate::deploy::adopt`], row 3b). `None`: `rule_id` is the UUID
    /// (an adoption), or the caller gave none.
    pub uuid: Option<String>,
    /// The ids on the tenant bound to other rules, in any deployment state
    /// on this platform and tenant: a lookup by marker never adopts one,
    /// whatever marker it carries ([`crate::deploy::adopt`]). Empty on a
    /// platform that does not adopt.
    pub bound_elsewhere: Vec<String>,
    /// Why [`DeployRequest::bound_elsewhere`] is not known to be whole (a
    /// deployment state file that cannot be read): a lookup by marker fails
    /// `<platform>_rule_lookup_failed` with it rather than risk adopting a
    /// rule another rule binds ([`crate::deploy::adopt`]). `None` otherwise.
    pub bound_unknown: Option<String>,
    /// The ids on the tenant that any inflight id record lists under
    /// `duplicates` or `displaced`, which cleanup deletes. A list entry is no
    /// binding: they are in [`DeployRequest::bound_elsewhere`] too, so none
    /// is adopted, but a rule under one still holds its name. Sysdig's name
    /// check of a tuning, which carries no marker, reads them.
    pub retiring: Vec<String>,
    /// The ids on the tenant that a deployment state binding names as a
    /// Sysdig tuning (`tuning`), in any shard or inflight id record, this
    /// rule's own included: a binding names its tuning (sysdig-1.1, line
    /// 591), so Sysdig's name check of a tuning never counts one as taking
    /// the name. Empty on any other platform.
    pub tunings_bound: Vec<String>,
    /// The Sysdig tunings this rule's own inflight id record lists under
    /// `duplicates` on the tenant, each as its id and the name it is listed
    /// by: a tuning carries no marker, so the rule takes one back
    /// (deployment-state 1.39) by this list and the name the tenant holds it
    /// under. Empty on any other platform.
    pub tunings_listed: Vec<(String, String)>,
    /// The Sysdig rules that are no tuning which this rule's own inflight id
    /// record lists under `displaced` on the tenant, each as its id and what
    /// the list records of it: the shard it came from proved it the rule's, so
    /// the rule takes one back by its name, with or without its marker, out of
    /// the policies recorded that it no longer wants (deployment-state, "An id
    /// taken back", #4702). Empty on any other platform.
    pub rules_displaced: Vec<(String, opentide_workspace::state::sysdig::Recorded)>,
    /// What deployment state knows of the policies this Sysdig rule was put
    /// in beyond its binding, by the rule's id on the tenant: the rule its
    /// inflight id record binds, lists, or names under `joined` (sysdig-1.1,
    /// Reconcile). Whichever of them the deploy ends up with is in those
    /// policies, so they count as recorded for it. Empty on any other
    /// platform.
    pub policies_known: Vec<(String, opentide_workspace::state::sysdig::Recorded)>,
    /// Whether a delete whose recorded rule the tenant answers gone is done
    /// there, without the lookup by marker row 3b makes otherwise
    /// ([`crate::deploy::adopt`]): `opentide deploy` sets it on a run that
    /// cannot persist state, on a tenant that accepts `RELEASE` (deployment
    /// 1.20, "In a run that cannot persist state"), where a gone binding is no
    /// binding and an unbound rule is not looked up to be deleted, since the
    /// lookup could find the default branch's rule. `false` otherwise.
    pub no_gone_lookup: bool,
    /// Row 3c (deployment-state 1.22): the rule deployment state binds on
    /// this tenant must stay as it is, because this run cannot persist state
    /// and the tenant accepts `RELEASE`. A deployer that would delete or
    /// replace the bound rule (a Sysdig rename) keeps it, records nothing of
    /// the replacement, and returns this warning
    /// (`deployment_state_shard_kept`) instead. `None` otherwise.
    pub keep_bound: Option<DeployWarning>,
    /// With [`DeployRequest::keep_bound`]: the id the shard binds on this
    /// tenant, the rule row 3c keeps (deployment-state, Deploy decisions).
    /// A binding the run read from the shard is that rule; one it read from
    /// the inflight id record is the change's own. While production's binding
    /// is not written to the shard, the Sysdig rule that may be production's.
    /// `None` when not known: any rule found may then be the one to keep.
    pub shard_bound: Option<String>,
    /// With [`DeployRequest::keep_bound`]: no shard binds the rule, though
    /// production may deploy it, so [`DeployRequest::shard_bound`] is read
    /// from the inflight id record: the rule its binding `replaces`, else the
    /// one it binds.
    pub shard_unwritten: bool,
    /// With [`DeployRequest::keep_bound`]: the id of the Sysdig rule that the
    /// shard's binding still `replaces`: until production finishes, any
    /// earlier rule may be the one that runs, so the run retires none.
    /// `None` without one.
    pub shard_replaces: Option<String>,
    /// Which of a renamed rule's earlier names the deployer may delete after
    /// it writes the rule under its name now (a Splunk rename's cleanup,
    /// #1657): every one, unless the run cannot persist state
    /// (deployment 1.21, #4587).
    pub rename_cleanup: RenameCleanup,
    /// The id the inflight id record binds on this tenant, whatever the shard
    /// binds: the rule the changes of [`DeployRequest::shared_with`] hold.
    /// `None` when not known.
    pub record_bound: Option<String>,
    /// With [`DeployRequest::keep_bound`]: the other open changes the
    /// inflight id record's binding lists beside this run's, as they read
    /// in a message (`#41`): a rule of this change they also hold is theirs
    /// too, and is not retired (sysdig-1.1 1.28). Empty when none.
    pub shared_with: Vec<String>,
    /// What the run knows of the rule on this tenant, for any delete the
    /// deployer sends for the request, one inside an update included (#4756):
    /// a rename, a change of type, a report the rule moved out of.
    /// [`Clearance::permit`] decides each. `None` for a caller with no
    /// workspace to read it from (the SDK, a plugin's): it answers for the
    /// deletes it asks, as [`Clearance::by_caller`] says.
    pub clearance: Option<Clearance>,
    /// What [`Deployer::begin`] returned for the tenant: a platform that
    /// read something of the tenant once (Graylog's version) uses it instead
    /// of reading it again. None when the caller did not begin the tenant.
    pub state: TenantState,
}

impl DeployRequest {
    /// `operation` on the rule `rule_id`, with the compiled `body`, and the
    /// tenant's Sysdig policies ([`DeployRequest::with_policies`] names
    /// others).
    pub fn new(rule_id: impl Into<String>, operation: Operation, body: impl Into<Vec<u8>>) -> Self {
        Self {
            rule_id: rule_id.into(),
            operation,
            body: body.into(),
            create_body: None,
            dry_body: None,
            policies: None,
            recorded: None,
            now: None,
            recreate_refusal: None,
            no_gone_lookup: false,
            adopt: false,
            uuid: None,
            bound_elsewhere: Vec::new(),
            bound_unknown: None,
            retiring: Vec::new(),
            tunings_bound: Vec::new(),
            tunings_listed: Vec::new(),
            rules_displaced: Vec::new(),
            policies_known: Vec::new(),
            keep_bound: None,
            shard_bound: None,
            shard_unwritten: false,
            shard_replaces: None,
            rename_cleanup: RenameCleanup::All,
            record_bound: None,
            shared_with: Vec::new(),
            clearance: None,
            state: TenantState::none(),
        }
    }

    /// The same request, looked up on the tenant by the rule's marker before
    /// anything is written ([`DeployRequest::adopt`]).
    #[must_use]
    pub fn adopting(mut self) -> Self {
        self.adopt = true;
        self
    }

    /// The same request with the rule's marker ([`DeployRequest::uuid`]) and
    /// the ids bound to other rules on the tenant
    /// ([`DeployRequest::bound_elsewhere`]).
    #[must_use]
    pub fn marked(mut self, uuid: impl Into<String>, bound_elsewhere: Vec<String>) -> Self {
        self.uuid = Some(uuid.into());
        self.bound_elsewhere = bound_elsewhere;
        self
    }

    /// The same request with the ids the inflight id records retire
    /// ([`DeployRequest::retiring`]).
    #[must_use]
    pub fn with_retiring(mut self, ids: Vec<String>) -> Self {
        self.retiring = ids;
        self
    }

    /// The same request with the ids deployment state binds as Sysdig
    /// tunings ([`DeployRequest::tunings_bound`]).
    #[must_use]
    pub fn with_tunings_bound(mut self, ids: Vec<String>) -> Self {
        self.tunings_bound = ids;
        self
    }

    /// The same request with the tunings its rule may take back
    /// ([`DeployRequest::tunings_listed`]).
    #[must_use]
    pub fn with_tunings_listed(mut self, tunings: Vec<(String, String)>) -> Self {
        self.tunings_listed = tunings;
        self
    }

    /// The same request with the displaced rules its rule may take back
    /// ([`DeployRequest::rules_displaced`]).
    #[must_use]
    pub fn with_rules_displaced(
        mut self,
        rules: Vec<(String, opentide_workspace::state::sysdig::Recorded)>,
    ) -> Self {
        self.rules_displaced = rules;
        self
    }

    /// The same request with what deployment state knows of the policies its
    /// rule is in ([`DeployRequest::policies_known`]).
    #[must_use]
    pub fn with_policies_known(
        mut self,
        rules: Vec<(String, opentide_workspace::state::sysdig::Recorded)>,
    ) -> Self {
        self.policies_known = rules;
        self
    }

    /// The same request, its [`DeployRequest::bound_elsewhere`] not known to
    /// be whole, for *why* ([`DeployRequest::bound_unknown`]).
    #[must_use]
    pub fn bound_unknown(mut self, why: impl Into<String>) -> Self {
        self.bound_unknown = Some(why.into());
        self
    }

    /// The same request, its bound rule kept as it is with *warning*
    /// ([`DeployRequest::keep_bound`]).
    #[must_use]
    pub fn keeping_bound(mut self, warning: DeployWarning) -> Self {
        self.keep_bound = Some(warning);
        self
    }

    /// The same request, its rename cleanup limited as *cleanup* says
    /// ([`DeployRequest::rename_cleanup`]).
    #[must_use]
    pub fn with_rename_cleanup(mut self, cleanup: RenameCleanup) -> Self {
        self.rename_cleanup = cleanup;
        self
    }

    /// The same request with the id the shard binds on its tenant
    /// ([`DeployRequest::shard_bound`]).
    #[must_use]
    pub fn with_shard_bound(mut self, id: impl Into<String>) -> Self {
        self.shard_bound = Some(id.into());
        self
    }

    /// The same request where no shard binds the rule, *id* being the one that
    /// the inflight id record says may be production's
    /// ([`DeployRequest::shard_unwritten`]).
    #[must_use]
    pub fn with_unwritten_bound(mut self, id: Option<String>) -> Self {
        self.shard_bound = id;
        self.shard_unwritten = true;
        self
    }

    /// The same request with the id of the rule that the shard's binding
    /// still replaces ([`DeployRequest::shard_replaces`]).
    #[must_use]
    pub fn with_shard_replaces(mut self, id: Option<String>) -> Self {
        self.shard_replaces = id;
        self
    }

    /// The same request with the id the inflight id record binds on its
    /// tenant ([`DeployRequest::record_bound`]).
    #[must_use]
    pub fn with_record_bound(mut self, id: Option<String>) -> Self {
        self.record_bound = id;
        self
    }

    /// The same request with the other changes the record's binding lists
    /// ([`DeployRequest::shared_with`]).
    #[must_use]
    pub fn with_shared_with(mut self, changes: Vec<String>) -> Self {
        self.shared_with = changes;
        self
    }

    /// The same request with what the run knows of the rule, which its
    /// deletes are decided on ([`DeployRequest::clearance`]).
    #[must_use]
    pub fn with_clearance(mut self, clearance: Clearance) -> Self {
        self.clearance = Some(clearance);
        self
    }

    /// What the deletes of this request are decided on: its
    /// [`clearance`](DeployRequest::clearance), else the caller's word.
    pub(crate) fn cleared(&self) -> Clearance {
        let clearance = self.clearance.clone();
        clearance.unwrap_or_else(Clearance::by_caller)
    }

    /// The same request with the `body` of the create it falls back to
    /// ([`DeployRequest::create_body`]).
    #[must_use]
    pub fn with_create_body(mut self, body: impl Into<Vec<u8>>) -> Self {
        self.create_body = Some(body.into());
        self
    }

    /// The same request with the dry run's `body` ([`DeployRequest::dry_body`]).
    #[must_use]
    pub fn with_dry_body(mut self, body: impl Into<Vec<u8>>) -> Self {
        self.dry_body = Some(body.into());
        self
    }

    /// The deletion of the rule `rule_id`: no body, which no platform but
    /// HarfangLab reads for a delete (Sysdig reads the rule's name from the
    /// tenant to take it out of its policies). A HarfangLab delete names the
    /// rule's kind: build it with `new(rule_id, Operation::Delete,
    /// br#"{"kind": "YARA"}"#.to_vec())`.
    pub fn delete(rule_id: impl Into<String>) -> Self {
        Self::new(rule_id, Operation::Delete, Vec::new())
    }

    /// The same request with Sysdig's runtime `policies`, Sysdig policy ids
    /// as decimal text: `None` takes the tenant's, `Some` exactly these.
    #[must_use]
    pub fn with_policies(mut self, policies: Option<Vec<String>>) -> Self {
        self.policies = policies;
        self
    }

    /// The same request with what deployment state records for the rule
    /// beside its id ([`DeployRequest::recorded`]).
    #[must_use]
    pub fn with_recorded(
        mut self,
        recorded: Option<opentide_workspace::state::sysdig::Recorded>,
    ) -> Self {
        self.recorded = recorded;
        self
    }

    /// The same request with Sysdig's runtime policies given by id, as a
    /// deploy plan's Sysdig entry holds them (`"policies": [101]`), written
    /// as the canonical decimal text [`DeployRequest::policies`] carries.
    #[must_use]
    pub fn with_policy_ids(self, ids: impl IntoIterator<Item = i64>) -> Self {
        self.with_policies(Some(
            ids.into_iter().map(crate::sysdig::policy_id_text).collect(),
        ))
    }

    /// The same request, run at `now` ([`DeployRequest::now`]).
    #[must_use]
    pub fn at(mut self, now: jiff::Timestamp) -> Self {
        self.now = Some(now);
        self
    }

    /// The same request, a delete of a recorded rule the tenant answers gone
    /// being done without a lookup by marker
    /// ([`DeployRequest::no_gone_lookup`]).
    #[must_use]
    pub fn without_gone_lookup(mut self) -> Self {
        self.no_gone_lookup = true;
        self
    }

    /// The same request, failing with `refusal` rather than creating again a
    /// rule the tenant lost ([`DeployRequest::recreate_refusal`]).
    #[must_use]
    pub fn refusing_recreate(mut self, refusal: DeployFailure) -> Self {
        self.recreate_refusal = Some(refusal);
        self
    }

    /// The same request, on the tenant state [`Deployer::begin`] returned
    /// ([`DeployRequest::state`]).
    #[must_use]
    pub fn with_state(mut self, state: TenantState) -> Self {
        self.state = state;
        self
    }

    /// *error* as this request's recreate refusal when the platform failed
    /// the rule with it, so the failure keeps the refusal's code; any other
    /// error as it is. The platform refuses with the refusal's message (a
    /// [`ConnectorError::Refused`] whose `message` is it); a message with
    /// anything else around it, a code in front of it included, is not the
    /// refusal, and an empty message matches nothing.
    pub fn refused_recreate(&self, error: DeployError) -> DeployError {
        let refused_with = |refusal: &DeployFailure| {
            !refusal.message.is_empty()
                && matches!(
                    error.connector.as_deref(),
                    Some(ConnectorError::Refused { message, .. }) if *message == refusal.message
                )
        };
        match &self.recreate_refusal {
            Some(refusal) if refused_with(refusal) => {
                let mut failure = refusal.clone();
                for (key, value) in &error.failure.fields {
                    if failure.field(key).is_none() {
                        failure.fields.push((key.clone(), value.clone()));
                    }
                }
                DeployError {
                    scope: DeployScope::Rule,
                    failure,
                    connector: error.connector,
                    partial: error.partial,
                    more: error.more,
                }
            }
            _ => error,
        }
    }

    /// The time the deploy runs at: [`DeployRequest::now`], or now.
    pub fn time(&self) -> jiff::Timestamp {
        self.now.unwrap_or_else(jiff::Timestamp::now)
    }
}

/// What a deploy did.
///
/// `#[non_exhaustive]`: a [`Deployer`] outside this crate builds one with
/// [`DeployOutcome::new`] (and [`DeployOutcome::with_warnings`]).
/// Two outcomes are equal when what a caller reads of them is: the
/// crate's own `id_change` is not compared.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, Eq)]
#[non_exhaustive]
pub struct DeployOutcome {
    /// The platform's identifier of the rule, kept in deployment state.
    pub remote_id: Option<String>,
    /// What was done.
    pub operation: Operation,
    /// What the deploy raised without failing: the rule is deployed, and
    /// these say what to check (a rule created again because the tenant
    /// lost it, a partial deployment). `opentide deploy` logs each one and
    /// ends with its warnings exit code. A deploy that fails is a
    /// [`DeployError`], never an outcome: a failed deployment never looks
    /// like a deployed one.
    pub warnings: Vec<DeployWarning>,
    /// What the deploy did, as the events `opentide deploy` logs at info
    /// level (`sysdig_rule_created` with the rule's id): not warnings, and
    /// nothing to act on.
    pub events: Vec<DeployEvent>,
    /// What a by-id connector said the deploy did to the stored id (#2939):
    /// deployment state follows it rather than decoding `remote_id`. `None`
    /// for the other platforms and for a plugin, whose `remote_id` is read.
    pub(crate) id_change: Option<crate::deploy::outcome::IdChange>,
    /// The Sysdig binding the deploy leaves (sysdig-1.1, Deployment state):
    /// the rule id, its name and the policies that hold it as recorded,
    /// written to deployment state beside the id change, a failed deploy's
    /// progress included. `None` for the other platforms, and when the
    /// binding stays as it was. With it, the rules the deploy deleted or
    /// found gone, which the inflight id record then does not list for a
    /// cleanup.
    pub(crate) sysdig: Option<(
        opentide_workspace::state::sysdig::SysdigBinding,
        opentide_workspace::state::sysdig::OffTenant,
    )>,
    /// Whether a pull or merge request run took back the rule the shard
    /// binds from a rule of its own the inflight id record binds, whose
    /// binding the record then releases (sysdig-1.1 1.28, `remote_id` the
    /// shard's id). `false` for the other platforms.
    pub(crate) released: bool,
    /// The policies such a take back put the shard's rule in, ended or
    /// failed: the run cannot record them in the shard, so the inflight id
    /// record lists them under `joined`. `None` for the other platforms.
    pub(crate) sysdig_beside: Option<Box<opentide_workspace::state::sysdig::SysdigBinding>>,
}

/// Equal when what the SDK sees is equal: `id_change`, the crate's own
/// note to deployment state, is left out. Destructured, so a field added
/// later is a compile error here until it is compared or left out by name.
impl PartialEq for DeployOutcome {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            remote_id,
            operation,
            warnings,
            events,
            id_change: _,
            sysdig: _,
            released: _,
            sysdig_beside: _,
        } = self;
        *remote_id == other.remote_id
            && *operation == other.operation
            && *warnings == other.warnings
            && *events == other.events
    }
}

#[verus_verify]
impl DeployOutcome {
    /// `operation` done, with the platform's identifier of the rule (`None`
    /// once it is deleted), and no warnings.
    #[verus_spec(r => ensures plain(r, remote_id, operation))]
    pub fn new(remote_id: Option<String>, operation: Operation) -> Self {
        Self {
            remote_id,
            operation,
            warnings: Vec::new(),
            events: Vec::new(),
            id_change: None,
            sysdig: None,
            sysdig_beside: None,
            released: false,
        }
    }
}

impl DeployOutcome {
    /// `operation` done by a by-id connector that says what it did to the
    /// stored id (`change`, #2939); `remote_id` is what that change means
    /// for a request naming `rule_id`.
    pub(crate) fn with_id_change(
        change: crate::deploy::outcome::IdChange,
        rule_id: &str,
        operation: Operation,
    ) -> Self {
        Self {
            id_change: Some(change.clone()),
            ..Self::new(change.remote_id(rule_id), operation)
        }
    }

    /// What a run that took the shard's Sysdig rule back knows of it, for the
    /// inflight record's `joined`: the policies it joined the rule to, and
    /// those deployment state named that still hold it.
    #[must_use]
    pub fn sysdig_beside(&self) -> Option<&opentide_workspace::state::sysdig::SysdigBinding> {
        self.sysdig_beside.as_deref()
    }

    /// The Sysdig binding the deploy leaves, which deployment state records
    /// beside the id (#3448): the rule id, its name and the policies that
    /// hold it as deploy recorded them. `None` for the other platforms, and
    /// when the binding stays as it was.
    #[must_use]
    pub fn sysdig(&self) -> Option<&opentide_workspace::state::sysdig::SysdigBinding> {
        self.sysdig.as_ref().map(|(binding, _)| binding)
    }

    /// The Sysdig rules this deploy deleted or found gone, beside its
    /// binding ([`Self::sysdig`]): what the crate's own tests read.
    #[doc(hidden)]
    #[must_use]
    pub fn sysdig_ended(&self) -> Option<&opentide_workspace::state::sysdig::OffTenant> {
        self.sysdig.as_ref().map(|(_, ended)| ended)
    }

    /// The same outcome leaving the Sysdig *binding*: a deployer of the
    /// `sysdig` platform states one for each rule it creates or updates,
    /// since deployment state records a Sysdig rule's name and policies
    /// beside its id, and refuses to record the id alone.
    #[must_use]
    pub fn with_sysdig(
        mut self,
        binding: opentide_workspace::state::sysdig::SysdigBinding,
    ) -> Self {
        self.sysdig = Some((
            binding,
            opentide_workspace::state::sysdig::OffTenant::default(),
        ));
        self
    }

    /// The same outcome with `warnings`.
    #[must_use]
    pub fn with_warnings(mut self, warnings: Vec<DeployWarning>) -> Self {
        self.warnings = warnings;
        self
    }

    /// The same outcome with `events`.
    #[must_use]
    pub fn with_events(mut self, events: Vec<DeployEvent>) -> Self {
        self.events = events;
        self
    }
}

#[verus_verify]
impl DeployOutcome {
    /// Why the deploy wrote nothing although it did not fail: the warning of a
    /// Sysdig rename that waits for the other open change its rule serves
    /// (sysdig-1.1 1.29). `None` for any other deploy, one that took the
    /// shard's rule back and left a shared one included.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some <==> waiting(*self),
    )]
    pub fn waits(&self) -> Option<&DeployWarning> {
        if self.released || !matches!(self.id_change, Some(IdChange::Keep)) {
            return None;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                !self.released,
                self.id_change == Some(IdChange::Keep),
                i <= self.warnings@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.warnings@[j]).code@ != RULE_SHARED@,
            decreases self.warnings@.len() - i,
        ))]
        while i < self.warnings.len() {
            if self.warnings[i].code.as_str() == RULE_SHARED {
                return Some(&self.warnings[i]);
            }
            i += 1;
        }
        None
    }

    /// Whether the deploy left production's rule as it is and wrote nothing
    /// ([`RULE_KEPT`]).
    #[verus_spec(r =>
        ensures
            r == raised(events_of(*self), RULE_KEPT@),
    )]
    pub(crate) fn kept(&self) -> bool {
        raises(&self.events, RULE_KEPT)
    }

    /// Whether the tenant already held the rule as the request has it, so
    /// nothing was written (its [`RULE_UNCHANGED`] event, #1711).
    #[verus_spec(r =>
        ensures
            r == raised(events_of(*self), RULE_UNCHANGED@),
    )]
    pub fn unchanged(&self) -> bool {
        raises(&self.events, RULE_UNCHANGED)
    }

    /// Whether a deletion found the rule gone from the tenant already (its
    /// [`RULE_GONE`] event): nothing was deleted. A recorded rule found gone
    /// whose marked copy was then adopted and acted on is not: the adopted
    /// rule was ([`DeployOutcome::adopted`]).
    #[verus_spec(r =>
        ensures
            r == found_gone(events_of(*self)),
    )]
    pub fn gone(&self) -> bool {
        raises(&self.events, RULE_GONE) && !self.adopted()
    }

    /// Whether the deploy acted on a rule it adopted by its marker (#4228):
    /// one of its events is `<platform>_rule_adopted`.
    #[verus_spec(r =>
        ensures
            r == has_adoption(events_of(*self)),
    )]
    pub fn adopted(&self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.events@.len(),
                forall|j: int| 0 <= j < i ==> !adoption(#[trigger] self.events@[j]),
            decreases self.events@.len() - i,
        ))]
        while i < self.events.len() {
            if ends_with(self.events[i].name.as_str(), ADOPTED_SUFFIX) {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// Whether one of *events* is named *name*.
#[verus_spec(r =>
    ensures
        r == raised(events@, name@),
)]
fn raises(events: &[DeployEvent], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= events@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] events@[j]).name@ != name@,
        decreases events@.len() - i,
    ))]
    while i < events.len() {
        if events[i].name.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether *text* ends with *end*, byte for byte.
#[verus_spec(r =>
    ensures
        r == ended_by(text.spec_bytes(), end.spec_bytes()),
)]
fn ends_with(text: &str, end: &str) -> bool {
    let (bytes, tail) = (text.as_bytes(), end.as_bytes());
    if bytes.len() < tail.len() {
        return false;
    }
    let from = bytes.len() - tail.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == text.spec_bytes(),
            tail@ == end.spec_bytes(),
            i <= tail@.len(),
            from + tail@.len() == bytes@.len() <= usize::MAX,
            forall|j: int| 0 <= j < i ==> bytes@[from + j] == #[trigger] tail@[j],
        decreases tail@.len() - i,
    ))]
    while i < tail.len() {
        if bytes[from + i] != tail[i] {
            return false;
        }
        i += 1;
    }
    true
}

// What an outcome says, as its events and warnings do. Ghost only, erased from a normal build.
verus! {

/// Whether `event` is `name`, of the rule `id`.
pub open spec fn names_rule(event: DeployEvent, name: Seq<char>, id: Seq<char>) -> bool {
    &&& event.name@ == name
    &&& event.fields@.len() == 1
    &&& event.fields@[0].0@ == "rule_id"@
    &&& event.fields@[0].1@ == id
}

/// Whether one of `events` is named `name`.
pub open spec fn raised(events: Seq<DeployEvent>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < events.len() && (#[trigger] events[i]).name@ == name
}

/// Whether `text` ends with `end`.
pub open spec fn ended_by(text: Seq<u8>, end: Seq<u8>) -> bool {
    &&& text.len() >= end.len()
    &&& forall|j: int| 0 <= j < end.len() ==> text[text.len() - end.len() + j] == #[trigger] end[j]
}

/// Whether `event` says a rule was adopted.
pub open spec fn adoption(event: DeployEvent) -> bool {
    ended_by(encode_utf8(event.name@), encode_utf8(ADOPTED_SUFFIX@))
}

/// Whether one of `events` says a rule was adopted.
pub open spec fn has_adoption(events: Seq<DeployEvent>) -> bool {
    exists|i: int| 0 <= i < events.len() && adoption(#[trigger] events[i])
}

/// Whether the rule was found gone, and none was adopted in its place.
pub open spec fn found_gone(events: Seq<DeployEvent>) -> bool {
    raised(events, RULE_GONE@) && !has_adoption(events)
}

/// The events of `done`.
pub open(crate) spec fn events_of(done: DeployOutcome) -> Seq<DeployEvent> {
    done.events@
}

/// The operation `done` answers.
pub open(crate) spec fn operation_of(done: DeployOutcome) -> Operation {
    done.operation
}

/// Whether the deploy waits for another open change.
pub open(crate) spec fn waiting(done: DeployOutcome) -> bool {
    &&& !done.released
    &&& done.id_change == Some(IdChange::Keep)
    &&& exists|i: int|
        0 <= i < done.warnings@.len() && (#[trigger] done.warnings@[i]).code@ == RULE_SHARED@
}

/// `done` says `operation` and `id`, and nothing else.
pub open(crate) spec fn plain(
    done: DeployOutcome,
    id: Option<String>,
    operation: Operation,
) -> bool {
    &&& done.remote_id == id
    &&& done.operation == operation
    &&& done.warnings@.len() == 0
    &&& done.events@.len() == 0
    &&& done.id_change is None
}

/// What a failed deploy did before it failed.
pub open(crate) spec fn partial_of(error: DeployError) -> Option<DeployOutcome> {
    match error.partial {
        Some(partial) => Some(*partial),
        None => None,
    }
}

/// Whether `partial` is all that is kept of `done`: everything but what it
/// said of the stored id, or nothing when it carries no id, warning or event.
pub open(crate) spec fn keeps(partial: Option<DeployOutcome>, done: DeployOutcome) -> bool {
    match partial {
        Some(kept) => kept == (DeployOutcome { id_change: None, ..done }),
        None => done.remote_id is None && done.warnings@.len() == 0 && done.events@.len() == 0
            && done.sysdig is None && done.sysdig_beside is None,
    }
}

/// A request, which the proofs carry for its messages: what a deploy is decided
/// on is `deploy::steps::Ask`.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDeployRequest(DeployRequest);

/// The Sysdig binding an outcome carries: not modelled.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSysdigBinding(opentide_workspace::state::sysdig::SysdigBinding);

/// The Sysdig rules an outcome ended: not modelled.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOffTenant(opentide_workspace::state::sysdig::OffTenant);

} // verus!

/// The end of every platform's adoption event, `<platform>_rule_adopted`
/// ([`DeployOutcome::adopted`]).
#[verus_verify]
pub const ADOPTED_SUFFIX: &str = "_rule_adopted";

/// The event of a deletion the tenant answered with its own "no such rule":
/// the rule is gone from the tenant already, so nothing was deleted
/// ([`DeployOutcome::gone`]). The sender reports the row `skipped`, as it does
/// a retirement the tenant answers `404`, and forgets the rule's binding.
#[verus_verify]
pub const RULE_GONE: &str = "rule_gone";

/// What a delete that confirms the tenant's "no such rule" came to.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deletion {
    /// The tenant took the `DELETE`.
    Deleted,
    /// The rule is confirmed gone, and an earlier copy of the `DELETE` may
    /// have run ([`crate::answer::Answer::earlier_copy_may_have_run`]): this
    /// run deleted it. A recorded rule is still looked up by its marker.
    DeletedUnanswered,
    /// The rule is confirmed gone with no such copy: nothing was deleted.
    AlreadyGone,
}

impl Deletion {
    /// A rule confirmed gone, *earlier* saying whether a copy of the `DELETE`
    /// may have run before the answer that found it gone.
    #[must_use]
    pub fn confirmed_gone(earlier: bool) -> Self {
        if earlier {
            Self::DeletedUnanswered
        } else {
            Self::AlreadyGone
        }
    }
}

/// Why a delete that had no permit was not sent, as the message about *what*
/// (the rule or its object, as a sentence begins with it) on *tenant* says it.
pub(crate) fn refused_delete(what: &str, tenant: &str, why: Refusal) -> String {
    let why = match why {
        Refusal::Unidentified => "is not known to be this rule's",
        Refusal::OtherRule => "is bound to another rule in the deployment state",
        Refusal::OthersUnread => {
            "may be bound to another rule or change: a deployment state file does not read"
        }
        Refusal::Production => {
            "is production's, or may be, and this run cannot persist state. The production run \
             (--strategy RELEASE on the default branch) finishes after merge"
        }
        Refusal::Shared => {
            "is also another pull or merge request's in the inflight id record, and this run \
             cannot persist state"
        }
    };
    format!(
        "{what} on tenant {:?} was not deleted: it {why}.",
        tenant.trim()
    )
}

/// [`refused_delete`] as the warning of a deploy that keeps what it did not
/// delete ([`SHARD_KEPT`](opentide_compile::state_plan::SHARD_KEPT)).
#[verus_verify(external_body)]
pub(crate) fn kept_undeleted(what: &str, tenant: &str, why: Refusal) -> DeployWarning {
    DeployWarning::new(
        opentide_compile::state_plan::SHARD_KEPT,
        refused_delete(what, tenant, why),
    )
}

/// The answer to the delete of the rule *id* that had no permit, for *why*:
/// nothing was sent. A rule that is production's, or another change's, is kept:
/// so is its row ([`RULE_KEPT`]), and state keeps its id. *rule* is what the
/// message calls it (`Datadog rule`).
///
/// # Errors
///
/// [`DELETE_UNDECIDED`] when deployment state does not say whose the rule is:
/// nothing will delete it until somebody repairs that, so the run says it
/// failed. *unread* names what does not read, when known.
#[verus_spec(r =>
    ensures
        r is Err <==> why is Unidentified || why is OtherRule || why is OthersUnread,
        r matches Ok(done) ==> {
            &&& done.id_change == Some(IdChange::Keep)
            &&& done.remote_id is None
            &&& raised(done.events@, RULE_KEPT@)
            &&& done.events@.len() == 1 && names_rule(done.events@[0], RULE_KEPT@, id@)
            &&& !raised(done.events@, RULE_GONE@)
        },
        r matches Err(error) ==> error.failure.code@ == DELETE_UNDECIDED@ && partial_of(error) is None,
)]
pub(crate) fn kept_delete(
    rule: &str,
    id: &str,
    (tenant, unread): (&str, Option<&str>),
    why: Refusal,
) -> Result<DeployOutcome, DeployError> {
    let what = unsent(rule, id);
    if undecided(why) {
        return Err(DeployError::rule(failure(
            DELETE_UNDECIDED,
            refused_naming(what.as_str(), (tenant, unread), why),
        )));
    }
    let mut done = DeployOutcome::new(None, Operation::Delete);
    done.id_change = Some(IdChange::Keep);
    done.warnings
        .push(kept_undeleted(what.as_str(), tenant, why));
    done.events.push(rule_event(RULE_KEPT, id));
    proof! {
        assert(done.events@[0].name@ == RULE_KEPT@);
        reveal_strlit("sysdig_rule_kept");
        reveal_strlit("rule_gone");
        assert(RULE_KEPT@.len() != RULE_GONE@.len());
    }
    Ok(done)
}

/// What was not sent, for a message.
#[verus_verify(external_body)]
fn unsent(rule: &str, id: &str) -> String {
    format!("nothing was sent: {rule} {id}")
}

/// The failure *code*, saying *message* ([`DeployFailure::new`]).
#[verus_spec(r => ensures r.code == code, r.message == message, r.status is None, r.fields@.len() == 0)]
pub(crate) fn failure(code: &'static str, message: String) -> DeployFailure {
    DeployFailure {
        code,
        message,
        status: None,
        fields: Vec::new(),
    }
}

/// The event *name* of the rule *id*, its `rule_id`.
#[verus_spec(r => ensures names_rule(r, name@, id@))]
pub(crate) fn rule_event(name: &str, id: &str) -> DeployEvent {
    let fields = vec![("rule_id".to_owned(), id.to_owned())];
    DeployEvent {
        name: name.to_owned(),
        fields,
    }
}

/// [`refused_delete`], and *unread*, what does not read, when that is why.
#[verus_verify(external_body)]
pub(crate) fn refused_naming(
    what: &str,
    (tenant, unread): (&str, Option<&str>),
    why: Refusal,
) -> String {
    let message = refused_delete(what, tenant, why);
    match unread.filter(|_| why == Refusal::OthersUnread) {
        Some(unread) => format!("{message} {unread}. Repair or remove it, then deploy again."),
        None => message,
    }
}

/// The code of a delete that was not sent because deployment state does not
/// say whose the rule is.
#[verus_verify]
pub(crate) const DELETE_UNDECIDED: &str = "deployment_state_delete_undecided";

/// Whether a refusal is for want of an answer, not because the rule is to stay.
#[verus_spec(r => ensures r == (why is Unidentified || why is OtherRule || why is OthersUnread))]
pub(crate) const fn undecided(why: Refusal) -> bool {
    matches!(
        why,
        Refusal::Unidentified | Refusal::OtherRule | Refusal::OthersUnread
    )
}

/// The event of a rule to disable or delete that row 3c kept, nothing written
/// for it (deployment-state, Deploy decisions): `opentide deploy` reports its
/// row as kept.
#[verus_verify]
pub const RULE_KEPT: &str = "sysdig_rule_kept";

/// The warning of a rule of this change another open change also holds: left
/// to it when the block is back under the shard rule's name, and not replaced
/// when the block is renamed again (sysdig-1.1 1.28 and 1.29).
#[verus_verify]
pub const RULE_SHARED: &str = "sysdig_rule_shared";

/// How many `DELETE`s a deploy sends a SentinelOne rule the console still
/// lists after a `200` that matched it
/// (`sentinel_one::deploy::remove`), and how many
/// times a CrowdStrike deploy reads a rule the tenant lists as being deleted
/// ([`crate::crowdstrike::Session::delete_detection_rule`]) (#3849). A rule
/// still listed after them fails and keeps its id: the next run sends its
/// `DELETE` again.
#[verus_verify]
pub const DELETE_PASSES: usize = 3;

/// The event of a deploy that wrote nothing: the tenant already held the
/// rule as the request has it, in every field the request sends
/// ([`DeployOutcome::unchanged`], #1711).
#[verus_verify]
pub const RULE_UNCHANGED: &str = "rule_unchanged";

/// Something a deploy did, as an event: its name (`sysdig_rule_created`)
/// and the fields it is logged with, in order (`rule_id`).
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DeployEvent {
    /// The event's name, as `opentide deploy` logs it.
    pub name: String,
    /// Its fields, in order.
    pub fields: Vec<(String, String)>,
}

impl DeployEvent {
    /// The event `name`, with no fields.
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            fields: Vec::new(),
        }
    }

    /// The same event with the field `key` set to `value` (after the fields
    /// it has).
    #[must_use]
    pub fn with_field(mut self, key: impl Into<String>, value: impl Into<String>) -> Self {
        self.fields.push((key.into(), value.into()));
        self
    }
}

/// A warning a deploy raised: the rule is deployed, with something to check.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DeployWarning {
    /// The event `opentide deploy` logs it as (`sysdig_rule_recreated`,
    /// `graylog_query_warning`).
    pub code: String,
    /// What happened.
    pub message: String,
    /// Whether it raises the run's warnings (`opentide deploy` ends with its
    /// warnings exit code). A warning that
    /// only says what was done (`splunk_alert_deleted`) is logged as one
    /// without raising them.
    pub raised: bool,
}

impl DeployWarning {
    /// The warning `code`, saying `message`, which raises the run's warnings.
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            raised: true,
        }
    }

    /// The same warning, logged without raising the run's warnings.
    #[must_use]
    pub fn unraised(mut self) -> Self {
        self.raised = false;
        self
    }
}

/// What a failed deploy stops.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DeployScope {
    /// The rule failed (the tenant refused it, or answered for it in a way
    /// opentide cannot read): the tenant's other rules can still deploy.
    Rule,
    /// The tenant cannot take any rule (unreachable, refused credentials, a
    /// setup it cannot use): its other rules would fail the same way.
    Tenant,
}

/// Why a deploy failed, as data: a stable code, the message, the HTTP
/// status when the tenant answered with one, and the fields that locate it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DeployFailure {
    /// A stable code (`tenant_refused`, `tenant_unreachable`, or the
    /// platform's own, such as `sentinel_one_rule_not_found`).
    pub code: &'static str,
    /// What failed, in words; it names the tenant, never a credential.
    pub message: String,
    /// The HTTP status the tenant answered with, when it answered.
    pub status: Option<u16>,
    /// What locates the failure (`platform`, `tenant`, `address`, the
    /// vendor's `detail`), in order.
    pub fields: Vec<(String, String)>,
}

impl DeployFailure {
    /// The failure `code`, saying `message`, with no status or fields.
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            status: None,
            fields: Vec::new(),
        }
    }

    /// The same failure, with the HTTP `status` the tenant answered.
    #[must_use]
    pub fn with_status(mut self, status: u16) -> Self {
        self.status = Some(status);
        self
    }

    /// The same failure, with the field `key` set to `value` (after the
    /// fields it has).
    #[must_use]
    pub fn with_field(mut self, key: impl Into<String>, value: impl Into<String>) -> Self {
        self.fields.push((key.into(), value.into()));
        self
    }

    /// The value of the field `key`.
    pub fn field(&self, key: &str) -> Option<&str> {
        self.fields
            .iter()
            .find(|(name, _)| name == key)
            .map(|(_, value)| value.as_str())
    }
}

/// A deploy that failed: a rule's failure as much as a tenant's. A
/// [`Deployer`] never reports a failed rule as a [`DeployOutcome`].
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, thiserror::Error)]
#[error("{}", failure.message)]
#[non_exhaustive]
pub struct DeployError {
    /// What the failure stops: the rule, or every rule of the tenant.
    pub scope: DeployScope,
    /// Why, as data.
    pub failure: DeployFailure,
    /// The connector error it came from, when it came from one (an
    /// interrupt is [`ConnectorError::Cancelled`]); boxed, to keep the error
    /// small.
    pub connector: Option<Box<ConnectorError>>,
    /// What the deploy did before it failed, when it did something the
    /// caller must keep: its `remote_id` is an id the tenant gave the rule,
    /// which the caller records in its deployment state (a Sysdig rule
    /// created, then refused its runtime policies), or `None` when there is
    /// none to record; its warnings and events are those raised before the
    /// failure. `None` when the failure left nothing to keep. Sysdig fills
    /// it; the other platforms do as their deploy moves onto their
    /// `Deployer`.
    pub partial: Option<Box<DeployOutcome>>,
    /// The rule's further failures, in order, when one deploy failed more
    /// than once (a Google SecOps rule under a DISABLEMENT whose text could
    /// not be written, then `google_secops_deployment_failed`); `failure` is
    /// the first. Empty for most failures.
    pub more: Vec<DeployFailure>,
}

#[verus_verify]
impl DeployError {
    /// A rule's failure.
    #[verus_spec(r => ensures r.failure == failure, r.scope is Rule, r.partial is None)]
    pub fn rule(failure: DeployFailure) -> Self {
        Self {
            scope: DeployScope::Rule,
            failure,
            connector: None,
            partial: None,
            more: Vec::new(),
        }
    }

    /// The same failure, after the deploy did *partial*
    /// ([`DeployError::partial`]): nothing is kept when it carries no id,
    /// warning or event. A partial carries no `IdChange`: its state is read
    /// from its `remote_id` alone, so the intent the connector built its
    /// outcome with is dropped here, once for every connector (#2939).
    #[must_use]
    #[verus_spec(r =>
        ensures
            keeps(partial_of(r), partial),
            r == (Self { partial: r.partial, ..self }),
    )]
    pub fn with_partial(mut self, mut partial: DeployOutcome) -> Self {
        partial.id_change = None;
        let empty = partial.remote_id.is_none()
            && partial.warnings.is_empty()
            && partial.events.is_empty()
            && partial.sysdig.is_none()
            && partial.sysdig_beside.is_none();
        self.partial = if empty { None } else { Some(Box::new(partial)) };
        self
    }
}

impl DeployError {
    /// A tenant's failure: its other rules would fail the same way.
    pub fn tenant(failure: DeployFailure) -> Self {
        Self {
            scope: DeployScope::Tenant,
            failure,
            connector: None,
            partial: None,
            more: Vec::new(),
        }
    }

    /// The same failure, followed by *more* failures of the same rule, after
    /// any it already has ([`DeployError::more`]).
    #[must_use]
    pub fn with_more(mut self, more: impl IntoIterator<Item = DeployFailure>) -> Self {
        self.more.extend(more);
        self
    }

    /// Whether the run was interrupted.
    pub fn is_interrupted(&self) -> bool {
        matches!(self.connector.as_deref(), Some(ConnectorError::Cancelled))
    }

    /// Whether the tenant refused the credential: an HTTP `401`, or a `403`
    /// for a role it refuses, in the connector's words
    /// ([`ConnectorError::refused_credential`]) or the platform's own code
    /// (`authentication_failed`, `<platform>_tenant_unauthorized`, ...). A
    /// rule the tenant refused is not one. What a command reports as
    /// `authentication_failed`.
    pub fn refused_credential(&self) -> bool {
        if let Some(error) = self.connector.as_deref() {
            if error.refused_credential() {
                return true;
            }
            // A sign-in that failed on the tenant's side is no refusal,
            // whatever code the platform gave it.
            if matches!(error, ConnectorError::Authentication { .. }) {
                return false;
            }
        }
        let code = self.failure.code;
        code == "authentication_failed"
            || code == "graylog_tenant_unauthenticated"
            || code == "sentinel_one_unauthorized"
            || code.ends_with("_tenant_unauthorized")
    }

    /// Whether the tenant could not be reached at all (a refused or dropped
    /// connection, DNS, a certificate it is not trusted for, a proxy), in the
    /// connector's words ([`ConnectorError::is_unreachable`]) or the
    /// platform's own code (`tenant_unreachable`,
    /// `<platform>_tenant_unreachable`). A tenant that answered too slowly,
    /// a gateway's error and a network that is not there are not: they stay
    /// what they are, whatever code the platform gave them. What a command
    /// reports as `tenant_unreachable`.
    pub fn is_unreachable(&self) -> bool {
        if let Some(error) = self.connector.as_deref() {
            if error.is_unreachable() {
                return true;
            }
            if matches!(
                error,
                ConnectorError::Timeout { .. }
                    | ConnectorError::Gateway { .. }
                    | ConnectorError::NetworkUnavailable { .. }
            ) {
                return false;
            }
        }
        let code = self.failure.code;
        code == "tenant_unreachable" || code.ends_with("_tenant_unreachable")
    }

    /// The connector error this failure came from; one a [`Deployer`] built
    /// itself is the tenant's refusal, with its message and `detail` field.
    pub fn into_connector(self) -> ConnectorError {
        if let Some(error) = self.connector {
            return *error;
        }
        let field = |key: &str| self.failure.field(key).unwrap_or_default().to_owned();
        ConnectorError::Refused {
            platform: field("platform"),
            tenant: field("tenant"),
            detail: self.failure.field("detail").map(str::to_owned),
            message: self.failure.message,
            status: self.failure.status,
        }
    }
}

/// A [`Deployer`]'s future from one whose failures are connector errors,
/// each converted as [`DeployError::from`] does.
pub fn deploying<'a>(
    future: impl Future<Output = Result<DeployOutcome, ConnectorError>> + Send + 'a,
) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
    Box::pin(async move { future.await.map_err(DeployError::from) })
}

/// [`deploying`] for `request`: a failure that is the request's recreate
/// refusal keeps the refusal's code ([`DeployRequest::refused_recreate`]).
pub fn deploying_for<'a>(
    request: &'a DeployRequest,
    future: impl Future<Output = Result<DeployOutcome, ConnectorError>> + Send + 'a,
) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
    Box::pin(async move {
        future
            .await
            .map_err(|error| request.refused_recreate(DeployError::from(error)))
    })
}

impl From<ConnectorError> for DeployError {
    /// A connector error as a deploy's failure. An answer the tenant
    /// refused or could not give for this rule fails the rule; anything
    /// else (the connection, the credentials, the setup, an interrupt)
    /// fails the tenant.
    fn from(error: ConnectorError) -> Self {
        let (code, scope) = deploy_code(&error);
        let status = match &error {
            ConnectorError::Gateway { status, .. }
            | ConnectorError::Inconclusive { status, .. } => Some(*status),
            _ => None,
        };
        Self {
            scope,
            failure: DeployFailure {
                code,
                message: error.to_string(),
                status,
                fields: located(&error),
            },
            connector: Some(Box::new(error)),
            partial: None,
            more: Vec::new(),
        }
    }
}

/// A tenant's [`ConnectorError`] with the platform's own failure code when
/// the request that raised it names one (`graylog_tenant_unauthorized`,
/// ...). The code travels as data, so a platform never reads it back out of
/// the message; the message is the one users see, with its `code: ` prefix.
#[derive(Debug, thiserror::Error)]
#[error("{error}")]
pub struct CodedError {
    /// The platform's code, or `None` for the connector error's own
    /// ([`DeployError::from`]).
    pub code: Option<&'static str>,
    /// The error, its message unchanged (boxed: the pair stays a small
    /// `Err`).
    pub error: Box<ConnectorError>,
}

impl CodedError {
    /// *error* under the platform's *code*.
    #[must_use]
    pub fn new(code: &'static str, error: ConnectorError) -> Self {
        Self {
            code: Some(code),
            error: Box::new(error),
        }
    }

    /// The tenant's failure: each of its rules would fail the same way, so
    /// it fails the tenant, under the platform's code when there is one,
    /// else as [`DeployError::from`] codes the connector error.
    #[must_use]
    pub fn into_tenant_failure(self) -> DeployError {
        let mut failed = DeployError::from(*self.error);
        failed.scope = DeployScope::Tenant;
        if let Some(code) = self.code {
            failed.failure.code = code;
        }
        failed
    }
}

impl From<ConnectorError> for CodedError {
    /// A connector error no platform code names.
    fn from(error: ConnectorError) -> Self {
        Self {
            code: None,
            error: Box::new(error),
        }
    }
}

impl From<CodedError> for ConnectorError {
    /// The error alone, for a caller that reports the connector error's own
    /// code (a live check, a query, a probe).
    fn from(coded: CodedError) -> Self {
        *coded.error
    }
}

/// A connector error's code (the facade's) and what it stops in a deploy.
fn deploy_code(error: &ConnectorError) -> (&'static str, DeployScope) {
    use DeployScope::{Rule, Tenant};
    match error {
        ConnectorError::Unreachable { .. } => ("tenant_unreachable", Tenant),
        ConnectorError::Timeout { .. } => ("tenant_timeout", Tenant),
        ConnectorError::Answer { .. } => ("tenant_answer_invalid", Rule),
        ConnectorError::Setup { .. } => ("tenant_setup_invalid", Tenant),
        ConnectorError::MissingCredential { .. } => ("credential_unset", Tenant),
        ConnectorError::Crashed { .. } => ("connector_crashed", Tenant),
        ConnectorError::Refused { .. } => ("tenant_refused", Rule),
        ConnectorError::Authentication { .. } => ("authentication_failed", Tenant),
        ConnectorError::Forbidden { .. } => ("authentication_failed", Rule),
        ConnectorError::Unsupported { .. } => ("operation_unsupported", Rule),
        ConnectorError::QueryTimedOut { .. } => ("query_timed_out", Rule),
        ConnectorError::Gateway { .. } => ("tenant_gateway", Tenant),
        ConnectorError::Inconclusive { .. } => ("query_inconclusive", Rule),
        ConnectorError::Cancelled => ("interrupted", Tenant),
        ConnectorError::NetworkUnavailable { .. } => ("network_unavailable", Tenant),
    }
}

/// What locates a connector error: its platform, tenant, and the address,
/// variable or vendor's detail it names (each only when not empty).
fn located(error: &ConnectorError) -> Vec<(String, String)> {
    let (platform, tenant, more): (&str, &str, Option<(&str, &str)>) = match error {
        ConnectorError::Unreachable {
            platform,
            tenant,
            address,
            ..
        }
        | ConnectorError::Answer {
            platform,
            tenant,
            address,
            ..
        }
        | ConnectorError::Timeout {
            platform,
            tenant,
            address,
            ..
        } => (platform, tenant, Some(("address", address))),
        ConnectorError::MissingCredential {
            platform,
            tenant,
            variable,
            ..
        } => (platform, tenant, Some(("variable", variable))),
        ConnectorError::Refused {
            platform,
            tenant,
            detail,
            ..
        }
        | ConnectorError::Authentication {
            platform,
            tenant,
            detail,
            ..
        }
        | ConnectorError::Forbidden {
            platform,
            tenant,
            detail,
            ..
        }
        | ConnectorError::QueryTimedOut {
            platform,
            tenant,
            detail,
            ..
        }
        | ConnectorError::Inconclusive {
            platform,
            tenant,
            detail,
            ..
        } => (
            platform,
            tenant,
            detail.as_deref().map(|detail| ("detail", detail)),
        ),
        ConnectorError::Setup {
            platform, tenant, ..
        }
        | ConnectorError::Crashed {
            platform, tenant, ..
        }
        | ConnectorError::Gateway {
            platform, tenant, ..
        }
        | ConnectorError::Unsupported {
            platform, tenant, ..
        }
        | ConnectorError::NetworkUnavailable { platform, tenant } => (platform, tenant, None),
        ConnectorError::Cancelled => ("", "", None),
    };
    [("platform", platform), ("tenant", tenant)]
        .into_iter()
        .chain(more)
        .filter(|(_, value)| !value.is_empty())
        .map(|(key, value)| (key.to_owned(), value.to_owned()))
        .collect()
}

/// Rows returned when the caller names no limit (`query.models.DEFAULT_LIMIT`).
pub const DEFAULT_LIMIT: usize = 100;
/// The most rows one query returns per tenant: `opentide query --limit` and
/// the SDKs take 1 to this.
pub const MAX_QUERY_LIMIT: usize = 5_000;
/// How long an asynchronous search may run when the caller names no timeout
/// (`query.models.DEFAULT_TIMEOUT`).
pub const DEFAULT_QUERY_TIMEOUT: Duration = Duration::from_secs(120);

/// A UTC interval, `start` inclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeWindow {
    /// Where it starts.
    pub start: jiff::Timestamp,
    /// Where it ends.
    pub end: jiff::Timestamp,
}

impl TimeWindow {
    /// *at* as UTC with milliseconds (truncated) and a `Z`
    /// (`2026-10-26T08:00:00.000Z`).
    pub fn utc_z(at: jiff::Timestamp) -> String {
        let civil = jiff::tz::Offset::UTC.to_datetime(at);
        format!(
            "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}.{:03}Z",
            civil.year(),
            civil.month(),
            civil.day(),
            civil.hour(),
            civil.minute(),
            civil.second(),
            civil.subsec_nanosecond() / 1_000_000
        )
    }

    /// The window's length in whole seconds, at least one (`seconds`):
    /// the crate's verified `window_seconds` of its ends. jiff's timestamps
    /// meet its `requires`: seconds within ±`MAX_EPOCH_SECONDS` (jiff holds
    /// years -9999 to 9999), nanoseconds below a second either way.
    pub fn seconds(&self) -> i64 {
        window_seconds(
            self.start.as_second(),
            self.start.subsec_nanosecond(),
            self.end.as_second(),
            self.end.subsec_nanosecond(),
        )
    }

    /// The minute before *now* (`check_window`): `validate query --live`'s.
    pub fn check(now: jiff::Timestamp) -> Self {
        let start = now
            .checked_sub(jiff::SignedDuration::from_secs(60))
            .unwrap_or(now);
        Self { start, end: now }
    }
}

/// The most seconds a timestamp is from the epoch either way (jiff's range,
/// about 9999 years): far inside what the arithmetic below holds.
#[verus_verify]
#[cfg_attr(
    not(any(verus_keep_ghost, test)),
    expect(
        dead_code,
        reason = "read by `window_seconds`' `requires`, which a normal build erases"
    )
)]
pub(crate) const MAX_EPOCH_SECONDS: i64 = 400_000_000_000;

/// The window from `start` to `end` (each a timestamp's whole seconds and
/// nanoseconds) in whole seconds: its length truncated toward zero, at least
/// one (#2947). Proved: `max(1, (end − start) truncated toward zero)`, with
/// no overflow, for every timestamp jiff holds. The sum of the two
/// differences it replaced lost a second when the window crossed the epoch
/// (`-1.5 s` to `1.5 s` is three seconds, not two).
#[expect(
    clippy::cast_lossless,
    clippy::cast_possible_truncation,
    reason = "Verus reasons about `as`, not `From`; the whole seconds are proved to fit an `i64`"
)]
#[verus_spec(r =>
    requires
        -MAX_EPOCH_SECONDS <= start <= MAX_EPOCH_SECONDS,
        -MAX_EPOCH_SECONDS <= end <= MAX_EPOCH_SECONDS,
        -1_000_000_000 < start_nano < 1_000_000_000,
        -1_000_000_000 < end_nano < 1_000_000_000,
    ensures
        ({
            let length = instant(end, end_nano) - instant(start, start_nano);
            let whole = if length >= 0 {
                length / 1_000_000_000
            } else {
                -((-length) / 1_000_000_000)
            };
            r == if whole < 1 { 1 } else { whole }
        }),
)]
pub(crate) fn window_seconds(start: i64, start_nano: i32, end: i64, end_nano: i32) -> i64 {
    let length = (end as i128 * 1_000_000_000 + end_nano as i128)
        - (start as i128 * 1_000_000_000 + start_nano as i128);
    // Truncated toward zero, as Rust's `/` is; written on the magnitude so
    // the spec reads it without `/`'s rounding rule.
    let whole = if length >= 0 {
        length / 1_000_000_000
    } else {
        -((-length) / 1_000_000_000)
    };
    proof! {
        let bound = 2 * MAX_EPOCH_SECONDS + 2;
        assert(-bound * 1_000_000_000 <= length <= bound * 1_000_000_000) by (nonlinear_arith)
            requires
                length == (end * 1_000_000_000 + end_nano) - (start * 1_000_000_000 + start_nano),
                -MAX_EPOCH_SECONDS <= start <= MAX_EPOCH_SECONDS,
                -MAX_EPOCH_SECONDS <= end <= MAX_EPOCH_SECONDS,
                -1_000_000_000 < start_nano < 1_000_000_000,
                -1_000_000_000 < end_nano < 1_000_000_000,
                bound == 2 * MAX_EPOCH_SECONDS + 2,
        ;
        if length >= 0 {
            assert(length / 1_000_000_000 <= bound) by (nonlinear_arith)
                requires
                    0 <= length <= bound * 1_000_000_000,
            ;
        }
    }
    if whole < 1 { 1 } else { whole as i64 }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A timestamp's whole seconds and its nanoseconds, as jiff gives them: the
/// nanoseconds take the seconds' sign (`-1.5 s` is `-1` and `-500_000_000`).
pub(crate) open spec fn instant(second: i64, nano: i32) -> int {
    second * 1_000_000_000 + nano
}

} // verus!

/// *at* as [`TimeWindow::utc_z`] writes it.
pub fn utc_z(at: jiff::Timestamp) -> String {
    TimeWindow::utc_z(at)
}

/// One query to run or check on one tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryRequest {
    /// The query text.
    pub text: String,
    /// Its language (`kql`, `esql`, `cql`, `telemetry`); empty takes the
    /// platform's first (Elastic's `esql`).
    pub language: String,
    /// The time the search covers.
    pub window: TimeWindow,
    /// The most rows to return; a runner asks for one more, to tell a cut.
    pub limit: usize,
    /// Elastic indices, the HarfangLab telemetry source, the CrowdStrike
    /// repository (`--index`).
    pub index: Vec<String>,
    /// Elastic's data view, when a rule names one instead of indices.
    pub data_view: Option<String>,
    /// How long an asynchronous search may run (`--timeout`).
    pub timeout: Duration,
}

impl QueryRequest {
    /// A request for *text* in *language* over *window*, with the defaults
    /// (`DEFAULT_LIMIT` rows, `DEFAULT_TIMEOUT`, no index).
    pub fn new(text: impl Into<String>, language: impl Into<String>, window: TimeWindow) -> Self {
        Self {
            text: text.into(),
            language: language.into(),
            window,
            limit: DEFAULT_LIMIT,
            index: Vec::new(),
            data_view: None,
            timeout: DEFAULT_QUERY_TIMEOUT,
        }
    }

    /// The same request for one row: a live check's.
    #[must_use]
    pub fn for_check(&self) -> Self {
        Self {
            limit: 1,
            ..self.clone()
        }
    }
}

/// A column of a query's rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryColumn {
    /// Its name (`process.name`).
    pub name: String,
    /// The vendor's type name, verbatim; `None` when the platform names none.
    pub kind: Option<String>,
}

impl QueryColumn {
    /// A column without a type.
    pub fn named(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            kind: None,
        }
    }
}

/// One row: its columns in the order they came (`opentide_compile`'s
/// ordered JSON, since serde_json's map sorts its keys).
pub type Row = opentide_compile::json::Object;

/// Whether a search's answer holds every row it should. There is no default:
/// each runner states it, from its vendor's own signal (`completeness.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Completeness {
    /// The platform gave no sign that rows are missing.
    Complete,
    /// The platform says, or its answer shows, that rows may be missing: why.
    Partial(String),
}

impl Completeness {
    /// Whether no row is known to be missing.
    #[must_use]
    pub fn is_complete(&self) -> bool {
        matches!(self, Self::Complete)
    }

    /// Adds why the answer is partial to *warnings*, once.
    pub(crate) fn warn(self, warnings: &mut Vec<String>) -> Self {
        if let Self::Partial(why) = &self
            && !warnings.contains(why)
        {
            warnings.push(why.clone());
        }
        self
    }
}

/// What a query returned.
#[derive(Clone, Debug, PartialEq)]
pub struct QueryOutcome {
    /// The columns, in order.
    pub columns: Vec<QueryColumn>,
    /// The rows, at most the request's limit.
    pub rows: Vec<Row>,
    /// More rows matched than the limit let through.
    pub truncated: bool,
    /// Whether rows may be missing: the platform stopped early or could not
    /// read everything.
    pub completeness: Completeness,
    /// The platform's reservations about the result.
    pub warnings: Vec<String>,
    /// The platform's id of the search (CrowdStrike's job id).
    pub vendor_query_id: Option<String>,
    /// What was sent, when the runner changed the query (a `head` it added).
    pub sent: Option<String>,
    /// The language the runner used.
    pub language: Option<String>,
}

/// Nested objects as dotted keys (`process.name`), in order; lists and empty
/// objects stay values (`query.models.flatten`).
pub fn flatten(document: &Row) -> Row {
    fn into(flat: &mut Row, document: &Row, prefix: &str) {
        for (key, value) in document {
            let name = format!("{prefix}{key}");
            match value {
                opentide_compile::Json::Object(inner) if !inner.is_empty() => {
                    into(flat, inner, &format!("{name}."));
                }
                _ => {
                    flat.insert(name, value.clone());
                }
            }
        }
    }
    let mut flat = Row::new();
    into(&mut flat, document, "");
    flat
}

/// The union of the rows' keys, in first-seen order, for a platform that
/// names no schema (`query.models.columns_of`).
pub fn columns_of(rows: &[Row]) -> Vec<QueryColumn> {
    let mut seen = std::collections::BTreeSet::new();
    rows.iter()
        .flat_map(|row| row.keys())
        .filter(|name| seen.insert(name.as_str()))
        .map(|name| QueryColumn {
            name: name.clone(),
            kind: None,
        })
        .collect()
}

/// *query* with its `//` comments and string literals blanked
/// (`query.runner.kql_code`): opentide-schema's, which the offline Defender
/// checks read too (#1885).
pub use opentide_schema::objects::platform::microsoft_defender::required_columns::{
    kql_code, quoted_code,
};

/// *query* with `| take limit+1` on a line of its own, unless it already
/// ends in `take` or `limit` (`query.runner.kql_with_limit`), or is a
/// control command (`.show tables`): the engine's parser reads a stage after
/// one as an error (#2798). A control command is the one the parse tree holds,
/// not a text that starts with a dot. It is left as written, a command with
/// stages of its own (`.show tables | where ...`) too: that has rows, and the
/// tenant's own row cap, not this limit, bounds them. A text that does not
/// parse as a command (`print 1; .show tables`) is limited as any query.
///
/// The stage must parse after the text, so the tree decides where it goes
/// (#2981, #2983): a text whose last statement is a `let` has no tabular
/// expression to limit and is left as written (`let x = 5` plus `| take 11`
/// reads as an error), and a `;` that ends the last query, with a comment
/// after it (`T; // done`), is taken out, as a trailing one is, since a pipe
/// after it would start a statement.
pub fn kql_with_limit(query: &str, limit: usize) -> String {
    static TAIL: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    let text = query.trim_end().trim_end_matches(';').trim_end();
    if matches!(
        opentide_kql::lower(text),
        opentide_kql::Hir::ControlCommand { .. }
    ) {
        return text.to_owned();
    }
    let ending = opentide_kql::ending(text);
    if !ending.tabular {
        return text.to_owned();
    }
    let unterminated;
    let text = match ending.semicolon.and_then(|at| text.split_at_checked(at)) {
        Some((before, after)) => {
            unterminated = format!("{before}{}", after.strip_prefix(';').unwrap_or(after));
            unterminated.as_str()
        }
        None => text,
    };
    let ends_in_take = TAIL
        .get_or_init(|| regex::Regex::new(r"(?i)\|\s*(?:take|limit)\s+\d+\s*$").ok())
        .as_ref()
        .is_some_and(|tail| tail.is_match(kql_code(text).trim_end()));
    if ends_in_take {
        return text.to_owned();
    }
    format!("{text}\n| take {}", limit.saturating_add(1))
}

/// What a live check learns from a tenant that accepted a query, with what
/// the platform's validator's `inspect` adds. A refusal is an error instead: [`ConnectorError::Refused`], or
/// [`ConnectorError::QueryTimedOut`] for a search that outlived the check
/// timeout.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct LiveCheck {
    /// The search's answer, when the check ran one (Defender's required
    /// columns are read from its columns).
    pub result: Option<QueryOutcome>,
    /// Why validation fails the query although the tenant accepted it
    /// (Defender's custom-detection columns).
    pub errors: Vec<String>,
    /// The tenant's reservations about the verdict.
    pub warnings: Vec<String>,
}

/// Deploys rules.
pub trait Deployer: Send + Sync {
    /// Makes the tenant ready, once, before its first rule: resolves the
    /// credentials and settings a deploy reads, and signs in where the
    /// platform has a sign-in of its own. It sends nothing but that sign-in,
    /// which the first [`deploy`](Self::deploy) then reuses, so a deploy's
    /// requests are the same with or without it. A failure here is the
    /// tenant's, before any rule was sent: `opentide deploy` reports each of
    /// its rules `not attempted` (#1701). By default, nothing to resolve.
    ///
    /// # Errors
    ///
    /// A [`DeployError`] of scope [`DeployScope::Tenant`]: a credential's
    /// variable unset ([`ConnectorError::MissingCredential`]), a setup value
    /// that cannot be used, a sign-in refused or never answered.
    fn open<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        let _ = cx;
        Box::pin(async { Ok(()) })
    }

    /// [`open`](Self::open), and what the platform reads of the tenant once
    /// for the rules that follow: the [`TenantState`] the caller hands back on
    /// each [`DeployRequest`], and reads where it compiles for it. By default
    /// the platform reads nothing, and the state is none. A platform that does
    /// read something (Graylog's version, one `GET` before any rule) fails the
    /// tenant here as it would fail it at its first rule, before any rule is
    /// sent.
    ///
    /// # Errors
    ///
    /// As [`open`](Self::open), and the failure of the read.
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<TenantState, DeployError>> {
        Box::pin(async move { self.open(cx).await.map(|()| TenantState::none()) })
    }

    /// Applies *request* to the tenant.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>>;

    /// Deletes a pull request's staging copy, *request*, once the platform
    /// has made the remote half of the ownership check (`opentide deploy
    /// retire-staging`, deployment-state "The ownership check"): the rule
    /// read by its id carries the marker of the rule it was deployed for,
    /// unless *request* is a `displaced` id ([`StagedDelete::displaced`],
    /// whose shard proved it), and passes the platform's other checks (not
    /// vendor-managed, of the kind it was deployed as). A rule the read does
    /// not find counts as deleted ([`Retired::Gone`]); one that fails a check
    /// is left ([`Retired::Left`]). It acts on exactly the id passed; an id
    /// not in the platform's canonical form is [`Retired::Left`].
    ///
    /// **The caller makes the rest of the check first**, and calls this only
    /// for an id it passed: no shard, no other record's binding and no
    /// `displaced` or `duplicates` entry binds it, and the `RELEASE`-tenant
    /// guard does not protect it (`opentide_workspace::state::retire`).
    /// [`Retired::Deleted`] proves only that the rule carried the marker:
    /// production's own copy carries it too, once production adopted it.
    /// The caller also begins each tenant ([`Deployer::begin`]) before its
    /// first retirement, so a platform that lists the tenant once a run
    /// lists it afresh.
    ///
    /// By default the platform cannot make the check: [`Retired::Unavailable`],
    /// so nothing is deleted and the caller keeps the entry for a later run
    /// (deployment-state 1.27). A platform that can, says so by implementing
    /// this.
    ///
    /// # Errors
    ///
    /// The delete the vendor refused, or an answer that cannot be read (a
    /// rule's failure: the caller keeps the entry, `staging_retire_failed`),
    /// or the tenant's failure, which stops the tenant.
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        let _ = (cx, request);
        Box::pin(async { Ok(Retired::Unavailable) })
    }

    /// Whether [`Deployer::retire_staged`] makes the ownership check on this
    /// platform: `false` by default, when it only answers
    /// [`Retired::Unavailable`]. `opentide deploy retire-staging` connects to
    /// no tenant of a platform that cannot, and keeps its entries.
    fn retires_staged(&self) -> bool {
        false
    }
}

/// A pull request's staging copy that `opentide deploy retire-staging`
/// deletes ([`Deployer::retire_staged`]). Its fields are read through its
/// accessors: whether the marker is required is set only by the
/// constructor that names a `displaced` id.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StagedDelete {
    id: String,
    uuid: String,
    marker_required: bool,
    name: Option<String>,
    tuning: bool,
    production_yara: bool,
    named_files: Vec<String>,
}

impl StagedDelete {
    /// The copy *id* of the rule *uuid*, which must carry its marker: a
    /// binding or a `duplicates` entry.
    pub fn new(id: impl Into<String>, uuid: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            uuid: uuid.into(),
            marker_required: true,
            name: None,
            tuning: false,
            production_yara: false,
            named_files: Vec::new(),
        }
    }

    /// The copy *id* of the rule *uuid* that the record lists under
    /// `displaced`, deleted without the marker check: the shard it came from
    /// proved it this rule's. For that id only, which the caller vouches
    /// for; never for a binding or a `duplicates` entry.
    pub fn displaced(id: impl Into<String>, uuid: impl Into<String>) -> Self {
        Self {
            marker_required: false,
            ..Self::new(id, uuid)
        }
    }

    /// The same copy, deployed under the name *name*: what its binding
    /// records (Sysdig's). A platform that checks a name leaves a copy whose
    /// name is not known.
    #[must_use]
    pub fn named(mut self, name: impl Into<String>) -> Self {
        self.name = Some(name.into());
        self
    }

    /// The same copy, a tuning when *tuning* (Sysdig's: a rule appended to
    /// another, which carries no marker), as its binding records.
    #[must_use]
    pub fn tuning(mut self, tuning: bool) -> Self {
        self.tuning = tuning;
        self
    }

    /// The same copy, of a rule the default-branch tip deploys to the tenant
    /// as a YARA file when *deploys* (HarfangLab's, harfanglab-1.0 1.28): a
    /// file carrying the rule's marker is then production's, never this
    /// copy's.
    #[must_use]
    pub fn production_yara(mut self, deploys: bool) -> Self {
        self.production_yara = deploys;
        self
    }

    /// The same copy, of a rule whose YARA files under *ids* the deployment
    /// state names by their own ids on the tenant (HarfangLab's, harfanglab-1.0
    /// 1.45): none of them is what a value that is the rule's UUID stands for.
    #[must_use]
    pub fn named_files(mut self, ids: Vec<String>) -> Self {
        self.named_files = ids;
        self
    }

    /// Whether deployment state names the YARA file *id* by that id
    /// ([`named_files`](Self::named_files)).
    #[must_use]
    pub fn names_file(&self, id: &str) -> bool {
        self.named_files.iter().any(|named| named == id)
    }

    /// The platform's id of the copy (a derived platform's address).
    #[must_use]
    pub fn id(&self) -> &str {
        &self.id
    }

    /// The UUID of the rule it was deployed for: the marker it must carry.
    #[must_use]
    pub fn uuid(&self) -> &str {
        &self.uuid
    }

    /// What the delete of the copy is decided on: the caller read its facts
    /// (`state::retire`) before it named the copy.
    #[expect(
        clippy::unused_self,
        reason = "the copy carries its clearance once state::retire hands it over (#4756)"
    )]
    pub(crate) fn cleared(&self) -> Clearance {
        Clearance::decided_by_cleanup()
    }

    /// The permit to delete the copy, for a connector that has read it and
    /// proved it the rule's; else it is left, *what* (as a sentence begins
    /// with it) saying which.
    pub(crate) fn permit(&self, what: &str, tenant: &str) -> Result<DeletePermit, Retired> {
        self.cleared()
            .permit(&self.id, Identity::Proven)
            .map_err(|why| Retired::Left(refused_delete(what, tenant, why)))
    }

    /// Whether the copy must carry the marker: every id but a `displaced`
    /// one.
    #[must_use]
    pub fn marker_required(&self) -> bool {
        self.marker_required
    }

    /// The name the copy was deployed under, when its binding records one.
    #[must_use]
    pub fn name(&self) -> Option<&str> {
        self.name.as_deref()
    }

    /// Whether the binding records the copy as a tuning.
    #[must_use]
    pub fn is_tuning(&self) -> bool {
        self.tuning
    }

    /// Whether the default-branch tip deploys the rule to the tenant as a
    /// YARA file ([`production_yara`](Self::production_yara)).
    #[must_use]
    pub fn is_production_yara(&self) -> bool {
        self.production_yara
    }
}

/// What [`Deployer::retire_staged`] did with a staging copy.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Retired {
    /// The ownership check held, and the tenant deleted the copy.
    Deleted,
    /// The tenant has no such copy (its read or its delete answered not
    /// found): counted as deleted.
    Gone,
    /// The copy failed a check (it does not carry the marker, it is
    /// vendor-managed, of another kind): left on the tenant. The reason.
    Left(String),
    /// The platform cannot make the ownership check: nothing was asked, the
    /// copy is left and its entry kept (deployment-state 1.27, `ownership
    /// check not available`).
    Unavailable,
}

impl Retired {
    /// This answer, where a [`Retired::Gone`] that followed a `DELETE` whose
    /// earlier copy may have run (*earlier*) is the copy this run deleted.
    #[must_use]
    pub fn deleted_if(self, earlier: bool) -> Self {
        match self {
            Self::Gone if earlier => Self::Deleted,
            other => other,
        }
    }
}

/// [`Deployer::open`]'s future from a resolution whose failures are connector
/// errors: each the tenant's ([`DeployScope::Tenant`]), whatever its kind.
pub fn opening<'a>(
    future: impl Future<Output = Result<(), ConnectorError>> + Send + 'a,
) -> BoxFuture<'a, Result<(), DeployError>> {
    Box::pin(async move {
        future.await.map_err(|error| {
            let mut failed = DeployError::from(error);
            failed.scope = DeployScope::Tenant;
            failed
        })
    })
}

/// Reaches a tenant and writes nothing (`opentide doctor --live`, #1658).
///
/// The check opens the tenant as a deploy does ([`Deployer::open`]: the
/// credentials resolved, the sign-in made where the platform has one), then
/// sends **one** cheap read-only request that needs the credentials, and
/// fails when the tenant refuses it or does not answer. A platform with no
/// such request has no `Prober` ([`Platform::prober`]), never a faked pass.
pub trait Prober: Send + Sync {
    /// Opens the tenant, then makes the platform's one read-only request.
    ///
    /// # Errors
    ///
    /// A [`DeployError`] whose `failure.code` says why: `credential_unset`,
    /// `tenant_setup_invalid`, `tenant_unreachable`, `tenant_timeout`,
    /// `authentication_failed` (the sign-in or the read refused the
    /// credentials), `tenant_refused` (any other non-2xx answer),
    /// `tenant_gateway`.
    fn probe<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>>;

    /// After a [`probe`](Self::probe) that passed, checks what the tenant's
    /// setup names against the tenant, reading only (`doctor --live`):
    /// Sysdig's runtime policies, and, for each event source of `sources`
    /// (the ones the workspace's rules join the tenant's policies by), that
    /// the tenant has a policy of the type it joins. `Ok(None)` (the
    /// default) when the platform has nothing to check beyond the probe; `Ok(Some(findings))`, empty
    /// when every check passed.
    ///
    /// # Errors
    ///
    /// As [`probe`](Self::probe): the read that the checks need failed.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Vec<SetupFinding>>, DeployError>> {
        let _ = (cx, sources);
        Box::pin(async { Ok(None) })
    }
}

/// One finding of [`Prober::audit`]: a tenant setup's value the tenant does
/// not bear out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetupFinding {
    /// Its code (`sysdig_policy_missing`).
    pub code: &'static str,
    /// Whether it is an error, which fails the check; else a warning.
    pub error: bool,
    /// What was found.
    pub message: String,
}

/// The `failure.code` of a probe that found the tenant has **no credentials
/// anywhere** (Google SecOps with no `credentials` key and no Application
/// Default Credentials source): the user holds none, so `doctor --live`
/// skips the tenant instead of failing it. Never a deploy's code.
pub const CREDENTIALS_UNAVAILABLE: &str = "credentials_unavailable";

/// [`Prober::probe`]'s future from one whose failures are connector errors,
/// each the tenant's ([`DeployScope::Tenant`]).
pub fn probing<'a>(
    future: impl Future<Output = Result<(), ConnectorError>> + Send + 'a,
) -> BoxFuture<'a, Result<(), DeployError>> {
    opening(future)
}

/// The verdict of a probe's read-only request on the answer's *status*: a
/// 2xx is the tenant reached; 401 and 403 are the credentials refused
/// ([`ConnectorError::Authentication`]); any other status is a refusal
/// ([`ConnectorError::Refused`]) naming it. *what* says the request in words
/// (`reading the policies`); neither it nor the message holds a credential
/// or the answer's body.
///
/// # Errors
///
/// As above.
pub fn probe_verdict(
    platform: &str,
    tenant: &str,
    what: &str,
    status: u16,
) -> Result<(), ConnectorError> {
    match status {
        200..=299 => Ok(()),
        401 | 403 => Err(ConnectorError::authentication(
            platform,
            tenant,
            Some(status),
            format!("{platform} tenant '{tenant}' refused the credentials ({what}): HTTP {status}"),
        )),
        _ => Err(ConnectorError::refused(
            platform,
            tenant,
            Some(status),
            format!("{platform} tenant '{tenant}' answered HTTP {status} ({what})"),
            None,
        )),
    }
}

/// Checks queries on the tenant (`validate query --live`).
pub trait LiveValidator: Send + Sync {
    /// Checks *request*: by default a search for one row over its window, which
    /// the caller sets to the minute before now ([`TimeWindow::check`]).
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>>;
}

/// Runs queries (`opentide query`). Saves nothing on the tenant.
pub trait QueryRunner: Send + Sync {
    /// Runs *request*. A search the runner stops waiting for (cancellation)
    /// is stopped on the tenant where the API allows it (CrowdStrike).
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>>;
}

/// One finding of a platform's own check of a rule's configuration block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigurationFinding {
    /// Where, inside the block: keys and list indexes as strings.
    pub path: Vec<String>,
    /// One sentence.
    pub message: String,
    /// A warning rather than an error.
    pub warning: bool,
}

/// Checks a rule's `configurations.<platform>` block with the platform's own
/// model: a plugin's (its Python model), since the built-in blocks are the
/// schema's.
pub trait ConfigurationCheck: Send + Sync {
    /// The findings of *block*, the block as JSON; an error when the check
    /// itself could not run.
    fn check(&self, block: &serde_json::Value)
    -> Result<Vec<ConfigurationFinding>, ConnectorError>;
}

/// What `opentide drift` expects of one rule on one tenant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    /// The rule is there, as the compiled body says (enabled or disabled).
    Present,
    /// The rule is gone: its status is a DELETION.
    Absent,
}

/// One rule [`Auditor::audit`] reads back and compares.
#[derive(Clone, Debug, PartialEq)]
pub struct AuditRequest {
    /// The rule's identifier on the platform, as a deploy addresses it (its
    /// UUID, or the vendor id deployment state records).
    pub rule_id: String,
    /// What the rule should be.
    pub expect: Expect,
    /// The rule's status is a DISABLEMENT: it should be there, turned off.
    /// Most bodies say so themselves; Elastic's adds `enabled` at the send.
    pub disabled: bool,
    /// The compiled body for this tenant, as `opentide deploy --dry-run`
    /// shows it; `null` for [`Expect::Absent`].
    pub body: opentide_compile::Json,
    /// What the platform's deploy hands its deployer, where that is more than
    /// the dry run's `body` shows (Carbon Black Cloud's report: the dry run
    /// shows the writes, which name neither the watchlist nor, for a rule to
    /// retire, anything). `None` where the platform does not need it, and where
    /// the compile found none. A report never prints it.
    pub compiled: Option<opentide_compile::Json>,
    /// The rule's `metadata.uuid`, which `opentide drift` always sets: a
    /// platform that finds a rule by its marker looks it up by this uuid
    /// when `rule_id` is not an id the tenant gave (HarfangLab's YARA
    /// files). `None` where the caller has none to give.
    pub uuid: Option<String>,
}

/// What the tenant holds of a rule, against what was expected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuditState {
    /// The tenant holds the rule as a deploy would leave it: the next deploy
    /// sends nothing.
    InSync,
    /// The tenant holds the rule with other values ([`Audit::differences`]).
    Drifted,
    /// The rule should be on the tenant, and is not.
    Missing,
    /// The rule should be gone, and is still on the tenant.
    Lingering,
}

impl AuditState {
    /// Its name, as `--json` prints it.
    pub fn name(self) -> &'static str {
        match self {
            Self::InSync => "in_sync",
            Self::Drifted => "drifted",
            Self::Missing => "missing",
            Self::Lingering => "lingering",
        }
    }
}

/// What the tenant held, unmasked, in the form the comparison used: the
/// input of a write-back toward the repository, which needs the value
/// itself where a [`crate::drift::Difference`] carries it shortened and
/// redacted.
///
/// The form, per object, is the one each difference's `path` resolves in,
/// with two exceptions the write-back knows: a Sysdig membership's
/// `ruleNames` (the body is `{"holds": bool}`, which says whether the policy
/// holds the rule) and a Sysdig rule's `policies` (the policies that hold the
/// rule by hand, which the rule's body does not carry). A Carbon Black report
/// is its IOCs keyed by id; a Falco entry is `{"condition"}` or `{"items"}`; a
/// policy's name is the policy as the tenant answered it.
///
/// It can hold a secret, so it is never printed or serialised: [`Debug`]
/// prints a placeholder, and there is no `Display` and no `Serialize`. The
/// body is reached only through [`Held::json`].
#[derive(Clone, PartialEq)]
pub struct Held(opentide_compile::Json);

impl Held {
    /// The body `json`.
    #[must_use]
    pub const fn new(json: opentide_compile::Json) -> Self {
        Self(json)
    }

    /// The body.
    #[must_use]
    pub const fn json(&self) -> &opentide_compile::Json {
        &self.0
    }
}

impl std::fmt::Debug for Held {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Held(<redacted>)")
    }
}

/// [`Auditor::audit`]'s answer.
#[derive(Clone, Debug, PartialEq)]
pub struct Audit {
    /// The verdict.
    pub state: AuditState,
    /// Each field that differs, for [`AuditState::Drifted`].
    pub differences: Vec<crate::drift::Difference>,
    /// What the tenant held, for [`AuditState::Drifted`]: the body each
    /// difference's path resolves in. Never part of a report.
    pub held: Option<Held>,
    /// The tenant's id of the rule read, when the request named no binding and the platform
    /// found it another way (a HarfangLab YARA file, by its marker); `None` otherwise. A report
    /// names the rule by it (drift.md, "Remote id").
    pub found: Option<String>,
}

impl Audit {
    /// The verdict on the rule the tenant answered (`held`, `None` when it
    /// has none).
    ///
    /// `would_write` is the platform's pure unchanged check, which its deploy calls before it writes
    /// where it reads first (Sentinel `holds`, Elastic `unchanged`,
    /// Datadog `unchanged_check`): `true` when the deploy would write the rule
    /// to `held`. It alone decides between [`AuditState::InSync`] and
    /// [`AuditState::Drifted`]. `explain` lists the fields that differ
    /// ([`crate::drift::diff`] under the platform's profile), and runs only
    /// for a rule the deploy would write: a rule it skips is in sync whatever
    /// the profile would list. A rule the deploy would write and `explain`
    /// finds no field in is still [`AuditState::Drifted`], with no
    /// differences.
    pub fn of(
        expect: Expect,
        held: Option<&opentide_compile::Json>,
        would_write: impl FnOnce(&opentide_compile::Json) -> bool,
        explain: impl FnOnce(&opentide_compile::Json) -> Vec<crate::drift::Difference>,
    ) -> Self {
        let audit = Self::of_without_held(expect, held, would_write, explain);
        let body = held
            .filter(|_| audit.state == AuditState::Drifted)
            .map(|held| Held::new(held.clone()));
        Self {
            held: body,
            ..audit
        }
    }

    /// [`Audit::of`] with no body held, for an audit whose differences name
    /// another form ([`Audit::with_held`] gives it).
    pub fn of_without_held(
        expect: Expect,
        held: Option<&opentide_compile::Json>,
        would_write: impl FnOnce(&opentide_compile::Json) -> bool,
        explain: impl FnOnce(&opentide_compile::Json) -> Vec<crate::drift::Difference>,
    ) -> Self {
        let (state, differences) = match (expect, held) {
            (Expect::Absent, None) => (AuditState::InSync, Vec::new()),
            (Expect::Absent, Some(_)) => (AuditState::Lingering, Vec::new()),
            (Expect::Present, None) => (AuditState::Missing, Vec::new()),
            (Expect::Present, Some(held)) if would_write(held) => {
                (AuditState::Drifted, explain(held))
            }
            (Expect::Present, Some(_)) => (AuditState::InSync, Vec::new()),
        };
        Self {
            found: None,
            state,
            differences,
            held: None,
        }
    }

    /// An audit with no body held.
    #[must_use]
    pub const fn without_held(
        state: AuditState,
        differences: Vec<crate::drift::Difference>,
    ) -> Self {
        Self {
            found: None,
            state,
            differences,
            held: None,
        }
    }

    /// The audit, holding `json` as the body its differences' paths resolve
    /// in where that is not the body the tenant answered (a Carbon Black
    /// report's IOCs keyed by id). Only a drifted audit holds one.
    #[must_use]
    pub fn with_held(mut self, json: opentide_compile::Json) -> Self {
        self.held = (self.state == AuditState::Drifted).then(|| Held::new(json));
        self
    }
}

/// Why a read-back failed: a fixed class and, when the tenant answered, its
/// HTTP status, never the vendor's text or the request's URL (which carry
/// subscription, workspace, project and principal ids; RFC 0024 section 9.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuditError {
    /// What failed.
    pub class: AuditFailure,
    /// The HTTP status the tenant answered, when it did.
    pub status: Option<u16>,
    /// The platform's code for the failure, when its spec names one
    /// (HarfangLab's `harfanglab_rule_duplicated`): the reason a report
    /// prints, in place of the class's.
    pub code: Option<&'static str>,
}

/// The classes of [`AuditError`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuditFailure {
    /// The run was stopped (Ctrl-C).
    Cancelled,
    /// The tenant could not be reached.
    Unreachable,
    /// The tenant sent no complete answer in time.
    Timeout,
    /// The tenant refused the credentials.
    Authentication,
    /// The tenant refused the read.
    Refused,
    /// The tenant answered with a body that could not be read.
    Unreadable,
    /// The tenant answered `404` for something that is not the rule: the
    /// request's route (a space that does not exist, a wrong address).
    Route,
    /// A gateway answered for the tenant, or the tenant failed.
    Unavailable,
    /// A credential of the tenant is not set.
    Credentials,
    /// The tenant's settings cannot be used.
    Setup,
    /// The connector stopped unexpectedly.
    Crashed,
}

impl AuditError {
    /// A failure of `class`, without a status.
    pub const fn new(class: AuditFailure) -> Self {
        Self {
            class,
            status: None,
            code: None,
        }
    }

    /// A failure of `class` with the HTTP `status` the tenant answered.
    pub const fn with_status(class: AuditFailure, status: u16) -> Self {
        Self {
            class,
            status: Some(status),
            code: None,
        }
    }

    /// An `unreadable` read-back the platform names by *code*, its reason
    /// (HarfangLab's lookup by marker: `harfanglab_rule_duplicated`).
    pub const fn coded(code: &'static str) -> Self {
        Self {
            class: AuditFailure::Unreadable,
            status: None,
            code: Some(code),
        }
    }

    /// The reason a report prints: the platform's code when it names one,
    /// else the class and the status, with a fixed message
    /// (`refused (HTTP 403)`).
    pub fn reason(self) -> String {
        if let Some(code) = self.code {
            return code.to_owned();
        }
        let class = match self.class {
            AuditFailure::Cancelled => "interrupted",
            AuditFailure::Unreachable => "tenant unreachable",
            AuditFailure::Timeout => "no answer in time",
            AuditFailure::Authentication => "credentials refused",
            AuditFailure::Refused => "refused",
            AuditFailure::Unreadable => "answer not readable",
            AuditFailure::Route => "tenant route not found",
            AuditFailure::Unavailable => "tenant unavailable",
            AuditFailure::Credentials => "credentials not set",
            AuditFailure::Setup => "tenant setup unusable",
            AuditFailure::Crashed => "read stopped unexpectedly",
        };
        match self.status {
            Some(status) => format!("{class} (HTTP {status})"),
            None => class.to_owned(),
        }
    }

    /// The failure a [`ConnectorError`] is, by its class alone: its text
    /// can carry the tenant's own words.
    pub fn of(error: &ConnectorError) -> Self {
        match error {
            ConnectorError::Cancelled => Self::new(AuditFailure::Cancelled),
            ConnectorError::Unreachable { .. } | ConnectorError::NetworkUnavailable { .. } => {
                Self::new(AuditFailure::Unreachable)
            }
            ConnectorError::Timeout { .. } | ConnectorError::QueryTimedOut { .. } => {
                Self::new(AuditFailure::Timeout)
            }
            ConnectorError::Answer { status, .. } => match *status {
                // An answer that could not be read is classed by its status
                // when it is an error status (a sign-in answered `503` is an
                // unavailable tenant); a `2xx` stays unreadable.
                Some(status) => Self::answered(status),
                None => Self::new(AuditFailure::Unreadable),
            },
            ConnectorError::MissingCredential { .. } => Self::new(AuditFailure::Credentials),
            ConnectorError::Setup { .. } => Self::new(AuditFailure::Setup),
            ConnectorError::Authentication { status, .. } => match *status {
                // A rate-limited or failing sign-in is never bad credentials.
                Some(status) if crate::error::is_inconclusive(status) => Self::answered(status),
                // A success carries no refusal's status.
                Some(status) if !(200..300).contains(&status) => {
                    Self::with_status(AuditFailure::Authentication, status)
                }
                _ => Self::new(AuditFailure::Authentication),
            },
            // A privilege the credential lacks is always an HTTP `403`.
            ConnectorError::Forbidden { .. } => {
                Self::with_status(AuditFailure::Authentication, 403)
            }
            ConnectorError::Unsupported { .. } => Self::new(AuditFailure::Refused),
            ConnectorError::Gateway { status, .. }
            | ConnectorError::Inconclusive { status, .. } => {
                Self::with_status(AuditFailure::Unavailable, *status)
            }
            ConnectorError::Refused { status, .. } => match *status {
                // A refusal after a `404` the platform did not take for the
                // rule's own "not found": the read's route (a space, an app,
                // a path that does not exist).
                Some(404) => Self::with_status(AuditFailure::Route, 404),
                // A success carries no refusal's status.
                Some(status) if !(200..300).contains(&status) => Self::answered(status),
                _ => Self::new(AuditFailure::Refused),
            },
            ConnectorError::Crashed { .. } => Self::new(AuditFailure::Crashed),
        }
    }

    /// Whether the failure is the tenant's, not the rule's: every other read of
    /// the tenant would fail alike, so a run reads no more of it. A refusal of
    /// one read, an unreadable answer and a crash are the rule's.
    pub const fn stops_the_tenant(self) -> bool {
        matches!(
            self.class,
            AuditFailure::Unreachable
                | AuditFailure::Timeout
                | AuditFailure::Authentication
                | AuditFailure::Credentials
                | AuditFailure::Setup
                | AuditFailure::Route
        )
    }

    /// A tenant's answer of `status` to the read: a `2xx` that could not be
    /// read, `401` and `403` are refused credentials, a 5xx, a `408` or a `429`
    /// (the answers [`crate::error::is_inconclusive`] names) an unavailable
    /// tenant, anything else a refusal.
    pub const fn answered(status: u16) -> Self {
        match status {
            200..=299 => Self::with_status(AuditFailure::Unreadable, status),
            401 | 403 => Self::with_status(AuditFailure::Authentication, status),
            500..=599 | 408 | 429 => Self::with_status(AuditFailure::Unavailable, status),
            _ => Self::with_status(AuditFailure::Refused, status),
        }
    }
}

impl From<ConnectorError> for AuditError {
    fn from(error: ConnectorError) -> Self {
        Self::of(&error)
    }
}

/// Reads a rule back from the tenant and compares it with the body a deploy
/// would send (`opentide drift`). It writes nothing: only the reads a
/// deploy makes before it writes. A platform whose API cannot read a rule
/// back has no `Auditor` ([`Platform::auditor`]), never a faked pass.
pub trait Auditor: Send + Sync {
    /// Called once for each auditor before a run reads any tenant. An auditor
    /// that keeps what it read of a tenant for the run (a listing every rule
    /// is looked up in) forgets it here, so that a connector used for a second
    /// run never answers with the first run's reads.
    fn begin_run(&self) {}

    /// Reads *request*'s rule on the tenant and compares it.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>>;

    /// [`Auditor::audit`] with what deployment state records beside the
    /// rule's id, for a platform whose verdict needs it (Sysdig: the
    /// policies deploy recorded for the rule, which a disabled rule must
    /// leave). `None` when the state holds no readable record. A platform
    /// that records nothing else reads as `audit` does. `opentide drift`
    /// calls this method for every rule, never `audit`; an implementation
    /// that needs the record overrides it, and `audit` is then its
    /// no-record case.
    fn audit_recorded<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
        recorded: Option<&'a opentide_workspace::state::sysdig::Recorded>,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let _ = recorded;
        self.audit(cx, request)
    }

    /// The codes that qualify *request*'s finding beside its verdict, information and never
    /// drift (HarfangLab's `harfanglab_rule_leftover`), from a read of their own that `opentide
    /// drift` makes after a verdict. None by default; a read that fails gives none.
    fn notes<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Vec<&'static str>> {
        let _ = (cx, request);
        Box::pin(async { Vec::new() })
    }

    /// Whether the auditor reads [`AuditRequest::compiled`], the body the
    /// platform's deploy hands its deployer, beside the dry run's `body`.
    /// `false` unless the dry run's body is not enough to read the rule back
    /// with (Carbon Black Cloud's shows the writes, which name no watchlist).
    fn wants_compiled(&self) -> bool {
        false
    }
}

/// One object of a kind other than a rule that [`KindAuditor::audit_kind`]
/// reads back and compares (`opentide drift --kind`). The input is the
/// kind's own expectation, shaped by the platform's constructor for it
/// (`sysdig::kinds`).
#[derive(Clone, Debug, PartialEq)]
pub struct KindRequest {
    /// The kind (`sysdig_policy_name`).
    pub kind: &'static str,
    /// The object's identifier on the platform, as deployment state records
    /// it; `None` for a kind named by something else.
    pub remote_id: Option<String>,
    /// What the repository expects of it.
    pub input: opentide_compile::Json,
}

/// What [`KindAuditor::audit_kind`] found of one object.
#[derive(Clone, Debug, PartialEq)]
pub struct KindFinding {
    /// The object's key, as a report names it.
    pub key: opentide_compile::Json,
    /// The id the tenant was asked for, when the key has none of its own.
    pub remote_id: Option<String>,
    /// The verdict and the differences.
    pub audit: Audit,
    /// The codes that qualify the finding (`sysdig_policy_unrecorded`), which
    /// are information, not drift.
    pub notes: Vec<&'static str>,
}

/// Reads the objects of a platform's other kinds back and compares them
/// (`opentide drift`). Like [`Auditor`], it writes nothing. A platform
/// registers a kind here only with its parity fixtures.
pub trait KindAuditor: Send + Sync {
    /// Reads *request*'s object on the tenant, and any other it finds by the
    /// same read: one request can answer several objects (a rule's
    /// memberships, one per policy).
    fn audit_kind<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a KindRequest,
    ) -> BoxFuture<'a, Result<Vec<KindFinding>, AuditError>>;
}

/// A platform and what it can do.
pub trait Platform: Send + Sync {
    /// Its identifier (`sentinel`, `elastic`, a plugin's entry-point name).
    fn id(&self) -> &str;
    /// Its deployer; `None` where the platform cannot deploy.
    fn deployer(&self) -> Option<&dyn Deployer> {
        None
    }
    /// Its connectivity check (`opentide doctor --live`); `None` where no
    /// read-only request can show the credentials work.
    fn prober(&self) -> Option<&dyn Prober> {
        None
    }
    /// Its live validator; `None` where the API cannot check a query
    /// (`supported: false`, never a faked validation).
    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        None
    }
    /// Its query runner (`opentide query`); `None` where the platform runs no
    /// queries.
    fn query_runner(&self) -> Option<&dyn QueryRunner> {
        None
    }
    /// Its read-back of a deployed rule (`opentide drift`); `None` where
    /// no read of a rule is implemented (`supported: false`).
    fn auditor(&self) -> Option<&dyn Auditor> {
        None
    }
    /// Its read-only backtester (`opentide backtest`); `None` where no
    /// backtester is implemented (`unsupported`, never a count). An extension
    /// point the facade does not yet promise: its types live in modules that
    /// are hidden from the documentation.
    #[doc(hidden)]
    fn backtester(&self) -> Option<&dyn crate::backtest::Backtester> {
        None
    }
    /// Its alert store, which `opentide backtest --calibrate` counts the real
    /// alerts of a deployed rule in; `None` where none is read. An extension
    /// point the facade does not yet promise, as [`Platform::backtester`] is.
    #[doc(hidden)]
    fn alert_store(&self) -> Option<&dyn crate::backtest::AlertStore> {
        None
    }
    /// Its read-back of the objects that are not rules; `None` where only
    /// rules are read back.
    fn kind_auditor(&self) -> Option<&dyn KindAuditor> {
        None
    }
    /// Its check of a rule's configuration block; `None` for a built-in
    /// platform, whose block the schema checks.
    fn configuration_check(&self) -> Option<&dyn ConfigurationCheck> {
        None
    }
    /// Whether it is a plugin (an `opentide.platforms` entry point), not one
    /// of the built-in platforms.
    fn is_plugin(&self) -> bool {
        false
    }
    /// Whether its deployer looks a rule up by its opentide marker before it
    /// creates one ([`DeployRequest::adopt`], #4228). `false` unless the
    /// connector says so, next to the lookup it wires
    /// ([`crate::deploy::adopt::deploy`]), and on a built-in platform exactly
    /// when its registry row says `adopts_by_marker`. Read through [`adopts`],
    /// which never lets a plugin adopt. An
    /// extension point the facade does not yet promise, as
    /// [`Platform::backtester`] is.
    #[doc(hidden)]
    fn adopts_by_marker(&self) -> bool {
        false
    }
}

/// Whether a deploy to *platform* adopts by marker (#4228): its connector
/// declares the lookup ([`Platform::adopts_by_marker`]), and it is not a
/// plugin, whatever a plugin declares. A built-in connector declares it
/// exactly when its registry row says `adopts_by_marker` (the row the dry run
/// reads), which a test of every built-in platform holds: a row turned on
/// without the connector's lookup fails it.
pub fn adopts(platform: &dyn Platform) -> bool {
    !platform.is_plugin() && platform.adopts_by_marker()
}

/// The platforms a run knows: the built-in ones, then any registered.
#[derive(Default)]
pub struct Registry {
    platforms: Vec<Box<dyn Platform>>,
}

impl std::fmt::Debug for Registry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list()
            .entries(self.platforms.iter().map(|platform| platform.id()))
            .finish()
    }
}

/// Why [`Registry::register`] refuses a platform: its text is a plugin's load
/// failure ([`crate::plugin::PluginError`]).
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("platform {id} is already registered")]
pub struct AlreadyRegistered {
    /// The identifier a platform of the registry already has.
    pub id: String,
}

impl Registry {
    /// An empty registry.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds *platform*. A second platform with an identifier already
    /// registered is refused: a plugin cannot replace a built-in platform.
    ///
    /// # Errors
    ///
    /// [`AlreadyRegistered`], naming the identifier.
    pub fn register(&mut self, platform: Box<dyn Platform>) -> Result<(), AlreadyRegistered> {
        if self.get(platform.id()).is_some() {
            return Err(AlreadyRegistered {
                id: platform.id().to_owned(),
            });
        }
        self.platforms.push(platform);
        Ok(())
    }

    /// The platform *id*.
    pub fn get(&self, id: &str) -> Option<&dyn Platform> {
        self.platforms
            .iter()
            .find(|platform| platform.id() == id)
            .map(AsRef::as_ref)
    }

    /// Every platform's identifier, in registration order.
    pub fn ids(&self) -> Vec<&str> {
        self.platforms
            .iter()
            .map(|platform| platform.id())
            .collect()
    }
}

#[cfg(test)]
mod adopts_tests {
    use super::{Platform, adopts};

    struct Declared {
        plugin: bool,
        lookup: bool,
    }

    impl Platform for Declared {
        fn id(&self) -> &'static str {
            "sentinel_one"
        }
        fn is_plugin(&self) -> bool {
            self.plugin
        }
        fn adopts_by_marker(&self) -> bool {
            self.lookup
        }
    }

    /// A platform adopts only when its connector declares the lookup and it is
    /// not a plugin.
    #[test]
    fn adopting_needs_the_connectors_lookup_and_a_built_in() {
        let declared = |plugin, lookup| Declared { plugin, lookup };
        assert!(adopts(&declared(false, true)));
        assert!(!adopts(&declared(false, false)), "no lookup wired");
        assert!(!adopts(&declared(true, true)), "a plugin never adopts");
        assert!(!adopts(&declared(true, false)));
    }

    /// Every built-in platform's connector declares the lookup exactly when
    /// its registry row adopts: a row turned on without the connector's
    /// lookup, or a lookup without its row, fails here.
    #[test]
    fn each_built_in_connector_declares_the_lookup_its_registry_row_turns_on() {
        let registry = crate::builtin_with(&crate::Environment::default());
        let ids = registry.ids();
        assert_eq!(ids.len(), opentide_schema::platforms::PLATFORMS.len());
        for id in ids {
            let platform = registry.get(id).unwrap();
            assert_eq!(
                platform.adopts_by_marker(),
                opentide_schema::platforms::adopts_by_marker(id),
                "{id}: the connector's lookup and the registry row disagree"
            );
            assert_eq!(adopts(platform), platform.adopts_by_marker(), "{id}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Audit, AuditError, AuditFailure, AuditState, Expect, Held};

    #[test]
    fn a_held_body_is_never_printed() {
        let secret = opentide_compile::Json::parse(r#"{"token": "s3cr3t-held-value"}"#).unwrap();
        let held = Held::new(secret.clone());
        for printed in [format!("{held:?}"), format!("{held:#?}")] {
            assert!(!printed.contains("s3cr3t"), "{printed}");
        }
        // Nor through the audit that carries it.
        let audit = Audit::of(Expect::Present, Some(&secret), |_| true, |_| Vec::new());
        assert_eq!(audit.held.as_ref().map(Held::json), Some(&secret));
        for printed in [format!("{audit:?}"), format!("{audit:#?}")] {
            assert!(!printed.contains("s3cr3t"), "{printed}");
        }
    }

    #[test]
    fn only_a_drifted_audit_holds_the_body() {
        let body = opentide_compile::Json::parse(r#"{"a": 1}"#).unwrap();
        let of = |expect, held: Option<&opentide_compile::Json>, writes: bool| {
            Audit::of(expect, held, move |_| writes, |_| Vec::new())
        };
        assert!(of(Expect::Present, Some(&body), true).held.is_some());
        assert!(of(Expect::Present, Some(&body), false).held.is_none());
        assert!(of(Expect::Present, None, true).held.is_none());
        assert!(of(Expect::Absent, Some(&body), true).held.is_none());
        // `with_held` too: a verdict that is not drift carries no body.
        let synced = Audit::without_held(AuditState::InSync, Vec::new()).with_held(body.clone());
        assert!(synced.held.is_none());
        let drifted = Audit::without_held(AuditState::Drifted, Vec::new()).with_held(body.clone());
        assert_eq!(drifted.held.as_ref().map(Held::json), Some(&body));
    }

    /// A plan's integer policy ids travel as their canonical decimal text.
    #[test]
    fn policy_ids_are_written_as_their_decimal_text() {
        let request = super::DeployRequest::new("1", super::Operation::Create, Vec::new())
            .with_policy_ids([101, 9_223_372_036_854_775_807]);
        assert_eq!(
            request.policies,
            Some(vec!["101".to_owned(), "9223372036854775807".to_owned()])
        );
        let none = super::DeployRequest::new("1", super::Operation::Create, Vec::new())
            .with_policy_ids([]);
        assert_eq!(none.policies, Some(Vec::new()));
    }

    /// A deploy's outcomes are equal when each of what the SDK sees is:
    /// one field that differs, the others equal, makes them unequal; the
    /// crate's own `id_change` note does not.
    #[test]
    fn outcomes_are_equal_field_by_field_and_ignore_the_id_change() {
        use super::{DeployEvent, DeployOutcome, DeployWarning, Operation};
        let base = || {
            let mut outcome = DeployOutcome::new(Some("id-1".to_owned()), Operation::Update);
            outcome.warnings = vec![DeployWarning::new("code", "message")];
            outcome.events = vec![DeployEvent::new("event")];
            outcome
        };
        assert_eq!(base(), base());

        let mut other_id = base();
        other_id.remote_id = Some("id-2".to_owned());
        assert_ne!(base(), other_id);

        let mut other_operation = base();
        other_operation.operation = Operation::Delete;
        assert_ne!(base(), other_operation);

        let mut other_warnings = base();
        other_warnings.warnings = Vec::new();
        assert_ne!(base(), other_warnings);

        let mut other_events = base();
        other_events.events = Vec::new();
        assert_ne!(base(), other_events);

        let mut noted = base();
        noted.id_change = Some(crate::deploy::outcome::IdChange::Forget);
        assert_eq!(base(), noted);
    }

    /// Only a deploy that kept its id, took nothing back and warns of a shared
    /// rule wrote nothing: each of the three alone changes the answer.
    #[test]
    fn a_deploy_waits_only_when_it_kept_its_id_and_released_nothing() {
        use super::{DeployOutcome, DeployWarning, Operation};
        use crate::deploy::outcome::IdChange;
        let shared = crate::sysdig::RULE_SHARED;
        for (change, released, code, waits) in [
            (Some(IdChange::Keep), false, shared, true),
            (Some(IdChange::Keep), true, shared, false),
            (Some(IdChange::Keep), false, "other", false),
            (
                Some(IdChange::Record("43".to_owned())),
                false,
                shared,
                false,
            ),
            (None, false, shared, false),
        ] {
            let case = format!("{change:?} {released} {code}");
            let mut done = DeployOutcome::new(Some("42".to_owned()), Operation::Update);
            done.warnings = vec![DeployWarning::new(code, "why")];
            done.id_change = change;
            done.released = released;
            let why = done.waits().map(|warning| warning.message.as_str());
            assert_eq!(why, waits.then_some("why"), "{case}");
        }
    }

    /// #2947: whole seconds, truncated toward zero, at least one; a window
    /// across the epoch keeps every second (the old sum of differences
    /// gave 2 for `-1.5 s` to `1.5 s`).
    #[test]
    fn a_window_is_its_whole_seconds_and_at_least_one() {
        use super::TimeWindow;
        let at = |text: &str| text.parse::<jiff::Timestamp>().unwrap();
        let window = |start: &str, end: &str| TimeWindow {
            start: at(start),
            end: at(end),
        };
        let cases = [
            ("2026-01-01T00:00:00Z", "2026-01-01T01:00:00Z", 3600),
            ("2026-01-01T00:00:00.5Z", "2026-01-01T00:00:02.2Z", 1),
            ("2026-01-01T00:00:00.2Z", "2026-01-01T00:00:02.5Z", 2),
            ("1969-12-31T23:59:58.5Z", "1970-01-01T00:00:01.5Z", 3),
            ("1969-12-31T23:59:59.5Z", "1970-01-01T00:00:00.5Z", 1),
            ("2026-01-01T00:00:00Z", "2026-01-01T00:00:00Z", 1),
            ("2026-01-01T01:00:00Z", "2026-01-01T00:00:00Z", 1),
        ];
        for (start, end, seconds) in cases {
            assert_eq!(window(start, end).seconds(), seconds, "{start} to {end}");
        }
        // jiff's whole range, within `window_seconds`' bound.
        let (min, max) = (jiff::Timestamp::MIN, jiff::Timestamp::MAX);
        assert!(min.as_second() >= -super::MAX_EPOCH_SECONDS);
        assert!(max.as_second() <= super::MAX_EPOCH_SECONDS);
        let widest = TimeWindow {
            start: min,
            end: max,
        };
        assert_eq!(widest.seconds(), max.as_second() - min.as_second());
    }

    /// A request that crosses a `catch_unwind` (the facade's callers) must
    /// keep doing so with a tenant's state on it (#1954).
    #[test]
    fn a_request_with_a_tenant_state_stays_unwind_safe() {
        fn assert_safe<T: std::panic::UnwindSafe + std::panic::RefUnwindSafe>() {}
        assert_safe::<super::TenantState>();
        assert_safe::<DeployRequest>();
    }

    use super::{
        CodedError, ConnectorError, DeployError, DeployEvent, DeployFailure, DeployOutcome,
        DeployRequest, DeployScope, DeployWarning, Operation, kql_code, kql_with_limit,
    };

    /// The code is the producer's, never read back from the message: a
    /// refusal that quotes a code (a name in Graylog's own answer, say) keeps
    /// the connector error's code, and the message is never touched.
    #[test]
    fn a_tenant_failure_takes_the_code_the_producer_gave() {
        let message = "graylog_version_unsupported: tenant soc runs Graylog \"é😀\"";
        let coded = CodedError::new(
            "graylog_version_unsupported",
            ConnectorError::refused("graylog", "soc", None, message, None),
        )
        .into_tenant_failure();
        assert_eq!(coded.scope, DeployScope::Tenant);
        assert_eq!(coded.failure.code, "graylog_version_unsupported");
        assert_eq!(coded.failure.message, message);

        let quoted = CodedError::from(ConnectorError::refused(
            "graylog", "soc", None, message, None,
        ))
        .into_tenant_failure();
        assert_eq!(quoted.scope, DeployScope::Tenant);
        assert_eq!(quoted.failure.code, "tenant_refused");
        assert_eq!(quoted.failure.message, message);

        let unauthorized = CodedError::from(ConnectorError::authentication(
            "graylog",
            "soc",
            None,
            "graylog_tenant_unauthorized: HTTP 401",
        ));
        assert_eq!(unauthorized.to_string(), unauthorized.error.to_string());
        assert_eq!(
            unauthorized.into_tenant_failure().failure.code,
            "authentication_failed"
        );
    }

    /// A refused credential is a 401 (or a sign-in the tenant refused) or a
    /// 403 for a role, whatever the platform's own code; a rule the tenant
    /// refused, an unreachable tenant and a sign-in that failed on the
    /// tenant's side are not.
    #[test]
    fn a_failure_is_a_refused_credential_by_the_connector_error_or_the_platforms_code() {
        let refused = |error: ConnectorError| DeployError::from(error).refused_credential();
        assert!(refused(ConnectorError::authentication(
            "splunk",
            "soc",
            Some(401),
            "no"
        )));
        assert!(refused(ConnectorError::authentication(
            "splunk", "soc", None, "no"
        )));
        assert!(refused(ConnectorError::forbidden("elastic", "soc", "no")));
        assert!(!refused(ConnectorError::authentication(
            "elastic",
            "soc",
            Some(503),
            "no"
        )));
        assert!(!refused(ConnectorError::authentication(
            "elastic",
            "soc",
            Some(429),
            "no"
        )));
        assert!(!refused(ConnectorError::refused(
            "splunk",
            "soc",
            Some(403),
            "no",
            None
        )));
        assert!(!refused(ConnectorError::refused(
            "splunk",
            "soc",
            Some(400),
            "no",
            None
        )));
        assert!(!refused(ConnectorError::Cancelled));
        // The platform's code replaces the connector's, the refusal stays.
        let coded = CodedError::new(
            "graylog_tenant_unauthorized",
            ConnectorError::authentication("graylog", "soc", Some(401), "no"),
        )
        .into_tenant_failure();
        assert_eq!(coded.failure.code, "graylog_tenant_unauthorized");
        assert!(coded.refused_credential());
        // A failure a deployer built itself, by its code.
        let built = |code| DeployError::tenant(DeployFailure::new(code, "no")).refused_credential();
        assert!(built("sentinel_one_unauthorized"));
        assert!(built("sysdig_tenant_unauthorized"));
        assert!(built("graylog_tenant_unauthenticated"));
        assert!(built("authentication_failed"));
        assert!(!built("sysdig_tenant_unreachable"));
        assert!(!built("graylog_request_failed"));
        assert!(!built("sentinel_one_rule_invalid"));
    }

    /// An unreachable tenant is one whose connection, DNS, certificate or
    /// proxy failed, by the connector error or the platform's own code; a
    /// timeout, a gateway's error, no network and a refusal are not.
    #[test]
    fn a_failure_is_an_unreachable_tenant_by_the_connector_error_or_the_platforms_code() {
        let unreachable = |error: ConnectorError| DeployError::from(error).is_unreachable();
        assert!(unreachable(ConnectorError::Unreachable {
            platform: "splunk".into(),
            tenant: "soc".into(),
            address: "https://splunk.example:8089".into(),
            reason: "connection refused".into(),
        }));
        let timeout = || ConnectorError::Timeout {
            platform: "splunk".into(),
            tenant: "soc".into(),
            address: "https://splunk.example:8089".into(),
            seconds: 30,
        };
        assert!(!unreachable(timeout()));
        assert!(!unreachable(ConnectorError::Gateway {
            platform: "elastic".into(),
            tenant: "soc".into(),
            message: "a gateway answered".into(),
            status: 502,
        }));
        assert!(!unreachable(ConnectorError::NetworkUnavailable {
            platform: "elastic".into(),
            tenant: "soc".into(),
        }));
        assert!(!unreachable(ConnectorError::authentication(
            "splunk",
            "soc",
            Some(401),
            "no"
        )));
        assert!(!unreachable(ConnectorError::refused(
            "splunk", "soc", None, "no", None
        )));
        assert!(!unreachable(ConnectorError::Cancelled));
        // The platform's code replaces the connector's: an unreachable
        // tenant stays one, a timeout stays a timeout.
        let coded = |code, error| CodedError::new(code, error).into_tenant_failure();
        let refused_connection = ConnectorError::Unreachable {
            platform: "graylog".into(),
            tenant: "soc".into(),
            address: "https://graylog.example".into(),
            reason: "connection refused".into(),
        };
        let reached = coded("graylog_tenant_unreachable", refused_connection);
        assert_eq!(reached.failure.code, "graylog_tenant_unreachable");
        assert!(reached.is_unreachable());
        let slow = coded("sysdig_tenant_unreachable", timeout());
        assert_eq!(slow.failure.code, "sysdig_tenant_unreachable");
        assert!(!slow.is_unreachable());
        // A platform whose own code carries no connector error (Bitdefender's
        // no answer is a refusal without a status), or a failure a deployer
        // built itself, by its code.
        let built = |code| DeployError::tenant(DeployFailure::new(code, "no")).is_unreachable();
        assert!(built("tenant_unreachable"));
        assert!(built("sysdig_tenant_unreachable"));
        assert!(built("bitdefender_tenant_unreachable"));
        assert!(built("datadog_tenant_unreachable"));
        assert!(!built("tenant_timeout"));
        assert!(!built("tenant_gateway"));
        assert!(!built("sysdig_tenant_unauthorized"));
        assert!(!built("authentication_failed"));
        assert!(!built("graylog_request_failed"));
        assert!(!built("unreachable"));
    }

    #[test]
    fn a_connector_error_fails_the_rule_or_the_tenant() {
        let refused: DeployError = ConnectorError::refused(
            "splunk",
            "soc",
            None,
            "HTTP 400 for the rule",
            Some("bad".into()),
        )
        .into();
        assert_eq!(refused.scope, DeployScope::Rule);
        assert_eq!(refused.failure.code, "tenant_refused");
        assert_eq!(refused.failure.message, "HTTP 400 for the rule");
        assert_eq!(
            refused.failure.fields,
            [("platform", "splunk"), ("tenant", "soc"), ("detail", "bad")]
                .map(|(key, value)| (key.to_owned(), value.to_owned()))
        );
        let gateway: DeployError = ConnectorError::Gateway {
            platform: "splunk".into(),
            tenant: "soc".into(),
            message: "HTML from the proxy".into(),
            status: 502,
        }
        .into();
        assert_eq!(gateway.scope, DeployScope::Tenant);
        assert_eq!(
            (gateway.failure.code, gateway.failure.status),
            ("tenant_gateway", Some(502))
        );
        let server: DeployError = ConnectorError::inconclusive(
            "sentinel",
            "soc",
            503,
            "Log Analytics answered HTTP 503 on soc",
            Some("Unexpected Error".into()),
        )
        .into();
        assert_eq!(server.scope, DeployScope::Rule);
        assert_eq!(
            (server.failure.code, server.failure.status),
            ("query_inconclusive", Some(503))
        );
        assert_eq!(
            server.failure.fields,
            [
                ("platform", "sentinel"),
                ("tenant", "soc"),
                ("detail", "Unexpected Error")
            ]
            .map(|(key, value)| (key.to_owned(), value.to_owned()))
        );
        let unset: DeployError = ConnectorError::MissingCredential {
            platform: "splunk".into(),
            tenant: "soc".into(),
            key: "token".into(),
            variable: "SPLUNK_TOKEN".into(),
        }
        .into();
        assert_eq!(unset.scope, DeployScope::Tenant);
        assert_eq!(unset.failure.field("variable"), Some("SPLUNK_TOKEN"));
        let interrupted: DeployError = ConnectorError::Cancelled.into();
        assert!(interrupted.is_interrupted());
        assert_eq!(interrupted.failure.fields, Vec::new());
        assert!(matches!(
            interrupted.into_connector(),
            ConnectorError::Cancelled
        ));
    }

    #[test]
    fn a_request_runs_at_its_clock_or_now() {
        let fixed = jiff::Timestamp::from_second(1_700_000_000).unwrap();
        assert_eq!(DeployRequest::delete("r").at(fixed).time(), fixed);
        let before = jiff::Timestamp::now();
        assert!(DeployRequest::delete("r").time() >= before);
    }

    #[test]
    fn a_failure_keeps_what_the_deploy_did_before_it() {
        let created = DeployOutcome::new(Some("43".into()), Operation::Create).with_events(vec![
            DeployEvent::new("sysdig_rule_created").with_field("rule_id", "43"),
        ]);
        let failed = DeployError::from(ConnectorError::refused(
            "sysdig", "soc", None, "HTTP 409", None,
        ))
        .with_partial(created.clone());
        assert_eq!(failed.partial.as_deref(), Some(&created));
        // Nothing to keep is no partial.
        let nothing = DeployError::rule(DeployFailure::new("x", "y"))
            .with_partial(DeployOutcome::new(None, Operation::Update));
        assert_eq!(nothing.partial, None);
        // A recreate refusal keeps what was done before it.
        let recreated =
            DeployOutcome::new(None, Operation::Update).with_warnings(vec![DeployWarning::new(
                "sysdig_rule_missing",
                "the rule was not found",
            )]);
        let request = DeployRequest::new("7", Operation::Update, b"{}".to_vec())
            .refusing_recreate(DeployFailure::new("deployment_state_ignored", "kept out"));
        let refused = request.refused_recreate(
            DeployError::from(ConnectorError::refused(
                "sysdig", "soc", None, "kept out", None,
            ))
            .with_partial(recreated.clone()),
        );
        assert_eq!(refused.failure.code, "deployment_state_ignored");
        assert_eq!(refused.partial.as_deref(), Some(&recreated));
        // The rule's further failures follow the first, through a refusal too.
        let more = vec![DeployFailure::new(
            "google_secops_deployment_failed",
            "HTTP 500",
        )];
        let twice = request.refused_recreate(
            DeployError::from(ConnectorError::refused(
                "sysdig", "soc", None, "kept out", None,
            ))
            .with_more(more.clone()),
        );
        assert_eq!(twice.more, more);
    }

    #[test]
    fn a_recreate_refusal_keeps_its_code_and_only_its_own() {
        let refusal =
            DeployFailure::new("deployment_state_unpersisted", "the new id would be lost");
        let request = DeployRequest::delete("r").refusing_recreate(refusal.clone());
        let refused = request.refused_recreate(
            ConnectorError::refused("sysdig", "soc", None, "the new id would be lost", None).into(),
        );
        assert_eq!(refused.scope, DeployScope::Rule);
        assert_eq!(refused.failure.code, "deployment_state_unpersisted");
        assert_eq!(refused.failure.field("tenant"), Some("soc"));
        let other = request.refused_recreate(
            ConnectorError::refused("sysdig", "soc", None, "HTTP 400", None).into(),
        );
        assert_eq!(other.failure.code, "tenant_refused");
        // A code in front of the message is not the refusal: the platform refuses with the
        // message alone, and the code is read from the refusal, never from the text.
        let coded = request.refused_recreate(
            ConnectorError::refused(
                "exabeam",
                "soc",
                None,
                "exabeam_x: the new id would be lost",
                None,
            )
            .into(),
        );
        assert_eq!(coded.failure.code, "tenant_refused");
        // A tenant's failure is never the rule's refusal, nor does an empty one match.
        let unreachable = request.refused_recreate(
            ConnectorError::Setup {
                platform: "sysdig".into(),
                tenant: "soc".into(),
                message: "the new id would be lost".into(),
            }
            .into(),
        );
        assert_eq!(unreachable.scope, DeployScope::Tenant);
        let empty = DeployRequest::delete("r")
            .refusing_recreate(DeployFailure::new("deployment_state_unpersisted", ""));
        let kept = empty.refused_recreate(ConnectorError::refused("s", "t", None, "", None).into());
        assert_eq!(kept.failure.code, "tenant_refused");
    }

    #[test]
    fn a_deployers_own_failure_reads_back_as_a_refusal() {
        let error = DeployError::rule(
            DeployFailure::new("sentinel_one_rule_not_found", "no such rule")
                .with_status(404)
                .with_field("platform", "sentinel_one")
                .with_field("tenant", "soc")
                .with_field("detail", "Rule 7 not found"),
        );
        assert_eq!(error.to_string(), "no such rule");
        assert!(!error.is_interrupted());
        let ConnectorError::Refused {
            platform,
            tenant,
            message,
            detail,
            status,
        } = error.into_connector()
        else {
            panic!("not a refusal");
        };
        assert_eq!(status, Some(404));
        assert_eq!(
            (
                platform.as_str(),
                tenant.as_str(),
                message.as_str(),
                detail.as_deref()
            ),
            (
                "sentinel_one",
                "soc",
                "no such rule",
                Some("Rule 7 not found")
            )
        );
    }

    #[test]
    fn a_doubled_quote_stays_inside_a_verbatim_string() {
        assert_eq!(
            kql_code(r#"x @"a""b\" y"#),
            format!("x @{} y", " ".repeat(7))
        );
        assert_eq!(
            kql_with_limit(r#"T | where x == @"a""b\" | take 3"#, 10),
            r#"T | where x == @"a""b\" | take 3"#
        );
    }

    #[test]
    fn multi_line_strings_are_blanked_up_to_the_same_chord() {
        assert_eq!(
            kql_code("a ```b//\n~~~c``` d"),
            format!("a {} d", " ".repeat(14))
        );
        assert_eq!(
            kql_code("a ~~~b```c~~~ d"),
            format!("a {} d", " ".repeat(11))
        );
        assert_eq!(kql_code("a ```b"), format!("a {}", " ".repeat(4)));
        assert_eq!(
            kql_with_limit("T | where x == ```| take 3```", 10),
            "T | where x == ```| take 3```\n| take 11"
        );
    }

    /// #2798: `kql_with_limit(".show tables", 10)` wrote `.show tables\n| take 11`,
    /// which the engine's parser rejects ("unexpected input after the query")
    /// though it reads the command: a control command has no rows to limit.
    #[test]
    fn a_control_command_gets_no_limit_stage() {
        for command in [
            ".show tables",
            ".show tables details",
            "  .show tables;  ",
            "// a comment\n.show database schema",
            "let x = 1;\n.show tables",
            ".show tables | where TableName startswith \"x\"",
            ".SHOW tables // | take 3",
        ] {
            let sent = kql_with_limit(command, 10);
            assert_eq!(
                sent,
                command.trim_end().trim_end_matches(';').trim_end(),
                "{command:?}"
            );
            // What was sent reads as the command did.
            assert_eq!(
                opentide_kql::inspect::parse_error_count(&sent),
                opentide_kql::inspect::parse_error_count(command.trim_end().trim_end_matches(';')),
                "{command:?}"
            );
        }
        assert_eq!(opentide_kql::inspect::parse_error_count(".show tables"), 0);
    }

    /// What is not a control command by its tree is limited, whatever its
    /// text holds: a string, a comment and a dot that starts a name.
    #[test]
    fn a_query_that_mentions_a_control_command_still_gets_its_limit() {
        for (query, sent) in [
            (
                "T | where x == \".show tables\"",
                "T | where x == \".show tables\"\n| take 11",
            ),
            ("T // .show tables", "T // .show tables\n| take 11"),
            ("T\n| where x == 1;", "T\n| where x == 1\n| take 11"),
        ] {
            assert_eq!(kql_with_limit(query, 10), sent, "{query:?}");
            assert_eq!(
                opentide_kql::inspect::parse_error_count(sent),
                0,
                "{sent:?}"
            );
        }
        // No command by its tree (a command follows no query): limited as any
        // query, as before, though the engine reads the result as an error.
        assert_eq!(
            kql_with_limit("print 1; .show tables", 10),
            "print 1; .show tables\n| take 11"
        );
    }

    /// #2981: `let x = 5` has no tabular expression, and `| take 11` after it
    /// reads as `expected ;`. It is left as written, a `;` and a comment too.
    #[test]
    fn a_text_ending_in_a_let_is_left_as_written() {
        for (query, kept) in [
            ("let x=5", "let x=5"),
            ("let x=5;", "let x=5"),
            ("let x=_<x", "let x=_<x"),
            ("let x = 5; // done", "let x = 5; // done"),
            ("let t = T | take 5;", "let t = T | take 5"),
        ] {
            let sent = kql_with_limit(query, 10);
            assert_eq!(sent, kept, "{query:?}");
            assert_eq!(kql_with_limit(&sent, 10), sent, "{query:?} again");
        }
        // A query after the lets is limited.
        assert_eq!(
            kql_with_limit("let x = 5; T | where a == x", 10),
            "let x = 5; T | where a == x\n| take 11"
        );
    }

    /// #2983: `S;// c` is a query, a `;` and a comment: a pipe after them
    /// starts a statement (`expected a name`). The `;` is taken out, as a
    /// trailing one is, and the comment stays.
    #[test]
    fn a_semicolon_before_a_trailing_comment_is_taken_out() {
        for (query, sent) in [
            ("S;//", "S//\n| take 11"),
            (
                "SecurityEvent;// | take 5",
                "SecurityEvent// | take 5\n| take 11",
            ),
            ("T ; // done\n", "T  // done\n| take 11"),
            (
                "T | where a == \";\"; // c",
                "T | where a == \";\" // c\n| take 11",
            ),
        ] {
            let written = kql_with_limit(query, 10);
            assert_eq!(written, sent, "{query:?}");
            assert!(
                opentide_kql::ending(&written).semicolon.is_none(),
                "{written:?}"
            );
            assert_eq!(kql_with_limit(&written, 10), written, "{query:?} again");
        }
        // One that already ends in a take keeps it, the `;` gone.
        assert_eq!(kql_with_limit("T | take 5; // c", 10), "T | take 5 // c");
    }

    #[test]
    fn a_block_comment_is_code() {
        // Kusto's comments are `//` only (the Kusto grammar's `KqlTokens.g4`).
        assert_eq!(kql_code("/* T */ U"), "/* T */ U");
    }

    /// A [`crate::drift::Difference`] at `path`, for the verdict tests.
    fn difference(path: &str) -> crate::drift::Difference {
        crate::drift::Difference {
            path: path.into(),
            kind: crate::drift::Kind::Changed,
            expected: None,
            observed: None,
        }
    }

    #[test]
    fn the_verdict_is_the_deploys_check_and_the_profile_only_explains_it() {
        use std::cell::Cell;
        let held = opentide_compile::Json::Bool(true);
        let run = |expect, held: Option<&opentide_compile::Json>, write: bool, found: Vec<_>| {
            let (asked, explained) = (Cell::new(0), Cell::new(0));
            let audit = Audit::of(
                expect,
                held,
                |_| {
                    asked.set(asked.get() + 1);
                    write
                },
                |_| {
                    explained.set(explained.get() + 1);
                    found.clone()
                },
            );
            (audit, asked.get(), explained.get())
        };
        // The deploy skips the write: in sync, nothing explained, whatever
        // the profile would list.
        let (audit, asked, explained) =
            run(Expect::Present, Some(&held), false, vec![difference("a")]);
        assert_eq!(
            (audit.state, audit.differences, asked, explained),
            (AuditState::InSync, Vec::new(), 1, 0)
        );
        // The deploy writes: drifted, with the profile's fields.
        let (audit, asked, explained) =
            run(Expect::Present, Some(&held), true, vec![difference("a")]);
        assert_eq!(
            (audit.state, audit.differences, asked, explained),
            (AuditState::Drifted, vec![difference("a")], 1, 1)
        );
        // The deploy writes and the profile finds no field: still drifted.
        let (audit, ..) = run(Expect::Present, Some(&held), true, Vec::new());
        assert_eq!(
            (audit.state, audit.differences),
            (AuditState::Drifted, Vec::new())
        );
        // Not there: missing; the check is not asked.
        let (audit, asked, explained) = run(Expect::Present, None, true, vec![difference("a")]);
        assert_eq!(
            (audit.state, audit.differences, asked, explained),
            (AuditState::Missing, Vec::new(), 0, 0)
        );
        // Expected gone: lingering when held, in sync when not.
        let (audit, asked, explained) =
            run(Expect::Absent, Some(&held), true, vec![difference("a")]);
        assert_eq!(
            (audit.state, audit.differences, asked, explained),
            (AuditState::Lingering, Vec::new(), 0, 0)
        );
        let (audit, asked, explained) = run(Expect::Absent, None, true, vec![difference("a")]);
        assert_eq!(
            (audit.state, audit.differences, asked, explained),
            (AuditState::InSync, Vec::new(), 0, 0)
        );
    }

    #[test]
    fn each_state_has_its_name() {
        assert_eq!(
            [
                AuditState::InSync,
                AuditState::Drifted,
                AuditState::Missing,
                AuditState::Lingering
            ]
            .map(AuditState::name),
            ["in_sync", "drifted", "missing", "lingering"]
        );
    }

    #[test]
    fn a_reason_is_a_class_and_a_status_with_a_fixed_message() {
        let reason = |class| AuditError::new(class).reason();
        assert_eq!(reason(AuditFailure::Cancelled), "interrupted");
        assert_eq!(reason(AuditFailure::Unreachable), "tenant unreachable");
        assert_eq!(reason(AuditFailure::Timeout), "no answer in time");
        assert_eq!(reason(AuditFailure::Authentication), "credentials refused");
        assert_eq!(reason(AuditFailure::Refused), "refused");
        assert_eq!(reason(AuditFailure::Unreadable), "answer not readable");
        assert_eq!(reason(AuditFailure::Route), "tenant route not found");
        assert_eq!(reason(AuditFailure::Unavailable), "tenant unavailable");
        assert_eq!(reason(AuditFailure::Credentials), "credentials not set");
        assert_eq!(reason(AuditFailure::Setup), "tenant setup unusable");
        assert_eq!(reason(AuditFailure::Crashed), "read stopped unexpectedly");
        assert_eq!(
            AuditError::with_status(AuditFailure::Refused, 403).reason(),
            "refused (HTTP 403)"
        );
    }

    #[test]
    fn an_answer_status_is_classed_by_its_band() {
        for (status, class) in [
            (200, AuditFailure::Unreadable),
            (299, AuditFailure::Unreadable),
            (300, AuditFailure::Refused),
            (401, AuditFailure::Authentication),
            (403, AuditFailure::Authentication),
            (400, AuditFailure::Refused),
            (404, AuditFailure::Refused),
            (408, AuditFailure::Unavailable),
            (429, AuditFailure::Unavailable),
            (499, AuditFailure::Refused),
            (500, AuditFailure::Unavailable),
            (503, AuditFailure::Unavailable),
            (599, AuditFailure::Unavailable),
            (600, AuditFailure::Refused),
        ] {
            assert_eq!(
                AuditError::answered(status),
                AuditError::with_status(class, status)
            );
        }
    }

    #[test]
    fn an_error_is_read_by_its_class_never_by_its_text() {
        let (p, t) = ("datadog".to_owned(), "eu".to_owned());
        let text = "subscription 0000 SECRET".to_owned();
        let of = |error: ConnectorError| AuditError::of(&error);
        assert_eq!(
            of(ConnectorError::Cancelled),
            AuditError::new(AuditFailure::Cancelled)
        );
        assert_eq!(
            of(ConnectorError::Unreachable {
                platform: p.clone(),
                tenant: t.clone(),
                address: text.clone(),
                reason: text.clone()
            }),
            AuditError::new(AuditFailure::Unreachable)
        );
        assert_eq!(
            of(ConnectorError::Timeout {
                platform: p.clone(),
                tenant: t.clone(),
                address: text.clone(),
                seconds: 30
            }),
            AuditError::new(AuditFailure::Timeout)
        );
        assert_eq!(
            of(ConnectorError::Answer {
                status: None,
                platform: p.clone(),
                tenant: t.clone(),
                address: text.clone(),
                reason: text.clone()
            }),
            AuditError::new(AuditFailure::Unreadable)
        );
        assert_eq!(
            of(ConnectorError::Setup {
                platform: p.clone(),
                tenant: t.clone(),
                message: text.clone()
            }),
            AuditError::new(AuditFailure::Setup)
        );
        assert_eq!(
            of(ConnectorError::MissingCredential {
                platform: p.clone(),
                tenant: t.clone(),
                key: "k".into(),
                variable: "V".into()
            }),
            AuditError::new(AuditFailure::Credentials)
        );
        assert_eq!(
            of(ConnectorError::authentication(&p, &t, None, text.clone())),
            AuditError::new(AuditFailure::Authentication)
        );
        assert_eq!(
            of(ConnectorError::refused(
                &p,
                &t,
                None,
                text.clone(),
                Some(text.clone())
            )),
            AuditError::new(AuditFailure::Refused)
        );
        assert_eq!(
            of(ConnectorError::Gateway {
                platform: p.clone(),
                tenant: t.clone(),
                message: text.clone(),
                status: 504
            }),
            AuditError::with_status(AuditFailure::Unavailable, 504)
        );
        assert_eq!(
            of(ConnectorError::Crashed {
                platform: p,
                tenant: t,
                message: text
            }),
            AuditError::new(AuditFailure::Crashed)
        );
        assert_eq!(
            AuditError::from(ConnectorError::Cancelled),
            AuditError::new(AuditFailure::Cancelled)
        );
    }

    /// The status of a refused credential, a refusal or an unreadable answer is
    /// the error's own: the read-back reports it (`credentials refused (HTTP
    /// 403)`) with no help from the client.
    #[test]
    fn an_errors_own_status_is_the_audit_failures() {
        let (p, t) = ("splunk", "soc");
        let of = |error: ConnectorError| AuditError::of(&error);
        let authentication = |status| ConnectorError::authentication(p, t, status, "no");
        let refused = |status| ConnectorError::refused(p, t, status, "no", None);
        let answer = |status| ConnectorError::Answer {
            platform: p.into(),
            tenant: t.into(),
            address: "https://x".into(),
            reason: "no".into(),
            status,
        };
        // A refused credential keeps its class and the status.
        for status in [400, 401, 403, 404, 409] {
            assert_eq!(
                of(authentication(Some(status))),
                AuditError::with_status(AuditFailure::Authentication, status),
                "{status}"
            );
        }
        // A sign-in that is rate limited or failing is an unavailable tenant.
        for status in [408, 429, 500, 503] {
            assert_eq!(
                of(authentication(Some(status))),
                AuditError::answered(status),
                "{status}"
            );
        }
        assert_eq!(
            AuditError::answered(503),
            AuditError::with_status(AuditFailure::Unavailable, 503)
        );
        // No answer, or a success: no status to print.
        assert_eq!(
            of(authentication(None)),
            AuditError::new(AuditFailure::Authentication)
        );
        assert_eq!(
            of(authentication(Some(200))),
            AuditError::new(AuditFailure::Authentication)
        );
        // A refusal is classed by its status.
        assert_eq!(
            of(refused(Some(404))),
            AuditError::with_status(AuditFailure::Route, 404)
        );
        assert_eq!(of(refused(Some(403))), AuditError::answered(403));
        assert_eq!(of(refused(Some(400))), AuditError::answered(400));
        assert_eq!(of(refused(Some(503))), AuditError::answered(503));
        assert_eq!(of(refused(None)), AuditError::new(AuditFailure::Refused));
        assert_eq!(
            of(refused(Some(200))),
            AuditError::new(AuditFailure::Refused)
        );
        // An answer that could not be read keeps its status too.
        assert_eq!(of(answer(Some(503))), AuditError::answered(503));
        assert_eq!(of(answer(Some(403))), AuditError::answered(403));
        assert_eq!(
            of(answer(Some(200))),
            AuditError::with_status(AuditFailure::Unreadable, 200)
        );
        assert_eq!(of(answer(None)), AuditError::new(AuditFailure::Unreadable));
        // A privilege the credential lacks is a refused credential, answered `403`.
        let forbidden = ConnectorError::forbidden(p, t, "no");
        assert_eq!(forbidden.status(), Some(403));
        assert_eq!(
            of(forbidden),
            AuditError::with_status(AuditFailure::Authentication, 403)
        );
    }

    #[test]
    fn a_failure_of_the_tenant_stops_the_tenant_and_one_of_the_rule_does_not() {
        let stops = |class| AuditError::new(class).stops_the_tenant();
        for class in [
            AuditFailure::Unreachable,
            AuditFailure::Timeout,
            AuditFailure::Authentication,
            AuditFailure::Credentials,
            AuditFailure::Setup,
            AuditFailure::Route,
        ] {
            assert!(stops(class), "{class:?}");
        }
        for class in [
            AuditFailure::Cancelled,
            AuditFailure::Refused,
            AuditFailure::Unreadable,
            AuditFailure::Unavailable,
            AuditFailure::Crashed,
        ] {
            assert!(!stops(class), "{class:?}");
        }
    }
}
