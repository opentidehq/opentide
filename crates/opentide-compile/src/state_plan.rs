//! What a rule does on a tenant of a platform that keeps ids, planned from
//! deployment state alone (#1954): create, update or delete, and why a rule
//! is refused before any request (`opentide deploy`'s screening).
//!
//! The ids a tenant gave its rules are in the rule's state shard
//! ([`opentide_workspace::state`]). A rule with an id there is updated (or
//! deleted, under a deletion strategy); one without is created, unless
//! nothing is known to exist and the strategy needs it to, or the id a
//! create would return could not be kept: git ignores the shards, or a CI run
//! that does not commit them would lose it. The refusals are [`StateError`]s
//! with their codes; a warning the plan raises is data in [`Planning`], for
//! the caller to log.
//!
//! A platform that adopts by marker ([`Settings::adopting`], #4228) is
//! planned [`Planned::Adopt`] for a rule with no id there, whatever the
//! strategy: its deployer looks the rule up on the tenant by its opentide
//! marker before it writes anything, so a create cannot leave a second
//! remote rule behind, and a run that keeps no id may create.

use std::path::Path;

use opentide_workspace::FileSystem;
use opentide_workspace::state::inflight::DeploymentRecord;
use opentide_workspace::state::shard::{Shard, StateError};
use opentide_workspace::state::sysdig;

use crate::backend::{self, Peer};
use crate::git::{self, Env, IgnoreRule, OsEnv};
use crate::strategy::StatusStrategy;

/// The warning of a deletion a run that cannot persist state leaves for the
/// production run (deployment-state, row 3c): the shard's binding is kept.
pub const SHARD_KEPT: &str = "deployment_state_shard_kept";

/// What [`Settings::cannot_persist`] calls a pull or merge request run.
const CHANGE_REQUEST: &str = "pull or merge request";

/// The ignore line `opentide setup` writes, which a workspace that ignores
/// deployment state should use instead.
pub const SHARING_IGNORE: &str = ".opentide/states/sharing.jsonl";

/// Nothing is recorded for a rule to disable or delete, and its platform
/// finds none by a marker.
fn nothing_bound(
    uuid: &str,
    platform: &str,
    tenant: &str,
    shard: &Shard,
    strategy: StatusStrategy,
) -> StateError {
    StateError {
        code: "external_id_missing",
        message: format!(
            "rule {uuid} has no {platform} id for tenant {:?} in {}, so nothing is known \
             to exist on that tenant and there is nothing to {}. If a remote copy \
             exists, it must be removed by hand.",
            tenant.trim(),
            shard.path.display(),
            if matches!(strategy, StatusStrategy::Deletion) {
                "delete"
            } else {
                "disable"
            }
        ),
    }
}

/// The refusal while git ignores the shards, naming the replacement line.
#[must_use]
pub fn ignored_message(rule: &IgnoreRule) -> String {
    format!(
        "git ignores .opentide/states/deployment/ ({}). Deployment state shards must be \
         committed, or the next deploy creates a second remote rule. Replace that ignore line \
         with {SHARING_IGNORE} so only the sharing cache is ignored.",
        rule.describe()
    )
}

/// What planning decided for one rule on a tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Planned {
    /// The rule is new there.
    Create,
    /// The rule is there, under this id.
    Update(String),
    /// The rule is removed, under this id.
    Delete(String),
    /// The rule has no id here, on a platform that adopts by marker: the
    /// deployer looks it up on the tenant first. One rule carrying the
    /// marker is adopted (updated, disabled or deleted as the strategy says,
    /// its id recorded as a create's); none is created, or, for a
    /// disablement or a deletion, warned about (`external_id_missing`);
    /// several fail the rule (`<platform>_rule_duplicated`).
    Adopt,
}

/// A plan and what it raised.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Planning {
    /// What to do.
    pub action: Planned,
    /// The ignore rule that hides the shards from git, when the rule has an
    /// id there: the id is used, and the caller warns
    /// (`deployment_state_ignored`) that the next checkout will not have it.
    pub ignored: Option<IgnoreRule>,
}

/// What a run knows that planning reads.
#[derive(Clone, Copy)]
pub struct Settings<'a> {
    /// The workspace root, where the shards and git's work tree are.
    pub root: &'a Path,
    /// The strategies the run deploys.
    pub runs: &'a [StatusStrategy],
    /// Whether the run's ids are kept outside it (`--persist-state-externally`).
    pub persist: bool,
    /// The environment, as text: the CI variables.
    pub env: Env<'a>,
    /// The environment, as git reads it.
    pub os_env: OsEnv<'a>,
    /// Whether a platform adopts by marker: the registry's
    /// `adopts_by_marker` for a built-in one
    /// ([`opentide_schema::platforms::adopts_by_marker`]), `false` for a
    /// plugin. Such a platform's rule without an id is planned
    /// [`Planned::Adopt`], and the refusal of a create whose id nobody would
    /// commit ([`Settings::unpersisted`]) does not apply to it.
    pub adopting: &'a dyn Fn(&str) -> bool,
    /// The other tenants of a platform (first argument) that accept
    /// `RELEASE` and are, or may be, of one backend with a tenant (second
    /// argument): [`backend::release_peers`]. What production deploys on
    /// them, a request to the tenant reaches too, so the guards of a run that
    /// cannot persist state keep it as on a tenant that accepts `RELEASE`
    /// itself (deployment-state 1.45, #4606).
    pub peers: &'a dyn Fn(&str, &str) -> Vec<Peer>,
    /// The first of the tenants (third argument) of a platform (second) that a
    /// `RELEASE` run routes the rule (first) to, as the tip production deploys
    /// from says ([`git::target_tip_files`]); why it cannot tell,
    /// otherwise. Asked only while no shard binds the rule there.
    pub deployed_on: DeployedOn<'a>,
}

/// [`Settings::deployed_on`].
pub type DeployedOn<'a> = &'a dyn Fn(&str, &str, &[String]) -> Result<Option<String>, String>;

/// Production's binding of a rule on another tenant of the backend a request
/// reaches ([`Settings::peers`]).
struct Elsewhere {
    peer: Peer,
    id: String,
}

impl std::fmt::Debug for Settings<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Settings")
            .field("root", &self.root)
            .field("runs", &self.runs)
            .field("persist", &self.persist)
            .finish_non_exhaustive()
    }
}

impl Settings<'_> {
    /// Why a rule whose remote copy is gone must not be created again: the
    /// deployment state is ignored by git, or this run does not persist it.
    #[must_use]
    pub fn recreate_refusal(&self, uuid: &str, platform: &str, tenant: &str) -> Option<StateError> {
        self.refusal(uuid, platform, tenant, (self.adopting)(platform))
    }

    /// [`Settings::recreate_refusal`] for the name-keyed state *kind* of
    /// *platform* (`sysdig-falco`, `splunk-macros`), which adopts by name on
    /// its own switch (*adopts*), not by its platform's rules'.
    #[must_use]
    pub fn name_keyed_refusal(
        &self,
        kind: &str,
        platform: &str,
        tenant: &str,
        adopts: bool,
    ) -> Option<StateError> {
        self.refusal(kind, platform, tenant, adopts)
    }

    fn refusal(
        &self,
        uuid: &str,
        platform: &str,
        tenant: &str,
        adopts: bool,
    ) -> Option<StateError> {
        match git::state_ignore(self.root, self.os_env) {
            Some(ignore) => Some(StateError {
                code: "deployment_state_ignored",
                message: ignored_message(&ignore),
            }),
            None => self.unpersisted_unless(uuid, platform, tenant, adopts),
        }
    }

    /// A create in CI whose id nobody would commit. Never on a platform that
    /// adopts by marker ([`Settings::adopting`]): its next run finds the rule
    /// this one creates, so no second remote rule is left behind.
    #[must_use]
    pub fn unpersisted(&self, uuid: &str, platform: &str, tenant: &str) -> Option<StateError> {
        self.unpersisted_unless(uuid, platform, tenant, (self.adopting)(platform))
    }

    fn unpersisted_unless(
        &self,
        uuid: &str,
        platform: &str,
        tenant: &str,
        adopts: bool,
    ) -> Option<StateError> {
        if adopts {
            return None;
        }
        let place = self.cannot_persist()?;
        let names: Vec<&str> = self.runs.iter().map(|run| run.name()).collect();
        let names = if names.is_empty() {
            "no strategy".to_owned()
        } else {
            names.join(" ")
        };
        Some(StateError {
            code: "deployment_state_unpersisted",
            message: format!(
                "rule {uuid} has no {platform} id for tenant {:?}, and this {place} run ({names}) \
                 in CI cannot keep the id a create would return: only the generated production \
                 job (--strategy RELEASE on the default branch) commits \
                 .opentide/states/deployment/. The create was refused before any vendor call. \
                 Deploy the rule from the production job, or pass --persist-state-externally if \
                 this pipeline commits .opentide/states/deployment/ itself.",
                tenant.trim()
            ),
        })
    }

    /// Whether this run can persist state (deployment-state, "The run cannot
    /// persist state"): a production run, a local one, or one passed
    /// `--persist-state-externally`. Such a run reads the name-keyed inflight
    /// records for ownership on a tenant that accepts `RELEASE`
    /// (deployment-state 1.33).
    /// Only such a run records the exclusions it applied.
    #[must_use]
    pub fn persists(&self) -> bool {
        self.cannot_persist().is_none()
    }

    /// Where this run is, when it cannot persist state (deployment-state, "The
    /// run cannot persist state"): in CI, and not a `RELEASE` run on a push,
    /// without `--persist-state-externally`. `None` when it can.
    fn cannot_persist(&self) -> Option<&'static str> {
        if self.persist {
            return None;
        }
        let ci = git::ci(self.env);
        if ci == git::Ci::Local {
            return None;
        }
        let change_request = git::is_change_request(ci, self.env);
        if self.runs.contains(&StatusStrategy::Release) && !change_request {
            return None;
        }
        Some(if change_request {
            CHANGE_REQUEST
        } else {
            "push"
        })
    }

    /// Whether the run's bindings go to the inflight id record
    /// (deployment-state 1.23, "Where a binding is recorded"): a pull or
    /// merge request run in CI that does not persist state. It reads the
    /// record after the shard, and writes what it creates, adopts, uses and
    /// deletes there, never in the shard.
    #[must_use]
    pub fn records_inflight(&self) -> bool {
        self.cannot_persist() == Some(CHANGE_REQUEST)
    }

    /// Whether this run leaves what production deployed on *tenant* of
    /// *platform*: it accepts `RELEASE` (*release_tenant*), or a tenant of
    /// its backend does ([`Settings::peers`]), and this run cannot persist
    /// state, so it deletes nothing production may own there (deployment
    /// 1.21, "In a run that cannot persist state"), a Splunk rename's earlier
    /// names included.
    #[must_use]
    pub fn leaves_production(&self, platform: &str, tenant: &str, release_tenant: bool) -> bool {
        self.guarded(platform, tenant, release_tenant, None)
            .is_some()
    }

    /// [`leaves_production`](Self::leaves_production) through another tenant
    /// of the backend, as a message says it; `None` when *tenant* accepts
    /// `RELEASE` itself (*release_tenant*), or when nothing is left.
    #[must_use]
    pub fn production_elsewhere(
        &self,
        platform: &str,
        tenant: &str,
        release_tenant: bool,
    ) -> Option<String> {
        self.cannot_persist().filter(|_| !release_tenant)?;
        let peer = (self.peers)(platform, tenant).into_iter().next()?;
        Some(peer.describe(tenant))
    }

    /// The [`SHARD_KEPT`] warning for a delete, on *tenant*, of the Sysdig
    /// rule *id* of *uuid* that the inflight id record binds, while the
    /// binding *shard* holds on another tenant of the backend still
    /// `replaces` a rule ([`backend::unfinished`], row 3c). `None` when the
    /// delete may go.
    #[must_use]
    pub fn unfinished_kept(
        &self,
        uuid: &str,
        (platform, tenant): (&str, &str),
        id: &str,
        shard: &Shard,
    ) -> Option<StateError> {
        let place = self
            .cannot_persist()
            .filter(|_| platform == sysdig::PLATFORM)?;
        let (peer, old) = backend::unfinished(shard, tenant, (self.peers)(platform, tenant))?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is bound to {platform} id {id} on tenant {:?} by the inflight id \
                 record; {}, and its binding on tenant {:?} still replaces id {old}: production \
                 has not finished, and this {place} run cannot persist state, so nothing was \
                 sent. The production run (--strategy RELEASE on the default branch) finishes \
                 after merge, and opentide deploy retire-staging deletes the copies left.",
                tenant.trim(),
                peer.describe(tenant),
                peer.tenant.trim(),
            ),
        })
    }

    /// Where this run is and why production may own what it reaches on
    /// *tenant*, as a message ends: nothing to add when the tenant accepts
    /// `RELEASE` itself, else the tenant of its backend that does. A tenant
    /// whose binding in the rule's shard (*bound*) is another id than the one
    /// asked about deploys another copy of the rule, and is not counted.
    /// `None` when no tenant does, or in a run that persists state.
    fn guarded(
        &self,
        platform: &str,
        tenant: &str,
        release_tenant: bool,
        bound: Option<(&Shard, &str)>,
    ) -> Option<(&'static str, String)> {
        let place = self.cannot_persist()?;
        if release_tenant {
            return Some((place, String::new()));
        }
        let peer = (self.peers)(platform, tenant).into_iter().find(|peer| {
            bound.is_none_or(|(shard, id)| backend::may_own(shard, platform, peer, id))
        })?;
        Some((place, format!(" ({})", peer.describe(tenant))))
    }

    /// The binding *shard* holds, on another tenant of the backend, of the
    /// rule a request to *tenant* reaches ([`backend::binding_of`]); `None` in a
    /// run that persists state.
    fn elsewhere(
        &self,
        shard: &Shard,
        record: Option<&DeploymentRecord>,
        platform: &str,
        tenant: &str,
    ) -> Option<Elsewhere> {
        self.cannot_persist()?;
        let (peer, id) = backend::binding_of(
            shard,
            record,
            platform,
            tenant,
            (self.peers)(platform, tenant),
        )?;
        Some(Elsewhere { peer, id })
    }

    /// [`elsewhere`](Self::elsewhere) for the rule *uuid*, its shard and the
    /// record this run reads loaded through *fs*. A record that does not read
    /// tells no id: any binding of the rule on the backend is then taken for
    /// the one reached.
    fn elsewhere_of(
        &self,
        fs: &dyn FileSystem,
        shard: &Shard,
        uuid: &str,
        (platform, tenant): (&str, &str),
    ) -> Option<Elsewhere> {
        let record = self
            .records_inflight()
            .then(|| DeploymentRecord::load(fs, self.root, uuid).ok())
            .flatten();
        self.elsewhere(shard, record.as_ref(), platform, tenant)
    }

    /// The [`SHARD_KEPT`] warning for a delete, on *tenant*, of the rule that
    /// the shard at *path* binds for another tenant of its backend.
    fn elsewhere_kept(
        &self,
        uuid: &str,
        (platform, tenant): (&str, &str),
        held: &Elsewhere,
        path: &Path,
    ) -> Option<StateError> {
        let place = self.cannot_persist()?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is bound to {platform} id {} on tenant {:?} in {}; {}, and this \
                 {place} run cannot persist state, so it does not delete the rule: nothing was \
                 sent. The production run (--strategy RELEASE on the default branch) deletes it \
                 after merge.",
                held.id,
                held.peer.tenant.trim(),
                path.display(),
                held.peer.describe(tenant),
            ),
        })
    }

    /// Row 3c's guard, shared by a status-driven deletion and a `--prune`
    /// retirement: the [`SHARD_KEPT`] warning when a delete of the rule
    /// *uuid*, which the shard at *path* binds to *id* on *tenant* of
    /// *platform*, must not be sent: the tenant accepts `RELEASE`
    /// (*release_tenant*), or one of its backend does ([`Settings::peers`]),
    /// and this run cannot persist state. `None` when the delete may go (a
    /// `PREVIEW`-only tenant of a backend of its own, a rule the shard shows
    /// production does not deploy there, or a run that persists).
    #[must_use]
    pub fn shard_kept(
        &self,
        uuid: &str,
        platform: &str,
        tenant: &str,
        id: &str,
        shard: &Shard,
        release_tenant: bool,
    ) -> Option<StateError> {
        let (place, why) = self.guarded(platform, tenant, release_tenant, Some((shard, id)))?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is bound to {platform} id {id} on tenant {:?} in {}, and \
                 this {place} run cannot persist state, so it neither deletes the rule \
                 nor removes its binding: nothing was sent. The production run \
                 (--strategy RELEASE on the default branch) deletes it after merge.{why}",
                tenant.trim(),
                shard.path.display(),
            ),
        })
    }

    /// The [`SHARD_KEPT`] warning for a delete of the rule *uuid* that no
    /// binding addresses (deployment 1.20, "In a run that cannot persist
    /// state"): *address* is what the delete would name, the address the
    /// deploy derives on *platform* or the rule's marker. On a tenant that
    /// accepts `RELEASE` (*release_tenant*) such an address may be the
    /// default branch's, so a run that cannot persist state leaves it to the
    /// production run. `None` when the delete may go.
    #[must_use]
    pub fn address_kept(
        &self,
        uuid: &str,
        platform: &str,
        tenant: &str,
        address: &str,
        release_tenant: bool,
    ) -> Option<StateError> {
        let (place, why) = self.guarded(platform, tenant, release_tenant, None)?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is addressed on {platform} tenant {:?} by {address}, which the \
                 default branch may deploy there, and this {place} run cannot persist state, \
                 so it does not delete it: nothing was sent. The production run \
                 (--strategy RELEASE on the default branch) deletes it after merge.{why}",
                tenant.trim(),
            ),
        })
    }

    /// deployment 1.20 for a delete of the rule *uuid* through *id*, the
    /// binding *record* holds on *tenant* of *platform*: the
    /// [`SHARD_KEPT`] warning when it must not be sent. A HarfangLab binding
    /// that is the rule's UUID is a Sigma rule's derived address, the default
    /// branch's too, whatever the block now holds; any other binding is this
    /// change's own copy to delete only when the record lists this change
    /// alone ([`held_by_this_change`](Self::held_by_this_change)) and the rule
    /// is not one production deployed and has not written the shard of
    /// ([`unwritten_production`](Self::unwritten_production), #4763). `None` on
    /// a tenant that does not accept `RELEASE` (*release_tenant*), or in a run
    /// that persists state. Planning and the dry run both decide by it.
    #[must_use]
    pub fn record_delete_kept(
        &self,
        record: &DeploymentRecord,
        uuid: &str,
        (platform, tenant): (&str, &str),
        id: &str,
        shard: &Shard,
        release_tenant: bool,
    ) -> Option<StateError> {
        if let Some(kept) = self.unfinished_kept(uuid, (platform, tenant), id, shard) {
            return Some(kept);
        }
        if self.held_by_this_change(record, platform, tenant) {
            return self.unwritten_production(uuid, (platform, tenant), shard, release_tenant);
        }
        self.record_kept(uuid, platform, tenant, id, shard, release_tenant)
    }

    /// Whether *record*'s binding of *platform* and *tenant* is held by the
    /// pull or merge request this run's CI names, and by no other
    /// ([`held_alone`](crate::generate::inflight::held_alone)): the copy only
    /// this change made, which deployment 1.20 lets its run delete.
    #[must_use]
    pub fn held_by_this_change(
        &self,
        record: &DeploymentRecord,
        platform: &str,
        tenant: &str,
    ) -> bool {
        crate::generate::inflight::held_alone(
            record,
            platform,
            tenant,
            crate::generate::inflight::this_change(self.env),
        )
    }

    /// The [`SHARD_KEPT`] warning for a delete of the rule *uuid* by *id*,
    /// which the inflight id record binds on *tenant* of *platform* for
    /// another pull or merge request, with this one or without it
    /// (deployment 1.20): on a tenant that
    /// accepts `RELEASE` (*release_tenant*), a run that cannot persist state
    /// deletes only a copy its change alone holds. `None` when the delete may
    /// go.
    #[must_use]
    pub fn record_kept(
        &self,
        uuid: &str,
        platform: &str,
        tenant: &str,
        id: &str,
        shard: &Shard,
        release_tenant: bool,
    ) -> Option<StateError> {
        let (place, why) = self.guarded(platform, tenant, release_tenant, Some((shard, id)))?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is bound to {platform} id {id} on tenant {:?} by the inflight id \
                 record, which lists another pull or merge request for it, and this {place} run \
                 cannot persist state, so it does not delete it: nothing was sent. The production run \
                 (--strategy RELEASE on the default branch) deletes it after merge, or opentide \
                 deploy retire-staging once no open change lists it.{why}",
                tenant.trim(),
            ),
        })
    }

    /// [`shard_kept`](Self::shard_kept) for the binding of *uuid* on
    /// *tenant*, read from the shard through *fs*: a `--prune` retirement,
    /// or any request whose deployer could delete or replace the bound rule
    /// (a Sysdig rename). With no binding there, the one the shard holds for
    /// another tenant of the backend, when that is the rule the request
    /// reaches. `None` without either, or when it may change.
    #[must_use]
    pub fn bound_kept(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        platform: &str,
        tenant: &str,
        release_tenant: bool,
    ) -> Option<StateError> {
        let shard = Shard::load(fs, self.root, uuid).ok()?;
        if let Some(id) = shard.get(platform, tenant) {
            return self.shard_kept(uuid, platform, tenant, id, &shard, release_tenant);
        }
        let held = self.elsewhere_of(fs, &shard, uuid, (platform, tenant))?;
        self.elsewhere_kept(uuid, (platform, tenant), &held, &shard.path)
    }

    /// The rule the shard of *uuid* binds for another tenant of the backend of
    /// *tenant*, whatever this run's record binds, with the [`SHARD_KEPT`]
    /// warning of a request that finds it. A recorded copy that is gone from
    /// the tenant is looked up by its marker, which production's rule carries
    /// too: the request must know whose that one is. So is a copy the shard
    /// binds on *tenant* itself. `None` in a run that persists state.
    #[must_use]
    pub fn kept_elsewhere(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        platform: &str,
        tenant: &str,
    ) -> Option<(String, StateError)> {
        self.cannot_persist()?;
        let shard = Shard::load(fs, self.root, uuid).ok()?;
        let held = (self.peers)(platform, tenant)
            .into_iter()
            .find_map(|peer| {
                let id = shard.get(platform, &peer.tenant)?.to_owned();
                Some(Elsewhere { peer, id })
            })?;
        let kept = self.elsewhere_kept(uuid, (platform, tenant), &held, &shard.path)?;
        Some((held.id, kept))
    }

    /// Why the rule *uuid* that *tenant* of *platform* holds may be
    /// production's though *shard* does not bind it: the [`SHARD_KEPT`]
    /// warning of a run that then must not delete it, to remove it or to
    /// replace it. Production's write-back may be lost or on its way. The
    /// marker does not tell production's rule from a pull request's copy, and
    /// a record that lists this change alone does not either, since a rule
    /// adopted is recorded as one created. What tells them is what production
    /// deploys ([`Settings::deployed_on`]) on the production tenants of the
    /// backend (*tenant* when it accepts `RELEASE`, *release_tenant*, and its
    /// [`peers`](Self::peers)) that the shard binds nothing on. A tip that
    /// cannot tell counts as deploying it. `None` when the rule is the
    /// change's own, and in a run that persists state.
    #[must_use]
    pub fn unwritten_production(
        &self,
        uuid: &str,
        (platform, tenant): (&str, &str),
        shard: &Shard,
        release_tenant: bool,
    ) -> Option<StateError> {
        self.cannot_persist()?;
        let own = release_tenant.then(|| tenant.to_owned());
        let peers = (self.peers)(platform, tenant).into_iter();
        let unwritten: Vec<String> = own
            .into_iter()
            .chain(peers.map(|peer| peer.tenant))
            .filter(|name| shard.get(platform, name).is_none())
            .collect();
        let first = unwritten.first()?;
        let (production, why) = match (self.deployed_on)(uuid, platform, &unwritten) {
            Ok(None) => return None,
            Ok(Some(name)) => (name, "a production run deploys it there".to_owned()),
            Err(why) => (
                first.clone(),
                format!("whether a production run deploys it there is not known ({why})"),
            ),
        };
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "no deployment shard binds rule {uuid} on {platform} tenant {:?}, and {why}, so \
                 the rule tenant {:?} holds may be production's: this run cannot persist state, \
                 and does not delete it. That is left to the next production run (--strategy \
                 RELEASE on the default branch).",
                production.trim(),
                tenant.trim(),
            ),
        })
    }

    /// The id the shard of *uuid* binds on *tenant* of *platform*, or that
    /// [`bound_kept`](Self::bound_kept) reads on another tenant of its
    /// backend, read through *fs*: the rule row 3c keeps. `None` without one, or when the
    /// shard cannot be read.
    #[must_use]
    pub fn shard_bound(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        platform: &str,
        tenant: &str,
    ) -> Option<String> {
        let shard = Shard::load(fs, self.root, uuid).ok()?;
        if let Some(id) = shard.get(platform, tenant) {
            return Some(id.to_owned());
        }
        let held = self.elsewhere_of(fs, &shard, uuid, (platform, tenant))?;
        Some(held.id)
    }

    /// The id of the Sysdig rule that the shard's binding of *uuid* on
    /// *tenant* still `replaces`, read through *fs*: production's too, until
    /// a run that persists state retires it. `None` without one, or when the
    /// shard cannot be read.
    #[must_use]
    pub fn shard_replaces(&self, fs: &dyn FileSystem, uuid: &str, tenant: &str) -> Option<String> {
        let shard = Shard::load(fs, self.root, uuid).ok()?;
        let own = shard.get(sysdig::PLATFORM, tenant).is_some();
        let bound = if own {
            tenant.to_owned()
        } else {
            let held = self.elsewhere_of(fs, &shard, uuid, (sysdig::PLATFORM, tenant))?;
            held.peer.tenant
        };
        let replaced = shard.sysdig_binding(&bound)?.recorded.replaces?;
        Some(replaced.id)
    }

    /// The id the inflight id record of *uuid* binds on *tenant* of
    /// *platform*, read through *fs*, whatever the shard binds. `None`
    /// without one, or when the record cannot be read.
    #[must_use]
    pub fn record_bound(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        platform: &str,
        tenant: &str,
    ) -> Option<String> {
        let record = DeploymentRecord::load(fs, self.root, uuid).ok()?;
        record.get(platform, tenant).map(str::to_owned)
    }

    /// The changes the inflight id record of *uuid* lists for its binding of
    /// *tenant* on *platform*, read through *fs*: empty without one, or when
    /// the record cannot be read.
    #[must_use]
    pub fn record_changes(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        platform: &str,
        tenant: &str,
    ) -> Vec<opentide_workspace::state::inflight::Change> {
        DeploymentRecord::load(fs, self.root, uuid)
            .map(|record| record.changes_of(platform, tenant).to_vec())
            .unwrap_or_default()
    }

    /// Create, update or delete the rule *uuid* on *tenant* of *platform*,
    /// from the shard alone (read through *fs*); *release_tenant* says
    /// whether the tenant accepts `RELEASE` (row 3c).
    ///
    /// # Errors
    ///
    /// The shard cannot be read; or the rule has no id and the strategy needs
    /// one (`external_id_missing`, a warning); or a create would return an id
    /// nothing keeps (`deployment_state_ignored`, `deployment_state_unpersisted`);
    /// or a deletion of a rule the shard binds, in a run that cannot persist
    /// state ([`SHARD_KEPT`], a warning).
    /// A platform that adopts by marker is planned [`Planned::Adopt`] instead
    /// of `external_id_missing` and `deployment_state_unpersisted`; git
    /// ignoring the shards still refuses its create.
    pub fn plan(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        platform: &str,
        tenant: &str,
        release_tenant: bool,
        strategy: StatusStrategy,
    ) -> Result<Planning, StateError> {
        // A run that records reads the record first: one that does not read
        // refuses the rule even where the shard binds it (row 2).
        let record = self
            .records_inflight()
            .then(|| DeploymentRecord::load(fs, self.root, uuid))
            .transpose()?;
        let shard = Shard::load(fs, self.root, uuid)?;
        if let Some(id) = shard.get(platform, tenant) {
            // Row 3c: on a tenant production deploys (it accepts RELEASE),
            // only the run that commits the shard deletes a rule it binds, and
            // removes the binding. A PREVIEW-only tenant's binding is that
            // tenant's state: a pull request deletes through it.
            if strategy == StatusStrategy::Deletion
                && let Some(error) =
                    self.shard_kept(uuid, platform, tenant, id, &shard, release_tenant)
            {
                return Err(error);
            }
            // Unless the record's binding replaces it: the rule an earlier
            // run of the change created in its place is the one taken.
            let id = record
                .as_ref()
                .filter(|record| record.replaces_shards(&shard, platform, tenant))
                .and_then(|record| record.get(platform, tenant))
                .unwrap_or(id);
            return Ok(Planning {
                action: if strategy == StatusStrategy::Deletion {
                    Planned::Delete(id.to_owned())
                } else {
                    Planned::Update(id.to_owned())
                },
                ignored: git::state_ignore(self.root, self.os_env),
            });
        }
        // The rule the request reaches is the one the shard binds for a
        // tenant of the same backend that production deploys to: no
        // pull request deletes it, whatever its record says of it.
        if strategy == StatusStrategy::Deletion
            && let Some(error) = self
                .elsewhere(&shard, record.as_ref(), platform, tenant)
                .and_then(|held| self.elsewhere_kept(uuid, (platform, tenant), &held, &shard.path))
        {
            return Err(error);
        }
        // A pull or merge request run reads the inflight id record after the
        // shard: the binding an earlier run of a change made (this one's or
        // another's) is updated, or deleted, through it. Deleting it is not
        // row 3c: the shard keeps no binding there.
        if let Some((record, id)) = record
            .as_ref()
            .and_then(|record| record.stored_id(platform, tenant).map(|id| (record, id)))
        {
            if strategy == StatusStrategy::Deletion
                && let Some(error) = self.record_delete_kept(
                    record,
                    uuid,
                    (platform, tenant),
                    id,
                    &shard,
                    release_tenant,
                )
            {
                return Err(error);
            }
            return Ok(Planning {
                action: if strategy == StatusStrategy::Deletion {
                    Planned::Delete(id.to_owned())
                } else {
                    Planned::Update(id.to_owned())
                },
                ignored: None,
            });
        }
        let removes = matches!(
            strategy,
            StatusStrategy::Deletion | StatusStrategy::Disablement
        );
        let adopts = (self.adopting)(platform);
        if removes && adopts {
            // A deletion found by marker may find the default branch's rule
            // (deployment 1.20): a run that cannot persist state leaves it
            // to the production run on a tenant that accepts RELEASE.
            if strategy == StatusStrategy::Deletion
                && let Some(error) =
                    self.address_kept(uuid, platform, tenant, "its marker", release_tenant)
            {
                return Err(error);
            }
            // Nothing recorded: the deployer finds the rule by its marker,
            // or warns that nothing is there to remove.
            return Ok(Planning {
                action: Planned::Adopt,
                ignored: git::state_ignore(self.root, self.os_env),
            });
        }
        if removes {
            return Err(nothing_bound(uuid, platform, tenant, &shard, strategy));
        }
        if let Some(rule) = git::state_ignore(self.root, self.os_env) {
            return Err(StateError {
                code: "deployment_state_ignored",
                message: ignored_message(&rule),
            });
        }
        if let Some(error) = self.unpersisted(uuid, platform, tenant) {
            return Err(error);
        }
        Ok(Planning {
            action: if adopts {
                Planned::Adopt
            } else {
                Planned::Create
            },
            ignored: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::OsFs;
    use opentide_workspace::state::shard::ExternalId;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn none(_: &str) -> Option<String> {
        None
    }

    fn no_peers(_: &str, _: &str) -> Vec<Peer> {
        Vec::new()
    }

    fn none_os(_: &str) -> Option<std::ffi::OsString> {
        None
    }

    /// A workspace whose rule UUID has `sentinel_one`'s id 7 on tenant `lab`.
    fn with_id() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Int(7))
            .unwrap();
        shard.save(&opentide_workspace::OsFs).unwrap();
        dir
    }

    fn settings<'a>(root: &'a Path, runs: &'a [StatusStrategy], env: Env<'a>) -> Settings<'a> {
        Settings {
            root,
            runs,
            persist: false,
            env,
            os_env: &none_os,
            adopting: &never,
            deployed_on: &not_there,
            peers: &no_peers,
        }
    }

    fn never(_: &str) -> bool {
        false
    }

    #[expect(
        clippy::unnecessary_wraps,
        reason = "the answer Settings::deployed_on gives"
    )]
    fn not_there(_: &str, _: &str, _: &[String]) -> Result<Option<String>, String> {
        Ok(None)
    }

    #[test]
    fn a_refusal_names_the_ignore_line() {
        let rule = IgnoreRule {
            pattern: ".opentide/states/".into(),
            source: Some(".gitignore".into()),
            line: Some(3),
        };
        assert!(ignored_message(&rule).starts_with(
            "git ignores .opentide/states/deployment/ (.gitignore:3: .opentide/states/). "
        ));
    }

    #[test]
    fn a_rule_with_an_id_is_updated_or_deleted_and_one_without_is_created() {
        let dir = with_id();
        let cx = settings(dir.path(), &[], &none);
        let plan = |strategy, tenant: &str| {
            cx.plan(&OsFs, UUID, "sentinel_one", tenant, true, strategy)
                .map(|planning| planning.action)
        };
        assert_eq!(
            plan(StatusStrategy::Release, "lab"),
            Ok(Planned::Update("7".into()))
        );
        assert_eq!(
            plan(StatusStrategy::Disablement, "lab"),
            Ok(Planned::Update("7".into()))
        );
        assert_eq!(
            plan(StatusStrategy::Deletion, "lab"),
            Ok(Planned::Delete("7".into()))
        );
        assert_eq!(plan(StatusStrategy::Release, "other"), Ok(Planned::Create));
    }

    #[test]
    fn a_deletion_or_disablement_of_a_rule_without_an_id_is_a_warning_refusal() {
        let dir = with_id();
        let cx = settings(dir.path(), &[], &none);
        for strategy in [StatusStrategy::Deletion, StatusStrategy::Disablement] {
            let error = cx
                .plan(&OsFs, UUID, "sentinel_one", "other", true, strategy)
                .unwrap_err();
            assert_eq!(error.code, "external_id_missing");
            assert!(
                error.message.contains("nothing is known to exist"),
                "{error:?}"
            );
        }
    }

    #[test]
    fn a_create_in_ci_that_nobody_would_commit_is_refused_before_any_request() {
        let dir = with_id();
        let github = |name: &str| match name {
            "GITHUB_ACTIONS" => Some("true".to_owned()),
            "GITHUB_EVENT_NAME" => Some("push".to_owned()),
            _ => None,
        };
        let preview = [StatusStrategy::Preview];
        let release = [StatusStrategy::Release];
        let refused = settings(dir.path(), &preview, &github)
            .plan(
                &OsFs,
                UUID,
                "sentinel_one",
                "other",
                true,
                StatusStrategy::Release,
            )
            .unwrap_err();
        assert_eq!(refused.code, "deployment_state_unpersisted");
        assert!(
            refused.message.contains("this push run (PREVIEW)"),
            "{refused:?}"
        );
        // The production job commits them; a pipeline that says so does too;
        // a local run keeps them where they are written.
        for allowed in [
            settings(dir.path(), &release, &github),
            Settings {
                persist: true,
                ..settings(dir.path(), &preview, &github)
            },
            settings(dir.path(), &preview, &none),
        ] {
            assert_eq!(
                allowed
                    .plan(
                        &OsFs,
                        UUID,
                        "sentinel_one",
                        "other",
                        true,
                        StatusStrategy::Release
                    )
                    .map(|planning| planning.action),
                Ok(Planned::Create)
            );
        }
    }

    /// `sentinel_one` adopts by marker; every other platform does not.
    fn s1_adopts(platform: &str) -> bool {
        platform == "sentinel_one"
    }

    /// The CI environments a run plans in: a pull request, a push, and none.
    fn runs_in() -> [(&'static str, Env<'static>); 3] {
        fn pull_request(name: &str) -> Option<String> {
            match name {
                "GITHUB_ACTIONS" => Some("true".to_owned()),
                "GITHUB_EVENT_NAME" => Some("pull_request".to_owned()),
                _ => None,
            }
        }
        fn push(name: &str) -> Option<String> {
            match name {
                "GITHUB_ACTIONS" => Some("true".to_owned()),
                "GITHUB_EVENT_NAME" => Some("push".to_owned()),
                _ => None,
            }
        }
        [
            ("pull request", &pull_request),
            ("push", &push),
            ("local", &none),
        ]
    }

    const ALL: [StatusStrategy; 4] = [
        StatusStrategy::Preview,
        StatusStrategy::Release,
        StatusStrategy::Disablement,
        StatusStrategy::Deletion,
    ];

    /// A rule with no id is adopted by marker in every run, except a
    /// deletion a run that cannot persist state would find by marker on a
    /// tenant that accepts RELEASE: it may find the default branch's rule
    /// (deployment 1.20), so it is kept for the production run.
    #[test]
    fn a_rule_without_an_id_on_an_adopting_platform_is_adopted_in_every_run() {
        let dir = with_id();
        for (place, env) in runs_in() {
            for runs in [
                &[StatusStrategy::Preview][..],
                &[StatusStrategy::Release][..],
            ] {
                let cx = Settings {
                    adopting: &s1_adopts,
                    peers: &no_peers,
                    ..settings(dir.path(), runs, env)
                };
                let persists =
                    place == "local" || (place == "push" && runs == [StatusStrategy::Release]);
                for strategy in ALL {
                    let planned = cx.plan(&OsFs, UUID, "sentinel_one", "other", true, strategy);
                    if strategy == StatusStrategy::Deletion && !persists {
                        let error = planned.unwrap_err();
                        assert_eq!(error.code, SHARD_KEPT, "{place} {runs:?}");
                        assert!(
                            error.message.contains("by its marker")
                                && error.message.contains("nothing was sent"),
                            "{}",
                            error.message
                        );
                        continue;
                    }
                    let planning = planned
                        .unwrap_or_else(|error| panic!("{place} {runs:?} {strategy:?}: {error:?}"));
                    assert_eq!(planning.action, Planned::Adopt, "{place} {strategy:?}");
                    assert_eq!(planning.ignored, None);
                }
            }
        }
    }

    /// On a PREVIEW-only tenant nothing production deploys can be found by
    /// marker: a pull request's deletion of an unbound rule is adopted.
    #[test]
    fn a_deletion_by_marker_on_a_preview_only_tenant_is_adopted() {
        let dir = with_id();
        for (place, env) in runs_in() {
            let cx = Settings {
                adopting: &s1_adopts,
                peers: &no_peers,
                ..settings(dir.path(), &[StatusStrategy::Preview], env)
            };
            let planning = cx
                .plan(
                    &OsFs,
                    UUID,
                    "sentinel_one",
                    "other",
                    false,
                    StatusStrategy::Deletion,
                )
                .unwrap_or_else(|error| panic!("{place}: {error:?}"));
            assert_eq!(planning.action, Planned::Adopt, "{place}");
        }
    }

    #[test]
    fn an_address_is_kept_only_on_a_release_tenant_in_a_run_that_cannot_persist() {
        let dir = with_id();
        for (place, env) in runs_in() {
            let cx = settings(dir.path(), &[StatusStrategy::Release], env);
            let kept = cx.address_kept(UUID, "sentinel", " lab ", "the name X", true);
            if place == "pull request" {
                let kept = kept.unwrap();
                assert_eq!(kept.code, SHARD_KEPT);
                assert!(
                    kept.message.contains("by the name X")
                        && kept.message.contains("tenant \"lab\"")
                        && kept.message.contains("pull or merge request run"),
                    "{}",
                    kept.message
                );
            } else {
                assert_eq!(kept, None, "{place}");
            }
            assert_eq!(
                cx.address_kept(UUID, "sentinel", "lab", "X", false),
                None,
                "{place}"
            );
        }
    }

    /// On a PREVIEW-only tenant, the binding is the tenant's state: every
    /// run updates, disables and deletes through it (row 3c holds only on a
    /// tenant that accepts RELEASE).
    #[test]
    fn a_rule_with_an_id_on_an_adopting_platform_is_updated_or_deleted_by_it() {
        let dir = with_id();
        let preview = [StatusStrategy::Preview];
        for (place, env) in runs_in() {
            let cx = Settings {
                adopting: &s1_adopts,
                peers: &no_peers,
                ..settings(dir.path(), &preview, env)
            };
            let plan = |strategy| {
                cx.plan(&OsFs, UUID, "sentinel_one", "lab", false, strategy)
                    .map(|planning| planning.action)
            };
            assert_eq!(
                plan(StatusStrategy::Preview),
                Ok(Planned::Update("7".into())),
                "{place}"
            );
            assert_eq!(
                plan(StatusStrategy::Disablement),
                Ok(Planned::Update("7".into())),
                "{place}"
            );
            assert_eq!(
                plan(StatusStrategy::Deletion),
                Ok(Planned::Delete("7".into())),
                "{place}"
            );
        }
    }

    #[test]
    fn a_platform_that_does_not_adopt_keeps_its_refusals_beside_one_that_does() {
        let dir = with_id();
        let preview = [StatusStrategy::Preview];
        let [(_, pull_request), (_, push), (_, local)] = runs_in();
        for env in [pull_request, push] {
            let cx = Settings {
                adopting: &s1_adopts,
                peers: &no_peers,
                ..settings(dir.path(), &preview, env)
            };
            let refused = cx
                .plan(
                    &OsFs,
                    UUID,
                    "crowdstrike",
                    "lab",
                    true,
                    StatusStrategy::Preview,
                )
                .unwrap_err();
            assert_eq!(refused.code, "deployment_state_unpersisted");
            assert_eq!(
                cx.recreate_refusal(UUID, "crowdstrike", "lab")
                    .map(|error| error.code),
                Some("deployment_state_unpersisted")
            );
            // The adopting platform is neither refused a create nor a
            // recreate.
            assert_eq!(cx.unpersisted(UUID, "sentinel_one", "lab"), None);
            assert_eq!(cx.recreate_refusal(UUID, "sentinel_one", "lab"), None);
            for strategy in [StatusStrategy::Disablement, StatusStrategy::Deletion] {
                assert_eq!(
                    cx.plan(&OsFs, UUID, "crowdstrike", "lab", true, strategy)
                        .unwrap_err()
                        .code,
                    "external_id_missing"
                );
            }
        }
        // A local run creates on both.
        let cx = Settings {
            adopting: &s1_adopts,
            peers: &no_peers,
            ..settings(dir.path(), &preview, local)
        };
        assert_eq!(
            cx.plan(
                &OsFs,
                UUID,
                "crowdstrike",
                "lab",
                true,
                StatusStrategy::Preview
            )
            .map(|planning| planning.action),
            Ok(Planned::Create)
        );
        assert_eq!(cx.recreate_refusal(UUID, "crowdstrike", "lab"), None);
    }

    /// Falco definitions and Splunk macros adopt by name on their own switch:
    /// their platform adopting its rules lifts none of their refusals.
    #[test]
    fn name_keyed_state_keeps_its_refusal_until_its_own_switch_is_on() {
        let dir = with_id();
        let preview = [StatusStrategy::Preview];
        let adopts_all = |_: &str| true;
        let [(_, pull_request), (_, push), (_, local)] = runs_in();
        for env in [pull_request, push] {
            let cx = Settings {
                adopting: &adopts_all,
                peers: &no_peers,
                ..settings(dir.path(), &preview, env)
            };
            for (kind, platform) in [("sysdig-falco", "sysdig"), ("splunk-macros", "splunk")] {
                assert_eq!(cx.recreate_refusal(UUID, platform, "lab"), None);
                let refused = cx.name_keyed_refusal(kind, platform, "lab", false).unwrap();
                assert_eq!(refused.code, "deployment_state_unpersisted");
                assert!(
                    refused
                        .message
                        .starts_with(&format!("rule {kind} has no {platform} id"))
                );
                assert_eq!(cx.name_keyed_refusal(kind, platform, "lab", true), None);
            }
        }
        let cx = settings(dir.path(), &preview, local);
        assert_eq!(
            cx.name_keyed_refusal("sysdig-falco", "sysdig", "lab", false),
            None
        );
    }

    /// Row 3c: a run that cannot persist state never deletes a rule the
    /// shard binds on a tenant that accepts RELEASE, adopting platform or
    /// not; every other run does, as does that run on a PREVIEW-only tenant,
    /// and the binding is updated or disabled in every run.
    #[test]
    fn a_deletion_the_shard_binds_waits_for_a_run_that_persists_state() {
        let dir = with_id();
        let [(_, pull_request), (_, push), (_, local)] = runs_in();
        let release = [StatusStrategy::Release];
        let preview = [StatusStrategy::Preview];
        let deletes = |runs, env, persist, adopting: &dyn Fn(&str) -> bool| {
            Settings {
                persist,
                adopting,
                peers: &no_peers,
                ..settings(dir.path(), runs, env)
            }
            .plan(
                &OsFs,
                UUID,
                "sentinel_one",
                "lab",
                true,
                StatusStrategy::Deletion,
            )
        };
        for adopting in [&never as &dyn Fn(&str) -> bool, &s1_adopts] {
            for (runs, env, place) in [
                (&release[..], pull_request, "pull or merge request"),
                (&preview[..], push, "push"),
            ] {
                let kept = deletes(runs, env, false, adopting).unwrap_err();
                assert_eq!(kept.code, SHARD_KEPT);
                let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
                assert_eq!(
                    kept.message,
                    format!(
                        "rule {UUID} is bound to sentinel_one id 7 on tenant \"lab\" in {}, and \
                         this {place} run cannot persist state, so it neither deletes the rule \
                         nor removes its binding: nothing was sent. The production run \
                         (--strategy RELEASE on the default branch) deletes it after merge.",
                        shard.path.display()
                    )
                );
                // --persist-state-externally persists it.
                assert_eq!(
                    deletes(runs, env, true, adopting).map(|planning| planning.action),
                    Ok(Planned::Delete("7".into()))
                );
            }
            for (runs, env) in [(&release[..], push), (&preview[..], local)] {
                assert_eq!(
                    deletes(runs, env, false, adopting).map(|planning| planning.action),
                    Ok(Planned::Delete("7".into()))
                );
            }
            // On a PREVIEW-only tenant, a run that cannot persist state deletes.
            for env in [pull_request, push] {
                let cx = Settings {
                    adopting,
                    peers: &no_peers,
                    ..settings(dir.path(), &release, env)
                };
                assert_eq!(
                    cx.plan(
                        &OsFs,
                        UUID,
                        "sentinel_one",
                        "lab",
                        false,
                        StatusStrategy::Deletion
                    )
                    .map(|planning| planning.action),
                    Ok(Planned::Delete("7".into()))
                );
            }
            // An update or a disable of the bound rule goes ahead in every run.
            for (_, env) in runs_in() {
                for strategy in [StatusStrategy::Preview, StatusStrategy::Disablement] {
                    let cx = Settings {
                        adopting,
                        peers: &no_peers,
                        ..settings(dir.path(), &release, env)
                    };
                    assert_eq!(
                        cx.plan(&OsFs, UUID, "sentinel_one", "lab", true, strategy)
                            .map(|planning| planning.action),
                        Ok(Planned::Update("7".into()))
                    );
                }
            }
        }
    }

    /// A workspace whose rule UUID the inflight id record binds to
    /// `sentinel_one` id 41 on tenant `lab`, for pull request 9.
    fn with_record() -> tempfile::TempDir {
        use opentide_workspace::state::inflight::{Change, DeploymentRecord, Forge};
        let dir = tempfile::tempdir().unwrap();
        let mut record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
        let change = Change {
            forge: Forge::GitHub,
            number: 9,
            url: "https://github.com/o/r/pull/9".to_owned(),
            version: Some(1),
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        };
        record
            .bind("sentinel_one", "lab", &ExternalId::Int(41), change)
            .unwrap();
        record.save(&OsFs).unwrap();
        dir
    }

    /// The rule a shard's Sysdig binding replaces is read by tenant; none
    /// where nothing is pending, where nothing is bound, or in another rule.
    #[test]
    fn the_rule_a_shard_still_replaces_is_read_by_tenant() {
        let dir = tempfile::tempdir().unwrap();
        let shards = dir.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&shards).unwrap();
        std::fs::write(
            shards.join(format!("{UUID}.json")),
            format!(
                r#"{{"object_uuid":"{UUID}","platforms":{{"sysdig":{{"lab":{{"id":"43","name":"New","policies":[],"replaces":"42","replaces_name":"Old"}},"done":{{"id":"44","name":"New","policies":[]}}}}}},"schema":"deployment.state::1.0"}}"#
            ),
        )
        .unwrap();
        let cx = settings(dir.path(), &[], &none);
        let replaces = |tenant| cx.shard_replaces(&OsFs, UUID, tenant);
        assert_eq!(replaces("lab").as_deref(), Some("42"));
        assert_eq!(replaces("done"), None);
        assert_eq!(replaces("other"), None);
        let other = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9c";
        assert_eq!(cx.shard_replaces(&OsFs, other, "lab"), None);
    }

    /// The record's binding is read whatever the shard binds; none where the
    /// record holds none, or does not read.
    #[test]
    fn the_id_a_record_binds_is_read_beside_the_shards() {
        let dir = with_id();
        let recorded = with_record();
        let records = ".opentide/inflight/deployment";
        std::fs::create_dir_all(dir.path().join(records)).unwrap();
        let file = format!("{records}/{UUID}.json");
        std::fs::copy(recorded.path().join(&file), dir.path().join(&file)).unwrap();
        let cx = settings(dir.path(), &[], &none);
        let bound = |tenant| cx.record_bound(&OsFs, UUID, "sentinel_one", tenant);
        assert_eq!(bound("lab").as_deref(), Some("41"));
        assert_eq!(bound("other"), None);
        std::fs::write(dir.path().join(&file), "{").unwrap();
        assert_eq!(bound("lab"), None);
    }

    /// deployment 1.20, on a tenant that accepts RELEASE: a pull request's
    /// `DELETION` deletes the copy the inflight id record binds for it alone;
    /// one the record binds for another change is kept, and so is a
    /// HarfangLab binding that is the rule's UUID (a Sigma rule's address),
    /// even for this change alone. A PREVIEW-only tenant deletes through
    /// either, a HarfangLab file by its marker (#4852).
    #[test]
    fn a_pull_request_deletes_only_the_record_binding_it_holds_alone() {
        fn pr_9(name: &str) -> Option<String> {
            match name {
                "GITHUB_ACTIONS" => Some("true".to_owned()),
                "GITHUB_EVENT_NAME" => Some("pull_request".to_owned()),
                "INFLIGHT_CHANGE_JSON" => Some(
                    r#"{"platform": "github", "number": 9, "url": "https://github.com/o/r/pull/9"}"#
                        .to_owned(),
                ),
                _ => None,
            }
        }
        fn pr_10(name: &str) -> Option<String> {
            match name {
                "INFLIGHT_CHANGE_JSON" => Some(
                    r#"{"platform": "github", "number": 10, "url": "https://github.com/o/r/pull/10"}"#
                        .to_owned(),
                ),
                other => pr_9(other),
            }
        }
        use opentide_workspace::state::inflight::{Change, DeploymentRecord, Forge};
        let dir = with_record();
        let mut record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
        let change = Change {
            forge: Forge::GitHub,
            number: 9,
            url: "https://github.com/o/r/pull/9".to_owned(),
            version: Some(1),
            recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
            merged: false,
        };
        record
            .bind(
                "harfanglab",
                "lab",
                &ExternalId::Text(UUID.to_owned()),
                change,
            )
            .unwrap();
        record.save(&OsFs).unwrap();
        let env_9: Env<'static> = &pr_9;
        let env_10: Env<'static> = &pr_10;
        for (env, platform, deleted) in [
            (env_9, "sentinel_one", true),
            (env_10, "sentinel_one", false),
            (env_9, "harfanglab", false),
        ] {
            let adopting = |name: &str| name == "harfanglab";
            let planning = Settings {
                adopting: &adopting,
                ..settings(dir.path(), &ALL, env)
            };
            for release_tenant in [false, true] {
                let planned = planning.plan(
                    &OsFs,
                    UUID,
                    platform,
                    "lab",
                    release_tenant,
                    StatusStrategy::Deletion,
                );
                let case = format!("{platform} release={release_tenant} deleted={deleted}");
                if platform == "harfanglab" && !release_tenant {
                    // The uuid is no file's id: the file is looked up.
                    let action = planned.map(|planned| planned.action);
                    assert!(matches!(action, Ok(Planned::Adopt)), "{case}: {action:?}");
                } else if deleted || !release_tenant {
                    assert!(
                        matches!(
                            planned,
                            Ok(Planning {
                                action: Planned::Delete(_),
                                ..
                            })
                        ),
                        "{case}: {planned:?}"
                    );
                } else {
                    assert_eq!(planned.unwrap_err().code, SHARD_KEPT, "{case}");
                }
            }
        }
    }

    /// Only a pull or merge request run that does not persist state records
    /// in the inflight id record; `--persist-state-externally` and a push or
    /// local run, whatever their strategies, do not.
    #[test]
    fn only_a_pull_request_run_that_does_not_persist_records_inflight() {
        let dir = tempfile::tempdir().unwrap();
        for (place, env) in runs_in() {
            for runs in [&[StatusStrategy::Preview][..], &ALL[..]] {
                let mut planning = settings(dir.path(), runs, env);
                assert_eq!(
                    planning.records_inflight(),
                    place == "pull request",
                    "{place} {runs:?}"
                );
                planning.persist = true;
                assert!(!planning.records_inflight(), "{place} {runs:?}");
            }
        }
    }

    /// A pull request run reads the record before the shard: one that does
    /// not read refuses the rule even where the shard binds it. A push or
    /// local run does not read it, and plans by the shard.
    #[test]
    fn an_unreadable_record_refuses_a_pull_request_run_whatever_the_shard_holds() {
        let dir = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Int(7))
            .unwrap();
        shard.save(&OsFs).unwrap();
        let records = opentide_workspace::state::inflight::record_dir(dir.path());
        std::fs::create_dir_all(&records).unwrap();
        std::fs::write(records.join(format!("{UUID}.json")), "{ not json").unwrap();
        for (place, env) in runs_in() {
            let planning = settings(dir.path(), &ALL, env);
            let plan = planning
                .plan(
                    &OsFs,
                    UUID,
                    "sentinel_one",
                    "lab",
                    false,
                    StatusStrategy::Preview,
                )
                .map(|planning| planning.action);
            if place == "pull request" {
                assert!(plan.is_err(), "{place}: {plan:?}");
            } else {
                assert_eq!(plan.unwrap(), Planned::Update("7".to_owned()), "{place}");
            }
        }
    }

    /// #4763: a record that lists this change alone does not say that the rule
    /// is its own while no shard binds it. What production deploys does: on the
    /// tenant when it accepts `RELEASE`, and on each peer of its backend the
    /// shard binds nothing on. A tip that cannot tell keeps the rule. A run
    /// that persists state asks nothing.
    #[test]
    fn a_rule_production_deploys_is_kept_while_no_shard_binds_it() {
        fn pr_9(name: &str) -> Option<String> {
            match name {
                "GITHUB_ACTIONS" => Some("true".to_owned()),
                "GITHUB_EVENT_NAME" => Some("pull_request".to_owned()),
                "INFLIGHT_CHANGE_JSON" => Some(
                    r#"{"platform": "github", "number": 9, "url": "https://github.com/o/r/pull/9"}"#
                        .to_owned(),
                ),
                _ => None,
            }
        }
        let peer = |tenant: &str| Peer {
            tenant: tenant.to_owned(),
            certain: true,
        };
        let peers = |_: &str, _: &str| vec![peer("bound"), peer("unbound")];
        let dir = with_record();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        shard
            .set("sentinel_one", "bound", &ExternalId::Int(7))
            .unwrap();
        shard.save(&OsFs).unwrap();
        let told = |answer: Result<Option<&str>, &str>, release_tenant, persist| {
            let asked = std::cell::RefCell::new(Vec::new());
            let answers = |uuid: &str, platform: &str, tenants: &[String]| {
                assert_eq!((uuid, platform), (UUID, "sentinel_one"));
                asked.borrow_mut().extend_from_slice(tenants);
                answer
                    .map(|name| name.map(str::to_owned))
                    .map_err(str::to_owned)
            };
            let plan = Settings {
                persist,
                peers: &peers,
                deployed_on: &answers,
                ..settings(dir.path(), &ALL, &pr_9)
            }
            .plan(
                &OsFs,
                UUID,
                "sentinel_one",
                "lab",
                release_tenant,
                StatusStrategy::Deletion,
            );
            (plan, asked.take())
        };
        for (release_tenant, asked) in [(true, vec!["lab", "unbound"]), (false, vec!["unbound"])] {
            for (answer, why) in [
                (Ok(Some("unbound")), "a production run deploys it there"),
                (Err("not fetched"), "is not known (not fetched)"),
            ] {
                let (plan, names) = told(answer, release_tenant, false);
                let kept = plan.unwrap_err();
                assert_eq!(kept.code, SHARD_KEPT);
                assert!(kept.message.contains(why), "{}", kept.message);
                assert_eq!(names, asked);
            }
            let (plan, names) = told(Ok(None), release_tenant, false);
            assert_eq!(plan.unwrap().action, Planned::Delete("41".to_owned()));
            assert_eq!(names, asked);
        }
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        let production = |_: &str, _: &str, _: &[String]| Ok(Some("lab".to_owned()));
        let kept = |persist| {
            Settings {
                persist,
                deployed_on: &production,
                ..settings(dir.path(), &ALL, &pr_9)
            }
            .unwritten_production(UUID, ("sentinel_one", "lab"), &shard, true)
        };
        assert!(kept(false).is_some());
        assert_eq!(kept(true), None);
        assert_eq!(told(Ok(None), true, true).1, Vec::<String>::new());
    }

    /// A pull request run plans through the record's binding when the shard
    /// has none: an update, or a delete (row 3c does not keep it). On a
    /// tenant that accepts RELEASE, a run that names no change holds no
    /// binding alone, so its delete is kept (deployment 1.20). A push or local
    /// run does not read the record.
    #[test]
    fn a_pull_request_run_plans_through_the_records_binding() {
        let dir = with_record();
        for (place, env) in runs_in() {
            let mut planning = settings(dir.path(), &ALL, env);
            planning.adopting = &s1_adopts;
            for release_tenant in [false, true] {
                let plan = |strategy| {
                    planning
                        .plan(
                            &OsFs,
                            UUID,
                            "sentinel_one",
                            " lab ",
                            release_tenant,
                            strategy,
                        )
                        .map(|planning| planning.action)
                };
                let (update, delete) = if place == "pull request" {
                    (
                        Planned::Update("41".to_owned()),
                        Planned::Delete("41".to_owned()),
                    )
                } else {
                    (Planned::Adopt, Planned::Adopt)
                };
                assert_eq!(plan(StatusStrategy::Preview).unwrap(), update, "{place}");
                if place == "pull request" && release_tenant {
                    let kept = plan(StatusStrategy::Deletion).unwrap_err();
                    assert_eq!(kept.code, SHARD_KEPT, "{place}");
                } else {
                    assert_eq!(plan(StatusStrategy::Deletion).unwrap(), delete, "{place}");
                }
            }
            // Another tenant's or platform's binding is not this one's.
            assert_eq!(
                planning
                    .plan(
                        &OsFs,
                        UUID,
                        "sentinel_one",
                        "other",
                        false,
                        StatusStrategy::Preview
                    )
                    .unwrap()
                    .action,
                Planned::Adopt,
                "{place}"
            );
        }
    }

    /// `production` shares its backend with `staging`, certainly or perhaps.
    fn beside_production(certain: bool) -> impl Fn(&str, &str) -> Vec<Peer> {
        move |_, tenant| {
            assert_eq!(tenant, "staging");
            vec![Peer {
                tenant: "production".into(),
                certain,
            }]
        }
    }

    fn pull_request(name: &str) -> Option<String> {
        match name {
            "GITHUB_ACTIONS" => Some("true".into()),
            "GITHUB_EVENT_NAME" => Some("pull_request".into()),
            _ => None,
        }
    }

    /// #4606: with nothing recorded on `staging`, the rule its marker finds
    /// may be production's: a pull request's deletion does not look it up, a
    /// request that adopts it keeps it, and the binding named is
    /// production's. A run that persists state goes by the tenant's own.
    #[test]
    fn an_unbound_rule_is_productions_on_a_backend_it_shares() {
        let bound = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, bound.path(), UUID).unwrap();
        shard
            .set("sentinel_one", "production", &ExternalId::Int(7))
            .unwrap();
        shard.save(&OsFs).unwrap();
        let empty = tempfile::tempdir().unwrap();
        let s1 = "sentinel_one";
        for certain in [true, false] {
            let peers = beside_production(certain);
            let reach = if certain { "reaches" } else { "may reach" };
            let why =
                format!("tenant \"staging\" {reach} the same backend as tenant \"production\"");
            for (dir, id) in [(&bound, Some("7")), (&empty, None)] {
                let mut cx = settings(dir.path(), &[], &pull_request);
                cx.adopting = &s1_adopts;
                cx.peers = &peers;
                let deletion = cx
                    .plan(&OsFs, UUID, s1, "staging", false, StatusStrategy::Deletion)
                    .unwrap_err();
                assert_eq!(deletion.code, SHARD_KEPT);
                assert!(deletion.message.contains(&why), "{}", deletion.message);
                assert_eq!(
                    deletion.message.contains("id 7 on tenant \"production\""),
                    id.is_some(),
                    "{}",
                    deletion.message
                );
                let deploy = cx.plan(&OsFs, UUID, s1, "staging", false, StatusStrategy::Release);
                assert_eq!(deploy.unwrap().action, Planned::Adopt);
                let kept = cx.bound_kept(&OsFs, UUID, s1, "staging", false);
                assert_eq!(kept.is_some(), id.is_some());
                assert_eq!(cx.shard_bound(&OsFs, UUID, s1, "staging").as_deref(), id);
                assert!(cx.leaves_production(s1, "staging", false));

                let mut local = settings(dir.path(), &[], &none);
                local.adopting = &s1_adopts;
                local.peers = &peers;
                let deletion =
                    local.plan(&OsFs, UUID, s1, "staging", false, StatusStrategy::Deletion);
                assert_eq!(deletion.unwrap().action, Planned::Adopt);
                assert_eq!(local.bound_kept(&OsFs, UUID, s1, "staging", false), None);
                assert_eq!(local.shard_bound(&OsFs, UUID, s1, "staging"), None);
                assert!(!local.leaves_production(s1, "staging", false));
            }
        }
    }

    /// #4895: a copy of its own on `staging`, whether the record or the shard
    /// binds it, may be gone, and its marker then finds production's rule: the
    /// request is told which that one is. Not in a run that persists state,
    /// nor where production's tenant is bound to nothing.
    #[test]
    fn a_copy_of_its_own_is_told_of_productions_rule() {
        let s1 = "sentinel_one";
        let peers = beside_production(true);
        let told = |bindings: &[(&str, i64)], env| {
            let dir = tempfile::tempdir().unwrap();
            let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
            for (tenant, id) in bindings {
                shard.set(s1, tenant, &ExternalId::Int(*id)).unwrap();
            }
            shard.save(&OsFs).unwrap();
            let mut cx = settings(dir.path(), &[], env);
            cx.adopting = &s1_adopts;
            cx.peers = &peers;
            cx.kept_elsewhere(&OsFs, UUID, s1, "staging")
        };
        for bindings in [
            &[("production", 7)][..],
            &[("production", 7), ("staging", 41)],
        ] {
            let (id, kept) = told(bindings, &pull_request).unwrap();
            assert_eq!(id, "7");
            assert_eq!(kept.code, SHARD_KEPT);
            assert_eq!(told(bindings, &none), None);
        }
        assert_eq!(told(&[("staging", 41)], &pull_request), None);
    }

    /// #4606 on Sysdig: the rule production's binding still replaces is the
    /// one a request to `staging` must keep too.
    #[test]
    fn the_rule_productions_binding_replaces_is_read_through_its_backend() {
        use opentide_workspace::state::sysdig::{Recorded, Replaced, SysdigBinding};
        let dir = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        let recorded = Recorded::new("New", []).replacing(Some(Replaced::new("41", "Old")));
        shard
            .set_sysdig("production", &SysdigBinding::new("42", recorded))
            .unwrap();
        shard.save(&OsFs).unwrap();
        let peers = beside_production(true);
        let mut cx = settings(dir.path(), &[], &pull_request);
        assert_eq!(cx.shard_replaces(&OsFs, UUID, "staging"), None);
        cx.peers = &peers;
        assert_eq!(
            cx.shard_replaces(&OsFs, UUID, "staging").as_deref(),
            Some("41")
        );
        assert_eq!(
            cx.shard_replaces(&OsFs, UUID, "production").as_deref(),
            Some("41")
        );
    }
}
