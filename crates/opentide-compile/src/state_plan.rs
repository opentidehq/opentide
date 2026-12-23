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

    /// Whether this run leaves what production deployed on a tenant that
    /// accepts `RELEASE` (*release_tenant*): it cannot persist state, so it
    /// deletes nothing production may own there (deployment 1.21, "In a run
    /// that cannot persist state"), a Splunk rename's earlier names included.
    #[must_use]
    pub fn leaves_production(&self, release_tenant: bool) -> bool {
        release_tenant && self.cannot_persist().is_some()
    }

    /// Row 3c's guard, shared by a status-driven deletion and a `--prune`
    /// retirement: the [`SHARD_KEPT`] warning when a delete of the rule
    /// *uuid*, which the shard at *path* binds to *id* on *tenant* of
    /// *platform*, must not be sent: the tenant accepts `RELEASE`
    /// (*release_tenant*) and this run cannot persist state. `None` when the
    /// delete may go (a `PREVIEW`-only tenant, or a run that persists).
    #[must_use]
    pub fn shard_kept(
        &self,
        uuid: &str,
        platform: &str,
        tenant: &str,
        id: &str,
        path: &Path,
        release_tenant: bool,
    ) -> Option<StateError> {
        if !release_tenant {
            return None;
        }
        let place = self.cannot_persist()?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is bound to {platform} id {id} on tenant {:?} in {}, and \
                 this {place} run cannot persist state, so it neither deletes the rule \
                 nor removes its binding: nothing was sent. The production run \
                 (--strategy RELEASE on the default branch) deletes it after merge.",
                tenant.trim(),
                path.display(),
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
        if !release_tenant {
            return None;
        }
        let place = self.cannot_persist()?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is addressed on {platform} tenant {:?} by {address}, which the \
                 default branch may deploy there, and this {place} run cannot persist state, \
                 so it does not delete it: nothing was sent. The production run \
                 (--strategy RELEASE on the default branch) deletes it after merge.",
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
    /// alone ([`held_by_this_change`](Self::held_by_this_change)). `None` on a
    /// tenant that does not accept `RELEASE` (*release_tenant*), or in a run
    /// that persists state.
    fn record_delete_kept(
        &self,
        record: &DeploymentRecord,
        uuid: &str,
        (platform, tenant): (&str, &str),
        id: &str,
        release_tenant: bool,
    ) -> Option<StateError> {
        if platform == crate::harfanglab::PLATFORM && id == uuid {
            return self.address_kept(uuid, platform, tenant, id, release_tenant);
        }
        if self.held_by_this_change(record, platform, tenant) {
            return None;
        }
        self.record_kept(uuid, platform, tenant, id, release_tenant)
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
        release_tenant: bool,
    ) -> Option<StateError> {
        if !release_tenant {
            return None;
        }
        let place = self.cannot_persist()?;
        Some(StateError {
            code: SHARD_KEPT,
            message: format!(
                "rule {uuid} is bound to {platform} id {id} on tenant {:?} by the inflight id \
                 record, which lists another pull or merge request for it, and this {place} run \
                 cannot persist state, so it does not delete it: nothing was sent. The production run \
                 (--strategy RELEASE on the default branch) deletes it after merge, or opentide \
                 deploy retire-staging once no open change lists it.",
                tenant.trim(),
            ),
        })
    }

    /// [`shard_kept`](Self::shard_kept) for the binding of *uuid* on
    /// *tenant*, read from the shard through *fs*: a `--prune` retirement,
    /// or any request whose deployer could delete or replace the bound rule
    /// (a Sysdig rename). `None` without a binding, or when it may change.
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
        let id = shard.get(platform, tenant)?;
        self.shard_kept(uuid, platform, tenant, id, &shard.path, release_tenant)
    }

    /// The id the shard of *uuid* binds on *tenant* of *platform*, read
    /// through *fs*: the rule row 3c keeps. `None` without one, or when the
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
        shard.get(platform, tenant).map(str::to_owned)
    }

    /// The id of the Sysdig rule that the shard's binding of *uuid* on
    /// *tenant* still `replaces`, read through *fs*: production's too, until
    /// a run that persists state retires it. `None` without one, or when the
    /// shard cannot be read.
    #[must_use]
    pub fn shard_replaces(&self, fs: &dyn FileSystem, uuid: &str, tenant: &str) -> Option<String> {
        let shard = Shard::load(fs, self.root, uuid).ok()?;
        let replaced = shard.sysdig_binding(tenant)?.recorded.replaces?;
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
                    self.shard_kept(uuid, platform, tenant, id, &shard.path, release_tenant)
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
        // A pull or merge request run reads the inflight id record after the
        // shard: the binding an earlier run of a change made (this one's or
        // another's) is updated, or deleted, through it. Deleting it is not
        // row 3c: the shard keeps no binding there.
        if let Some((record, id)) = record
            .as_ref()
            .and_then(|record| record.get(platform, tenant).map(|id| (record, id)))
        {
            if strategy == StatusStrategy::Deletion
                && let Some(error) =
                    self.record_delete_kept(record, uuid, (platform, tenant), id, release_tenant)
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
            return Err(StateError {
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
            });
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
        }
    }

    fn never(_: &str) -> bool {
        false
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
    /// either.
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
            let planning = settings(dir.path(), &ALL, env);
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
                if deleted || !release_tenant {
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
}
