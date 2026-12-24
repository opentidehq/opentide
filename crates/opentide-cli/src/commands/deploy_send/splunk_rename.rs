//! Verus: out of scope (rule 4): which earlier names a Splunk rename may delete, read from deployment state on disk.
//!
//! A Splunk rename's cleanup in a run that cannot persist state (deployment
//! 1.21, splunk-1.0 1.10 "Pull-request staging", #4587). After it writes a
//! rule under its name now, the Splunk deployer deletes the saved searches
//! an earlier name of the rule left (#1657). On a tenant that accepts
//! `RELEASE` such a run deletes none: an earlier name is production's, or,
//! when this change alone recorded it, the record moves it to its
//! `duplicates` for the staging cleanup. On a `PREVIEW`-only tenant a pull
//! or merge request run deletes only the name the record binds for this
//! change, with no other but merged ones, and those under its `duplicates`,
//! and a binding another open change also holds is not renamed at all: the
//! record has one binding for the rule on the tenant, which that change reads
//! as its copy.

use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::RenameCleanup;
use opentide_connectors::splunk::RENAMED_KEPT;
use opentide_workspace::OsFs;
use opentide_workspace::state::inflight::DeploymentRecord;

use super::{Batch, Sender};
use crate::commands::deploy_retire::{ChangeId, held_by, this_change};
use crate::commands::deploy_state::StateError;

const PLATFORM: &str = "splunk";

/// What a Splunk rule's write does with its earlier names on a tenant.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Rename {
    /// Send the rule, its cleanup limited as this says.
    Send(RenameCleanup),
    /// Send nothing: the record's binding of the rule on the tenant is
    /// another open change's copy under an earlier name, which a write
    /// under the new name would take from it (`splunk_renamed_search_kept`).
    Shared(StateError),
}

/// The inflight id record a run reads for a Splunk rule: `None` in a run
/// that does not record, the error when it does not read.
pub(super) type Record<'a> = Option<Result<&'a DeploymentRecord, &'a StateError>>;

/// How a run that cannot persist state may clean up after a Splunk rule
/// written at *address* on *tenant* (retired, when *deleting*):
/// *leaves_production*, the tenant accepts `RELEASE` and the run cannot
/// persist state; *record*, the inflight id record a pull or merge request
/// run reads, whose *change* this run is. On such a tenant *staged* says
/// whether the record write moves a name it binds to `duplicates` (the
/// target branch's tip read, the name not production's). Every other run
/// cleans up every earlier name.
pub(super) fn decide(
    leaves_production: bool,
    record: Record<'_>,
    (tenant, uuid, address): (&str, &str, &str),
    change: Option<ChangeId>,
    (deleting, staged): (bool, &dyn Fn(&str) -> bool),
) -> Rename {
    let read = record.and_then(Result::ok);
    // The earlier name the record binds, when *held* says its changes leave
    // it to this one.
    let earlier = |held: &dyn Fn(&DeploymentRecord, ChangeId) -> bool| {
        let record = read?;
        held(record, change?)
            .then(|| record.get(PLATFORM, tenant))
            .flatten()
            .filter(|held| *held != address)
            .map(str::to_owned)
    };
    // For this change alone.
    let own = || earlier(&|record, change| held_by(record, PLATFORM, tenant, change));
    if leaves_production {
        return Rename::Send(RenameCleanup::Nothing {
            own: own().filter(|own| staged(own)),
        });
    }
    let Some(record) = record else {
        return Rename::Send(RenameCleanup::All);
    };
    // An earlier name under `duplicates` is the cleanup's to delete whatever
    // change made it: a rename whose delete failed left it there (#4646), or
    // a replay that kept another run's name. A change that still uses it
    // creates it again on its next run.
    let names = || {
        let listed = read
            .and_then(|record| record.duplicates.get(PLATFORM)?.get(tenant.trim()))
            .into_iter()
            .flatten()
            .filter_map(|entry| entry.as_str())
            .filter(|listed| *listed != address)
            .map(str::to_owned);
        // A merged change's copy is the tenant's state, which a rename
        // moves, as an update by id does (#4694). A retirement leaves it to
        // the staging cleanup, once this change has merged.
        let moved = if deleting {
            own()
        } else {
            earlier(&|record, change| !held_by_another(record, tenant, Some(change)))
        };
        moved.into_iter().chain(listed).collect()
    };
    if deleting {
        return Rename::Send(RenameCleanup::Only { names: names() });
    }
    let record = match record {
        Ok(record) => record,
        // What the record binds is not known: another change may hold an
        // earlier name, which a write under this one would take from it.
        Err(error) => {
            return Rename::Shared(StateError {
                code: RENAMED_KEPT,
                message: format!(
                    "the inflight id record of rule {uuid} cannot be read ({}), so whether \
                     another open pull or merge request holds an earlier name of it on tenant \
                     {:?} is not known: nothing was sent. Fix the record and run again.",
                    error.message,
                    tenant.trim()
                ),
            });
        }
    };
    if let Some(held) = record.get(PLATFORM, tenant).filter(|held| *held != address)
        && held_by_another(record, tenant, change)
    {
        let why = if change.is_some() {
            "which another open pull or merge request also holds in the inflight id record"
        } else {
            "which an open pull or merge request holds in the inflight id record, and this run \
             names no change of its own"
        };
        let staged = if change.is_some() {
            " The rename is staged by the first run in which no other open change holds the binding."
        } else {
            ""
        };
        return Rename::Shared(StateError {
            code: RENAMED_KEPT,
            message: format!(
                "rule {uuid} is recorded on tenant {:?} as saved search {held:?}, {why}, so this \
                 run neither creates {address:?} nor deletes {held:?}: nothing was sent.{staged}",
                tenant.trim()
            ),
        });
    }
    Rename::Send(RenameCleanup::Only { names: names() })
}

/// Whether a change other than *change* holds *record*'s binding of the rule
/// on *tenant*: one that has not merged, whose copy it is. A merged one holds
/// nothing back (#4694), but from a run that names no change of its own,
/// which has nothing to bind a new name to.
fn held_by_another(record: &DeploymentRecord, tenant: &str, change: Option<ChangeId>) -> bool {
    record.changes_of(PLATFORM, tenant).iter().any(|listed| {
        change.is_none_or(|change| change != (listed.forge, listed.number) && !listed.merged)
    })
}

impl Sender<'_, '_> {
    /// A Splunk rule's *request* (a retirement when *deleting*), its rename
    /// cleanup limited as [`decide`] says, or the rule reported `skipped`
    /// with `splunk_renamed_search_kept` when nothing may be sent.
    pub(super) fn splunk_send(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        result: super::RuleResult,
        request: opentide_connectors::connector::DeployRequest,
        deleting: bool,
        log: &mut super::DeployLog<'_>,
    ) -> super::Prep {
        let address = request.rule_id.clone();
        match self.splunk_rename(batch, &rule.uuid, &address, deleting) {
            Rename::Send(cleanup) => super::Prep::Send(Box::new(super::Outgoing {
                result,
                request: request.with_rename_cleanup(cleanup),
                stored: None,
                refusal: None,
                absent_on_not_found: false,
                names_rule: false,
                verb: "",
            })),
            Rename::Shared(error) => {
                let tenant = batch.tenant.name.as_str();
                self.report_failure(&error, &rule.uuid, PLATFORM, tenant);
                log.skipped(PLATFORM, tenant, &rule.uuid, &rule.name, &error.message);
                super::Prep::Next
            }
        }
    }

    /// The *request* of a `--prune` *retirement* on *platform*: on Splunk,
    /// its rename cleanup limited as [`decide`] says on the tenant of
    /// *batch*, as a `DELETION` status's is, and only the rule's marked
    /// saved search deleted where the rule may never have been (#4709). A
    /// retirement is never held back.
    pub(super) fn splunk_retirement(
        &self,
        platform: &str,
        batch: &Batch,
        retirement: &super::super::deploy_retire::Retirement,
        request: opentide_connectors::connector::DeployRequest,
    ) -> opentide_connectors::connector::DeployRequest {
        if platform != PLATFORM {
            return request;
        }
        let request = if retirement.unproven {
            request.only_marked()
        } else {
            request
        };
        match self.splunk_rename(batch, &retirement.uuid, &request.rule_id, true) {
            Rename::Send(cleanup) => request.with_rename_cleanup(cleanup),
            Rename::Shared(_) => request,
        }
    }

    /// [`decide`] for the rule *uuid* written at *address* (or retired,
    /// *deleting*) on the tenant of *batch*.
    pub(super) fn splunk_rename(
        &self,
        batch: &Batch,
        uuid: &str,
        address: &str,
        deleting: bool,
    ) -> Rename {
        let tenant = batch.tenant.name.as_str();
        let release_tenant = opentide_compile::plan::Tenant::from_config(&batch.table)
            .strategies
            .contains(&StatusStrategy::Release);
        let leaves_production = self
            .with_planning(|planning| planning.leaves_production(PLATFORM, tenant, release_tenant));
        let record = self
            .records()
            .then(|| DeploymentRecord::load(&OsFs, self.workspace.root(), uuid));
        // The record write moves a name this change held to `duplicates`
        // only when the tip says what production deploys, and not that name
        // (`derived_effect`).
        let staged = |held: &str| {
            !deleting
                && self.tenant_table(PLATFORM, tenant).is_some_and(|table| {
                    self.production_deploys(PLATFORM, table, address).is_some()
                        && self.production_deploys(PLATFORM, table, held) == Some(false)
                })
                // Nor one production deploys through another tenant of the
                // instance and app.
                && super::release_peers(self.compile.config, PLATFORM, tenant, self.cx.env)
                    .iter()
                    .all(|peer| {
                        self.tenant_table(PLATFORM, &peer.tenant)
                            .is_some_and(|table| {
                                self.production_deploys(PLATFORM, table, held) == Some(false)
                            })
                    })
        };
        let mut rename = decide(
            leaves_production,
            record.as_ref().map(Result::as_ref),
            (tenant, uuid, address),
            this_change(self.cx.env),
            (deleting, &staged),
        );
        if let Rename::Send(RenameCleanup::Nothing { own }) = &mut rename
            && let Some(shared) = self.with_planning(|planning| {
                planning.production_elsewhere(PLATFORM, tenant, release_tenant)
            })
        {
            let own = own.take();
            rename = Rename::Send(RenameCleanup::NothingShared { own, shared });
        }
        rename
    }
}

/// The dry run's [`decide`] for a planned *change* (`kept: true` and the
/// reason on its row, as a kept delete has): the warning when the run would
/// send nothing for a Splunk rule written on a `PREVIEW`-only tenant of a
/// run that records the inflight id record (*runs*, *persist*, *env*): its
/// binding another open change also holds under an earlier name, or a
/// record that does not read. The record is read through the workspace's
/// file system: the folded scratch for a dry run. `None` for any other
/// change.
pub(crate) fn kept_rename(
    workspace: &opentide_workspace::Workspace,
    owned: &opentide_compile::Owned,
    change: &opentide_compile::plan::Change,
    (runs, persist): (&[StatusStrategy], bool),
    env: &crate::env::Env,
) -> Option<StateError> {
    if change.platform != PLATFORM || change.action == "delete" || change.retired {
        return None;
    }
    let tenant = change.tenant.as_deref()?;
    let tables = opentide_compile::plan::tenants(
        &owned.config,
        &opentide_schema::platforms::PlatformKey::new(PLATFORM),
    );
    let table = tables.iter().find(|table| table.name == tenant)?;
    let release_tenant = opentide_compile::plan::Tenant::from_config(table)
        .strategies
        .contains(&StatusStrategy::Release);
    let root = workspace.root();
    if release_tenant
        || !super::records_inflight(root, runs, persist, env)
        || !super::release_peers(&owned.config, PLATFORM, tenant, env).is_empty()
    {
        return None;
    }
    let record = DeploymentRecord::load(workspace.fs().as_ref(), root, &change.uuid);
    let rule = workspace
        .index()
        .get("rule", &change.uuid)
        .and_then(|object| {
            Some(opentide_compile::Rule::new(
                object.root()?,
                Some(object.path.to_string_lossy().into_owned()),
            ))
        })?;
    let compile = owned.context(workspace.index());
    let address = super::derived::address_of(&compile, PLATFORM, &rule, table)
        .ok()
        .flatten()?;
    match decide(
        false,
        Some(record.as_ref()),
        (tenant, &change.uuid, &address),
        this_change(env),
        (false, &|_| false),
    ) {
        Rename::Shared(error) => Some(error),
        Rename::Send(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use opentide_workspace::state::inflight::Forge;

    use super::*;

    const UUID: &str = "00000000-0000-4000-8099-000000004587";

    /// A record binding `splunk`'s tenant `lab` to *name*, held by the
    /// GitHub pull requests *numbers*.
    fn record(name: &str, numbers: &[u64]) -> (tempfile::TempDir, DeploymentRecord) {
        record_with(name, numbers, &[])
    }

    /// As [`record`], those of *merged* marked merged.
    fn record_with(
        name: &str,
        numbers: &[u64],
        merged: &[u64],
    ) -> (tempfile::TempDir, DeploymentRecord) {
        let dir = tempfile::tempdir().unwrap();
        let changes: Vec<String> = numbers
            .iter()
            .map(|number| {
                let merged = if merged.contains(number) {
                    "\"merged\": true, "
                } else {
                    ""
                };
                format!(
                    "{{{merged}\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \
                     \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/{number}\", \
                     \"version\": 1}}"
                )
            })
            .collect();
        let path = dir
            .path()
            .join(format!(".opentide/inflight/deployment/{UUID}.json"));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(
            &path,
            format!(
                "{{\"changes\": {{\"splunk\": {{\"lab\": [{}]}}}}, \"object_uuid\": \"{UUID}\", \
                 \"platforms\": {{\"splunk\": {{\"lab\": \"{name}\"}}}}, \"schema\": \
                 \"inflight.deployment::1.0\"}}\n",
                changes.join(", ")
            ),
        )
        .unwrap();
        let record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
        (dir, record)
    }

    fn pr(number: u64) -> Option<ChangeId> {
        Some((Forge::GitHub, number))
    }

    fn preview(record: &DeploymentRecord, change: Option<ChangeId>, deleting: bool) -> Rename {
        decide(
            false,
            Some(Ok(record)),
            ("lab", UUID, "New"),
            change,
            (deleting, &|_| true),
        )
    }

    /// [`decide`] on a tenant that accepts `RELEASE`, in a run that cannot
    /// persist state, whose record write moves *staged* names.
    fn release(
        record: &DeploymentRecord,
        change: Option<ChangeId>,
        staged: &dyn Fn(&str) -> bool,
    ) -> Rename {
        decide(
            true,
            Some(Ok(record)),
            ("lab", UUID, "New"),
            change,
            (false, staged),
        )
    }

    #[test]
    fn a_retirement_is_never_held_back_by_another_changes_binding() {
        let (_dir, record) = record("Old", &[7]);
        assert_eq!(
            preview(&record, pr(41), true),
            Rename::Send(RenameCleanup::Only { names: Vec::new() })
        );
        assert!(matches!(preview(&record, pr(41), false), Rename::Shared(_)));
    }

    /// #4694: on a `PREVIEW`-only tenant a merged change's copy is the
    /// tenant's state, which a later change renames; another open change, or
    /// a run that names none, still holds it back. A retirement, and a run on
    /// a tenant that accepts `RELEASE`, take only this change's own.
    #[test]
    fn a_merged_changes_binding_does_not_hold_a_rename_back() {
        let only = |names: &[&str]| {
            Rename::Send(RenameCleanup::Only {
                names: names.iter().map(|name| (*name).to_owned()).collect(),
            })
        };
        for (numbers, merged, held) in [
            (&[7][..], &[7][..], false),
            (&[7, 41], &[7], false),
            (&[7, 8], &[7, 8], false),
            (&[7, 8], &[7], true),
            (&[7, 41], &[], true),
            (&[7, 41], &[41], true),
        ] {
            let (_dir, record) = record_with("Old", numbers, merged);
            let rename = preview(&record, pr(41), false);
            if held {
                assert!(
                    matches!(rename, Rename::Shared(_)),
                    "{numbers:?} {merged:?}"
                );
            } else {
                assert_eq!(rename, only(&["Old"]), "{numbers:?} {merged:?}");
            }
            assert!(matches!(preview(&record, None, false), Rename::Shared(_)));
            assert_eq!(preview(&record, pr(41), true), only(&[]));
            assert_eq!(
                release(&record, pr(41), &|_| true),
                Rename::Send(RenameCleanup::Nothing { own: None })
            );
        }
    }

    #[test]
    fn a_run_naming_no_change_owns_no_binding_and_renames_no_held_one() {
        let (_dir, record) = record("Old", &[41]);
        let Rename::Shared(kept) = preview(&record, None, false) else {
            panic!("held back");
        };
        assert!(kept.message.contains("names no change of its own"));
        assert!(!kept.message.contains("this change holds"));
        let (_dir, shared) = self::record("Old", &[7, 41]);
        let Rename::Shared(kept) = preview(&shared, pr(41), false) else {
            panic!("held back");
        };
        assert!(
            kept.message
                .contains("another open pull or merge request also holds")
        );
        assert_eq!(
            release(&record, None, &|_| true),
            Rename::Send(RenameCleanup::Nothing { own: None })
        );
    }

    #[test]
    fn a_record_that_does_not_read_holds_back_a_write_but_not_a_retirement() {
        let error = StateError {
            code: "deployment_state_shape",
            message: "bad".to_owned(),
        };
        let unread = |deleting| {
            decide(
                false,
                Some(Err(&error)),
                ("lab", UUID, "New"),
                pr(41),
                (deleting, &|_| true),
            )
        };
        assert!(
            matches!(unread(false), Rename::Shared(kept) if kept.code == RENAMED_KEPT && kept.message.contains("cannot be read (bad)"))
        );
        assert_eq!(
            unread(true),
            Rename::Send(RenameCleanup::Only { names: Vec::new() })
        );
    }

    #[test]
    fn a_binding_already_at_the_new_name_is_no_rename() {
        let (_dir, record) = record("New", &[7, 41]);
        assert_eq!(
            preview(&record, pr(41), false),
            Rename::Send(RenameCleanup::Only { names: Vec::new() })
        );
        let (_dir, alone) = record_alone();
        assert_eq!(
            release(&alone, pr(41), &|_| true),
            Rename::Send(RenameCleanup::Nothing { own: None })
        );
    }

    /// The binding at the new name, held by pull request 41 alone.
    fn record_alone() -> (tempfile::TempDir, DeploymentRecord) {
        record("New", &[41])
    }

    #[test]
    fn this_changes_own_earlier_name_is_the_only_one_named() {
        let (_dir, record) = record("Old", &[41]);
        assert_eq!(
            preview(&record, pr(41), false),
            Rename::Send(RenameCleanup::Only {
                names: vec!["Old".to_owned()]
            })
        );
        assert_eq!(
            release(&record, pr(41), &|_| true),
            Rename::Send(RenameCleanup::Nothing {
                own: Some("Old".to_owned()),
            })
        );
        // The tip unread, or the name production's: the record keeps it, so
        // the cleanup does not say it moved.
        assert_eq!(
            release(&record, pr(41), &|_| false),
            Rename::Send(RenameCleanup::Nothing { own: None })
        );
        assert_eq!(
            decide(
                false,
                None,
                ("lab", UUID, "New"),
                pr(41),
                (false, &|_| true)
            ),
            Rename::Send(RenameCleanup::All)
        );
    }
}
