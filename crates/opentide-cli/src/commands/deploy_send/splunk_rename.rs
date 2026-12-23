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
//! change alone, and a binding another change also holds is not renamed at
//! all: the record has one binding for the rule on the tenant, which that
//! change reads as its copy.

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

/// How a run that cannot persist state may clean up after a Splunk rule
/// written at *address* on *tenant*: *leaves_production*, the tenant
/// accepts `RELEASE` and the run cannot persist state; *records*, the run
/// reads and writes the inflight id *record* (a pull or merge request run),
/// whose *change* this run is; *deleting*, the rule is retired rather than
/// written. Every other run cleans up every earlier name.
pub(super) fn decide(
    leaves_production: bool,
    records: bool,
    record: Option<&DeploymentRecord>,
    (tenant, uuid, address): (&str, &str, &str),
    change: Option<ChangeId>,
    deleting: bool,
) -> Rename {
    // The earlier name the record binds for this change alone.
    let own = || {
        let record = record?;
        let change = change?;
        held_by(record, PLATFORM, tenant, change)
            .then(|| record.get(PLATFORM, tenant))
            .flatten()
            .filter(|held| *held != address)
            .map(str::to_owned)
    };
    if leaves_production {
        return Rename::Send(RenameCleanup::Nothing { own: own() });
    }
    if !records {
        return Rename::Send(RenameCleanup::All);
    }
    if !deleting
        && let Some(record) = record
        && let Some(held) = record.get(PLATFORM, tenant).filter(|held| *held != address)
        && record
            .changes_of(PLATFORM, tenant)
            .iter()
            .any(|listed| change != Some((listed.forge, listed.number)))
    {
        return Rename::Shared(StateError {
            code: RENAMED_KEPT,
            message: format!(
                "rule {uuid} is recorded on tenant {:?} as saved search {held:?}, which another \
                 open pull or merge request also holds in the inflight id record, so this run \
                 neither creates {address:?} nor deletes {held:?}: nothing was sent. The rename \
                 is staged by the first run in which this change holds the binding alone.",
                tenant.trim()
            ),
        });
    }
    Rename::Send(RenameCleanup::Only { name: own() })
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
        match self.splunk_rename(batch, rule, &address, deleting) {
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

    /// [`decide`] for *rule* written at *address* (or retired, *deleting*)
    /// on the tenant of *batch*. A record that cannot be read binds nothing
    /// here: no earlier name is then this change's to delete.
    pub(super) fn splunk_rename(
        &self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        address: &str,
        deleting: bool,
    ) -> Rename {
        let tenant = batch.tenant.name.as_str();
        let release_tenant = opentide_compile::plan::Tenant::from_config(&batch.table)
            .strategies
            .contains(&StatusStrategy::Release);
        let leaves_production =
            self.with_planning(|planning| planning.leaves_production(release_tenant));
        let records = self.records();
        let record = records
            .then(|| DeploymentRecord::load(&OsFs, self.workspace.root(), &rule.uuid).ok())
            .flatten();
        decide(
            leaves_production,
            records,
            record.as_ref(),
            (tenant, &rule.uuid, address),
            this_change(self.cx.env),
            deleting,
        )
    }
}

/// The dry run's [`decide`] for a planned *change* (`kept: true` and the
/// reason on its row, as a kept delete has): the warning when the run would
/// send nothing for a Splunk rule whose record binding another open change
/// also holds under an earlier name, on a `PREVIEW`-only tenant of a pull or
/// merge request run (*runs*, *env*). The record is read through the
/// workspace's file system: the folded scratch for a dry run. `None` for
/// any other change.
pub(crate) fn kept_rename(
    workspace: &opentide_workspace::Workspace,
    owned: &opentide_compile::Owned,
    change: &opentide_compile::plan::Change,
    runs: &[StatusStrategy],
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
    if release_tenant || !super::records_inflight(root, runs, false, env) {
        return None;
    }
    let record = DeploymentRecord::load(workspace.fs().as_ref(), root, &change.uuid).ok()?;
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
        true,
        Some(&record),
        (tenant, &change.uuid, &address),
        this_change(env),
        false,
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
        let dir = tempfile::tempdir().unwrap();
        let changes: Vec<String> = numbers
            .iter()
            .map(|number| {
                format!(
                    "{{\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \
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
            true,
            Some(record),
            ("lab", UUID, "New"),
            change,
            deleting,
        )
    }

    #[test]
    fn a_retirement_is_never_held_back_by_another_changes_binding() {
        let (_dir, record) = record("Old", &[7]);
        assert_eq!(
            preview(&record, pr(41), true),
            Rename::Send(RenameCleanup::Only { name: None })
        );
        assert!(matches!(preview(&record, pr(41), false), Rename::Shared(_)));
    }

    #[test]
    fn a_run_naming_no_change_owns_no_binding_and_renames_no_held_one() {
        let (_dir, record) = record("Old", &[41]);
        assert!(matches!(preview(&record, None, false), Rename::Shared(_)));
        assert_eq!(
            decide(true, true, Some(&record), ("lab", UUID, "New"), None, false),
            Rename::Send(RenameCleanup::Nothing { own: None })
        );
    }

    #[test]
    fn a_binding_already_at_the_new_name_is_no_rename() {
        let (_dir, record) = record("New", &[7, 41]);
        assert_eq!(
            preview(&record, pr(41), false),
            Rename::Send(RenameCleanup::Only { name: None })
        );
        let (_dir, alone) = record_alone();
        assert_eq!(
            decide(
                true,
                true,
                Some(&alone),
                ("lab", UUID, "New"),
                pr(41),
                false
            ),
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
                name: Some("Old".to_owned())
            })
        );
        assert_eq!(
            decide(
                true,
                true,
                Some(&record),
                ("lab", UUID, "New"),
                pr(41),
                false
            ),
            Rename::Send(RenameCleanup::Nothing {
                own: Some("Old".to_owned())
            })
        );
        assert_eq!(
            decide(
                false,
                false,
                Some(&record),
                ("lab", UUID, "New"),
                pr(41),
                false
            ),
            Rename::Send(RenameCleanup::All)
        );
    }
}
