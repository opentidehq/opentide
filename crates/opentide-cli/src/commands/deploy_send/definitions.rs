//! The `[[macros]]` and `[[lists]]` of `sysdig.toml` on a Sysdig tenant (sysdig-falco-1.0,
//! RFC 0029, #3457): the [`Sender`] methods that create and update each
//! tenant's Falco macros and lists before its rules, and delete or retire
//! what left the file after them.
//!
//! The order within a tenant (sysdig-1.1 1.14, "Lifecycle"): entries that are
//! created or updated, then the rules, then the appends that left the file
//! and, only when the run retires definitions, the bases that did. An entry
//! that fails holds back every rule that names it on that tenant, for the run.

use super::verdict::RowStatus;
use opentide_connectors::sysdig::{
    self, BindingChange, Client, DefinitionAction, DefinitionDeploy, DefinitionFinish,
    DefinitionOutcome, FalcoStaging, PolicyIndex, Retire,
};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::state::inflight::{Change, FalcoRecord};

use super::{Batch, Connection, DeployLog, Raised, RuleResult, Sender, Stops};
use crate::commands::deploy_definitions::{self, Item, PLATFORM};

/// What retiring bases asks of an entry that left the file.
enum Retiring {
    /// The finish does not go on (its row says why).
    Refused,
    /// An append is deleted, or a base is left retirable.
    Leave,
    /// A base is retired, after these checks.
    Retire(Retire),
}

impl Sender<'_, '_> {
    /// The tenant's entries the run writes, in order: created or updated
    /// before any rule. `true` when the tenant failed and nothing more is
    /// sent to it.
    pub(super) fn definitions_apply(
        &mut self,
        batch: &Batch,
        connection: &Connection,
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        let tenant = batch.tenant.name.as_str();
        let definitions = self.definitions;
        // A pull-request run records in the tenant's inflight record, and its
        // lookup has the outcomes of sysdig-falco 1.3, "Pull-request staging".
        let named = self.named_change();
        let staging = named.as_ref().map(|_| self.falco_staging(tenant));
        let persists = self.with_planning(|planning| planning.persists());
        for item in definitions.of(tenant).filter(|item| item.writes()) {
            if self.interrupted() {
                return Err(Raised::new("interrupted").stopping(Stops::Run));
            }
            let Some(want) = &item.want else { continue };
            let def = DefinitionDeploy::new(
                item.key.name.clone(),
                item.key.append,
                deploy_definitions::content(want),
            )
            .with_recorded(item.recorded.clone())
            .with_also_recorded(item.also.clone())
            .with_base_in_run(item.base_in_run)
            .with_create_refusal(self.create_refusal(tenant, item.key.append))
            .with_staging(staging.clone());
            let indexed = PolicyIndex::default();
            let outcome = self.block(async {
                Client::new(self.context(connection), &indexed)
                    .apply_definition(&def)
                    .await
            });
            let mut result = row(item);
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(error) => {
                    // The tenant failed on this entry: no more is sent.
                    self.fail_definition(&mut result, item, &format!("{error}"));
                    log.finished(result);
                    self.stop_tenant(PLATFORM, tenant, log);
                    return Ok(true);
                }
            };
            self.settle(item, &mut result, &outcome, (persists, named.as_ref()));
            log.finished(result);
        }
        Ok(false)
    }

    /// What a pull-request run's lookup on *tenant* knows: the ids its state
    /// file and its inflight record hold, under any key (the plan refused a
    /// file that does not read).
    fn falco_staging(&self, tenant: &str) -> FalcoStaging {
        let workspace = self.workspace;
        let mut ids: Vec<String> = deploy_definitions::state_of(workspace, tenant)
            .entries
            .into_iter()
            .map(|entry| entry.id)
            .collect();
        if let Ok(record) = FalcoRecord::load(workspace.fs().as_ref(), workspace.root(), tenant) {
            ids.extend(record.entries.into_iter().map(|entry| entry.id));
            ids.extend(
                record
                    .duplicates
                    .into_iter()
                    .chain(record.displaced)
                    .map(|held| held.id),
            );
        }
        // What production's state file names through another tenant of the
        // backend is recorded too (deployment-state 1.46).
        let peers = super::named_peers(self.compile.config, PLATFORM, tenant, self.cx.env);
        for peer in peers.iter().filter(|peer| peer.certain) {
            let state = deploy_definitions::state_of(workspace, &peer.tenant);
            ids.extend(state.entries.into_iter().map(|entry| entry.id));
        }
        FalcoStaging::new(ids)
    }

    /// The name-keyed entry of *result*, which left its file and which this
    /// run leaves to the production run, for *why* (deployment-state 1.46):
    /// skipped, with `deployment_state_shard_kept`.
    pub(super) fn leave_named(
        &mut self,
        platform: &str,
        mut result: RuleResult,
        why: &str,
        log: &mut DeployLog<'_>,
    ) {
        self.warned = true;
        tracing::warn!(
            detail = why,
            code = opentide_compile::state_plan::SHARD_KEPT,
            platform,
            tenant = result.tenant.as_deref(),
            "{}",
            opentide_compile::state_plan::SHARD_KEPT
        );
        result.kept = true;
        result.skip(why);
        log.finished(result);
    }

    /// What left the file, on each tenant that has such entries, once the
    /// rules, and the rules whose file is gone (`--prune`), are sent: a rule
    /// that names a definition is deleted before the definition (#3547).
    pub(super) fn definitions_finish_all(&mut self, log: &mut DeployLog<'_>) -> Result<(), Raised> {
        const PLATFORM: &str = PlatformId::Sysdig.as_str();
        let definitions = self.definitions;
        let tables: Vec<opentide_compile::config::Tenant> = opentide_compile::plan::tenants(
            self.compile.config,
            &opentide_schema::platforms::PlatformKey::new(PLATFORM),
        )
        .to_vec();
        for tenant in definitions.tenants() {
            if super::sysdig::is_stopped(&self.stopped_tenants, PLATFORM, tenant) {
                continue;
            }
            for item in definitions.of(tenant) {
                if let Some(why) = &item.kept {
                    self.leave_named(PLATFORM, row(item), why, log);
                }
            }
            if !definitions
                .of(tenant)
                .any(|item| !item.writes() && item.kept.is_none())
            {
                continue;
            }
            let deployer = self.deployer(PLATFORM)?;
            let batch = super::tenant_batch(&tables, tenant);
            let Some(connection) = self.open_or_fail(PLATFORM, &batch, log, deployer)? else {
                continue;
            };
            self.definitions_finish(&batch, &connection, log)?;
        }
        Ok(())
    }

    /// The tenant's entries that left the file, after its rules: the appends
    /// deleted, the bases left retirable or, when the run retires definitions,
    /// retired.
    fn definitions_finish(
        &mut self,
        batch: &Batch,
        connection: &Connection,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let tenant = batch.tenant.name.as_str();
        let definitions = self.definitions;
        // A rule of the run that failed, was held back, or ended partial on
        // the tenant: no base is retired there.
        let rule_failed = rule_failed_on(&log.results, tenant);
        let mut skipped_retire = false;
        for item in definitions
            .of(tenant)
            .filter(|item| !item.writes() && item.kept.is_none())
        {
            if self.interrupted() {
                return Err(Raised::new("interrupted").stopping(Stops::Run));
            }
            let Some(recorded) = item.recorded.clone() else {
                continue;
            };
            let retire = match self.retire_plan(item, rule_failed, &mut skipped_retire, log) {
                Retiring::Refused => continue,
                Retiring::Leave => None,
                Retiring::Retire(retire) => Some(retire),
            };
            let finish = DefinitionFinish::new(recorded).with_retire(retire);
            let indexed = PolicyIndex::default();
            let outcome = self.block(async {
                Client::new(self.context(connection), &indexed)
                    .finish_definition(&finish)
                    .await
            });
            let mut result = row(item);
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(error) => {
                    self.fail_definition(&mut result, item, &format!("{error}"));
                    log.finished(result);
                    self.stop_tenant(PLATFORM, tenant, log);
                    return Ok(());
                }
            };
            let run = (
                self.with_planning(|planning| planning.persists()),
                self.named_change(),
            );
            self.settle(item, &mut result, &outcome, (run.0, run.1.as_ref()));
            if outcome.action == Some(DefinitionAction::Retire) && outcome.failure.is_none() {
                self.forget_appends_of(item);
                // Gone from the tenant: what the snapshot, taken before the
                // run, shows of it no longer holds the entries it names.
                definitions.retired(&item.tenant, item.key.kind, &item.key.name);
            }
            if matches!(
                outcome.action,
                Some(DefinitionAction::Delete | DefinitionAction::Retire)
            ) {
                result.retired = Some(super::log::Retired::Gone);
            }
            log.finished(result);
        }
        Ok(())
    }

    /// Why a create on *tenant* is refused before any vendor call: the state
    /// is ignored by git, or this run in CI cannot keep the id it would return
    /// (deployment-state 1.16, "The run cannot persist state"). A base is
    /// found again by its name, so a run that records nowhere (a push run
    /// without `RELEASE`) may create one: its next run is
    /// `sysdig_falco_name_taken`. An *append* has no name of its own to be
    /// found by, so only a run that persists state or records in the
    /// inflight record creates one; anywhere else each run would add
    /// another copy.
    fn create_refusal(&self, tenant: &str, append: bool) -> Option<(&'static str, String)> {
        let Some(error) = self.with_planning(|planning| {
            let adopts = opentide_schema::platforms::SYSDIG_FALCO_ADOPTS_BY_NAME
                && (!append || planning.records_inflight());
            planning.name_keyed_refusal("sysdig-falco", PLATFORM, tenant, adopts)
        }) else {
            return self.unrecordable(tenant, "Sysdig Falco entry", "sysdig-falco");
        };
        let message = if error.code != "deployment_state_unpersisted" {
            error.message
        } else if append {
            format!(
                "a create of a Sysdig Falco append on tenant {tenant:?} in this CI run cannot be \
                 kept anywhere: an append cannot be found again by its name, the run does not \
                 commit .opentide/states/, and it is no pull or merge request run that records \
                 in the inflight record, so each run would add another copy. The create was \
                 refused before any vendor call. Deploy it from a pull request or the \
                 production job (--strategy RELEASE on the default branch), or pass \
                 --persist-state-externally if this pipeline commits .opentide/states/ itself."
            )
        } else {
            format!(
                "a create of a Sysdig Falco entry on tenant {tenant:?} in this CI run cannot \
                 keep its id: only the generated production job (--strategy RELEASE on the \
                 default branch) commits .opentide/states/. The create was refused before any \
                 vendor call. Deploy it from the production job, or pass \
                 --persist-state-externally if this pipeline commits .opentide/states/ itself."
            )
        };
        Some((error.code, message))
    }

    /// What retiring bases asks of the entry *item*, which left the file.
    fn retire_plan(
        &mut self,
        item: &Item,
        rule_failed: bool,
        skipped: &mut bool,
        log: &mut DeployLog<'_>,
    ) -> Retiring {
        let definitions = self.definitions;
        if !definitions.retire || item.key.append {
            return Retiring::Leave;
        }
        let tenant = item.tenant.as_str();
        if rule_failed {
            if !*skipped {
                *skipped = true;
                self.warned = true;
                tracing::warn!(
                    tenant,
                    detail = "a rule failed, was held back, or ended partial on this tenant, \
                              so no Falco base is retired there",
                    "{}",
                    sysdig::FALCO_RETIRE_SKIPPED
                );
            }
            return Retiring::Leave;
        }
        if !deploy_definitions::has_snapshot(self.workspace, tenant) {
            let mut result = row(item);
            self.fail_definition(
                &mut result,
                item,
                &format!(
                    "{}: tenant {tenant} has no committed snapshot, so deploy cannot check that \
                     nothing names the base '{}'; run opentide sync sysdig and commit it",
                    sysdig::FALCO_UNVERIFIED,
                    item.key.name
                ),
            );
            log.finished(result);
            return Retiring::Refused;
        }
        let referrers = deploy_definitions::referrers(item, definitions, self.workspace);
        let state = deploy_definitions::state_of(self.workspace, tenant);
        let own = definitions
            .appends_of(item, &state)
            .into_iter()
            .map(|entry| entry.id)
            .collect();
        Retiring::Retire(Retire::new(referrers).with_own_appends(own))
    }

    /// Sysdig deletes a base's appends with it: their state entries go too.
    fn forget_appends_of(&mut self, item: &Item) {
        let state = deploy_definitions::state_of(self.workspace, &item.tenant);
        for entry in self.definitions.appends_of(item, &state) {
            if let Some(key) = entry.key()
                && let Err(error) = deploy_definitions::record(
                    self.workspace,
                    &item.tenant,
                    &key,
                    &BindingChange::Forget,
                )
            {
                self.failed = true;
                tracing::error!(detail = error.as_str(), "deployment_state_write_failed");
            }
        }
    }

    /// Writes what *outcome* changes, logs its warnings, and settles *result*
    /// on it. Where it is written is the run's (*run*: whether it can persist
    /// state, and a pull-request run's change): the state file, or, for an
    /// entry the state file does not bind in a pull-request run, the
    /// tenant's inflight record with the run's change (sysdig-falco 1.3,
    /// "Pull-request staging"). A run that can neither persist state nor
    /// record writes only what the state file already binds: it records
    /// nowhere (deployment-state, "The run cannot persist state").
    fn settle(
        &mut self,
        item: &Item,
        result: &mut RuleResult,
        outcome: &DefinitionOutcome,
        run: (bool, Option<&Change>),
    ) {
        let (persists, named) = run;
        result.action = outcome.action.map(|action| action.as_str().to_owned());
        let state_bound = item.recorded.is_some() && !item.from_record;
        let written = match named {
            Some(change) if !state_bound => {
                if item.from_record && adopted(outcome) {
                    // A log record only: the run's warnings are not raised.
                    tracing::warn!(
                        code = sysdig::FALCO_ENTRY_ADOPTED,
                        tenant = item.tenant.as_str(),
                        kind = item.key.kind.as_str(),
                        name = item.key.name.as_str(),
                        append = item.key.append,
                        id = item.recorded.as_ref().map(|held| held.id.as_str()),
                        "{}",
                        sysdig::FALCO_ENTRY_ADOPTED
                    );
                }
                record_inflight(self.workspace, item, outcome, change)
            }
            _ if !persists && !state_bound => Ok(None),
            _ => {
                let owned = owned_change(item, outcome);
                let state = owned.as_ref().unwrap_or(&outcome.state);
                deploy_definitions::record(self.workspace, &item.tenant, &item.key, state)
            }
        };
        match written {
            Ok(Some(id)) => result.external_id = Some(id),
            Ok(None) => {}
            Err(error) => self.fail_definition(result, item, &error),
        }
        for warning in &outcome.warnings {
            self.warned = true;
            tracing::warn!(
                tenant = item.tenant.as_str(),
                name = item.key.name.as_str(),
                detail = warning.detail.as_str(),
                "{}",
                warning.event
            );
            if warning.event == sysdig::FALCO_RETIRABLE
                && let Some(definition) = &mut result.definition
            {
                definition.referrers = Some(deploy_definitions::referrers(
                    item,
                    self.definitions,
                    self.workspace,
                ));
            }
        }
        if let Some(failure) = &outcome.failure {
            let landed = if outcome.landed.is_empty() {
                String::new()
            } else {
                format!(" (applied: {})", outcome.landed.join(", "))
            };
            let message = format!(
                "{}: {}{landed}",
                failure.code,
                record_bound(item, &failure.message)
            );
            self.fail_definition(result, item, &message);
        }
    }

    /// The entry failed: its row, the run, and the rules that name it.
    fn fail_definition(&mut self, result: &mut RuleResult, item: &Item, message: &str) {
        self.rule_error(result, message);
        self.definitions.hold(&item.tenant, &item.key.name);
    }
}

/// The connector's ending for an id bound to another name or append flag
/// on the tenant, which assumes the state file bound it.
const STATE_FILE_BOUND: &str = ": the state file does not name this entry";

/// *message* as it reads for *item*: an entry the inflight record bound
/// (one retire handed to production, or a pull request's staging entry) is
/// named by the record, not the state file, so the ending says so.
fn record_bound(item: &Item, message: &str) -> String {
    let Some(head) = message
        .strip_suffix(STATE_FILE_BOUND)
        .filter(|_| item.from_record)
    else {
        return message.to_owned();
    };
    let file = item
        .elsewhere
        .clone()
        .unwrap_or_else(|| format!(".opentide/inflight/sysdig-falco/{}.json", item.tenant));
    let named = if file.starts_with(".opentide/states/") {
        "production's state file"
    } else {
        "the inflight record"
    };
    format!(
        "{head}: {named} names this id for the entry, and the tenant's entry under it is another \
         one now; fix it on the tenant, or remove the entry from {file}"
    )
}

/// *item*'s row, begun: what it is, and no outcome yet.
fn row(item: &Item) -> RuleResult {
    let mut result = RuleResult::new(PLATFORM, Some(&item.tenant), &item.id(), &item.key.name);
    result.definition = Some(super::log::Definition {
        kind: item.key.kind.as_str(),
        append: item.key.append,
        referrers: None,
    });
    result
}

/// Whether a Sysdig rule of the run failed (or was held back) on *tenant*.
fn rule_failed_on(results: &[super::log::RuleResult], tenant: &str) -> bool {
    results.iter().any(|result| {
        result.platform == PLATFORM
            && result.tenant.as_deref() == Some(tenant)
            && result.status == RowStatus::Failed
    })
}

/// Whether a pull-request run bound *outcome*'s entry through the inflight
/// record (`sysdig_falco_entry_adopted`): it read the recorded id and wrote
/// or kept it, rather than finding it gone and creating it again.
fn adopted(outcome: &DefinitionOutcome) -> bool {
    outcome.failure.is_none()
        && outcome.action.is_some()
        && !outcome
            .warnings
            .iter()
            .any(|warning| warning.event == sysdig::FALCO_RECREATED)
}

/// Writes *outcome* of *item* into its tenant's Falco inflight record, with
/// *change*, under the writers' lock: a new or changed binding is bound, and
/// an entry the record bound that the deploy kept is bound again, so the
/// record lists this change as a holder; a forgotten one is unbound. The id,
/// when the binding is new.
///
/// # Errors
///
/// The record cannot be written: `deployment_state_write_failed`, naming the
/// id Sysdig holds (the entry is not removed), as for a shard.
fn record_inflight(
    workspace: &opentide_workspace::Workspace,
    item: &Item,
    outcome: &DefinitionOutcome,
    change: &Change,
) -> Result<Option<String>, String> {
    let (id, version) = match &outcome.state {
        BindingChange::Record(entry) => (entry.id.clone(), entry.version),
        BindingChange::Keep => match &item.recorded {
            Some(held) if item.from_record && outcome.failure.is_none() => {
                (held.id.clone(), held.version)
            }
            _ => return Ok(None),
        },
        BindingChange::Forget => {
            return opentide_workspace::state::falco_record_write(
                &opentide_workspace::OsFs,
                workspace.root(),
                &item.tenant,
                |record| Ok(record.unbind(&item.key)),
            )
            .map(|_| None)
            .map_err(|error| {
                format!(
                    "deployment_state_write_failed: the {} '{}' left the tenant, but the inflight \
                     record of tenant {} could not be written ({}: {})",
                    item.key.kind.as_str(),
                    item.key.name,
                    item.tenant,
                    error.code,
                    error.message
                )
            });
        }
    };
    let fresh = item.recorded.as_ref().map(|held| held.id.as_str()) != Some(id.as_str());
    opentide_workspace::state::falco_record_write(
        &opentide_workspace::OsFs,
        workspace.root(),
        &item.tenant,
        |record| record.bind(&item.key, &id, version, change.clone()),
    )
    .map_err(|error| {
        format!(
            "deployment_state_write_failed: Sysdig holds the {} '{}'{} (id {id}) on tenant {}, but \
             the inflight record could not be written ({}: {}). The entry was not removed; write \
             it into the record, or delete it on the staging tenant, before this change runs again",
            item.key.kind.as_str(),
            item.key.name,
            if item.key.append { " (an append)" } else { "" },
            item.tenant,
            error.code,
            error.message
        )
    })?;
    Ok(fresh.then_some(id))
}

/// What a production run writes into the state file for an entry it owns by
/// the inflight record (deployment-state 1.33, "Production reads the records
/// for ownership"): the record's binding, when the deploy left it as it was
/// and nothing failed, so ownership is recorded where production keeps it.
/// `None` for every other item: *outcome*'s own change stands.
fn owned_change(item: &Item, outcome: &DefinitionOutcome) -> Option<BindingChange> {
    let recorded = item.recorded.as_ref()?;
    (item.from_record && outcome.failure.is_none() && matches!(outcome.state, BindingChange::Keep))
        .then(|| BindingChange::Record(recorded.clone()))
}

#[cfg(test)]
mod failed_tests {
    use super::super::verdict::RowStatus;
    use super::{PLATFORM, rule_failed_on};
    use crate::commands::deploy_send::log::RuleResult;

    fn result(platform: &str, tenant: &str, status: RowStatus) -> RuleResult {
        let mut result = RuleResult::new(platform, Some(tenant), "id", "name");
        result.status = status;
        result
    }

    #[test]
    fn only_a_failed_sysdig_rule_of_the_tenant_counts() {
        assert!(rule_failed_on(
            &[result(PLATFORM, "a", RowStatus::Failed)],
            "a"
        ));
        assert!(!rule_failed_on(
            &[result("elastic", "a", RowStatus::Failed)],
            "a"
        ));
        assert!(!rule_failed_on(
            &[result(PLATFORM, "b", RowStatus::Failed)],
            "a"
        ));
        assert!(!rule_failed_on(
            &[result(PLATFORM, "a", RowStatus::Deployed)],
            "a"
        ));
        assert!(!rule_failed_on(&[], "a"));
    }
}
