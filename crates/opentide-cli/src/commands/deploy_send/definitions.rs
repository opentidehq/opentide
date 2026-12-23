//! The `[[macros]]` and `[[lists]]` of `sysdig.toml` on a Sysdig tenant (sysdig-falco-1.0,
//! RFC 0029, #3457): the [`Sender`] methods that create and update each
//! tenant's Falco macros and lists before its rules, and delete or retire
//! what left the file after them.
//!
//! The order within a tenant (sysdig-1.1 1.14, "Lifecycle"): entries that are
//! created or updated, then the rules, then the appends that left the file
//! and, only when the run retires definitions, the bases that did. An entry
//! that fails holds back every rule that names it on that tenant, for the run.

use opentide_connectors::sysdig::{
    self, BindingChange, Client, DefinitionAction, DefinitionDeploy, DefinitionFinish,
    DefinitionOutcome, PolicyIndex, Retire,
};
use opentide_schema::platforms::PlatformId;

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
            .with_base_in_run(item.base_in_run)
            .with_create_refusal(self.create_refusal(tenant));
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
            self.settle(item, &mut result, &outcome);
            log.finished(result);
        }
        Ok(false)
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
            if super::sysdig::is_stopped(&self.stopped_tenants, PLATFORM, tenant)
                || !definitions.of(tenant).any(|item| !item.writes())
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
        for item in definitions.of(tenant).filter(|item| !item.writes()) {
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
            self.settle(item, &mut result, &outcome);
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
                result.retired = true;
            }
            log.finished(result);
        }
        Ok(())
    }

    /// Why a create on *tenant* is refused before any vendor call: the state
    /// is ignored by git, or this run in CI cannot keep the id it would return
    /// (deployment-state 1.16, "The run cannot persist state").
    fn create_refusal(&self, tenant: &str) -> Option<(&'static str, String)> {
        let error = self.with_planning(|planning| {
            planning.name_keyed_refusal(
                "sysdig-falco",
                PLATFORM,
                tenant,
                opentide_schema::platforms::SYSDIG_FALCO_ADOPTS_BY_NAME,
            )
        })?;
        let message = if error.code == "deployment_state_unpersisted" {
            format!(
                "a create of a Sysdig Falco entry on tenant {tenant:?} in this CI run cannot \
                 keep its id: only the generated production job (--strategy RELEASE on the \
                 default branch) commits .opentide/states/. The create was refused before any \
                 vendor call. Deploy it from the production job, or pass \
                 --persist-state-externally if this pipeline commits .opentide/states/ itself."
            )
        } else {
            error.message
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

    /// Writes what *outcome* changes in the state file, logs its warnings, and
    /// settles *result* on it.
    fn settle(&mut self, item: &Item, result: &mut RuleResult, outcome: &DefinitionOutcome) {
        result.action = outcome.action.map(|action| action.as_str().to_owned());
        let owned = owned_change(item, outcome);
        let state = owned.as_ref().unwrap_or(&outcome.state);
        match deploy_definitions::record(self.workspace, &item.tenant, &item.key, state) {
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
            let message = format!("{}: {}{landed}", failure.code, failure.message);
            self.fail_definition(result, item, &message);
        }
    }

    /// The entry failed: its row, the run, and the rules that name it.
    fn fail_definition(&mut self, result: &mut RuleResult, item: &Item, message: &str) {
        self.rule_error(result, message);
        self.definitions.hold(&item.tenant, &item.key.name);
    }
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
            && result.status == "failed"
    })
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
    use super::{PLATFORM, rule_failed_on};
    use crate::commands::deploy_send::log::RuleResult;

    fn result(platform: &str, tenant: &str, status: &'static str) -> RuleResult {
        let mut result = RuleResult::new(platform, Some(tenant), "id", "name");
        result.status = status;
        result
    }

    #[test]
    fn only_a_failed_sysdig_rule_of_the_tenant_counts() {
        assert!(rule_failed_on(&[result(PLATFORM, "a", "failed")], "a"));
        assert!(!rule_failed_on(&[result("elastic", "a", "failed")], "a"));
        assert!(!rule_failed_on(&[result(PLATFORM, "b", "failed")], "a"));
        assert!(!rule_failed_on(&[result(PLATFORM, "a", "deployed")], "a"));
        assert!(!rule_failed_on(&[], "a"));
    }
}
