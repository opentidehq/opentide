//! A workspace's `falco::1.0` definitions on a Sysdig tenant (falco-1.0,
//! "Deploy to Sysdig", RFC 0029, #3457): the [`Sender`] methods that create,
//! update and replace each tenant's Falco macros and lists before its rules,
//! and delete, retire and finish them after.
//!
//! The order within a tenant (sysdig-1.1 1.13, "Lifecycle"): definitions
//! that are created or updated, then the rules, then the appends that are
//! deleted and the old entries of finished replacements, then, only when the
//! run retires definitions, the bases to retire. A definition that fails
//! holds back every rule that names it on that tenant, for the run.

use opentide_connectors::sysdig::{
    self, BindingChange, Client, DefinitionAction, DefinitionDeploy, DefinitionFinish,
    DefinitionOutcome, PolicyIndex, Retire,
};
use opentide_workspace::OsFs;
use opentide_workspace::state::sysdig_definition::DefinitionBinding;
use opentide_workspace::state::{record_deleted, record_sysdig_definition};

use super::{Batch, Connection, DeployLog, Raised, RuleResult, Sender, Stops};
use crate::commands::deploy_definitions::{self, Item, PLATFORM};

/// What retiring bases asks of the entry a finish deletes.
enum Retiring {
    /// The finish does not go on (its row says why).
    Refused,
    /// An append is finished, or a base is left retirable.
    Leave,
    /// A base is retired, after these checks.
    Retire(Retire),
}

/// What a tenant's definitions phase left: the binding each definition
/// holds now (for the finish), and whether the tenant stopped.
#[derive(Default)]
pub(super) struct Applied {
    /// The binding of each definition after its write (`None`: none), by
    /// UUID; a failed write has no entry.
    bindings: Vec<(String, Option<DefinitionBinding>, Option<bool>)>,
    /// The tenant failed: nothing more is sent to it.
    pub(super) stopped: bool,
}

impl Sender<'_, '_> {
    /// The tenant's definitions the run writes, in order: created, updated
    /// or replaced before any rule.
    pub(super) fn definitions_apply(
        &mut self,
        batch: &Batch,
        connection: &Connection,
        log: &mut DeployLog<'_>,
    ) -> Result<Applied, Raised> {
        let tenant = batch.tenant.name.as_str();
        let definitions = self.definitions;
        let mut applied = Applied::default();
        for item in definitions
            .of(tenant)
            .filter(|item| item.writes() && definitions.sends(item))
        {
            if self.interrupted() {
                return Err(Raised::new("interrupted").stopping(Stops::Run));
            }
            let Some(content) = item.content.clone() else {
                continue;
            };
            let def = DefinitionDeploy::new(item.name.clone(), item.append, content)
                .with_recorded(item.recorded.clone())
                .with_base_in_run(item.base_in_run);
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
                    // The tenant failed on this definition: no more is sent.
                    self.fail_definition(&mut result, item, &format!("{error}"));
                    log.finished(result);
                    self.stop_tenant(PLATFORM, tenant, log);
                    applied.stopped = true;
                    return Ok(applied);
                }
            };
            let replaced = (outcome.action == Some(DefinitionAction::Replace))
                .then(|| item.recorded.as_ref().map(|old| old.append))
                .flatten();
            let held = self.settle(item, &mut result, &outcome, tenant);
            if outcome.failure.is_none() {
                applied.bindings.push((item.uuid.clone(), held, replaced));
            }
            log.finished(result);
        }
        Ok(applied)
    }

    /// The tenant's definitions after its rules: the appends that go, the
    /// old entries of finished replacements, and, when the run retires
    /// definitions, the bases it may retire.
    pub(super) fn definitions_finish(
        &mut self,
        batch: &Batch,
        connection: &Connection,
        applied: &Applied,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let tenant = batch.tenant.name.as_str();
        let definitions = self.definitions;
        // A rule of the run that failed, was held back, or ended partial on
        // the tenant: no base is retired there.
        let rule_failed = log.results.iter().any(|result| {
            result.platform == PLATFORM
                && result.tenant.as_deref() == Some(tenant)
                && result.status == "failed"
        });
        let mut skipped_retire = false;
        for item in definitions
            .of(tenant)
            .filter(|item| definitions.sends(item))
        {
            if self.interrupted() {
                return Err(Raised::new("interrupted").stopping(Stops::Run));
            }
            let bound = if item.writes() {
                // Only a replacement this run's write left pending.
                let Some((_, binding, replaced)) = applied
                    .bindings
                    .iter()
                    .find(|(uuid, _, _)| *uuid == item.uuid)
                else {
                    continue;
                };
                if binding
                    .as_ref()
                    .is_none_or(|binding| binding.replaces.is_none())
                {
                    continue;
                }
                (binding.clone(), *replaced)
            } else {
                (item.recorded.clone(), None)
            };
            let (binding, replaced) = bound;
            let retire = match self.retire_plan(
                item,
                binding.as_ref(),
                replaced,
                rule_failed,
                &mut skipped_retire,
                log,
            ) {
                Retiring::Refused => continue,
                Retiring::Leave => None,
                Retiring::Retire(retire) => Some(retire),
            };
            let finish = DefinitionFinish::new(binding.clone(), !item.writes())
                .with_replaced_append(replaced)
                .with_retire(retire);
            let indexed = PolicyIndex::default();
            let outcome = self.block(async {
                Client::new(self.context(connection), &indexed)
                    .finish_definition(&finish)
                    .await
            });
            let mut result = row(item);
            if item.writes() {
                // The old entry of a replacement is its own row.
                result.name = binding
                    .as_ref()
                    .and_then(|binding| binding.replaces.as_ref())
                    .map_or_else(|| item.name.clone(), |old| old.name.clone());
                if let Some(old) = binding
                    .as_ref()
                    .and_then(|binding| binding.replaces.as_ref())
                {
                    result.definition = Some(super::log::Definition {
                        kind: old.kind.as_str(),
                        append: replaced.unwrap_or(false),
                        referrers: None,
                    });
                }
            }
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(error) => {
                    self.fail_definition(&mut result, item, &format!("{error}"));
                    log.finished(result);
                    self.stop_tenant(PLATFORM, tenant, log);
                    return Ok(());
                }
            };
            self.settle(item, &mut result, &outcome, tenant);
            if matches!(
                outcome.action,
                Some(DefinitionAction::Delete | DefinitionAction::Retire)
            ) {
                result.retired = !item.writes();
            }
            // A replacement's old entry that is gone, and nothing to say.
            if item.writes() && outcome.action.is_none() && outcome.failure.is_none() {
                continue;
            }
            log.finished(result);
        }
        Ok(())
    }

    /// What retiring bases asks of the entry *item* finishes once the rules
    /// ran.
    fn retire_plan(
        &mut self,
        item: &Item,
        binding: Option<&DefinitionBinding>,
        replaced: Option<bool>,
        rule_failed: bool,
        skipped: &mut bool,
        log: &mut DeployLog<'_>,
    ) -> Retiring {
        let definitions = self.definitions;
        if !definitions.retire {
            return Retiring::Leave;
        }
        let tenant = item.tenant.as_str();
        // The base this finish may delete: the entry of a removed
        // definition, or the old entry of a replacement.
        let target = if item.writes() {
            let Some(old) = binding.and_then(|binding| binding.replaces.as_ref()) else {
                return Retiring::Leave;
            };
            if replaced == Some(true) {
                return Retiring::Leave;
            }
            (old.name.clone(), old.kind)
        } else {
            let Some(bound) = binding.filter(|bound| !bound.append) else {
                return Retiring::Leave;
            };
            (bound.name.clone(), bound.kind)
        };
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
            // An old base of a replacement waits, quietly; a base asked to
            // go is an error.
            if item.writes() {
                return Retiring::Leave;
            }
            let mut result = row(item);
            self.fail_definition(
                &mut result,
                item,
                &format!(
                    "{}: tenant {tenant} has no committed snapshot, so deploy cannot check that \
                     nothing names the base '{}'; run opentide sync sysdig and commit it",
                    sysdig::FALCO_UNVERIFIED,
                    target.0
                ),
            );
            log.finished(result);
            return Retiring::Refused;
        }
        let mut probe = item.clone();
        probe.name = target.0;
        probe.kind = target.1;
        probe.append = false;
        let referrers = deploy_definitions::referrers(&probe, definitions, self.workspace);
        Retiring::Retire(Retire::new(referrers))
    }

    /// Writes what *outcome* changes in deployment state, logs its warnings,
    /// and settles *result* on it. The binding the definition holds after.
    fn settle(
        &mut self,
        item: &Item,
        result: &mut RuleResult,
        outcome: &DefinitionOutcome,
        tenant: &str,
    ) -> Option<DefinitionBinding> {
        result.action = outcome.action.map(|action| action.as_str().to_owned());
        let root = self.workspace.root().to_path_buf();
        let mut held = item.recorded.clone();
        match &outcome.state {
            BindingChange::Keep => {}
            BindingChange::Record(binding) => {
                match record_sysdig_definition(&OsFs, &root, &item.uuid, tenant, binding) {
                    Ok(stored) => {
                        if item.recorded.as_ref().map(|old| old.id.as_str()) != Some(&stored) {
                            result.external_id = Some(stored);
                        }
                        held = Some(binding.clone());
                    }
                    Err(error) => {
                        self.fail_definition(
                            result,
                            item,
                            &format!("{}: {}", error.code, error.message),
                        );
                    }
                }
            }
            BindingChange::Forget => {
                match record_deleted(&OsFs, &root, &item.uuid, PLATFORM, tenant) {
                    Ok(()) => held = None,
                    Err(error) => {
                        self.fail_definition(
                            result,
                            item,
                            &format!("{}: {}", error.code, error.message),
                        );
                    }
                }
            }
        }
        for warning in &outcome.warnings {
            self.warned = true;
            tracing::warn!(
                uuid = item.uuid.as_str(),
                tenant,
                name = item.name.as_str(),
                detail = warning.detail.as_str(),
                "{}",
                warning.event
            );
            if warning.event == sysdig::FALCO_RETIRABLE {
                let referrers =
                    deploy_definitions::referrers(item, self.definitions, self.workspace);
                if let Some(definition) = &mut result.definition {
                    definition.referrers = Some(referrers);
                }
            }
            if warning.event == "external_id_missing" {
                result.skip("no Sysdig entry is recorded for this definition: nothing to delete");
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
        held
    }

    /// The definition failed: its row, the run, and the rules that name it.
    fn fail_definition(&mut self, result: &mut RuleResult, item: &Item, message: &str) {
        self.rule_error(result, message);
        self.definitions
            .hold(&result.tenant.clone().unwrap_or_default(), &item.name);
    }
}

/// *item*'s row, begun: what it is, and no outcome yet.
fn row(item: &Item) -> RuleResult {
    let mut result = RuleResult::new(PLATFORM, Some(&item.tenant), &item.uuid, &item.name);
    result.definition = Some(super::log::Definition {
        kind: item.kind.as_str(),
        append: item.append,
        referrers: None,
    });
    result
}
