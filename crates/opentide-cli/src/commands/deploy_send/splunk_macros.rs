//! The `[[macros]]` of `splunk.toml` on a Splunk tenant (splunk-macros-1.0,
//! RFC 0033, #3554): the [`Sender`] methods that create and update each
//! tenant's search macros before its saved searches, and leave retirable or
//! retire what left the file after them.
//!
//! The order within a tenant (splunk-macros-1.0, "Ordering"): macros created
//! or updated, callees first, then the saved searches, then, only when the
//! run retires definitions, the macros to retire. A macro that fails holds
//! back every saved search that calls it on that tenant, directly or through
//! another macro, for the run (`splunk_macro_failed`).

use opentide_connectors::splunk::Splunk;
use opentide_connectors::splunk::macros::{
    self as wire, MacroAction, MacroDeploy, MacroFinish, MacroOutcome, Retire, StateChange,
};

use super::log::MacroRow;
use super::{Batch, Connection, DeployLog, Raised, RuleResult, Sender, Stops};
use crate::commands::deploy_macros::{self, Item, PLATFORM};

impl Sender<'_, '_> {
    /// A batch with no rule for each Splunk tenant the run's macros reach
    /// and no rule of the run does.
    pub(super) fn macro_only_batches(&self, batches: &[Batch]) -> Vec<Batch> {
        let tables = opentide_compile::plan::tenants(
            self.compile.config,
            &opentide_schema::platforms::PlatformKey::new(PLATFORM),
        );
        self.macros
            .tenants()
            .into_iter()
            .filter(|tenant| !batches.iter().any(|batch| batch.tenant.name == *tenant))
            .filter(|tenant| tables.iter().any(|table| table.name == *tenant))
            .map(|tenant| super::tenant_batch(tables, tenant))
            .collect()
    }

    /// The tenant's macros the run writes, in order: created or updated
    /// before any saved search. `true` when the tenant failed and nothing
    /// more is sent to it.
    pub(super) fn splunk_macros_apply(
        &mut self,
        batch: &Batch,
        connection: &Connection,
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        let tenant = batch.tenant.name.as_str();
        let macros = self.macros;
        for item in macros.of(tenant).filter(|item| item.writes()) {
            if self.interrupted() {
                return Err(Raised::new("interrupted").stopping(Stops::Run));
            }
            let Some(want) = &item.want else { continue };
            let deploy = MacroDeploy::new(want.clone())
                .with_recorded(item.recorded.clone())
                .with_create_refusal(self.macro_create_refusal(tenant));
            let connector = Splunk::new();
            let outcome = self.block(async {
                connector
                    .apply_macro(self.context(connection), &deploy)
                    .await
            });
            let mut result = row(item);
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(error) => {
                    // The tenant failed on this macro: no more is sent.
                    self.fail_macro(&mut result, item, &format!("{error}"));
                    log.finished(result);
                    self.stop_tenant(PLATFORM, tenant, log);
                    return Ok(true);
                }
            };
            self.settle_macro(item, &mut result, &outcome);
            log.finished(result);
        }
        Ok(false)
    }

    /// The macro that failed on *tenant* that the Splunk rule *rule*'s
    /// query calls: its saved search is held back, with
    /// `splunk_macro_failed` naming the macro. `None` for a rule the run
    /// deletes, which calls nothing.
    pub(super) fn held_by_macro(
        &self,
        tenant: &str,
        rule: &opentide_compile::Rule,
        deletion: bool,
    ) -> Option<Raised> {
        if deletion || self.macros.is_empty() {
            return None;
        }
        let query = rule.block(PLATFORM)?.get("query")?.as_str()?;
        let held = self.macros.holding(tenant, query)?;
        Some(Raised::new(format!(
            "{}: the rule's search calls the macro {held}, which failed on tenant {tenant} in \
             this run, so its saved search is not sent",
            wire::FAILED
        )))
    }

    /// What left the file, on each Splunk tenant that has such macros, once
    /// the saved searches, and the rules whose file is gone (`--prune`),
    /// are sent.
    pub(super) fn splunk_macros_finish_all(
        &mut self,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let macros = self.macros;
        let tables: Vec<opentide_compile::config::Tenant> = opentide_compile::plan::tenants(
            self.compile.config,
            &opentide_schema::platforms::PlatformKey::new(PLATFORM),
        )
        .to_vec();
        for tenant in macros.tenants() {
            if super::sysdig::is_stopped(&self.stopped_tenants, PLATFORM, tenant)
                || !macros.of(tenant).any(|item| !item.writes())
            {
                continue;
            }
            let deployer = self.deployer(PLATFORM)?;
            let batch = super::tenant_batch(&tables, tenant);
            let Some(connection) = self.open_or_fail(PLATFORM, &batch, log, deployer)? else {
                continue;
            };
            self.splunk_macros_finish(&batch, &connection, log)?;
        }
        Ok(())
    }

    /// The tenant's macros that left the file, after its saved searches:
    /// left retirable or, when the run retires definitions, retired.
    fn splunk_macros_finish(
        &mut self,
        batch: &Batch,
        connection: &Connection,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let tenant = batch.tenant.name.as_str();
        let macros = self.macros;
        // A saved search of the run that failed or was held back on the
        // tenant: no macro is retired there (`splunk_macro_retire_skipped`,
        // which the connector raises).
        let run_failed = search_failed_on(&log.results, tenant);
        let snapshot = deploy_macros::has_snapshot(self.workspace, tenant);
        for item in macros.of(tenant).filter(|item| !item.writes()) {
            if self.interrupted() {
                return Err(Raised::new("interrupted").stopping(Stops::Run));
            }
            let Some(recorded) = item.recorded.clone() else {
                continue;
            };
            let callers = deploy_macros::callers(item, macros, self.workspace);
            let retire = macros
                .retire
                .then(|| Retire::new(snapshot).with_run_failed(run_failed));
            let finish = MacroFinish::new(recorded)
                .with_callers(callers.clone())
                .with_retire(retire);
            let connector = Splunk::new();
            let outcome = self.block(async {
                connector
                    .finish_macro(self.context(connection), &finish)
                    .await
            });
            let mut result = row(item);
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(error) => {
                    self.fail_macro(&mut result, item, &format!("{error}"));
                    log.finished(result);
                    self.stop_tenant(PLATFORM, tenant, log);
                    return Ok(());
                }
            };
            if let Some(found) = &mut result.splunk_macro
                && outcome.action == Some(MacroAction::Retirable)
            {
                found.callers = Some(callers);
            }
            self.settle_macro(item, &mut result, &outcome);
            if outcome.action == Some(MacroAction::Retire) && outcome.failure.is_none() {
                macros.retired(tenant, &item.identity);
                result.retired = true;
            }
            log.finished(result);
        }
        Ok(())
    }

    /// Why a create on *tenant* is refused before any request: the state is
    /// ignored by git, or this run in CI cannot keep it (deployment-state
    /// 1.16, "The run cannot persist state").
    fn macro_create_refusal(&self, tenant: &str) -> Option<(&'static str, String)> {
        let error = self.with_planning(|planning| {
            planning.name_keyed_refusal(
                "splunk-macros",
                PLATFORM,
                tenant,
                opentide_schema::platforms::SPLUNK_MACROS_ADOPTS_BY_NAME,
            )
        })?;
        let message = if error.code == "deployment_state_unpersisted" {
            format!(
                "a create of a Splunk search macro on tenant {tenant:?} in this CI run cannot \
                 be recorded: only the generated production job (--strategy RELEASE on the \
                 default branch) commits .opentide/states/. The create was refused before any \
                 request. Deploy it from the production job, or pass \
                 --persist-state-externally if this pipeline commits .opentide/states/ itself."
            )
        } else {
            error.message
        };
        Some((error.code, message))
    }

    /// Writes what *outcome* changes in the state file, logs its warnings,
    /// and settles *result* on it.
    fn settle_macro(&mut self, item: &Item, result: &mut RuleResult, outcome: &MacroOutcome) {
        result.action = outcome.action.map(|action| action.as_str().to_owned());
        let owned = owned_change(item, outcome);
        let state = owned.as_ref().unwrap_or(&outcome.state);
        if let Err(error) =
            deploy_macros::record(self.workspace, &item.tenant, &item.identity, state)
        {
            self.fail_macro(result, item, &error);
        }
        for warning in &outcome.warnings {
            self.warned = true;
            tracing::warn!(
                tenant = item.tenant.as_str(),
                name = item.identity.stanza().as_str(),
                detail = warning.message.as_str(),
                "{}",
                warning.code
            );
        }
        if let Some(failure) = &outcome.failure {
            let landed = if outcome.landed.is_empty() {
                String::new()
            } else {
                format!(" (applied: {})", outcome.landed.join(", "))
            };
            let message = format!("{}: {}{landed}", failure.code, failure.message);
            self.fail_macro(result, item, &message);
        }
    }

    /// The macro failed: its row, the run, and the saved searches that call
    /// it.
    fn fail_macro(&mut self, result: &mut RuleResult, item: &Item, message: &str) {
        self.rule_error(result, message);
        self.macros.hold(&item.tenant, &item.identity);
    }
}

/// *item*'s row, begun: what it is, and no outcome yet.
fn row(item: &Item) -> RuleResult {
    let mut result = RuleResult::new(
        PLATFORM,
        Some(&item.tenant),
        &item.id(),
        &item.identity.name,
    );
    result.splunk_macro = Some(MacroRow {
        app: item.identity.app.clone(),
        arity: item.identity.arity,
        callers: None,
    });
    result
}

/// Whether a saved search of the run (not a macro) failed or was held back
/// on the Splunk *tenant*.
fn search_failed_on(results: &[RuleResult], tenant: &str) -> bool {
    results.iter().any(|result| {
        result.platform == PLATFORM
            && result.tenant.as_deref() == Some(tenant)
            && result.splunk_macro.is_none()
            && result.status == "failed"
    })
}

/// What a production run writes into the state file for a macro it owns by
/// the inflight record (deployment-state 1.33, "Production reads the records
/// for ownership"): the record's binding, when the deploy left it as it was
/// and nothing failed, so ownership is recorded where production keeps it.
/// `None` for every other item: *outcome*'s own change stands.
fn owned_change(item: &Item, outcome: &MacroOutcome) -> Option<StateChange> {
    let recorded = item.recorded.as_ref()?;
    (item.from_record && outcome.failure.is_none() && matches!(outcome.state, StateChange::Keep))
        .then(|| StateChange::Record(recorded.clone()))
}

#[cfg(test)]
mod tests {
    use super::{MacroRow, PLATFORM, RuleResult, search_failed_on};

    fn result(platform: &str, tenant: &str, status: &'static str, macro_row: bool) -> RuleResult {
        let mut result = RuleResult::new(platform, Some(tenant), "id", "name");
        result.status = status;
        if macro_row {
            result.splunk_macro = Some(MacroRow {
                app: "search".to_owned(),
                arity: 0,
                callers: None,
            });
        }
        result
    }

    #[test]
    fn only_a_failed_saved_search_of_the_tenant_counts() {
        assert!(search_failed_on(
            &[result(PLATFORM, "a", "failed", false)],
            "a"
        ));
        assert!(!search_failed_on(
            &[result(PLATFORM, "a", "failed", true)],
            "a"
        ));
        assert!(!search_failed_on(
            &[result("elastic", "a", "failed", false)],
            "a"
        ));
        assert!(!search_failed_on(
            &[result(PLATFORM, "b", "failed", false)],
            "a"
        ));
        assert!(!search_failed_on(
            &[result(PLATFORM, "a", "deployed", false)],
            "a"
        ));
        assert!(!search_failed_on(&[], "a"));
    }
}
