//! Sysdig Secure's sender: the [`Sender`] methods that
//! deploy the rules of `--platform sysdig`.

use opentide_connectors::connector::{DeployFailure, TenantState};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::OsFs;
use opentide_workspace::state::sysdig::Recorded;

use super::{
    Batch, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
    operation_of,
};

impl Sender<'_, '_> {
    /// Sysdig: each rule planned from deployment state, then created and
    /// added to its runtime policies, updated, disabled or deleted.
    pub(super) fn sysdig(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        self.tenants(TENANTS_AT_ONCE, batches, log, Self::sysdig_tenant)?;
        // The tenants only definitions reach (falco-1.0, #3457).
        let definitions_only = self.definition_only_batches(batches);
        self.tenants(TENANTS_AT_ONCE, &definitions_only, log, Self::sysdig_tenant)
    }

    /// A batch with no rule for each tenant the workspace's definitions
    /// reach and no rule of the run does.
    fn definition_only_batches(&self, batches: &[Batch]) -> Vec<Batch> {
        let tables = opentide_compile::plan::tenants(
            self.compile.config,
            &opentide_schema::platforms::PlatformKey::new(PlatformId::Sysdig.as_str()),
        );
        self.definitions
            .tenants()
            .into_iter()
            .filter(|tenant| !batches.iter().any(|batch| batch.tenant.name == *tenant))
            .filter_map(|tenant| {
                let table = tables.iter().find(|table| table.name == tenant)?;
                Some(Batch {
                    tenant: super::super::query::Configured {
                        name: tenant.to_owned(),
                        setup: table.setup.as_object().cloned().unwrap_or_default(),
                    },
                    table: table.clone(),
                    rules: Vec::new(),
                })
            })
            .collect()
    }

    /// One tenant's definitions and rules of [`sysdig`](Self::sysdig): the
    /// definitions that are created or updated, then the rules. What is
    /// deleted follows the run's retirements ([`Sender::definitions_finish_all`],
    /// sysdig-1.1 1.13, "Lifecycle").
    fn sysdig_tenant(&mut self, batch: &Batch, log: &mut DeployLog<'_>) -> Result<(), Raised> {
        const PLATFORM: &str = PlatformId::Sysdig.as_str();
        let planned = self.screen(PLATFORM, batch, log);
        let has_definitions = self
            .definitions
            .of(&batch.tenant.name)
            .any(|item| item.kept.is_none());
        if planned.is_empty() && !has_definitions {
            return Ok(());
        }
        let deployer = self.deployer(PLATFORM)?;
        // The tenant begun through the registry's deployer: its listed
        // policies are checked once against the tenant's one policy listing
        // before any write (a missing or Sysdig-managed one stops the
        // tenant), and the listing is the run's state (#3450).
        let Some((connection, state)) = self.begin_or_fail(PLATFORM, batch, log, deployer)? else {
            return Ok(());
        };
        if self.definitions_apply(batch, &connection, log)? {
            return Ok(());
        }
        if !planned.is_empty() {
            self.run_tenant(
                PLATFORM,
                &batch.tenant.name,
                &connection,
                deployer,
                planned,
                log,
                false,
                &mut |sender, _, log, (rule, action)| {
                    sender.sysdig_prepare(batch, rule, action, &state, log)
                },
            )?;
        }
        Ok(())
    }

    /// One Sysdig rule's request: compiled for the tenant, with its runtime
    /// policies and the run's *state* (its one policy listing). The rule is
    /// reported when it has none.
    fn sysdig_prepare(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        state: &TenantState,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        const PLATFORM: &str = PlatformId::Sysdig.as_str();
        let tenant = batch.tenant.name.clone();
        let result = RuleResult::new(PLATFORM, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = self.strategy_of(rule, PLATFORM);
        // The dry run's compile ([`Compiler`]), so it shows this body and
        // the block's policies.
        let built = strategy.clone().and_then(|strategy| {
            opentide_connectors::deploy::sysdig_request(
                self.compile,
                rule,
                &batch.table,
                action,
                strategy,
            )
            .map_err(|error| {
                // A Sysdig code leads the row's error, as the connector's
                // own do (`sysdig_policy_missing: …`), so a script keys on it.
                let code = match error.code {
                    opentide_compile::rule::CompileCode::SysdigPolicyRequired => {
                        format!("{}: ", error.code)
                    }
                    _ => String::new(),
                };
                Raised::new(format!("Rule {} ({}): {code}{error}", rule.uuid, rule.name))
            })
        });
        let (strategy, request) = match (strategy, built) {
            (Ok(strategy), Ok(request)) => (strategy, request),
            (Err(raised), _) | (_, Err(raised)) => {
                self.close(log, result, Err(raised.clone()))?;
                return Ok(Prep::Next);
            }
        };
        // A rule that names a definition that failed on this tenant is not
        // sent (falco-1.0, "Ordering").
        if let Some(held) = self.definitions.holding(&tenant, &request.body) {
            let raised = Raised::new(format!(
                "{}: the rule names '{held}', a Falco definition that failed on tenant \
                 {tenant} in this run, so it is not sent",
                opentide_connectors::sysdig::FALCO_FAILED
            ));
            self.close(log, result, Err(raised))?;
            return Ok(Prep::Next);
        }
        let refusal = self.recreate_refusal(&rule.uuid, PLATFORM, &tenant);
        let (_, stored) = operation_of(action, strategy);
        // What the binding records beside the id: the policies reconcile
        // leaves when they are no longer desired (#3448).
        let recorded = stored.and_then(|_| self.sysdig_recorded(&rule.uuid, &tenant));
        let request = request.with_state(state.clone()).with_recorded(recorded);
        let request = match &refusal {
            Some(refusal) => {
                request.refusing_recreate(DeployFailure::new(refusal.code, refusal.message.clone()))
            }
            None => request,
        };
        Ok(Prep::Send(Box::new(Outgoing {
            result,
            request,
            stored: stored.map(str::to_owned),
            refusal,
            absent_on_not_found: false,
            names_rule: false,
            verb: "",
        })))
    }

    /// What the rule's Sysdig binding on *tenant* records beside the id: its
    /// name and policies, and a pending replacement. The binding is the one
    /// the run sees: a pull or merge request run's inflight id record's when
    /// the shard has none, so a rerun tunes, leaves policies and finishes a
    /// replacement as the run that bound it would. `None` without a binding,
    /// and for files that do not read (planning reported them already).
    pub(super) fn sysdig_recorded(&self, uuid: &str, tenant: &str) -> Option<Recorded> {
        opentide_workspace::state::inflight::seen_sysdig(
            &OsFs,
            self.workspace.root(),
            uuid,
            tenant,
            self.records(),
        )
        .ok()
        .flatten()
        .map(|binding| binding.recorded)
    }
}

/// Whether *tenant* of *platform* is among the tenants the run stopped.
pub(super) fn is_stopped(stopped: &[(String, String)], platform: &str, tenant: &str) -> bool {
    stopped
        .iter()
        .any(|(held, name)| held == platform && name == tenant)
}

#[cfg(test)]
mod stopped_tests {
    use super::is_stopped;

    #[test]
    fn a_tenant_is_stopped_only_on_its_own_platform() {
        let stopped = vec![
            ("sysdig".to_owned(), "a".to_owned()),
            ("elastic".to_owned(), "b".to_owned()),
        ];
        assert!(is_stopped(&stopped, "sysdig", "a"));
        assert!(!is_stopped(&stopped, "sysdig", "b"));
        assert!(!is_stopped(&stopped, "elastic", "a"));
        assert!(!is_stopped(&stopped, "sysdig", "c"));
        assert!(!is_stopped(&[], "sysdig", "a"));
    }
}
