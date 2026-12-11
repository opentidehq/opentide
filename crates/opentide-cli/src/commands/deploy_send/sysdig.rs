//! Sysdig Secure's sender: the [`Sender`] methods that
//! deploy the rules of `--platform sysdig`.

use opentide_compile::Json as CJson;
use opentide_connectors::connector::{DeployFailure, TenantState};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::OsFs;
use opentide_workspace::state::sysdig::Recorded;

use super::{
    Batch, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
    operation_of,
};
use crate::json::Json;

impl Sender<'_, '_> {
    /// Sysdig: each rule planned from deployment state, then created and
    /// added to its runtime policies, updated, disabled or deleted.
    pub(super) fn sysdig(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        self.tenants(TENANTS_AT_ONCE, batches, log, Self::sysdig_tenant)
    }

    /// One tenant's rules of [`sysdig`](Self::sysdig).
    fn sysdig_tenant(&mut self, batch: &Batch, log: &mut DeployLog<'_>) -> Result<(), Raised> {
        const PLATFORM: &str = PlatformId::Sysdig.as_str();
        let planned = self.screen(PLATFORM, batch, log);
        if planned.is_empty() {
            return Ok(());
        }
        let deployer = self.deployer(PLATFORM)?;
        let Some(connection) = self.open_or_fail(PLATFORM, batch, log, deployer)? else {
            return Ok(());
        };
        // The run's policy listing: the tenant's policies are listed once,
        // when a rule first needs them, and read by id after (#3450).
        let state = opentide_connectors::sysdig::tenant_state();
        let tenant_policies: Vec<String> =
            match opentide_compile::deploy::setup(&batch.table, "policies") {
                Some(CJson::Array(items)) => items.iter().map(Json::to_text).collect(),
                _ => Vec::new(),
            };
        self.run_tenant(
            PLATFORM,
            &batch.tenant.name,
            &connection,
            deployer,
            planned,
            log,
            false,
            &mut |sender, _, log, (rule, action)| {
                sender.sysdig_prepare(batch, rule, action, &tenant_policies, &state, log)
            },
        )
    }

    /// One Sysdig rule's request: compiled for the tenant, with its runtime
    /// policies and the run's *state* (its one policy listing). The rule is
    /// reported when it has none.
    fn sysdig_prepare(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        tenant_policies: &[String],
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
                tenant_policies,
            )
            .map_err(|error| Raised::new(format!("Rule {} ({}): {error}", rule.uuid, rule.name)))
        });
        let (strategy, request) = match (strategy, built) {
            (Ok(strategy), Ok(request)) => (strategy, request),
            (Err(raised), _) | (_, Err(raised)) => {
                self.close(log, result, Err(raised.clone()))?;
                return Ok(Prep::Next);
            }
        };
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
    /// name and policies. `None` without a binding, for a sysdig-1.0 one
    /// (the bare id) and for a shard that does not read (planning reported
    /// it already).
    pub(super) fn sysdig_recorded(&self, uuid: &str, tenant: &str) -> Option<Recorded> {
        super::deploy_state::Shard::load(&OsFs, self.workspace.root(), uuid)
            .ok()?
            .sysdig_recorded(tenant)
    }
}
