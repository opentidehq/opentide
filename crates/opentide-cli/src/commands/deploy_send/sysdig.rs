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
        // The tenant begun through the registry's deployer: its listed
        // policies are checked once against the tenant's one policy listing
        // before any write (a missing or Sysdig-managed one stops the
        // tenant), and the listing is the run's state (#3450).
        let Some((connection, state)) = self.begin_or_fail(PLATFORM, batch, log, deployer)? else {
            return Ok(());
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
                sender.sysdig_prepare(batch, rule, action, &state, log)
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
    /// name and policies. `None` without a binding, and for a shard that
    /// does not read (planning reported it already).
    pub(super) fn sysdig_recorded(&self, uuid: &str, tenant: &str) -> Option<Recorded> {
        super::deploy_state::Shard::load(&OsFs, self.workspace.root(), uuid)
            .ok()?
            .sysdig_recorded(tenant)
    }
}
