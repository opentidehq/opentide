//! Sysdig Secure's sender: the [`Sender`] methods that
//! deploy the rules of `--platform sysdig`.

use opentide_compile::Json as CJson;
use opentide_connectors::connector::{DeployError, DeployFailure};
use opentide_connectors::deploy::outcome::{Plan, keeps, settle};
use opentide_schema::platforms::PlatformId;

use super::{
    At, Batch, Connection, DeployLog, Planned, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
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
        let tenant_policies: Vec<String> =
            match opentide_compile::deploy::setup(&batch.table, "policies") {
                Some(CJson::Array(items)) => items.iter().map(Json::to_text).collect(),
                _ => Vec::new(),
            };
        for (rule, action) in planned {
            connection.rule_begins();
            if self.sysdig_rule(&connection, batch, rule, &action, &tenant_policies, log)? {
                break;
            }
        }
        Ok(())
    }

    /// One Sysdig rule: compiled, sent, and its result logged. `true` when
    /// the tenant failed and the rest of its rules are left out.
    fn sysdig_rule(
        &mut self,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        tenant_policies: &[String],
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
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
                return Ok(false);
            }
        };
        let recreate_refusal = self.recreate_refusal(&rule.uuid, PLATFORM, &tenant);
        let (_, stored) = operation_of(action, strategy);
        let mut request = request;
        if let Some(refusal) = &recreate_refusal {
            request = request
                .refusing_recreate(DeployFailure::new(refusal.code, refusal.message.clone()));
        }
        let context = self.context(connection);
        let engine = self.deployer(PLATFORM)?;
        let deployed = self
            .block(async { Ok(engine.deploy(context, &request).await) })
            .unwrap_or_else(|error| Err(DeployError::from(error)));
        let refusal = recreate_refusal
            .as_ref()
            .map(|refusal| DeployFailure::new(refusal.code, refusal.message.clone()));
        let plan = Plan {
            stored,
            keeps: keeps(PlatformId::Sysdig),
            refusal: refusal.as_ref(),
            absent_on_not_found: false,
        };
        let at = At {
            platform: PlatformId::Sysdig.as_str(),
            verb: "",
            rule,
            tenant: &tenant,
            connection,
            refusal: recreate_refusal.as_ref(),
            names_rule: false,
        };
        self.finish_rule(&at, result, settle(deployed, &plan), log)
    }
}
