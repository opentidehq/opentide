//! Datadog Cloud SIEM's sender: the [`Sender`] methods that deploy the
//! rules of `--platform datadog`.

use opentide_connectors::connector::{
    DeployError, DeployFailure, Deployer, TenantContext,
};
use opentide_connectors::deploy::outcome::{Plan, keeps, settle};
use opentide_schema::platforms::PlatformId;

use super::{
    At, Batch, Connection, DeployLog, Planned, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
    operation_of, raised,
};

impl Sender<'_, '_> {
    /// Datadog Cloud SIEM (RFC rfc-datadog-cloud-siem §8.3): each rule
    /// planned from deployment state, then validated and created, updated
    /// only when a property opentide owns differs (or disabled) by the
    /// recorded id, or deleted. A refused key, an unknown site or a tenant
    /// with no answer stops its batch.
    pub(super) fn datadog(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let datadog = self.deployer(opentide_compile::datadog::PLATFORM)?;
        self.tenants(TENANTS_AT_ONCE, batches, log, |sender, batch, log| {
            sender.datadog_tenant(datadog, batch, log)
        })
    }

    /// One tenant's rules of [`datadog`](Self::datadog).
    fn datadog_tenant(
        &mut self,
        datadog: &dyn Deployer,
        batch: &Batch,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let platform = opentide_compile::datadog::PLATFORM;
        let tenant = batch.tenant.name.clone();
        let planned = self.screen(platform, batch, log);
        if planned.is_empty() {
            return Ok(());
        }
        let Some(connection) = self.connect_or_fail(platform, batch, log)? else {
            return Ok(());
        };
        let cancel = self.cancel.clone();
        let context = TenantContext {
            tenant: &connection.tenant,
            http: &connection.http,
            cancel: &cancel,
        };
        let opened = self
            .block(async { Ok(datadog.open(context).await) })
            .map_err(DeployError::from)
            .and_then(|opened| opened);
        if let Err(error) = opened {
            // An unset key variable or a site that is not one: no rule
            // on the tenant can deploy.
            let text = error.into_connector().text();
            tracing::error!(
                tenant = tenant.as_str(),
                error = text.as_str(),
                critical = true,
                "datadog_tenant_deployment_failed"
            );
            self.unusable(platform, Some(&tenant), &text);
            log.unreached_on(
                platform,
                &tenant,
                "not_attempted",
                &format!("not attempted: tenant {tenant} failed"),
            );
            return Ok(());
        }
        connection.mark_opened();
        for (rule, action) in planned {
            connection.rule_begins();
            if self.datadog_rule(&connection, batch, rule, &action, datadog, log)? {
                break;
            }
        }
        Ok(())
    }

    /// One Datadog rule: compiled for the tenant, sent, and its result
    /// logged. `true` when the tenant failed and the rest of its rules are
    /// left out.
    fn datadog_rule(
        &mut self,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        datadog: &dyn Deployer,
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        let platform = opentide_compile::datadog::PLATFORM;
        let tenant = batch.tenant.name.clone();
        let result = RuleResult::new(platform, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = match self.strategy_of(rule, platform) {
            Ok(strategy) => strategy,
            Err(raised) => {
                self.close(log, result, Err(raised))?;
                return Ok(false);
            }
        };
        // The dry run's compile ([`Compiler`]), so it shows this body. A
        // disable is compiled without the tenant there (RFC §8.2).
        let request = match opentide_connectors::deploy::datadog_request(
            self.compile,
            rule,
            &batch.table,
            action,
            strategy,
        ) {
            Ok(request) => request,
            Err(error) => {
                let raised = Raised::new(format!("Rule {} ({}): {error}", rule.uuid, rule.name));
                self.close(log, result, Err(raised))?;
                return Ok(false);
            }
        };
        let recreate_refusal = self.recreate_refusal(&rule.uuid, platform, &tenant);
        let (_, stored) = operation_of(action, strategy);
        let mut request = request;
        if let Some(refusal) = &recreate_refusal {
            request = request
                .refusing_recreate(DeployFailure::new(refusal.code, refusal.message.clone()));
        }
        let context = self.context(connection);
        let deployed = self
            .block(async { Ok(datadog.deploy(context, &request).await) })
            .map_err(|error| raised(&error))?;
        let refusal = recreate_refusal
            .as_ref()
            .map(|refusal| DeployFailure::new(refusal.code, refusal.message.clone()));
        let plan = Plan {
            stored,
            keeps: keeps(PlatformId::Datadog),
            refusal: refusal.as_ref(),
            absent_on_not_found: false,
        };
        let at = At {
            platform: PlatformId::Datadog.as_str(),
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
