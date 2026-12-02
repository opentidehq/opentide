//! Exabeam New-Scale SIEM's sender: the [`Sender`]
//! methods that deploy the rules of `--platform exabeam`.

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
    /// Exabeam New-Scale SIEM: each rule planned from
    /// deployment state, then created after a name check, updated (or
    /// disabled) by the recorded id, or deleted. A refused key, a tenant
    /// without the licence or with no answer stops its batch.
    pub(super) fn exabeam(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let exabeam = self.deployer(opentide_compile::exabeam::PLATFORM)?;
        self.tenants(TENANTS_AT_ONCE, batches, log, |sender, batch, log| {
            sender.exabeam_tenant(exabeam, batch, log)
        })
    }

    /// One tenant's rules of [`exabeam`](Self::exabeam).
    fn exabeam_tenant(
        &mut self,
        exabeam: &dyn Deployer,
        batch: &Batch,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let platform = opentide_compile::exabeam::PLATFORM;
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
        // The credentials, then the sign-in, once: the rules reuse the
        // token (#1701).
        let opened = self
            .block(async { Ok(exabeam.open(context).await) })
            .map_err(DeployError::from)
            .and_then(|opened| opened);
        if let Err(error) = opened {
            // An unset credential variable, or a sign-in refused or never
            // answered: no rule on the tenant can deploy.
            let text = error.into_connector().text();
            tracing::error!(
                tenant = tenant.as_str(),
                error = text.as_str(),
                critical = true,
                "exabeam_tenant_deployment_failed"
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
            if self.exabeam_rule(&connection, batch, rule, &action, exabeam, log)? {
                break;
            }
        }
        Ok(())
    }

    /// One Exabeam rule: compiled, sent, and its result logged. `true` when
    /// the tenant failed and the rest of its rules are left out.
    fn exabeam_rule(
        &mut self,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        exabeam: &dyn Deployer,
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        let platform = opentide_compile::exabeam::PLATFORM;
        let tenant = batch.tenant.name.clone();
        let result = RuleResult::new(platform, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = match self.strategy_of(rule, platform) {
            Ok(strategy) => strategy,
            Err(raised) => {
                self.close(log, result, Err(raised))?;
                return Ok(false);
            }
        };
        // The dry run's compile ([`Compiler`]), so it shows this body; a delete
        // sends none.
        let request = match opentide_connectors::deploy::exabeam_request(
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
            .block(async { Ok(exabeam.deploy(context, &request).await) })
            .map_err(|error| raised(&error))?;
        let refusal = recreate_refusal
            .as_ref()
            .map(|refusal| DeployFailure::new(refusal.code, refusal.message.clone()));
        let plan = Plan {
            stored,
            keeps: keeps(PlatformId::Exabeam),
            refusal: refusal.as_ref(),
            absent_on_not_found: false,
        };
        let at = At {
            platform: PlatformId::Exabeam.as_str(),
            verb: "",
            rule,
            tenant: &tenant,
            connection,
            refusal: recreate_refusal.as_ref(),
            names_rule: !matches!(action, Planned::Delete(_)),
        };
        self.finish_rule(&at, result, settle(deployed, &plan), log)
    }
}
