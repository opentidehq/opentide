//! Exabeam New-Scale SIEM's sender: the [`Sender`]
//! methods that deploy the rules of `--platform exabeam`.

use super::verdict::RowStatus;
use opentide_connectors::connector::{DeployError, DeployFailure, Deployer, TenantContext};

use super::{
    Batch, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
    TenantCause, operation_of,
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
            let cause = TenantCause::of(&error);
            let text = error.into_connector().text();
            tracing::error!(
                tenant = tenant.as_str(),
                error = text.as_str(),
                critical = true,
                "exabeam_tenant_deployment_failed"
            );
            self.unusable(platform, Some(&tenant), &text, cause);
            log.unreached_on(
                platform,
                &tenant,
                RowStatus::NotAttempted,
                &format!("not attempted: tenant {tenant} failed"),
            );
            return Ok(());
        }
        connection.mark_opened();
        self.run_tenant(
            platform,
            &tenant,
            &connection,
            exabeam,
            planned,
            log,
            false,
            &mut |sender, _, log, (rule, action)| sender.exabeam_prepare(batch, rule, action, log),
        )
    }

    /// One Exabeam rule's request: compiled for the tenant. The rule is
    /// reported when it has none.
    fn exabeam_prepare(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        let platform = opentide_compile::exabeam::PLATFORM;
        let tenant = batch.tenant.name.clone();
        let result = RuleResult::new(platform, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = match self.strategy_of(rule, platform) {
            Ok(strategy) => strategy,
            Err(raised) => {
                self.close(log, result, Err(raised))?;
                return Ok(Prep::Next);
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
                return Ok(Prep::Next);
            }
        };
        let refusal = self.recreate_refusal(&rule.uuid, platform, &tenant);
        let (_, stored) = operation_of(action, strategy);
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
            // The update path's lines name the object; the create path's name
            // the Exabeam rule (the event carries it); a delete's none, an
            // adoption's under a deletion strategy included.
            names_rule: !opentide_connectors::deploy::deletes(action, strategy),
            verb: "",
        })))
    }
}
