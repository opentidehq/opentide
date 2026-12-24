//! Datadog Cloud SIEM's sender: the [`Sender`] methods that deploy the
//! rules of `--platform datadog`.

use super::verdict::RowStatus;
use opentide_compile::datadog::{References, recorded_ids, reference_order, referenced_rules};
use opentide_connectors::connector::{DeployError, DeployFailure, Deployer, TenantContext};
use opentide_workspace::OsFs;

use super::{
    Batch, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
    TenantCause, operation_of,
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
        let planned = in_reference_order(self.screen(platform, batch, log));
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
            let cause = TenantCause::of(&error);
            let text = error.into_connector().text();
            tracing::error!(
                tenant = tenant.as_str(),
                error = text.as_str(),
                critical = true,
                "datadog_tenant_deployment_failed"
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
        // Up to four rules' requests at once (#3415), each rule reported in
        // plan order.
        self.run_tenant_at_once(
            platform,
            &tenant,
            &connection,
            datadog,
            planned,
            log,
            false,
            &mut |sender, _, _, (rule, action)| sender.datadog_prepare(batch, rule, action),
            opentide_connectors::datadog::RULES_AT_ONCE,
        )
    }

    /// One Datadog rule's request: compiled for the tenant. A rule that has
    /// none is reported in its turn ([`Prep::Report`]), after the rules
    /// before it that are still on the wire.
    fn datadog_prepare(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
    ) -> Result<Prep, Raised> {
        let platform = opentide_compile::datadog::PLATFORM;
        let tenant = batch.tenant.name.clone();
        let result = RuleResult::new(platform, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = match self.strategy_of(rule, platform) {
            Ok(strategy) => strategy,
            Err(raised) => return Ok(Prep::Report(Box::new((result, raised)))),
        };
        // The dry run's compile ([`Compiler`]), so it shows this body. A
        // disable is compiled without the tenant there (RFC §8.2). The rules
        // its `from: signals` queries name are read from deployment state
        // now: a rule created earlier in this run has recorded its id.
        // A pull or merge request run reads the inflight id record too: a
        // rule it created is bound there, not in the shard.
        let records = self.records();
        // A record of a named rule that does not read fails the rule with
        // the state's code: its id is not known to be absent.
        if let Some(error) = opentide_compile::datadog::unreadable_record(
            &OsFs,
            self.workspace.root(),
            &tenant,
            rule,
            records,
        ) {
            tracing::error!(
                uuid = rule.uuid.as_str(),
                tenant = tenant.as_str(),
                name = rule.name.as_str(),
                code = error.code,
                error = error.message.as_str(),
                "{}",
                error.code
            );
            let raised = Raised::new(format!(
                "{}: Rule {} ({}): {}",
                error.code, rule.uuid, rule.name, error.message
            ));
            return Ok(Prep::Report(Box::new((result, raised))));
        }
        let ids = recorded_ids(&OsFs, self.workspace.root(), &tenant, rule, records);
        let request = match opentide_connectors::deploy::datadog_request(
            self.compile,
            rule,
            &batch.table,
            action,
            strategy,
            References::Tenant {
                tenant: &tenant,
                ids: &ids,
            },
        ) {
            Ok(request) => request,
            Err(error) => {
                // The rule fails with the compiler's code (an alias the
                // tenant lacks, a named rule with no id there) leading.
                tracing::error!(
                    uuid = rule.uuid.as_str(),
                    tenant = tenant.as_str(),
                    name = rule.name.as_str(),
                    code = error.code.as_str(),
                    error = error.reason.as_str(),
                    "{}",
                    error.code
                );
                let raised = Raised::new(format!(
                    "{}: Rule {} ({}): {error}",
                    error.code, rule.uuid, rule.name
                ));
                return Ok(Prep::Report(Box::new((result, raised))));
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
            names_rule: false,
            verb: "",
        })))
    }
}

/// A tenant's planned rules in the order they deploy in: every rule another
/// names in `rules` first, so it has recorded its id when the rule that names
/// it compiles ([`reference_order`]).
fn in_reference_order<T>(
    planned: Vec<(&opentide_compile::Rule, T)>,
) -> Vec<(&opentide_compile::Rule, T)> {
    let named: Vec<(String, Vec<String>)> = planned
        .iter()
        .map(|(rule, _)| (rule.uuid.clone(), referenced_rules(rule)))
        .collect();
    let mut slots: Vec<Option<(&opentide_compile::Rule, T)>> =
        planned.into_iter().map(Some).collect();
    reference_order(&named)
        .into_iter()
        .filter_map(|index| slots.get_mut(index).and_then(Option::take))
        .collect()
}
