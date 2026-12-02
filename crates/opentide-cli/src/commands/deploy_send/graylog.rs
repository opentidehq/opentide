//! Graylog's sender: the [`Sender`] methods that deploy
//! the rules of `--platform graylog`.

use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{
    DeployError, DeployFailure, DeployRequest, Deployer, Operation, TenantState,
};
use opentide_connectors::deploy::outcome::{Plan, keeps, settle};
use opentide_connectors::tenant_codes;
use opentide_schema::platforms::PlatformId;

use super::{
    At, Batch, Connection, DeployLog, Planned, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
};

impl Sender<'_, '_> {
    /// Graylog: the version is read once per tenant (a vulnerable one warned
    /// about), then each rule's event definition, compiled for it, is
    /// created, updated, unscheduled or deleted through the platform's
    /// `Deployer`.
    pub(super) fn graylog(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        self.tenants(TENANTS_AT_ONCE, batches, log, Self::graylog_tenant)
    }

    /// One tenant's rules of [`graylog`](Self::graylog).
    fn graylog_tenant(&mut self, batch: &Batch, log: &mut DeployLog<'_>) -> Result<(), Raised> {
        const PLATFORM: &str = PlatformId::Graylog.as_str();
        let tenant = batch.tenant.name.clone();
        let planned = self.screen(PLATFORM, batch, log);
        if planned.is_empty() {
            return Ok(());
        }
        let Some(connection) = self.connect_or_fail(PLATFORM, batch, log)? else {
            return Ok(());
        };
        // The tenant begun through the registry's deployer: its version is
        // read once, before any write. A refused token, an unsupported version
        // or an unreachable tenant stops the tenant.
        let deployer = self.deployer(PLATFORM)?;
        let context = self.context(&connection);
        let state = match self.block(async { Ok(deployer.begin(context).await) }) {
            Ok(Ok(state)) => state,
            Ok(Err(error)) => {
                // A refused read has its own code and reason; any other
                // failure is named by the connector error it came from.
                let (code, reason) = match error.connector.as_deref() {
                    None => (error.failure.code, error.failure.message.clone()),
                    Some(connector) => {
                        let code = match connector {
                            ConnectorError::Refused { .. } => "graylog_version_unsupported",
                            ConnectorError::Authentication { .. } => {
                                "graylog_tenant_unauthenticated"
                            }
                            _ => tenant_codes::GRAYLOG.unreachable,
                        };
                        (code, connector.text())
                    }
                };
                self.unusable(PLATFORM, Some(&tenant), &reason);
                log.unreached_on(
                    PLATFORM,
                    &tenant,
                    "not_attempted",
                    &format!("not attempted: tenant {tenant} failed"),
                );
                tracing::error!(
                    tenant = tenant.as_str(),
                    code,
                    error = reason.as_str(),
                    critical = true,
                    "graylog_tenant_deployment_failed"
                );
                return Ok(());
            }
            Err(error) => {
                // The run stopped under the read (an interrupt, a runtime
                // that is gone): the tenant is unreachable.
                let text = error.text();
                self.unusable(PLATFORM, Some(&tenant), &text);
                log.unreached_on(
                    PLATFORM,
                    &tenant,
                    "not_attempted",
                    &format!("not attempted: tenant {tenant} failed"),
                );
                tracing::error!(
                    tenant = tenant.as_str(),
                    code = tenant_codes::GRAYLOG.unreachable,
                    error = text.as_str(),
                    critical = true,
                    "graylog_tenant_deployment_failed"
                );
                return Ok(());
            }
        };
        let Some(&version) = state.get::<opentide_compile::graylog::Version>() else {
            return Err(Raised::new(
                "the Graylog deployer began the tenant without reading its version",
            ));
        };
        if opentide_compile::graylog::is_vulnerable(version) {
            self.warned = true;
            tracing::warn!(
                tenant = tenant.as_str(),
                detail = format!(
                    "Graylog {version} does not revoke access tokens reliably ({}); upgrade \
                     to 6.3.12, 7.0.16, 7.1.12 or later",
                    opentide_compile::graylog::ADVISORY
                ),
                "graylog_version_vulnerable"
            );
        }
        // The version read was the tenant's opening: what follows is a rule's.
        connection.mark_opened();
        for (rule, action) in planned {
            connection.rule_begins();
            if self.graylog_rule(deployer, &connection, batch, rule, &action, &state, log)? {
                break;
            }
        }
        Ok(())
    }

    /// The request a Graylog rule sends ([`opentide_connectors::deploy::graylog_request`]),
    /// its compile failure logged with its code and the version's warnings
    /// logged as they come. `Err` is the reason the rule fails.
    fn graylog_request(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        version: opentide_compile::graylog::Version,
        operation: Operation,
        stored: Option<&str>,
    ) -> Result<DeployRequest, String> {
        use opentide_connectors::deploy::{BuildError, graylog_request};
        let tenant = batch.tenant.name.as_str();
        let built = graylog_request(
            self.compile,
            rule,
            &batch.table,
            version,
            action,
            operation,
            stored,
        )
        .map_err(|error| {
            // An alias the tenant does not define (or any other compile
            // failure) fails the rule with its own code, and the reason keeps the
            // hint the dry run shows (what to add to which table).
            if let BuildError::Compile(error) = &error {
                tracing::error!(
                    uuid = rule.uuid.as_str(),
                    tenant,
                    name = rule.name.as_str(),
                    code = error.code.as_str(),
                    error = error.reason.as_str(),
                    "{}",
                    error.code
                );
            }
            error.to_string()
        })?;
        for warning in &built.warnings {
            self.warned = true;
            tracing::warn!(
                uuid = rule.uuid.as_str(),
                tenant,
                detail = warning.message.as_str(),
                "{}",
                warning.code
            );
        }
        Ok(built.request)
    }

    /// One Graylog rule: compiled for the tenant's version, sent, and its
    /// result logged. `true` when the tenant failed and the rest of its rules
    /// are left out.
    #[expect(
        clippy::too_many_arguments,
        reason = "one rule's send, as the other platforms take it"
    )]
    fn graylog_rule(
        &mut self,
        deployer: &dyn Deployer,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        state: &TenantState,
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        const PLATFORM: &str = PlatformId::Graylog.as_str();
        // The version is read: the request carries it, and the deployer reads
        // it no more.
        let Some(&version) = state.get::<opentide_compile::graylog::Version>() else {
            return Err(Raised::new("the Graylog tenant's version is not known"));
        };
        let tenant = batch.tenant.name.clone();
        let mut result = RuleResult::new(PLATFORM, Some(&tenant), &rule.uuid, &rule.name);
        // A strategy screening missed fails the rule, as on the other
        // platforms: it does not leave the tenant.
        let disable = match self.strategy_of(rule, PLATFORM) {
            Ok(strategy) => strategy == StatusStrategy::Disablement,
            Err(raised) => {
                self.close(log, result, Err(raised))?;
                return Ok(false);
            }
        };
        let (operation, stored) = match &action {
            Planned::Create => (Operation::Create, None),
            Planned::Update(id) if disable => (Operation::Disable, Some(id.as_str())),
            Planned::Update(id) => (Operation::Update, Some(id.as_str())),
            Planned::Delete(id) => (Operation::Delete, Some(id.as_str())),
        };
        let mut request =
            match self.graylog_request(batch, rule, action, version, operation, stored) {
                Ok(request) => request,
                Err(reason) => {
                    self.rule_error(&mut result, &reason);
                    log.finished(result);
                    return Ok(false);
                }
            };
        request = request.with_state(state.clone());
        let recreate_refusal = self.recreate_refusal(&rule.uuid, PLATFORM, &tenant);
        let refusal = recreate_refusal
            .as_ref()
            .map(|refusal| DeployFailure::new(refusal.code, refusal.message.clone()));
        if let Some(refusal) = &refusal {
            request = request.refusing_recreate(refusal.clone());
        }
        let context = self.context(connection);
        let sent = self
            .block(async { Ok(deployer.deploy(context, &request).await) })
            .unwrap_or_else(|error| Err(DeployError::from(error)));
        let plan = Plan {
            stored,
            keeps: keeps(PlatformId::Graylog),
            refusal: refusal.as_ref(),
            absent_on_not_found: false,
        };
        let at = At {
            platform: PlatformId::Graylog.as_str(),
            verb: "",
            rule,
            tenant: &tenant,
            connection,
            refusal: recreate_refusal.as_ref(),
            names_rule: false,
        };
        self.finish_rule(&at, result, settle(sent, &plan), log)
    }
}
