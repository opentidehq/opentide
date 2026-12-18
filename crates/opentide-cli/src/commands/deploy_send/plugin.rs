//! The platform plugins' sender: the [`Sender`] methods that deploy a
//! plugin platform's rules through its `Deployer`, the body a plugin is
//! sent and how its failures read.

use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{DeployRequest, Deployer, Operation};

use super::{
    Batch, Connection, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender, Stops,
    TenantCause, action_verb, raised,
};

impl Sender<'_, '_> {
    /// A platform plugin (UC-4.5b, #835): each rule planned from deployment
    /// state as the built-in platforms that keep ids are, then sent through
    /// the plugin's `Deployer`: created (the id it returns recorded), updated
    /// or disabled (by the stored id), or deleted (the id forgotten).
    pub(super) fn plugin(
        &mut self,
        platform: &str,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let cx = self.cx;
        let deployer = cx
            .registry
            .get(platform)
            .and_then(opentide_connectors::Platform::deployer)
            .ok_or_else(|| Raised::new(format!("platform plugin {platform} cannot deploy")))?;
        // One tenant at a time: a plugin's Python code was written for one
        // call at a time, and nothing says it can take calls from several
        // threads.
        self.tenants(1, batches, log, |sender, batch, log| {
            sender.plugin_tenant(deployer, platform, batch, log)
        })
    }

    /// One tenant's rules of [`plugin`](Self::plugin).
    fn plugin_tenant(
        &mut self,
        deployer: &dyn Deployer,
        platform: &str,
        batch: &Batch,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let planned = self.screen(platform, batch, log);
        if planned.is_empty() {
            return Ok(());
        }
        let Some(connection) = self.open_or_fail(platform, batch, log, deployer)? else {
            return Ok(());
        };
        self.run_tenant(
            platform,
            &batch.tenant.name,
            &connection,
            deployer,
            planned,
            log,
            false,
            &mut |sender, connection, log, (rule, action)| {
                sender.plugin_prepare(platform, connection, batch, rule, action, log)
            },
        )
    }

    /// One rule on a plugin's tenant: the request the plugin receives (its
    /// `body` the rule, its block for the platform, and the stored id). The
    /// rule is reported when it has none.
    fn plugin_prepare(
        &mut self,
        platform: &str,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        let tenant = batch.tenant.name.as_str();
        let result = RuleResult::new(platform, Some(tenant), &rule.uuid, &rule.name);
        match self.plugin_request(platform, rule, action) {
            Ok((request, stored)) => {
                // The plugin sends from Python, outside the tenant's client:
                // what it sent and what the tenant took cannot be counted, so
                // from its first call the tenant may have taken a rule.
                connection.sends_elsewhere();
                Ok(Prep::Send(Box::new(Outgoing {
                    result,
                    request,
                    stored: stored.map(str::to_owned),
                    refusal: None,
                    absent_on_not_found: false,
                    names_rule: false,
                    verb: action_verb(action),
                })))
            }
            Err(raised) => {
                let outcome = Err(raised);
                if self.raised_before_any_rule(connection, platform, tenant, log, &outcome) {
                    return Ok(Prep::Stop);
                }
                if let Err(raised) = self.close(log, result, outcome) {
                    self.tenant_failed(platform, tenant, log, raised, true)?;
                    return Ok(Prep::Stop);
                }
                Ok(Prep::Next)
            }
        }
    }

    /// The request the plugin receives for a rule, and the id state held.
    fn plugin_request<'p>(
        &self,
        platform: &str,
        rule: &opentide_compile::Rule,
        action: &'p Planned,
    ) -> Result<(DeployRequest, Option<&'p str>), Raised> {
        let disables = self.strategy_of(rule, platform)? == StatusStrategy::Disablement;
        let (operation, stored) = match action {
            Planned::Create => (Operation::Create, None),
            Planned::Update(id) if disables => (Operation::Disable, Some(id.as_str())),
            Planned::Update(id) => (Operation::Update, Some(id.as_str())),
            Planned::Delete(id) => (Operation::Delete, Some(id.as_str())),
        };
        Ok((
            opentide_connectors::deploy::plugin_request(rule, platform, operation, stored),
            stored,
        ))
    }
}

/// A plugin's failure as the exception that stops the run: the tenant
/// refused the rule or the credentials, or the plugin raised.
pub(super) fn plugin_raised(error: &ConnectorError) -> Raised {
    match error {
        ConnectorError::Refused {
            message,
            detail: Some(detail),
            ..
        } => Raised::new(format!("PlatformRefused: {message}: {detail}")),
        ConnectorError::Refused { message, .. } => {
            Raised::new(format!("PlatformRefused: {message}"))
        }
        ConnectorError::Authentication { message, .. } => {
            Raised::new(format!("PlatformAuthenticationError: {message}"))
                .stopping(Stops::Tenant)
                .caused_by(TenantCause::of_connector(error))
        }
        ConnectorError::Crashed { message, .. } => Raised::new(format!("PluginError: {message}")),
        other => raised(other),
    }
}
