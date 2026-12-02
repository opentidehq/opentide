//! The platform plugins' sender: the [`Sender`] methods that deploy a
//! plugin platform's rules through its `Deployer`, the body a plugin is
//! sent and how its failures read.

use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{DeployError, DeployOutcome, Deployer, Operation};
use opentide_connectors::deploy::outcome::{IdKind, Keeps, Plan, settle};

use super::{
    At, Batch, Connection, DeployLog, Planned, Raised, RuleResult, Sender, Stops, action_verb,
    raised,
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
        for (rule, action) in planned {
            let tenant = batch.tenant.name.as_str();
            let result = RuleResult::new(platform, Some(tenant), &rule.uuid, &rule.name);
            connection.rule_begins();
            let attempt = self.plugin_send(deployer, platform, &connection, rule, &action);
            let (ended, stored) = match attempt {
                Ok(sent) => sent,
                Err(raised) => {
                    let outcome = Err(raised);
                    if self.raised_before_any_rule(&connection, platform, tenant, log, &outcome) {
                        break;
                    }
                    if let Err(raised) = self.close(log, result, outcome) {
                        self.tenant_failed(platform, tenant, log, raised, true)?;
                        break;
                    }
                    continue;
                }
            };
            // A plugin's id is text, and a create must give one.
            let plan = Plan {
                stored,
                keeps: Keeps {
                    id: IdKind::Text,
                    gone_without_id: false,
                },
                refusal: None,
                absent_on_not_found: false,
            };
            let at = At {
                platform,
                verb: action_verb(&action),
                rule,
                tenant,
                connection: &connection,
                refusal: None,
                names_rule: false,
            };
            if self.finish_rule(&at, result, settle(ended, &plan), log)? {
                break;
            }
        }
        Ok(())
    }

    /// One rule on a plugin's tenant: the request the plugin receives (its
    /// `body` the rule, its block for the platform, and the stored id), sent;
    /// how the deploy ended, and the id the state held.
    fn plugin_send<'p>(
        &mut self,
        deployer: &dyn Deployer,
        platform: &str,
        connection: &Connection,
        rule: &opentide_compile::Rule,
        action: &'p Planned,
    ) -> Result<(Result<DeployOutcome, DeployError>, Option<&'p str>), Raised> {
        let disables = self.strategy_of(rule, platform)? == StatusStrategy::Disablement;
        let (operation, stored) = match action {
            Planned::Create => (Operation::Create, None),
            Planned::Update(id) if disables => (Operation::Disable, Some(id.as_str())),
            Planned::Update(id) => (Operation::Update, Some(id.as_str())),
            Planned::Delete(id) => (Operation::Delete, Some(id.as_str())),
        };
        let request =
            opentide_connectors::deploy::plugin_request(rule, platform, operation, stored);
        let context = self.context(connection);
        // The plugin sends from Python, outside the tenant's client: what it
        // sent and what the tenant took cannot be counted, so from its first
        // call the tenant may have taken a rule.
        connection.sends_elsewhere();
        let ended = self
            .block(async { Ok(deployer.deploy(context, &request).await) })
            .unwrap_or_else(|error| Err(DeployError::from(error)))
            // State follows the operation asked for: a plugin sets the one it
            // answers with, and may set another.
            .map(|mut done| {
                done.operation = operation;
                done
            });
        Ok((ended, stored))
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
            Raised::new(format!("PlatformAuthenticationError: {message}")).stopping(Stops::Tenant)
        }
        ConnectorError::Crashed { message, .. } => Raised::new(format!("PluginError: {message}")),
        other => raised(other),
    }
}
