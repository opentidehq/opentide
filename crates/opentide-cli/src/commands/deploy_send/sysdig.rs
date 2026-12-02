//! Sysdig Secure's sender: the [`Sender`] methods that
//! deploy the rules of `--platform sysdig`.

use opentide_connectors::connector::{DeployError, DeployFailure, DeployOutcome, DeployScope};
use opentide_connectors::deploy::{BuildError, sysdig_request};
use opentide_schema::platforms::PlatformId;

use super::{
    Batch, Connection, DeployLog, Planned, Raised, RuleResult, Sender, TENANTS_AT_ONCE, coded_text,
    operation_of,
};
use crate::commands::deploy_state::ExternalId;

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
        for (rule, action) in planned {
            connection.rule_begins();
            if self.sysdig_rule(&connection, batch, rule, &action, log)? {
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
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        const PLATFORM: &str = PlatformId::Sysdig.as_str();
        let tenant = batch.tenant.name.clone();
        let mut result = RuleResult::new(PLATFORM, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = self.strategy_of(rule, PLATFORM);
        // The dry run's compile, so it shows this body and the block's
        // policies ([`opentide_connectors::deploy::sysdig_request`]).
        let built = strategy.clone().and_then(|strategy| {
            sysdig_request(self.compile, rule, &batch.table, action, strategy).map_err(|error| {
                match error {
                    BuildError::Compile(error) => {
                        Raised::new(format!("Rule {} ({}): {error}", rule.uuid, rule.name))
                    }
                    other => Raised::new(other.to_string()),
                }
            })
        });
        let (strategy, built) = match (strategy, built) {
            (Ok(strategy), Ok(built)) => (strategy, built),
            (Err(raised), _) | (_, Err(raised)) => {
                self.close(log, result, Err(raised.clone()))?;
                return Ok(false);
            }
        };
        let recreate_refusal = self.recreate_refusal(&rule.uuid, PLATFORM, &tenant);
        let (_, stored) = operation_of(action, strategy);
        let mut request = built;
        if let Some(refusal) = &recreate_refusal {
            request = request
                .refusing_recreate(DeployFailure::new(refusal.code, refusal.message.clone()));
        }
        let context = self.context(connection);
        let engine = self.deployer(PLATFORM)?;
        let deployed = self
            .block(async { Ok(engine.deploy(context, &request).await) })
            .unwrap_or_else(|error| Err(DeployError::from(error)));
        match deployed {
            Ok(done) => {
                let forget = done.remote_id.is_none();
                self.sysdig_done(&mut result, &rule.uuid, &tenant, &done, stored);
                if forget {
                    self.record_deleted(&mut result, PLATFORM, &tenant);
                }
                log.finished(result);
            }
            Err(error) if error.scope == DeployScope::Rule => {
                if let Some(done) = &error.partial {
                    self.sysdig_done(&mut result, &rule.uuid, &tenant, done, stored);
                }
                match recreate_refusal
                    .as_ref()
                    .filter(|refusal| refusal.code == error.failure.code)
                {
                    Some(refusal) => {
                        self.report_failure(refusal, &rule.uuid, PLATFORM, &tenant);
                        result.fail(&refusal.message);
                    }
                    None => {
                        tracing::error!(
                            uuid = rule.uuid.as_str(),
                            tenant = tenant.as_str(),
                            status_code = error.failure.status,
                            error = error.failure.message.as_str(),
                            "sysdig_request_failed"
                        );
                        self.rule_error(&mut result, &coded_text(&error.failure));
                    }
                }
                log.finished(result);
            }
            Err(error) => {
                self.tenant_deploy_failed(
                    connection,
                    PlatformId::Sysdig.as_str(),
                    "sysdig_tenant_deployment_failed",
                    &tenant,
                    error,
                    result,
                    log,
                )?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What a Sysdig deploy did, failed or not: its warnings, then the id
    /// of a rule it created (its `sysdig_rule_created` event), recorded
    /// when it is not the `stored` one.
    fn sysdig_done(
        &mut self,
        result: &mut RuleResult,
        uuid: &str,
        tenant: &str,
        done: &DeployOutcome,
        stored: Option<&str>,
    ) {
        const PLATFORM: &str = PlatformId::Sysdig.as_str();
        for warning in &done.warnings {
            self.warned = true;
            tracing::warn!(
                uuid,
                tenant,
                detail = warning.message.as_str(),
                "{}",
                warning.code
            );
        }
        for event in &done.events {
            tracing::info!(
                uuid,
                rule_id = event
                    .fields
                    .iter()
                    .find(|(key, _)| key == "rule_id")
                    .map_or("", |(_, id)| id.as_str()),
                "{}",
                event.name
            );
        }
        if let Some(id) = done.remote_id.as_deref().filter(|id| Some(*id) != stored) {
            let external = id
                .parse::<i64>()
                .map_or_else(|_| ExternalId::Text(id.to_owned()), ExternalId::Int);
            self.record_created(result, PLATFORM, tenant, &external);
        }
    }
}
