//! Elastic Security's sender: the [`Sender`] methods that
//! deploy the rules of `--platform elastic`, and what a tenant's rules share.

use opentide_compile::Json as CJson;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{DeployError, DeployOutcome, DeployRequest, DeployScope};
use opentide_schema::platforms::PlatformId;

use super::{
    Batch, Connection, DeployLog, Raised, RuleResult, Sender, Stops, TENANTS_AT_ONCE, UNCHANGED,
    raised,
};
use crate::json::Json;

impl Sender<'_, '_> {
    /// Elastic: each rule deleted, or checked then created or updated; a
    /// tenant that refuses the key stops its batch.
    pub(super) fn elastic(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        self.tenants(TENANTS_AT_ONCE, batches, log, Self::elastic_tenant)
    }

    /// One tenant's rules of [`elastic`](Self::elastic).
    fn elastic_tenant(&mut self, batch: &Batch, log: &mut DeployLog<'_>) -> Result<(), Raised> {
        const PLATFORM: &str = PlatformId::Elastic.as_str();
        let deployer = self.deployer(PLATFORM)?;
        let Some(connection) = self.open_or_fail(PLATFORM, batch, log, deployer)? else {
            return Ok(());
        };
        let mut tenant_state = ElasticTenant {
            suppression_off: opentide_connectors::deploy::elastic_suppression_off(&batch.table),
            warned_rules: Vec::new(),
        };
        for sent in &batch.rules {
            connection.rule_begins();
            if self.elastic_rule(&connection, batch, &sent.rule, &mut tenant_state, log)? {
                break;
            }
        }
        Ok(())
    }

    /// An Elastic deploy the tenant failed on (unreachable, or a key or
    /// privilege it refuses): the rule fails, an interrupt stops the run, and
    /// otherwise the tenant's other rules are not attempted.
    fn elastic_tenant_failed(
        &mut self,
        connection: &Connection,
        error: DeployError,
        mut result: RuleResult,
        tenant: &str,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        const PLATFORM: &str = PlatformId::Elastic.as_str();
        let before_any = self.before_any_rule(connection, PLATFORM, tenant, log);
        let stopped = match error.connector {
            // The tenant could not be reached.
            Some(connector) => {
                result.fail(&raised(&connector).describe());
                connector.to_string()
            }
            // A key or privilege the tenant refuses.
            None => {
                result.fail(&error.failure.message);
                error.failure.message
            }
        };
        tracing::error!(
            tenant = tenant,
            error = stopped.as_str(),
            critical = true,
            "elastic_tenant_deployment_failed"
        );
        if before_any {
            // The key or the connection failed on the tenant's first
            // request: no rule was sent (#1701).
            self.unused(PLATFORM, tenant, log, &stopped);
            return Ok(());
        }
        log.finished(result);
        // An interrupt stops the run, not the tenant.
        if self.interrupted() {
            return Err(Raised::new("interrupted").stopping(Stops::Run));
        }
        self.stop_tenant(PlatformId::Elastic.as_str(), tenant, log);
        Ok(())
    }

    /// One Elastic rule: screened by its status, compiled, sent, and its
    /// result logged. `true` when the tenant failed and the rest of its rules
    /// are left out.
    fn elastic_rule(
        &mut self,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        tenant_state: &mut ElasticTenant,
        log: &mut DeployLog<'_>,
    ) -> Result<bool, Raised> {
        const PLATFORM: &str = PlatformId::Elastic.as_str();
        use opentide_connectors::elastic::FAILURE_EVENTS;
        let tenant = batch.tenant.name.clone();
        let mut result = RuleResult::new(PLATFORM, Some(&tenant), &rule.uuid, &rule.name);
        let Some(raw) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
            result.skip("no Elastic configuration");
            log.finished(result);
            return Ok(false);
        };
        let status = raw.get("status").map(Json::to_text).unwrap_or_default();
        let strategy = match self.compile.statuses.strategy(&status) {
            Ok(strategy) => strategy,
            Err(error) => {
                self.rule_error(&mut result, &error.to_string());
                log.finished(result);
                return Ok(false);
            }
        };
        if strategy == StatusStrategy::Inert {
            result.skip(&format!("status {status} is inert"));
            log.finished(result);
            return Ok(false);
        }
        let request = match self.elastic_request(rule, raw, strategy, tenant_state, batch) {
            Ok(request) => request,
            Err(text) => {
                self.rule_error(&mut result, &text);
                log.finished(result);
                return Ok(false);
            }
        };
        let context = self.context(connection);
        let engine = self.deployer(PLATFORM)?;
        let deployed = self
            .block(async { Ok(engine.deploy(context, &request).await) })
            .unwrap_or_else(|error| {
                let mut failed = DeployError::from(error);
                failed.scope = DeployScope::Tenant;
                Err(failed)
            });
        match deployed {
            Ok(done) => {
                self.elastic_warnings(rule, &done);
                // An `upsert` reads as what Kibana did: a create, or an
                // update (#1662, E10); a rule Kibana already held as it is,
                // whatever the plan, is unchanged (#1711).
                if done.unchanged() {
                    result.action = Some(UNCHANGED.to_owned());
                } else if log.planned_action(PLATFORM, Some(&tenant), &rule.uuid) == Some("upsert")
                {
                    result.action = elastic_done_action(&done).map(str::to_owned);
                }
                log.finished(result);
            }
            // The rule itself failed: the other rules go on.
            Err(error) if error.scope == DeployScope::Rule => {
                if let Some(done) = &error.partial {
                    self.elastic_warnings(rule, done);
                }
                let failure = &error.failure;
                if FAILURE_EVENTS.contains(&failure.code) {
                    self.elastic_failure(
                        &mut result,
                        rule,
                        failure.code,
                        failure.status,
                        &failure.message,
                    );
                } else {
                    self.rule_error(&mut result, &failure.message);
                }
                log.finished(result);
            }
            Err(error) if error.is_interrupted() => {
                result.fail("interrupted");
                log.finished(result);
                self.failed = true;
                tracing::error!(
                    tenant = tenant.as_str(),
                    error = "interrupted",
                    critical = true,
                    "elastic_tenant_deployment_failed"
                );
                return Err(Raised::new("interrupted").stopping(Stops::Run));
            }
            Err(error) => {
                self.elastic_tenant_failed(connection, error, result, &tenant, log)?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The request an Elastic rule sends ([`opentide_connectors::deploy::elastic_request`]),
    /// after its warning of suppression the tenant's licence omits and with
    /// the one for techniques outside the enterprise matrix. `Err` is the
    /// reason the rule fails.
    fn elastic_request(
        &mut self,
        rule: &opentide_compile::Rule,
        raw: &CJson,
        strategy: StatusStrategy,
        tenant_state: &mut ElasticTenant,
        batch: &Batch,
    ) -> Result<DeployRequest, String> {
        use opentide_connectors::deploy::{
            BuildError, NON_ENTERPRISE_TECHNIQUE, elastic_request, elastic_suppression_omitted,
        };
        let tenant = batch.tenant.name.as_str();
        if elastic_suppression_omitted(raw, strategy, tenant_state.suppression_off)
            && !tenant_state.warned_rules.contains(&rule.uuid)
        {
            self.warned = true;
            tracing::warn!(
                rule = rule.name.as_str(),
                rule_id = rule.uuid.as_str(),
                tenant,
                "suppression_omitted_basic_license"
            );
            tenant_state.warned_rules.push(rule.uuid.clone());
        }
        let built = elastic_request(self.compile, rule, strategy, &batch.table).map_err(
            |error| match error {
                BuildError::Compile(error) => {
                    format!("Rule {} ({}): {error}", rule.uuid, rule.name)
                }
                other => other.to_string(),
            },
        )?;
        if built
            .warnings
            .iter()
            .any(|warning| warning.code == NON_ENTERPRISE_TECHNIQUE)
        {
            self.warned = true;
        }
        Ok(built.request)
    }

    /// The Elasticsearch checks' warnings of an Elastic deploy, failed or not.
    fn elastic_warnings(&mut self, rule: &opentide_compile::Rule, done: &DeployOutcome) {
        for warning in &done.warnings {
            if warning.code != opentide_connectors::elastic::CHECK_WARNING {
                continue;
            }
            self.warned = true;
            tracing::warn!(
                rule_id = rule.uuid.as_str(),
                rule = rule.name.as_str(),
                warning = warning.message.as_str(),
                "elasticsearch_check_warning"
            );
        }
    }

    /// The failure of an Elastic rule, with the fields its event logs.
    fn elastic_failure(
        &mut self,
        result: &mut RuleResult,
        rule: &opentide_compile::Rule,
        event: &str,
        status: Option<u16>,
        error: &str,
    ) {
        let rule_id = rule.uuid.as_str();
        match (event, status) {
            ("elasticsearch_checks_failed", _) => {
                tracing::error!(rule_id, rule = rule.name.as_str(), error, "{}", event);
            }
            ("refusing_to_modify_prebuilt_rule", _) => {
                tracing::error!(rule_id, name = rule.name.as_str(), "{}", event);
            }
            (_, Some(status)) => {
                tracing::error!(rule_id, status_code = status, error, "{}", event);
            }
            (_, None) => tracing::error!(rule_id, error, "{}", event),
        }
        if event == "recreate_elastic_rule_failed" {
            tracing::error!(rule_id, "elastic_rule_deleted_not_recreated");
        }
        let message = match status {
            Some(status) => format!("HTTP {status}: {error}"),
            None => error.to_owned(),
        };
        // The code leads the row's error, as a rule's failure's does
        // (#1909); the prebuilt rule's refusal is its code in words.
        let message = if event == "refusing_to_modify_prebuilt_rule" && status.is_none() {
            event.replace('_', " ")
        } else {
            format!("{event}: {message}")
        };
        self.rule_error(result, &message);
    }
}

/// What an Elastic deploy did to a rule, as a plan's action: `create` for a
/// rule Kibana did not have, `update` for one it replaced or recreated.
fn elastic_done_action(done: &DeployOutcome) -> Option<&'static str> {
    done.events
        .iter()
        .find_map(|event| match event.name.as_str() {
            "elastic_rule_created" => Some("create"),
            "elastic_rule_updated" | "elastic_rule_recreated" => Some("update"),
            _ => None,
        })
}

/// What an Elastic tenant's rules share: whether it turns suppression off,
/// and the rules already warned about that.
struct ElasticTenant {
    suppression_off: bool,
    warned_rules: Vec<String>,
}
