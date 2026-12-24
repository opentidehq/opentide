//! Elastic Security's sender: the [`Sender`] methods that
//! deploy the rules of `--platform elastic`, and what a tenant's rules share.

use opentide_compile::Json as CJson;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::DeployRequest;
use opentide_schema::platforms::PlatformId;

use super::{Batch, DeployLog, Outgoing, Prep, Raised, RuleResult, Sender, TENANTS_AT_ONCE};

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
            suppression_off: matches!(
                opentide_compile::deploy::setup(&batch.table, "suppression"),
                Some(CJson::Bool(false))
            ),
            warned_rules: Vec::new(),
        };
        self.run_tenant(
            PLATFORM,
            &batch.tenant.name,
            &connection,
            deployer,
            batch.rules.iter().map(|sent| &sent.rule),
            log,
            // Whatever scope the connector gave a failed call, it is the
            // tenant's.
            true,
            &mut |sender, _, log, rule| sender.elastic_prepare(batch, rule, &mut tenant_state, log),
        )
    }

    /// One Elastic rule's request: screened by its status, then compiled. The
    /// rule is reported when it has none.
    fn elastic_prepare(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        tenant_state: &mut ElasticTenant,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        const PLATFORM: &str = PlatformId::Elastic.as_str();
        let tenant = batch.tenant.name.clone();
        let mut result = RuleResult::new(PLATFORM, Some(&tenant), &rule.uuid, &rule.name);
        let Some(raw) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
            result.skip("no Elastic configuration");
            log.finished(result);
            return Ok(Prep::Next);
        };
        let status = opentide_compile::deploy::status(raw).unwrap_or_default();
        let strategy = match self.compile.statuses.strategy(&status) {
            Ok(strategy) => strategy,
            Err(error) => {
                self.rule_error(&mut result, &error.to_string());
                log.finished(result);
                return Ok(Prep::Next);
            }
        };
        if strategy == StatusStrategy::Inert {
            result.skip(&format!("status {status} is inert"));
            log.finished(result);
            return Ok(Prep::Next);
        }
        let request = match self.elastic_request(rule, raw, strategy, tenant_state, batch) {
            Ok(request) => request,
            Err(text) => {
                self.rule_error(&mut result, &text);
                log.finished(result);
                return Ok(Prep::Next);
            }
        };
        // The rule's id is the default branch's address too (deployment 1.20).
        if request.operation == opentide_connectors::connector::Operation::Delete
            && self.derived_delete_kept(PLATFORM, batch, rule, &request.rule_id, log)
        {
            return Ok(Prep::Next);
        }
        // Kibana is addressed by the rule's id: the state keeps none.
        Ok(Prep::Send(Box::new(Outgoing {
            result,
            request,
            stored: None,
            refusal: None,
            absent_on_not_found: false,
            names_rule: false,
            verb: "",
        })))
    }

    /// The request an Elastic rule sends, compiled for its tenant as the dry
    /// run compiles it (`compiler::Elastic`; a deletion compiles nothing),
    /// after its warnings: suppression the tenant's licence omits, techniques
    /// outside the enterprise matrix. `Err` is the reason the rule fails.
    fn elastic_request(
        &mut self,
        rule: &opentide_compile::Rule,
        raw: &CJson,
        strategy: StatusStrategy,
        tenant_state: &mut ElasticTenant,
        batch: &Batch,
    ) -> Result<DeployRequest, String> {
        use opentide_connectors::deploy::{BuildError, elastic_request, elastic_suppression};
        let tenant = batch.tenant.name.as_str();
        if strategy != StatusStrategy::Deletion
            && tenant_state.suppression_off
            && elastic_suppression(raw)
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
        let built = elastic_request(self.compile, rule, &batch.table, strategy).map_err(
            |error| match error {
                BuildError::Compile(error) => {
                    format!("Rule {} ({}): {error}", rule.uuid, rule.name)
                }
                other => other.to_string(),
            },
        )?;
        if built.non_enterprise {
            self.warned = true;
        }
        Ok(built.request)
    }
}

/// What an Elastic tenant's rules share: whether it turns suppression off,
/// and the rules already warned about that.
struct ElasticTenant {
    suppression_off: bool,
    warned_rules: Vec<String>,
}
