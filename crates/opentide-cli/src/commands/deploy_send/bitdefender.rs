//! Bitdefender GravityZone's sender: the [`Sender`]
//! methods that deploy the rules of `--platform bitdefender`.

use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{DeployFailure, DeployRequest};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::OsFs;

use super::{
    Batch, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
    operation_of,
};
use crate::commands::deploy_state::{self, StateError};

impl Sender<'_, '_> {
    /// Bitdefender GravityZone: each rule planned from deployment state,
    /// compiled for the tenant (its targets resolved), then created (its id
    /// recorded), updated or disabled with the whole payload, or deleted
    /// (its id forgotten).
    pub(super) fn bitdefender(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        self.tenants(TENANTS_AT_ONCE, batches, log, Self::bitdefender_tenant)
    }

    /// One tenant's rules of [`bitdefender`](Self::bitdefender).
    fn bitdefender_tenant(&mut self, batch: &Batch, log: &mut DeployLog<'_>) -> Result<(), Raised> {
        const PLATFORM: &str = PlatformId::Bitdefender.as_str();
        let planned = self.screen(PLATFORM, batch, log);
        let planned = self.bitdefender_yara_limit(batch, planned, log);
        if planned.is_empty() {
            return Ok(());
        }
        let deployer = self.deployer(PLATFORM)?;
        let Some(connection) = self.open_or_fail(PLATFORM, batch, log, deployer)? else {
            return Ok(());
        };
        // A value that is not a boolean fails each rule `compile_rule` compiles,
        // naming the key; a deletion compiles nothing and sends no actions.
        let automatic =
            opentide_compile::bitdefender::automatic_actions_on(&batch.table).unwrap_or(true);
        self.run_tenant(
            PLATFORM,
            &batch.tenant.name,
            &connection,
            deployer,
            planned,
            log,
            false,
            &mut |sender, _, log, (rule, action)| {
                sender.bitdefender_prepare(batch, rule, action, automatic, log)
            },
        )
    }

    /// The request a Bitdefender rule sends: a delete names the recorded id
    /// alone; anything else sends the compiled rule's `params`, the body the
    /// dry run shows ([`Compiler`]), and says when the tenant runs no
    /// automatic actions while the rule has some.
    fn bitdefender_request(
        &self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        strategy: StatusStrategy,
        automatic: bool,
    ) -> Result<DeployRequest, opentide_compile::rule::CompileError> {
        opentide_connectors::deploy::bitdefender_request(
            self.compile,
            rule,
            &batch.table,
            action,
            strategy,
            automatic,
        )
    }

    /// One Bitdefender rule's request: compiled for the tenant. The rule is
    /// reported when it has none.
    fn bitdefender_prepare(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        automatic: bool,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        const PLATFORM: &str = PlatformId::Bitdefender.as_str();
        let tenant = batch.tenant.name.clone();
        let mut result = RuleResult::new(PLATFORM, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = match self.strategy_of(rule, PLATFORM) {
            Ok(strategy) => strategy,
            Err(raised) => {
                self.close(log, result, Err(raised.clone()))?;
                return Ok(Prep::Next);
            }
        };
        let (_, stored) = operation_of(action, strategy);
        let request = match self.bitdefender_request(batch, rule, action, strategy, automatic) {
            Ok(request) => request,
            Err(error) => {
                let message = format!("{}: {}", error.code, error.reason);
                tracing::error!(
                    code = error.code.as_str(),
                    uuid = rule.uuid.as_str(),
                    tenant = tenant.as_str(),
                    name = rule.name.as_str(),
                    error = message.as_str(),
                    "{}",
                    error.code
                );
                self.rule_error(&mut result, &message);
                log.finished(result);
                return Ok(Prep::Next);
            }
        };
        let refusal = self.recreate_refusal(&rule.uuid, PLATFORM, &tenant);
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

    /// GravityZone's cap on YARA rules per company: when the YARA rules
    /// deployment state records on the tenant plus those the run creates pass
    /// the limit, each YARA create is refused before anything is sent.
    /// An adoption by marker that creates or updates counts as a create: it
    /// adopts a rule deployment state does not record, or creates one, so
    /// either way the tenant holds one YARA rule more than `recorded` says.
    /// One that deletes or disables never creates, so it is not counted.
    /// Updates and deletes go on; a deletion makes no room in the same run,
    /// since the rules are sent in plan order. A recorded rule is counted by
    /// the kind its workspace block has now; one the workspace no longer
    /// holds, or whose block does not read, is not counted.
    fn bitdefender_yara_limit<'b>(
        &mut self,
        batch: &Batch,
        planned: Vec<(&'b opentide_compile::Rule, Planned)>,
        log: &mut DeployLog<'_>,
    ) -> Vec<(&'b opentide_compile::Rule, Planned)> {
        use opentide_compile::bitdefender::{
            PLATFORM, YARA_RULE_LIMIT_CODE, is_yara, yara_rule_limit,
        };
        let tenant = batch.tenant.name.as_str();
        let may_create = |rule: &opentide_compile::Rule, action: &Planned| match action {
            Planned::Create => is_yara(rule),
            Planned::Adopt => {
                is_yara(rule)
                    && self.strategy_of(rule, PLATFORM).is_ok_and(|strategy| {
                        !matches!(
                            strategy,
                            StatusStrategy::Deletion | StatusStrategy::Disablement
                        )
                    })
            }
            Planned::Update(_) | Planned::Delete(_) => false,
        };
        let created = planned
            .iter()
            .filter(|(rule, action)| may_create(rule, action))
            .count();
        if created == 0 {
            return planned;
        }
        let root = self.workspace.root().to_path_buf();
        let recorded = deploy_state::recorded(&OsFs, &root, PLATFORM, tenant)
            .iter()
            .filter(|uuid| {
                crate::commands::validate_live::rule_of(self.workspace, uuid)
                    .is_some_and(|rule| is_yara(&rule))
            })
            .count();
        let Some(message) = yara_rule_limit(tenant, recorded, created) else {
            return planned;
        };
        let error = StateError {
            code: YARA_RULE_LIMIT_CODE,
            message,
        };
        let refused: Vec<bool> = planned
            .iter()
            .map(|(rule, action)| may_create(rule, action))
            .collect();
        planned
            .into_iter()
            .zip(refused)
            .filter_map(|((rule, action), refused)| {
                if !refused {
                    return Some((rule, action));
                }
                self.report_failure(&error, &rule.uuid, PLATFORM, tenant);
                log.refused(PLATFORM, tenant, &rule.uuid, &rule.name, &error.message);
                None
            })
            .collect()
    }
}
