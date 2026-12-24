//! Google Security Operations' sender: the [`Sender`]
//! methods that deploy the rules of `--platform google_secops`.

use super::verdict::RowStatus;
use opentide_connectors::connector::{DeployError, DeployFailure, Deployer};
use opentide_connectors::deploy::BuildError;
use opentide_connectors::google_secops::auth::{CREDENTIALS_MISSING, TENANT_UNAUTHORIZED};
use opentide_connectors::tenant_codes;
use opentide_schema::platforms::PlatformId;

use super::{
    Batch, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender, TENANTS_AT_ONCE,
    TenantCause, operation_of,
};

impl Sender<'_, '_> {
    /// Google Security Operations: each rule verified, created, updated,
    /// disabled, archived or deleted by the id deployment state records.
    /// Credentials that cannot be loaded, refused
    /// credentials or an instance that cannot be reached stop the tenant.
    pub(super) fn google_secops(
        &mut self,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        // The registry's deployer: it holds the run's environment (its
        // Application Default Credentials) and each tenant's authorizer.
        let deployer = self.deployer(PlatformId::GoogleSecops.as_str())?;
        self.tenants(TENANTS_AT_ONCE, batches, log, |sender, batch, log| {
            sender.google_secops_tenant(deployer, batch, log)
        })
    }

    /// One tenant's rules of [`google_secops`](Self::google_secops).
    fn google_secops_tenant(
        &mut self,
        deployer: &dyn Deployer,
        batch: &Batch,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let platform = PlatformId::GoogleSecops.as_str();
        let tenant = batch.tenant.name.clone();
        let planned = self.screen(platform, batch, log);
        if planned.is_empty() {
            return Ok(());
        }
        let Some(connection) = self.connect_or_fail(platform, batch, log)? else {
            return Ok(());
        };
        // The instance and credentials, then the sign-in, once: the
        // rules reuse the token (#1701).
        let opened = self
            .block(async { Ok(deployer.open(self.context(&connection)).await) })
            .map_err(DeployError::from)
            .and_then(|opened| opened);
        match opened {
            Ok(()) => connection.mark_opened(),
            Err(error) => {
                // Unset or unreadable credentials: no rule on the tenant can deploy.
                let code = [CREDENTIALS_MISSING, TENANT_UNAUTHORIZED]
                    .into_iter()
                    .find(|code| *code == error.failure.code);
                let cause = TenantCause::of(&error);
                let text = error.into_connector().text();
                self.google_secops_tenant_failed(&tenant, code, &text);
                self.unusable(platform, Some(&tenant), &text, cause);
                log.unreached_on(
                    platform,
                    &tenant,
                    RowStatus::NotAttempted,
                    &format!("not attempted: tenant {tenant} failed"),
                );
                return Ok(());
            }
        }
        self.run_tenant(
            platform,
            &tenant,
            &connection,
            deployer,
            planned,
            log,
            false,
            &mut |sender, _, log, (rule, action)| {
                sender.google_secops_prepare(batch, rule, action, log)
            },
        )
    }

    /// One Google SecOps rule's request: the payload compiled. The rule is
    /// reported when it has none.
    fn google_secops_prepare(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        action: &Planned,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        let platform = PlatformId::GoogleSecops.as_str();
        let tenant = batch.tenant.name.clone();
        let mut result = RuleResult::new(platform, Some(&tenant), &rule.uuid, &rule.name);
        let strategy = match self.strategy_of(rule, platform) {
            Ok(strategy) => strategy,
            Err(raised) => {
                self.close(log, result, Err(raised))?;
                return Ok(Prep::Next);
            }
        };
        // The plan's payload: the text, and the run state, run
        // frequency and sections the deploy reads beside it. The dry run's
        // compile ([`Compiler`]), so it shows this payload.
        let request = match opentide_connectors::deploy::google_secops_request(
            self.compile,
            rule,
            &tenant,
            action,
            strategy,
        ) {
            Ok(request) => request,
            Err(error) => {
                let reason = match &error {
                    BuildError::Compile(error) => {
                        tracing::error!(
                            uuid = rule.uuid.as_str(),
                            tenant = tenant.as_str(),
                            name = rule.name.as_str(),
                            error = error.reason.as_str(),
                            "compile_failed"
                        );
                        error.reason.clone()
                    }
                    other => other.to_string(),
                };
                self.rule_error(&mut result, &format!("compile_failed: {reason}"));
                log.finished(result);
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
            names_rule: true,
            verb: "",
        })))
    }

    /// A Google SecOps tenant no rule can deploy to: its
    /// *code* ([`CREDENTIALS_MISSING`], [`TENANT_UNAUTHORIZED`]) when the
    /// error names one, else `google_secops_tenant_unreachable`.
    fn google_secops_tenant_failed(&mut self, tenant: &str, code: Option<&str>, text: &str) {
        let code = code.unwrap_or(tenant_codes::GOOGLE_SECOPS.unreachable);
        tracing::error!(
            code,
            tenant,
            error = text,
            critical = true,
            "google_secops_tenant_deployment_failed"
        );
        self.failed = true;
    }
}
