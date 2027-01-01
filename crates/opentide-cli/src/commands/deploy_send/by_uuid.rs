//! The by-uuid senders (Sentinel, Microsoft Defender, Splunk, Carbon Black
//! Cloud, HarfangLab): the [`Sender`] methods that send a tenant's rules
//! addressed by their UUID, and the requests each platform's rule sends.

use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{
    DeployError, DeployFailure, DeployOutcome, DeployRequest, Deployer, TenantContext, TenantState,
};
use opentide_connectors::deploy::{self, BuildError, operation_of};
use opentide_schema::platforms::PlatformId;

use super::{
    Batch, Connection, DeployLog, Outgoing, Planned, Prep, Raised, RuleResult, Sender,
    TENANTS_AT_ONCE, WARNING_CODES, unset_variable,
};

impl Sender<'_, '_> {
    /// Sentinel, Splunk, Carbon Black Cloud and HarfangLab: the rule's UUID
    /// (or name) addresses it, nothing is kept in deployment state. A
    /// HarfangLab YARA file is the exception ([`yara_send`](Self::yara_send)):
    /// the tenant gives it its id, which state holds.
    pub(super) fn by_uuid(
        &mut self,
        platform: &str,
        batches: &[Batch],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        // Refused before a tenant opens: no other platform's rules go by uuid.
        by_uuid_platform(platform)?;
        self.tenants(TENANTS_AT_ONCE, batches, log, |sender, batch, log| {
            sender.by_uuid_tenant(platform, batch, log)
        })?;
        // The Splunk tenants only search macros reach (splunk-macros-1.0).
        if PlatformId::parse(platform) == Some(PlatformId::Splunk) {
            let macros_only = self.macro_only_batches(batches);
            self.tenants(TENANTS_AT_ONCE, &macros_only, log, |sender, batch, log| {
                sender.by_uuid_tenant(platform, batch, log)
            })?;
        }
        Ok(())
    }

    /// One tenant's rules of [`by_uuid`](Self::by_uuid).
    fn by_uuid_tenant(
        &mut self,
        platform: &str,
        batch: &Batch,
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        let cx = self.cx;
        let tenant = batch.tenant.name.clone();
        // The registry's engine opens the tenant and deploys its rules.
        let deployer = match cx
            .registry
            .get(platform)
            .and_then(opentide_connectors::Platform::deployer)
        {
            Some(deployer) => deployer,
            None => &NoOpen,
        };
        let Some((connection, state)) = self.begin_or_fail(platform, batch, log, deployer)? else {
            return Ok(());
        };
        // A Splunk tenant's search macros, callees first, before its saved
        // searches (splunk-macros-1.0, "Ordering").
        if PlatformId::parse(platform) == Some(PlatformId::Splunk)
            && self.macros.of(&tenant).any(|item| item.kept.is_none())
            && self.splunk_macros_apply(batch, &connection, log)?
        {
            return Ok(());
        }
        if batch.rules.is_empty() {
            return Ok(());
        }
        // Two HarfangLab rules of one YARA name on this tenant refuse
        // together (#3267): one pass over the tenant's rules.
        let clashes = if platform == opentide_compile::harfanglab::PLATFORM {
            opentide_compile::harfanglab::yara_name_clashes(
                self.compile,
                batch.rules.iter().map(|sent| &sent.rule),
            )
        } else {
            std::collections::HashMap::new()
        };
        self.run_tenant(
            platform,
            &tenant,
            &connection,
            deployer,
            batch.rules.iter().map(|sent| &sent.rule),
            log,
            false,
            &mut |sender, connection, log, rule| {
                sender.by_uuid_prepare(platform, connection, batch, rule, &clashes, &state, log)
            },
        )
    }

    /// One by-uuid rule's request, and the rule reported when it has none
    /// (skipped, compiles to nothing, or does not build).
    #[expect(
        clippy::too_many_arguments,
        reason = "one rule's request: its tenant's connection, batch and run state, and the pass over its YARA names"
    )]
    fn by_uuid_prepare(
        &mut self,
        platform: &str,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        clashes: &std::collections::HashMap<String, opentide_compile::CompileError>,
        state: &TenantState,
        log: &mut DeployLog<'_>,
    ) -> Result<Prep, Raised> {
        let tenant = batch.tenant.name.clone();
        // A HarfangLab tenant takes both kinds: each rule goes to the
        // endpoint of its own block's kind.
        if PlatformId::parse(platform) == Some(PlatformId::Harfanglab) {
            if rule.block(platform).is_none() {
                tracing::warn!(
                    detail = rule.name.as_str(),
                    "skipping_rule_no_harfanglab_config"
                );
                log.skipped(
                    platform,
                    &tenant,
                    &rule.uuid,
                    &rule.name,
                    "no HarfangLab configuration",
                );
                return Ok(Prep::Next);
            }
            if opentide_compile::harfanglab::Kind::of(rule).is_none() {
                log.skipped(
                    platform,
                    &tenant,
                    &rule.uuid,
                    &rule.name,
                    "neither a sigma nor a yara rule",
                );
                return Ok(Prep::Next);
            }
        }
        if self.carbon_black_shared(platform, &tenant, rule, log) {
            return Ok(Prep::Next);
        }
        let result = RuleResult::new(platform, Some(&tenant), &rule.uuid, &rule.name);
        // A saved search that calls a macro that failed on this tenant is
        // not sent (splunk-macros-1.0, "Ordering").
        if PlatformId::parse(platform) == Some(PlatformId::Splunk) {
            let deletion = self
                .strategy_of(rule, platform)
                .is_ok_and(|strategy| strategy == StatusStrategy::Deletion);
            if let Some(held) = self.held_by_macro(&tenant, rule, deletion) {
                self.close(log, result, Err(held))?;
                return Ok(Prep::Next);
            }
        }
        let built = match clashes.get(&rule.uuid) {
            Some(error) => Err(build_failed(rule, BuildError::Compile(error.clone()))),
            None => self.by_uuid_request(platform, connection, batch, rule),
        };
        match built {
            Ok(Some((request, id, _)))
                if id == PlatformId::Harfanglab
                    && !opentide_compile::plan::keeps_no_id(platform, rule.block(platform)) =>
            {
                Ok(self.yara_send(batch, rule, result, request.with_state(state.clone()), log))
            }
            // A derived address the default branch may deploy (deployment
            // 1.20): a run that cannot persist state does not delete it.
            // Decided by what is sent, not by the strategy: Carbon Black
            // Cloud has no disabled state, so its disable is a delete too.
            Ok(Some((request, _, _)))
                if request.operation == opentide_connectors::connector::Operation::Delete
                    && self.derived_delete_kept(platform, batch, rule, &request.rule_id, log) =>
            {
                Ok(Prep::Next)
            }
            // Nothing is kept in deployment state; a deletion Defender answers
            // `404` to is not "already gone": a rule opentide 1.0.0 deployed
            // under the bare uuid may still run there (#1886).
            // A Splunk rename's cleanup in a run that cannot persist state
            // (deployment 1.21, #4587): what it may delete, or nothing sent.
            Ok(Some((request, PlatformId::Splunk, deletion))) => {
                Ok(self.splunk_send(batch, rule, result, request, deletion, log))
            }
            Ok(Some((request, id, deletion))) => Ok(Prep::Send(Box::new(Outgoing {
                result,
                // A HarfangLab Sigma write reads the run's YARA listing, which it never makes
                // (harfanglab-1.0 1.23, #4369).
                // A Carbon Black Cloud rename in a run that cannot persist state leaves
                // the report under the old title, production's.
                request: match id {
                    PlatformId::Harfanglab => request.with_state(state.clone()),
                    PlatformId::CarbonBlackCloud => self.carbon_black_keeping(batch, rule, request),
                    _ => request,
                },
                stored: None,
                refusal: None,
                absent_on_not_found: id == PlatformId::MicrosoftDefender && deletion,
                names_rule: false,
                verb: "",
            }))),
            // A Carbon Black Cloud block with no query compiles to no report
            // ([`Self::by_uuid_request`]), so nothing is sent.
            Ok(None) => {
                log.skipped(
                    platform,
                    &tenant,
                    &rule.uuid,
                    &rule.name,
                    "no carbon_black_cloud query",
                );
                Ok(Prep::Next)
            }
            Err(raised) => {
                let outcome = Err(raised);
                if self.raised_before_any_rule(connection, platform, &tenant, log, &outcome) {
                    return Ok(Prep::Stop);
                }
                if let Err(raised) = self.close(log, result, outcome) {
                    self.tenant_failed(platform, &tenant, log, raised, true)?;
                    return Ok(Prep::Stop);
                }
                Ok(Prep::Next)
            }
        }
    }

    /// Whether *rule* is refused on *tenant* of *platform* because its
    /// block resolves to one watchlist on two tenants of one organization,
    /// *tenant* one of them (`carbon_black_tenant_watchlist_shared`,
    /// platform-carbon-black-cloud 1.10): the two would write one report, so
    /// the rule is refused on both, before any write.
    fn carbon_black_shared(
        &mut self,
        platform: &str,
        tenant: &str,
        rule: &opentide_compile::Rule,
        log: &mut DeployLog<'_>,
    ) -> bool {
        use opentide_schema::objects::platform::carbon_black::{
            TENANT_WATCHLIST_SHARED, shared_watchlist_message,
        };
        if PlatformId::parse(platform) != Some(PlatformId::CarbonBlackCloud) {
            return false;
        }
        let tables = opentide_compile::plan::tenants(
            self.compile.config,
            &opentide_schema::platforms::PlatformKey::new(platform),
        );
        let Some(shared) = super::carbon_black::shared(
            self.workspace,
            tables,
            &self.environment,
            &rule.uuid,
            tenant,
        ) else {
            return false;
        };
        let (message, _) = shared_watchlist_message(&shared);
        self.failed = true;
        tracing::error!(
            detail = message.as_str(),
            code = TENANT_WATCHLIST_SHARED,
            uuid = rule.uuid.as_str(),
            platform,
            tenant,
            "{TENANT_WATCHLIST_SHARED}"
        );
        log.refused(
            platform,
            tenant,
            &rule.uuid,
            &rule.name,
            &format!("{TENANT_WATCHLIST_SHARED}: {message}"),
        );
        true
    }

    /// A HarfangLab YARA file's request (harfanglab-1.0 1.18, "YARA
    /// files"): addressed by the id state records, else a lookup by marker.
    /// The rule is reported when deployment state refuses it.
    fn yara_send(
        &mut self,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        result: RuleResult,
        built: DeployRequest,
        log: &mut DeployLog<'_>,
    ) -> Prep {
        const PLATFORM: &str = PlatformId::Harfanglab.as_str();
        let tenant = batch.tenant.name.clone();
        let release_tenant = opentide_compile::plan::Tenant::from_config(&batch.table)
            .strategies
            .contains(&StatusStrategy::Release);
        // The strategy was read to build the request.
        let strategy = self
            .strategy_of(rule, PLATFORM)
            .unwrap_or(StatusStrategy::Release);
        let action =
            match self.plan_external_id(&rule.uuid, PLATFORM, &tenant, release_tenant, strategy) {
                Ok(action) => action,
                Err(error) => {
                    self.report_failure(&error, &rule.uuid, PLATFORM, &tenant);
                    let row = (
                        PLATFORM,
                        tenant.as_str(),
                        rule.uuid.as_str(),
                        rule.name.as_str(),
                    );
                    if WARNING_CODES.contains(&error.code) {
                        log.skipped(row.0, row.1, row.2, row.3, &error.message);
                    } else {
                        log.refused(row.0, row.1, row.2, row.3, &error.message);
                    }
                    return Prep::Next;
                }
            };
        let (operation, stored) = operation_of(&action, strategy);
        let mut request = built;
        request.operation = operation;
        if let Some(id) = stored {
            id.clone_into(&mut request.rule_id);
        }
        if action == Planned::Adopt {
            request = request.adopting();
        }
        // deployment 1.20: a gone binding is no binding, and an unbound rule
        // is not looked up to be deleted, in a run that cannot persist state
        // on a tenant that accepts RELEASE.
        if request.operation == opentide_connectors::connector::Operation::Delete
            && self.with_planning(|planning| {
                planning.leaves_production(PLATFORM, &tenant, release_tenant)
            })
        {
            request = request.without_gone_lookup();
        }
        let refusal = self.recreate_refusal(&rule.uuid, PLATFORM, &tenant);
        if let Some(refusal) = &refusal {
            request = request
                .refusing_recreate(DeployFailure::new(refusal.code, refusal.message.clone()));
        }
        Prep::Send(Box::new(Outgoing {
            result,
            request,
            stored: stored.map(str::to_owned),
            refusal,
            absent_on_not_found: false,
            names_rule: false,
            verb: "",
        }))
    }

    /// The request a Sentinel rule sends: the compiled analytic rule, or its
    /// deletion (announced).
    fn sentinel_request(
        &mut self,
        platform: &str,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        deletion: bool,
    ) -> Result<DeployRequest, Raised> {
        // The engine is found before the rule compiles, as before.
        self.deployer(platform)?;
        if deletion {
            tracing::warn!(
                arg0 = rule.name.as_str(),
                "the_rule_will_be_removed_from_the_sentinel_workspace"
            );
        }
        let built = deploy::sentinel_request(self.compile, rule, &batch.tenant.name, deletion)
            .map_err(|error| build_failed(rule, error))?;
        // Once per rule, not once per tenant: the body, and so the warning,
        // is the same on each.
        self.log_warnings_once(rule.uuid.clone(), &built.warnings);
        Ok(built.request)
    }

    /// The request a Microsoft Defender rule sends (microsoft-defender-1.0,
    /// Deploy): addressed by its Defender rule id, `opentide-` and its
    /// lowercase canonical uuid (#1886), with the compiled update body; a
    /// DELETION carries none. The objective's techniques
    /// left out of the alert's tactics are warned about once per rule.
    fn microsoft_defender_request(
        &mut self,
        platform: &str,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        strategy: StatusStrategy,
    ) -> Result<DeployRequest, Raised> {
        self.deployer(platform)?;
        let built =
            deploy::microsoft_defender_request(self.compile, rule, &batch.tenant.name, strategy)
                .map_err(|error| build_failed(rule, error))?;
        self.log_warnings_once(format!("{platform}:{}", rule.uuid), &built.warnings);
        Ok(built.request)
    }

    /// The request a Splunk rule sends: its saved search's settings under its
    /// name (` - Rule` for a correlation search), or its deletion.
    fn splunk_request(
        &self,
        platform: &str,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        deletion: bool,
    ) -> Result<DeployRequest, Raised> {
        deploy::splunk_request(
            self.compile,
            rule,
            platform,
            &batch.table,
            self.cx.now,
            deletion,
        )
        .map(|built| built.request)
        .map_err(|error| build_failed(rule, error))
    }

    /// The request a Carbon Black Cloud rule sends: its report, retired when
    /// it is not deployed; `None` when the rule compiles to no report.
    fn carbon_black_request(
        &self,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
    ) -> Result<Option<DeployRequest>, Raised> {
        deploy::carbon_black_request(
            self.compile,
            rule,
            &batch.table,
            &connection.tenant,
            self.cx.now,
        )
        .map(|built| built.map(|built| built.request))
        .map_err(|error| build_failed(rule, error))
    }

    /// The request a HarfangLab rule sends: its own kind and the rule
    /// compiled for it (`compiler::Harfanglab`); a delete names the kind.
    fn harfanglab_request(
        &self,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
        deletion: bool,
    ) -> Result<DeployRequest, Raised> {
        deploy::harfanglab_request(
            self.compile,
            rule,
            &batch.table,
            &connection.tenant,
            deletion,
        )
        .map(|built| built.request)
        .map_err(|error| build_failed(rule, error))
    }

    /// The warnings a request raised, logged and raised once per *key*.
    fn log_warnings_once(&mut self, key: String, warnings: &[deploy::BuildWarning]) {
        if !warnings.is_empty() && self.warn_once(key) {
            self.warned = true;
            for warning in warnings {
                tracing::warn!(detail = warning.message.as_str(), "{}", warning.code);
            }
        }
    }

    /// A by-uuid rule's request, built: the platform and whether the rule is
    /// deleted. `None` when the rule compiles to nothing to send (Carbon
    /// Black Cloud).
    fn by_uuid_request(
        &mut self,
        platform: &str,
        connection: &Connection,
        batch: &Batch,
        rule: &opentide_compile::Rule,
    ) -> Result<Option<Built>, Raised> {
        let strategy = self.strategy_of(rule, platform)?;
        let deletion = strategy == StatusStrategy::Deletion;
        let id = by_uuid_platform(platform)?;
        let request = match id {
            PlatformId::Sentinel => self.sentinel_request(platform, batch, rule, deletion)?,
            PlatformId::MicrosoftDefender => {
                self.microsoft_defender_request(platform, batch, rule, strategy)?
            }
            PlatformId::Splunk => self.splunk_request(platform, batch, rule, deletion)?,
            PlatformId::CarbonBlackCloud => {
                match self.carbon_black_request(connection, batch, rule)? {
                    Some(request) => request,
                    None => return Ok(None),
                }
            }
            PlatformId::Harfanglab => self.harfanglab_request(connection, batch, rule, deletion)?,
            // `by_uuid_platform` returns only the five above.
            _ => return Err(not_by_uuid(platform)),
        };
        // The engine is found once the request is built, as before.
        self.deployer(platform)?;
        Ok(Some((request, id, deletion)))
    }
}

/// A request that could not be built, as the failure of the rule.
fn build_failed(rule: &opentide_compile::Rule, error: BuildError) -> Raised {
    match error {
        BuildError::Compile(error) => {
            Raised::new(format!("Rule {} ({}): {error}", rule.uuid, rule.name))
        }
        BuildError::Unset(error) => unset_variable(&error),
        other => Raised::new(other.to_string()),
    }
}

/// The platform whose rules [`Sender::by_uuid`] sends: one of the five that
/// go by uuid. An unknown platform, or one with a sender of its own, is
/// refused: nothing may fall through to the last of them (#1948). Matched
/// over every [`PlatformId`], so a platform added to the schema must be
/// placed here.
fn by_uuid_platform(platform: &str) -> Result<PlatformId, Raised> {
    match PlatformId::parse(platform) {
        Some(
            id @ (PlatformId::Sentinel
            | PlatformId::MicrosoftDefender
            | PlatformId::Splunk
            | PlatformId::CarbonBlackCloud
            | PlatformId::Harfanglab),
        ) => Ok(id),
        Some(
            PlatformId::SentinelOne
            | PlatformId::Crowdstrike
            | PlatformId::Elastic
            | PlatformId::Sysdig
            | PlatformId::Bitdefender
            | PlatformId::Graylog
            | PlatformId::Exabeam
            | PlatformId::GoogleSecops
            | PlatformId::Datadog,
        ) => Err(not_by_uuid(platform)),
        None => Err(super::unknown_platform(platform)),
    }
}

/// The refusal of a platform whose rules do not go by uuid.
fn not_by_uuid(platform: &str) -> Raised {
    Raised::new(format!(
        "Cannot deploy to {platform} by uuid: it has a sender of its own"
    ))
}

/// A platform with no engine opens nothing: its first rule says so
/// (`Sender::deployer`).
struct NoOpen;

impl Deployer for NoOpen {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a DeployRequest,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        Box::pin(async {
            Err(DeployError::rule(DeployFailure::new(
                "deployer_missing",
                "no deployment engine",
            )))
        })
    }
}

/// A by-uuid rule's request, the platform and whether the rule is deleted.
type Built = (DeployRequest, PlatformId, bool);

#[cfg(test)]
mod tests {
    use super::*;

    /// Exactly the five by-uuid platforms are taken; each other built-in
    /// platform is refused as having a sender of its own.
    #[test]
    fn by_uuid_takes_its_five_platforms_and_no_other_built_in() {
        let taken: Vec<&str> = PlatformId::ALL
            .into_iter()
            .filter(|id| by_uuid_platform(id.as_str()).is_ok())
            .map(PlatformId::as_str)
            .collect();
        assert_eq!(
            taken,
            [
                "sentinel",
                "microsoft_defender",
                "splunk",
                "harfanglab",
                "carbon_black_cloud"
            ]
        );
        for id in PlatformId::ALL {
            if let Err(refused) = by_uuid_platform(id.as_str()) {
                assert_eq!(
                    refused.error(),
                    format!(
                        "Cannot deploy to {} by uuid: it has a sender of its own",
                        id.as_str()
                    )
                );
            }
        }
    }

    /// A platform opentide does not know is refused, not sent as HarfangLab,
    /// which the last arm of the by-uuid match used to take (#1948).
    #[test]
    fn an_unknown_platform_is_refused_not_sent_as_harfanglab() {
        for unknown in ["nonesuch", "", "Harfanglab", "harfanglab "] {
            let refused = by_uuid_platform(unknown).unwrap_err();
            assert_eq!(
                refused.error(),
                format!("Cannot deploy to {unknown}: unknown platform")
            );
        }
    }
}
