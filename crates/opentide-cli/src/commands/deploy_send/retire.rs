//! `--prune`'s retirements: the [`Sender`] methods that delete the rules
//! whose file is gone, tenant by tenant.

use opentide_compile::plan;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{DeployRequest, Deployer, Operation};
use opentide_schema::platforms::{PlatformId, PlatformKey};

use super::tenant::bound_on;
use super::{
    Connection, DeployLog, Raised, RuleResult, Sender, coded_failure, raised, tenant_batch,
};

impl Sender<'_, '_> {
    /// The rules of *platform* whose file is gone, retired tenant by tenant
    /// (`--prune`, #1713): each a delete through the platform's `Deployer`,
    /// by the id deployment state records (then forgotten) or, on a platform
    /// that keeps none, by the rule's UUID or Splunk name. A platform that
    /// cannot retire a deleted rule skips it and says why; a rule the
    /// tenant no longer has (`404`) is skipped as already gone.
    pub(super) fn retire(
        &mut self,
        platform: &str,
        retirements: &[&super::deploy_retire::Retirement],
        log: &mut DeployLog<'_>,
    ) -> Result<(), Raised> {
        use super::deploy_retire::Request;
        let mut tenants: Vec<&str> = Vec::new();
        for retirement in retirements {
            if !tenants.contains(&retirement.tenant.as_str()) {
                tenants.push(&retirement.tenant);
            }
        }
        let tables: Vec<opentide_compile::config::Tenant> =
            plan::tenants(self.compile.config, &PlatformKey::new(platform)).to_vec();
        for tenant in tenants {
            // A tenant the platform's own rules stopped: its retirements
            // are not attempted ([`DeployLog::settle`]).
            if self
                .stopped_tenants
                .iter()
                .any(|(name, stopped)| name == platform && stopped == tenant)
            {
                continue;
            }
            let mine: Vec<&super::deploy_retire::Retirement> = retirements
                .iter()
                .copied()
                .filter(|retirement| retirement.tenant == tenant)
                .collect();
            let mine = self.unless_kept(mine, platform, accepts_release(&tables, tenant), log);
            let row = |retirement: &super::deploy_retire::Retirement| {
                let mut result =
                    RuleResult::new(platform, Some(tenant), &retirement.uuid, &retirement.name);
                result.action = Some("delete".to_owned());
                result.retired = true;
                result
            };
            // A platform that cannot retire it says so, before any tenant
            // is opened.
            let mut sendable = Vec::new();
            for retirement in mine {
                match &retirement.request {
                    Request::Unsupported(reason) => {
                        let mut result = row(retirement);
                        result.skip(reason);
                        result.seconds = Some(0.0);
                        log.finished(result);
                    }
                    Request::Delete {
                        rule_id,
                        body,
                        state,
                    } => sendable.push((retirement, rule_id, body, *state)),
                }
            }
            if sendable.is_empty() {
                continue;
            }
            let Some(deployer) = self
                .cx
                .registry
                .get(platform)
                .and_then(opentide_connectors::Platform::deployer)
            else {
                for (retirement, ..) in sendable {
                    let mut result = row(retirement);
                    self.rule_error(
                        &mut result,
                        &format!("Cannot find a deployment engine for {platform}"),
                    );
                    log.finished(result);
                }
                continue;
            };
            let batch = tenant_batch(&tables, tenant);
            let Some(connection) = self.open_or_fail(platform, &batch, log, deployer)? else {
                continue;
            };
            // Sysdig: one policy listing for the tenant's retirements (#3448);
            // HarfangLab: one YARA listing.
            let listing = opentide_connectors::sysdig::tenant_state();
            let yara = opentide_connectors::harfanglab::yara::tenant_state();
            for (retirement, rule_id, body, state) in sendable {
                let mut result = row(retirement);
                connection.rule_begins();
                let request = DeployRequest::new(rule_id.clone(), Operation::Delete, body.clone())
                    .at(self.cx.now);
                let request =
                    self.sysdig_retirement(platform, retirement, state, &listing, request);
                let request =
                    self.yara_retirement(platform, retirement, (body, state), &yara, request);
                let outcome = self.retire_rule(
                    platform,
                    tenant,
                    deployer,
                    &connection,
                    &request,
                    state,
                    &mut result,
                );
                if self.raised_before_any_rule(&connection, platform, tenant, log, &outcome) {
                    break;
                }
                if let Err(raised) = self.close(log, result, outcome) {
                    self.tenant_failed(platform, tenant, log, raised, true)?;
                    break;
                }
            }
        }
        Ok(())
    }

    /// Row 3c: *retirements* of *platform* without those a run that cannot
    /// persist state leaves to the production run. A retirement by an id
    /// deployment state binds, on a tenant that accepts `RELEASE`
    /// (*release_tenant*), is skipped with the
    /// [`SHARD_KEPT`](opentide_compile::state_plan::SHARD_KEPT) warning, and
    /// its binding stays.
    fn unless_kept<'r>(
        &mut self,
        retirements: Vec<&'r super::deploy_retire::Retirement>,
        platform: &str,
        release_tenant: bool,
        log: &mut DeployLog<'_>,
    ) -> Vec<&'r super::deploy_retire::Retirement> {
        use super::deploy_retire::Request;
        let mut sendable = Vec::new();
        for retirement in retirements {
            let binds = matches!(retirement.request, Request::Delete { state: true, .. });
            let kept = binds
                .then(|| {
                    self.with_planning(|planning| {
                        planning.bound_kept(
                            &opentide_workspace::OsFs,
                            &retirement.uuid,
                            platform,
                            &retirement.tenant,
                            release_tenant,
                        )
                    })
                })
                .flatten();
            let Some(error) = kept else {
                sendable.push(retirement);
                continue;
            };
            self.report_failure(&error, &retirement.uuid, platform, &retirement.tenant);
            let mut result = RuleResult::new(
                platform,
                Some(&retirement.tenant),
                &retirement.uuid,
                &retirement.name,
            );
            result.action = Some("delete".to_owned());
            result.retired = true;
            result.skip(&error.message);
            result.seconds = Some(0.0);
            log.finished(result);
        }
        sendable
    }

    /// *request* for a HarfangLab YARA file's retirement: on the tenant's one
    /// YARA *listing*, with the rule's marker. With no recorded id (`state`
    /// false) the file is found by it, never one another rule's shard binds.
    fn yara_retirement(
        &self,
        platform: &str,
        retirement: &super::deploy_retire::Retirement,
        (body, state): (&[u8], bool),
        listing: &opentide_connectors::connector::TenantState,
        request: DeployRequest,
    ) -> DeployRequest {
        if PlatformId::parse(platform) != Some(PlatformId::Harfanglab)
            || body != super::super::deploy_retire::yara_delete_body()
        {
            return request;
        }
        // HarfangLab: no tuning, so no record's tuning to read.
        let bound = bound_on(self.workspace.root(), platform, &retirement.tenant, false);
        let elsewhere = bound
            .ids
            .into_iter()
            .filter(|(uuid, _)| *uuid != retirement.uuid)
            .map(|(_, id)| id)
            .collect();
        let mut request = request
            .with_state(listing.clone())
            .marked(retirement.uuid.clone(), elsewhere);
        if let Some(why) = bound.unknown {
            request = request.bound_unknown(why);
        }
        if state { request } else { request.adopting() }
    }

    /// *request* for a Sysdig retirement: on the tenant's one policy
    /// *listing*, with the name and policies the rule's binding records
    /// (`state`: deployment state holds it). Another platform's as it is.
    fn sysdig_retirement(
        &self,
        platform: &str,
        retirement: &super::deploy_retire::Retirement,
        state: bool,
        listing: &opentide_connectors::connector::TenantState,
        request: DeployRequest,
    ) -> DeployRequest {
        if PlatformId::parse(platform) != Some(PlatformId::Sysdig) {
            return request;
        }
        let recorded = state
            .then(|| self.sysdig_recorded(&retirement.uuid, &retirement.tenant))
            .flatten();
        request.with_state(listing.clone()).with_recorded(recorded)
    }

    /// One retirement's delete on an open tenant: a recorded id is forgotten
    /// once the tenant deleted the rule, or once it says it has none (`404`,
    /// skipped as already gone).
    #[expect(
        clippy::too_many_arguments,
        reason = "one retirement on its open tenant, and the row it fills"
    )]
    fn retire_rule(
        &mut self,
        platform: &str,
        tenant: &str,
        deployer: &dyn Deployer,
        connection: &Connection,
        request: &DeployRequest,
        state: bool,
        result: &mut RuleResult,
    ) -> Result<(), Raised> {
        let context = self.context(connection);
        let answer = self
            .block(async { Ok(deployer.deploy(context, request).await) })
            .map_err(|error| raised(&error))?;
        match answer {
            Ok(done) => {
                for warning in &done.warnings {
                    if warning.code == opentide_connectors::splunk::RENAMED_DELETED {
                        result.removed.push(warning.message.clone());
                    }
                }
                // The connector read the tenant's own "no such rule": nothing
                // was deleted, as on a status-driven delete (#3910).
                if done.gone() {
                    result.skip(super::ALREADY_GONE);
                }
            }
            // Gone already: nothing to retire, and nothing to keep. A
            // Defender rule opentide 1.0.0 deployed under the bare uuid may
            // still run, so the row names the id asked for (#1886).
            Err(failed)
                if failed.failure.status == Some(404)
                    && failed.failure.code
                        != opentide_connectors::microsoft_defender::ROUTE_NOT_FOUND
                    && a_404_is_gone(platform) =>
            {
                if PlatformId::parse(platform) == Some(PlatformId::MicrosoftDefender) {
                    result.skip(&format!(
                        "no rule {} on the tenant",
                        opentide_compile::microsoft_defender::rule_id_of(&request.rule_id)
                    ));
                } else {
                    result.skip(super::ALREADY_GONE);
                }
            }
            // A lookup by marker that found no file: nothing to delete, and
            // never "already gone" (a copy without the marker may run).
            Err(failed)
                if request.adopt
                    && failed.failure.code == opentide_connectors::deploy::adopt::MISSING =>
            {
                result.skip(&failed.failure.message);
            }
            Err(failed) => return Err(coded_failure(failed)),
        }
        if state {
            self.forget(result, platform, tenant);
        }
        // A retired rule holds no exclusion on the tenant.
        self.write_record(result, (platform, tenant), Vec::new());
        Ok(())
    }
}

/// Whether a retirement *platform*'s connector fails with `404` answers that
/// the rule is gone: on Microsoft Defender, whose delete fails with its
/// status `404` only on the rule's own not-found (any other `404` is
/// [`ROUTE_NOT_FOUND`](opentide_connectors::microsoft_defender::ROUTE_NOT_FOUND),
/// excluded above; microsoft-defender 1.11), and on a plugin. The other built-in platforms report their
/// own "no such rule" as gone
/// ([`RULE_GONE`](opentide_connectors::connector::RULE_GONE)), so a `404`
/// that fails their delete is the route's (Graylog's read, Sysdig's policy
/// listing, a SentinelOne or CrowdStrike read that did not confirm the rule
/// gone): the retirement fails and the binding is kept (#3910, #3849).
fn a_404_is_gone(platform: &str) -> bool {
    match PlatformId::parse(platform) {
        None | Some(PlatformId::MicrosoftDefender) => true,
        Some(
            PlatformId::SentinelOne
            | PlatformId::Sentinel
            | PlatformId::Splunk
            | PlatformId::Crowdstrike
            | PlatformId::Harfanglab
            | PlatformId::CarbonBlackCloud
            | PlatformId::Elastic
            | PlatformId::Sysdig
            | PlatformId::Bitdefender
            | PlatformId::Graylog
            | PlatformId::Exabeam
            | PlatformId::GoogleSecops
            | PlatformId::Datadog,
        ) => false,
    }
}

/// Whether *tenant*, one of *tables*, accepts `RELEASE`: it names the
/// strategy, or names none (a tenant the configuration lacks is read as
/// [`tenant_batch`] reads it, as one that names none).
pub(crate) fn accepts_release(tables: &[opentide_compile::config::Tenant], tenant: &str) -> bool {
    tables
        .iter()
        .find(|table| table.name == tenant)
        .is_none_or(|table| {
            plan::Tenant::from_config(table)
                .strategies
                .contains(&StatusStrategy::Release)
        })
}
