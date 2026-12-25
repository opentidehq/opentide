//! `--prune`'s retirements: the [`Sender`] methods that delete the rules
//! whose file is gone, tenant by tenant.

use opentide_compile::plan;
use opentide_compile::state_plan::Settings;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{DeployOutcome, DeployRequest, Deployer, Operation};
use opentide_connectors::deploy::outcome::{Plan, RuleOutcome, Unwritten, settle};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::state::inflight::DeploymentRecord;
use opentide_workspace::state::shard::{Shard, StateError};
use opentide_workspace::{FileSystem, OsFs};

use super::deploy_retire::{Binding, Request};
use super::log::Retired;
use super::tenant::{Bound, bound_on};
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
                result.retired = Some(Retired::of(retirement));
                result
            };
            // A platform that cannot retire it says so, before any tenant
            // is opened.
            let mut sendable = Vec::new();
            for retirement in mine {
                match &retirement.request {
                    Request::Unsupported(_) | Request::Refused(_) => {
                        let mut result = row(retirement);
                        self.unsendable(&mut result, &retirement.request, platform, tenant);
                        log.finished(result);
                    }
                    Request::Delete {
                        rule_id,
                        body,
                        binding,
                    } => sendable.push((retirement, rule_id, body, binding)),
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
            let bound = self.bound_ids(platform, tenant);
            let batch = tenant_batch(&tables, tenant);
            let Some(connection) = self.open_or_fail(platform, &batch, log, deployer)? else {
                continue;
            };
            // Sysdig: one policy listing for the tenant's retirements (#3448);
            // HarfangLab: one YARA listing.
            let listing = opentide_connectors::sysdig::tenant_state();
            let yara = opentide_connectors::harfanglab::yara::tenant_state();
            for (retirement, rule_id, body, binding) in sendable {
                let mut result = row(retirement);
                connection.rule_begins();
                let request = DeployRequest::new(rule_id.clone(), Operation::Delete, body.clone());
                let request = request.at(self.cx.now);
                let request =
                    self.sysdig_retirement(platform, retirement, binding, &listing, request);
                let state = (body.as_slice(), *binding != Binding::None);
                let request = self.yara_retirement(platform, retirement, state, &yara, request);
                let request = self.splunk_retirement(platform, &batch, retirement, request);
                let request = self.cleared_retirement(platform, &bound, retirement, request);
                let outcome = self.retire_rule(
                    platform,
                    tenant,
                    deployer,
                    &connection,
                    &request,
                    binding,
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

    /// [`retirement_kept`] for *retirement*, on a tenant that accepts
    /// `RELEASE` or not (*release_tenant*).
    fn kept_retirement(
        &self,
        retirement: &super::deploy_retire::Retirement,
        release_tenant: bool,
    ) -> Option<Kept> {
        self.with_planning(|planning| retirement_kept(planning, &OsFs, retirement, release_tenant))
    }

    /// Row 3c and deployment 1.20: *retirements* of *platform* without those
    /// a run that cannot persist state leaves to the production run, on a
    /// tenant that accepts `RELEASE` (*release_tenant*): [`Kept::Rule`]. Each is
    /// skipped with the
    /// [`SHARD_KEPT`](opentide_compile::state_plan::SHARD_KEPT) warning.
    fn unless_kept<'r>(
        &mut self,
        retirements: Vec<&'r super::deploy_retire::Retirement>,
        platform: &str,
        release_tenant: bool,
        log: &mut DeployLog<'_>,
    ) -> Vec<&'r super::deploy_retire::Retirement> {
        let mut sendable = Vec::new();
        for retirement in retirements {
            let kept = self.kept_retirement(retirement, release_tenant);
            let Some(Kept::Rule(error)) = kept else {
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
            result.retired = Some(Retired::of(retirement));
            result.skip(&error.message);
            result.seconds = Some(0.0);
            log.finished(result);
        }
        sendable
    }

    /// The ids every rule binds on *tenant* of *platform*.
    fn bound_ids(&self, platform: &str, tenant: &str) -> Bound {
        let persists = self.with_planning(|planning| planning.persists());
        bound_on(self.workspace.root(), platform, tenant, (false, persists))
    }

    /// *request* with what the run knows of the rule *retirement* deletes
    /// ([`clearance`](Self::clearance)), as a rule's own request has it. A
    /// HarfangLab retirement names a YARA file by the id state binds, and any
    /// other by the rule's uuid.
    fn cleared_retirement(
        &self,
        platform: &str,
        bound: &Bound,
        retirement: &super::deploy_retire::Retirement,
        request: DeployRequest,
    ) -> DeployRequest {
        let (uuid, tenant) = (retirement.uuid.as_str(), retirement.tenant.as_str());
        let derived = PlatformId::parse(platform).is_some_and(super::derived::derives)
            && request.body != super::super::deploy_retire::yara_delete_body();
        let others = if derived {
            Some(Vec::new())
        } else {
            (bound.unknown.is_none()).then(|| bound.of_others(uuid))
        };
        let tables = plan::tenants(self.compile.config, &PlatformKey::new(platform));
        let at = (platform, tenant, accepts_release(tables, tenant));
        let clearance = self.clearance(at, (uuid, derived), Operation::Delete, others);
        // What a refusal for want of an answer names; production has one.
        let request = match &bound.unknown {
            Some(why) if clearance.others.is_none() && !clearance.persists => {
                request.bound_unknown(why.clone())
            }
            _ => request,
        };
        request.with_clearance(clearance)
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
        let bound = bound_on(
            self.workspace.root(),
            platform,
            &retirement.tenant,
            (false, false),
        );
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
        // deployment 1.20: a gone binding is no binding, and an unbound rule
        // is not looked up, on a tenant that accepts RELEASE in a run that
        // cannot persist state (an unbound file is kept before it is sent).
        let tables = plan::tenants(self.compile.config, &PlatformKey::new(platform));
        let release_tenant = accepts_release(tables, &retirement.tenant);
        if self.with_planning(|planning| {
            planning.leaves_production(platform, &retirement.tenant, release_tenant)
        }) {
            request = request.without_gone_lookup();
        }
        if state { request } else { request.adopting() }
    }

    /// *request* for a Sysdig retirement: on the tenant's one policy
    /// *listing*, with the name and policies the rule's *binding* records.
    /// A record binding whose `replaces` is kept ([`Kept::Replaced`]) goes
    /// without it: the record's own rule is deleted, production's stays, and
    /// the run warns `deployment_state_shard_kept`. Another platform's as it is.
    fn sysdig_retirement(
        &mut self,
        platform: &str,
        retirement: &super::deploy_retire::Retirement,
        binding: &Binding,
        listing: &opentide_connectors::connector::TenantState,
        request: DeployRequest,
    ) -> DeployRequest {
        if PlatformId::parse(platform) != Some(PlatformId::Sysdig) {
            return request;
        }
        let mut recorded = (*binding != Binding::None)
            .then(|| self.sysdig_recorded(&retirement.uuid, &retirement.tenant))
            .flatten();
        let tables = plan::tenants(self.compile.config, &PlatformKey::new(platform));
        let release_tenant = accepts_release(tables, &retirement.tenant);
        if let Some(recorded) = &mut recorded
            && let Some(Kept::Replaced(warning)) = self.kept_retirement(retirement, release_tenant)
        {
            recorded.replaces = None;
            self.report_failure(&warning, &retirement.uuid, platform, &retirement.tenant);
        }
        request.with_state(listing.clone()).with_recorded(recorded)
    }

    /// *result* of a retirement that sends nothing: a platform that cannot
    /// retire the rule skips it with why; a rule whose state does not read
    /// fails with the state's code, since what it binds there is not known.
    fn unsendable(
        &mut self,
        result: &mut RuleResult,
        request: &super::deploy_retire::Request,
        platform: &str,
        tenant: &str,
    ) {
        match request {
            Request::Unsupported(reason) => result.skip(reason),
            Request::Refused(error) => {
                let uuid = result.id.clone();
                self.report_failure(error, &uuid, platform, tenant);
                result.fail(&error.message);
            }
            Request::Delete { .. } => {}
        }
        result.seconds = Some(0.0);
    }

    /// The inflight id record's binding of the rule on *tenant* goes, once
    /// a retirement deleted the rule through it (the shard is not touched);
    /// a record that cannot be written fails *result*.
    fn forget_recorded(&mut self, result: &mut RuleResult, platform: &str, tenant: &str) {
        let uuid = result.id.clone();
        if let Err(error) = opentide_workspace::state::inflight_unbound(
            &opentide_workspace::OsFs,
            self.workspace.root(),
            &uuid,
            platform,
            tenant,
        ) {
            self.report_failure(&error, &uuid, platform, tenant);
            result.fail(&error.message);
        }
    }

    /// Says what a retirement's *done* removed beside the rule, on its row,
    /// and what it left on the tenant, as a status-driven delete does.
    fn warn_left(&mut self, result: &mut RuleResult, done: &DeployOutcome) {
        for warning in &done.warnings {
            let code = warning.code.as_str();
            if code == opentide_connectors::splunk::RENAMED_DELETED {
                result.removed.push(warning.message.clone());
            } else if [
                opentide_connectors::splunk::RENAMED_KEPT,
                opentide_connectors::splunk::NOT_THE_RULES,
                opentide_compile::state_plan::SHARD_KEPT,
                opentide_connectors::harfanglab::RULE_LEFTOVER,
            ]
            .contains(&code)
            {
                // A copy the rename cleanup left (#4587), one that is not the
                // rule's (#4709), or one a change of kind left (#4894).
                self.warned |= warning.raised;
                tracing::warn!(name = warning.message.as_str(), "{}", code);
            }
        }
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
        binding: &Binding,
        result: &mut RuleResult,
    ) -> Result<(), Raised> {
        let context = self.context(connection);
        let answer = self
            .block(async { Ok(deployer.deploy(context, request).await) })
            .map_err(|error| raised(&error))?;
        // Settled as every deploy's is: what each answer means is decided once.
        let adopts = self.adopts_by_marker(platform);
        let answer = answer.map(|done| super::tenant::echoed(adopts, request, done));
        let plan = Plan {
            stored: Some(&request.rule_id),
            keeps: super::tenant::keeps_of(platform),
            refusal: None,
            absent_on_not_found: a_404_is_gone(platform),
        };
        match settle(answer, &plan) {
            RuleOutcome::Done { done, applied, .. } => {
                // Not the retired rule: its read-back leaves them (#4594).
                result.kept_copies = kept_copies(&done);
                self.warn_left(result, &done);
                // Nothing was deleted, as on a status-driven delete (#3910): a
                // rule found gone is forgotten below, and one kept is not.
                if let Some(Unwritten::Kept | Unwritten::Waits) =
                    super::render::skip_unwritten(result, applied, &done)
                {
                    return Ok(());
                }
            }
            // Gone already: nothing to retire, and nothing to keep. A
            // Defender rule opentide 1.0.0 deployed under the bare uuid may
            // still run, so the row names the id asked for (#1886).
            RuleOutcome::Absent(_) => {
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
            RuleOutcome::RuleFailed { error, .. }
                if request.adopt
                    && error.failure.code == opentide_connectors::deploy::adopt::MISSING =>
            {
                if let Some(partial) = error.partial.as_deref() {
                    self.warn_left(result, partial);
                }
                result.skip(&error.failure.message);
            }
            RuleOutcome::RuleFailed { error, .. }
            | RuleOutcome::Refused { error, .. }
            | RuleOutcome::TenantFailed { error, .. }
            | RuleOutcome::Interrupted { error, .. } => return Err(coded_failure(error)),
        }
        match binding {
            Binding::Record { .. } => self.forget_recorded(result, platform, tenant),
            Binding::Shard => self.forget(result, platform, tenant),
            Binding::None => {}
        }
        // A retired rule holds no exclusion on the tenant.
        self.write_record(result, (platform, tenant), Vec::new());
        Ok(())
    }
}

/// What a run that cannot persist state keeps of a `--prune` retirement: the
/// [`SHARD_KEPT`](opentide_compile::state_plan::SHARD_KEPT) warning.
pub(crate) enum Kept {
    /// The rule: nothing is sent.
    Rule(StateError),
    /// The rule the change's own Sysdig rule replaces: only its own is deleted.
    Replaced(StateError),
}

/// What a run of *settings* keeps of *retirement*, on a tenant that accepts
/// `RELEASE` or not (*release_tenant*): the one decision of the run, its bulk
/// guard and its dry run. It keeps
/// - the rule the shard binds (row 3c), and an address the default branch may
///   deploy there (deployment 1.20,
///   [`Retirement::production_address`](super::deploy_retire::Retirement::production_address));
/// - a rule the inflight id record binds while production has not finished a
///   rename of it, or while production may have deployed it and not written
///   its shard ([`unwritten_production`](Settings::unwritten_production),
///   #4763). A Sysdig rule the change made beside that one is its own: it goes,
///   and the rule it `replaces` stays, as where the shard binds that rule.
///
/// `None`: the retirement is sent whole.
pub(crate) fn retirement_kept(
    settings: &Settings<'_>,
    fs: &dyn FileSystem,
    retirement: &super::deploy_retire::Retirement,
    release_tenant: bool,
) -> Option<Kept> {
    let (uuid, platform, tenant) = (
        retirement.uuid.as_str(),
        retirement.platform.as_str(),
        retirement.tenant.as_str(),
    );
    let Request::Delete {
        rule_id, binding, ..
    } = &retirement.request
    else {
        return None;
    };
    if *binding == Binding::Shard {
        let kept = settings.bound_kept(fs, uuid, platform, tenant, release_tenant);
        return kept.map(Kept::Rule);
    }
    if retirement.unfinished().is_some()
        && settings.leaves_production(platform, tenant, release_tenant)
    {
        return unfinished_kept(retirement).map(Kept::Rule);
    }
    if let Some(address) = retirement.production_address() {
        let kept = settings.address_kept(uuid, platform, tenant, &address, release_tenant);
        return kept.map(Kept::Rule);
    }
    let Binding::Record { keeps_replaced, .. } = binding else {
        return None;
    };
    if let Some(kept) = keeps_replaced {
        let whose = "that the deployment shard binds";
        return Some(Kept::Replaced(replaced_kept(
            retirement, rule_id, kept, whose,
        )));
    }
    let shard = Shard::load(fs, settings.root, uuid).ok()?;
    let unwritten =
        settings.unwritten_production(uuid, (platform, tenant), &shard, release_tenant)?;
    let replaced = DeploymentRecord::load(fs, settings.root, uuid)
        .ok()
        .filter(|_| platform == opentide_workspace::state::sysdig::PLATFORM)
        .and_then(|record| record.sysdig_binding(tenant)?.recorded.replaces);
    Some(match replaced {
        Some(old) => {
            let whose = "that may be production's, whose shard is not written";
            Kept::Replaced(replaced_kept(retirement, rule_id, &old.id, whose))
        }
        None => Kept::Rule(unwritten),
    })
}

/// Row 3c's warning for *retirement*'s Sysdig record binding while the
/// shard's own still replaces a rule on a tenant that accepts `RELEASE`
/// (deployment-state 1.43): nothing is deleted. `None` for any other.
fn unfinished_kept(retirement: &super::deploy_retire::Retirement) -> Option<StateError> {
    let (id, old) = retirement.unfinished()?;
    Some(StateError {
        code: opentide_compile::state_plan::SHARD_KEPT,
        message: format!(
            "rule {} {}; its inflight id record binds sysdig id {id} on tenant {:?}, \
             on whose backend the deployment shard's binding still replaces id {old}: production has not \
             finished, and this pull or merge request run cannot persist state, so nothing was \
             sent. The production run (--strategy RELEASE on the default branch) finishes after \
             merge, and opentide deploy retire-staging deletes the copies left.",
            retirement.uuid,
            super::deploy_retire::lost(retirement.deselected),
            retirement.tenant.trim(),
        ),
    })
}

/// Row 3c's warning for *retirement*'s Sysdig record binding *id* whose
/// `replaces` is *kept*, production's rule on a tenant that accepts `RELEASE`,
/// as *whose* says: the record's own rule is deleted, and production's rule and
/// binding stay for the production run.
fn replaced_kept(
    retirement: &super::deploy_retire::Retirement,
    id: &str,
    kept: &str,
    whose: &str,
) -> StateError {
    StateError {
        code: opentide_compile::state_plan::SHARD_KEPT,
        message: format!(
            "rule {} {}; its inflight id record binds sysdig id {id} on tenant {:?}, \
             which replaces id {kept} {whose}, and this pull or merge \
             request run cannot persist state: it deletes rule {id} alone and leaves rule \
             {kept} and its binding. The production run (--strategy RELEASE on the default \
             branch) deletes it after merge.",
            retirement.uuid,
            super::deploy_retire::lost(retirement.deselected),
            retirement.tenant.trim(),
        ),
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
            | PlatformId::Datadog
            | PlatformId::Rapid7,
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

/// Why the delete *done*, which deleted nothing, is skipped: the tenant has no
/// such rule, or (Splunk) the saved search under its name is not the rule's
/// and was left ([`NOT_THE_RULES`], #4709).
///
/// [`NOT_THE_RULES`]: opentide_connectors::splunk::NOT_THE_RULES
pub(super) fn gone_reason(done: &opentide_connectors::connector::DeployOutcome) -> &str {
    done.warnings
        .iter()
        .find(|warning| warning.code == opentide_connectors::splunk::NOT_THE_RULES)
        .map_or(super::ALREADY_GONE, |left| left.message.as_str())
}

/// The saved searches a Splunk deploy kept on purpose, as its events name
/// them ([`SAVED_SEARCH_KEPT`]).
///
/// [`SAVED_SEARCH_KEPT`]: opentide_connectors::splunk::SAVED_SEARCH_KEPT
pub(super) fn kept_copies(done: &opentide_connectors::connector::DeployOutcome) -> Vec<String> {
    done.events
        .iter()
        .filter(|event| event.name == opentide_connectors::splunk::SAVED_SEARCH_KEPT)
        .flat_map(|event| event.fields.iter())
        .filter(|(key, _)| key == "name")
        .map(|(_, name)| name.clone())
        .collect()
}
