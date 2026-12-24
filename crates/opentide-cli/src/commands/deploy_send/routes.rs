//! Verus: out of scope (rule 3): one rule's block against one name, held row by row by tests.
//!
//! Whether a merged Sysdig binding is the rule production deploys, for the
//! fold (deployment-state 1.42).

use opentide_compile::Rule;
use opentide_compile::modifiers;
use opentide_compile::promotion::Settings;
use opentide_compile::strategy::StatusStrategy;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::state::retire::Answer;
use opentide_workspace::state::sysdig::PLATFORM;

/// Whether *rules*, the workspace a push deploys, give the rule *uuid* the
/// name *name* on *tenant*, as a tuning of the rule so named when *tuning*.
///
/// The fold runs before the push promotes the rules it changed, so the block
/// is read under the status `[promotion]` moves it to: a rename merged at
/// `STAGING` is production's when that is promoted, and not when promotion is
/// off and no strategy of *runs* takes it. The name is read as the tenant is
/// sent it, its `[[modifiers]]` applied: one that only staging gives the rule
/// is not production's. A rule to delete has no name there, nor one that does
/// not reach the tenant. `--wide` is not asked, as the generated pipelines
/// never pass it: production then takes the rule back.
///
/// # Errors
///
/// The status maps to no strategy, a modifier does not apply to the rule, or
/// the model refuses the block: the caller cannot tell, and fails closed.
pub(super) fn sysdig_named(
    compile: &opentide_compile::Context<'_>,
    rules: &[Rule],
    uuid: &str,
    tenant: &str,
    (name, tuning): (&str, bool),
    runs: &[StatusStrategy],
) -> Answer {
    let key = PlatformKey::new(PLATFORM);
    let tenants: Vec<_> = opentide_compile::plan::tenants(compile.config, &key)
        .iter()
        .map(opentide_compile::plan::Tenant::from_config)
        .collect();
    let mapped = |status: &str| {
        let strategy = compile.statuses.strategy(status);
        strategy.map_err(|_| format!("the {PLATFORM} status {status:?} maps to no strategy"))
    };
    let edits = modifiers::of_platform(compile.config, &key);
    let promotion = Settings::new(compile.config, compile.statuses);
    for rule in rules.iter().filter(|rule| rule.uuid == uuid) {
        let Some(block) = rule.block(PLATFORM) else {
            continue;
        };
        let status = opentide_compile::deploy::status(block).unwrap_or_default();
        let mut strategy = mapped(&status)?;
        let target = promotion.promoted(&status);
        if let Some(target) = target {
            strategy = mapped(target)?;
        }
        let reached = opentide_compile::plan::rule_tenants(&tenants, block, strategy, runs, false);
        if strategy == StatusStrategy::Deletion || !reached.iter().any(|at| at.name == tenant) {
            continue;
        }
        let promoted = target.map(|target| modifiers::with_status(rule, &key, target));
        let rule = promoted.as_ref().unwrap_or(rule);
        let sent = modifiers::rule_for_tenant(edits, &key, rule, tenant)
            .map_err(|error| error.to_string())?;
        let held =
            opentide_compile::sysdig::deployed_name(&sent).map_err(|error| error.to_string())?;
        if held == (name.to_owned(), tuning) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The statuses under which production deploys a *platform* block of
/// *status* in a run of *runs*: its own, and in a `RELEASE` run the one
/// `[promotion]` moves it to, since the push that merged the rule deploys it
/// under that one, and a push that failed left the file as it was (#4643).
/// Such a push may have created the rule and not written its shard, so while
/// no shard binds the rule, as on a platform that keeps no id, one whose
/// promotion is still to come is production's.
/// A status that deletes the rule is none of them (#4645).
///
/// # Errors
///
/// A status maps to no strategy: the caller cannot tell what production
/// deploys, and fails closed.
pub(super) fn production_statuses(
    compile: &opentide_compile::Context<'_>,
    platform: &str,
    status: &str,
    runs: &[StatusStrategy],
) -> Result<Vec<(String, StatusStrategy)>, String> {
    let promotion = Settings::new(compile.config, compile.statuses);
    let promoted = promotion
        .promoted(status)
        .filter(|_| runs.contains(&StatusStrategy::Release));
    let mut deployed = Vec::new();
    for status in std::iter::once(status).chain(promoted) {
        let strategy = compile
            .statuses
            .strategy(status)
            .map_err(|_| format!("the {platform} status {status:?} maps to no strategy"))?;
        if strategy != StatusStrategy::Deletion {
            deployed.push((status.to_owned(), strategy));
        }
    }
    Ok(deployed)
}

/// Whether *rules*, a tip's, route the rule *uuid* to *tenant* of *platform*
/// in a run of *runs* (`[RELEASE]`: production deploys it there;
/// `[PREVIEW]`: it still targets a `PREVIEW`-only tenant), under a status
/// production deploys it by ([`production_statuses`]) and as a rule that *is*
/// the one asked for, read under that status.
///
/// # Errors
///
/// A status maps to no strategy, or *is* cannot tell: the caller cannot
/// either, and fails closed.
pub(crate) fn routed(
    compile: &opentide_compile::Context<'_>,
    rules: &[Rule],
    uuid: &str,
    (platform, tenant): (&str, &str),
    runs: &[StatusStrategy],
    is: &dyn Fn(&Rule) -> Answer,
) -> Answer {
    let key = PlatformKey::new(platform);
    let tenants: Vec<_> = opentide_compile::plan::tenants(compile.config, &key)
        .iter()
        .map(opentide_compile::plan::Tenant::from_config)
        .collect();
    for rule in rules.iter().filter(|rule| rule.uuid == uuid) {
        let Some(block) = rule.block(platform) else {
            continue;
        };
        let status = opentide_compile::deploy::status(block).unwrap_or_default();
        for (status, strategy) in production_statuses(compile, platform, &status, runs)? {
            // As the generated pipelines' runs route it: they never pass
            // `--wide`, which would take a rule of any status.
            let reached =
                opentide_compile::plan::rule_tenants(&tenants, block, strategy, runs, false);
            if is(&modifiers::with_status(rule, &key, &status))?
                && reached.iter().any(|reached| reached.name == tenant)
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether one of *rules* is the rule *uuid* with a *platform* block that
/// selects *tenant*, whatever its status: production deploys the rule there,
/// deletes it, or will once its status says so. Of any other rule production
/// knows nothing on that tenant (#4644).
pub(crate) fn selects(
    compile: &opentide_compile::Context<'_>,
    rules: &[Rule],
    uuid: &str,
    (platform, tenant): (&str, &str),
) -> bool {
    let tables = opentide_compile::plan::tenants(compile.config, &PlatformKey::new(platform));
    let Some(table) = tables.iter().find(|table| table.name == tenant) else {
        return false;
    };
    rules
        .iter()
        .filter(|rule| rule.uuid == uuid)
        .filter_map(|rule| rule.block(platform))
        .any(|block| {
            let listed = opentide_compile::plan::listed_tenants(block);
            opentide_compile::plan::tenant_skip_reason(tenant, table.manual, &listed).is_none()
        })
}
