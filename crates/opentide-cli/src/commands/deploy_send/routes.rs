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
        let target = promoted_status(&promotion, &status);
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

/// The status `[promotion]` gives a block of *status*, when it moves it.
fn promoted_status<'s>(promotion: &'s Settings, status: &str) -> Option<&'s str> {
    if !promotion.enabled || promotion.non_promotable.iter().any(|held| held == status) {
        return None;
    }
    promotion.valid_target()
}
