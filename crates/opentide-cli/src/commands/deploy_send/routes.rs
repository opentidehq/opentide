//! Verus: out of scope (rule 3): one rule's block against one name, held row by row by tests.
//!
//! Whether a merged Sysdig binding is the rule production deploys, for the
//! fold (deployment-state 1.41).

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
/// The fold runs before the push promotes the rules it changed, so whether
/// this push routes the block's status is not asked: a rename merged at
/// `STAGING` is production's. The name is read as the tenant is sent it, its
/// `[[modifiers]]` applied, under the status the promotion leaves the block
/// with, since a modifier may ask for one: a name only staging gives the rule
/// is not production's. A rule to delete has no name there, nor one whose
/// `tenants` leave the tenant out.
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
) -> Answer {
    let key = PlatformKey::new(PLATFORM);
    let edits = modifiers::of_platform(compile.config, &key);
    let promotion = Settings::new(compile.config, compile.statuses);
    for rule in rules.iter().filter(|rule| rule.uuid == uuid) {
        let Some(block) = rule.block(PLATFORM) else {
            continue;
        };
        let status = opentide_compile::deploy::status(block).unwrap_or_default();
        let strategy = compile
            .statuses
            .strategy(&status)
            .map_err(|_| format!("the {PLATFORM} status {status:?} maps to no strategy"))?;
        let listed = opentide_compile::plan::listed_tenants(block);
        let left_out = !listed.is_empty() && !listed.iter().any(|listed| listed == tenant);
        if strategy == StatusStrategy::Deletion || left_out {
            continue;
        }
        let promoted = promoted_status(&promotion, &status)
            .map(|target| modifiers::with_status(rule, &key, target));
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

/// The status a push's promotion gives a block of *status*, when it moves it.
fn promoted_status<'s>(promotion: &'s Settings, status: &str) -> Option<&'s str> {
    if !promotion.enabled || promotion.non_promotable.iter().any(|held| held == status) {
        return None;
    }
    promotion.valid_target()
}
