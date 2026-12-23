//! Verus: out of scope (rule 3): each answer is one rule's block against one tenant, held row by row by tests.
//!
//! Where production deploys one rule: what the staging cleanup asks of the
//! default branch's tip, and the fold of the workspace a push deploys.

use opentide_compile::Rule;
use opentide_compile::strategy::StatusStrategy;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::state::retire::Answer;

/// Whether *rules* (the default branch's tip, or the workspace a push deploys)
/// route the rule *uuid* to *tenant* of *platform* in a run of the strategies
/// *run*: they hold the rule with a block for the platform
/// whose status maps to a strategy such a run routes to that tenant
/// (`[RELEASE]`: production deploys it there; `[PREVIEW]`: it still targets a
/// `PREVIEW`-only tenant).
///
/// # Errors
///
/// The rule's status maps to no strategy: the caller cannot tell, and fails
/// closed.
pub(crate) fn tip_routes(
    compile: &opentide_compile::Context<'_>,
    rules: &[Rule],
    uuid: &str,
    (platform, tenant): (&str, &str),
    run: &[StatusStrategy],
) -> Answer {
    for rule in rules.iter().filter(|rule| rule.uuid == uuid) {
        let Some(block) = rule.block(platform) else {
            continue;
        };
        let status = opentide_compile::deploy::status(block).unwrap_or_default();
        let strategy = compile
            .statuses
            .strategy(&status)
            .map_err(|_| format!("the {platform} status {status:?} maps to no strategy"))?;
        let tables = opentide_compile::plan::tenants(compile.config, &PlatformKey::new(platform));
        let routed: Vec<_> = tables
            .iter()
            .map(opentide_compile::plan::Tenant::from_config)
            .collect();
        // As the generated pipelines' runs route it: they never pass
        // `--wide`, which would take a rule of any status.
        let reached = opentide_compile::plan::rule_tenants(&routed, block, strategy, run, false);
        if reached.iter().any(|reached| reached.name == tenant) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// [`tip_routes`], over the rules whose block *is* the one asked for as the
/// tenant is sent it, its `[[modifiers]]` applied.
///
/// # Errors
///
/// As [`tip_routes`], a modifier that does not apply to the rule, and what
/// *is* fails with.
pub(crate) fn routes_as(
    compile: &opentide_compile::Context<'_>,
    rules: &[Rule],
    uuid: &str,
    (platform, tenant): (&str, &str),
    run: &[StatusStrategy],
    is: impl Fn(&Rule) -> Answer,
) -> Answer {
    let key = PlatformKey::new(platform);
    let modifiers = opentide_compile::modifiers::of_platform(compile.config, &key);
    let mut held = Vec::new();
    for rule in rules.iter().filter(|rule| rule.uuid == uuid) {
        let sent = opentide_compile::modifiers::rule_for_tenant(modifiers, &key, rule, tenant)
            .map_err(|error| error.to_string())?;
        if sent.block(platform).is_some() && is(&sent)? {
            held.push(rule.clone());
        }
    }
    tip_routes(compile, &held, uuid, (platform, tenant), run)
}

/// Whether *rules* deploy the rule *uuid* to the Sysdig tenant under *name*,
/// as a tuning of it when *tuning*. One to delete is not: its run deletes the
/// rule the shard binds. One whose status maps to no strategy cannot be told,
/// whatever its name.
///
/// # Errors
///
/// As [`routes_as`], and a block its model refuses.
pub(crate) fn routes_sysdig(
    compile: &opentide_compile::Context<'_>,
    rules: &[Rule],
    uuid: &str,
    at: (&str, &str),
    (name, tuning): (&str, bool),
    run: &[StatusStrategy],
) -> Answer {
    routes_as(compile, rules, uuid, at, run, |sent| {
        let status = sent
            .block(at.0)
            .and_then(opentide_compile::deploy::status)
            .unwrap_or_default();
        let strategy = compile
            .statuses
            .strategy(&status)
            .map_err(|_| format!("the {} status {status:?} maps to no strategy", at.0))?;
        if strategy == StatusStrategy::Deletion {
            return Ok(false);
        }
        opentide_compile::sysdig::deployed_name(sent)
            .map(|(held, tunes)| held == name && tunes == tuning)
            .map_err(|error| error.to_string())
    })
}
