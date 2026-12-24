//! The send phase of a run: the plan's header, the sender, and each
//! platform's checklist step as its rules are sent.

use super::verdict::RowStatus;
use std::time::Instant;

use anstyle::Style;
use indexmap::IndexMap;
use opentide_compile::Json as CJson;
use opentide_compile::plan;
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::Environment;
use opentide_workspace::Workspace;
use tokio_util::sync::CancellationToken;

use super::{
    Args, Context, DeployLog, NOT_ATTEMPTED, PERSIST_EXTERNALLY_ENV, Raised, Sender, Stops,
    Unpromote, counts_text,
};
use crate::render::glyphs;
use crate::render::progress::{Step, StepStatus};
use crate::render::text::Text;

/// The plan's header line, then the line of its changes.
pub(super) fn header(
    cx: &Context<'_>,
    runs: &[StatusStrategy],
    platforms: usize,
    tenant_count: usize,
    changes: &[plan::Change],
) {
    let separator = format!(" {} ", glyphs::SEPARATOR);
    // The header is bold throughout, its labels bold and dim.
    let bold_dim = Style::new().bold().dimmed();
    let mut header = Text::styled("Deploy plan", &Style::new().bold());
    header.append(&format!("{separator}strategy "), &bold_dim);
    let strategy_names: Vec<&str> = runs.iter().map(|run| run.name()).collect();
    header.append(&strategy_names.join(" "), &Style::new().bold());
    header.append(
        &format!("{separator}{}", plan::scope_text(platforms, tenant_count)),
        &bold_dim,
    );
    cx.lines.line(&header, false);
    cx.lines.line(
        &Text::styled(&plan::message(changes), &Style::new().dimmed()),
        false,
    );
}

/// A rule no tenant takes was never sent: skipped, with why, never
/// `deployed` (#1653).
pub(super) fn log_unrouted(
    workspace: &Workspace,
    unrouted: &[(String, String, String)],
    log: &mut DeployLog<'_>,
) {
    let index = workspace.index();
    for (platform, uuid, reason) in unrouted {
        let name = index
            .get("rule", uuid)
            .and_then(|object| object.root())
            .map(CJson::from_node)
            .and_then(|data| data.get("name").and_then(CJson::as_str).map(str::to_owned))
            .unwrap_or_else(|| uuid.clone());
        log.unrouted(platform, uuid, &name, reason);
    }
}

/// The run's sender, before it sends anything.
pub(super) fn sender<'s, 'c>(
    args: &'s Args,
    cx: &'s Context<'c>,
    workspace: &'s Workspace,
    compile: &'s opentide_compile::Context<'s>,
    runs: &'s [StatusStrategy],
    (sentinel_warned, tip): (
        &'s std::sync::Mutex<std::collections::HashSet<String>>,
        &'s super::derived::Tip,
    ),
    // What the run shares with every tenant's sender: the Falco and Splunk
    // definitions it deploys, and the records the fold could not fold.
    (definitions, macros, folds): (
        &'s super::super::deploy_definitions::Run,
        &'s super::super::deploy_macros::Run,
        &'s super::fold::Folds,
    ),
) -> Sender<'s, 'c> {
    Sender {
        cx,
        workspace,
        compile,
        runs,
        wide: args.wide,
        tenants: &args.tenants,
        persist: args.persist_state_externally
            || cx
                .env
                .get(PERSIST_EXTERNALLY_ENV)
                .is_some_and(|v| !v.is_empty()),
        failed: false,
        failures: Vec::new(),
        stopped_tenants: Vec::new(),
        warned: false,
        sentinel_warned,
        tip,
        environment: Environment::from_pairs(cx.env.iter()),
        cancel: CancellationToken::new(),
        definitions,
        macros,
        runtime: opentide_connectors::runtime::shared(),
        folds,
    }
}

/// Sends to each platform of `order`, one checklist step each
/// ([`platform_step`]). A platform that stops the run leaves every platform
/// after it skipped, not attempted. The platforms the run deployed to, and
/// the stop with its platform.
pub(super) fn send_all(
    cx: &Context<'_>,
    sender: &mut Sender<'_, '_>,
    order: &IndexMap<String, Vec<String>>,
    found: &super::deploy_retire::Found,
    log: &mut DeployLog<'_>,
    promoted: &mut Unpromote,
) -> (Vec<String>, Option<(String, Raised)>) {
    let total = order.len();
    let mut deployed: Vec<String> = Vec::new();
    let mut failure: Option<(String, Raised)> = None;
    let mut completed = 0;
    let mut steps: Vec<Step> = Vec::new();
    for (system, uuids) in order {
        let (step, sent, halted) = platform_step(sender, system, uuids, found, log, promoted);
        completed += 1;
        cx.lines.step(&step, completed, total);
        steps.push(step);
        if let Some(raised) = halted {
            failure = Some((system.clone(), raised));
            break;
        }
        if sent && deployed_to(sender, log, system) {
            deployed.push(system.clone());
        }
    }
    if let Some((system, _)) = &failure {
        let after = order
            .keys()
            .position(|name| name == system)
            .map_or(order.len(), |at| at + 1);
        for rest in order.keys().skip(after) {
            let mut step = Step::new(rest);
            step.unit = "rule".into();
            step.status = StepStatus::Skipped;
            step.detail = NOT_ATTEMPTED.into();
            completed += 1;
            cx.lines.step(&step, completed, total);
            steps.push(step);
        }
    }
    cx.lines.checklist(&steps);
    (deployed, failure)
}

/// The units of a platform's checklist step: its rules, its retirements and,
/// for Sysdig, the Falco definitions of the run; for Splunk, its search
/// macros.
fn step_units(
    system: &str,
    rules: usize,
    retirements: usize,
    definitions: usize,
    macros: usize,
) -> usize {
    rules
        + retirements
        + if system == crate::commands::deploy_definitions::PLATFORM {
            definitions
        } else if system == crate::commands::deploy_macros::PLATFORM {
            macros
        } else {
            0
        }
}

/// Whether *system*'s step has definitions to deploy: only Sysdig's, and only
/// when the run has any.
fn has_definitions_here(system: &str, any: bool) -> bool {
    system == crate::commands::deploy_definitions::PLATFORM && any
}

/// Whether *system*'s step has Splunk search macros to deploy: only
/// Splunk's, and only when the run has any.
fn has_macros_here(system: &str, any: bool) -> bool {
    system == crate::commands::deploy_macros::PLATFORM && any
}

/// Whether a step goes on to the Splunk macros that left `splunk.toml`: its
/// sends so far were `deployed`, it has macros (*macros_here*) and the run
/// was not *interrupted*.
fn finishes_macros(deployed: &Result<(), Raised>, macros_here: bool, interrupted: bool) -> bool {
    deployed.is_ok() && macros_here && !interrupted
}

/// One platform's checklist step: its rules sent, then the rules whose file
/// is gone retired. The step, whether the platform's sends ran to their
/// end, and the stop of a platform that stops the run (an interrupt).
fn platform_step(
    sender: &mut Sender<'_, '_>,
    system: &str,
    uuids: &[String],
    found: &super::deploy_retire::Found,
    log: &mut DeployLog<'_>,
    promoted: &mut Unpromote,
) -> (Step, bool, Option<Raised>) {
    let mut step = Step::new(system);
    step.unit = "rule".into();
    let retirements: Vec<&super::deploy_retire::Retirement> = found.on(system).collect();
    step.count = Some(step_units(
        system,
        uuids.len(),
        retirements.len(),
        sender.definitions.items.len(),
        sender.macros.items.len(),
    ));
    let step_started = Instant::now();
    let failed_before = sender.failed;
    let mut sent = false;
    let mut halted = None;
    // A platform with no rule may still have definitions to deploy (#3457).
    let definitions_here = has_definitions_here(system, !sender.definitions.is_empty());
    // And a Splunk tenant its search macros (#3554).
    let macros_here = has_macros_here(system, !sender.macros.is_empty());
    let deployed_here = if uuids.is_empty() && !definitions_here && !macros_here {
        Ok(())
    } else {
        sender.platform(system, uuids, log)
    };
    // The rules whose file is gone, once the platform's own are sent.
    let deployed_here = match deployed_here {
        Ok(()) if !retirements.is_empty() && !sender.interrupted() => {
            sender.retire(system, &retirements, log)
        }
        other => other,
    };
    // Then what left `sysdig.toml`'s entries: after the rules, retired ones
    // included, so a definition no rule names any more can go (#3547).
    let deployed_here = match deployed_here {
        Ok(()) if definitions_here && !sender.interrupted() => sender.definitions_finish_all(log),
        other => other,
    };
    // Then the Splunk macros that left `splunk.toml`, after the saved
    // searches (splunk-macros-1.0, "Ordering").
    let deployed_here = if finishes_macros(&deployed_here, macros_here, sender.interrupted()) {
        sender.splunk_macros_finish_all(log)
    } else {
        deployed_here
    };
    // A platform that stopped its own tenants on an interrupt returns:
    // the run stops after it all the same.
    let deployed_here = match deployed_here {
        Ok(()) if sender.interrupted() => Err(Raised::new("interrupted").stopping(Stops::Run)),
        other => other,
    };
    match deployed_here {
        // An interrupt: nothing more is sent.
        Err(raised) if raised.stops == Stops::Run => {
            step.status = StepStatus::Failed;
            log.unreached(None, RowStatus::NotAttempted, NOT_ATTEMPTED);
            step.outcome = Some(counts_text(&log.platform_results(system)));
            halted = Some(raised);
        }
        // The platform could not deploy (its tenants, its plugin): the
        // run fails, its rules not sent are not attempted, and the other
        // platforms go on.
        Err(raised) => {
            let error = raised.error();
            tracing::error!(
                system,
                detail = error.as_str(),
                critical = true,
                "platform_deployment_failed"
            );
            sender.unusable(system, None, &error, None);
            log.unreached(
                Some(system),
                RowStatus::NotAttempted,
                &format!("not attempted: {system} failed"),
            );
            step.status = StepStatus::Failed;
            step.outcome = Some(counts_text(&log.platform_results(system)));
        }
        Ok(()) => {
            sent = true;
            log.settle(system);
            let mine = log.platform_results(system);
            step.outcome = Some(counts_text(&mine));
            step.status = if mine.iter().any(|result| result.status == RowStatus::Failed)
                || (sender.failed && !failed_before)
            {
                StepStatus::Failed
            } else {
                StepStatus::Ok
            };
        }
    }
    // What reached a tenant stays promoted, whatever ends the run next.
    promoted.received(&log.results);
    step.seconds = step_started.elapsed().as_secs_f64();
    (step, sent, halted)
}

/// Whether the run deployed to `system`: a tenant was planned there, and
/// not every one could be used. A platform none of whose tenants could be
/// used deployed nothing.
fn deployed_to(sender: &Sender<'_, '_>, log: &DeployLog<'_>, system: &str) -> bool {
    let planned_on: Vec<Option<&str>> = log
        .planned
        .keys()
        .filter(|(name, _)| name == system)
        .map(|(_, tenant)| tenant.as_deref())
        .collect();
    let unusable = !planned_on.is_empty()
        && planned_on.iter().all(|tenant| {
            sender
                .stopped_tenants
                .iter()
                .any(|(platform, stopped)| platform == system && Some(stopped.as_str()) == *tenant)
        });
    !unusable && !planned_on.is_empty()
}

#[cfg(test)]
mod step_tests {
    use super::{Raised, finishes_macros, has_definitions_here, has_macros_here, step_units};

    #[test]
    fn a_step_finishes_the_macros_only_when_all_three_hold() {
        let failed: Result<(), Raised> = Err(Raised::new("failed"));
        assert!(finishes_macros(&Ok(()), true, false));
        assert!(!finishes_macros(&failed, true, false));
        assert!(!finishes_macros(&Ok(()), false, false));
        assert!(!finishes_macros(&Ok(()), true, true));
    }

    #[test]
    fn a_step_counts_rules_retirements_and_only_sysdigs_definitions() {
        assert_eq!(step_units("sysdig", 2, 3, 4, 50), 9);
        assert_eq!(step_units("elastic", 2, 3, 4, 50), 5);
        assert_eq!(step_units("sysdig", 1, 1, 1, 0), 3);
        assert_eq!(step_units("sysdig", 0, 0, 0, 0), 0);
    }

    #[test]
    fn a_step_counts_only_splunks_macros() {
        assert_eq!(step_units("splunk", 2, 3, 40, 5), 10);
        assert_eq!(step_units("elastic", 2, 3, 40, 5), 5);
        assert!(has_macros_here("splunk", true));
        assert!(!has_macros_here("sysdig", true));
        assert!(!has_macros_here("splunk", false));
    }

    #[test]
    fn only_sysdig_has_definitions_here_and_only_when_the_run_has_any() {
        assert!(has_definitions_here("sysdig", true));
        assert!(!has_definitions_here("elastic", true));
        assert!(!has_definitions_here("sysdig", false));
        assert!(!has_definitions_here("elastic", false));
    }
}
