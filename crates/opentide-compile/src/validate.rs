//! `validate`'s compile check (#660; UC-2.2, #817):
//! what a deploy would compile must compile.
//!
//! A platform's compiler has requirements its schema does not state (Sentinel
//! builds no alert rule without `grouping.alert`). Rather than restate them,
//! `validate` runs the offline compiler `deploy --dry-run` runs
//! ([`preview::compile_offline`]) on each rule whose block's status deploys,
//! for each enabled platform that has one, and reports its error with the
//! same code, reason and hint. [`Compilers`] is the
//! [`CompileCheck`] the host passes to `opentide-workspace`'s `validate`,
//! which sits below this crate.

use std::collections::{BTreeSet, HashMap};

use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;
use opentide_workspace::validate::backtest::BacktestFinding;
use opentide_workspace::validate::{CompileCheck, CompileFailure, CompileRule};
use rayon::prelude::*;

use crate::harfanglab;
use crate::json::Json;
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::{Context, Owned};
use crate::{plan, preview};

/// The strategies whose rules a deploy compiles: an
/// inert rule is never sent, and a deleted one is removed by its vendor id.
const COMPILED: [StatusStrategy; 4] = [
    StatusStrategy::Preview,
    StatusStrategy::Release,
    StatusStrategy::Universal,
    StatusStrategy::Disablement,
];

/// git's own variables (`GIT_DIR`, `safe.directory` through `GIT_CONFIG_*`), which place the
/// checkout [`CompileCheck::reference_date`] reads: the trait is given no environment of the run.
#[expect(
    clippy::disallowed_methods,
    reason = "git places the checkout by the process's variables, as `RootOptions::from_env` does the workspace"
)]
fn process_env(name: &str) -> Option<String> {
    std::env::var(name).ok()
}

/// The platforms' offline compilers, as `validate`'s compile check.
#[derive(Debug, Clone, Copy, Default)]
pub struct Compilers;

impl CompileCheck for Compilers {
    fn check(
        &self,
        ws: &Workspace,
        rules: &[CompileRule<'_>],
        enabled: &BTreeSet<String>,
    ) -> Vec<Vec<CompileFailure>> {
        // A configuration that does not load is the `configuration` check's
        // finding (`validate --check configuration`), which names the file and
        // the key; no rule is compiled against it.
        let Ok(owned) = Owned::new(&Vocabularies::bundled(), &ws.configuration().resolved) else {
            return rules.iter().map(|_| Vec::new()).collect();
        };
        // The tenants' policy types, where a snapshot gives them
        // (`sysdig_policy_required` is silent without one).
        let owned = owned.with_sysdig_policy_types(
            opentide_workspace::catalogs::sysdig::policy_types(ws.fs().as_ref(), ws.root()),
        );
        let cx = owned.context(ws.index());
        // Two HarfangLab rules of one YARA name refuse together (#3267): a
        // finding only a pass over all of the rules gives.
        let compiled: Vec<Rule> = rules
            .par_iter()
            .map(|rule| Rule::new(rule.root, Some(rule.path.to_string_lossy().into_owned())))
            .collect();
        let mut clashes = if enabled.contains(harfanglab::PLATFORM) {
            harfanglab::yara_name_clashes(
                &cx,
                compiled
                    .iter()
                    .filter(|rule| deploys(&cx, rule.block(harfanglab::PLATFORM))),
            )
        } else {
            HashMap::new()
        };
        // On every core, as `validate`'s other checks of an object are.
        let mut found: Vec<Vec<CompileFailure>> = compiled
            .par_iter()
            .map(|rule| failures(&cx, rule, enabled))
            .collect();
        for (rule, found) in compiled.iter().zip(&mut found) {
            if let Some(error) = clashes.remove(&rule.uuid) {
                found.push(failure(harfanglab::PLATFORM, error));
                // By identifier, as the findings are reported.
                found.sort_by(|a, b| a.platform.cmp(&b.platform));
            }
        }
        found
    }

    fn reference_date(&self, ws: &Workspace) -> Option<jiff::civil::Date> {
        crate::git::head_date(ws.root(), &process_env)
    }

    fn backtest(
        &self,
        ws: &Workspace,
        config: &opentide_schema::configuration::backtest::BacktestConfig,
        today: jiff::civil::Date,
    ) -> Vec<BacktestFinding> {
        Self::backtest_findings(ws, config, today)
    }
}

impl Compilers {
    /// The catalogue checks of `backtest.toml` ([`crate::backtest::catalogue`]).
    fn backtest_findings(
        ws: &Workspace,
        config: &opentide_schema::configuration::backtest::BacktestConfig,
        today: jiff::civil::Date,
    ) -> Vec<BacktestFinding> {
        // A configuration that does not load is the `configuration` check's
        // finding; nothing is resolved against it.
        let Ok(owned) = Owned::new(&Vocabularies::bundled(), &ws.configuration().resolved) else {
            return Vec::new();
        };
        let cx = owned.context(ws.index());
        crate::backtest::catalogue::check_with(config, today, || {
            crate::backtest::catalogue::Catalogue::of_workspace(&cx)
        })
        .findings
    }
}

/// `error` of `platform`, as a finding.
fn failure(platform: &str, error: CompileError) -> CompileFailure {
    CompileFailure {
        platform: platform.to_owned(),
        code: error.code.as_str().to_owned(),
        message: error.reason,
        hint: error.hint,
        field_path: error.field,
    }
}

/// The failures of one rule, by platform name.
fn failures(cx: &Context<'_>, rule: &Rule, enabled: &BTreeSet<String>) -> Vec<CompileFailure> {
    let mut platforms: Vec<PlatformId> = preview::offline()
        .into_iter()
        .filter(|platform| enabled.contains(platform.as_str()))
        .collect();
    // By identifier, as the findings are reported.
    platforms.sort_unstable_by_key(|platform| platform.as_str());
    let mut found = Vec::new();
    for platform in platforms {
        if !deploys(cx, rule.block(platform.as_str())) {
            continue;
        }
        if let Some(Err(error)) = preview::compile_offline(cx, platform, rule) {
            found.push(failure(platform.as_str(), error));
        } else if platform == PlatformId::Sysdig {
            found.extend(sysdig_policies(cx, rule));
        }
    }
    found
}

/// sysdig-1.1, Requirements: with a tenant configured, each new rule's
/// policies are resolved on every tenant it reaches (as a deploy of its
/// status routes it, [`plan::rule_tenants`]), with that tenant's modifiers,
/// and a rule that would join none is `sysdig_policy_required`, once per
/// such tenant, where the tenant's snapshot gives the policy types. The
/// offline compile has no tenant, and a tenant without a snapshot has no
/// types to say: both stay silent.
fn sysdig_policies(cx: &Context<'_>, rule: &Rule) -> Vec<CompileFailure> {
    let key = PlatformKey::from(PlatformId::Sysdig);
    let Some(block) = rule.block(PlatformId::Sysdig.as_str()) else {
        return Vec::new();
    };
    let Ok(strategy) = crate::sysdig::strategy(cx, rule) else {
        return Vec::new();
    };
    let tenants: Vec<plan::Tenant> = plan::tenants(cx.config, &key)
        .iter()
        .map(plan::Tenant::from_config)
        .collect();
    plan::rule_tenants(&tenants, block, strategy, &[strategy], false)
        .into_iter()
        .filter_map(|tenant| {
            let table = crate::deploy::tenant(cx, &key, &tenant.name)?;
            let sent = crate::modifiers::rule_for_tenant(
                crate::modifiers::of_platform(cx.config, &key),
                &key,
                rule,
                &tenant.name,
            )
            .ok()?;
            // Asked only once the offline compile passed, so the block's
            // own faults are not met again here: only `sysdig_policy_required`.
            crate::sysdig::policies_required(cx, &sent, table)
                .err()
                .map(|error| failure(PlatformId::Sysdig.as_str(), error))
        })
        .collect()
}

/// Whether a deploy compiles `block`: a mapping whose status
/// maps to a compiled strategy. An unknown status is the schema's finding.
fn deploys(cx: &Context<'_>, block: Option<&Json>) -> bool {
    let Some(Json::Object(block)) = block else {
        return false;
    };
    let Some(status) = block.get("status").and_then(crate::deploy::status_text) else {
        return false;
    };
    cx.statuses
        .strategy(&status)
        .is_ok_and(|strategy| COMPILED.contains(&strategy))
}
