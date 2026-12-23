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

use indexmap::IndexMap;
use opentide_core::codes;
use opentide_kql::filters;
use opentide_schema::configuration::exclusions::WorkspaceExclusions;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;
use opentide_workspace::validate::backtest::BacktestFinding;
use opentide_workspace::validate::{CompileCheck, CompileFailure, CompileRule, ExclusionFailure};

use crate::exclusions;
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
            .iter()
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
        rules
            .iter()
            .zip(&compiled)
            .map(|(rule, compiled)| {
                let mut found = failures(&cx, rule, enabled);
                if let Some(error) = clashes.remove(&compiled.uuid) {
                    found.push(failure(harfanglab::PLATFORM, error));
                    // By identifier, as the findings are reported.
                    found.sort_by(|a, b| a.platform.cmp(&b.platform));
                }
                found
            })
            .collect()
    }

    fn reference_date(&self, ws: &Workspace) -> Option<jiff::civil::Date> {
        crate::git::head_date(ws.root(), &|name| std::env::var(name).ok())
    }

    fn exclusions(
        &self,
        ws: &Workspace,
        rules: &[CompileRule<'_>],
        today: jiff::civil::Date,
    ) -> Vec<Vec<ExclusionFailure>> {
        let file = &ws.configuration().resolved.exclusions;
        rules
            .iter()
            .map(|rule| {
                let rule = Rule::new(rule.root, Some(rule.path.to_string_lossy().into_owned()));
                [PlatformId::Sentinel, PlatformId::MicrosoftDefender]
                    .into_iter()
                    .flat_map(|platform| exclusion_failures(&rule, platform, today, file))
                    .collect()
            })
            .collect()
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

/// What only the compiled query shows of the exclusions of `rule`'s
/// `platform` block on `today`: a `raw` that is no filter, a `let` the query
/// declares, or a compiled query the language check refuses. A block whose
/// exclusions do not read is the model's finding.
fn exclusion_failures(
    rule: &Rule,
    platform: PlatformId,
    today: jiff::civil::Date,
    file: &WorkspaceExclusions,
) -> Vec<ExclusionFailure> {
    let Some(block) = rule.block(platform.as_str()) else {
        return Vec::new();
    };
    let written = block.get("exclusions").filter(|written| !written.is_null());
    // A faulty file is the `configuration` check's finding.
    let shared: Vec<Exclusion> =
        exclusions::targeting(file, &rule.uuid, Some(block), platform.as_str())
            .unwrap_or_default()
            .into_iter()
            .map(|entry| entry.exclusion)
            .collect();
    if written.is_none() && shared.is_empty() {
        return Vec::new();
    }
    let (Ok(entries), Some(base)) = (
        exclusions::read(written, platform),
        block.get("query").and_then(Json::as_str),
    ) else {
        return Vec::new();
    };
    let at = |index: Option<usize>, key: &str| {
        let mut path = vec![
            "configurations".to_owned(),
            platform.as_str().to_owned(),
            "exclusions".to_owned(),
        ];
        if let Some(index) = index {
            path.push(index.to_string());
            // The key the file writes, so the finding is on its line.
            let legacy = key == "raw"
                && matches!(written, Some(Json::Array(items))
                    if items.get(index).is_some_and(|item| item.get("query").is_some()));
            path.push(if legacy { "query" } else { key }.to_owned());
        }
        path
    };
    let declared = filters::declared_lets(base);
    let mut found = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if let Some(fault) = entry.raw.as_deref().and_then(filters::filter_fault) {
            found.push(ExclusionFailure {
                code: codes::EXCLUSION_NOT_A_FILTER,
                message: format!("exclusion `{}`: `raw` {fault}", entry.name),
                field_path: at(Some(index), "raw"),
            });
        }
        for (name, _) in entry.r#let.iter().flatten() {
            if declared.contains(name) {
                found.push(ExclusionFailure {
                    code: codes::EXCLUSION_LET,
                    message: format!(
                        "exclusion `{}`: the query already declares `let` {name}",
                        entry.name
                    ),
                    field_path: at(Some(index), "let"),
                });
            }
        }
    }
    if !found.is_empty() {
        return found;
    }
    // Every tenant an entry names, and one none names.
    let mut tenants: BTreeSet<&str> = entries
        .iter()
        .chain(&shared)
        .flat_map(|entry| entry.tenants.iter().flatten())
        .map(String::as_str)
        .collect();
    tenants.insert(preview::PREVIEW_TENANT);
    // One finding per fault, with the tenants that meet it.
    let mut faults: IndexMap<(Option<usize>, String), Vec<&str>> = IndexMap::new();
    for tenant in tenants {
        let Err(refused) =
            exclusions::compile_with(base, &entries, &shared, platform, tenant, today)
        else {
            continue;
        };
        for finding in refused {
            if finding.code == codes::EXCLUSION_QUERY {
                let met = faults.entry((finding.index, finding.message)).or_default();
                if tenant != preview::PREVIEW_TENANT {
                    met.push(tenant);
                }
            }
        }
    }
    found.extend(faults.into_iter().map(|((index, message), tenants)| {
        let scope = if tenants.is_empty() {
            String::new()
        } else {
            format!(" (tenant {})", tenants.join(", "))
        };
        ExclusionFailure {
            code: codes::EXCLUSION_QUERY,
            message: format!("{message}{scope}"),
            field_path: at(index, "raw"),
        }
    }));
    found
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
pub fn failures(
    cx: &Context<'_>,
    rule: &CompileRule<'_>,
    enabled: &BTreeSet<String>,
) -> Vec<CompileFailure> {
    let compiled = Rule::new(rule.root, Some(rule.path.to_string_lossy().into_owned()));
    let mut platforms: Vec<PlatformId> = preview::offline()
        .into_iter()
        .filter(|platform| enabled.contains(platform.as_str()))
        .collect();
    // By identifier, as the findings are reported.
    platforms.sort_unstable_by_key(|platform| platform.as_str());
    let mut found = Vec::new();
    for platform in platforms {
        if !deploys(cx, compiled.block(platform.as_str())) {
            continue;
        }
        if let Some(Err(error)) = preview::compile_offline(cx, platform, &compiled) {
            found.push(failure(platform.as_str(), error));
        } else if platform == PlatformId::Sysdig {
            found.extend(sysdig_policies(cx, &compiled));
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
