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

use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;
use opentide_workspace::validate::{CompileCheck, CompileFailure, CompileRule};

use crate::harfanglab;
use crate::json::Json;
use crate::preview;
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::{Context, Owned};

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
        }
    }
    found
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
