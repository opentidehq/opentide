//! Where each selected rule is measured (`specs/backtest.md`, Rules and
//! tenants):
//!
//! - a block whose status maps to `PREVIEW`, `RELEASE` or `UNIVERSAL` is
//!   measured on the tenants its `RELEASE` deploy reaches, as released: the
//!   budget protects the production queue, and a rule in `DEVELOPMENT` is on
//!   its way there. `--as-deployed` asks the other question: the tenants and
//!   the block as the rule's own status deploys it;
//! - `INERT` produces no result;
//! - `DISABLEMENT` and `DELETION`, and a deleted file, are retired:
//!   `skipped` (`retired`);
//! - `--tenant` narrows the tenants and never adds one a rule does not
//!   deploy to.
//!
//! The routing is the deploy's (`opentide_compile::plan::rule_tenants`), so a
//! tenant that is `manual` is reached only by a rule that lists it. Each
//! reached tenant's block is the one the deploy sends it, after the
//! platform's `[[modifiers]]` (`modifiers::rule_for_tenant`), and the
//! schedule and alert model are extracted from that block with the tenant's
//! `setup`.

use opentide_compile::backtest::RuleRef;
use opentide_compile::backtest::extract::{self, Extracted, Unsupported};
use opentide_compile::plan::{self, Tenant as PlanTenant};
use opentide_compile::strategy::{self, StatusStrategy};
use opentide_compile::{Json, Owned, deploy, modifiers};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_workspace::Workspace;

use super::select::{Candidate, Change};
use super::{Args, COMMAND};
use crate::commands::Report;
use crate::commands::result::ExitCode;
use crate::envelope::{Failure, code};

/// What a rule on a tenant is for.
#[derive(Clone, Debug)]
pub enum Disposition {
    /// It is measured: what its block says about when it runs and what it
    /// raises, or why there is no backtest of it.
    Measure(Box<Result<Extracted, Unsupported>>),
    /// The change retires it: `skipped` (`retired`).
    Retired,
    /// The tenant's modifiers cannot apply to the rule, so there is no block
    /// to measure.
    Invalid(String),
}

/// One rule block on one tenant.
#[derive(Clone, Debug)]
pub struct Entry {
    /// The index of the selected rule file it comes from
    /// ([`Selected::rules`](super::select::Selected::rules)).
    pub candidate: usize,
    /// The rule.
    pub rule: RuleRef,
    /// The platform.
    pub platform: PlatformId,
    /// The tenant's name.
    pub tenant: String,
    /// The block's own status.
    pub status: String,
    /// The strategy that status maps to.
    pub strategy: StatusStrategy,
    /// The strategy the tenant is reached under: `RELEASE` for a rule measured
    /// as released, the rule's own for `--as-deployed`.
    pub reached_as: StatusStrategy,
    /// How the change touched the rule's file.
    pub change: Change,
    /// What it is for.
    pub disposition: Disposition,
}

/// A block that reaches no tenant, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unrouted {
    /// The rule.
    pub rule: RuleRef,
    /// The platform.
    pub platform: PlatformId,
    /// The block's status.
    pub status: String,
    /// Why, in the deploy's words (`plan::unrouted_reason`).
    pub reason: String,
}

/// A block whose status maps to `INERT`: no result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inert {
    /// The rule.
    pub rule: RuleRef,
    /// The platform.
    pub platform: PlatformId,
    /// The block's status.
    pub status: String,
}

/// Where the selected rules are measured.
#[derive(Debug, Default)]
pub struct Routed {
    /// One per rule block and tenant, in the rules' path order.
    pub entries: Vec<Entry>,
    /// Blocks that reach no tenant.
    pub unrouted: Vec<Unrouted>,
    /// Blocks that are inert.
    pub inert: Vec<Inert>,
}

/// The strategies a deploy runs under, for the tenants that accept them.
const RUNS: [StatusStrategy; 2] = [StatusStrategy::Preview, StatusStrategy::Release];

/// `--tenant` names that no platform in scope configures: a typo would
/// otherwise measure nothing and pass.
///
/// # Errors
///
/// The usage error (exit 2, `--tenant`) naming the first unknown tenant and
/// the configured ones.
pub fn check_tenants(args: &Args, owned: &Owned) -> Result<(), Box<Report>> {
    let configured: Vec<&str> = PlatformId::ALL
        .into_iter()
        .filter(|platform| {
            args.platforms.is_empty() || args.platforms.iter().any(|n| n == platform.as_str())
        })
        .flat_map(|platform| owned.config.tenants(platform.as_str()))
        .map(|tenant| tenant.name.as_str())
        .collect();
    let Some(unknown) = args
        .tenants
        .iter()
        .find(|name| !configured.contains(&name.as_str()))
    else {
        return Ok(());
    };
    let mut failure = Failure::new(
        code::USAGE_INVALID_VALUE,
        format!(
            "no tenant named {unknown:?} on the platforms in scope; configured: {}",
            if configured.is_empty() {
                "none".to_owned()
            } else {
                configured.join(", ")
            }
        ),
    );
    failure.argument = Some("--tenant".to_owned());
    Err(Box::new(Report::failed(COMMAND, ExitCode::Usage, failure)))
}

/// Routes `rules` to tenants.
pub fn route(args: &Args, workspace: &Workspace, owned: &Owned, rules: &[Candidate]) -> Routed {
    let cx = owned.context(workspace.index());
    let mut routed = Routed::default();
    for (index, candidate) in rules.iter().enumerate() {
        let Some(rule) = candidate.rule() else {
            continue;
        };
        let reference = RuleRef {
            uuid: rule.uuid.clone(),
            name: rule.name.clone(),
            path: candidate.path.clone(),
        };
        // The blocks of the head, and the base's where the change edits the
        // file: a block the head dropped retires the rule on the tenants it
        // deployed to, and so does a tenant the head's block no longer
        // reaches (`specs/backtest.md` 1.5, "Adopting the gate").
        let base = candidate.head.as_ref().and(candidate.base.as_ref());
        for platform in PlatformId::ALL {
            if !args.platforms.is_empty()
                && !args.platforms.iter().any(|name| name == platform.as_str())
            {
                continue;
            }
            let before = base.and_then(|base| base.block(platform.as_str()));
            let Some(block) = rule.block(platform.as_str()) else {
                // dropped by the head (a deleted file's rule is the base's
                // own, and every block is routed as retired)
                if let Some(before) = before {
                    route_dropped(
                        args,
                        &cx,
                        (index, candidate),
                        &reference,
                        (platform, before),
                        &mut routed,
                    );
                }
                continue;
            };
            route_block(
                args,
                &cx,
                (index, candidate),
                &reference,
                (platform, block, before),
                &mut routed,
            );
        }
    }
    routed
}

/// Routes one block.
fn route_block(
    args: &Args,
    cx: &opentide_compile::Context<'_>,
    (index, candidate): (usize, &Candidate),
    rule: &RuleRef,
    (platform, block, before): (PlatformId, &Json, Option<&Json>),
    routed: &mut Routed,
) {
    let key = PlatformKey::from(platform);
    let status = deploy::status(block).unwrap_or_default();
    let tables = plan::tenants(cx.config, &key);
    let tenants: Vec<PlanTenant> = tables.iter().map(PlanTenant::from_config).collect();
    let strategy = match cx.statuses.strategy(&status) {
        Ok(strategy) => strategy,
        Err(error) => {
            routed.unrouted.push(Unrouted {
                rule: rule.clone(),
                platform,
                status,
                reason: match error {
                    strategy::StatusError::Invalid(message) => message,
                    other @ strategy::StatusError::Unknown(_) => other.to_string(),
                },
            });
            return;
        }
    };
    let deleted = candidate.change == Change::Deleted;
    let retired = deleted
        || matches!(
            strategy,
            StatusStrategy::Disablement | StatusStrategy::Deletion
        );
    if strategy == StatusStrategy::Inert && !deleted {
        routed.inert.push(Inert {
            rule: rule.clone(),
            platform,
            status,
        });
        return;
    }
    // The strategy the tenants are asked under, and the runs they accept.
    let (reached_as, runs, wide): (StatusStrategy, &[StatusStrategy], bool) = if retired {
        (strategy, &RUNS, true)
    } else if args.as_deployed {
        (strategy, &RUNS, false)
    } else {
        (StatusStrategy::Release, &[StatusStrategy::Release], false)
    };
    let reached = plan::rule_tenants(&tenants, block, reached_as, runs, wide);
    // The tenants the base's block reached and the head's no longer does (its
    // `tenants` list changed): the change retires the rule on them.
    if let Some(before) = before.filter(|_| !retired) {
        let lost: Vec<&PlanTenant> = plan::rule_tenants(&tenants, before, reached_as, runs, wide)
            .into_iter()
            .filter(|tenant| !reached.iter().any(|kept| kept.name == tenant.name))
            .collect();
        let dropped = Dropped {
            args,
            candidate: (index, candidate),
            rule,
            platform,
            status: deploy::status(before).unwrap_or_default(),
            strategy,
            reached_as,
        };
        dropped.retire(&lost, routed);
    }
    if reached.is_empty() {
        routed.unrouted.push(Unrouted {
            rule: rule.clone(),
            platform,
            status: status.clone(),
            reason: plan::unrouted_reason(
                platform.as_str(),
                &tenants,
                block,
                &status,
                reached_as,
                runs,
                wide,
            ),
        });
        return;
    }
    let modifiers = modifiers::of_platform(cx.config, &key);
    for tenant in reached {
        if !args.tenants.is_empty() && !args.tenants.contains(&tenant.name) {
            continue;
        }
        let disposition = if retired {
            Disposition::Retired
        } else {
            let setup = tables
                .iter()
                .find(|table| table.name == tenant.name)
                .map_or(Json::Null, |table| table.setup.clone());
            measured(modifiers, &key, candidate, platform, &tenant.name, &setup)
        };
        routed.entries.push(Entry {
            candidate: index,
            rule: rule.clone(),
            platform,
            tenant: tenant.name.clone(),
            status: status.clone(),
            strategy,
            reached_as,
            change: candidate.change,
            disposition,
        });
    }
}

/// A tenant a change stops a rule from running on.
struct Dropped<'a> {
    args: &'a Args,
    candidate: (usize, &'a Candidate),
    rule: &'a RuleRef,
    platform: PlatformId,
    status: String,
    strategy: StatusStrategy,
    reached_as: StatusStrategy,
}

impl Dropped<'_> {
    /// One `retired` entry for each of `tenants` the run selects.
    fn retire(&self, tenants: &[&PlanTenant], routed: &mut Routed) {
        for tenant in tenants {
            if !self.args.tenants.is_empty() && !self.args.tenants.contains(&tenant.name) {
                continue;
            }
            routed.entries.push(Entry {
                candidate: self.candidate.0,
                rule: self.rule.clone(),
                platform: self.platform,
                tenant: tenant.name.clone(),
                status: self.status.clone(),
                strategy: self.strategy,
                reached_as: self.reached_as,
                change: self.candidate.1.change,
                disposition: Disposition::Retired,
            });
        }
    }
}

/// Routes a block the head dropped: the tenants the base deployed it to are
/// retired (`skipped`, `retired`), measured nothing.
fn route_dropped(
    args: &Args,
    cx: &opentide_compile::Context<'_>,
    (index, candidate): (usize, &Candidate),
    rule: &RuleRef,
    (platform, block): (PlatformId, &Json),
    routed: &mut Routed,
) {
    let key = PlatformKey::from(platform);
    let status = deploy::status(block).unwrap_or_default();
    // A block that deployed nowhere (an inert or unreadable status) is no
    // tenant's loss.
    let Ok(strategy) = cx.statuses.strategy(&status) else {
        return;
    };
    if strategy == StatusStrategy::Inert {
        return;
    }
    let tables = plan::tenants(cx.config, &key);
    let tenants: Vec<PlanTenant> = tables.iter().map(PlanTenant::from_config).collect();
    // As a retired block is routed: the tenants its own status deployed to.
    let reached = plan::rule_tenants(&tenants, block, strategy, &RUNS, true);
    Dropped {
        args,
        candidate: (index, candidate),
        rule,
        platform,
        status,
        strategy,
        reached_as: strategy,
    }
    .retire(&reached, routed);
}

/// The schedule and alert model of the candidate's block as the deploy sends
/// it to `tenant`.
fn measured(
    modifiers: &modifiers::Modifiers,
    key: &PlatformKey,
    candidate: &Candidate,
    platform: PlatformId,
    tenant: &str,
    setup: &Json,
) -> Disposition {
    let Some(rule) = candidate.head.as_ref() else {
        return Disposition::Retired;
    };
    match modifiers::rule_for_tenant(modifiers, key, rule, tenant) {
        Err(error) => Disposition::Invalid(error.reason),
        Ok(sent) => {
            let block = sent.block(platform.as_str()).cloned().unwrap_or(Json::Null);
            Disposition::Measure(Box::new(extract::extract(platform, &block, setup)))
        }
    }
}
