//! HarfangLab's Sigma rules, each checked by a dry run of its create (harfanglab-1.0 1.45,
//! "Tenant check of a Sigma rule", #4608). A YARA file has no tenant check: a tenant would store
//! it. A YARA rule is left out before anything is sent, and the result says so.
//!
//! Verus: out of scope (rule 3): which rules are sent is the block's one key, held by tests of each kind

use std::collections::BTreeSet;

use opentide_compile::harfanglab::Kind;
use opentide_compile::harfanglab::live_check::SigmaCheck;
use opentide_compile::strategy::RunStrategies;
use opentide_connectors::Environment;
use opentide_connectors::connector::TenantContext;
use opentide_connectors::harfanglab::live_check::SigmaChecks;
use tokio_util::sync::CancellationToken;

use super::{
    Asked, Batch, CheckReport, CommandResult, Context, Early, Reach, Refusals, Status, Streak,
    connect, head, plural, refuse, rejected, rules_with_block, tenant_host, validating, watched,
};
use crate::json::Json;

pub(super) use opentide_connectors::harfanglab::PLATFORM;

/// Takes the YARA rules out of HarfangLab's *batches*, and the tenants with no rule left; how
/// many rules that is, each counted once. 0 on any other platform.
pub(super) fn leave_out_yara(platform: &str, batches: &mut Vec<Batch>) -> usize {
    if platform != PLATFORM {
        return 0;
    }
    let mut left = BTreeSet::new();
    for batch in batches.iter_mut() {
        batch.rules.retain(|sent| {
            let yara = Kind::of(&sent.rule) == Some(Kind::Yara);
            if yara {
                left.insert(sent.rule.uuid.clone());
            }
            !yara
        });
    }
    batches.retain(|batch| !batch.rules.is_empty());
    left.len()
}

/// Why *yara* rules were not checked.
fn unchecked(yara: usize) -> String {
    format!(
        "{} not checked on the tenant: HarfangLab has no dry run of a YARA file. Check them \
         without --live",
        plural(yara, "YARA rule", "YARA rules")
    )
}

/// Says on *result* that *yara* rules were left out, when any was.
pub(super) fn say_unchecked(result: &mut CommandResult, yara: usize) {
    if yara > 0 {
        result.warnings.push(unchecked(yara));
        result
            .data
            .insert("rules_not_checked".into(), Json::from(yara));
    }
}

/// The result of a run whose rules are all YARA: skipped, `supported: false`, nothing sent.
/// Never a pass, and no failure either: the pipeline of a workspace of YARA rules goes on.
pub(super) fn only_yara(runs: &RunStrategies, yara: usize) -> CommandResult {
    let mut result = CommandResult {
        status: Status::Skipped,
        message: Some(unchecked(yara)),
        data: head(Some(PLATFORM)),
        ..CommandResult::default()
    };
    result.data.insert("supported".into(), Json::Bool(false));
    Reach {
        runs,
        tenants: Vec::new(),
    }
    .push_counts(&mut result.data);
    result
        .data
        .insert("rules_not_checked".into(), Json::from(yara));
    result
}

/// Each Sigma rule on every tenant deploy would send it to, one after another: the first one a
/// tenant accepts shows whether it honours the dry run.
pub(super) async fn check(
    batches: &[Batch],
    timeout: f64,
    cx: &Context<'_>,
    compile: &opentide_compile::Context<'_>,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<(), Early> {
    let environment = Environment::from_pairs(cx.env.iter());
    let cancel = CancellationToken::new();
    for batch in batches {
        let tenant = &batch.tenant;
        let host = tenant_host(PLATFORM, tenant);
        let conn = connect(PLATFORM, tenant, timeout, cx, &environment).map_err(Early::from)?;
        let mut checks = SigmaChecks::new(TenantContext {
            tenant: &conn.tenant,
            http: &conn.http,
            cancel: &cancel,
        });
        let mut streak = Streak::new(PLATFORM, &tenant.name, &host, timeout);
        for rule in rules_with_block(batch, PLATFORM) {
            validating(rule, &tenant.name);
            let body = match SigmaCheck::of_rule(compile, rule, &batch.table) {
                Ok(body) => body,
                Err(error) => {
                    let reason = format!("{}: {}", error.code, error.reason);
                    report
                        .checks
                        .push(rejected(PLATFORM, rule, &tenant.name, None, &reason));
                    continue;
                }
            };
            let found = watched(checks.check(&body), &cancel, cx.interrupted).await;
            let asked = Asked {
                platform: PLATFORM,
                rule,
                tenant: &tenant.name,
                label: None,
                timeout,
            };
            match asked.outcome(found, "", &mut streak) {
                Ok(check) => report.checks.push(check),
                // The tenant refused the token: its other rules are not sent, and the next
                // tenant is checked.
                Err(Early::Refused(refused)) => {
                    refuse(refusals, PLATFORM, refused, false);
                    break;
                }
                Err(early) => return Err(early),
            }
        }
        streak.finish().map_err(Early::Unreachable)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A run of YARA rules alone says why nothing was checked, in the shape of a live check.
    #[test]
    fn a_run_of_yara_rules_alone_says_why_in_the_shape_of_a_live_check() {
        let result = only_yara(&Vec::new(), 2);
        assert_eq!(
            result.message.as_deref(),
            Some(
                "2 YARA rules not checked on the tenant: HarfangLab has no dry run of a YARA \
                 file. Check them without --live"
            )
        );
        assert_eq!(
            Json::Object(result.data).to_compact(),
            r#"{"platform":"harfanglab","mode":"live","supported":false,"strategies":[],"queries_validated":0,"queries_per_tenant":{},"rules_not_checked":2}"#
        );
    }
}
