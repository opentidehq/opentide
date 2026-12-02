//! `opentide generate extract sentinel` (UC-4.4e, #834): the analytics rules
//! of each Sentinel tenant, listed through the connectors' ARM client
//! ([`opentide_connectors::sentinel::Sentinel::list`]), and written as
//! opentide rule files under `Imported/`. The conversion of a listed rule to
//! the file's text is `opentide_connectors::extract::sentinel` (#1954); this
//! module lists, writes the files and reports.

use std::time::Instant;

use opentide_connectors::Environment;
use opentide_connectors::connector::TenantContext;
use opentide_connectors::extract::plan;
use opentide_connectors::extract::sentinel;
use opentide_connectors::sentinel::Sentinel;
use tokio_util::sync::CancellationToken;

use super::{
    Context, MICROSOFT_LIST_TIMEOUT, Outcome, Skipped, block_on, carry_out, configured, report,
    tenant,
};

const SENTINEL: &str = sentinel::PLATFORM;

// ------------------------------------------------------------------ the run

/// `opentide generate extract sentinel`.
pub fn sentinel(cx: &Context<'_>) -> super::Report {
    sentinel_with(cx, &Sentinel::new())
}

/// The run on `connector`: a test fixes its request ids.
pub fn sentinel_with(cx: &Context<'_>, connector: &Sentinel) -> super::Report {
    if let Some(refused) = super::config_refusal(SENTINEL, cx) {
        return refused;
    }
    let started = Instant::now();
    let mut written = 0;
    let outcome = run(cx, connector, &mut written);
    report(SENTINEL, started, written, outcome)
}

fn run(cx: &Context<'_>, connector: &Sentinel, written_count: &mut usize) -> Outcome {
    let (tenants, root) = configured(cx, SENTINEL)?;
    super::super::query::log_unset(&tenants, cx.env, "an extract");
    if tenants.is_empty() {
        tracing::error!(
            detail = "You must first have Sentinel tenants configured to initiate the import",
            advice = "run 'opentide setup platforms --sentinel'",
            critical = true,
            "sentinel_tenants_not_configured"
        );
        return Err("No Sentinel tenants are configured".into());
    }
    let environment = Environment::from_pairs(cx.env.iter());
    let destination = cx.cwd.join("Imported");
    // Display names are not unique in Sentinel; never overwrite a file from this run.
    let mut written: Vec<String> = Vec::new();
    let mut skipped = Skipped::new("sentinel_import_rule_skipped");
    for configured in &tenants {
        let (tenant, http) = tenant(
            SENTINEL,
            configured,
            MICROSOFT_LIST_TIMEOUT,
            &environment,
            cx.proxy,
        )?;
        let rules = block_on(async {
            let cancel = CancellationToken::new();
            let context = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            connector.list(context).await
        })?
        .map_err(|error| error.to_string())?
        .map_err(|error| error.to_string())?;
        let plan = plan::sentinel(&rules, &configured.name, &mut written);
        carry_out(plan.items, &mut skipped, &destination, &root, written_count)?;
    }
    Ok(skipped.into_keys())
}
