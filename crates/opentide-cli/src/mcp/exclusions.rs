//! `list_exclusions` and `explain_exclusions`: what `opentide exclusions
//! list` and `explain` answer ([`crate::commands::exclusions`]), from the
//! workspace alone.
//!
//! Verus: out of scope (rule 4): reads the tool's arguments and hands the workspace to the commands' rows

use opentide_compile::Owned;
use opentide_workspace::Workspace;

use super::args::Args;
use super::catalog;
use super::tools::Context;
use crate::commands::exclusions::{Filters, entries, explanation};
use crate::commands::exclusions_hygiene::{judged_by, records};
use crate::json::{Json, Object};

/// The workspace and what judges its exclusions today, or the answer that
/// says why nothing does.
fn open(context: &Context<'_>) -> Result<Result<(Workspace, Owned), Json>, String> {
    let workspace = catalog::require(context)?;
    Ok(judged_by(&workspace, jiff::Timestamp::now())
        .map(|owned| (workspace, owned))
        .map_err(|(code, message)| failure(&code, &message)))
}

/// A failed answer as data.
fn failure(code: &str, message: &str) -> Json {
    Json::object([("error", Json::str(message)), ("code", Json::str(code))])
}

/// `list_exclusions`.
pub fn list(args: &Args, context: &Context<'_>) -> Result<Json, String> {
    let text = |name: &str| {
        args.string(name, "")
            .map(|value| (!value.is_empty()).then_some(value))
    };
    let expiring = args
        .optional_count("expiring")?
        .map(|days| i32::try_from(days).unwrap_or(i32::MAX));
    let filters = Filters {
        expiring,
        expired: args.boolean("expired", false)?,
        tenant: text("tenant")?,
        rule: text("rule")?,
        owner: text("owner")?,
    };
    if filters.expired && filters.expiring.is_some() {
        return Err("`expired` and `expiring` cannot be combined: give one".to_owned());
    }
    let (workspace, owned) = match open(context)? {
        Ok(opened) => opened,
        Err(answer) => return Ok(answer),
    };
    let records = match records(workspace.root()) {
        Ok(records) => records,
        Err(message) => {
            return Ok(failure(
                opentide_core::codes::EXCLUSION_STATE_UNREADABLE,
                &message,
            ));
        }
    };
    let mut warnings = Vec::new();
    let rows = entries(&workspace, &owned, &records, &filters, &mut warnings);
    Ok(Json::object([
        ("exclusions", Json::Array(rows)),
        (
            "warnings",
            Json::Array(warnings.into_iter().map(Json::Str).collect()),
        ),
    ]))
}

/// `explain_exclusions`.
pub fn explain(args: &Args, context: &Context<'_>) -> Result<Json, String> {
    let rule = args.required("rule")?;
    let tenant = args.required("tenant")?;
    let platform = args.string("platform", "")?;
    let only = (!platform.is_empty()).then_some(platform.as_str());
    let (workspace, owned) = match open(context)? {
        Ok(opened) => opened,
        Err(answer) => return Ok(answer),
    };
    Ok(
        match explanation(&workspace, &owned, &rule, &tenant, only) {
            Ok(found) => Json::Object(found.data(&tenant).into_iter().collect::<Object>()),
            Err(refused) => failure(refused.code, &refused.message),
        },
    )
}
