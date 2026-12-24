//! Carbon Black Cloud: the watchlist report a deploy creates on one tenant
//! for a rule: the body of the watchlist report request.
//!
//! What else a deploy does depends on what the org already holds (a report
//! of the same title is updated in place, its IOCs replaced or removed), so
//! the body compiled is the one sent when the report does not exist yet: the
//! rule's IOC in a new report, or nothing for a rule to retire. The
//! report is stamped with the time it is built; `timestamp` is that time.

use opentide_schema::objects::platform::carbon_black::CarbonBlackConfig;
use opentide_schema::platforms::PlatformId;

use crate::Context;
use crate::config::Tenant;
use crate::deploy::{self, Write};
use crate::json::{Json, Object};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};

/// The platform's key under `configurations`.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::CarbonBlackCloud.as_str();

/// The platform's display name, in messages.
pub const DISPLAY: &str = "Carbon Black Cloud";

/// Carbon Black's severity of an opentide severity (`SEVERITY_MAPPING`).
fn severity(name: &str) -> Result<i64, CompileError> {
    Ok(match name {
        "Informational" => 1,
        "Low" => 3,
        "Medium" => 6,
        "High" => 8,
        "Critical" => 10,
        other => return Err(CompileError::failed(DISPLAY, &format!("{other:?}"))),
    })
}

/// What a deploy does with a rule's report on one tenant: its IOC's query,
/// the report's fields, the watchlist, and whether the status deploys or
/// retires it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    /// The rule's UUID, its IOC's id.
    pub uuid: String,
    /// The rule's name, trimmed: its report's title. Each rule is its own
    /// report (platform-carbon-black-cloud 1.4, #3619).
    pub name: String,
    /// The rule's description, trimmed.
    pub description: String,
    /// The block's query, new lines as spaces.
    pub query: String,
    /// `true` unless the status disables or deletes the rule.
    pub deployment: bool,
    /// The status, the detection model and its techniques, the block's tags.
    pub tags: Vec<String>,
    /// The report's severity.
    pub severity: i64,
    /// The block's watchlist, else the tenant's.
    pub watchlist: String,
}

/// The report `rule` deploys on `tenant`, or `None` for a block with no
/// query: such a rule is skipped.
///
/// The block is read by `CarbonBlackConfig`, the model `opentide validate`
/// checks it with (#1951): a block the model refuses fails with
/// `compile_failed` at the field it names.
pub fn report(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
) -> Result<Option<Report>, CompileError> {
    let Some(written) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
        return Ok(None);
    };
    // A block with no query is skipped, whatever else it says; `validate`
    // reports it.
    if written
        .get("query")
        .and_then(Json::as_str)
        .is_none_or(str::is_empty)
    {
        return Ok(None);
    }
    let block: CarbonBlackConfig = typed::read_block(written, PLATFORM, DISPLAY)?;
    let strategy = deploy::strategy(cx, DISPLAY, &block.status)?;
    let mut tags: Vec<String> = vec![block.status.clone()];
    if let Some(model) = deploy::rule_value(rule, &["detection_model"]).filter(|m| m.is_name()) {
        let techniques = deploy::inherited_techniques(cx, DISPLAY, rule)?;
        tags.push(Json::to_text(model));
        tags.extend(techniques);
    }
    tags.extend(block.tags.iter().flatten().cloned());
    let alert_severity = if rule.response().is_some() {
        rule.alert_severity()
    } else {
        "Low"
    };
    let name = rule.name.trim().to_owned();
    // A rule to delete is not sent, so no entry holds it back.
    let query = if strategy == StatusStrategy::Deletion {
        block.query.clone()
    } else {
        crate::exclusions::compile_block(
            cx,
            rule,
            &block.query.replace('\n', " "),
            PlatformId::CarbonBlackCloud,
            &tenant.name,
        )
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))?
    };
    Ok(Some(Report {
        uuid: rule.uuid.clone(),
        description: rule.description().trim().to_owned(),
        // A `raw` expression may hold a line break, which a report's query
        // does not.
        query: query.replace('\n', " "),
        deployment: !matches!(
            strategy,
            StatusStrategy::Disablement | StatusStrategy::Deletion
        ),
        tags,
        severity: severity(alert_severity)?,
        watchlist: watchlist(block.watchlist.as_ref(), deploy::setup(tenant, "watchlist")),
        name,
    }))
}

/// The watchlist a report is added to: the block's `watchlist` (not empty),
/// else the tenant's `setup.watchlist`, else none (`""`). The one function
/// deploy ([`report`]) and the backtest's extraction share.
pub fn watchlist(own: Option<&String>, setup: Option<&Json>) -> String {
    set(own)
        .map(str::to_owned)
        .or_else(|| setup.filter(|value| value.is_filled()).map(Json::to_text))
        .unwrap_or_default()
}

/// A rule compiled for one tenant ([`crate::compiler::CarbonBlack`]): the
/// report a deploy hands the Deployer ([`report`]), or `None` for a block
/// with no query.
pub type Compiled = Option<Report>;

/// The body a deploy sends the Deployer for the `compiled` report: its
/// fields (`uuid`, `name`, `description`, `query`, `tags`, `severity`,
/// `watchlist`) in the order serde_json's sorted map writes them,
/// or `null` for no report. Whether the report is deployed or its IOC
/// retired is the request's operation, not the body's.
pub fn deploy_body(compiled: &Compiled) -> Json {
    let Some(report) = compiled else {
        return Json::Null;
    };
    let mut body = Object::new();
    body.insert("description".into(), report.description.clone().into());
    body.insert("name".into(), report.name.clone().into());
    body.insert("query".into(), report.query.clone().into());
    body.insert("severity".into(), Json::Int(report.severity));
    body.insert(
        "tags".into(),
        Json::Array(report.tags.iter().cloned().map(Json::Str).collect()),
    );
    body.insert("uuid".into(), report.uuid.clone().into());
    body.insert("watchlist".into(), report.watchlist.clone().into());
    Json::Object(body)
}

/// The writes a deploy sends for `rule` to `tenant` when the org holds no
/// report of the rule's title: the new report (`POST .../reports`), then
/// the watchlist with the report added (`PUT .../watchlists/<id>`, the
/// watchlist as the deploy reads it from the tenant:
/// `<tenant-read:watchlist_id>`, `<tenant-read:watchlist>`), or none for a
/// rule to retire or a block with no query. Without a `timestamp` (a
/// dry run), the report's is the placeholder `<send-time:timestamp>`: the
/// deploy stamps it as it sends. The report is the one the deploy sends
/// ([`crate::compiler::CarbonBlack`]).
pub fn compile(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
    timestamp: Option<i64>,
) -> Result<Vec<Write>, CompileError> {
    use crate::compiler::{CarbonBlack, Compiler};
    match CarbonBlack::compile(cx, rule, tenant)? {
        Some(report) => writes(&report, tenant, timestamp),
        None => Ok(Vec::new()),
    }
}

/// The writes of [`compile`] for `report`: none when it is retired, and a
/// failure when no watchlist names where it goes.
fn writes(
    report: &Report,
    tenant: &Tenant,
    timestamp: Option<i64>,
) -> Result<Vec<Write>, CompileError> {
    if report.watchlist.is_empty() {
        return Err(CompileError::failed(
            DISPLAY,
            &format!(
                "The CBC Deployer cannot create a detection in a nonexistent Watchlist: \
                 {}. Create it on the console before retriggering deployment.",
                report.watchlist
            ),
        ));
    }
    if !report.deployment {
        return Ok(Vec::new());
    }
    let mut ioc = Object::new();
    ioc.insert("id".into(), report.uuid.clone().into());
    ioc.insert("match_type".into(), "query".into());
    ioc.insert(
        "values".into(),
        Json::Array(vec![report.query.clone().into()]),
    );
    let mut body = Object::new();
    body.insert("title".into(), report.name.clone().into());
    body.insert("description".into(), report.description.clone().into());
    body.insert("severity".into(), Json::Int(report.severity));
    body.insert(
        "timestamp".into(),
        timestamp.map_or_else(|| deploy::send_time("timestamp").into(), Json::Int),
    );
    body.insert(
        "tags".into(),
        Json::Array(
            report
                .tags
                .iter()
                .map(|tag| Json::Str(tag.trim().to_owned()))
                .collect(),
        ),
    );
    body.insert("iocs_v2".into(), Json::Array(vec![Json::Object(ioc)]));
    // The tenant's `url`, as the deploy reaches it, then the org's path.
    let org = format!(
        "{}/threathunter/watchlistmgr/v3/orgs/{}",
        deploy::setup_text(tenant, "url").trim_end_matches('/'),
        deploy::setup_text(tenant, "org_key")
    );
    // The new report joins the watchlist, which the deploy reads from the
    // tenant and writes back with the report's id added to `report_ids`.
    Ok(vec![
        Write::new("POST", format!("{org}/reports"), Json::Object(body)),
        Write::new(
            "PUT",
            format!("{org}/watchlists/{}", deploy::tenant_read("watchlist_id")),
            deploy::tenant_read("watchlist").into(),
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn severities_are_carbon_blacks() {
        assert_eq!(severity("Informational").unwrap(), 1);
        assert_eq!(severity("Critical").unwrap(), 10);
        assert_eq!(
            severity("x").unwrap_err().reason,
            "Carbon Black Cloud cannot compile this rule: \"x\""
        );
    }

    fn report() -> Report {
        Report {
            uuid: "00000000-0000-4000-8000-000000000001".into(),
            name: "Ré 😀".into(),
            description: "d\"é".into(),
            query: "process_name:cmd.exe".into(),
            deployment: true,
            tags: vec!["STAGING".into(), " t1059 ".into()],
            severity: 8,
            watchlist: "W".into(),
        }
    }

    /// The body the deploy sends is the bytes it wrote with serde_json
    /// before it was the compiler's (#1952): the report's fields, sorted.
    #[test]
    fn the_deploy_body_is_the_reports_fields() {
        let report = report();
        let before = serde_json::json!({
            "uuid": report.uuid,
            "name": report.name,
            "description": report.description,
            "query": report.query,
            "tags": report.tags,
            "severity": report.severity,
            "watchlist": report.watchlist,
        });
        assert_eq!(
            deploy_body(&Some(report)).to_compact(),
            serde_json::to_string(&before).unwrap()
        );
        assert_eq!(deploy_body(&None), Json::Null);
    }

    /// The dry run's writes are the deploy's report: its IOC, title (the
    /// rule's name) and tags (trimmed); none when it is retired; a failure
    /// with no watchlist.
    #[test]
    fn the_writes_are_the_reports() {
        let tenant = Tenant::default();
        let written = writes(&report(), &tenant, Some(7)).unwrap();
        assert_eq!(written.len(), 2);
        let body = &written[0].body;
        assert_eq!(body.get("title").and_then(Json::as_str), Some("Ré 😀"));
        assert_eq!(body.get("timestamp"), Some(&Json::Int(7)));
        assert_eq!(
            body.get("tags"),
            Some(&Json::Array(vec!["STAGING".into(), "t1059".into()]))
        );
        let retired = Report {
            deployment: false,
            ..report()
        };
        assert!(writes(&retired, &tenant, None).unwrap().is_empty());
        let nowhere = Report {
            watchlist: String::new(),
            ..retired
        };
        assert!(
            writes(&nowhere, &tenant, None)
                .unwrap_err()
                .reason
                .contains("nonexistent Watchlist")
        );
    }
}
