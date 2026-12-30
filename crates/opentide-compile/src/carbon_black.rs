//! Carbon Black Cloud: the watchlist report a deploy creates on one tenant
//! for a rule: the body of the watchlist report request.
//!
//! What else a deploy does depends on what the org already holds (a report
//! of the same title is updated in place, its IOCs replaced or removed), so
//! the body compiled is the one sent when the report does not exist yet: the
//! rule's IOC in a new report, or nothing for a rule to retire. The
//! report is stamped with the time it is built; `timestamp` is that time.
//!
//! What the report carries of the block, and what its bodies carry of the
//! report, is proved with Verus (`reports`, `bodied`, `created`). A normal
//! build erases the specs and proofs. The requests a deploy sends to the
//! tenant are built from the [`Report`] by opentide-connectors.

use opentide_schema::objects::platform::carbon_black::CarbonBlackConfig;
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;

use crate::Context;
use crate::config::Tenant;
use crate::deploy::{self, Write};
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::request::{only, text_at, value_of, whole_at};
use crate::request::{put, put_text, put_whole};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;

/// The platform's key under `configurations`.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::CarbonBlackCloud.as_str();

/// The platform's display name, in messages.
pub const DISPLAY: &str = "Carbon Black Cloud";

/// Carbon Black's severity of an opentide severity (`SEVERITY_MAPPING`).
#[verus_spec(r =>
    ensures
        match severity_of(name@) {
            Some(number) => r matches Ok(is) && is == number,
            None => r is Err,
        },
)]
fn severity(name: &str) -> Result<i64, CompileError> {
    if name == "Informational" {
        Ok(1)
    } else if name == "Low" {
        Ok(3)
    } else if name == "Medium" {
        Ok(6)
    } else if name == "High" {
        Ok(8)
    } else if name == "Critical" {
        Ok(10)
    } else {
        Err(unknown_severity(name))
    }
}

/// `compile_failed` for a severity Carbon Black has no number for: its name,
/// quoted.
#[verus_verify(external_body)]
fn unknown_severity(name: &str) -> CompileError {
    CompileError::failed(DISPLAY, &format!("{name:?}"))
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
// unproved(library): the schema model (`FromNode` and serde) reads the block,
// opentide-workspace compiles the exclusions and the index gives the
// techniques; the report is built by `report_of`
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
    let mut model = None;
    let mut techniques = Vec::new();
    if let Some(named) = deploy::rule_value(rule, &["detection_model"]).filter(|m| m.is_name()) {
        techniques = deploy::inherited_techniques(cx, DISPLAY, rule)?;
        model = Some(Json::to_text(named));
    }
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
    let facts = Facts {
        uuid: &rule.uuid,
        name: &rule.name,
        description: rule.description(),
        severity: rule.response().map(|_| rule.alert_severity()),
        model,
        techniques,
        strategy,
        query,
        watchlist: deploy::setup(tenant, "watchlist"),
    };
    report_of(&block, &facts).map(Some)
}

/// What the report says that the block does not: the rule's own values and the
/// tenant's.
#[verus_verify]
struct Facts<'a> {
    uuid: &'a str,
    name: &'a str,
    description: &'a str,
    /// The rule's `response.alert_severity`, when it has a `response`.
    severity: Option<&'a str>,
    /// The rule's `detection_model`, when it names one.
    model: Option<String>,
    /// The techniques the rule inherits through that model.
    techniques: Vec<String>,
    strategy: StatusStrategy,
    /// The block's query with the exclusions that apply on the tenant.
    query: String,
    /// The tenant's `setup.watchlist`.
    watchlist: Option<&'a Json>,
}

/// The report of `block`: each field the block sets is in the report
/// (`reports`), or the rule is refused.
///
/// The block is taken apart field by field, so a field the model gains does not
/// compile until this says what becomes of it.
#[verus_spec(r =>
    ensures
        match r {
            Ok(report) => reports(report, *block, *facts),
            Err(_) => severity_of(severity_named(facts.severity)) is None,
        },
)]
fn report_of(block: &CarbonBlackConfig, facts: &Facts<'_>) -> Result<Report, CompileError> {
    let CarbonBlackConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // Not sent: a report is titled with the rule's name.
        name: _,
        // Not sent: a report has no member for who wrote it.
        contributors: _,
        // Accepted and not read: the run's tenant says which organization.
        organizations: _,
        // In `facts`: the strategy, and the query with its exclusions.
        query: _,
        exclusions: _,
        status,
        watchlist: own_watchlist,
        tags: own_tags,
    } = block;
    let mut tags: Vec<String> = Vec::new();
    push_text(&mut tags, status);
    if let Some(model) = &facts.model {
        push_text(&mut tags, model);
        push_all(&mut tags, &facts.techniques);
    }
    if let Some(own) = own_tags {
        push_all(&mut tags, own);
    }
    proof! { assert(views(tags@) =~= tags_of(*block, *facts)); }
    let alert_severity = match facts.severity {
        Some(name) => name,
        None => "Low",
    };
    let deployment = !matches!(
        facts.strategy,
        StatusStrategy::Disablement | StatusStrategy::Deletion
    );
    Ok(Report {
        uuid: facts.uuid.to_owned(),
        description: facts.description.trim().to_owned(),
        // A `raw` expression may hold a line break, which a report's query
        // does not.
        query: one_line(&facts.query),
        deployment,
        tags,
        severity: severity(alert_severity)?,
        watchlist: watchlist(own_watchlist.as_ref(), facts.watchlist),
        name: facts.name.trim().to_owned(),
    })
}

/// `text` as the last of `list`.
#[verus_spec(
    ensures
        views(final(list)@) == views(old(list)@).push(text@),
)]
fn push_text(list: &mut Vec<String>, text: &str) {
    list.push(text.to_owned());
    proof! { assert(views(list@) =~= views(old(list)@).push(text@)); }
}

/// `texts` after `list`, in order.
#[verus_spec(
    ensures
        views(final(list)@) == views(old(list)@) + views(texts@),
)]
fn push_all(list: &mut Vec<String>, texts: &[String]) {
    let mut at = 0;
    proof! { assert(views(list@) =~= views(old(list)@) + views(texts@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= texts@.len(),
            views(list@) == views(old(list)@) + views(texts@.take(at as int)),
        decreases texts@.len() - at,
    ))]
    while at < texts.len() {
        push_text(list, &texts[at]);
        at += 1;
        proof! {
            assert(views(list@) =~= views(old(list)@) + views(texts@.take(at as int)));
        }
    }
    proof! { assert(texts@.take(at as int) =~= texts@); }
}

/// `query` on one line: each line feed a space.
// unproved(library): `str::replace`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == on_one_line(query@))]
fn one_line(query: &str) -> String {
    query.replace('\n', " ")
}

/// The watchlist a report is added to: the block's `watchlist` (not empty),
/// else the tenant's `setup.watchlist`, else none (`""`). The one function
/// deploy ([`report`]) and the backtest's extraction share.
#[verus_spec(r =>
    ensures
        r@ == match own {
            Some(own) if own@.len() > 0 => own@,
            _ => setup_watchlist(setup),
        },
)]
pub fn watchlist(own: Option<&String>, setup: Option<&Json>) -> String {
    match set(own) {
        Some(own) => own.to_owned(),
        None => tenant_watchlist(setup),
    }
}

/// The text of the tenant's `setup.watchlist`; `""` when it holds nothing.
// unproved(library): `Json::to_text` writes a value that is no text
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == setup_watchlist(setup))]
fn tenant_watchlist(setup: Option<&Json>) -> String {
    setup
        .filter(|value| value.is_filled())
        .map(Json::to_text)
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
#[verus_spec(r =>
    ensures
        match *compiled {
            Some(report) => r matches Json::Object(body) && bodied(body@, report),
            None => r is Null,
        },
)]
pub fn deploy_body(compiled: &Compiled) -> Json {
    let Some(report) = compiled else {
        return Json::Null;
    };
    let Report {
        uuid,
        name,
        description,
        query,
        // Whether the report is deployed or retired is the request's
        // operation, not the body's.
        deployment: _,
        tags,
        severity,
        watchlist,
    } = report;
    let mut list: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= tags@.len(),
            list@.len() == at,
            forall|i: int| 0 <= i < at ==> is_text(#[trigger] list@[i], tags@[i]@),
        decreases tags@.len() - at,
    ))]
    while at < tags.len() {
        list.push(Json::Str(tags[at].as_str().to_owned()));
        at += 1;
    }
    // Which keys differ.
    proof! {
        reveal_strlit("description");
        reveal_strlit("name");
        reveal_strlit("query");
        reveal_strlit("severity");
        reveal_strlit("tags");
        reveal_strlit("uuid");
        reveal_strlit("watchlist");
    }
    let mut body = Object::new();
    put_text(&mut body, "description", description);
    put_text(&mut body, "name", name);
    put_text(&mut body, "query", query);
    put_whole(&mut body, "severity", *severity);
    put(&mut body, "tags", Json::Array(list));
    put_text(&mut body, "uuid", uuid);
    put_text(&mut body, "watchlist", watchlist);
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

/// The body of `POST .../reports`: the report, its IOC and the time it is
/// built at, `placeholder` when the send gives it.
#[verus_spec(r => ensures created(r@, *report, timestamp, placeholder@))]
fn new_report(report: &Report, timestamp: Option<i64>, placeholder: &str) -> Object {
    let Report {
        uuid,
        name,
        description,
        query,
        // A retired rule makes no report, and the watchlist is the next
        // request's.
        deployment: _,
        watchlist: _,
        tags,
        severity,
    } = report;
    // Which keys differ.
    proof! {
        reveal_strlit("id");
        reveal_strlit("match_type");
        reveal_strlit("values");
        reveal_strlit("title");
        reveal_strlit("description");
        reveal_strlit("severity");
        reveal_strlit("timestamp");
        reveal_strlit("tags");
        reveal_strlit("iocs_v2");
    }
    let mut ioc = Object::new();
    put_text(&mut ioc, "id", uuid);
    put_text(&mut ioc, "match_type", "query");
    put(
        &mut ioc,
        "values",
        Json::Array(vec![Json::Str(query.as_str().to_owned())]),
    );
    let mut list: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= tags@.len(),
            list@.len() == at,
            forall|i: int| 0 <= i < at ==> is_text(#[trigger] list@[i], trimmed(tags@[i]@)),
        decreases tags@.len() - at,
    ))]
    while at < tags.len() {
        list.push(Json::Str(tags[at].as_str().trim().to_owned()));
        at += 1;
    }
    let mut body = Object::new();
    put_text(&mut body, "title", name);
    put_text(&mut body, "description", description);
    put_whole(&mut body, "severity", *severity);
    match timestamp {
        Some(at) => put_whole(&mut body, "timestamp", at),
        None => put_text(&mut body, "timestamp", placeholder),
    }
    put(&mut body, "tags", Json::Array(list));
    put(
        &mut body,
        "iocs_v2",
        Json::Array(vec![Json::Object(ioc)]),
    );
    body
}

/// The writes of [`compile`] for `report`: none when it is retired, and a
/// failure when no watchlist names where it goes.
// unproved(library): `format!` and `str::trim_end_matches` write the URL; the
// body is built by `new_report`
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
    let body = new_report(report, timestamp, &deploy::send_time("timestamp"));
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

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExCarbonBlackConfig(CarbonBlackConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExReport(Report);

/// The text of a tenant's `setup.watchlist`.
pub uninterp spec fn setup_watchlist(setup: Option<&Json>) -> Seq<char>;

/// `query` with each line feed a space.
pub open spec fn on_one_line(query: Seq<char>) -> Seq<char> {
    query.map_values(
        |c: char|
            if c == '\n' {
                ' '
            } else {
                c
            },
    )
}

/// The texts of a list, in order.
pub open spec fn views(texts: Seq<String>) -> Seq<Seq<char>> {
    texts.map_values(|text: String| text@)
}

/// Carbon Black's number of an opentide severity.
pub open spec fn severity_of(name: Seq<char>) -> Option<int> {
    if name == "Informational"@ {
        Some(1)
    } else if name == "Low"@ {
        Some(3)
    } else if name == "Medium"@ {
        Some(6)
    } else if name == "High"@ {
        Some(8)
    } else if name == "Critical"@ {
        Some(10)
    } else {
        None
    }
}

/// The severity a report is numbered by: a rule with no `response` is `Low`.
pub open spec fn severity_named(severity: Option<&str>) -> Seq<char> {
    match severity {
        Some(name) => name@,
        None => "Low"@,
    }
}

/// The report's tags: the status, the detection model and its techniques, the
/// block's own.
spec fn tags_of(block: CarbonBlackConfig, facts: Facts<'_>) -> Seq<Seq<char>> {
    let model = match facts.model {
        Some(model) => seq![model@] + views(facts.techniques@),
        None => Seq::empty(),
    };
    let own = match block.tags {
        Some(tags) => views(tags@),
        None => Seq::empty(),
    };
    seq![block.status@] + model + own
}

/// `report` is the report of `block`: each value in its field.
spec fn reports(report: Report, block: CarbonBlackConfig, facts: Facts<'_>) -> bool {
    &&& report.uuid@ == facts.uuid@
    &&& report.name@ == trimmed(facts.name@)
    &&& report.description@ == trimmed(facts.description@)
    &&& report.query@ == on_one_line(facts.query@)
    &&& report.deployment == !(facts.strategy is Disablement || facts.strategy is Deletion)
    &&& views(report.tags@) == tags_of(block, facts)
    &&& severity_of(severity_named(facts.severity)) == Some(report.severity as int)
    &&& report.watchlist@ == match block.watchlist {
        Some(own) if own@.len() > 0 => own@,
        _ => setup_watchlist(facts.watchlist),
    }
}

/// `item` is the text.
pub open spec fn is_text(item: Json, text: Seq<char>) -> bool {
    item matches Json::Str(held) && held@ == text
}

/// `body` holds the report's fields, and nothing else.
pub open spec fn bodied(body: Seq<(String, Json)>, report: Report) -> bool {
    &&& text_at(body, "description"@) == Some(report.description@)
    &&& text_at(body, "name"@) == Some(report.name@)
    &&& text_at(body, "query"@) == Some(report.query@)
    &&& whole_at(body, "severity"@) == Some(report.severity as int)
    &&& value_of(body, "tags"@) matches Some(Json::Array(tags)) && tags@.len() == report.tags@.len()
        && forall|i: int|
        0 <= i < report.tags@.len() ==> is_text(#[trigger] tags@[i], report.tags@[i]@)
    &&& text_at(body, "uuid"@) == Some(report.uuid@)
    &&& text_at(body, "watchlist"@) == Some(report.watchlist@)
    &&& only(
        body,
        set![
            "description"@,
            "name"@,
            "query"@,
            "severity"@,
            "tags"@,
            "uuid"@,
            "watchlist"@,
        ],
    )
}

/// `body` asks for the new report: its title, its IOC and its tags, trimmed.
spec fn created(
    body: Seq<(String, Json)>,
    report: Report,
    timestamp: Option<i64>,
    placeholder: Seq<char>,
) -> bool {
    &&& text_at(body, "title"@) == Some(report.name@)
    &&& text_at(body, "description"@) == Some(report.description@)
    &&& whole_at(body, "severity"@) == Some(report.severity as int)
    &&& match timestamp {
        Some(at) => whole_at(body, "timestamp"@) == Some(at as int),
        None => text_at(body, "timestamp"@) == Some(placeholder),
    }
    &&& value_of(body, "tags"@) matches Some(Json::Array(tags)) && tags@.len() == report.tags@.len()
        && forall|i: int|
        0 <= i < report.tags@.len() ==> is_text(#[trigger] tags@[i], trimmed(report.tags@[i]@))
    &&& value_of(body, "iocs_v2"@) matches Some(Json::Array(iocs)) && iocs@.len() == 1 && (
    iocs@[0] matches Json::Object(ioc) && indicates(ioc@, report))
    &&& only(
        body,
        set![
            "title"@,
            "description"@,
            "severity"@,
            "timestamp"@,
            "tags"@,
            "iocs_v2"@,
        ],
    )
}

/// `ioc` is the rule's one indicator: its query, under its uuid.
spec fn indicates(ioc: Seq<(String, Json)>, report: Report) -> bool {
    &&& text_at(ioc, "id"@) == Some(report.uuid@)
    &&& text_at(ioc, "match_type"@) == Some("query"@)
    &&& value_of(ioc, "values"@) matches Some(Json::Array(values)) && values@.len() == 1 && is_text(
        values@[0],
        report.query@,
    )
    &&& only(ioc, set!["id"@, "match_type"@, "values"@])
}

} // verus!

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
