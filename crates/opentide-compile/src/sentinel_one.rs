//! SentinelOne: the STAR custom detection rule a deploy sends to one tenant
//! to create, update or delete it.
//!
//! What the body carries of the block is proved with Verus (`requests`): each
//! value the block sets is under the member the API reads, and no other member
//! is sent. A normal build erases the specs and proofs.

use opentide_schema::objects::platform::sentinel_one::{
    ConditionType, SentinelOneCondition, SentinelOneConfig, SentinelOneCorrelation,
    SentinelOneDetails, SentinelOneResponse, SentinelOneSingleEvent, SentinelOneSubQuery,
    TreatAsThreat,
};
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;

use crate::Context;
use crate::config::Tenant;
use crate::deploy::{self, Action, Write};
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::marker::marked;
use crate::marker::marked_description;
use crate::request::{filled, put, put_members, put_text, put_whole};
#[cfg(verus_keep_ghost)]
use crate::request::{filled_or, members_at, only, text_at, text_set, value_of, whole_at};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};

/// The platform's key under `configurations`.
pub const PLATFORM: &str = PlatformId::SentinelOne.as_str();

/// The platform's display name, in messages.
pub const DISPLAY: &str = "SentinelOne";

/// A failure with no detail: an empty block, one without its condition, or a condition
/// type other than `Single Event` and `Correlation`. The message says `no
/// detail given`.
#[verus_verify(external_body)]
fn bare() -> CompileError {
    CompileError::failed(DISPLAY, "")
}

/// A duration in minutes: `30m`, or `2h`. A count that is not positive
/// (`-5m`, `0h`) is refused: SentinelOne's window and renotify minutes are
/// lengths of time (#2594). `validate` refuses it too (the schema's
/// `check_timespan`); this refuses it for a model built without that check,
/// and any other shape the schema leaves to deploy (`30s`). The count is
/// read by `window_minutes`, whose kernel is proved never to give a window
/// of zero or fewer minutes (#2649).
// unproved(library): `window_minutes` cuts the text with `str::strip_suffix`
// and `str::trim` in opentide-schema, and `format!` writes the message
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(minutes) => window_of(timespan@) == Some(minutes),
            Err(_) => window_of(timespan@) is None,
        },
)]
pub fn minutes(timespan: &str) -> Result<i64, CompileError> {
    opentide_schema::objects::platform::sentinel_one::window_minutes(timespan).ok_or_else(|| {
        CompileError::failed(
            DISPLAY,
            &format!(
                "SentinelOne expects a duration in minutes (30m) or hours (2h), got {timespan:?}"
            ),
        )
    })
}

/// SentinelOne's severity of an opentide severity:
/// Informational is `Low`.
#[verus_spec(r =>
    ensures
        match severity_of(name@) {
            Some(severity) => r matches Ok(is) && is@ == severity,
            None => r is Err,
        },
)]
fn severity(name: &str) -> Result<&'static str, CompileError> {
    if name == "Informational" || name == "Low" {
        Ok("Low")
    } else if name == "Medium" {
        Ok("Medium")
    } else if name == "High" {
        Ok("High")
    } else if name == "Critical" {
        Ok("Critical")
    } else {
        Err(unknown_severity(name))
    }
}

/// `compile_failed` for a severity SentinelOne has no name for: the name,
/// quoted.
#[verus_verify(external_body)]
fn unknown_severity(name: &str) -> CompileError {
    CompileError::failed(DISPLAY, &format!("{name:?}"))
}

/// `compile_failed` for this platform.
#[verus_verify(external_body)]
fn refused(reason: &str) -> CompileError {
    CompileError::failed(DISPLAY, reason)
}

/// A second copy of `error`, to give it where the request needs what it
/// refused.
#[verus_verify(external_body)]
fn again(error: &CompileError) -> CompileError {
    error.clone()
}

/// The rule body `rule` deploys to `tenant` (`DetectionRule`: `data` and
/// `filter`), what the block leaves out not sent.
///
/// The block is read by `SentinelOneConfig`, the model `opentide validate`
/// checks it with (#1951): a block the model refuses
/// fails with `compile_failed` at the field it names.
// unproved(library): the schema model (`FromNode` and serde) reads the block,
// opentide-workspace compiles the exclusions and `Json::to_text` reads the
// tenant's ids; the request is built by `detection_rule`
pub fn body(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Json, CompileError> {
    let Some(written) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
        return Err(bare());
    };
    let block: SentinelOneConfig = typed::read_block(written, PLATFORM, DISPLAY)?;
    // An unknown severity is reported before an unknown status.
    let strategy = severity(rule.alert_severity())
        .and_then(|_| deploy::strategy(cx, DISPLAY, &block.status))?;
    // Each query with the exclusions that apply to the tenant. A rule to
    // delete is not sent, so no entry holds it back.
    let sent = |query: &str| {
        if strategy == StatusStrategy::Deletion {
            return Ok(query.to_owned());
        }
        let tenant = deploy::tenant_name(tenant);
        crate::exclusions::compile_block(cx, rule, query, PlatformId::SentinelOne, tenant)
            .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))
    };
    let scope = |key: &str| {
        deploy::setup(tenant, key)
            .filter(|id| id.is_filled())
            .map(Json::to_text)
    };
    let facts = Facts {
        name: &rule.name,
        description: rule.description(),
        uuid: &rule.uuid,
        severity: rule.alert_severity(),
        strategy,
        queries: written_queries(&block.condition)
            .into_iter()
            .map(sent)
            .collect(),
        site: scope("site_id"),
        account: scope("account_id"),
    };
    detection_rule(&block, &facts).map(Json::Object)
}

/// The queries of the condition `type` names, in order: the single event's,
/// or each sub-query's. None when that object is missing.
#[verus_spec(r =>
    ensures
        r@.map_values(|query: &str| query@) == queries_of(*condition),
)]
fn written_queries(condition: &SentinelOneCondition) -> Vec<&str> {
    let mut queries = Vec::new();
    proof! { assert(queries@.map_values(|query: &str| query@) =~= Seq::<Seq<char>>::empty()); }
    match condition.r#type {
        ConditionType::SingleEvent => {
            if let Some(single) = &condition.single_event {
                queries.push(single.query.as_str());
                proof! {
                    assert(queries@.map_values(|query: &str| query@) =~= queries_of(*condition));
                }
            }
        }
        ConditionType::Correlation => {
            if let Some(correlation) = &condition.correlation {
                let subs = &correlation.sub_queries;
                let mut at = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        at <= subs@.len(),
                        queries@.len() == at,
                        forall|i: int| 0 <= i < at ==> (#[trigger] queries@[i])@ == subs@[i].query@,
                    decreases subs@.len() - at,
                ))]
                while at < subs.len() {
                    queries.push(subs[at].query.as_str());
                    at += 1;
                }
                proof! {
                    assert(queries@.map_values(|query: &str| query@) =~= queries_of(*condition));
                }
            }
        }
    }
    queries
}

/// What the request says that the block does not: the rule's own values, which
/// the block's `details` may replace, and the tenant's.
#[verus_verify]
struct Facts<'a> {
    name: &'a str,
    description: &'a str,
    uuid: &'a str,
    /// The rule's `response.alert_severity`.
    severity: &'a str,
    strategy: StatusStrategy,
    /// [`written_queries`] with the exclusions that apply on the tenant, or
    /// why one of them cannot be compiled.
    queries: Result<Vec<String>, CompileError>,
    /// The tenant's `site_id`, when filled.
    site: Option<String>,
    /// The tenant's `account_id`, when filled.
    account: Option<String>,
}

/// The request of `block`: each field the block sets is under the member the
/// API reads (`requests`), or the rule is refused.
///
/// The block is taken apart field by field, so a field the model gains does not
/// compile until this says what becomes of it.
#[expect(
    clippy::too_many_lines,
    reason = "one line or so for each member, in the order it is sent"
)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => requests(body@, *block, *facts),
            Err(_) => !takes(*block, *facts),
        },
)]
fn detection_rule(block: &SentinelOneConfig, facts: &Facts<'_>) -> Result<Object, CompileError> {
    let SentinelOneConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // Not sent: the name is `details.name`, else the rule's own.
        name: _,
        // Not sent: a STAR rule has no member for who wrote it.
        contributors: _,
        // In `facts`: the strategy, and the queries with their exclusions.
        status: _,
        exclusions: _,
        condition,
        response,
        details,
    } = block;
    let SentinelOneCondition {
        r#type: kind,
        single_event,
        correlation,
        cool_off,
    } = condition;
    let mapped = severity(facts.severity)?;
    let mut name = facts.name;
    let mut description = facts.description;
    let mut severity = mapped;
    let mut expiration = None;
    if let Some(details) = details {
        let SentinelOneDetails {
            name: own_name,
            description: own_description,
            severity: own_severity,
            expiration: until,
        } = details;
        name = filled(own_name, name);
        description = filled(own_description, description);
        severity = filled(own_severity, severity);
        expiration = set(until.as_ref());
    }
    // Which keys differ.
    proof! {
        reveal_strlit("data");
        reveal_strlit("filter");
        reveal_strlit("expirationMode");
        reveal_strlit("name");
        reveal_strlit("description");
        reveal_strlit("queryType");
        reveal_strlit("severity");
        reveal_strlit("status");
        reveal_strlit("networkQuarantine");
        reveal_strlit("treatAsThreat");
        reveal_strlit("queryLang");
        reveal_strlit("s1ql");
        reveal_strlit("expiration");
        reveal_strlit("coolOffSettings");
        reveal_strlit("correlationParams");
        reveal_strlit("renotifyMinutes");
        reveal_strlit("siteIds");
        reveal_strlit("accountIds");
    }
    let cool_off = match set(cool_off.as_ref()) {
        Some(span) => {
            let mut settings = Object::new();
            put_whole(&mut settings, "renotifyMinutes", minutes(span)?);
            Some(settings)
        }
        None => None,
    };
    // The single event's query, or the parameters of the correlation.
    let (query_type, s1ql, params) = match kind {
        ConditionType::SingleEvent => {
            let Some(single) = single_event else {
                return Err(bare());
            };
            // The query sent is the one in `facts`, with its exclusions.
            let SentinelOneSingleEvent { query: _ } = single;
            let queries = sent_queries(facts)?;
            if queries.is_empty() {
                return Err(bare());
            }
            ("events", Some(queries[0].as_str()), None)
        }
        ConditionType::Correlation => {
            let Some(correlation) = correlation else {
                return Err(bare());
            };
            let params = correlation_params(correlation, sent_queries(facts)?)?;
            ("correlation", None, Some(params))
        }
    };
    let mut data = Object::new();
    let mode = if expiration.is_some() {
        "Temporary"
    } else {
        "Permanent"
    };
    put_text(&mut data, "expirationMode", mode);
    put_text(&mut data, "name", name);
    put_text(
        &mut data,
        "description",
        &marked_description(description, facts.uuid),
    );
    put_text(&mut data, "queryType", query_type);
    put_text(&mut data, "severity", severity);
    let status = match facts.strategy {
        StatusStrategy::Disablement => "Disabled",
        _ => "Active",
    };
    put_text(&mut data, "status", status);
    if let Some(response) = response {
        let SentinelOneResponse {
            treat_as_threat,
            network_quarantine,
        } = response;
        put(
            &mut data,
            "networkQuarantine",
            Json::Bool(*network_quarantine),
        );
        let threat = match treat_as_threat {
            TreatAsThreat::No => "UNDEFINED",
            TreatAsThreat::Malicious => "Malicious",
            TreatAsThreat::Suspicious => "Suspicious",
        };
        put_text(&mut data, "treatAsThreat", threat);
    }
    put_text(&mut data, "queryLang", "2.0");
    if let Some(s1ql) = s1ql {
        put_text(&mut data, "s1ql", s1ql);
    }
    if let Some(expiration) = expiration {
        put_text(&mut data, "expiration", expiration);
    }
    // The member is `coolOffSettings` (plural), settled in opentide#3599 from
    // SentinelOne's own material, not from memory:
    // - the Management Console API reference as SentinelOne publishes it in
    //   github.com/Sentinel-One/ai-siem
    //   (`plugins/s1-secops-skills/skills/mgmt-console-api/references/tags/Custom_Detection_Rule.md`):
    //   `POST /web/api/v2.1/cloud-detection/rules` and `PUT .../rules/{rule_id}`
    //   take `data` with `coolOffSettings` among the members of `PostRuleSchema`;
    // - the same repository's `powerquery/references/detection-rules.md`:
    //   `data.coolOffSettings.renotifyMinutes`, "live-verified ... by create and
    //   read-back"; a top-level `data` member, `Unknown field` inside
    //   `scheduledParams`;
    // - github.com/Sentinel-One/detection-as-code, `detections/*/full-example-*`:
    //   `coolOffSettings: {renotifyMinutes: 60}`.
    // Elastic's SentinelOne connector spec and the `sva.sentinelone` Ansible
    // collection write the same name. The singular is no member: a console may
    // drop it, and the rule alerts with no cool-off.
    if let Some(cool_off) = cool_off {
        put_members(&mut data, "coolOffSettings", cool_off);
    }
    if let Some(params) = params {
        put_members(&mut data, "correlationParams", params);
    }
    let filter = target_filter(facts)?;
    let mut body = Object::new();
    put_members(&mut body, "data", data);
    put_members(&mut body, "filter", filter);
    Ok(body)
}

/// The queries as the tenant is sent them, or why one cannot be.
#[verus_spec(r =>
    ensures
        match facts.queries {
            Ok(queries) => r matches Ok(is) && is@ == queries@,
            Err(_) => r is Err,
        },
)]
fn sent_queries<'a>(facts: &'a Facts<'_>) -> Result<&'a [String], CompileError> {
    match &facts.queries {
        Ok(queries) => Ok(queries.as_slice()),
        Err(error) => Err(again(error)),
    }
}

/// `correlationParams`: the block's correlation, over `queries`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(params) => correlates(params@, *correlation, queries@),
            Err(_) => !correlation_taken(*correlation, queries@),
        },
)]
fn correlation_params(
    correlation: &SentinelOneCorrelation,
    queries: &[String],
) -> Result<Object, CompileError> {
    let SentinelOneCorrelation {
        entity,
        match_in_order,
        time_window,
        sub_queries,
    } = correlation;
    // Which keys differ.
    proof! {
        reveal_strlit("matchesRequired");
        reveal_strlit("subQuery");
        reveal_strlit("windowMinutes");
        reveal_strlit("entity");
        reveal_strlit("matchInOrder");
        reveal_strlit("subQueries");
        reveal_strlit("timeWindow");
    }
    let mut items: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            *sub_queries == correlation.sub_queries,
            at <= sub_queries@.len(),
            at <= queries@.len(),
            items@.len() == at,
            forall|i: int| 0 <= i < at ==> sub_sent(
                #[trigger] items@[i],
                sub_queries@[i],
                queries@[i]@,
            ),
        decreases sub_queries@.len() - at,
    ))]
    while at < sub_queries.len() {
        // The query sent is the one in `queries`, with its exclusions.
        let SentinelOneSubQuery {
            query: _,
            matches_required,
        } = &sub_queries[at];
        if at >= queries.len() {
            return Err(bare());
        }
        // Which keys differ.
        proof! {
            reveal_strlit("matchesRequired");
            reveal_strlit("subQuery");
        }
        let mut sub = Object::new();
        put_whole(&mut sub, "matchesRequired", *matches_required);
        put_text(&mut sub, "subQuery", &queries[at]);
        items.push(Json::Object(sub));
        at += 1;
    }
    let mut window = None;
    if let Some(span) = set(Some(time_window)) {
        let mut settings = Object::new();
        put_whole(&mut settings, "windowMinutes", minutes(span)?);
        window = Some(settings);
    }
    let mut params = Object::new();
    put_text(&mut params, "entity", entity);
    put(&mut params, "matchInOrder", Json::Bool(*match_in_order));
    put(&mut params, "subQueries", Json::Array(items));
    if let Some(window) = window {
        put_members(&mut params, "timeWindow", window);
    }
    Ok(params)
}

/// The tenant's `filter`: its site, else its account.
#[verus_spec(r =>
    ensures
        match r {
            Ok(filter) => targets(filter@, *facts),
            Err(_) => facts.site is None && facts.account is None,
        },
)]
fn target_filter(facts: &Facts<'_>) -> Result<Object, CompileError> {
    // Which keys differ.
    proof! {
        reveal_strlit("siteIds");
        reveal_strlit("accountIds");
    }
    let mut filter = Object::new();
    if let Some(site) = &facts.site {
        put_one(&mut filter, "siteIds", site);
    } else if let Some(account) = &facts.account {
        put_one(&mut filter, "accountIds", account);
    } else {
        return Err(refused("the tenant sets neither site_id nor account_id"));
    }
    Ok(filter)
}

/// [`put`] of a list of one text.
#[verus_spec(
    ensures
        one_text_at(final(body)@, key@, text@),
        crate::request::same_but(old(body)@, final(body)@, key@),
)]
fn put_one(body: &mut Object, key: &str, text: &str) {
    put(body, key, Json::Array(vec![Json::Str(text.to_owned())]));
}

/// The id the deployment state records, which must be an integer.
fn numeric(id: &str) -> Result<i64, CompileError> {
    id.trim().parse::<i64>().map_err(|_| {
        CompileError::failed(
            DISPLAY,
            &format!("the recorded rule id must be an integer, got {id:?}"),
        )
    })
}

/// The writes a deploy sends for `rule` to `tenant`, whose recorded id is
/// `known`: a create (`POST`), an update (`PUT`) or a delete (`DELETE` with
/// a filter on the id), or none for a rule to retire that the tenant never
/// received. The body is the one the deploy sends
/// ([`crate::compiler::SentinelOne`]).
// unproved(library): `format!` writes the URL and `str::parse` reads the
// recorded id; the body of a `DELETE` is `deletion`
pub fn compile(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
    known: Option<&str>,
) -> Result<Vec<Write>, CompileError> {
    use crate::compiler::{Compiler, SentinelOne};
    let status = rule
        .block(PLATFORM)
        .and_then(deploy::status)
        .unwrap_or_default();
    let Some(action) = deploy::action(cx, DISPLAY, &status, known)? else {
        return Ok(Vec::new());
    };
    let body = SentinelOne::body(&SentinelOne::compile(cx, rule, tenant)?);
    let endpoint = format!(
        "{}/web/api/v2.1/cloud-detection/rules",
        deploy::setup_text(tenant, "url")
    );
    Ok(vec![match action {
        Action::Create => Write::new("POST", endpoint, body),
        Action::Update(id) => Write::new("PUT", format!("{endpoint}/{}", numeric(&id)?), body),
        Action::Delete(id) => Write::new("DELETE", endpoint, Json::Object(deletion(numeric(&id)?))),
    }])
}

/// The body of a `DELETE`: a filter that names the one rule, by its id.
#[verus_spec(r =>
    ensures
        deletes(r@, id),
)]
fn deletion(id: i64) -> Object {
    // Which keys differ.
    proof! {
        reveal_strlit("ids");
        reveal_strlit("filter");
    }
    let mut ids = Object::new();
    put(&mut ids, "ids", Json::Array(vec![Json::Int(id)]));
    let mut body = Object::new();
    put_members(&mut body, "filter", ids);
    body
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelOneConfig(SentinelOneConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelOneDetails(SentinelOneDetails);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelOneCondition(SentinelOneCondition);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExConditionType(ConditionType);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelOneSingleEvent(SentinelOneSingleEvent);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelOneCorrelation(SentinelOneCorrelation);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelOneSubQuery(SentinelOneSubQuery);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelOneResponse(SentinelOneResponse);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExTreatAsThreat(TreatAsThreat);

/// The minutes `timespan` writes (`window_minutes` of opentide-schema).
pub uninterp spec fn window_of(timespan: Seq<char>) -> Option<i64>;

/// SentinelOne's severity of an opentide severity.
pub open spec fn severity_of(name: Seq<char>) -> Option<Seq<char>> {
    if name == "Informational"@ || name == "Low"@ {
        Some("Low"@)
    } else if name == "Medium"@ {
        Some("Medium"@)
    } else if name == "High"@ {
        Some("High"@)
    } else if name == "Critical"@ {
        Some("Critical"@)
    } else {
        None
    }
}

/// What `treat_as_threat` is sent as.
pub open spec fn threat_of(verdict: TreatAsThreat) -> Seq<char> {
    match verdict {
        TreatAsThreat::No => "UNDEFINED"@,
        TreatAsThreat::Malicious => "Malicious"@,
        TreatAsThreat::Suspicious => "Suspicious"@,
    }
}

/// The queries of the condition `type` names.
pub open spec fn queries_of(condition: SentinelOneCondition) -> Seq<Seq<char>> {
    match condition.r#type {
        ConditionType::SingleEvent => match condition.single_event {
            Some(single) => seq![single.query@],
            None => Seq::empty(),
        },
        ConditionType::Correlation => match condition.correlation {
            Some(correlation) => correlation.sub_queries@.map_values(
                |sub: SentinelOneSubQuery| sub.query@,
            ),
            None => Seq::empty(),
        },
    }
}

/// `details.name`.
pub open spec fn own_name(details: Option<SentinelOneDetails>) -> Option<String> {
    match details {
        Some(details) => details.name,
        None => None,
    }
}

/// `details.description`.
pub open spec fn own_description(details: Option<SentinelOneDetails>) -> Option<String> {
    match details {
        Some(details) => details.description,
        None => None,
    }
}

/// `details.severity`.
pub open spec fn own_severity(details: Option<SentinelOneDetails>) -> Option<String> {
    match details {
        Some(details) => details.severity,
        None => None,
    }
}

/// `details.expiration`, when it sets one.
pub open spec fn until(details: Option<SentinelOneDetails>) -> Option<Seq<char>> {
    match details {
        Some(details) => text_set(details.expiration),
        None => None,
    }
}

/// A span the block sets reads as minutes.
pub open spec fn span_taken(span: Option<String>) -> bool {
    text_set(span) matches Some(span) ==> window_of(span) is Some
}

/// SentinelOne takes the correlation: a query for each sub-query, and a window
/// it can read.
spec fn correlation_taken(correlation: SentinelOneCorrelation, queries: Seq<String>) -> bool {
    &&& queries.len() >= correlation.sub_queries@.len()
    &&& span_taken(Some(correlation.time_window))
}

/// SentinelOne takes the rule: a severity it has, the object its `type` names,
/// queries whose exclusions compile, spans in minutes and a scope to target.
spec fn takes(block: SentinelOneConfig, facts: Facts<'_>) -> bool {
    &&& severity_of(facts.severity@) is Some
    &&& span_taken(block.condition.cool_off)
    &&& facts.queries matches Ok(queries) && match block.condition.r#type {
        ConditionType::SingleEvent => block.condition.single_event is Some && queries@.len() > 0,
        ConditionType::Correlation => block.condition.correlation matches Some(correlation)
            && correlation_taken(correlation, queries@),
    }
    &&& facts.site is Some || facts.account is Some
}

/// `body` is the request of `block`: each value under its member, and nothing
/// else.
spec fn requests(body: Seq<(String, Json)>, block: SentinelOneConfig, facts: Facts<'_>) -> bool {
    &&& takes(block, facts)
    &&& members_at(body, "data"@) matches Some(data) && says(data, block, facts)
    &&& members_at(body, "filter"@) matches Some(filter) && targets(filter, facts)
    &&& only(body, set!["data"@, "filter"@])
}

/// `data` is the STAR rule of `block`.
spec fn says(data: Seq<(String, Json)>, block: SentinelOneConfig, facts: Facts<'_>) -> bool {
    let details = block.details;
    let condition = block.condition;
    let single = condition.r#type is SingleEvent;
    &&& text_at(data, "expirationMode"@) == Some(
        if until(details) is Some {
            "Temporary"@
        } else {
            "Permanent"@
        },
    )
    &&& text_at(data, "name"@) == Some(filled_or(own_name(details), facts.name@))
    &&& text_at(data, "description"@) == Some(
        marked(filled_or(own_description(details), facts.description@), facts.uuid@),
    )
    &&& text_at(data, "queryType"@) == Some(
        if single {
            "events"@
        } else {
            "correlation"@
        },
    )
    &&& severity_of(facts.severity@) matches Some(mapped) && text_at(data, "severity"@) == Some(
        filled_or(own_severity(details), mapped),
    )
    &&& text_at(data, "status"@) == Some(
        if facts.strategy is Disablement {
            "Disabled"@
        } else {
            "Active"@
        },
    )
    &&& match block.response {
        Some(response) => {
            &&& value_of(data, "networkQuarantine"@) == Some(
                Json::Bool(response.network_quarantine),
            )
            &&& text_at(data, "treatAsThreat"@) == Some(threat_of(response.treat_as_threat))
        },
        None => {
            &&& value_of(data, "networkQuarantine"@) is None
            &&& value_of(data, "treatAsThreat"@) is None
        },
    }
    &&& text_at(data, "queryLang"@) == Some("2.0"@)
    &&& text_at(data, "s1ql"@) == if single {
        match facts.queries {
            Ok(queries) => Some(queries@[0]@),
            Err(_) => None,
        }
    } else {
        None
    }
    &&& value_of(data, "s1ql"@) is Some == single
    &&& text_at(data, "expiration"@) == until(details)
    &&& value_of(data, "expiration"@) is Some == until(details) is Some
    &&& match text_set(condition.cool_off) {
        Some(span) => members_at(data, "coolOffSettings"@) matches Some(settings) && minutes_at(
            settings,
            "renotifyMinutes"@,
            span,
        ),
        None => value_of(data, "coolOffSettings"@) is None,
    }
    &&& if single {
        value_of(data, "correlationParams"@) is None
    } else {
        members_at(data, "correlationParams"@) matches Some(params)
            && condition.correlation matches Some(correlation) && facts.queries matches Ok(queries)
            && correlates(params, correlation, queries@)
    }
    &&& only(
        data,
        set![
            "expirationMode"@,
            "name"@,
            "description"@,
            "queryType"@,
            "severity"@,
            "status"@,
            "networkQuarantine"@,
            "treatAsThreat"@,
            "queryLang"@,
            "s1ql"@,
            "expiration"@,
            "coolOffSettings"@,
            "correlationParams"@,
        ],
    )
}

/// `settings` holds the minutes of `span` under `key`, and nothing else.
spec fn minutes_at(settings: Seq<(String, Json)>, key: Seq<char>, span: Seq<char>) -> bool {
    &&& window_of(span) matches Some(minutes) && whole_at(settings, key) == Some(minutes as int)
    &&& only(settings, set![key])
}

/// `params` is the correlation of the block, over `queries`.
spec fn correlates(
    params: Seq<(String, Json)>,
    correlation: SentinelOneCorrelation,
    queries: Seq<String>,
) -> bool {
    let subs = correlation.sub_queries@;
    &&& correlation_taken(correlation, queries)
    &&& text_at(params, "entity"@) == Some(correlation.entity@)
    &&& value_of(params, "matchInOrder"@) == Some(Json::Bool(correlation.match_in_order))
    &&& value_of(params, "subQueries"@) matches Some(Json::Array(items)) && items@.len()
        == subs.len() && forall|i: int|
        0 <= i < subs.len() ==> sub_sent(#[trigger] items@[i], subs[i], queries[i]@)
    &&& match text_set(Some(correlation.time_window)) {
        Some(span) => members_at(params, "timeWindow"@) matches Some(window) && minutes_at(
            window,
            "windowMinutes"@,
            span,
        ),
        None => value_of(params, "timeWindow"@) is None,
    }
    &&& only(params, set!["entity"@, "matchInOrder"@, "subQueries"@, "timeWindow"@])
}

/// `item` is the sub-query `sub`, over `query`.
spec fn sub_sent(item: Json, sub: SentinelOneSubQuery, query: Seq<char>) -> bool {
    item matches Json::Object(members) && whole_at(members@, "matchesRequired"@) == Some(
        sub.matches_required as int,
    ) && text_at(members@, "subQuery"@) == Some(query) && only(
        members@,
        set!["matchesRequired"@, "subQuery"@],
    )
}

/// The value of `key` is a list of the one text.
spec fn one_text_at(members: Seq<(String, Json)>, key: Seq<char>, text: Seq<char>) -> bool {
    value_of(members, key) matches Some(Json::Array(items)) && items@.len() == 1 && (
    items@[0] matches Json::Str(held) && held@ == text)
}

/// `filter` names the tenant's site, else its account, and nothing else.
spec fn targets(filter: Seq<(String, Json)>, facts: Facts<'_>) -> bool {
    match (facts.site, facts.account) {
        (Some(site), _) => one_text_at(filter, "siteIds"@, site@) && only(filter, set!["siteIds"@]),
        (None, Some(account)) => one_text_at(filter, "accountIds"@, account@) && only(
            filter,
            set!["accountIds"@],
        ),
        (None, None) => false,
    }
}

/// `body` asks to delete the rule `id`, and no other.
spec fn deletes(body: Seq<(String, Json)>, id: i64) -> bool {
    &&& members_at(body, "filter"@) matches Some(filter) && value_of(filter, "ids"@) matches Some(
        Json::Array(ids),
    ) && ids@.len() == 1 && ids@[0] == Json::Int(id) && only(filter, set!["ids"@])
    &&& only(body, set!["filter"@])
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn durations_are_minutes() {
        assert_eq!(minutes("30m").unwrap(), 30);
        assert_eq!(minutes("2h").unwrap(), 120);
        assert_eq!(
            minutes("30s").unwrap_err().reason,
            "SentinelOne cannot compile this rule: SentinelOne expects a duration in minutes \
             (30m) or hours (2h), got \"30s\""
        );
        assert!(minutes("xm").is_err());
    }

    /// #2594: a window that is not positive is refused, not sent as
    /// `windowMinutes: -5`.
    #[test]
    fn durations_that_are_not_positive_are_refused() {
        for timespan in ["-5m", "-1h", "0m", "0h", "-0m"] {
            assert_eq!(
                minutes(timespan).unwrap_err().reason,
                format!(
                    "SentinelOne cannot compile this rule: SentinelOne expects a duration in \
                     minutes (30m) or hours (2h), got {timespan:?}"
                ),
            );
        }
        assert_eq!(minutes("1m").unwrap(), 1);
    }

    #[test]
    fn informational_is_low() {
        assert_eq!(severity("Informational").unwrap(), "Low");
        assert_eq!(severity("Critical").unwrap(), "Critical");
        assert!(severity("x").is_err());
    }
}
