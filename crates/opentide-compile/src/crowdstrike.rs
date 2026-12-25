//! CrowdStrike Falcon: the correlation rule a deploy sends to one tenant to
//! create, update or delete it: the body with its `null` values left out.

use opentide_schema::objects::platform::crowdstrike::{
    CrowdstrikeConfig, CrowdstrikeDetails, CrowdstrikeSchedule,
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
#[cfg(verus_keep_ghost)]
use crate::request::{as_set, filled_or, members_at, only, text_at, text_set, value_of, whole_at};
use crate::request::{filled, put_members, put_set, put_text, put_whole};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};

/// The platform's key under `configurations`.
pub const PLATFORM: &str = PlatformId::Crowdstrike.as_str();

/// The platform's display name, in messages.
pub const DISPLAY: &str = "CrowdStrike";

/// The API of a tenant's `api` cloud.
pub fn base_api(domain: &str) -> Result<&'static str, CompileError> {
    Ok(match domain {
        "US-1" => "https://api.crowdstrike.com",
        "US-2" => "https://api.us-2.crowdstrike.com",
        "EU-1" => "https://api.eu-1.crowdstrike.com",
        "US-GOV-1" => "https://api.laggar.gcw.crowdstrike.com",
        "US-GOV-2" => "https://api.falcon.us-gov-2.crowdstrike.mil",
        _ => return Err(CompileError::failed(DISPLAY, "Invalid API Domain")),
    })
}

/// CrowdStrike's severity of an opentide severity.
#[verus_spec(r =>
    ensures
        match severity_of(name@) {
            Some(number) => r matches Ok(is) && is == number,
            None => r is Err,
        },
)]
fn severity(name: &str) -> Result<i64, CompileError> {
    if name == "Informational" {
        Ok(10)
    } else if name == "Low" {
        Ok(30)
    } else if name == "Medium" {
        Ok(50)
    } else if name == "High" {
        Ok(70)
    } else if name == "Critical" {
        Ok(90)
    } else {
        Err(refused("Invalid Severity"))
    }
}

/// `compile_failed` for this platform.
#[verus_verify(external_body)]
fn refused(reason: &str) -> CompileError {
    CompileError::failed(DISPLAY, reason)
}

/// `text` in lower case.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == lowered(text@))]
fn lower(text: &str) -> String {
    text.to_lowercase()
}

/// A timestamp as the API takes it (`fix_datetime`): the instant in UTC,
/// `2025-04-15T19:00:00Z`. One with a `Z` is kept; one with an offset
/// (`+02:00`, `-05:00`) is converted, so the instant does not move; one with
/// neither is read as UTC (`2025-04-15 19:00:00` is `2025-04-15T19:00:00Z`).
/// Text that is not a date and time is left for the API to refuse, with the
/// `Z` the API expects.
// unproved(library): `jiff` reads and writes the instant
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == instant_of(timestamp@))]
pub fn fix_datetime(timestamp: &str) -> String {
    // `…+02:00Z` is one offset too many: the offset is read, the `Z` is not.
    let body = timestamp
        .strip_suffix('Z')
        .filter(|body| ends_in_offset(body))
        .unwrap_or(timestamp);
    if body.contains('Z') {
        return timestamp.to_owned();
    }
    let joined = body.replace(' ', "T");
    if let Ok(at) = joined.parse::<jiff::Timestamp>() {
        return at.to_string();
    }
    if let Ok(at) = joined.parse::<jiff::civil::DateTime>()
        && let Ok(at) = at.to_zoned_datetime(jiff::tz::TimeZone::UTC)
    {
        return at.timestamp().to_string();
    }
    // An instant `jiff` cannot hold (past year 9999 in UTC) keeps its offset,
    // which the API reads; `…-05:00Z` is no timestamp.
    if ends_in_offset(&joined) {
        return joined;
    }
    format!("{joined}Z")
}

/// Whether `text` ends in a `+hh:mm` or `-hh:mm` offset.
fn ends_in_offset(text: &str) -> bool {
    let bytes = text.as_bytes();
    bytes.len() >= 6 && {
        let tail = &bytes[bytes.len() - 6..];
        matches!(tail[0], b'+' | b'-')
            && tail[1].is_ascii_digit()
            && tail[2].is_ascii_digit()
            && tail[3] == b':'
            && tail[4].is_ascii_digit()
            && tail[5].is_ascii_digit()
    }
}

/// The block's query as `tenant` is sent it: with the exclusions that apply
/// there. A rule to delete is not sent, so no entry holds it back.
fn sent_query(
    cx: &Context<'_>,
    rule: &Rule,
    block: &CrowdstrikeConfig,
    strategy: StatusStrategy,
    tenant: &Tenant,
) -> Result<String, CompileError> {
    let query = block.query.as_str();
    if strategy == StatusStrategy::Deletion {
        return Ok(query.to_owned());
    }
    let tenant = deploy::tenant_name(tenant);
    crate::exclusions::compile_block(cx, rule, query, PlatformId::Crowdstrike, tenant)
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))
}

/// The correlation rule body `rule` deploys to `tenant`, what the block leaves
/// out not sent.
///
/// The block is read by `CrowdstrikeConfig`, the model `opentide validate`
/// checks it with (#1951): a block the model refuses fails with
/// `compile_failed` at the field it names.
pub fn body(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Json, CompileError> {
    let Some(written) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
        return Err(refused("Missing Crowdstrike Section"));
    };
    let block: CrowdstrikeConfig = typed::read_block(written, PLATFORM, DISPLAY)?;
    let strategy = deploy::strategy(cx, DISPLAY, &block.status)?;
    let facts = Facts {
        name: &rule.name,
        description: rule.description(),
        uuid: &rule.uuid,
        severity: rule.alert_severity(),
        author: deploy::rule_text(rule, &["metadata", "author"]),
        customer: deploy::setup_text(tenant, "customer_id")
            .split('-')
            .next()
            .unwrap_or_default()
            .to_lowercase(),
        strategy,
        query: sent_query(cx, rule, &block, strategy, tenant)?,
    };
    correlation_rule(&block, &facts).map(Json::Object)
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
    /// The rule's `metadata.author`.
    author: Option<&'a str>,
    /// The tenant's customer id, as the API takes it.
    customer: String,
    strategy: StatusStrategy,
    /// The block's query with the exclusions that apply on the tenant.
    query: String,
}

/// The request of `block`: each field the block sets is under the key the API
/// reads (`requests`), or the rule is refused.
///
/// The block is taken apart field by field, so a field the model gains does not
/// compile until this says what becomes of it.
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => requests(body@, *block, *facts),
            Err(_) => !takes(*block, *facts),
        },
)]
fn correlation_rule(block: &CrowdstrikeConfig, facts: &Facts<'_>) -> Result<Object, CompileError> {
    let CrowdstrikeConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // The name sent is `details.name`.
        name: _,
        // In `facts`: the strategy, and the query with its exclusions.
        status: _,
        query: _,
        exclusions: _,
        contributors,
        details,
        schedule,
    } = block;
    let CrowdstrikeDetails {
        trigger,
        outcome,
        name,
        description,
        severity: own_severity,
        tactic,
        technique,
    } = details;
    let CrowdstrikeSchedule {
        frequency,
        lookback,
        start,
        end,
    } = schedule;
    let severity = severity(filled(own_severity, facts.severity))?;
    let outcome = lower(outcome);
    let trigger = lower(trigger);
    if !(outcome.as_str() == "detection" || outcome.as_str() == "incident")
        || !(trigger.as_str() == "verbose" || trigger.as_str() == "summary")
    {
        // One message for both: a bad trigger is reported as an outcome too.
        return Err(refused("Invalid Crowdstrike outcome value"));
    }
    // Which keys differ.
    proof! {
        reveal_strlit("name");
        reveal_strlit("description");
        reveal_strlit("customer_id");
        reveal_strlit("severity");
        reveal_strlit("search");
        reveal_strlit("operation");
        reveal_strlit("status");
        reveal_strlit("tactic");
        reveal_strlit("technique");
        reveal_strlit("comment");
        reveal_strlit("outcome");
        reveal_strlit("filter");
        reveal_strlit("lookback");
        reveal_strlit("trigger_mode");
        reveal_strlit("schedule");
        reveal_strlit("start_on");
        reveal_strlit("stop_on");
    }
    let mut search = Object::new();
    put_text(&mut search, "outcome", &outcome);
    put_text(&mut search, "filter", &facts.query);
    put_text(&mut search, "lookback", lookback);
    put_text(&mut search, "trigger_mode", &trigger);
    let mut every = "@every ".to_owned();
    every.push_str(frequency);
    let mut definition = Object::new();
    put_text(&mut definition, "definition", &every);
    let mut operation = Object::new();
    put_members(&mut operation, "schedule", definition);
    if let Some(start) = set(start.as_ref()) {
        put_text(&mut operation, "start_on", &fix_datetime(start));
    }
    if let Some(end) = set(end.as_ref()) {
        put_text(&mut operation, "stop_on", &fix_datetime(end));
    }
    let description = marked_description(filled(description, facts.description), facts.uuid);
    let status = match facts.strategy {
        StatusStrategy::Disablement => "inactive",
        _ => "active",
    };
    let mut comment = "Updated by opentide Crowdstrike Deployer - Author(s) : ".to_owned();
    comment.push_str(&credits(contributors, facts.author));
    let mut body = Object::new();
    put_text(&mut body, "name", filled(name, facts.name));
    put_text(&mut body, "description", &description);
    put_text(&mut body, "customer_id", &facts.customer);
    put_whole(&mut body, "severity", severity);
    put_members(&mut body, "search", search);
    put_members(&mut body, "operation", operation);
    put_text(&mut body, "status", status);
    put_set(&mut body, "tactic", tactic.as_ref());
    put_set(&mut body, "technique", technique.as_ref());
    put_text(&mut body, "comment", &comment);
    Ok(body)
}

/// The people the comment credits: the block's contributors, else the author.
#[verus_spec(r => ensures r@ == credited(*contributors, author))]
fn credits(contributors: &Option<Vec<String>>, author: Option<&str>) -> String {
    let mut line = String::new();
    match contributors {
        Some(names) if !names.is_empty() => {
            let mut at = 0;
            proof! { assert(line@ =~= listed(names@.take(0))); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    at <= names@.len(),
                    line@ == listed(names@.take(at as int)),
                decreases names@.len() - at,
            ))]
            while at < names.len() {
                let name = names[at].as_str();
                proof! {
                    assert(names@.take(at + 1).drop_last() =~= names@.take(at as int));
                    assert(names@.take(at + 1).last() == names@[at as int]);
                }
                if !name.is_empty() {
                    if !line.is_empty() {
                        line.push_str(", ");
                    }
                    line.push_str(name);
                    proof! { assert(line@ =~= listed(names@.take(at + 1))); }
                }
                at += 1;
            }
            proof! { assert(names@.take(at as int) =~= names@); }
        }
        _ => {
            if let Some(author) = author {
                line.push_str(author);
                proof! { assert(line@ =~= author@); }
            }
        }
    }
    line
}

/// The one rule an update (`PATCH`) sends: *body* under *id*, with the
/// `tactic` and `technique` the block does not set sent as `""`. The API
/// leaves a field the body omits as the tenant holds it, so a tactic or
/// technique removed from the repository would stay on the tenant; the
/// explicit empty value clears it. A create omits them (nothing is held).
#[must_use]
#[verus_spec(r =>
    ensures
        match *body {
            Json::Object(body) => r matches Json::Object(rule) && updates(body@, id@, rule@),
            _ => r == *body,
        },
)]
pub fn update_rule(body: &Json, id: &str) -> Json {
    match body.copied() {
        Json::Object(mut rule) => {
            proof! {
                reveal_strlit("tactic");
                reveal_strlit("technique");
                reveal_strlit("id");
                reveal_strlit("");
                assert(""@ =~= Seq::<char>::empty());
            }
            if rule.member("tactic").is_none() {
                put_text(&mut rule, "tactic", "");
            }
            if rule.member("technique").is_none() {
                put_text(&mut rule, "technique", "");
            }
            put_text(&mut rule, "id", id);
            Json::Object(rule)
        }
        other => other,
    }
}

/// The writes a deploy sends for `rule` to `tenant`, whose recorded id is
/// `known`: a create (`POST`), an update (`PATCH` of a one-rule list with
/// the id) or a delete (`DELETE ?ids=`), or none for a rule to retire that
/// the tenant never received. The body is the one the deploy sends
/// ([`crate::compiler::Crowdstrike`]).
pub fn compile(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
    known: Option<&str>,
) -> Result<Vec<Write>, CompileError> {
    use crate::compiler::{Compiler, Crowdstrike};
    let status = rule
        .block(PLATFORM)
        .and_then(deploy::status)
        .unwrap_or_default();
    let Some(action) = deploy::action(cx, DISPLAY, &status, known)? else {
        return Ok(Vec::new());
    };
    // The client, which names the cloud, is built before the body. A dry
    // run that reaches no tenant shows the cloud's placeholder.
    let api = deploy::setup_text(tenant, "api");
    let base = if deploy::is_tenant_value(&api) {
        api.as_str()
    } else {
        base_api(&api)?
    };
    let endpoint = format!("{base}/correlation-rules/entities/rules/v1");
    let body = Crowdstrike::body(&Crowdstrike::compile(cx, rule, tenant)?);
    Ok(vec![match action {
        Action::Create => Write::new("POST", endpoint, body),
        Action::Update(id) => Write::new(
            "PATCH",
            endpoint,
            Json::Array(vec![update_rule(&body, &id)]),
        ),
        Action::Delete(id) => {
            let query: String = form_urlencoded::Serializer::new(String::new())
                .append_pair("ids", &id)
                .finish();
            Write::new("DELETE", format!("{endpoint}?{query}"), Json::Null)
        }
    }])
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExCrowdstrikeConfig(CrowdstrikeConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExCrowdstrikeDetails(CrowdstrikeDetails);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExCrowdstrikeSchedule(CrowdstrikeSchedule);

/// What `str::to_lowercase` makes of `text`.
pub uninterp spec fn lowered(text: Seq<char>) -> Seq<char>;

/// `timestamp` as the API takes it ([`fix_datetime`]).
pub uninterp spec fn instant_of(timestamp: Seq<char>) -> Seq<char>;

/// CrowdStrike's number of an opentide severity.
pub open spec fn severity_of(name: Seq<char>) -> Option<int> {
    if name == "Informational"@ {
        Some(10)
    } else if name == "Low"@ {
        Some(30)
    } else if name == "Medium"@ {
        Some(50)
    } else if name == "High"@ {
        Some(70)
    } else if name == "Critical"@ {
        Some(90)
    } else {
        None
    }
}

/// The instant a key sets, as the API takes it.
pub open spec fn instant_set(value: Option<String>) -> Option<Seq<char>> {
    match text_set(value) {
        Some(text) => Some(instant_of(text)),
        None => None,
    }
}

/// `names` with a comma between them, the empty ones left out.
pub open spec fn listed(names: Seq<String>) -> Seq<char>
    decreases names.len(),
{
    if names.len() == 0 {
        Seq::empty()
    } else {
        let before = listed(names.drop_last());
        let name = names.last()@;
        if name.len() == 0 {
            before
        } else if before.len() == 0 {
            name
        } else {
            before + ", "@ + name
        }
    }
}

/// Whom the comment credits.
pub open spec fn credited(contributors: Option<Vec<String>>, author: Option<&str>) -> Seq<char> {
    match contributors {
        Some(names) if names@.len() > 0 => listed(names@),
        _ => match author {
            Some(author) => author@,
            None => Seq::empty(),
        },
    }
}

/// CrowdStrike takes the rule: its severity, its outcome and its trigger are ones it has.
spec fn takes(block: CrowdstrikeConfig, facts: Facts<'_>) -> bool {
    let outcome = lowered(block.details.outcome@);
    let trigger = lowered(block.details.trigger@);
    &&& severity_of(filled_or(block.details.severity, facts.severity@)) is Some
    &&& outcome == "detection"@ || outcome == "incident"@
    &&& trigger == "verbose"@ || trigger == "summary"@
}

/// `body` is the request of `block`: each value under its key, and nothing else.
spec fn requests(body: Seq<(String, Json)>, block: CrowdstrikeConfig, facts: Facts<'_>) -> bool {
    let details = block.details;
    &&& takes(block, facts)
    &&& text_at(body, "name"@) == Some(filled_or(details.name, facts.name@))
    &&& text_at(body, "description"@) == Some(
        marked(filled_or(details.description, facts.description@), facts.uuid@),
    )
    &&& text_at(body, "customer_id"@) == Some(facts.customer@)
    &&& whole_at(body, "severity"@) == severity_of(filled_or(details.severity, facts.severity@))
    &&& members_at(body, "search"@) matches Some(search) && searches(search, block, facts.query@)
    &&& members_at(body, "operation"@) matches Some(operation) && operates(operation, block.schedule)
    &&& text_at(body, "status"@) == Some(
        if facts.strategy is Disablement {
            "inactive"@
        } else {
            "active"@
        },
    )
    &&& text_at(body, "tactic"@) == as_set(details.tactic)
    &&& value_of(body, "tactic"@) is Some == details.tactic is Some
    &&& text_at(body, "technique"@) == as_set(details.technique)
    &&& value_of(body, "technique"@) is Some == details.technique is Some
    &&& text_at(body, "comment"@) == Some(
        "Updated by opentide Crowdstrike Deployer - Author(s) : "@ + credited(
            block.contributors,
            facts.author,
        ),
    )
    &&& only(
        body,
        set![
            "name"@,
            "description"@,
            "customer_id"@,
            "severity"@,
            "search"@,
            "operation"@,
            "status"@,
            "tactic"@,
            "technique"@,
            "comment"@,
        ],
    )
}

/// `search` is the block's search, over `query`.
spec fn searches(
    search: Seq<(String, Json)>,
    block: CrowdstrikeConfig,
    query: Seq<char>,
) -> bool {
    &&& text_at(search, "outcome"@) == Some(lowered(block.details.outcome@))
    &&& text_at(search, "filter"@) == Some(query)
    &&& text_at(search, "lookback"@) == Some(block.schedule.lookback@)
    &&& text_at(search, "trigger_mode"@) == Some(lowered(block.details.trigger@))
    &&& only(search, set!["outcome"@, "filter"@, "lookback"@, "trigger_mode"@])
}

/// `operation` runs the search when the block says.
spec fn operates(operation: Seq<(String, Json)>, schedule: CrowdstrikeSchedule) -> bool {
    &&& members_at(operation, "schedule"@) matches Some(definition) && text_at(
        definition,
        "definition"@,
    ) == Some("@every "@ + schedule.frequency@) && only(definition, set!["definition"@])
    &&& text_at(operation, "start_on"@) == instant_set(schedule.start)
    &&& value_of(operation, "start_on"@) is Some == instant_set(schedule.start) is Some
    &&& text_at(operation, "stop_on"@) == instant_set(schedule.end)
    &&& value_of(operation, "stop_on"@) is Some == instant_set(schedule.end) is Some
    &&& only(operation, set!["schedule"@, "start_on"@, "stop_on"@])
}

/// `rule` is `body` under `id`, with no tactic or technique left unsaid.
pub open spec fn updates(
    body: Seq<(String, Json)>,
    id: Seq<char>,
    rule: Seq<(String, Json)>,
) -> bool {
    &&& text_at(rule, "id"@) == Some(id)
    &&& forall|key: Seq<char>|
        key != "id"@ && value_of(body, key) is Some ==> #[trigger] value_of(rule, key) == value_of(
            body,
            key,
        )
    &&& value_of(body, "tactic"@) is None ==> text_at(rule, "tactic"@) == Some(Seq::<char>::empty())
    &&& value_of(body, "technique"@) is None ==> text_at(rule, "technique"@) == Some(
        Seq::<char>::empty(),
    )
    &&& forall|key: Seq<char>|
        #[trigger] value_of(rule, key) is Some ==> value_of(body, key) is Some || key == "id"@
            || key == "tactic"@ || key == "technique"@
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// `ends_in_offset` reads the last six bytes as `+hh:mm` or `-hh:mm`:
    /// each byte of them, and nothing shorter.
    #[test]
    fn an_offset_is_a_sign_two_digits_a_colon_and_two_digits_at_the_end() {
        for yes in ["+05:30", "-05:30", "x+05:30", "2024-01-01T10:00:00-05:00"] {
            assert!(ends_in_offset(yes), "{yes}");
        }
        for no in [
            "",
            "+05:3",
            "+5:30",
            "-0530",
            "05:30",
            "+05:3x",
            "+05:x0",
            "+05;30",
            "+0a:30",
            "+a5:30",
            "x05:30",
            " 05:30",
            "+05:30x",
            "+05:30Z",
            "abcdef",
            "+05:3\u{e9}",
        ] {
            assert!(!ends_in_offset(no), "{no}");
        }
    }

    /// RFC 0024 §11.2 item 3: the PATCH leaves a field it omits as the tenant
    /// holds it, so an update sends an unset tactic and technique as `""`.
    #[test]
    fn an_update_clears_the_tactic_and_technique_the_block_leaves_out() {
        let body = Json::object([("name", "n".into())]);
        assert_eq!(
            update_rule(&body, "id1").to_compact(),
            r#"{"name":"n","tactic":"","technique":"","id":"id1"}"#
        );
        // Only the one that is missing is filled; ones set stay as written.
        let body = Json::object([("tactic", "TA0002".into())]);
        assert_eq!(
            update_rule(&body, "id1").to_compact(),
            r#"{"tactic":"TA0002","technique":"","id":"id1"}"#
        );
        let body = Json::object([("technique", "T1059".into())]);
        assert_eq!(
            update_rule(&body, "id1").to_compact(),
            r#"{"technique":"T1059","tactic":"","id":"id1"}"#
        );
        // A create sends neither: `body` leaves them out.
        assert_eq!(
            Json::object([("name", "n".into())]).to_compact(),
            r#"{"name":"n"}"#
        );
    }

    const U: &str = "00000000-0000-4000-8003-0000000000ab";

    /// The update body carries the create body's description, marker
    /// included, and adds nothing to it.
    #[test]
    fn an_update_keeps_the_marked_description() {
        let body = Json::object([("description", marked_description("D", U).into())]);
        assert_eq!(
            update_rule(&body, "id1").to_compact(),
            format!(
                r#"{{"description":"D\nopentide: {U}","tactic":"","technique":"","id":"id1"}}"#
            )
        );
    }

    #[test]
    fn timestamps_end_in_z() {
        assert_eq!(fix_datetime("2025-04-15T19:00:00Z"), "2025-04-15T19:00:00Z");
        assert_eq!(
            fix_datetime("2025-04-15 19:00:00+00:00"),
            "2025-04-15T19:00:00Z"
        );
        // Read as UTC without an offset.
        assert_eq!(fix_datetime("2025-04-15 19:00:00"), "2025-04-15T19:00:00Z");
    }

    /// #2951: an offset moves the time to UTC; it is neither dropped (the
    /// instant shifted) nor kept in front of a `Z` (`-05:00Z`).
    #[test]
    fn an_offset_keeps_the_instant() {
        assert_eq!(
            fix_datetime("2024-01-01T10:00:00+02:00"),
            "2024-01-01T08:00:00Z"
        );
        assert_eq!(
            fix_datetime("2024-01-01T10:00:00-05:00"),
            "2024-01-01T15:00:00Z"
        );
        // Past what `jiff` holds, the offset stays and no `Z` follows it; an
        // offset before a `Z` is converted, not kept.
        assert_eq!(
            fix_datetime("9999-12-31T23:59:59-05:00"),
            "9999-12-31T23:59:59-05:00"
        );
        assert_eq!(
            fix_datetime("2024-01-01T10:00:00+02:00Z"),
            "2024-01-01T08:00:00Z"
        );
        // A date rolls over, and a space stands for the `T`.
        assert_eq!(
            fix_datetime("2024-12-31 23:30:00-05:00"),
            "2025-01-01T04:30:00Z"
        );
    }

    #[test]
    fn clouds_and_severities() {
        assert_eq!(
            base_api("EU-1").unwrap(),
            "https://api.eu-1.crowdstrike.com"
        );
        assert!(base_api("EU-2").is_err());
        assert_eq!(severity("High").unwrap(), 70);
        assert!(severity("Severe").is_err());
    }

    #[test]
    fn every_severity_the_model_accepts_compiles() {
        // #1751: `validate` takes these five for `details.severity`, and
        // deploy must map each; one the model refuses is refused here too.
        for name in opentide_schema::objects::platform::SEVERITIES {
            assert!(severity(name).is_ok(), "{name}");
            assert!(severity(&name.to_lowercase()).is_err(), "{name}");
        }
    }
}
