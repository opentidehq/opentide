//! CrowdStrike Falcon: the correlation rule a deploy sends to one tenant to
//! create, update or delete it: the body with its `null` values left out.

use opentide_schema::objects::platform::crowdstrike::CrowdstrikeConfig;
use opentide_schema::platforms::PlatformId;

use crate::Context;
use crate::config::Tenant;
use crate::deploy::{self, Action, Write};
use crate::json::{Json, Object};
use crate::marker;
use crate::rule::{CompileError, Rule};
use crate::sentinel_one::without_nulls;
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
fn severity(name: &str) -> Result<i64, CompileError> {
    Ok(match name {
        "Informational" => 10,
        "Low" => 30,
        "Medium" => 50,
        "High" => 70,
        "Critical" => 90,
        _ => return Err(CompileError::failed(DISPLAY, "Invalid Severity")),
    })
}

/// A timestamp as the API takes it (`fix_datetime`): the instant in UTC,
/// `2025-04-15T19:00:00Z`. One with a `Z` is kept; one with an offset
/// (`+02:00`, `-05:00`) is converted, so the instant does not move; one with
/// neither is read as UTC (`2025-04-15 19:00:00` is `2025-04-15T19:00:00Z`).
/// Text that is not a date and time is left for the API to refuse, with the
/// `Z` the API expects.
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

/// A string the block sets, as written (empty included), or `null`.
fn member(value: Option<&String>) -> Json {
    value.map_or(Json::Null, |text| text.as_str().into())
}

/// *text*, trailing whitespace trimmed, then a line break and the opentide
/// marker line of the rule called *uuid* (#4233): the marker alone when
/// *text* is empty, *text* unchanged when its last line is that marker.
fn marked_description(text: &str, uuid: &str) -> String {
    let text = text.trim_end();
    let line = marker::description_line(uuid);
    if text.is_empty() {
        return line;
    }
    if text
        .lines()
        .next_back()
        .is_some_and(|last| marker::description_marks(last, uuid))
    {
        return text.to_owned();
    }
    format!("{text}\n{line}")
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

/// The correlation rule body `rule` deploys to `tenant`, `null` values left
/// out.
///
/// The block is read by `CrowdstrikeConfig`, the model `opentide validate`
/// checks it with (#1951): a block the model refuses fails with
/// `compile_failed` at the field it names.
pub fn body(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Json, CompileError> {
    let Some(written) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
        return Err(CompileError::failed(DISPLAY, "Missing Crowdstrike Section"));
    };
    let block: CrowdstrikeConfig = typed::read_block(written, PLATFORM, DISPLAY)?;
    let details = &block.details;
    let schedule = &block.schedule;
    let name = set(details.name.as_ref()).map_or_else(|| rule.name.as_str(), |name| name);
    let description = marked_description(
        set(details.description.as_ref()).map_or_else(|| rule.description(), |text| text),
        &rule.uuid,
    );
    let customer_id = deploy::setup_text(tenant, "customer_id")
        .split('-')
        .next()
        .unwrap_or_default()
        .to_lowercase();
    let strategy = deploy::strategy(cx, DISPLAY, &block.status)?;
    let rule_status = if strategy == StatusStrategy::Disablement {
        "inactive"
    } else {
        "active"
    };
    let severity = severity(set(details.severity.as_ref()).unwrap_or(rule.alert_severity()))?;
    let outcome = details.outcome.to_lowercase();
    let trigger_mode = details.trigger.to_lowercase();
    if !matches!(outcome.as_str(), "detection" | "incident")
        || !matches!(trigger_mode.as_str(), "verbose" | "summary")
    {
        // One message for both: a bad trigger is reported as an outcome too.
        return Err(CompileError::failed(
            DISPLAY,
            "Invalid Crowdstrike outcome value",
        ));
    }
    let mut search = Object::new();
    search.insert("outcome".into(), outcome.into());
    search.insert(
        "filter".into(),
        sent_query(cx, rule, &block, strategy, tenant)?.into(),
    );
    search.insert("lookback".into(), schedule.lookback.as_str().into());
    search.insert("trigger_mode".into(), trigger_mode.into());
    let mut definition = Object::new();
    definition.insert(
        "definition".into(),
        format!("@every {}", schedule.frequency).into(),
    );
    let mut operation = Object::new();
    operation.insert("schedule".into(), Json::Object(definition));
    for (at, to) in [(&schedule.start, "start_on"), (&schedule.end, "stop_on")] {
        operation.insert(
            to.into(),
            set(at.as_ref()).map_or(Json::Null, |value| fix_datetime(value).into()),
        );
    }
    let authors: Vec<String> = match block.contributors.as_deref() {
        Some(items) if !items.is_empty() => items
            .iter()
            .filter(|item| !item.is_empty())
            .cloned()
            .collect(),
        _ => deploy::rule_text(rule, &["metadata", "author"])
            .map(str::to_owned)
            .into_iter()
            .collect(),
    };
    let mut body = Object::new();
    body.insert("name".into(), name.into());
    body.insert("description".into(), description.into());
    body.insert("customer_id".into(), customer_id.into());
    body.insert("severity".into(), Json::Int(severity));
    body.insert("search".into(), Json::Object(search));
    body.insert("operation".into(), Json::Object(operation));
    body.insert("status".into(), rule_status.into());
    body.insert("tactic".into(), member(details.tactic.as_ref()));
    body.insert("technique".into(), member(details.technique.as_ref()));
    body.insert(
        "comment".into(),
        format!(
            "Updated by opentide Crowdstrike Deployer - Author(s) : {}",
            authors.join(", ")
        )
        .into(),
    );
    Ok(without_nulls(Json::Object(body)))
}

/// The one rule an update (`PATCH`) sends: *body* under *id*, with the
/// `tactic` and `technique` the block does not set sent as `""`. The API
/// leaves a field the body omits as the tenant holds it, so a tactic or
/// technique removed from the repository would stay on the tenant; the
/// explicit empty value clears it. A create omits them (nothing is held).
#[must_use]
pub fn update_rule(body: &Json, id: &str) -> Json {
    let mut rule = body.clone();
    if let Json::Object(object) = &mut rule {
        for key in ["tactic", "technique"] {
            object
                .entry(key.to_owned())
                .or_insert_with(|| String::new().into());
        }
        object.insert("id".into(), id.into());
    }
    rule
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

    /// #4233: the marker follows the text after one line break, stands alone
    /// for an empty text, and is never written twice.
    #[test]
    fn a_description_ends_with_one_marker_line() {
        assert_eq!(
            marked_description("Finds X.", U),
            format!("Finds X.\nopentide: {U}")
        );
        assert_eq!(marked_description("", U), format!("opentide: {U}"));
        assert_eq!(marked_description("  \n", U), format!("opentide: {U}"));
        let marked = format!("Finds X.\nopentide: {U}");
        assert_eq!(marked_description(&marked, U), marked);
        assert_eq!(
            marked_description("Finds X.  \n\n", U),
            format!("Finds X.\nopentide: {U}")
        );
        // #4262: a lone `\r` ends a line, so this one is marked already.
        let marked = format!("Finds X.\ropentide: {U}");
        assert_eq!(marked_description(&marked, U), marked);
        // A mention among words, a longer uuid or another rule's marker is
        // not this rule's marker.
        for other in [
            format!("see opentide: {U}"),
            format!("opentide: {U}0"),
            "opentide: 00000000-0000-4000-8003-000000000052".to_owned(),
            format!("opentide: {U}\nmore"),
            format!("opentide: {}", U.to_uppercase()),
        ] {
            assert_eq!(
                marked_description(&other, U),
                format!("{other}\nopentide: {U}"),
                "{other}"
            );
        }
    }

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
