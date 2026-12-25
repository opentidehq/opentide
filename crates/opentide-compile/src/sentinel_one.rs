//! SentinelOne: the STAR custom detection rule a deploy sends to one tenant
//! to create, update or delete it: the body with its `null` values left out.

use opentide_schema::objects::platform::sentinel_one::{
    ConditionType, SentinelOneCondition, SentinelOneConfig, SentinelOneDetails,
    SentinelOneResponse, TreatAsThreat,
};
use opentide_schema::platforms::PlatformId;

use crate::Context;
use crate::config::Tenant;
use crate::deploy::{self, Action, Write};
use crate::json::{Json, Object};
use crate::marker;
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
fn severity(name: &str) -> Result<&'static str, CompileError> {
    Ok(match name {
        "Informational" | "Low" => "Low",
        "Medium" => "Medium",
        "High" => "High",
        "Critical" => "Critical",
        other => return Err(CompileError::failed(DISPLAY, &format!("{other:?}"))),
    })
}

/// `value` without its `null` members and items.
pub fn without_nulls(value: Json) -> Json {
    match value {
        Json::Object(object) => Json::Object(
            object
                .into_iter()
                .filter(|(_, value)| !value.is_null())
                .map(|(key, value)| (key, without_nulls(value)))
                .collect(),
        ),
        Json::Array(items) => Json::Array(
            items
                .into_iter()
                .filter(|value| !value.is_null())
                .map(without_nulls)
                .collect(),
        ),
        other => other,
    }
}

/// The rule body `rule` deploys to `tenant` (`DetectionRule`: `data` and
/// `filter`), `null` values left out.
///
/// The block is read by `SentinelOneConfig`, the model `opentide validate`
/// checks it with (#1951): a block the model refuses
/// fails with `compile_failed` at the field it names.
pub fn body(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Json, CompileError> {
    let Some(written) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
        return Err(bare());
    };
    let block: SentinelOneConfig = typed::read_block(written, PLATFORM, DISPLAY)?;
    let mut basics = Basics {
        name: Json::Str(rule.name.clone()),
        description: Json::Str(rule.description().to_owned()),
        expiration_mode: "Permanent",
        severity: Json::Str(severity(rule.alert_severity())?.to_owned()),
        expiration: Json::Null,
    };
    let strategy = deploy::strategy(cx, DISPLAY, &block.status)?;
    let rule_status = if strategy == StatusStrategy::Disablement {
        "Disabled"
    } else {
        "Active"
    };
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
    if let Some(details) = &block.details {
        basics.apply(details);
    }
    let (treat_as_threat, network_quarantine) = response_settings(block.response.as_ref());
    let condition = &block.condition;
    let mut cool_off = Json::Null;
    if let Some(span) = set(condition.cool_off.as_ref()) {
        let mut settings = Object::new();
        settings.insert("renotifyMinutes".into(), Json::Int(minutes(span)?));
        cool_off = Json::Object(settings);
    }
    let mut data = Object::new();
    data.insert("expirationMode".into(), basics.expiration_mode.into());
    data.insert("name".into(), basics.name);
    data.insert(
        "description".into(),
        Json::Str(marked_description(&basics.description, &rule.uuid)),
    );
    let (s1ql, correlation_params) = condition_fields(condition, &sent, &mut data)?;
    data.insert("severity".into(), basics.severity);
    data.insert("status".into(), rule_status.into());
    data.insert("networkQuarantine".into(), network_quarantine);
    data.insert("treatAsThreat".into(), treat_as_threat);
    data.insert("queryLang".into(), "2.0".into());
    data.insert("s1ql".into(), s1ql);
    data.insert("expiration".into(), basics.expiration);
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
    data.insert("coolOffSettings".into(), cool_off);
    data.insert("correlationParams".into(), correlation_params);
    let filter = target_filter(tenant)?;
    let mut body = Object::new();
    body.insert("data".into(), Json::Object(data));
    body.insert("filter".into(), Json::Object(filter));
    Ok(without_nulls(Json::Object(body)))
}

/// `description` with the opentide marker line (#4228) as its last line, so
/// that deploy can find on the tenant the rule it created: the description
/// without its trailing whitespace, one line break, then the marker; the
/// marker alone for an empty description; the description as it is (less
/// its trailing whitespace) when it already ends in the marker line of
/// `uuid`.
fn marked_description(description: &Json, uuid: &str) -> String {
    let text = match description {
        Json::Str(text) => text.trim_end(),
        _ => "",
    };
    let line = marker::description_line(uuid);
    if marker::description_marks(text, uuid) {
        return text.to_owned();
    }
    if text.is_empty() {
        line
    } else {
        format!("{text}\n{line}")
    }
}

/// What a rule's `details` may override of its own name, description and
/// severity, and the expiration it sets.
struct Basics {
    name: Json,
    description: Json,
    expiration_mode: &'static str,
    severity: Json,
    expiration: Json,
}

impl Basics {
    /// The filled members of the block's `details`.
    fn apply(&mut self, details: &SentinelOneDetails) {
        if let Some(value) = set(details.name.as_ref()) {
            self.name = value.into();
        }
        if let Some(value) = set(details.description.as_ref()) {
            self.description = value.into();
        }
        if let Some(value) = set(details.severity.as_ref()) {
            self.severity = value.into();
        }
        if let Some(value) = set(details.expiration.as_ref()) {
            self.expiration_mode = "Temporary";
            self.expiration = value.into();
        }
    }
}

/// `treatAsThreat` and `networkQuarantine`, from the block's `response`.
fn response_settings(response: Option<&SentinelOneResponse>) -> (Json, Json) {
    match response {
        Some(response) => (
            match response.treat_as_threat {
                TreatAsThreat::No => "UNDEFINED",
                TreatAsThreat::Malicious => "Malicious",
                TreatAsThreat::Suspicious => "Suspicious",
            }
            .into(),
            Json::Bool(response.network_quarantine),
        ),
        None => (Json::Null, Json::Null),
    }
}

/// `queryType` (put in `data`) and the query of a single-event or a
/// correlation condition: `s1ql` and `correlationParams`.
fn condition_fields(
    condition: &SentinelOneCondition,
    sent: &dyn Fn(&str) -> Result<String, CompileError>,
    data: &mut Object,
) -> Result<(Json, Json), CompileError> {
    match condition.r#type {
        ConditionType::SingleEvent => {
            let Some(single) = &condition.single_event else {
                return Err(bare());
            };
            data.insert("queryType".into(), "events".into());
            Ok((sent(&single.query)?.into(), Json::Null))
        }
        ConditionType::Correlation => {
            let Some(correlation) = &condition.correlation else {
                return Err(bare());
            };
            let sub_queries = correlation
                .sub_queries
                .iter()
                .map(|item| {
                    let mut sub = Object::new();
                    sub.insert("matchesRequired".into(), Json::Int(item.matches_required));
                    sub.insert("subQuery".into(), sent(&item.query)?.into());
                    Ok(Json::Object(sub))
                })
                .collect::<Result<Vec<_>, CompileError>>()?;
            let mut window = Json::Null;
            if let Some(span) = set(Some(&correlation.time_window)) {
                let mut settings = Object::new();
                settings.insert("windowMinutes".into(), Json::Int(minutes(span)?));
                window = Json::Object(settings);
            }
            let mut params = Object::new();
            params.insert("entity".into(), correlation.entity.as_str().into());
            params.insert(
                "matchInOrder".into(),
                Json::Bool(correlation.match_in_order),
            );
            params.insert("subQueries".into(), Json::Array(sub_queries));
            params.insert("timeWindow".into(), window);
            data.insert("queryType".into(), "correlation".into());
            Ok((Json::Null, Json::Object(params)))
        }
    }
}

/// The tenant's `filter`: its site, else its account.
fn target_filter(tenant: &Tenant) -> Result<Object, CompileError> {
    let mut filter = Object::new();
    if let Some(site) = deploy::setup(tenant, "site_id").filter(|site| site.is_filled()) {
        filter.insert("accountIds".into(), Json::Null);
        filter.insert(
            "siteIds".into(),
            Json::Array(vec![Json::Str(Json::to_text(site))]),
        );
    } else if let Some(account) = deploy::setup(tenant, "account_id").filter(|id| id.is_filled()) {
        filter.insert(
            "accountIds".into(),
            Json::Array(vec![Json::Str(Json::to_text(account))]),
        );
        filter.insert("siteIds".into(), Json::Null);
    } else {
        return Err(CompileError::failed(
            DISPLAY,
            "the tenant sets neither site_id nor account_id",
        ));
    }
    Ok(filter)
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
        Action::Delete(id) => {
            let mut ids = Object::new();
            ids.insert("ids".into(), Json::Array(vec![Json::Int(numeric(&id)?)]));
            let mut filter = Object::new();
            filter.insert("filter".into(), Json::Object(ids));
            Write::new("DELETE", endpoint, Json::Object(filter))
        }
    }])
}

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
    fn nulls_are_left_out_at_every_depth() {
        let value: Json =
            serde_json::from_str(r#"{"a":null,"b":[null,{"c":null,"d":1}],"e":false}"#).unwrap();
        assert_eq!(
            without_nulls(value).to_compact(),
            r#"{"b":[{"d":1}],"e":false}"#
        );
    }

    #[test]
    fn informational_is_low() {
        assert_eq!(severity("Informational").unwrap(), "Low");
        assert_eq!(severity("Critical").unwrap(), "Critical");
        assert!(severity("x").is_err());
    }
}
