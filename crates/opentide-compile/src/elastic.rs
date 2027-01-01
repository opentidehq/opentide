//! Elastic Security: a rule as a Detection Engine rule body, its ATT&CK
//! `threat` included, with its keys in a fixed order.
//!
//! The block is read by `ElasticConfig`, the model `opentide validate` checks
//! it with (#1951; `typed::read_block`), and the body is built from
//! the model's fields: their defaults are present, a field the block leaves
//! out is left out, and the keys of a nested object are in the model's field
//! order whatever order the file writes them in, so the body does not depend
//! on how the YAML is laid out.

use indexmap::IndexMap;
use opentide_schema::objects::any::Any;
use opentide_schema::objects::platform::elastic::{
    ElasticActions, ElasticCardinality, ElasticConfig, ElasticEql, ElasticExceptionList,
    ElasticExceptions, ElasticFilter, ElasticGuide, ElasticIntegration, ElasticMachineLearning,
    ElasticNewTerms, ElasticOverrides, ElasticRequiredField, ElasticRiskScoreMapping,
    ElasticScheduling, ElasticSeverityMapping, ElasticSuppression, ElasticThreatEntry,
    ElasticThreatGroup, ElasticThreatMatch, ElasticThreshold, ElasticTimeline, IntegrationChoice,
    JobId, QueryLanguage, RiskChoice, RuleType, SeverityChoice,
};
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::elastic::{
    ElasticRisk, ElasticSeverity, EqualsOperator, ExceptionListType, FieldType, KibanaSeverity,
    MappingType, MissingFieldsStrategy, NamespaceType,
};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::technique;
use serde::Serialize;
use vstd::prelude::*;

use crate::Context;
use crate::attack::{TACTIC_ORDER, non_enterprise, tactic, techniques};
use crate::config::Tenant;
use crate::deploy;
use crate::duration;
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::request::{
    added, array_at, as_set, got_of, lemma_added_twice, members_at, none_of, only, same_outside,
    string_of, text_at, text_or_absent, text_set, texts_at, texts_or_absent, value_of, views,
    whole_at,
};
use crate::request::{add_once, each, got, put, put_members, put_set, put_text, put_texts, put_whole};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::rule_query::field;
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};
#[cfg(verus_keep_ghost)]
use opentide_core::duration::duration_spec;
use opentide_core::duration::{ELASTIC_MAX_SECONDS, duration_seconds};
use opentide_core::text;

/// The platform's display name, in messages.
pub const DISPLAY: &str = "Elastic";

/// The platform's key in a rule's `configurations`.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Elastic.as_str();

/// Reveals the keys of the rule's identity, level and schedule, so that two differ.
#[cfg(verus_keep_ghost)]
macro_rules! reveal_head_keys {
    () => {
        reveal_strlit("rule_id");
        reveal_strlit("type");
        reveal_strlit("name");
        reveal_strlit("description");
        reveal_strlit("enabled");
        reveal_strlit("severity");
        reveal_strlit("risk_score");
        reveal_strlit("interval");
        reveal_strlit("from");
        reveal_strlit("to");
    };
}
/// Reveals the keys of [`put_rules`].
#[cfg(verus_keep_ghost)]
macro_rules! reveal_rule_keys {
    () => {
        reveal_strlit("language");
        reveal_strlit("query");
        reveal_strlit("data_view_id");
        reveal_strlit("index");
        reveal_strlit("filters");
        reveal_strlit("threshold");
        reveal_strlit("new_terms_fields");
        reveal_strlit("history_window_start");
        reveal_strlit("timestamp_field");
        reveal_strlit("event_category_override");
        reveal_strlit("tiebreaker_field");
        reveal_strlit("threat_index");
        reveal_strlit("threat_query");
        reveal_strlit("threat_language");
        reveal_strlit("threat_filters");
        reveal_strlit("threat_indicator_path");
        reveal_strlit("threat_mapping");
        reveal_strlit("machine_learning_job_id");
        reveal_strlit("anomaly_threshold");
    };
}
/// Reveals the keys of [`put_responses`].
#[cfg(verus_keep_ghost)]
macro_rules! reveal_response_keys {
    () => {
        reveal_strlit("severity_mapping");
        reveal_strlit("risk_score_mapping");
        reveal_strlit("rule_name_override");
        reveal_strlit("timestamp_override");
        reveal_strlit("timestamp_override_fallback_disabled");
        reveal_strlit("actions");
        reveal_strlit("response_actions");
        reveal_strlit("timeline_id");
        reveal_strlit("timeline_title");
        reveal_strlit("max_signals");
        reveal_strlit("alert_suppression");
    };
}
/// Reveals the keys of [`put_about`].
#[cfg(verus_keep_ghost)]
macro_rules! reveal_about_keys {
    () => {
        reveal_strlit("investigation_fields");
        reveal_strlit("required_fields");
        reveal_strlit("related_integrations");
        reveal_strlit("setup");
        reveal_strlit("false_positives");
        reveal_strlit("building_block_type");
        reveal_strlit("exceptions_list");
        reveal_strlit("tags");
        reveal_strlit("author");
        reveal_strlit("references");
        reveal_strlit("note");
        reveal_strlit("threat");
    };
}

/// The text of a model's closed set (`RuleType`, `QueryLanguage`, …) as the
/// block writes it.
// unproved(library): serde writes a variant's name
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == literal_of(*value))]
fn literal<T: Serialize>(value: &T) -> Json {
    Json::from_serialize(value).unwrap_or(Json::Null)
}

/// A mapping the model keeps as it is written (`notify`, `respond`, a raw
/// filter) as JSON, its keys in the order written.
// unproved(library): the values are the parser's nodes, which Verus does not read
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == written_of(*map))]
fn written(map: &IndexMap<String, Any>) -> Json {
    Json::Object(
        map.iter()
            .map(|(key, value)| (key.clone(), Json::from_node(value.node())))
            .collect(),
    )
}

/// A duration field's text, unless it is longer than [`ELASTIC_MAX_SECONDS`],
/// which the model refuses too (`duration`, #1982): its seconds would
/// saturate into the payload. The rule is refused naming `field` (under
/// `configurations.elastic`).
#[verus_spec(r =>
    ensures
        match r {
            Ok(held) => held@ == text@ && !too_long(text@),
            Err(_) => too_long(text@),
        },
)]
fn bounded<'t>(text: &'t str, field: &str) -> Result<&'t str, CompileError> {
    if let Ok(seconds) = duration_seconds(text, true) {
        if seconds > ELASTIC_MAX_SECONDS {
            return Err(unbounded(text, field));
        }
    }
    Ok(text)
}

/// The refusal of a duration past [`ELASTIC_MAX_SECONDS`].
// unproved(no-promise): the wording of a refusal
#[verus_verify(external_body)]
fn unbounded(text: &str, field: &str) -> CompileError {
    let mut path = vec!["configurations", "elastic"];
    path.extend(field.split('.'));
    CompileError::invalid_rule(format!(
        "configurations.elastic.{field} {text:?} is longer than a rule can be deployed \
         with: at most {ELASTIC_MAX_SECONDS} seconds"
    ))
    .at(&path)
}

/// `configurations.elastic.<field>` is absent.
// unproved(no-promise): the wording of a refusal
#[verus_verify(external_body)]
fn missing(field: &str) -> CompileError {
    let mut path = vec!["configurations", "elastic"];
    path.extend(field.split('.'));
    CompileError::new(
        CompileCode::MissingField,
        format!("configurations.elastic.{field} is missing"),
        None,
    )
    .at(&path)
}

fn failed(message: impl std::fmt::Display) -> CompileError {
    CompileError::failed(DISPLAY, &message.to_string())
}

/// A duration as Elastic date math.
// unproved(library): `duration::elastic_date_math`, proved in opentide-core, with
// the refusal's words added here
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(math) => date_math_of(text@) == Some(math@),
            Err(_) => date_math_of(text@) is None,
        },
)]
fn date_math(text: &str) -> Result<String, CompileError> {
    duration::elastic_date_math(text).map_err(failed)
}

/// The look-back window: `interval` and `lookback` together, in Kibana's form.
// unproved(library): `elastic_seconds`, `elastic_window` and `elastic_format`,
// each proved in opentide-core
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(window) => window_of(interval@, lookback@) == Some(window@),
            Err(_) => window_of(interval@, lookback@) is None,
        },
)]
fn look_back(interval: &str, lookback: &str) -> Result<String, CompileError> {
    // Exact: both are at most `ELASTIC_MAX_SECONDS` (#1982, proved in opentide-core).
    Ok(duration::elastic_format(
        opentide_core::duration::elastic_window(
            duration::elastic_seconds(interval, false).map_err(failed)?,
            duration::elastic_seconds(lookback, true).map_err(failed)?,
        ),
    ))
}

/// A duration as an amount of the largest of hours, minutes and seconds that
/// holds it exactly.
// unproved(library): `duration::elastic_amount`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok((value, unit)) => amount_of(text@) == Some((value as int, unit@)),
            Err(_) => amount_of(text@) is None,
        },
)]
fn amount(text: &str) -> Result<(i64, String), CompileError> {
    let (amount, unit) = duration::elastic_amount(text, "hms").map_err(failed)?;
    Ok((i64::try_from(amount).unwrap_or(i64::MAX), unit.to_string()))
}

/// `text` as `Json::to_text` writes it.
// unproved(library): serde writes a value that is not a string
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == json_text(*value))]
fn text_of(value: &Json) -> String {
    value.to_text()
}

/// `text` without the blanks at its end.
// unproved(library): `str::trim_end`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == trimmed_end_of(text@))]
fn trimmed_end(text: &str) -> String {
    text.trim_end().to_owned()
}

/// `text` without the blanks around it, in lower case.
// unproved(library): `str::trim` and `str::to_lowercase`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == lower_trimmed_of(text@))]
fn lower_trimmed(text: &str) -> String {
    text.trim().to_lowercase()
}

/// Whether the value holds something ([`Json::is_filled`]).
// unproved(library): the object's length is `IndexMap`'s
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == holds_something(*value))]
fn is_filled(value: &Json) -> bool {
    value.is_filled()
}

/// The phrase filter of the `field`/`value` shorthand.
#[verus_spec(r => ensures phrases(r, *field, *value, negate))]
fn phrase(field: &Json, value: &Json, negate: bool) -> Json {
    let field_name = text_of(field);
    proof! {
        reveal_strlit("query");
        reveal_strlit("key");
        reveal_strlit("negate");
        reveal_strlit("disabled");
        reveal_strlit("type");
        reveal_strlit("params");
        reveal_strlit("meta");
    }
    let mut params = Object::new();
    put(&mut params, "query", value.copied());
    let mut meta = Object::new();
    put(&mut meta, "key", field.copied());
    put(&mut meta, "negate", Json::Bool(negate));
    put(&mut meta, "disabled", Json::Bool(false));
    put_text(&mut meta, "type", "phrase");
    put_members(&mut meta, "params", params);
    let mut matched = Object::new();
    put(&mut matched, &field_name, value.copied());
    proof! { reveal_strlit("match_phrase"); }
    let mut query = Object::new();
    put_members(&mut query, "match_phrase", matched);
    let mut out = Object::new();
    put_members(&mut out, "meta", meta);
    put_members(&mut out, "query", query);
    Json::Object(out)
}

/// A filter of the block (`filters`): the `field`/`value` shorthand becomes a
/// phrase filter; a raw one is sent with the model's fields in their order,
/// `negate` always.
#[verus_spec(r => ensures filter_of(r, *filter))]
fn compile_filter(filter: &ElasticFilter) -> Json {
    let ElasticFilter {
        field,
        value,
        negate,
        meta,
        query,
    } = filter;
    if meta.is_none() && query.is_none() {
        if let Some(field) = field {
            let key = Json::Str(field.as_str().to_owned());
            let value = match value {
                Some(value) => Json::Str(value.as_str().to_owned()),
                None => Json::Null,
            };
            let sent = phrase(&key, &value, *negate);
            proof! { assert(phrases(sent, key, value, *negate)); }
            return sent;
        }
    }
    proof! {
        reveal_strlit("field");
        reveal_strlit("value");
        reveal_strlit("negate");
        reveal_strlit("meta");
        reveal_strlit("query");
    }
    let mut out = Object::new();
    put_set(&mut out, "field", field.as_ref());
    put_set(&mut out, "value", value.as_ref());
    put(&mut out, "negate", Json::Bool(*negate));
    if let Some(meta) = meta {
        put(&mut out, "meta", written(meta));
    }
    if let Some(query) = query {
        put(&mut out, "query", written(query));
    }
    Json::Object(out)
}

/// The member of `json` at `key`, unless absent or `null`.
#[verus_spec(r =>
    ensures
        r matches Some(value) ==> stated(*json, key@) == Some(*value),
        r is None ==> stated(*json, key@) is None,
)]
fn set_member<'j>(json: &'j Json, key: &str) -> Option<&'j Json> {
    match got(json, key) {
        Some(Json::Null) => None,
        other => other,
    }
}

/// A filter of the indicator side (`threat.filters`: `{field, value, negate}`
/// or a raw filter, kept as written): the shorthand becomes a phrase filter;
/// anything else is sent as it is.
#[verus_spec(r => ensures threat_filter_of(r, *entry))]
fn compile_threat_filter(entry: &Json) -> Json {
    if set_member(entry, "meta").is_none() && set_member(entry, "query").is_none() {
        if let Some(field) = set_member(entry, "field") {
            let value = match got(entry, "value") {
                Some(value) => value.copied(),
                None => Json::Null,
            };
            let negate = match got(entry, "negate") {
                Some(Json::Bool(true)) => true,
                _ => false,
            };
            return phrase(field, &value, negate);
        }
    }
    entry.copied()
}

/// A filter of `threat.filters`, as the model holds it.
#[verus_spec(r => ensures threat_filter_of(r, written_of(*map)))]
fn threat_filter(map: &IndexMap<String, Any>) -> Json {
    compile_threat_filter(&written(map))
}

/// A response action (`compile_response`).
#[verus_spec(r => ensures response_of(r, *action))]
fn compile_response(action: &Json) -> Json {
    proof! {
        reveal_strlit("command");
        reveal_strlit("comment");
        reveal_strlit("field");
        reveal_strlit("overwrite");
        reveal_strlit("config");
        reveal_strlit("action_type_id");
        reveal_strlit("params");
    }
    if let Some(command) = got(action, "endpoint") {
        let mut params = Object::new();
        put(&mut params, "command", command.copied());
        if let Some(comment) = got(action, "comment") {
            if is_filled(comment) {
                put(&mut params, "comment", comment.copied());
            }
        }
        let field = match got(action, "field") {
            Some(field) => {
                if is_filled(field) {
                    Some(field)
                } else {
                    None
                }
            }
            None => None,
        };
        let kills = match command {
            Json::Str(command) => {
                command.as_str() == "kill-process" || command.as_str() == "suspend-process"
            }
            _ => false,
        };
        if let Some(field) = field {
            let mut config = Object::new();
            put(&mut config, "field", field.copied());
            put(&mut config, "overwrite", Json::Bool(false));
            put_members(&mut params, "config", config);
        } else if kills {
            let mut config = Object::new();
            put_text(&mut config, "field", "process.entity_id");
            put(&mut config, "overwrite", Json::Bool(true));
            put_members(&mut params, "config", config);
        }
        let mut out = Object::new();
        put_text(&mut out, "action_type_id", ".endpoint");
        put_members(&mut out, "params", params);
        return Json::Object(out);
    }
    if let Some(osquery) = got(action, "osquery") {
        let mut out = Object::new();
        put_text(&mut out, "action_type_id", ".osquery");
        put(&mut out, "params", osquery.copied());
        return Json::Object(out);
    }
    action.copied()
}

/// A response action, as the model holds it.
#[verus_spec(r => ensures response_of(r, written_of(*map)))]
fn response_action(map: &IndexMap<String, Any>) -> Json {
    compile_response(&written(map))
}

/// An integration: a package name, or a mapping with its version (`*` when
/// unset).
#[verus_spec(r => ensures r matches Json::Object(out) && integration_of(out@, *entry))]
fn related_integration(entry: &IntegrationChoice) -> Json {
    proof! {
        reveal_strlit("package");
        reveal_strlit("integration");
        reveal_strlit("version");
    }
    let mut out = Object::new();
    match entry {
        IntegrationChoice::Package(package) => {
            put_text(&mut out, "package", package);
            put_text(&mut out, "version", "*");
        }
        IntegrationChoice::Detailed(detailed) => {
            let ElasticIntegration {
                package,
                integration,
                version,
            } = detailed;
            put_text(&mut out, "package", package);
            put_set(&mut out, "integration", integration.as_ref());
            put_text(&mut out, "version", version);
        }
    }
    Json::Object(out)
}

/// The Elastic severity and its default risk score: of the block's `severity`
/// (a level, or `severity.default` unless empty), else the rule's
/// `response.alert_severity`, else `Informational`, compared in lower case.
// FINDING (#5280): a value that is none of the five is sent as informational;
// elastic-1.0 says it is invalid and never compiled to a fallback.
#[verus_spec(r =>
    ensures
        (r.0@, r.1 as int) == level_of(
            lower_trimmed_of(level_name(severity, match response {
                Some(response) => Some(response@),
                None => None,
            })),
        ),
)]
fn level(severity: Option<&SeverityChoice>, response: Option<&str>) -> (&'static str, i64) {
    let alert = match response {
        Some(response) => response,
        None => "Informational",
    };
    let raw = match severity {
        Some(SeverityChoice::Mapped(severity)) => {
            if severity.default.is_empty() {
                alert
            } else {
                severity.default.as_str()
            }
        }
        Some(SeverityChoice::Level(text)) => text.as_str(),
        None => alert,
    };
    let key = lower_trimmed(raw);
    let key = key.as_str();
    if key == "low" {
        ("low", 21)
    } else if key == "medium" {
        ("medium", 47)
    } else if key == "high" {
        ("high", 73)
    } else if key == "critical" {
        ("critical", 99)
    } else {
        ("low", 1)
    }
}

/// The tenant's `setup` values the compiler reads; `None` compiles as no
/// tenant does (`index` and `tags` unset, suppression on).
#[verus_verify(external_derive)]
#[derive(Debug, Clone, Default)]
pub struct Setup {
    /// `index`: the index patterns of a block that sets neither `index` nor
    /// `data_view_id` and is neither ES|QL nor machine learning.
    pub index: Option<Vec<String>>,
    /// `tags`: added to every rule's tags, after the marker tag and before the
    /// block's own.
    pub tags: Vec<String>,
    /// `suppression`: whether the tenant sends alert suppression.
    pub suppression: bool,
    /// The tenant's name, which its exclusions are keyed on; empty when no
    /// tenant is named.
    pub tenant: String,
}

impl Setup {
    /// The setup of a configured tenant (`[[tenants]]` of
    /// `platforms/elastic.toml`): `index` and `tags` when lists of strings,
    /// `suppression` unless `false`.
    pub fn from_tenant(tenant: &Tenant) -> Self {
        let list = |key: &str| match tenant.setup.get(key) {
            Some(Json::Array(items)) => Some(
                items
                    .iter()
                    .filter_map(|item| item.as_str().map(str::to_owned))
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        };
        Self {
            index: list("index"),
            tags: list("tags").unwrap_or_default(),
            suppression: !matches!(tenant.setup.get("suppression"), Some(Json::Bool(false))),
            tenant: tenant.name.clone(),
        }
    }

    /// What a rule compiles with when no tenant is named.
    pub fn none() -> Self {
        Self {
            index: None,
            tags: Vec::new(),
            suppression: true,
            tenant: String::new(),
        }
    }
}

/// A rule compiled for one tenant ([`crate::compiler::Elastic`]): the
/// Kibana rule, and the rule's `elastic` block as the model dumps it, which
/// the Elasticsearch checks read before the rule is written.
#[derive(Debug, Clone)]
pub struct ElasticRule {
    /// The Detection Engine body ([`compile`]).
    pub payload: Json,
    /// The block as the model dumps it ([`crate::preview::config_dump`]);
    /// `None` when the rule has no filled `elastic` block.
    pub block: Option<Json>,
}

/// The body a deploy sends for `compiled` (the connector's deploy body):
/// `{"payload": <Kibana rule>, "block": <elastic block>}`, without `block`
/// when there is none.
pub fn deploy_body(compiled: &ElasticRule) -> Json {
    let mut request = Object::new();
    request.insert("payload".into(), compiled.payload.clone());
    if let Some(block) = &compiled.block {
        request.insert("block".into(), block.clone());
    }
    Json::Object(request)
}

/// The tag every rule opentide writes to Kibana carries first: the product
/// name, lower case, as every other platform's marker writes it.
#[verus_verify]
pub const MARKER_TAG: &str = "opentide";

/// The tag opentide 0.28.1 and earlier wrote in [`MARKER_TAG`]'s place. Rules
/// a deploy of those releases wrote still carry it until their next update,
/// so whatever reads a tenant's rules back treats it as the marker too.
pub const LEGACY_MARKER_TAG: &str = "OpenTide";

/// Whether `tag` is the marker opentide writes, or wrote before 0.29.
pub fn is_marker_tag(tag: &str) -> bool {
    tag == MARKER_TAG || tag == LEGACY_MARKER_TAG
}

/// The Detection Engine body of `rule` for a tenant with `setup`.
///
/// A block the model refuses fails with `compile_failed` at the field it
/// names (`typed::read_block`); a block with no `elastic` table is read as
/// an empty one, which the model refuses for its `status`.
pub fn compile(cx: &Context<'_>, rule: &Rule, setup: &Setup) -> Result<Json, CompileError> {
    let empty = Json::Object(Object::new());
    let block: ElasticConfig =
        typed::read_block(rule.block(PLATFORM).unwrap_or(&empty), PLATFORM, DISPLAY)?;
    let strategy = cx
        .statuses
        .strategy(&block.status)
        .map_err(|error| failed(error.to_string()))?;
    let schedule = schedule_of(block.scheduling.as_ref())?;
    // A rule to delete is not sent, so no entry holds it back.
    let excluded = if strategy == StatusStrategy::Deletion {
        None
    } else {
        exclusion(cx, rule, &block, &setup.tenant)?
    };
    let response_severity = rule
        .response()
        .and_then(|response| response.get("alert_severity"))
        .and_then(Json::as_str)
        .filter(|text| !text.is_empty());
    let (authors, references) = provenance(rule);
    let facts = Facts {
        uuid: &rule.uuid,
        rule_name: rule
            .data
            .get("name")
            .filter(|name| name.is_filled())
            .cloned(),
        description: rule.description().trim_end(),
        strategy,
        response_severity,
        schedule,
        excluded,
        authors,
        references,
        analysis: rule
            .response()
            .and_then(|response| response.get("procedure"))
            .and_then(|procedure| procedure.get("analysis"))
            .filter(|value| value.is_filled())
            .map(Json::to_text),
        threat: threat(cx, rule),
    };
    detection_rule(&block, setup, facts).map(Json::Object)
}

/// What the request says that the block and the tenant's `setup` do not.
#[verus_verify]
struct Facts<'a> {
    uuid: &'a str,
    /// The rule's `name`, which a block with none takes.
    rule_name: Option<Json>,
    /// The rule's description, without the blanks at its end.
    description: &'a str,
    strategy: StatusStrategy,
    /// The rule's `response.alert_severity`, unless empty.
    response_severity: Option<&'a str>,
    /// What [`schedule_of`] reads in the block's `scheduling`.
    schedule: Schedule,
    /// What the exclusions that apply on the tenant do to the rule.
    excluded: Option<Excluded>,
    /// The rule's `metadata.author` and `contributors`, each once.
    authors: Vec<String>,
    /// The rule's public references, in the order of their keys.
    references: Vec<Json>,
    /// The rule's `response.procedure.analysis`, if it holds something.
    analysis: Option<String>,
    /// The ATT&CK `threat` of the rule's techniques.
    threat: Vec<Json>,
}

/// What the exclusions that apply on a tenant do to a rule.
#[verus_verify]
enum Excluded {
    /// An `esql` rule's query, the entries written into it.
    Query(String),
    /// The negated filter of any other rule.
    Filter(Json),
}

/// The block's exclusions for `tenant` (elastic-1.0, "Exclusions"): into an
/// `esql` rule's query, else one negated filter after the block's `filters`.
/// A `machine_learning` rule takes none, which
/// [`crate::exclusions::unsupported`] refuses.
fn exclusion(
    cx: &Context<'_>,
    rule: &Rule,
    block: &ElasticConfig,
    tenant: &str,
) -> Result<Option<Excluded>, CompileError> {
    let rule_type = block.r#type;
    if rule_type == RuleType::MachineLearning {
        return Ok(None);
    }
    let query = block.query.as_deref().map_or("", str::trim_end);
    let compiled = crate::exclusions::compile_block(cx, rule, query, PlatformId::Elastic, tenant)
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))?;
    // With no entry that applies, the query comes back as it was.
    if compiled == query {
        return Ok(None);
    }
    if rule_type == RuleType::Esql {
        return Ok(Some(Excluded::Query(compiled)));
    }
    let filter = Json::parse(&compiled).map_err(|error| failed(error.to_string()))?;
    Ok(Some(Excluded::Filter(filter)))
}

/// The rule's authors and public references.
// unproved(no-promise): the rule's metadata, not the block: which names and
// links it lists, in the order `tests/elastic_typed.rs` holds
fn provenance(rule: &Rule) -> (Vec<String>, Vec<Json>) {
    let metadata = rule.data.get("metadata");
    let author = metadata.and_then(|metadata| field(metadata, "author"));
    let contributors = deploy::texts(metadata.and_then(|metadata| field(metadata, "contributors")));
    let candidates = author
        .into_iter()
        .map(Json::to_text)
        .chain(contributors)
        .filter(|name| !name.is_empty());
    let authors = text::unique(candidates);
    let mut references = Vec::new();
    if let Some(Json::Object(public)) = rule
        .data
        .get("references")
        .and_then(|references| field(references, "public"))
        && !public.is_empty()
    {
        let mut keys: Vec<&String> = public.keys().collect();
        if keys.iter().all(|key| key.trim().parse::<i64>().is_ok()) {
            keys.sort_by_key(|key| key.trim().parse::<i64>().unwrap_or_default());
        } else {
            keys.sort();
        }
        references = keys.into_iter().map(|key| public[key].clone()).collect();
    }
    (authors, references)
}

/// What a Detection Engine rule's block schedules.
#[verus_verify]
struct Schedule {
    /// `scheduling.max_alerts`.
    max_alerts: Option<i64>,
    /// The `interval` (default `5m`), as date math.
    interval: String,
    /// The look-back window, interval and `lookback` together, in Kibana's form.
    window: String,
}

/// The block's `scheduling`: its interval and the window it looks back over.
#[verus_spec(r =>
    ensures
        match r {
            Ok(schedule) => scheduled(
                schedule.max_alerts,
                schedule.interval@,
                schedule.window@,
                scheduling,
            ),
            Err(_) => !schedulable(scheduling),
        },
)]
fn schedule_of(scheduling: Option<&ElasticScheduling>) -> Result<Schedule, CompileError> {
    let (interval, lookback, max_alerts) = match scheduling {
        Some(scheduling) => {
            let ElasticScheduling {
                interval,
                lookback,
                max_alerts,
            } = scheduling;
            (interval.as_str(), lookback.as_str(), *max_alerts)
        }
        None => ("5m", "1m", None),
    };
    let interval = bounded(interval, "scheduling.interval")?;
    let lookback = bounded(lookback, "scheduling.lookback")?;
    let window = look_back(interval, lookback)?;
    let interval = date_math(interval)?;
    Ok(Schedule {
        max_alerts,
        interval,
        window,
    })
}

/// The `risk_score`: the block's `risk` as a number, or its `score`, else the
/// severity's default.
#[verus_spec(r => ensures r == risk_of(risk, default_risk))]
fn risk_score_of(risk: Option<&RiskChoice>, default_risk: i64) -> i64 {
    let score = match risk {
        Some(RiskChoice::Score(score)) => Some(*score),
        Some(RiskChoice::Mapped(risk)) => risk.score,
        None => None,
    };
    match score {
        Some(score) => score,
        None => default_risk,
    }
}

/// The request of `block` for a tenant with `setup`: each field the block sets
/// is under the key Kibana reads ([`requests`]), or the rule is refused.
///
/// The block is taken apart field by field, so a field the model gains does not
/// compile until this says what becomes of it. The keys after the rule's
/// identity are put in three parts ([`put_rules`], [`put_responses`],
/// [`put_about`]), each proved on its own and then only carried over the next.
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => requests(body@, *block, *setup, facts),
            Err(_) => !takes(*block, *setup),
        },
)]
fn detection_rule(
    block: &ElasticConfig,
    setup: &Setup,
    facts: Facts<'_>,
) -> Result<Object, CompileError> {
    let ElasticConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // `author` is the rule's `metadata` (elastic-1.0, "Deploy").
        contributors: _,
        // In `facts`: the strategy, the schedule and the exclusions.
        status: _,
        scheduling: _,
        exclusions: _,
        // Sent here.
        name,
        r#type: rule_type,
        severity,
        risk,
        // Sent by `put_rules`.
        query: _,
        language: _,
        index: _,
        data_view_id: _,
        filters: _,
        threshold: _,
        new_terms: _,
        eql: _,
        threat: _,
        machine_learning: _,
        // Sent by `put_responses`, with `severity.mapping` and `risk.mapping`.
        overrides: _,
        actions: _,
        suppression: _,
        // Sent by `put_about`.
        highlighted_fields: _,
        required_fields: _,
        integration: _,
        guide: _,
        false_positives: _,
        building_block: _,
        exceptions: _,
        tags: _,
    } = block;
    let Setup {
        index: tenant_index,
        tags: tenant_tags,
        suppression: tenant_suppresses,
        // Which exclusions apply: in `facts`.
        tenant: _,
    } = setup;
    let Facts {
        uuid,
        rule_name,
        description,
        strategy,
        response_severity,
        schedule,
        excluded,
        authors,
        references,
        analysis,
        threat,
    } = facts;
    // Which keys differ.
    proof! {
        reveal_head_keys!();
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
    }
    let mut body = Object::new();
    put_text(&mut body, "rule_id", uuid);
    put(&mut body, "type", literal(rule_type));
    if !name.is_empty() {
        put_text(&mut body, "name", name);
    } else {
        match rule_name {
            Some(rule_name) => {
                put(&mut body, "name", rule_name);
            }
            None => put_text(&mut body, "name", ""),
        }
    }
    put_text(&mut body, "description", description);
    let enabled = !matches!(strategy, StatusStrategy::Disablement);
    put(&mut body, "enabled", Json::Bool(enabled));
    let (level_sent, default_risk) = level(severity.as_ref(), response_severity);
    put_text(&mut body, "severity", level_sent);
    put_whole(&mut body, "risk_score", risk_score_of(risk.as_ref(), default_risk));
    put_text(&mut body, "interval", &schedule.interval);
    let mut from = "now-".to_owned();
    from.push_str(&schedule.window);
    put_text(&mut body, "from", &from);
    put_text(&mut body, "to", "now");
    proof_decl! { let ghost head = body@; }
    proof! {
        assert(headed(head, *block, facts));
        assert(only(head, head_keys()));
        assert(none_of(head, rule_keys())) by {
            reveal_head_keys!();
            reveal_rule_keys!();
        }
    }
    put_rules(&mut body, block, tenant_index.as_ref(), excluded)?;
    proof_decl! { let ghost ruled_body = body@; }
    proof! {
        assert(none_of(ruled_body, response_keys())) by {
            reveal_head_keys!();
            reveal_rule_keys!();
            reveal_response_keys!();
        }
    }
    put_responses(&mut body, block, *tenant_suppresses, schedule.max_alerts)?;
    proof_decl! { let ghost responded_body = body@; }
    proof! {
        assert(none_of(responded_body, about_keys())) by {
            reveal_head_keys!();
            reveal_rule_keys!();
            reveal_response_keys!();
            reveal_about_keys!();
        }
    }
    proof_decl! {
        let ghost sent_authors = authors@;
        let ghost sent_references = references@;
        let ghost sent_threat = threat@;
    }
    put_about(&mut body, block, tenant_tags, &authors, analysis.as_ref(), (references, threat));
    proof! {
        assert forall|key: Seq<char>| head_keys().contains(key) implies #[trigger] value_of(
            body@,
            key,
        ) == value_of(head, key) by {
            reveal_head_keys!();
            reveal_rule_keys!();
            reveal_response_keys!();
            reveal_about_keys!();
        }
        lemma_headed_kept(head, body@, *block, facts);
        assert forall|key: Seq<char>| rule_keys().contains(key) implies #[trigger] value_of(
            body@,
            key,
        ) == value_of(ruled_body, key) by {
            reveal_rule_keys!();
            reveal_response_keys!();
            reveal_about_keys!();
        }
        lemma_ruled_kept(ruled_body, body@, *block, *setup, facts.excluded);
        assert forall|key: Seq<char>| response_keys().contains(key) implies #[trigger] value_of(
            body@,
            key,
        ) == value_of(responded_body, key) by {
            reveal_response_keys!();
            reveal_about_keys!();
        }
        lemma_responded_kept(responded_body, body@, *block, *setup, facts.schedule.max_alerts);
    }
    Ok(body)
}

/// The query, the rule type's own fields, the indicator match and the
/// machine-learning job.
#[verus_spec(r =>
    requires
        none_of(old(body)@, rule_keys()),
    ensures
        match r {
            Ok(()) => ruled(final(body)@, *block, tenant_index, excluded)
                && same_outside(old(body)@, final(body)@, rule_keys()),
            Err(_) => !windowed(held(&block.new_terms)),
        },
)]
fn put_rules(
    body: &mut Object,
    block: &ElasticConfig,
    tenant_index: Option<&Vec<String>>,
    excluded: Option<Excluded>,
) -> Result<(), CompileError> {
    proof! { reveal_rule_keys!(); }
    put_query(body, block, tenant_index, excluded);
    put_rule_type(
        body,
        block.threshold.as_ref(),
        block.new_terms.as_ref(),
        block.eql.as_ref(),
    )?;
    put_indicator(body, block.threat.as_ref());
    put_machine_learning(body, block.machine_learning.as_ref());
    proof! { reveal(ruled); }
    Ok(())
}

/// The mappings, the overrides, the actions, the most alerts and the
/// suppression.
#[verus_spec(r =>
    requires
        none_of(old(body)@, response_keys()),
    ensures
        match r {
            Ok(()) => responded(final(body)@, *block, tenant_suppresses, max_alerts)
                && same_outside(old(body)@, final(body)@, response_keys()),
            Err(_) => !suppressible(
                held(&block.suppression),
                tenant_suppresses,
                block.r#type is Threshold,
            ),
        },
)]
fn put_responses(
    body: &mut Object,
    block: &ElasticConfig,
    tenant_suppresses: bool,
    max_alerts: Option<i64>,
) -> Result<(), CompileError> {
    proof! { reveal_response_keys!(); }
    put_mappings(
        body,
        block.severity.as_ref(),
        block.risk.as_ref(),
        block.overrides.as_ref(),
    );
    put_actions(body, block.actions.as_ref());
    if let Some(max) = max_alerts {
        put_whole(body, "max_signals", max);
    }
    let is_threshold = matches!(block.r#type, RuleType::Threshold);
    put_suppression(body, block.suppression.as_ref(), tenant_suppresses, is_threshold)?;
    proof! { reveal(responded); }
    Ok(())
}

/// What tells an analyst about the rule: the fields to show, the guide, the
/// exception lists, the tags, the authors, the note and the ATT&CK `threat`.
#[verus_spec(
    requires
        none_of(old(body)@, about_keys()),
    ensures
        described(
            final(body)@,
            *block,
            tenant_tags@,
            authors@,
            analysis,
            rule.0@,
            rule.1@,
        ),
        same_outside(old(body)@, final(body)@, about_keys()),
)]
fn put_about(
    body: &mut Object,
    block: &ElasticConfig,
    tenant_tags: &[String],
    authors: &[String],
    analysis: Option<&String>,
    rule: (Vec<Json>, Vec<Json>),
) {
    let (references, threat) = rule;
    proof! { reveal_about_keys!(); }
    put_fields(
        body,
        block.highlighted_fields.as_ref(),
        block.required_fields.as_ref(),
        block.integration.as_ref(),
    );
    put_guidance(
        body,
        block.guide.as_ref(),
        block.false_positives.as_ref(),
        block.building_block,
        block.exceptions.as_ref(),
    );
    put_provenance(body, tenant_tags, block.tags.as_ref(), authors, references);
    put_note(body, block.guide.as_ref(), analysis);
    if !threat.is_empty() {
        put(body, "threat", Json::Array(threat));
    }
    proof! { reveal(described); }
}

/// `language`, `query`, `data_view_id`, `index` and `filters`.
#[verus_spec(
    requires
        none_of(old(body)@, query_keys()),
    ensures
        queried(
            final(body)@,
            block.r#type,
            held(&block.query),
            held(&block.language),
            held(&block.data_view_id),
            held(&block.index),
            tenant_index,
            held(&block.filters),
            excluded,
        ),
        same_outside(old(body)@, final(body)@, query_keys()),
)]
fn put_query(
    body: &mut Object,
    block: &ElasticConfig,
    tenant_index: Option<&Vec<String>>,
    excluded: Option<Excluded>,
) {
    // `put_rules` sends the rest of the block's fields.
    let ElasticConfig {
        r#type: rule_type,
        query,
        language,
        data_view_id,
        index,
        filters,
        ..
    } = block;
    proof! { reveal_rule_keys!(); }
    let esql = matches!(rule_type, RuleType::Esql);
    let learning = matches!(rule_type, RuleType::MachineLearning);
    match rule_type {
        RuleType::Eql => {
            put_text(body, "language", "eql");
        }
        RuleType::Esql => {
            put_text(body, "language", "esql");
        }
        RuleType::MachineLearning => {}
        _ => match language {
            Some(language) => {
                put(body, "language", literal(language));
            }
            None => put_text(body, "language", "kuery"),
        },
    }
    let (rewritten, exclusion) = match excluded {
        Some(Excluded::Query(query)) => (Some(query), None),
        Some(Excluded::Filter(filter)) => (None, Some(filter)),
        None => (None, None),
    };
    let mut queried = false;
    if let Some(query) = query {
        if !learning {
            match &rewritten {
                Some(rewritten) => put_text(body, "query", rewritten),
                None => put_text(body, "query", &trimmed_end(query)),
            }
            queried = true;
        }
    }
    let view = set(data_view_id.as_ref());
    if let Some(view) = view {
        put_text(body, "data_view_id", view);
    } else if !esql && !learning {
        let index = match index.as_ref() {
            Some(index) if !index.is_empty() => Some(index),
            _ => tenant_index,
        };
        if let Some(index) = index {
            if !index.is_empty() {
                put_texts(body, "index", index);
            }
        }
    }
    // A query only the exclusions write goes after the index.
    if !queried {
        if let Some(rewritten) = &rewritten {
            put_text(body, "query", rewritten);
        }
    }
    let written = match filters {
        Some(filters) if !esql && !learning => Some(each(filters.as_slice(), compile_filter)),
        _ => None,
    };
    let sent = match (written, exclusion) {
        (Some(mut sent), Some(exclusion)) => {
            sent.push(exclusion);
            Some(sent)
        }
        (Some(sent), None) => Some(sent),
        (None, Some(exclusion)) => Some(vec![exclusion]),
        (None, None) => None,
    };
    if let Some(sent) = sent {
        put(body, "filters", Json::Array(sent));
    }
}

/// The fields of a threshold, new-terms or EQL rule.
#[verus_spec(r =>
    requires
        none_of(old(body)@, rule_type_keys()),
    ensures
        match r {
            Ok(()) => typed_by(final(body)@, threshold, new_terms, eql)
                && same_outside(old(body)@, final(body)@, rule_type_keys()),
            Err(_) => !windowed(new_terms),
        },
)]
fn put_rule_type(
    body: &mut Object,
    threshold: Option<&ElasticThreshold>,
    new_terms: Option<&ElasticNewTerms>,
    eql: Option<&ElasticEql>,
) -> Result<(), CompileError> {
    proof! { reveal_rule_keys!(); }
    if let Some(threshold) = threshold {
        let out = threshold_of(threshold);
        put_members(body, "threshold", out);
    }
    if let Some(new_terms) = new_terms {
        let ElasticNewTerms {
            fields,
            history_window_start,
        } = new_terms;
        put_texts(body, "new_terms_fields", fields);
        let start = bounded(history_window_start, "new_terms.history_window_start")?;
        let mut since = "now-".to_owned();
        since.push_str(&date_math(start)?);
        put_text(body, "history_window_start", &since);
    }
    if let Some(eql) = eql {
        let ElasticEql {
            timestamp_field,
            event_category_override,
            tiebreaker_field,
        } = eql;
        put_set(body, "timestamp_field", timestamp_field.as_ref());
        put_set(body, "event_category_override", event_category_override.as_ref());
        put_set(body, "tiebreaker_field", tiebreaker_field.as_ref());
    }
    Ok(())
}

/// A `threshold`.
#[verus_spec(r => ensures thresholds(r@, *threshold))]
fn threshold_of(threshold: &ElasticThreshold) -> Object {
    let ElasticThreshold {
        field,
        value,
        cardinality,
    } = threshold;
    proof! {
        reveal_strlit("field");
        reveal_strlit("value");
        reveal_strlit("cardinality");
    }
    let mut out = Object::new();
    put_texts(&mut out, "field", field);
    put_whole(&mut out, "value", *value);
    if let Some(cardinality) = cardinality {
        let ElasticCardinality { field, value } = cardinality;
        let mut counted = Object::new();
        put_text(&mut counted, "field", field);
        put_whole(&mut counted, "value", *value);
        put(&mut out, "cardinality", Json::Array(vec![Json::Object(counted)]));
    }
    out
}

/// The indicator-match (`threat_*`) fields.
#[verus_spec(
    requires
        none_of(old(body)@, indicator_keys()),
    ensures
        indicated(final(body)@, threat),
        same_outside(old(body)@, final(body)@, indicator_keys()),
)]
fn put_indicator(body: &mut Object, threat: Option<&ElasticThreatMatch>) {
    proof! { reveal_rule_keys!(); }
    if let Some(threat) = threat {
        let ElasticThreatMatch {
            index,
            query,
            language,
            mapping,
            filters,
            indicator_path,
        } = threat;
        put_texts(body, "threat_index", index);
        put_text(body, "threat_query", query);
        if let Some(language) = language {
            put(body, "threat_language", literal(language));
        }
        if let Some(filters) = filters {
            put(
                body,
                "threat_filters",
                Json::Array(each(filters.as_slice(), threat_filter)),
            );
        }
        put_set(body, "threat_indicator_path", indicator_path.as_ref());
        put(
            body,
            "threat_mapping",
            Json::Array(each(mapping.as_slice(), threat_group)),
        );
    }
}

/// A group of `threat.mapping`.
#[verus_spec(r => ensures r matches Json::Object(out) && grouped(out@, *group))]
fn threat_group(group: &ElasticThreatGroup) -> Json {
    let ElasticThreatGroup { entries } = group;
    proof! { reveal_strlit("entries"); }
    let mut out = Object::new();
    put(&mut out, "entries", Json::Array(each(entries.as_slice(), threat_entry)));
    Json::Object(out)
}

/// An entry of a `threat.mapping` group.
#[verus_spec(r => ensures r matches Json::Object(out) && mapped(out@, *entry))]
fn threat_entry(entry: &ElasticThreatEntry) -> Json {
    let ElasticThreatEntry {
        field,
        value,
        r#type: kind,
        negate,
    } = entry;
    proof! {
        reveal_strlit("type");
        reveal_strlit("field");
        reveal_strlit("value");
        reveal_strlit("negate");
    }
    let mut out = Object::new();
    put(&mut out, "type", literal(kind));
    put_text(&mut out, "field", field);
    put_text(&mut out, "value", value);
    if let Some(negate) = negate {
        put(&mut out, "negate", Json::Bool(*negate));
    }
    Json::Object(out)
}

/// The machine-learning fields.
#[verus_spec(
    requires
        none_of(old(body)@, learning_keys()),
    ensures
        learned(final(body)@, machine_learning),
        same_outside(old(body)@, final(body)@, learning_keys()),
)]
fn put_machine_learning(body: &mut Object, machine_learning: Option<&ElasticMachineLearning>) {
    proof! { reveal_rule_keys!(); }
    if let Some(machine_learning) = machine_learning {
        let ElasticMachineLearning {
            job_id,
            anomaly_threshold,
        } = machine_learning;
        match job_id {
            JobId::One(job) => put_text(body, "machine_learning_job_id", job),
            JobId::Many(jobs) => put_texts(body, "machine_learning_job_id", jobs),
        }
        put_whole(body, "anomaly_threshold", *anomaly_threshold);
    }
}

/// The severity and risk mappings and the overrides.
#[verus_spec(
    requires
        none_of(old(body)@, mapping_keys()),
    ensures
        remapped(final(body)@, severity, risk, overrides),
        same_outside(old(body)@, final(body)@, mapping_keys()),
)]
fn put_mappings(
    body: &mut Object,
    severity: Option<&SeverityChoice>,
    risk: Option<&RiskChoice>,
    overrides: Option<&ElasticOverrides>,
) {
    proof! { reveal_response_keys!(); }
    if let Some(SeverityChoice::Mapped(severity)) = severity {
        if let Some(mapping) = &severity.mapping {
            if !mapping.is_empty() {
                put(
                    body,
                    "severity_mapping",
                    Json::Array(each(mapping.as_slice(), severity_rule)),
                );
            }
        }
    }
    if let Some(RiskChoice::Mapped(risk)) = risk {
        if let Some(mapping) = &risk.mapping {
            if !mapping.is_empty() {
                put(
                    body,
                    "risk_score_mapping",
                    Json::Array(each(mapping.as_slice(), risk_rule)),
                );
            }
        }
    }
    if let Some(overrides) = overrides {
        let ElasticOverrides {
            name,
            timestamp,
            disable_fallback,
        } = overrides;
        put_set(body, "rule_name_override", name.as_ref());
        put_set(body, "timestamp_override", timestamp.as_ref());
        if let Some(disabled) = disable_fallback {
            put(
                body,
                "timestamp_override_fallback_disabled",
                Json::Bool(*disabled),
            );
        }
    }
}

/// An entry of `severity.mapping`.
#[verus_spec(r => ensures r matches Json::Object(out) && severity_ruled(out@, *entry))]
fn severity_rule(entry: &ElasticSeverityMapping) -> Json {
    let ElasticSeverityMapping {
        field,
        value,
        operator,
        severity,
    } = entry;
    proof! {
        reveal_strlit("field");
        reveal_strlit("value");
        reveal_strlit("operator");
        reveal_strlit("severity");
    }
    let mut out = Object::new();
    put_text(&mut out, "field", field);
    put_text(&mut out, "value", value);
    put(&mut out, "operator", literal(operator));
    put(&mut out, "severity", literal(severity));
    Json::Object(out)
}

/// An entry of `risk.mapping`.
#[verus_spec(r => ensures r matches Json::Object(out) && risk_ruled(out@, *entry))]
fn risk_rule(entry: &ElasticRiskScoreMapping) -> Json {
    let ElasticRiskScoreMapping {
        field,
        operator,
        value,
    } = entry;
    proof! {
        reveal_strlit("field");
        reveal_strlit("value");
        reveal_strlit("operator");
    }
    let mut out = Object::new();
    put_text(&mut out, "field", field);
    put(&mut out, "operator", literal(operator));
    put_text(&mut out, "value", value);
    Json::Object(out)
}

/// The actions, the response actions and the timeline.
#[verus_spec(
    requires
        none_of(old(body)@, action_keys()),
    ensures
        acted(final(body)@, actions),
        same_outside(old(body)@, final(body)@, action_keys()),
)]
fn put_actions(body: &mut Object, actions: Option<&ElasticActions>) {
    proof! { reveal_response_keys!(); }
    if let Some(actions) = actions {
        let ElasticActions {
            notify,
            respond,
            timeline,
        } = actions;
        if let Some(notify) = notify {
            put(body, "actions", Json::Array(each(notify.as_slice(), written)));
        }
        if let Some(respond) = respond {
            put(
                body,
                "response_actions",
                Json::Array(each(respond.as_slice(), response_action)),
            );
        }
        if let Some(timeline) = timeline {
            let ElasticTimeline { id, title } = timeline;
            put_set(body, "timeline_id", id.as_ref());
            put_set(body, "timeline_title", title.as_ref());
        }
    }
}

/// The alert suppression, for a tenant that takes it.
#[verus_spec(r =>
    requires
        none_of(old(body)@, suppression_keys()),
    ensures
        match r {
            Ok(()) => suppressed(final(body)@, suppression, tenant_suppresses, threshold)
                && same_outside(old(body)@, final(body)@, suppression_keys()),
            Err(_) => !suppressible(suppression, tenant_suppresses, threshold),
        },
)]
fn put_suppression(
    body: &mut Object,
    suppression: Option<&ElasticSuppression>,
    tenant_suppresses: bool,
    threshold: bool,
) -> Result<(), CompileError> {
    proof! { reveal_response_keys!(); }
    if let Some(suppression) = suppression {
        if tenant_suppresses {
            let ElasticSuppression {
                group_by,
                duration,
                missing_fields_strategy,
            } = suppression;
            proof! {
                reveal_strlit("group_by");
                reveal_strlit("duration");
                reveal_strlit("value");
                reveal_strlit("unit");
                reveal_strlit("missing_fields_strategy");
            }
            let mut out = Object::new();
            // A threshold rule is suppressed by its threshold's fields: it
            // takes a `duration` only.
            if !threshold {
                match group_by {
                    Some(group_by) => put_texts(&mut out, "group_by", group_by),
                    None => return Err(missing("suppression.group_by")),
                }
            }
            if let Some(window) = set(duration.as_ref()) {
                let window = bounded(window, "suppression.duration")?;
                let (value, unit) = amount(window)?;
                let mut held = Object::new();
                put_whole(&mut held, "value", value);
                put_text(&mut held, "unit", &unit);
                put_members(&mut out, "duration", held);
            }
            if !threshold {
                put(
                    &mut out,
                    "missing_fields_strategy",
                    literal(missing_fields_strategy),
                );
            }
            put_members(body, "alert_suppression", out);
        }
    }
    Ok(())
}

/// `required`, sorted by name; the sort is stable, so fields of one name keep
/// their order.
// unproved(library): the standard library's sort
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@.map_values(|field: &ElasticRequiredField| *field).to_multiset()
            == required@.to_multiset(),
)]
fn by_name(required: &[ElasticRequiredField]) -> Vec<&ElasticRequiredField> {
    let mut sorted: Vec<_> = required.iter().collect();
    sorted.sort_by(|a, b| a.name.cmp(&b.name));
    sorted
}

/// A required field.
#[verus_spec(r => ensures r matches Json::Object(out) && required_as(out@, **field))]
fn required_field(field: &&ElasticRequiredField) -> Json {
    let ElasticRequiredField { name, r#type: kind } = *field;
    proof! {
        reveal_strlit("name");
        reveal_strlit("type");
    }
    let mut out = Object::new();
    put_text(&mut out, "name", name);
    put(&mut out, "type", literal(kind));
    Json::Object(out)
}

/// The investigation fields, the required fields and the integrations.
#[verus_spec(
    requires
        none_of(old(body)@, field_keys()),
    ensures
        fielded(final(body)@, highlighted_fields, required_fields, integration),
        same_outside(old(body)@, final(body)@, field_keys()),
)]
fn put_fields(
    body: &mut Object,
    highlighted_fields: Option<&Vec<String>>,
    required_fields: Option<&Vec<ElasticRequiredField>>,
    integration: Option<&Vec<IntegrationChoice>>,
) {
    proof! { reveal_about_keys!(); }
    if let Some(fields) = highlighted_fields {
        if !fields.is_empty() {
            proof! { reveal_strlit("field_names"); }
            let mut investigation = Object::new();
            put_texts(&mut investigation, "field_names", fields);
            put_members(body, "investigation_fields", investigation);
        }
    }
    if let Some(required) = required_fields {
        if !required.is_empty() {
            let sorted = by_name(required.as_slice());
            let sent = each(sorted.as_slice(), required_field);
            proof_decl! {
                let ghost order = sorted@.map_values(|field: &ElasticRequiredField| *field);
            }
            proof! {
                assert(order.to_multiset() == required@.to_multiset());
                order.to_multiset_ensures();
                required@.to_multiset_ensures();
            }
            put(body, "required_fields", Json::Array(sent));
        }
    }
    if let Some(integrations) = integration {
        if !integrations.is_empty() {
            put(
                body,
                "related_integrations",
                Json::Array(each(integrations.as_slice(), related_integration)),
            );
        }
    }
}

/// An exception list of the block.
#[verus_spec(r => ensures r matches Json::Object(out) && listed_as(out@, *list))]
fn exception_list(list: &ElasticExceptionList) -> Json {
    let ElasticExceptionList {
        id,
        list_id,
        namespace_type,
        r#type: kind,
    } = list;
    proof! {
        reveal_strlit("id");
        reveal_strlit("list_id");
        reveal_strlit("namespace_type");
        reveal_strlit("type");
    }
    let mut out = Object::new();
    put_text(&mut out, "id", id);
    put_text(&mut out, "list_id", list_id);
    put(&mut out, "namespace_type", literal(namespace_type));
    put(&mut out, "type", literal(kind));
    Json::Object(out)
}

/// Elastic's endpoint exception list.
#[verus_spec(r => ensures r matches Json::Object(out) && endpoint_list(out@))]
fn endpoint_exceptions() -> Json {
    proof! {
        reveal_strlit("id");
        reveal_strlit("list_id");
        reveal_strlit("namespace_type");
        reveal_strlit("type");
    }
    let mut out = Object::new();
    put_text(&mut out, "id", "endpoint_list");
    put_text(&mut out, "list_id", "endpoint_list");
    put_text(&mut out, "namespace_type", "agnostic");
    put_text(&mut out, "type", "endpoint");
    Json::Object(out)
}

/// The setup guide, the false positives, the building-block type and the
/// exception lists.
#[verus_spec(
    requires
        none_of(old(body)@, guidance_keys()),
    ensures
        guided(final(body)@, guide, false_positives, building_block, exceptions),
        same_outside(old(body)@, final(body)@, guidance_keys()),
)]
fn put_guidance(
    body: &mut Object,
    guide: Option<&ElasticGuide>,
    false_positives: Option<&Vec<String>>,
    building_block: bool,
    exceptions: Option<&ElasticExceptions>,
) {
    proof! { reveal_about_keys!(); }
    if let Some(guide) = guide {
        if let Some(text) = set(guide.setup.as_ref()) {
            put_text(body, "setup", &trimmed_end(text));
        }
    }
    if let Some(positives) = false_positives {
        if !positives.is_empty() {
            put_texts(body, "false_positives", positives);
        }
    }
    if building_block {
        put_text(body, "building_block_type", "default");
    }
    if let Some(exceptions) = exceptions {
        let ElasticExceptions { endpoint, lists } = exceptions;
        let mut sent = match lists {
            Some(lists) => each(lists.as_slice(), exception_list),
            None => Vec::new(),
        };
        // The model's list types are `detection` and `rule_default`: no list
        // of the block is the endpoint's.
        if *endpoint {
            sent.push(endpoint_exceptions());
        }
        if !sent.is_empty() {
            put(body, "exceptions_list", Json::Array(sent));
        }
    }
}

/// `tags` (the marker, the tenant's and the block's, each once), `author` and
/// `references`.
#[verus_spec(
    requires
        none_of(old(body)@, provenance_keys()),
    ensures
        attributed(final(body)@, tenant_tags@, tags, authors@, references@),
        same_outside(old(body)@, final(body)@, provenance_keys()),
)]
fn put_provenance(
    body: &mut Object,
    tenant_tags: &[String],
    tags: Option<&Vec<String>>,
    authors: &[String],
    references: Vec<Json>,
) {
    proof! { reveal_about_keys!(); }
    let marker = vec![MARKER_TAG.to_owned()];
    proof! {
        reveal_strlit("opentide");
        assert(views(marker@) =~= seq!["opentide"@]);
    }
    let mut all: Vec<String> = Vec::new();
    proof_decl! { let ghost mut done: Seq<Seq<char>> = Seq::empty(); }
    proof! { assert(views(all@) =~= added(Seq::empty(), done, None)); }
    add_once(&mut all, &marker, None);
    proof! {
        lemma_added_twice(Seq::empty(), done, views(marker@), None);
        done = done + views(marker@);
    }
    add_once(&mut all, tenant_tags, None);
    proof! {
        lemma_added_twice(Seq::empty(), done, views(tenant_tags@), None);
        done = done + views(tenant_tags@);
    }
    if let Some(tags) = tags {
        add_once(&mut all, tags, None);
        proof! {
            lemma_added_twice(Seq::empty(), done, views(tags@), None);
            done = done + views(tags@);
        }
    }
    proof! { assert(done =~= tagged(tenant_tags@, tags)); }
    put_texts(body, "tags", &all);
    if !authors.is_empty() {
        put_texts(body, "author", authors);
    }
    if !references.is_empty() {
        put(body, "references", Json::Array(references));
    }
}

/// The investigation `note`: the guide's, else the response procedure's.
#[verus_spec(
    requires
        none_of(old(body)@, note_keys()),
    ensures
        noted(final(body)@, guide, analysis),
        same_outside(old(body)@, final(body)@, note_keys()),
)]
fn put_note(body: &mut Object, guide: Option<&ElasticGuide>, analysis: Option<&String>) {
    proof! { reveal_about_keys!(); }
    let written = match guide {
        Some(guide) => set(guide.investigation.as_ref()),
        None => None,
    };
    match written {
        Some(text) => put_text(body, "note", &trimmed_end(text)),
        None => {
            if let Some(analysis) = analysis {
                put_text(body, "note", &trimmed_end(analysis));
            }
        }
    }
}

/// The rule's techniques, its own and those it inherits, de-duplicated.
pub fn rule_techniques(cx: &Context<'_>, rule: &Rule) -> Vec<String> {
    let mut raw = deploy::texts(rule.data.get("techniques"));
    if rule.data.get("detection_model").is_some_and(Json::is_name)
        && !rule.uuid.is_empty()
        && let Ok(inherited) = techniques(cx.index, &rule.uuid)
    {
        raw.extend(inherited);
    }
    text::unique(raw)
}

/// The `threat` array: tactics in matrix order,
/// each with its parent techniques sorted and their sub-techniques.
pub fn threat(cx: &Context<'_>, rule: &Rule) -> Vec<Json> {
    let techniques = rule_techniques(cx, rule);
    // stage -> parent -> sub-techniques
    let mut grouped: IndexMap<&'static str, IndexMap<String, Vec<String>>> = IndexMap::new();
    for id in &techniques {
        let Some(name) = cx.attack.name(id) else {
            continue;
        };
        if non_enterprise(name) {
            continue;
        }
        let parent = technique::parent(id);
        for stage in cx.attack.stages(id) {
            let Some((stage, _)) = tactic(&stage) else {
                continue;
            };
            let subs = grouped
                .entry(stage)
                .or_default()
                .entry(parent.clone())
                .or_default();
            if technique::is_sub_technique(id) && !subs.contains(id) {
                subs.push(id.clone());
            }
        }
    }
    let mut threat = Vec::new();
    for (stage, tactic_id) in TACTIC_ORDER {
        let Some(parents) = grouped.get(stage) else {
            continue;
        };
        let mut parents: Vec<(String, Vec<String>)> = parents
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        parents.sort_by(|a, b| a.0.cmp(&b.0));
        let mut techniques_out = Vec::new();
        for (parent, mut subs) in parents {
            let Some(parent_name) = cx.attack.name(&parent) else {
                continue;
            };
            let parent_name = parent_name.to_owned();
            let link = cx.attack.link(&parent).map_or_else(
                || format!("https://attack.mitre.org/techniques/{parent}"),
                str::to_owned,
            );
            let mut technique = Object::new();
            technique.insert("id".into(), parent.clone().into());
            technique.insert("name".into(), parent_name.clone().into());
            technique.insert("reference".into(), link.into());
            subs.sort();
            let prefix = format!("{parent_name}: ");
            let sub_list: Vec<Json> = subs
                .iter()
                .filter_map(|sub| {
                    let name = cx.attack.name(sub)?;
                    let name = name.strip_prefix(&prefix).unwrap_or(name).to_owned();
                    let link = cx.attack.link(sub).map_or_else(
                        || {
                            format!(
                                "https://attack.mitre.org/techniques/{}",
                                sub.replace('.', "/")
                            )
                        },
                        str::to_owned,
                    );
                    let mut out = Object::new();
                    out.insert("id".into(), sub.clone().into());
                    out.insert("name".into(), name.into());
                    out.insert("reference".into(), link.into());
                    Some(Json::Object(out))
                })
                .collect();
            if !sub_list.is_empty() {
                technique.insert("subtechnique".into(), Json::Array(sub_list));
            }
            techniques_out.push(Json::Object(technique));
        }
        if !techniques_out.is_empty() {
            let mut tactic_object = Object::new();
            tactic_object.insert("id".into(), tactic_id.into());
            tactic_object.insert("name".into(), stage.into());
            tactic_object.insert(
                "reference".into(),
                format!("https://attack.mitre.org/tactics/{tactic_id}/").into(),
            );
            let mut entry = Object::new();
            entry.insert("framework".into(), "MITRE ATT&CK".into());
            entry.insert("tactic".into(), Json::Object(tactic_object));
            entry.insert("technique".into(), Json::Array(techniques_out));
            threat.push(Json::Object(entry));
        }
    }
    threat
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.


verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticConfig(ElasticConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticFilter(ElasticFilter);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticScheduling(ElasticScheduling);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticThreshold(ElasticThreshold);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticCardinality(ElasticCardinality);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticNewTerms(ElasticNewTerms);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticEql(ElasticEql);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticThreatMatch(ElasticThreatMatch);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticThreatGroup(ElasticThreatGroup);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticThreatEntry(ElasticThreatEntry);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticMachineLearning(ElasticMachineLearning);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExJobId(JobId);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSeverityChoice(SeverityChoice);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticSeverity(ElasticSeverity);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticSeverityMapping(ElasticSeverityMapping);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExRiskChoice(RiskChoice);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticRisk(ElasticRisk);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticRiskScoreMapping(ElasticRiskScoreMapping);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticOverrides(ElasticOverrides);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticActions(ElasticActions);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticTimeline(ElasticTimeline);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExIntegrationChoice(IntegrationChoice);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticIntegration(ElasticIntegration);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticRequiredField(ElasticRequiredField);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticGuide(ElasticGuide);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticExceptions(ElasticExceptions);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticExceptionList(ElasticExceptionList);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExElasticSuppression(ElasticSuppression);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExRuleType(RuleType);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExQueryLanguage(QueryLanguage);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMissingFieldsStrategy(MissingFieldsStrategy);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFieldType(FieldType);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExEqualsOperator(EqualsOperator);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExKibanaSeverity(KibanaSeverity);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMappingType(MappingType);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExNamespaceType(NamespaceType);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExExceptionListType(ExceptionListType);

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub trait ExSerialize {
    type ExternalTraitSpecificationFor: Serialize;
}

/// What serde writes for a value of a closed set.
pub uninterp spec fn literal_of<T>(value: T) -> Json;

/// A mapping kept as it is written, as JSON.
pub uninterp spec fn written_of(map: IndexMap<String, Any>) -> Json;

/// A duration as date math; `None` for text that is no duration.
pub uninterp spec fn date_math_of(text: Seq<char>) -> Option<Seq<char>>;

/// The look-back window of an interval and a lookback.
pub uninterp spec fn window_of(interval: Seq<char>, lookback: Seq<char>) -> Option<Seq<char>>;

/// A duration as an amount and a unit of hours, minutes or seconds.
pub uninterp spec fn amount_of(text: Seq<char>) -> Option<(int, Seq<char>)>;

/// `Json::to_text`.
pub uninterp spec fn json_text(value: Json) -> Seq<char>;

/// What `str::trim_end` leaves of `text`.
pub uninterp spec fn trimmed_end_of(text: Seq<char>) -> Seq<char>;

/// What `str::trim` and `str::to_lowercase` make of `text`.
pub uninterp spec fn lower_trimmed_of(text: Seq<char>) -> Seq<char>;

/// `Json::is_filled`.
pub uninterp spec fn holds_something(value: Json) -> bool;

/// The value an option holds, borrowed.
pub open spec fn held<'a, T>(option: &'a Option<T>) -> Option<&'a T> {
    match option {
        Some(value) => Some(&value),
        None => None,
    }
}

/// A duration longer than a rule can be deployed with.
pub open spec fn too_long(text: Seq<char>) -> bool {
    duration_spec(text, true) matches Ok(seconds) && seconds > ELASTIC_MAX_SECONDS
}

/// The alert level's name.
pub open spec fn level_name(
    severity: Option<&SeverityChoice>,
    response: Option<Seq<char>>,
) -> Seq<char> {
    let alert = match response {
        Some(response) => response,
        None => "Informational"@,
    };
    match severity {
        Some(SeverityChoice::Mapped(severity)) => if severity.default@.len() == 0 {
            alert
        } else {
            severity.default@
        },
        Some(SeverityChoice::Level(text)) => text@,
        None => alert,
    }
}

/// Elastic's severity and default risk score of a level (elastic-1.0,
/// "Severity and risk"), informational's for any other name.
pub open spec fn level_of(name: Seq<char>) -> (Seq<char>, int) {
    if name == "low"@ {
        ("low"@, 21)
    } else if name == "medium"@ {
        ("medium"@, 47)
    } else if name == "high"@ {
        ("high"@, 73)
    } else if name == "critical"@ {
        ("critical"@, 99)
    } else {
        ("low"@, 1)
    }
}

/// The block's score, else the severity's default.
pub open spec fn risk_of(risk: Option<&RiskChoice>, default_risk: i64) -> i64 {
    match risk {
        Some(RiskChoice::Score(score)) => *score,
        Some(RiskChoice::Mapped(risk)) => match risk.score {
            Some(score) => score,
            None => default_risk,
        },
        None => default_risk,
    }
}

/// `json` is the phrase filter of `field` and `value`.
pub open spec fn phrases(json: Json, field: Json, value: Json, negate: bool) -> bool {
    &&& json matches Json::Object(out)
    &&& members_at(out@, "meta"@) matches Some(meta) && {
        &&& value_of(meta, "key"@) == Some(field)
        &&& value_of(meta, "negate"@) == Some(Json::Bool(negate))
        &&& value_of(meta, "disabled"@) == Some(Json::Bool(false))
        &&& text_at(meta, "type"@) == Some("phrase"@)
        &&& members_at(meta, "params"@) matches Some(params) && value_of(params, "query"@) == Some(
            value,
        ) && only(params, set!["query"@])
        &&& only(meta, set!["key"@, "negate"@, "disabled"@, "type"@, "params"@])
    }
    &&& members_at(out@, "query"@) matches Some(query) && {
        &&& members_at(query, "match_phrase"@) matches Some(matched) && value_of(
            matched,
            json_text(field),
        ) == Some(value) && only(matched, set![json_text(field)])
        &&& only(query, set!["match_phrase"@])
    }
    &&& only(out@, set!["meta"@, "query"@])
}

/// `value` is `text`, or `null` for none.
pub open spec fn text_or_null(value: Json, text: Option<Seq<char>>) -> bool {
    match text {
        Some(text) => string_of(value) == Some(text),
        None => value is Null,
    }
}

/// A mapping the block may leave out.
pub open spec fn written_set(map: Option<IndexMap<String, Any>>) -> Option<Json> {
    match map {
        Some(map) => Some(written_of(map)),
        None => None,
    }
}

/// `json` is the filter `filter`.
pub open spec fn filter_of(json: Json, filter: ElasticFilter) -> bool {
    if filter.field is Some && filter.meta is None && filter.query is None {
        exists|key: Json, value: Json|
            string_of(key) == Some(filter.field->0@) && text_or_null(value, as_set(filter.value))
                && #[trigger] phrases(json, key, value, filter.negate)
    } else {
        json matches Json::Object(out) && {
            &&& text_or_absent(out@, "field"@, as_set(filter.field))
            &&& text_or_absent(out@, "value"@, as_set(filter.value))
            &&& value_of(out@, "negate"@) == Some(Json::Bool(filter.negate))
            &&& value_of(out@, "meta"@) == written_set(filter.meta)
            &&& value_of(out@, "query"@) == written_set(filter.query)
            &&& only(out@, set!["field"@, "value"@, "negate"@, "meta"@, "query"@])
        }
    }
}

/// The member of `json` at `key`, unless absent or `null`.
pub open spec fn stated(json: Json, key: Seq<char>) -> Option<Json> {
    match got_of(json, key) {
        Some(value) => if value is Null {
            None
        } else {
            Some(value)
        },
        None => None,
    }
}

/// `json` is the indicator filter of `entry`.
pub open spec fn threat_filter_of(json: Json, entry: Json) -> bool {
    if stated(entry, "field"@) is Some && stated(entry, "meta"@) is None && stated(
        entry,
        "query"@,
    ) is None {
        phrases(
            json,
            stated(entry, "field"@)->0,
            match got_of(entry, "value"@) {
                Some(value) => value,
                None => Json::Null,
            },
            got_of(entry, "negate"@) == Some(Json::Bool(true)),
        )
    } else {
        json == entry
    }
}

/// The member of `json` at `key`, if it holds something.
pub open spec fn filled_member(json: Json, key: Seq<char>) -> Option<Json> {
    match got_of(json, key) {
        Some(value) => if holds_something(value) {
            Some(value)
        } else {
            None
        },
        None => None,
    }
}

/// The endpoint command ends a process, which needs the process's field.
pub open spec fn kills(command: Json) -> bool {
    string_of(command) == Some("kill-process"@) || string_of(command) == Some("suspend-process"@)
}

/// `params` are the parameters of the endpoint action `action`.
pub open spec fn endpoint_params(params: Seq<(String, Json)>, action: Json) -> bool {
    let command = got_of(action, "endpoint"@)->0;
    &&& value_of(params, "command"@) == Some(command)
    &&& value_of(params, "comment"@) == filled_member(action, "comment"@)
    &&& match filled_member(action, "field"@) {
        Some(field) => members_at(params, "config"@) matches Some(config) && value_of(
            config,
            "field"@,
        ) == Some(field) && value_of(config, "overwrite"@) == Some(Json::Bool(false)) && only(
            config,
            set!["field"@, "overwrite"@],
        ),
        None => if kills(command) {
            members_at(params, "config"@) matches Some(config) && text_at(config, "field"@) == Some(
                "process.entity_id"@,
            ) && value_of(config, "overwrite"@) == Some(Json::Bool(true)) && only(
                config,
                set!["field"@, "overwrite"@],
            )
        } else {
            value_of(params, "config"@) is None
        },
    }
    &&& only(params, set!["command"@, "comment"@, "config"@])
}

/// `json` is the response action of `action`.
pub open spec fn response_of(json: Json, action: Json) -> bool {
    if got_of(action, "endpoint"@) is Some {
        json matches Json::Object(out) && text_at(out@, "action_type_id"@) == Some(".endpoint"@) && (
        members_at(out@, "params"@) matches Some(params) && endpoint_params(params, action)) && only(
            out@,
            set!["action_type_id"@, "params"@],
        )
    } else if got_of(action, "osquery"@) is Some {
        json matches Json::Object(out) && text_at(out@, "action_type_id"@) == Some(".osquery"@)
            && value_of(out@, "params"@) == got_of(action, "osquery"@) && only(
            out@,
            set!["action_type_id"@, "params"@],
        )
    } else {
        json == action
    }
}

/// `out` is the integration `entry`.
pub open spec fn integration_of(out: Seq<(String, Json)>, entry: IntegrationChoice) -> bool {
    &&& match entry {
        IntegrationChoice::Package(package) => {
            &&& text_at(out, "package"@) == Some(package@)
            &&& value_of(out, "integration"@) is None
            &&& text_at(out, "version"@) == Some("*"@)
        },
        IntegrationChoice::Detailed(detailed) => {
            &&& text_at(out, "package"@) == Some(detailed.package@)
            &&& text_or_absent(out, "integration"@, as_set(detailed.integration))
            &&& text_at(out, "version"@) == Some(detailed.version@)
        },
    }
    &&& only(out, set!["package"@, "integration"@, "version"@])
}

/// The keys of [`put_query`].
pub open spec fn query_keys() -> Set<Seq<char>> {
    set!["language"@, "query"@, "data_view_id"@, "index"@, "filters"@]
}

/// The keys of [`put_rule_type`].
pub open spec fn rule_type_keys() -> Set<Seq<char>> {
    set![
        "threshold"@,
        "new_terms_fields"@,
        "history_window_start"@,
        "timestamp_field"@,
        "event_category_override"@,
        "tiebreaker_field"@,
    ]
}

/// The keys of [`put_indicator`].
pub open spec fn indicator_keys() -> Set<Seq<char>> {
    set![
        "threat_index"@,
        "threat_query"@,
        "threat_language"@,
        "threat_filters"@,
        "threat_indicator_path"@,
        "threat_mapping"@,
    ]
}

/// The keys of [`put_machine_learning`].
pub open spec fn learning_keys() -> Set<Seq<char>> {
    set!["machine_learning_job_id"@, "anomaly_threshold"@]
}

/// The keys of [`put_mappings`].
pub open spec fn mapping_keys() -> Set<Seq<char>> {
    set![
        "severity_mapping"@,
        "risk_score_mapping"@,
        "rule_name_override"@,
        "timestamp_override"@,
        "timestamp_override_fallback_disabled"@,
    ]
}

/// The keys of [`put_actions`].
pub open spec fn action_keys() -> Set<Seq<char>> {
    set!["actions"@, "response_actions"@, "timeline_id"@, "timeline_title"@]
}

/// The keys of [`put_suppression`].
pub open spec fn suppression_keys() -> Set<Seq<char>> {
    set!["alert_suppression"@]
}

/// The keys of [`put_fields`].
pub open spec fn field_keys() -> Set<Seq<char>> {
    set!["investigation_fields"@, "required_fields"@, "related_integrations"@]
}

/// The keys of [`put_guidance`].
pub open spec fn guidance_keys() -> Set<Seq<char>> {
    set!["setup"@, "false_positives"@, "building_block_type"@, "exceptions_list"@]
}

/// The keys of [`put_provenance`].
pub open spec fn provenance_keys() -> Set<Seq<char>> {
    set!["tags"@, "author"@, "references"@]
}

/// The key of [`put_note`].
pub open spec fn note_keys() -> Set<Seq<char>> {
    set!["note"@]
}

/// The keys of the rule's identity, level and schedule.
pub open spec fn head_keys() -> Set<Seq<char>> {
    set![
        "rule_id"@,
        "type"@,
        "name"@,
        "description"@,
        "enabled"@,
        "severity"@,
        "risk_score"@,
        "interval"@,
        "from"@,
        "to"@,
    ]
}

/// The keys of [`put_rules`].
pub open spec fn rule_keys() -> Set<Seq<char>> {
    query_keys().union(rule_type_keys()).union(indicator_keys()).union(learning_keys())
}

/// The keys of [`put_responses`].
pub open spec fn response_keys() -> Set<Seq<char>> {
    mapping_keys().union(action_keys()).union(set!["max_signals"@]).union(suppression_keys())
}

/// The keys of [`put_about`].
pub open spec fn about_keys() -> Set<Seq<char>> {
    field_keys().union(guidance_keys()).union(provenance_keys()).union(note_keys()).union(
        set!["threat"@],
    )
}

/// Every key a body may have.
pub open spec fn body_keys() -> Set<Seq<char>> {
    head_keys().union(rule_keys()).union(response_keys()).union(about_keys())
}

/// The query Kibana gets: the exclusions' rewrite, else the block's.
spec fn query_sent(
    rule_type: RuleType,
    query: Option<&String>,
    excluded: Option<Excluded>,
) -> Option<Seq<char>> {
    match excluded {
        Some(Excluded::Query(rewritten)) => Some(rewritten@),
        _ => match query {
            Some(query) => if rule_type is MachineLearning {
                None
            } else {
                Some(trimmed_end_of(query@))
            },
            None => None,
        },
    }
}

/// The index patterns: the block's, else the tenant's, for a rule with no
/// data view that reads an index.
pub open spec fn index_sent(
    rule_type: RuleType,
    data_view_id: Option<&String>,
    index: Option<&Vec<String>>,
    tenant_index: Option<&Vec<String>>,
) -> Option<Seq<Seq<char>>> {
    let tenants = match tenant_index {
        Some(tenants) => if tenants@.len() > 0 {
            Some(views(tenants@))
        } else {
            None
        },
        None => None,
    };
    if (data_view_id matches Some(view) && view@.len() > 0) || rule_type is Esql
        || rule_type is MachineLearning {
        None
    } else {
        match index {
            Some(index) => if index@.len() > 0 {
                Some(views(index@))
            } else {
                tenants
            },
            None => tenants,
        }
    }
}

/// `items` are the block's filters, then the exclusions' one.
pub open spec fn filtered(
    items: Seq<Json>,
    filters: Seq<ElasticFilter>,
    exclusion: Option<Json>,
) -> bool {
    &&& items.len() == filters.len() + if exclusion is Some {
        1int
    } else {
        0int
    }
    &&& forall|i: int| 0 <= i < filters.len() ==> filter_of(#[trigger] items[i], filters[i])
    &&& exclusion matches Some(exclusion) ==> items[filters.len() as int] == exclusion
}

/// `language`, `query`, `data_view_id`, `index` and `filters`.
spec fn queried(
    body: Seq<(String, Json)>,
    rule_type: RuleType,
    query: Option<&String>,
    language: Option<&QueryLanguage>,
    data_view_id: Option<&String>,
    index: Option<&Vec<String>>,
    tenant_index: Option<&Vec<String>>,
    filters: Option<&Vec<ElasticFilter>>,
    excluded: Option<Excluded>,
) -> bool {
    let block_filters = if rule_type is Esql || rule_type is MachineLearning {
        None
    } else {
        filters
    };
    let exclusion = match excluded {
        Some(Excluded::Filter(filter)) => Some(filter),
        _ => None,
    };
    &&& match rule_type {
        RuleType::Eql => text_at(body, "language"@) == Some("eql"@),
        RuleType::Esql => text_at(body, "language"@) == Some("esql"@),
        RuleType::MachineLearning => value_of(body, "language"@) is None,
        _ => match language {
            Some(language) => value_of(body, "language"@) == Some(literal_of(*language)),
            None => text_at(body, "language"@) == Some("kuery"@),
        },
    }
    &&& text_or_absent(body, "query"@, query_sent(rule_type, query, excluded))
    &&& text_or_absent(
        body,
        "data_view_id"@,
        match data_view_id {
            Some(view) => if view@.len() > 0 {
                Some(view@)
            } else {
                None
            },
            None => None,
        },
    )
    &&& texts_or_absent(
        body,
        "index"@,
        index_sent(rule_type, data_view_id, index, tenant_index),
    )
    &&& value_of(body, "filters"@) is Some == (block_filters is Some || exclusion is Some)
    &&& value_of(body, "filters"@) is Some ==> (array_at(body, "filters"@) matches Some(items)
        && filtered(
        items,
        match block_filters {
            Some(filters) => filters@,
            None => Seq::empty(),
        },
        exclusion,
    ))
}

/// `out` is the `threshold`.
pub open spec fn thresholds(out: Seq<(String, Json)>, threshold: ElasticThreshold) -> bool {
    &&& texts_at(out, "field"@) == Some(views(threshold.field@))
    &&& whole_at(out, "value"@) == Some(threshold.value as int)
    &&& value_of(out, "cardinality"@) is Some == threshold.cardinality is Some
    &&& threshold.cardinality matches Some(cardinality) ==> (array_at(
        out,
        "cardinality"@,
    ) matches Some(items) && items.len() == 1 && (items[0] matches Json::Object(counted)
        && text_at(counted@, "field"@) == Some(cardinality.field@) && whole_at(counted@, "value"@)
        == Some(cardinality.value as int) && only(counted@, set!["field"@, "value"@])))
    &&& only(out, set!["field"@, "value"@, "cardinality"@])
}

/// The new-terms history window is one Kibana takes.
pub open spec fn windowed(new_terms: Option<&ElasticNewTerms>) -> bool {
    new_terms matches Some(new_terms) ==> !too_long(new_terms.history_window_start@)
        && date_math_of(new_terms.history_window_start@) is Some
}

/// The fields of a threshold, new-terms or EQL rule.
pub open spec fn typed_by(
    body: Seq<(String, Json)>,
    threshold: Option<&ElasticThreshold>,
    new_terms: Option<&ElasticNewTerms>,
    eql: Option<&ElasticEql>,
) -> bool {
    &&& windowed(new_terms)
    &&& value_of(body, "threshold"@) is Some == threshold is Some
    &&& threshold matches Some(threshold) ==> (members_at(body, "threshold"@) matches Some(out)
        && thresholds(out, *threshold))
    &&& texts_or_absent(
        body,
        "new_terms_fields"@,
        match new_terms {
            Some(new_terms) => Some(views(new_terms.fields@)),
            None => None,
        },
    )
    &&& text_or_absent(
        body,
        "history_window_start"@,
        match new_terms {
            Some(new_terms) => Some(
                "now-"@ + date_math_of(new_terms.history_window_start@)->0,
            ),
            None => None,
        },
    )
    &&& text_or_absent(
        body,
        "timestamp_field"@,
        match eql {
            Some(eql) => as_set(eql.timestamp_field),
            None => None,
        },
    )
    &&& text_or_absent(
        body,
        "event_category_override"@,
        match eql {
            Some(eql) => as_set(eql.event_category_override),
            None => None,
        },
    )
    &&& text_or_absent(
        body,
        "tiebreaker_field"@,
        match eql {
            Some(eql) => as_set(eql.tiebreaker_field),
            None => None,
        },
    )
}

/// `out` is the entry of a `threat.mapping` group.
pub open spec fn mapped(out: Seq<(String, Json)>, entry: ElasticThreatEntry) -> bool {
    &&& value_of(out, "type"@) == Some(literal_of(entry.r#type))
    &&& text_at(out, "field"@) == Some(entry.field@)
    &&& text_at(out, "value"@) == Some(entry.value@)
    &&& value_of(out, "negate"@) == match entry.negate {
        Some(negate) => Some(Json::Bool(negate)),
        None => None,
    }
    &&& only(out, set!["type"@, "field"@, "value"@, "negate"@])
}

/// `out` is the `threat.mapping` group.
pub open spec fn grouped(out: Seq<(String, Json)>, group: ElasticThreatGroup) -> bool {
    &&& array_at(out, "entries"@) matches Some(items) && items.len() == group.entries@.len() && (
    forall|i: int|
        0 <= i < items.len() ==> (#[trigger] items[i] matches Json::Object(entry) && mapped(
            entry@,
            group.entries@[i],
        )))
    &&& only(out, set!["entries"@])
}

/// The indicator-match fields.
pub open spec fn indicated(body: Seq<(String, Json)>, threat: Option<&ElasticThreatMatch>) -> bool {
    match threat {
        None => {
            &&& value_of(body, "threat_index"@) is None
            &&& value_of(body, "threat_query"@) is None
            &&& value_of(body, "threat_language"@) is None
            &&& value_of(body, "threat_filters"@) is None
            &&& value_of(body, "threat_indicator_path"@) is None
            &&& value_of(body, "threat_mapping"@) is None
        },
        Some(threat) => {
            &&& texts_at(body, "threat_index"@) == Some(views(threat.index@))
            &&& text_at(body, "threat_query"@) == Some(threat.query@)
            &&& value_of(body, "threat_language"@) == match threat.language {
                Some(language) => Some(literal_of(language)),
                None => None,
            }
            &&& value_of(body, "threat_filters"@) is Some == threat.filters is Some
            &&& threat.filters matches Some(filters) ==> (array_at(
                body,
                "threat_filters"@,
            ) matches Some(items) && items.len() == filters@.len() && (forall|i: int|
                0 <= i < items.len() ==> threat_filter_of(
                    #[trigger] items[i],
                    written_of(filters@[i]),
                )))
            &&& text_or_absent(body, "threat_indicator_path"@, as_set(threat.indicator_path))
            &&& array_at(body, "threat_mapping"@) matches Some(items) && items.len()
                == threat.mapping@.len() && (forall|i: int|
                0 <= i < items.len() ==> (#[trigger] items[i] matches Json::Object(group)
                    && grouped(group@, threat.mapping@[i])))
        },
    }
}

/// The machine-learning fields.
pub open spec fn learned(
    body: Seq<(String, Json)>,
    machine_learning: Option<&ElasticMachineLearning>,
) -> bool {
    match machine_learning {
        None => value_of(body, "machine_learning_job_id"@) is None && value_of(
            body,
            "anomaly_threshold"@,
        ) is None,
        Some(learning) => {
            &&& match learning.job_id {
                JobId::One(job) => text_at(body, "machine_learning_job_id"@) == Some(job@),
                JobId::Many(jobs) => texts_at(body, "machine_learning_job_id"@) == Some(
                    views(jobs@),
                ),
            }
            &&& whole_at(body, "anomaly_threshold"@) == Some(learning.anomaly_threshold as int)
        },
    }
}

/// `out` is the entry of `severity.mapping`.
pub open spec fn severity_ruled(
    out: Seq<(String, Json)>,
    entry: ElasticSeverityMapping,
) -> bool {
    &&& text_at(out, "field"@) == Some(entry.field@)
    &&& text_at(out, "value"@) == Some(entry.value@)
    &&& value_of(out, "operator"@) == Some(literal_of(entry.operator))
    &&& value_of(out, "severity"@) == Some(literal_of(entry.severity))
    &&& only(out, set!["field"@, "value"@, "operator"@, "severity"@])
}

/// `out` is the entry of `risk.mapping`.
pub open spec fn risk_ruled(out: Seq<(String, Json)>, entry: ElasticRiskScoreMapping) -> bool {
    &&& text_at(out, "field"@) == Some(entry.field@)
    &&& value_of(out, "operator"@) == Some(literal_of(entry.operator))
    &&& text_at(out, "value"@) == Some(entry.value@)
    &&& only(out, set!["field"@, "operator"@, "value"@])
}

/// The entries of `severity.mapping`, when there are some.
pub open spec fn severity_entries(severity: Option<&SeverityChoice>) -> Option<
    Seq<ElasticSeverityMapping>,
> {
    match severity {
        Some(SeverityChoice::Mapped(severity)) => match severity.mapping {
            Some(mapping) => if mapping@.len() > 0 {
                Some(mapping@)
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// The entries of `risk.mapping`, when there are some.
pub open spec fn risk_entries(risk: Option<&RiskChoice>) -> Option<Seq<ElasticRiskScoreMapping>> {
    match risk {
        Some(RiskChoice::Mapped(risk)) => match risk.mapping {
            Some(mapping) => if mapping@.len() > 0 {
                Some(mapping@)
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// The severity and risk mappings and the overrides.
pub open spec fn remapped(
    body: Seq<(String, Json)>,
    severity: Option<&SeverityChoice>,
    risk: Option<&RiskChoice>,
    overrides: Option<&ElasticOverrides>,
) -> bool {
    &&& value_of(body, "severity_mapping"@) is Some == severity_entries(severity) is Some
    &&& severity_entries(severity) matches Some(entries) ==> (array_at(
        body,
        "severity_mapping"@,
    ) matches Some(items) && items.len() == entries.len() && (forall|i: int|
        0 <= i < items.len() ==> (#[trigger] items[i] matches Json::Object(out) && severity_ruled(
            out@,
            entries[i],
        ))))
    &&& value_of(body, "risk_score_mapping"@) is Some == risk_entries(risk) is Some
    &&& risk_entries(risk) matches Some(entries) ==> (array_at(
        body,
        "risk_score_mapping"@,
    ) matches Some(items) && items.len() == entries.len() && (forall|i: int|
        0 <= i < items.len() ==> (#[trigger] items[i] matches Json::Object(out) && risk_ruled(
            out@,
            entries[i],
        ))))
    &&& text_or_absent(
        body,
        "rule_name_override"@,
        match overrides {
            Some(overrides) => as_set(overrides.name),
            None => None,
        },
    )
    &&& text_or_absent(
        body,
        "timestamp_override"@,
        match overrides {
            Some(overrides) => as_set(overrides.timestamp),
            None => None,
        },
    )
    &&& value_of(body, "timestamp_override_fallback_disabled"@) == match overrides {
        Some(overrides) => match overrides.disable_fallback {
            Some(disabled) => Some(Json::Bool(disabled)),
            None => None,
        },
        None => None,
    }
}

/// The actions, the response actions and the timeline.
pub open spec fn acted(body: Seq<(String, Json)>, actions: Option<&ElasticActions>) -> bool {
    let notify = match actions {
        Some(actions) => actions.notify,
        None => None,
    };
    let respond = match actions {
        Some(actions) => actions.respond,
        None => None,
    };
    let timeline = match actions {
        Some(actions) => actions.timeline,
        None => None,
    };
    &&& value_of(body, "actions"@) is Some == notify is Some
    &&& notify matches Some(notify) ==> (array_at(body, "actions"@) matches Some(items)
        && items.len() == notify@.len() && (forall|i: int|
        0 <= i < items.len() ==> #[trigger] items[i] == written_of(notify@[i])))
    &&& value_of(body, "response_actions"@) is Some == respond is Some
    &&& respond matches Some(respond) ==> (array_at(body, "response_actions"@) matches Some(items)
        && items.len() == respond@.len() && (forall|i: int|
        0 <= i < items.len() ==> response_of(#[trigger] items[i], written_of(respond@[i]))))
    &&& text_or_absent(
        body,
        "timeline_id"@,
        match timeline {
            Some(timeline) => as_set(timeline.id),
            None => None,
        },
    )
    &&& text_or_absent(
        body,
        "timeline_title"@,
        match timeline {
            Some(timeline) => as_set(timeline.title),
            None => None,
        },
    )
}

/// The block's suppression can be written for the tenant.
pub open spec fn suppressible(
    suppression: Option<&ElasticSuppression>,
    tenant_suppresses: bool,
    threshold: bool,
) -> bool {
    suppression matches Some(suppression) ==> tenant_suppresses ==> {
        &&& threshold || suppression.group_by is Some
        &&& text_set(suppression.duration) matches Some(window) ==> !too_long(window) && amount_of(
            window,
        ) is Some
    }
}

/// `out` is the `alert_suppression`.
pub open spec fn suppresses(
    out: Seq<(String, Json)>,
    suppression: ElasticSuppression,
    threshold: bool,
) -> bool {
    &&& !threshold ==> suppression.group_by is Some
    &&& texts_or_absent(
        out,
        "group_by"@,
        if threshold {
            None
        } else {
            Some(views(suppression.group_by->0@))
        },
    )
    &&& value_of(out, "duration"@) is Some == text_set(suppression.duration) is Some
    &&& text_set(suppression.duration) matches Some(window) ==> (members_at(
        out,
        "duration"@,
    ) matches Some(duration) && amount_of(window) matches Some(amount) && whole_at(
        duration,
        "value"@,
    ) == Some(amount.0) && text_at(duration, "unit"@) == Some(amount.1) && only(
        duration,
        set!["value"@, "unit"@],
    ))
    &&& value_of(out, "missing_fields_strategy"@) == if threshold {
        None
    } else {
        Some(literal_of(suppression.missing_fields_strategy))
    }
    &&& only(out, set!["group_by"@, "duration"@, "missing_fields_strategy"@])
}

/// The alert suppression, for a tenant that takes it.
pub open spec fn suppressed(
    body: Seq<(String, Json)>,
    suppression: Option<&ElasticSuppression>,
    tenant_suppresses: bool,
    threshold: bool,
) -> bool {
    &&& suppressible(suppression, tenant_suppresses, threshold)
    &&& value_of(body, "alert_suppression"@) is Some == (suppression is Some && tenant_suppresses)
    &&& suppression matches Some(suppression) ==> tenant_suppresses ==> (members_at(
        body,
        "alert_suppression"@,
    ) matches Some(out) && suppresses(out, *suppression, threshold))
}

/// `out` is the required field.
pub open spec fn required_as(out: Seq<(String, Json)>, field: ElasticRequiredField) -> bool {
    &&& text_at(out, "name"@) == Some(field.name@)
    &&& value_of(out, "type"@) == Some(literal_of(field.r#type))
    &&& only(out, set!["name"@, "type"@])
}

/// `items` are the required fields, each once, in some order.
pub open spec fn required_of(items: Seq<Json>, fields: Seq<ElasticRequiredField>) -> bool {
    exists|order: Seq<ElasticRequiredField>|
        #[trigger] order.to_multiset() == fields.to_multiset() && items.len() == order.len() && (
        forall|i: int|
            0 <= i < items.len() ==> (#[trigger] items[i] matches Json::Object(out) && required_as(
                out@,
                order[i],
            )))
}

/// The investigation fields, the required fields and the integrations.
pub open spec fn fielded(
    body: Seq<(String, Json)>,
    highlighted_fields: Option<&Vec<String>>,
    required_fields: Option<&Vec<ElasticRequiredField>>,
    integration: Option<&Vec<IntegrationChoice>>,
) -> bool {
    &&& value_of(body, "investigation_fields"@) is Some == (highlighted_fields matches Some(fields)
        && fields@.len() > 0)
    &&& highlighted_fields matches Some(fields) ==> fields@.len() > 0 ==> (members_at(
        body,
        "investigation_fields"@,
    ) matches Some(out) && texts_at(out, "field_names"@) == Some(views(fields@)) && only(
        out,
        set!["field_names"@],
    ))
    &&& value_of(body, "required_fields"@) is Some == (required_fields matches Some(fields)
        && fields@.len() > 0)
    &&& required_fields matches Some(fields) ==> fields@.len() > 0 ==> (array_at(
        body,
        "required_fields"@,
    ) matches Some(items) && required_of(items, fields@))
    &&& value_of(body, "related_integrations"@) is Some == (integration matches Some(entries)
        && entries@.len() > 0)
    &&& integration matches Some(entries) ==> entries@.len() > 0 ==> (array_at(
        body,
        "related_integrations"@,
    ) matches Some(items) && items.len() == entries@.len() && (forall|i: int|
        0 <= i < items.len() ==> (#[trigger] items[i] matches Json::Object(out) && integration_of(
            out@,
            entries@[i],
        ))))
}

/// `out` is the exception list.
pub open spec fn listed_as(out: Seq<(String, Json)>, list: ElasticExceptionList) -> bool {
    &&& text_at(out, "id"@) == Some(list.id@)
    &&& text_at(out, "list_id"@) == Some(list.list_id@)
    &&& value_of(out, "namespace_type"@) == Some(literal_of(list.namespace_type))
    &&& value_of(out, "type"@) == Some(literal_of(list.r#type))
    &&& only(out, set!["id"@, "list_id"@, "namespace_type"@, "type"@])
}

/// `out` is Elastic's endpoint exception list.
pub open spec fn endpoint_list(out: Seq<(String, Json)>) -> bool {
    &&& text_at(out, "id"@) == Some("endpoint_list"@)
    &&& text_at(out, "list_id"@) == Some("endpoint_list"@)
    &&& text_at(out, "namespace_type"@) == Some("agnostic"@)
    &&& text_at(out, "type"@) == Some("endpoint"@)
    &&& only(out, set!["id"@, "list_id"@, "namespace_type"@, "type"@])
}

/// The exception lists the block names.
pub open spec fn named_lists(exceptions: Option<&ElasticExceptions>) -> Seq<ElasticExceptionList> {
    match exceptions {
        Some(exceptions) => match exceptions.lists {
            Some(lists) => lists@,
            None => Seq::empty(),
        },
        None => Seq::empty(),
    }
}

/// The setup guide, the false positives, the building-block type and the
/// exception lists.
pub open spec fn guided(
    body: Seq<(String, Json)>,
    guide: Option<&ElasticGuide>,
    false_positives: Option<&Vec<String>>,
    building_block: bool,
    exceptions: Option<&ElasticExceptions>,
) -> bool {
    let lists = named_lists(exceptions);
    let endpoint = exceptions matches Some(exceptions) && exceptions.endpoint;
    &&& text_or_absent(
        body,
        "setup"@,
        match guide {
            Some(guide) => match text_set(guide.setup) {
                Some(text) => Some(trimmed_end_of(text)),
                None => None,
            },
            None => None,
        },
    )
    &&& texts_or_absent(
        body,
        "false_positives"@,
        match false_positives {
            Some(positives) => if positives@.len() > 0 {
                Some(views(positives@))
            } else {
                None
            },
            None => None,
        },
    )
    &&& text_or_absent(
        body,
        "building_block_type"@,
        if building_block {
            Some("default"@)
        } else {
            None
        },
    )
    &&& value_of(body, "exceptions_list"@) is Some == (lists.len() > 0 || endpoint)
    &&& value_of(body, "exceptions_list"@) is Some ==> (array_at(
        body,
        "exceptions_list"@,
    ) matches Some(items) && items.len() == lists.len() + if endpoint {
        1int
    } else {
        0int
    } && (forall|i: int|
        0 <= i < lists.len() ==> (#[trigger] items[i] matches Json::Object(out) && listed_as(
            out@,
            lists[i],
        ))) && (endpoint ==> (items[lists.len() as int] matches Json::Object(out) && endpoint_list(
        out@,
    ))))
}

/// The marker, the tenant's tags and the block's.
pub open spec fn tagged(tenant_tags: Seq<String>, tags: Option<&Vec<String>>) -> Seq<Seq<char>> {
    seq!["opentide"@] + views(tenant_tags) + match tags {
        Some(tags) => views(tags@),
        None => Seq::empty(),
    }
}

/// `tags`, `author` and `references`.
pub open spec fn attributed(
    body: Seq<(String, Json)>,
    tenant_tags: Seq<String>,
    tags: Option<&Vec<String>>,
    authors: Seq<String>,
    references: Seq<Json>,
) -> bool {
    &&& texts_at(body, "tags"@) == Some(added(Seq::empty(), tagged(tenant_tags, tags), None))
    &&& texts_or_absent(
        body,
        "author"@,
        if authors.len() > 0 {
            Some(views(authors))
        } else {
            None
        },
    )
    &&& value_of(body, "references"@) is Some == (references.len() > 0)
    &&& references.len() > 0 ==> array_at(body, "references"@) == Some(references)
}

/// The investigation note.
pub open spec fn noted(
    body: Seq<(String, Json)>,
    guide: Option<&ElasticGuide>,
    analysis: Option<&String>,
) -> bool {
    let written = match guide {
        Some(guide) => text_set(guide.investigation),
        None => None,
    };
    text_or_absent(
        body,
        "note"@,
        match written {
            Some(text) => Some(trimmed_end_of(text)),
            None => match analysis {
                Some(analysis) => Some(trimmed_end_of(analysis@)),
                None => None,
            },
        },
    )
}

/// Kibana can be sent the block's `scheduling`.
pub open spec fn schedulable(scheduling: Option<&ElasticScheduling>) -> bool {
    let interval = interval_of(scheduling);
    let lookback = lookback_of(scheduling);
    &&& !too_long(interval)
    &&& !too_long(lookback)
    &&& window_of(interval, lookback) is Some
    &&& date_math_of(interval) is Some
}

/// The `interval`, `5m` when the block schedules nothing.
pub open spec fn interval_of(scheduling: Option<&ElasticScheduling>) -> Seq<char> {
    match scheduling {
        Some(scheduling) => scheduling.interval@,
        None => "5m"@,
    }
}

/// The `lookback`, `1m` when the block schedules nothing.
pub open spec fn lookback_of(scheduling: Option<&ElasticScheduling>) -> Seq<char> {
    match scheduling {
        Some(scheduling) => scheduling.lookback@,
        None => "1m"@,
    }
}

/// What the block's `scheduling` says.
pub open spec fn scheduled(
    max_alerts: Option<i64>,
    interval: Seq<char>,
    window: Seq<char>,
    scheduling: Option<&ElasticScheduling>,
) -> bool {
    &&& date_math_of(interval_of(scheduling)) == Some(interval)
    &&& window_of(interval_of(scheduling), lookback_of(scheduling)) == Some(window)
    &&& max_alerts == match scheduling {
        Some(scheduling) => scheduling.max_alerts,
        None => None,
    }
}

/// Kibana can be sent the block.
pub open spec fn takes(block: ElasticConfig, setup: Setup) -> bool {
    &&& windowed(held(&block.new_terms))
    &&& suppressible(held(&block.suppression), setup.suppression, block.r#type is Threshold)
}

/// The rule's identity, level and schedule.
spec fn headed(body: Seq<(String, Json)>, block: ElasticConfig, facts: Facts<'_>) -> bool {
    let level = level_of(
        lower_trimmed_of(
            level_name(
                held(&block.severity),
                match facts.response_severity {
                    Some(response) => Some(response@),
                    None => None,
                },
            ),
        ),
    );
    &&& text_at(body, "rule_id"@) == Some(facts.uuid@)
    &&& value_of(body, "type"@) == Some(literal_of(block.r#type))
    &&& if block.name@.len() > 0 {
        text_at(body, "name"@) == Some(block.name@)
    } else {
        match facts.rule_name {
            Some(name) => value_of(body, "name"@) == Some(name),
            None => text_at(body, "name"@) == Some(Seq::<char>::empty()),
        }
    }
    &&& text_at(body, "description"@) == Some(facts.description@)
    &&& value_of(body, "enabled"@) == Some(Json::Bool(!(facts.strategy is Disablement)))
    &&& text_at(body, "severity"@) == Some(level.0)
    &&& whole_at(body, "risk_score"@) == Some(
        risk_of(held(&block.risk), level.1 as i64) as int,
    )
    &&& text_at(body, "interval"@) == Some(facts.schedule.interval@)
    &&& text_at(body, "from"@) == Some("now-"@ + facts.schedule.window@)
    &&& text_at(body, "to"@) == Some("now"@)
}

/// What [`put_rules`] puts.
#[verifier::opaque]
spec fn ruled(
    body: Seq<(String, Json)>,
    block: ElasticConfig,
    tenant_index: Option<&Vec<String>>,
    excluded: Option<Excluded>,
) -> bool {
    &&& queried(
        body,
        block.r#type,
        held(&block.query),
        held(&block.language),
        held(&block.data_view_id),
        held(&block.index),
        tenant_index,
        held(&block.filters),
        excluded,
    )
    &&& typed_by(body, held(&block.threshold), held(&block.new_terms), held(&block.eql))
    &&& indicated(body, held(&block.threat))
    &&& learned(body, held(&block.machine_learning))
}

/// What [`put_responses`] puts.
#[verifier::opaque]
spec fn responded(
    body: Seq<(String, Json)>,
    block: ElasticConfig,
    tenant_suppresses: bool,
    max_alerts: Option<i64>,
) -> bool {
    &&& remapped(body, held(&block.severity), held(&block.risk), held(&block.overrides))
    &&& acted(body, held(&block.actions))
    &&& value_of(body, "max_signals"@) is Some == max_alerts is Some
    &&& max_alerts matches Some(max) ==> whole_at(body, "max_signals"@) == Some(max as int)
    &&& suppressed(
        body,
        held(&block.suppression),
        tenant_suppresses,
        block.r#type is Threshold,
    )
}

/// What [`put_about`] puts.
#[verifier::opaque]
spec fn described(
    body: Seq<(String, Json)>,
    block: ElasticConfig,
    tenant_tags: Seq<String>,
    authors: Seq<String>,
    analysis: Option<&String>,
    references: Seq<Json>,
    threat: Seq<Json>,
) -> bool {
    &&& fielded(
        body,
        held(&block.highlighted_fields),
        held(&block.required_fields),
        held(&block.integration),
    )
    &&& guided(
        body,
        held(&block.guide),
        held(&block.false_positives),
        block.building_block,
        held(&block.exceptions),
    )
    &&& attributed(body, tenant_tags, held(&block.tags), authors, references)
    &&& noted(body, held(&block.guide), analysis)
    &&& value_of(body, "threat"@) is Some == (threat.len() > 0)
    &&& threat.len() > 0 ==> array_at(body, "threat"@) == Some(threat)
}

/// `body` is the request of `block`: each value under its key, and nothing else.
spec fn requests(
    body: Seq<(String, Json)>,
    block: ElasticConfig,
    setup: Setup,
    facts: Facts<'_>,
) -> bool {
    &&& takes(block, setup)
    &&& headed(body, block, facts)
    &&& ruled(body, block, held(&setup.index), facts.excluded)
    &&& responded(body, block, setup.suppression, facts.schedule.max_alerts)
    &&& described(
        body,
        block,
        setup.tags@,
        facts.authors@,
        held(&facts.analysis),
        facts.references@,
        facts.threat@,
    )
    &&& only(body, body_keys())
}

/// [`headed`] reads its keys alone.
proof fn lemma_headed_kept(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    block: ElasticConfig,
    facts: Facts<'_>,
)
    requires
        headed(before, block, facts),
        forall|key: Seq<char>|
            head_keys().contains(key) ==> #[trigger] value_of(after, key) == value_of(before, key),
    ensures
        headed(after, block, facts),
{
}

/// [`ruled`] reads its keys alone.
proof fn lemma_ruled_kept(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    block: ElasticConfig,
    setup: Setup,
    excluded: Option<Excluded>,
)
    requires
        ruled(before, block, held(&setup.index), excluded),
        forall|key: Seq<char>|
            rule_keys().contains(key) ==> #[trigger] value_of(after, key) == value_of(before, key),
    ensures
        ruled(after, block, held(&setup.index), excluded),
{
    reveal(ruled);
}

/// [`responded`] reads its keys alone.
proof fn lemma_responded_kept(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    block: ElasticConfig,
    setup: Setup,
    max_alerts: Option<i64>,
)
    requires
        responded(before, block, setup.suppression, max_alerts),
        forall|key: Seq<char>|
            response_keys().contains(key) ==> #[trigger] value_of(after, key) == value_of(
                before,
                key,
            ),
    ensures
        responded(after, block, setup.suppression, max_alerts),
{
    reveal(responded);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The `threat` array files a sub-technique under the parent
    /// `technique::parent` reads, as `split('.')` did (#2656).
    #[test]
    fn the_parent_is_the_shared_reading() {
        for id in [
            "T1059",
            "T1059.001",
            "",
            ".",
            ".001",
            "T1059.",
            "T1.2.3",
            "é.é",
        ] {
            assert_eq!(
                technique::parent(id),
                id.split('.').next().unwrap_or(id),
                "{id:?}"
            );
            assert_eq!(technique::is_sub_technique(id), id.contains('.'), "{id:?}");
        }
    }

    /// A missing field and a duration past the bound are named under
    /// `configurations.elastic`, with their code and path.
    #[test]
    fn missing_and_unbounded_fields_are_named() {
        let error = missing("suppression.group_by");
        assert_eq!(error.code, CompileCode::MissingField);
        assert_eq!(
            error.reason,
            "configurations.elastic.suppression.group_by is missing"
        );
        assert_eq!(
            error.field,
            ["configurations", "elastic", "suppression", "group_by"]
        );
        assert_eq!(bounded("5m", "scheduling.interval"), Ok("5m"));
        let error = bounded("9223372036854775808s", "suppression.duration").unwrap_err();
        assert_eq!(error.code, CompileCode::InvalidRule);
        assert!(
            error.reason.starts_with(
                "configurations.elastic.suppression.duration \"9223372036854775808s\" is longer"
            ),
            "{error}"
        );
        assert_eq!(
            error.field,
            ["configurations", "elastic", "suppression", "duration"]
        );
    }
}
