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
    ElasticConfig, ElasticFilter, IntegrationChoice, JobId, RiskChoice, RuleType, SeverityChoice,
};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::technique;
use serde::Serialize;

use crate::Context;
use crate::attack::{TACTIC_ORDER, non_enterprise, tactic, techniques};
use crate::config::Tenant;
use crate::deploy;
use crate::duration;
use crate::json::{Json, Object};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::rule_query::field;
use crate::strategy::StatusStrategy;
use crate::typed;
use opentide_core::duration::{ELASTIC_MAX_SECONDS, duration_seconds};
use opentide_core::text;

/// The platform's display name, in messages.
pub const DISPLAY: &str = "Elastic";

/// The platform's key in a rule's `configurations`.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Elastic.as_str();

/// Fields the server owns: never sent.
const SERVER_OWNED: [&str; 11] = [
    "id",
    "version",
    "revision",
    "created_at",
    "created_by",
    "updated_at",
    "updated_by",
    "execution_summary",
    "immutable",
    "rule_source",
    "outcome",
];

/// `response.alert_severity` → the Elastic severity and its default risk score.
const SEVERITY_TABLE: [(&str, &str, i64); 5] = [
    ("Informational", "low", 1),
    ("Low", "low", 21),
    ("Medium", "medium", 47),
    ("High", "high", 73),
    ("Critical", "critical", 99),
];

/// The text of a model's closed set (`RuleType`, `QueryLanguage`, …) as the
/// block writes it.
fn literal<T: Serialize>(value: &T) -> Json {
    Json::from_serialize(value).unwrap_or(Json::Null)
}

/// A list of names.
fn names(items: &[String]) -> Json {
    Json::Array(items.iter().map(|item| Json::from(item.as_str())).collect())
}

/// A mapping the model keeps as it is written (`notify`, `respond`, a raw
/// filter) as JSON, its keys in the order written.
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
fn bounded<'t>(text: &'t str, field: &str) -> Result<&'t str, CompileError> {
    if duration_seconds(text, true).is_ok_and(|seconds| seconds > ELASTIC_MAX_SECONDS) {
        let mut path = vec!["configurations", "elastic"];
        path.extend(field.split('.'));
        return Err(CompileError::invalid_rule(format!(
            "configurations.elastic.{field} {text:?} is longer than a rule can be deployed \
             with: at most {ELASTIC_MAX_SECONDS} seconds"
        ))
        .at(&path));
    }
    Ok(text)
}

/// `configurations.elastic.<field>` is absent.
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

/// The phrase filter of the `field`/`value` shorthand.
fn phrase(field: &Json, value: &Json, negate: bool) -> Json {
    let field_name = field.to_text();
    let mut params = Object::new();
    params.insert("query".into(), value.clone());
    let mut meta = Object::new();
    meta.insert("key".into(), field.clone());
    meta.insert("negate".into(), Json::Bool(negate));
    meta.insert("disabled".into(), Json::Bool(false));
    meta.insert("type".into(), "phrase".into());
    meta.insert("params".into(), Json::Object(params));
    let mut matched = Object::new();
    matched.insert(field_name, value.clone());
    let mut query = Object::new();
    query.insert("match_phrase".into(), Json::Object(matched));
    let mut out = Object::new();
    out.insert("meta".into(), Json::Object(meta));
    out.insert("query".into(), Json::Object(query));
    Json::Object(out)
}

/// A filter of the block (`filters`): the `field`/`value` shorthand becomes a
/// phrase filter; a raw one is sent with the model's fields in their order,
/// `negate` always.
fn compile_filter(filter: &ElasticFilter) -> Json {
    if let (Some(field), None, None) = (&filter.field, &filter.meta, &filter.query) {
        let value = filter.value.as_deref().map_or(Json::Null, Json::from);
        return phrase(&Json::from(field.as_str()), &value, filter.negate);
    }
    let mut out = Object::new();
    if let Some(field) = &filter.field {
        out.insert("field".into(), field.as_str().into());
    }
    if let Some(value) = &filter.value {
        out.insert("value".into(), value.as_str().into());
    }
    out.insert("negate".into(), Json::Bool(filter.negate));
    if let Some(meta) = &filter.meta {
        out.insert("meta".into(), written(meta));
    }
    if let Some(query) = &filter.query {
        out.insert("query".into(), written(query));
    }
    Json::Object(out)
}

/// A filter of the indicator side (`threat.filters`: `{field, value, negate}`
/// or a raw filter, kept as written): the shorthand becomes a phrase filter;
/// anything else is sent as it is.
fn compile_threat_filter(entry: &Json) -> Json {
    if let (Some(field), None, None) = (
        field(entry, "field"),
        field(entry, "meta"),
        field(entry, "query"),
    ) {
        let value = entry.get("value").cloned().unwrap_or(Json::Null);
        let negate = entry.get("negate").is_some_and(Json::is_true);
        return phrase(field, &value, negate);
    }
    entry.clone()
}

/// A response action (`compile_response`).
fn compile_response(action: &Json) -> Json {
    if let Some(command) = action.get("endpoint") {
        let mut params = Object::new();
        params.insert("command".into(), command.clone());
        if let Some(comment) = action.get("comment").filter(|value| value.is_filled()) {
            params.insert("comment".into(), comment.clone());
        }
        if let Some(field) = action.get("field").filter(|value| value.is_filled()) {
            let mut config = Object::new();
            config.insert("field".into(), field.clone());
            config.insert("overwrite".into(), Json::Bool(false));
            params.insert("config".into(), Json::Object(config));
        } else if matches!(command.as_str(), Some("kill-process" | "suspend-process")) {
            let mut config = Object::new();
            config.insert("field".into(), "process.entity_id".into());
            config.insert("overwrite".into(), Json::Bool(true));
            params.insert("config".into(), Json::Object(config));
        }
        let mut out = Object::new();
        out.insert("action_type_id".into(), ".endpoint".into());
        out.insert("params".into(), Json::Object(params));
        return Json::Object(out);
    }
    if let Some(osquery) = action.get("osquery") {
        let mut out = Object::new();
        out.insert("action_type_id".into(), ".osquery".into());
        out.insert("params".into(), osquery.clone());
        return Json::Object(out);
    }
    action.clone()
}

/// An integration: a package name, or a mapping with its version (`*` when
/// unset).
fn related_integration(entry: &IntegrationChoice) -> Json {
    let mut out = Object::new();
    match entry {
        IntegrationChoice::Package(package) => {
            out.insert("package".into(), package.as_str().into());
            out.insert("version".into(), "*".into());
        }
        IntegrationChoice::Detailed(integration) => {
            out.insert("package".into(), integration.package.as_str().into());
            if let Some(name) = &integration.integration {
                out.insert("integration".into(), name.as_str().into());
            }
            out.insert("version".into(), integration.version.as_str().into());
        }
    }
    Json::Object(out)
}

/// The rule's alert level.
fn alert_level(block: &ElasticConfig, rule: &Rule) -> &'static str {
    let response_severity = || {
        rule.response()
            .and_then(|response| response.get("alert_severity"))
            .and_then(Json::as_str)
            .filter(|text| !text.is_empty())
            .map(str::to_owned)
    };
    let raw = match &block.severity {
        Some(SeverityChoice::Mapped(severity)) => Some(severity.default.clone())
            .filter(|text| !text.is_empty())
            .or_else(response_severity)
            .unwrap_or_else(|| "Informational".to_owned()),
        Some(SeverityChoice::Level(text)) => text.clone(),
        None => response_severity().unwrap_or_else(|| "Informational".to_owned()),
    };
    let key = raw.trim().to_lowercase();
    SEVERITY_TABLE
        .iter()
        .find(|(name, _, _)| name.to_lowercase() == key)
        .map_or("Informational", |(name, _, _)| *name)
}

/// The tenant's `setup` values the compiler reads; `None` compiles as no
/// tenant does (`index` and `tags` unset, suppression on).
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
    let rule_type = block.r#type;
    let strategy = cx
        .statuses
        .strategy(&block.status)
        .map_err(|error| failed(error.to_string()))?;
    let enabled = strategy != StatusStrategy::Disablement;
    let level = alert_level(&block, rule);
    let (_, severity, default_risk) = SEVERITY_TABLE
        .iter()
        .find(|(name, _, _)| *name == level)
        .copied()
        .unwrap_or(("Informational", "low", 1));
    let risk_score = risk_score_of(block.risk.as_ref(), default_risk);
    let Schedule {
        max_alerts,
        interval,
        window,
    } = schedule_of(&block)?;
    let name = Some(block.name.as_str())
        .filter(|name| !name.is_empty())
        .map(Json::from)
        .or_else(|| {
            rule.data
                .get("name")
                .filter(|name| name.is_filled())
                .cloned()
        })
        .unwrap_or_else(|| "".into());
    let description = rule.description().trim_end().to_owned();

    let mut body = Object::new();
    body.insert("rule_id".into(), rule.uuid.clone().into());
    body.insert("type".into(), literal(&rule_type));
    body.insert("name".into(), name);
    body.insert("description".into(), description.into());
    body.insert("enabled".into(), Json::Bool(enabled));
    body.insert("severity".into(), severity.into());
    body.insert("risk_score".into(), risk_score);
    body.insert(
        "interval".into(),
        duration::elastic_date_math(&interval)
            .map_err(failed)?
            .into(),
    );
    body.insert("from".into(), format!("now-{window}").into());
    body.insert("to".into(), "now".into());

    insert_query_fields(&mut body, &block, setup);
    // A rule to delete is not sent, so no entry holds it back.
    if strategy != StatusStrategy::Deletion {
        exclude(cx, rule, rule_type, &setup.tenant, &mut body)?;
    }
    insert_rule_type_fields(&mut body, &block)?;
    insert_threat_match_and_ml(&mut body, &block);
    insert_mappings_and_actions(&mut body, &block);
    if let Some(max) = max_alerts {
        body.insert("max_signals".into(), Json::Int(max));
    }
    insert_suppression(&mut body, &block, setup)?;
    insert_description_fields(&mut body, &block);
    insert_provenance(&mut body, rule, &block, setup);
    insert_note(&mut body, rule, &block);
    let threat = threat(cx, rule);
    if !threat.is_empty() {
        body.insert("threat".into(), Json::Array(threat));
    }
    body.retain(|key, _| !SERVER_OWNED.contains(&key.as_str()));
    Ok(Json::Object(body))
}

/// The block's exclusions for `tenant` (elastic-1.0, "Exclusions"): into an
/// `esql` rule's query, else one negated filter after the block's `filters`.
/// A `machine_learning` rule takes none, which
/// [`crate::exclusions::unsupported`] refuses.
fn exclude(
    cx: &Context<'_>,
    rule: &Rule,
    rule_type: RuleType,
    tenant: &str,
    body: &mut Object,
) -> Result<(), CompileError> {
    if rule_type == RuleType::MachineLearning {
        return Ok(());
    }
    let query = match body.get("query") {
        Some(Json::Str(query)) => query.clone(),
        _ => String::new(),
    };
    let compiled = crate::exclusions::compile_block(cx, rule, &query, PlatformId::Elastic, tenant)
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))?;
    // With no entry that applies, the query comes back as it was.
    if compiled == query {
        return Ok(());
    }
    if rule_type == RuleType::Esql {
        body.insert("query".into(), compiled.into());
        return Ok(());
    }
    let filter = Json::parse(&compiled).map_err(|error| failed(error.to_string()))?;
    match body.get_mut("filters") {
        Some(Json::Array(filters)) => filters.push(filter),
        _ => {
            body.insert("filters".into(), Json::Array(vec![filter]));
        }
    }
    Ok(())
}

/// What a Detection Engine rule's block schedules.
struct Schedule {
    /// `scheduling.max_alerts`.
    max_alerts: Option<i64>,
    /// The `interval`, as written (default `5m`).
    interval: String,
    /// The look-back window, interval and `lookback` together, in Kibana's form.
    window: String,
}

/// The block's `scheduling`: its interval and the window it looks back over.
fn schedule_of(block: &ElasticConfig) -> Result<Schedule, CompileError> {
    let (interval, lookback, max_alerts) = block.scheduling.as_ref().map_or_else(
        || ("5m", "1m", None),
        |scheduling| {
            (
                scheduling.interval.as_str(),
                scheduling.lookback.as_str(),
                scheduling.max_alerts,
            )
        },
    );
    let interval = bounded(interval, "scheduling.interval")?.to_owned();
    let lookback = bounded(lookback, "scheduling.lookback")?;
    // Exact: both are at most `ELASTIC_MAX_SECONDS` (#1982, proved in opentide-core).
    let window = duration::elastic_format(opentide_core::duration::elastic_window(
        duration::elastic_seconds(&interval, false).map_err(failed)?,
        duration::elastic_seconds(lookback, true).map_err(failed)?,
    ));
    Ok(Schedule {
        max_alerts,
        interval,
        window,
    })
}

/// The `risk_score`: the block's `risk` as a number, or its `score`, else the
/// severity's default.
fn risk_score_of(risk: Option<&RiskChoice>, default_risk: i64) -> Json {
    let score = match risk {
        Some(RiskChoice::Score(score)) => Some(*score),
        Some(RiskChoice::Mapped(risk)) => risk.score,
        None => None,
    };
    Json::Int(score.unwrap_or(default_risk))
}

/// `language`, `query`, `data_view_id`, `index` and `filters`.
fn insert_query_fields(body: &mut Object, block: &ElasticConfig, setup: &Setup) {
    let rule_type = block.r#type;
    match rule_type {
        RuleType::Eql => {
            body.insert("language".into(), "eql".into());
        }
        RuleType::Esql => {
            body.insert("language".into(), "esql".into());
        }
        RuleType::MachineLearning => {}
        _ => {
            let language = block
                .language
                .as_ref()
                .map_or_else(|| "kuery".into(), literal);
            body.insert("language".into(), language);
        }
    }
    if let Some(query) = &block.query
        && rule_type != RuleType::MachineLearning
    {
        body.insert("query".into(), query.trim_end().into());
    }
    if let Some(view) = block
        .data_view_id
        .as_deref()
        .filter(|view| !view.is_empty())
    {
        body.insert("data_view_id".into(), view.into());
    } else if rule_type != RuleType::Esql && rule_type != RuleType::MachineLearning {
        let index = block
            .index
            .as_deref()
            .filter(|index| !index.is_empty())
            .or(setup.index.as_deref());
        if let Some(items) = index
            && !items.is_empty()
        {
            body.insert("index".into(), names(items));
        }
    }
    if let Some(filters) = &block.filters
        && rule_type != RuleType::Esql
        && rule_type != RuleType::MachineLearning
    {
        body.insert(
            "filters".into(),
            Json::Array(filters.iter().map(compile_filter).collect()),
        );
    }
}

/// The fields of a threshold, new-terms or EQL rule.
fn insert_rule_type_fields(body: &mut Object, block: &ElasticConfig) -> Result<(), CompileError> {
    if let Some(threshold) = &block.threshold {
        let mut out = Object::new();
        out.insert("field".into(), names(&threshold.field));
        out.insert("value".into(), Json::Int(threshold.value));
        if let Some(cardinality) = &threshold.cardinality {
            let mut counted = Object::new();
            counted.insert("field".into(), cardinality.field.as_str().into());
            counted.insert("value".into(), Json::Int(cardinality.value));
            out.insert(
                "cardinality".into(),
                Json::Array(vec![Json::Object(counted)]),
            );
        }
        body.insert("threshold".into(), Json::Object(out));
    }
    if let Some(new_terms) = &block.new_terms {
        body.insert("new_terms_fields".into(), names(&new_terms.fields));
        let start = bounded(
            &new_terms.history_window_start,
            "new_terms.history_window_start",
        )?;
        body.insert(
            "history_window_start".into(),
            format!(
                "now-{}",
                duration::elastic_date_math(start).map_err(failed)?
            )
            .into(),
        );
    }
    if let Some(eql) = &block.eql {
        for (key, value) in [
            ("timestamp_field", &eql.timestamp_field),
            ("event_category_override", &eql.event_category_override),
            ("tiebreaker_field", &eql.tiebreaker_field),
        ] {
            if let Some(value) = value {
                body.insert(key.into(), value.as_str().into());
            }
        }
    }
    Ok(())
}

/// The indicator-match (`threat_*`) and machine-learning fields.
fn insert_threat_match_and_ml(body: &mut Object, block: &ElasticConfig) {
    if let Some(threat) = &block.threat {
        body.insert("threat_index".into(), names(&threat.index));
        body.insert("threat_query".into(), threat.query.as_str().into());
        if let Some(language) = &threat.language {
            body.insert("threat_language".into(), literal(language));
        }
        if let Some(filters) = &threat.filters {
            body.insert(
                "threat_filters".into(),
                Json::Array(
                    filters
                        .iter()
                        .map(|entry| compile_threat_filter(&written(entry)))
                        .collect(),
                ),
            );
        }
        if let Some(path) = &threat.indicator_path {
            body.insert("threat_indicator_path".into(), path.as_str().into());
        }
        let groups = threat
            .mapping
            .iter()
            .map(|group| {
                let entries = group
                    .entries
                    .iter()
                    .map(|entry| {
                        let mut out = Object::new();
                        out.insert("type".into(), literal(&entry.r#type));
                        out.insert("field".into(), entry.field.as_str().into());
                        out.insert("value".into(), entry.value.as_str().into());
                        if let Some(negate) = entry.negate {
                            out.insert("negate".into(), Json::Bool(negate));
                        }
                        Json::Object(out)
                    })
                    .collect();
                let mut out = Object::new();
                out.insert("entries".into(), Json::Array(entries));
                Json::Object(out)
            })
            .collect();
        body.insert("threat_mapping".into(), Json::Array(groups));
    }
    if let Some(ml) = &block.machine_learning {
        let job = match &ml.job_id {
            JobId::One(job) => Json::from(job.as_str()),
            JobId::Many(jobs) => names(jobs),
        };
        body.insert("machine_learning_job_id".into(), job);
        body.insert("anomaly_threshold".into(), Json::Int(ml.anomaly_threshold));
    }
}

/// The severity and risk mappings, the overrides and the actions.
fn insert_mappings_and_actions(body: &mut Object, block: &ElasticConfig) {
    if let Some(SeverityChoice::Mapped(severity)) = &block.severity
        && let Some(mapping) = severity
            .mapping
            .as_ref()
            .filter(|mapping| !mapping.is_empty())
    {
        body.insert(
            "severity_mapping".into(),
            Json::Array(
                mapping
                    .iter()
                    .map(|entry| {
                        let mut out = Object::new();
                        out.insert("field".into(), entry.field.as_str().into());
                        out.insert("value".into(), entry.value.as_str().into());
                        out.insert("operator".into(), literal(&entry.operator));
                        out.insert("severity".into(), literal(&entry.severity));
                        Json::Object(out)
                    })
                    .collect(),
            ),
        );
    }
    if let Some(RiskChoice::Mapped(risk)) = &block.risk
        && let Some(mapping) = risk.mapping.as_ref().filter(|mapping| !mapping.is_empty())
    {
        body.insert(
            "risk_score_mapping".into(),
            Json::Array(
                mapping
                    .iter()
                    .map(|entry| {
                        let mut out = Object::new();
                        out.insert("field".into(), entry.field.as_str().into());
                        out.insert("operator".into(), literal(&entry.operator));
                        out.insert("value".into(), entry.value.as_str().into());
                        Json::Object(out)
                    })
                    .collect(),
            ),
        );
    }
    if let Some(overrides) = &block.overrides {
        if let Some(name) = &overrides.name {
            body.insert("rule_name_override".into(), name.as_str().into());
        }
        if let Some(timestamp) = &overrides.timestamp {
            body.insert("timestamp_override".into(), timestamp.as_str().into());
        }
        if let Some(disabled) = overrides.disable_fallback {
            body.insert(
                "timestamp_override_fallback_disabled".into(),
                Json::Bool(disabled),
            );
        }
    }
    if let Some(actions) = &block.actions {
        if let Some(notify) = &actions.notify {
            body.insert(
                "actions".into(),
                Json::Array(notify.iter().map(written).collect()),
            );
        }
        if let Some(respond) = &actions.respond {
            body.insert(
                "response_actions".into(),
                Json::Array(
                    respond
                        .iter()
                        .map(|action| compile_response(&written(action)))
                        .collect(),
                ),
            );
        }
        if let Some(timeline) = &actions.timeline {
            if let Some(id) = &timeline.id {
                body.insert("timeline_id".into(), id.as_str().into());
            }
            if let Some(title) = &timeline.title {
                body.insert("timeline_title".into(), title.as_str().into());
            }
        }
    }
}

/// The alert suppression the tenant takes.
fn insert_suppression(
    body: &mut Object,
    block: &ElasticConfig,
    setup: &Setup,
) -> Result<(), CompileError> {
    if let Some(suppression) = &block.suppression
        && setup.suppression
    {
        let threshold = block.r#type == RuleType::Threshold;
        let mut out = Object::new();
        if !threshold {
            let group_by = suppression
                .group_by
                .as_deref()
                .ok_or_else(|| missing("suppression.group_by"))?;
            out.insert("group_by".into(), names(group_by));
        }
        if let Some(window) = suppression
            .duration
            .as_deref()
            .filter(|window| !window.is_empty())
        {
            let window = bounded(window, "suppression.duration")?;
            let (amount, unit) = duration::elastic_amount(window, "hms").map_err(failed)?;
            let mut duration = Object::new();
            duration.insert(
                "value".into(),
                Json::Int(i64::try_from(amount).unwrap_or(i64::MAX)),
            );
            duration.insert("unit".into(), unit.to_string().into());
            out.insert("duration".into(), Json::Object(duration));
        }
        if !threshold {
            out.insert(
                "missing_fields_strategy".into(),
                literal(&suppression.missing_fields_strategy),
            );
        }
        body.insert("alert_suppression".into(), Json::Object(out));
    }
    Ok(())
}

/// The investigation fields, the setup guide, the false positives, the
/// building-block type and the exception lists.
fn insert_description_fields(body: &mut Object, block: &ElasticConfig) {
    if let Some(fields) = block
        .highlighted_fields
        .as_deref()
        .filter(|fields| !fields.is_empty())
    {
        let mut investigation = Object::new();
        investigation.insert("field_names".into(), names(fields));
        body.insert("investigation_fields".into(), Json::Object(investigation));
    }
    if let Some(required) = block
        .required_fields
        .as_ref()
        .filter(|required| !required.is_empty())
    {
        // Sorted by name; the sort is stable, so fields of one name keep their order.
        let mut sorted: Vec<_> = required.iter().collect();
        sorted.sort_by(|a, b| a.name.cmp(&b.name));
        body.insert(
            "required_fields".into(),
            Json::Array(
                sorted
                    .into_iter()
                    .map(|field| {
                        let mut out = Object::new();
                        out.insert("name".into(), field.name.as_str().into());
                        out.insert("type".into(), literal(&field.r#type));
                        Json::Object(out)
                    })
                    .collect(),
            ),
        );
    }
    if let Some(integrations) = block
        .integration
        .as_ref()
        .filter(|integrations| !integrations.is_empty())
    {
        body.insert(
            "related_integrations".into(),
            Json::Array(integrations.iter().map(related_integration).collect()),
        );
    }
    if let Some(setup_text) = block
        .guide
        .as_ref()
        .and_then(|guide| guide.setup.as_deref())
        .filter(|text| !text.is_empty())
    {
        body.insert("setup".into(), setup_text.trim_end().into());
    }
    if let Some(positives) = block
        .false_positives
        .as_deref()
        .filter(|positives| !positives.is_empty())
    {
        body.insert("false_positives".into(), names(positives));
    }
    if block.building_block {
        body.insert("building_block_type".into(), "default".into());
    }
    if let Some(exceptions) = &block.exceptions {
        let mut lists: Vec<Json> = exceptions
            .lists
            .iter()
            .flatten()
            .map(|list| {
                let mut out = Object::new();
                out.insert("id".into(), list.id.as_str().into());
                out.insert("list_id".into(), list.list_id.as_str().into());
                out.insert("namespace_type".into(), literal(&list.namespace_type));
                out.insert("type".into(), literal(&list.r#type));
                Json::Object(out)
            })
            .collect();
        if exceptions.endpoint {
            let mut endpoint = Object::new();
            endpoint.insert("id".into(), "endpoint_list".into());
            endpoint.insert("list_id".into(), "endpoint_list".into());
            endpoint.insert("namespace_type".into(), "agnostic".into());
            endpoint.insert("type".into(), "endpoint".into());
            // The model's list types are `detection` and `rule_default`: no
            // list of the block is this one.
            lists.push(Json::Object(endpoint));
        }
        if !lists.is_empty() {
            body.insert("exceptions_list".into(), Json::Array(lists));
        }
    }
}

/// `tags`, `author` and `references`.
fn insert_provenance(body: &mut Object, rule: &Rule, block: &ElasticConfig, setup: &Setup) {
    let tags = text::unique(
        std::iter::once(MARKER_TAG.to_owned())
            .chain(setup.tags.iter().cloned())
            .chain(block.tags.iter().flatten().cloned()),
    );
    body.insert("tags".into(), tags.into());

    let metadata = rule.data.get("metadata");
    let author = metadata.and_then(|metadata| field(metadata, "author"));
    let contributors = deploy::texts(metadata.and_then(|metadata| field(metadata, "contributors")));
    let candidates = author
        .into_iter()
        .map(Json::to_text)
        .chain(contributors)
        .filter(|name| !name.is_empty());
    let authors = text::unique(candidates);
    if !authors.is_empty() {
        body.insert("author".into(), authors.into());
    }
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
        body.insert(
            "references".into(),
            Json::Array(keys.into_iter().map(|key| public[key].clone()).collect()),
        );
    }
}

/// The investigation `note`: the guide's, else the response procedure's.
fn insert_note(body: &mut Object, rule: &Rule, block: &ElasticConfig) {
    let analysis = rule
        .response()
        .and_then(|response| response.get("procedure"))
        .and_then(|procedure| procedure.get("analysis"))
        .filter(|value| value.is_filled());
    let note = block
        .guide
        .as_ref()
        .and_then(|guide| guide.investigation.as_deref())
        .filter(|text| !text.is_empty())
        .map(str::to_owned)
        .or_else(|| analysis.map(Json::to_text));
    if let Some(text) = note {
        body.insert("note".into(), text.trim_end().into());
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
