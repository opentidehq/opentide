//! Datadog Cloud SIEM (RFC `docs/internal/rfc-datadog-cloud-siem.md` §7): an
//! opentide rule's `datadog` block as the body of a v2 Security Monitoring
//! rule.
//!
//! The author writes the queries, the detection, the cases and the signal
//! settings; the rest is derived from the rule: the message (§7.3), when the
//! block has none, and the tags (§7.4). The same body is sent to
//! `POST /security_monitoring/rules/validation`, to `POST
//! /security_monitoring/rules` (create) and, with the `version` the `GET`
//! returned, to `PUT /security_monitoring/rules/{id}` (update). Keys are
//! built in the order of the RFC's §7.2; `tests/fixtures/datadog/` holds the
//! rules.
//!
//! Facts the RFC marks unverified are not filled in: the anomaly options are
//! sent only as the block sets them, and `detectIpTransition` only when
//! `true`. What a live organisation answered settles the rest (#1918): a
//! `new_value` rule sends `evaluationWindow: 0`, as Datadog's own store it, an
//! `anomaly` rule sends the 30 minutes Datadog stores whatever is sent, and
//! `new_value` learns for a duration (`learningMethod: duration`) or until a
//! count (`learningMethod: threshold`).

use std::collections::BTreeMap;
use std::path::Path;

use opentide_schema::objects::platform::datadog::{
    ANOMALY_WINDOW, DEFAULT_KEEP_ALIVE, DEFAULT_LOCATION, DEFAULT_MAX_DURATION, DEFAULT_METHOD,
    DEFAULT_NEW_VALUE_LEARNING, DEFAULT_WINDOW, DatadogCase, DatadogConfig, DatadogDetection,
    DatadogMethod, DatadogQuery, DatadogStep, anomaly_learning_hours, bucket_seconds, days,
    default_query_name, tag_problem, window_seconds,
};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::technique;
use opentide_workspace::FileSystem;
use serde::Serialize;
use vstd::prelude::*;

use crate::Context;
use crate::attack;
use crate::config::Tenant;
use crate::deploy;
use crate::elastic::rule_techniques;
use crate::json::{Json, Object};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Datadog.as_str();
/// The platform's name in messages.
pub const DISPLAY: &str = "Datadog Cloud SIEM";
/// The detection rules endpoint, relative to the API base URL.
#[verus_verify]
pub const RULES_PATH: &str = "/api/v2/security_monitoring/rules";
/// The rule validation endpoint.
#[verus_verify]
pub const VALIDATION_PATH: &str = "/api/v2/security_monitoring/rules/validation";
/// The Logs Search endpoint.
pub const LOGS_SEARCH_PATH: &str = "/api/v2/logs/events/search";
/// The rule type of every 1.0 block.
pub const RULE_TYPE: &str = "log_detection";
/// A case's status when neither the case nor `response.alert_severity`
/// names one.
pub const DEFAULT_SEVERITY: &str = "info";
/// The tag a `PREVIEW` deploy adds (RFC §8.3).
pub const PREVIEW_TAG: &str = "opentide_strategy:preview";
/// The tag that names the opentide rule (advisory only: the deployment state
/// is the proof).
#[verus_verify]
pub const UUID_TAG: &str = "opentide_uuid";
/// The field impossible travel measures when the query names none
/// (`queries[].location`).
pub const GEO_FIELD: &str = DEFAULT_LOCATION;
/// The minutes the `--live` search of a query looks back.
pub const LIVE_WINDOW_MINUTES: i64 = 1;
/// The most events Logs Search returns in a page.
pub const PAGE_LIMIT: usize = 5000;

/// `response.alert_severity` → a case's `status` (RFC §7.1).
fn alert_severity(name: &str) -> Option<&'static str> {
    match name {
        "informational" => Some("info"),
        "low" => Some("low"),
        "medium" => Some("medium"),
        "high" => Some("high"),
        "critical" => Some("critical"),
        _ => None,
    }
}

/// `detection.method` → `options.detectionMethod`.
fn detection_method(method: &str) -> &str {
    match method {
        "anomaly" => "anomaly_detection",
        "sequence" => "sequence_detection",
        other => other,
    }
}

/// The attribute every Datadog signal carries for the rule that created it.
pub const RULE_ID_ATTRIBUTE: &str = "@workflow.rule.id";

/// The Datadog ids of the rules `from: signals` queries name, by their
/// opentide UUID, on one tenant.
pub type RuleIds = BTreeMap<String, String>;

/// How the rules a `from: signals` query names become Datadog ids: shown as
/// `<rule:UUID>` in a dry run, or read from a tenant's deployment state.
///
/// Whatever is compared with the rule a tenant holds is compiled with that
/// tenant's ids: a placeholder inside a query never equals the id Datadog
/// answers (#4722).
#[derive(Debug, Clone, Copy)]
pub enum References<'a> {
    /// No tenant: each id is shown as `<rule:UUID>`.
    Placeholders,
    /// The ids recorded on the tenant named; a rule with none fails the
    /// compile with `datadog_rule_reference`.
    Tenant {
        /// The tenant's name, for the error.
        tenant: &'a str,
        /// The ids recorded on it.
        ids: &'a RuleIds,
    },
    /// The ids recorded on a tenant, and `<rule:UUID>` for a rule with none:
    /// what a read-back holds the tenant's rule to ([`crate::preview::datadog_body`]).
    /// The tenant never gave such a rule an id, so no query it holds names it.
    Recorded(&'a RuleIds),
}

/// A dry run's stand-in for the Datadog id of the rule `uuid`.
pub fn rule_placeholder(uuid: &str) -> String {
    format!("<rule:{uuid}>")
}

/// The UUIDs the `rules` of a rule's `from: signals` queries name, each
/// once, in order (none for a block that does not read).
pub fn referenced_rules(rule: &Rule) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let queries = rule
        .block(PLATFORM)
        .and_then(|block| block.get("queries"))
        .and_then(Json::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default();
    for query in queries {
        let listed = query
            .get("rules")
            .and_then(Json::as_array)
            .map(Vec::as_slice)
            .unwrap_or_default();
        for uuid in listed.iter().filter_map(Json::as_str) {
            let uuid = uuid.to_lowercase();
            if !found.contains(&uuid) {
                found.push(uuid);
            }
        }
    }
    found
}

/// The ids the workspace's deployment state records on `tenant` for the
/// rules `rule` names: each rule's binding the run sees, the inflight id
/// record's too when the run *records* ([`crate::plan::bound_id`]), so a
/// pull request run finds the rule it created. A rule with no id, or whose
/// files do not read, is left out: the compile names it.
pub fn recorded_ids(
    fs: &dyn FileSystem,
    workspace: &Path,
    tenant: &str,
    rule: &Rule,
    records: bool,
) -> RuleIds {
    referenced_rules(rule)
        .into_iter()
        .filter_map(|uuid| {
            let id = crate::plan::bound_id(fs, workspace, &uuid, PLATFORM, tenant.trim(), records)?;
            Some((uuid, id))
        })
        .collect()
}

/// The first inflight id record that cannot be read among the rules
/// *rule*'s `from: signals` queries name, when the run *records*: its rule
/// then fails with the state's code ([`StateError::code`]), as a rule whose
/// own record does not read does, rather than as a named rule with no id.
/// `None` for a run that does not record, or when each record reads.
///
/// [`StateError::code`]: opentide_workspace::state::shard::StateError
pub fn unreadable_record(
    fs: &dyn FileSystem,
    workspace: &Path,
    tenant: &str,
    rule: &Rule,
    records: bool,
) -> Option<opentide_workspace::state::shard::StateError> {
    if !records {
        return None;
    }
    referenced_rules(rule).into_iter().find_map(|uuid| {
        opentide_workspace::state::inflight::seen_id(
            fs,
            workspace,
            &uuid,
            PLATFORM,
            tenant.trim(),
            true,
        )
        .err()
    })
}

/// The order a tenant's rules deploy in: every rule another names in `rules`
/// before it, the rest in their order. `rules[i]` is a rule's UUID and the
/// UUIDs it names. Rules in a cycle, and the rules that need them, keep their
/// order, after the others.
pub fn reference_order(rules: &[(String, Vec<String>)]) -> Vec<usize> {
    let mut placed = vec![false; rules.len()];
    let mut order = Vec::with_capacity(rules.len());
    let needs = |index: usize, placed: &[bool]| {
        rules[index].1.iter().any(|named| {
            rules.iter().enumerate().any(|(other, (uuid, _))| {
                other != index && !placed[other] && uuid.eq_ignore_ascii_case(named)
            })
        })
    };
    // Each pass places one rule, so there are at most as many passes as rules.
    for _ in 0..rules.len() {
        let Some(next) = (0..rules.len()).find(|&index| !placed[index] && !needs(index, &placed))
        else {
            break;
        };
        placed[next] = true;
        order.push(next);
    }
    order.extend((0..rules.len()).filter(|&index| !placed[index]));
    order
}

/// The Datadog id of the rule `uuid` that `rule` names, under `references`.
fn reference_id(
    cx: &Context<'_>,
    rule: &Rule,
    uuid: &str,
    references: References<'_>,
) -> Result<String, CompileError> {
    let (tenant, ids) = match references {
        References::Placeholders => return Ok(rule_placeholder(uuid)),
        References::Recorded(ids) => {
            return Ok(ids
                .get(&uuid.to_lowercase())
                .cloned()
                .unwrap_or_else(|| rule_placeholder(uuid)));
        }
        References::Tenant { tenant, ids } => (tenant, ids),
    };
    if let Some(id) = ids.get(&uuid.to_lowercase()) {
        return Ok(id.clone());
    }
    let named = cx
        .index
        .get("rule", uuid)
        .and_then(|object| object.root())
        .map(|root| Rule::new(root, None).name)
        .filter(|name| !name.is_empty())
        .map_or_else(String::new, |name| format!(" ({name})"));
    Err(CompileError::new(
        CompileCode::DatadogRuleReference,
        format!(
            "{DISPLAY}: rule {} ({}) counts the signals of rule {uuid}{named}, which has no \
             Datadog id on tenant {} in deployment state",
            rule.uuid,
            rule.name,
            tenant.trim()
        ),
        Some(&format!("Deploy rule {uuid} to that tenant first")),
    ))
}

/// `queries[].from` → `dataSource`.
fn data_source(from: &str) -> &str {
    match from {
        "signals" => "security_signals",
        other => other,
    }
}

/// What a block deploys on one tenant.
#[derive(Debug, Clone, PartialEq)]
pub struct DatadogRule {
    /// The opentide rule's UUID.
    pub uuid: String,
    /// The Datadog rule name.
    pub name: String,
    /// The validation, create and update body.
    pub body: Json,
}

/// The text of a model's closed set (`DatadogMethod`, `DatadogSource`, …) as
/// the block writes it.
fn literal<T: Serialize>(value: &T) -> String {
    Json::from_serialize(value)
        .ok()
        .and_then(|value| value.as_str().map(str::to_owned))
        .unwrap_or_default()
}

/// A list of strings, as the API takes it.
fn strings(values: &[String]) -> Json {
    Json::Array(
        values
            .iter()
            .map(|value| Json::from(value.as_str()))
            .collect(),
    )
}

fn failed(text: &str) -> CompileError {
    CompileError::failed(DISPLAY, text)
}

/// The rule's Datadog block, or the error naming the rule.
fn block_of(rule: &Rule) -> Result<&Json, CompileError> {
    rule.block(PLATFORM).ok_or_else(|| {
        failed(&format!(
            "Rule {} ({}) has no datadog block",
            rule.uuid, rule.name
        ))
    })
}

/// The rule's block as the model `opentide validate` checks it with
/// (`DatadogConfig`, #1951; `typed::read_block`): a block the model refuses
/// fails with the field path the rule wrote and the model's reason
/// (`configurations.datadog.cases: missing required field`). A block whose only
/// faults are values a field's or the block's own check refuses
/// (`read_block`'s note: a window, a tag, a condition) is compiled as before:
/// `validate` reports them, and the compile refuses what it cannot send.
fn typed_block(rule: &Rule) -> Result<DatadogConfig, CompileError> {
    typed::read_block(block_of(rule)?, PLATFORM, DISPLAY)
}

/// The strategy the block's status maps to.
pub fn strategy(cx: &Context<'_>, rule: &Rule) -> Result<StatusStrategy, CompileError> {
    let status = deploy::status(block_of(rule)?).unwrap_or_default();
    deploy::strategy(cx, DISPLAY, &status)
}

/// The block's `name`, else the opentide rule's.
pub fn rule_name<'a>(rule_name: &'a str, block: &'a DatadogConfig) -> &'a str {
    Some(block.name.as_str())
        .filter(|name| !name.is_empty())
        .unwrap_or(rule_name)
}

/// The block's method, as written (`threshold` when unset).
fn method(block: &DatadogConfig) -> &'static str {
    match block
        .detection
        .as_ref()
        .and_then(|detection| detection.method)
    {
        None => DEFAULT_METHOD,
        Some(DatadogMethod::Threshold) => "threshold",
        Some(DatadogMethod::NewValue) => "new_value",
        Some(DatadogMethod::Anomaly) => "anomaly",
        Some(DatadogMethod::ImpossibleTravel) => "impossible_travel",
        Some(DatadogMethod::ThirdParty) => "third_party",
        Some(DatadogMethod::Sequence) => "sequence",
    }
}

/// Seconds of a window-valued text, or the error naming the key.
fn seconds(value: &str, key: &str) -> Result<Json, CompileError> {
    window_seconds(value)
        .map(Json::Int)
        .ok_or_else(|| failed(&format!("{key} {value:?} is not a Datadog window")))
}

/// A query's search as sent: with `rules`, the clause on the named rules'
/// ids ANDed with it, or alone when the search is `*`.
fn search_text(query: &DatadogQuery, ids: &[String]) -> String {
    let search = query.query.trim();
    if ids.is_empty() {
        return search.to_owned();
    }
    let clause = format!("{RULE_ID_ATTRIBUTE}:({})", ids.join(" OR "));
    if search == "*" {
        clause
    } else {
        format!("{clause} ({search})")
    }
}

fn query(index: usize, query: &DatadogQuery, method: &str, ids: &[String]) -> Json {
    let mut out = Object::new();
    // A new_value query is named only when the block names it (#3414);
    // Datadog's own carry a name or none.
    let name = match set(query.name.as_ref()) {
        Some(name) => Some(name.to_owned()),
        None if query.new_value.is_none() => Some(default_query_name(index)),
        None => None,
    };
    if let Some(name) = name {
        out.insert("name".into(), name.into());
    }
    out.insert("query".into(), search_text(query, ids).into());
    let from = query
        .from_
        .as_ref()
        .map_or_else(|| "logs".to_owned(), literal);
    out.insert("dataSource".into(), data_source(&from).into());
    let (aggregation, metrics, distinct): (&str, Option<Json>, Option<Json>) =
        if method == "impossible_travel" {
            let location = set(query.location.as_ref()).map_or(GEO_FIELD, str::trim);
            ("geo_data", Some(vec![location.to_owned()].into()), None)
        } else if let Some(new_value) = &query.new_value {
            ("new_value", Some(strings(new_value)), None)
        } else if let Some(field) = set(query.count_distinct.as_ref()) {
            ("cardinality", None, Some(vec![field.to_owned()].into()))
        } else if let Some(field) = set(query.sum.as_ref()) {
            ("sum", Some(vec![field.to_owned()].into()), None)
        } else if let Some(field) = set(query.max.as_ref()) {
            ("max", Some(vec![field.to_owned()].into()), None)
        } else {
            ("count", None, None)
        };
    out.insert("aggregation".into(), aggregation.into());
    out.insert(
        "groupByFields".into(),
        strings(query.group_by.as_deref().unwrap_or_default()),
    );
    out.insert(
        "distinctFields".into(),
        distinct.unwrap_or_else(|| Json::Array(Vec::new())),
    );
    if let Some(metrics) = metrics {
        out.insert("metrics".into(), metrics);
    }
    if query.keep_missing_groups == Some(true) {
        out.insert("hasOptionalGroupByFields".into(), Json::Bool(true));
    }
    Json::Object(out)
}

/// A case's `status`: its `severity`, else `response.alert_severity`'s, else
/// `info`.
pub fn case_status(rule: &Rule, case: &DatadogCase) -> String {
    case.severity
        .as_ref()
        .map_or_else(|| derived_status(rule), literal)
}

/// The status `response.alert_severity` names, else `info`.
fn derived_status(rule: &Rule) -> String {
    rule.response()
        .and_then(|response| response.get("alert_severity"))
        .and_then(|severity| alert_severity(&Json::to_text(severity).trim().to_lowercase()))
        .unwrap_or(DEFAULT_SEVERITY)
        .to_owned()
}

/// The handle a case's `notify` entry names on `tenant`: a raw `@handle` as
/// written; an alias through the tenant's `notifications`, or with no tenant
/// (a dry run) the placeholder `<tenant:notifications.ALIAS>`. An alias the
/// tenant does not define is `datadog_notification_alias`.
fn notification(entry: &str, tenant: Option<&Tenant>, uuid: &str) -> Result<String, CompileError> {
    if entry.starts_with('@') {
        return Ok(entry.to_owned());
    }
    let Some(tenant) = tenant else {
        return Ok(deploy::tenant_value(&format!("notifications.{entry}")));
    };
    deploy::setup(tenant, "notifications")
        .and_then(|aliases| aliases.get(entry))
        .and_then(Json::as_str)
        .map(str::to_owned)
        .ok_or_else(|| {
            CompileError::new(
                CompileCode::DatadogNotificationAlias,
                format!(
                    "{DISPLAY}: rule {uuid}: the notification alias {entry:?} is not defined on \
                     tenant {}",
                    deploy::tenant_name(tenant)
                ),
                Some(
                    "Add it to [tenants.setup.notifications] in platforms/datadog.toml, or write \
                     the Datadog @handle itself",
                ),
            )
        })
}

fn case(
    rule: &Rule,
    case: &DatadogCase,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    let mut out = Object::new();
    out.insert("name".into(), case.name.clone().unwrap_or_default().into());
    out.insert("status".into(), case_status(rule, case).into());
    if let Some(condition) = set(case.condition.as_ref()) {
        out.insert("condition".into(), condition.trim().into());
    }
    let notifications = if strategy == StatusStrategy::Preview {
        Vec::new()
    } else {
        case.notify
            .iter()
            .flatten()
            .map(|entry| notification(entry, tenant, &rule.uuid).map(Json::Str))
            .collect::<Result<Vec<_>, _>>()?
    };
    out.insert("notifications".into(), Json::Array(notifications));
    Ok(Json::Object(out))
}

/// A list of `notify` entries as handles: none under `PREVIEW`.
fn notifications(
    rule: &Rule,
    entries: Option<&Vec<String>>,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    if strategy == StatusStrategy::Preview {
        return Ok(Json::Array(Vec::new()));
    }
    entries
        .into_iter()
        .flatten()
        .map(|entry| notification(entry, tenant, &rule.uuid).map(Json::Str))
        .collect::<Result<Vec<_>, _>>()
        .map(Json::Array)
}

/// A third-party case as Datadog takes it (`thirdPartyCases[]`): its name,
/// status, query and notifications.
fn third_party_case(compiled: &Json, case: &DatadogCase) -> Json {
    let mut out = Object::new();
    for key in ["name", "status"] {
        out.insert(key.into(), compiled.get(key).cloned().unwrap_or(Json::Null));
    }
    out.insert(
        "query".into(),
        set(case.query.as_ref()).map_or("", str::trim).into(),
    );
    out.insert(
        "notifications".into(),
        compiled
            .get("notifications")
            .cloned()
            .unwrap_or_else(|| Json::Array(Vec::new())),
    );
    Json::Object(out)
}

/// `options.thirdPartyRuleOptions`: the signal title, the default status and
/// notifications, and the root queries.
fn third_party_options(
    rule: &Rule,
    block: &DatadogConfig,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    let detection = block.detection.as_ref();
    let mut out = Object::new();
    if let Some(title) = detection.and_then(|detection| set(detection.signal_title.as_ref())) {
        out.insert("signalTitleTemplate".into(), title.into());
    }
    let status = match detection.and_then(|detection| detection.default_severity.as_ref()) {
        Some(severity) => literal(severity),
        None => derived_status(rule),
    };
    out.insert("defaultStatus".into(), status.into());
    out.insert(
        "defaultNotifications".into(),
        notifications(
            rule,
            detection.and_then(|detection| detection.default_notify.as_ref()),
            strategy,
            tenant,
        )?,
    );
    out.insert(
        "rootQueries".into(),
        Json::Array(
            block
                .queries
                .iter()
                .map(|query| {
                    let mut root = Object::new();
                    root.insert("query".into(), query.query.trim().into());
                    root.insert(
                        "groupByFields".into(),
                        strings(query.group_by.as_deref().unwrap_or_default()),
                    );
                    Json::Object(root)
                })
                .collect(),
        ),
    );
    Ok(Json::Object(out))
}

/// `options.sequenceDetectionOptions`: the steps, and a transition from each
/// step to the next, within the next one's `within`.
fn sequence_options(steps: &[DatadogStep]) -> Result<Json, CompileError> {
    let mut compiled = Vec::with_capacity(steps.len());
    let mut transitions = Vec::with_capacity(steps.len().saturating_sub(1));
    for (index, step) in steps.iter().enumerate() {
        let mut out = Object::new();
        out.insert("name".into(), step.name.as_str().into());
        out.insert("condition".into(), step.condition.trim().into());
        out.insert(
            "evaluationWindow".into(),
            seconds(&step.window, "a step's window")?,
        );
        compiled.push(Json::Object(out));
        if let Some(previous) = index.checked_sub(1).and_then(|at| steps.get(at)) {
            let within = set(step.within.as_ref()).ok_or_else(|| {
                failed(&format!(
                    "step {} follows step {}: it needs within",
                    step.name, previous.name
                ))
            })?;
            let mut transition = Object::new();
            transition.insert("parent".into(), previous.name.as_str().into());
            transition.insert("child".into(), step.name.as_str().into());
            transition.insert(
                "evaluationWindow".into(),
                seconds(within, "a step's within")?,
            );
            transitions.push(Json::Object(transition));
        }
    }
    let mut out = Object::new();
    out.insert("steps".into(), Json::Array(compiled));
    out.insert("stepTransitions".into(), Json::Array(transitions));
    Ok(Json::Object(out))
}

fn options(block: &DatadogConfig) -> Result<Json, CompileError> {
    let detection = block.detection.as_ref();
    let signal = block.signal.as_ref();
    let method = method(block);
    let mut out = Object::new();
    out.insert("detectionMethod".into(), detection_method(method).into());
    out.insert(
        "evaluationWindow".into(),
        evaluation_window(method, detection)?,
    );
    let keep_alive = signal
        .and_then(|signal| signal.keep_alive.as_deref())
        .unwrap_or(DEFAULT_KEEP_ALIVE);
    out.insert(
        "keepAlive".into(),
        seconds(keep_alive, "signal.keep_alive")?,
    );
    let max_duration = signal
        .and_then(|signal| signal.max_duration.as_deref())
        .unwrap_or(DEFAULT_MAX_DURATION);
    out.insert(
        "maxSignalDuration".into(),
        seconds(max_duration, "signal.max_duration")?,
    );
    out.insert(
        "decreaseCriticalityBasedOnEnv".into(),
        Json::Bool(signal.is_some_and(|signal| signal.downgrade_non_production == Some(true))),
    );
    method_options(method, detection, &mut out)?;
    Ok(Json::Object(out))
}

/// `options.evaluationWindow`: `detection.window`, else the method's default;
/// `0` under `new_value`, which has no window ("New value rules do not use
/// evaluation window", and Datadog's own store 0); 30 minutes under
/// `anomaly`, which Datadog stores whatever is sent. A window the method does
/// not take is refused, as `validate` refuses it: sent, it would be refused
/// (`new_value`) or drift forever (`anomaly`).
fn evaluation_window(
    method: &str,
    detection: Option<&DatadogDetection>,
) -> Result<Json, CompileError> {
    let written = detection.and_then(|detection| detection.window.as_deref());
    match (method, written) {
        ("new_value" | "sequence", None) => Ok(Json::Int(0)),
        ("new_value" | "sequence", Some(window)) => Err(failed(&format!(
            "method: {method} has no window: remove detection.window ({window:?})"
        ))),
        ("anomaly", Some(window)) if window != ANOMALY_WINDOW => Err(failed(&format!(
            "under anomaly, detection.window is {ANOMALY_WINDOW}, the window Datadog stores, \
             not {window:?}"
        ))),
        ("anomaly", _) => seconds(ANOMALY_WINDOW, "detection.window"),
        (_, window) => seconds(window.unwrap_or(DEFAULT_WINDOW), "detection.window"),
    }
}

/// The window the derived message names: none for `new_value`.
fn window_text<'a>(method: &str, detection: Option<&'a DatadogDetection>) -> Option<&'a str> {
    match method {
        "new_value" | "sequence" => None,
        "anomaly" => Some(ANOMALY_WINDOW),
        _ => Some(
            detection
                .and_then(|detection| detection.window.as_deref())
                .unwrap_or(DEFAULT_WINDOW),
        ),
    }
}

/// The method's own options (RFC §5.4), each in the unit its API property
/// takes: `newValueOptions`, `anomalyDetectionOptions` (only what the block
/// sets: the defaults are unverified) or `impossibleTravelOptions`.
fn method_options(
    method: &str,
    detection: Option<&DatadogDetection>,
    out: &mut Object,
) -> Result<(), CompileError> {
    let forget_after = detection.and_then(|detection| set(detection.forget_after.as_ref()));
    let learning = detection.and_then(|detection| set(detection.learning.as_ref()));
    let day_count = |value: &str, low: i64, key: &str| {
        days(value, low)
            .map(Json::Int)
            .ok_or_else(|| failed(&format!("{key} {value:?} is not a number of days")))
    };
    match method {
        "new_value" => {
            let mut new_value = Object::new();
            let forget = forget_after
                .ok_or_else(|| failed("method: new_value needs detection.forget_after"))?;
            new_value.insert(
                "forgetAfter".into(),
                day_count(forget, 1, "detection.forget_after")?,
            );
            match detection.and_then(|detection| detection.learning_threshold) {
                Some(threshold) => {
                    if learning.is_some() {
                        return Err(failed(
                            "method: new_value takes detection.learning or \
                             detection.learning_threshold, not both",
                        ));
                    }
                    new_value.insert("learningMethod".into(), "threshold".into());
                    new_value.insert("learningThreshold".into(), Json::Int(threshold));
                }
                None => {
                    new_value.insert("learningMethod".into(), "duration".into());
                    new_value.insert(
                        "learningDuration".into(),
                        day_count(
                            learning.unwrap_or(DEFAULT_NEW_VALUE_LEARNING),
                            0,
                            "detection.learning",
                        )?,
                    );
                }
            }
            out.insert("newValueOptions".into(), Json::Object(new_value));
        }
        "anomaly" => {
            let mut anomaly = Object::new();
            if let Some(bucket) = detection.and_then(|detection| set(detection.bucket.as_ref())) {
                anomaly.insert(
                    "bucketDuration".into(),
                    bucket_seconds(bucket).map(Json::Int).ok_or_else(|| {
                        failed(&format!("detection.bucket {bucket:?} is not a bucket"))
                    })?,
                );
            }
            if let Some(learning) = learning {
                anomaly.insert(
                    "learningDuration".into(),
                    anomaly_learning_hours(learning)
                        .map(Json::Int)
                        .ok_or_else(|| {
                            failed(&format!(
                                "detection.learning {learning:?} is not an anomaly learning \
                                 duration"
                            ))
                        })?,
                );
            }
            if let Some(tolerance) = detection.and_then(|detection| detection.tolerance) {
                anomaly.insert("detectionTolerance".into(), Json::Int(tolerance));
            }
            out.insert("anomalyDetectionOptions".into(), Json::Object(anomaly));
        }
        "impossible_travel" => {
            out.insert(
                "impossibleTravelOptions".into(),
                travel_options(detection, learning)?,
            );
        }
        "sequence" => {
            let steps = detection
                .and_then(|detection| detection.steps.as_deref())
                .ok_or_else(|| failed("method: sequence needs detection.steps"))?;
            out.insert("sequenceDetectionOptions".into(), sequence_options(steps)?);
        }
        _ => {}
    }
    Ok(())
}

/// `impossibleTravelOptions`: the location baseline, on when the block says
/// so, else when `learning` sets its duration (on without `learning`,
/// Datadog picks the duration, #3414), and IP transitions when asked.
fn travel_options(
    detection: Option<&DatadogDetection>,
    learning: Option<&str>,
) -> Result<Json, CompileError> {
    let mut travel = Object::new();
    let baseline = detection
        .and_then(|detection| detection.baseline_user_locations)
        .unwrap_or(learning.is_some());
    if !baseline && learning.is_some() {
        return Err(failed(
            "detection.learning is the location baseline's duration: it does not go \
             with baseline_user_locations: false",
        ));
    }
    travel.insert("baselineUserLocations".into(), Json::Bool(baseline));
    if let Some(learning) = learning {
        travel.insert(
            "baselineUserLocationsDuration".into(),
            days(learning, 1).map(Json::Int).ok_or_else(|| {
                failed(&format!(
                    "detection.learning {learning:?} is not a number of days"
                ))
            })?,
        );
    }
    if detection.is_some_and(|detection| detection.detect_ip_transitions == Some(true)) {
        travel.insert("detectIpTransition".into(), Json::Bool(true));
    }
    Ok(Json::Object(travel))
}

/// Markdown text with Datadog's template braces kept literal: a `{{` in a
/// description is not read as a template variable (RFC §7.3). A space goes
/// between every two equal braces in a row, so a longer run (`{{{`, which
/// one replace left as `{ {{`) holds no `{{` or `}}` either (#2597). Proved:
/// the result is the text with spaces inserted and no `{{` or `}}`, whatever
/// the text; take the spaces that were added away and the text is back.
#[verus_spec(r =>
    ensures
        r@ == escape_spec(text@),
        spaces_inserted(text@, r@),
        no_doubled_brace(r@),
)]
pub fn escape_template(text: &str) -> String {
    let mut escaped = String::with_capacity(text.len());
    let mut previous: Option<char> = None;
    proof_decl! { let ghost mut read: Seq<char> = Seq::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            read == iter.history(),
            escaped@ == escape_spec(read),
            previous == if read.len() > 0 {
                Some(read.last())
            } else {
                None::<char>
            },
    ))]
    for c in text.chars() {
        proof! {
            let next = read.push(c);
            assert(next.drop_last() =~= read);
            assert(next.last() == c);
            if read.len() > 0 {
                assert(next[read.len() - 1] == read.last());
            }
            read = next;
        }
        let doubled = match previous {
            Some(p) => p == c,
            None => false,
        };
        if (c == '{' || c == '}') && doubled {
            escaped.push(' ');
        }
        escaped.push(c);
        previous = Some(c);
    }
    proof! {
        assert(read =~= text@);
        lemma_escape(text@);
    }
    escaped
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A template brace: Datadog reads a doubled one as a variable.
pub open spec fn brace(c: char) -> bool {
    c == '{' || c == '}'
}

/// What [`escape_template`] writes for `text`: a space goes before a brace
/// that follows an equal brace, so no two of them touch.
pub open spec fn escape_spec(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        let before = escape_spec(text.drop_last());
        let c = text.last();
        if text.len() >= 2 && brace(c) && text[text.len() - 2] == c {
            before.push(' ').push(c)
        } else {
            before.push(c)
        }
    }
}

/// `text` with spaces inserted: `shown` holds `text`'s characters in order,
/// and between them only spaces.
pub open spec fn spaces_inserted(text: Seq<char>, shown: Seq<char>) -> bool
    decreases shown.len(),
{
    if shown.len() == 0 {
        text.len() == 0
    } else if text.len() > 0 && shown.last() == text.last() && spaces_inserted(
        text.drop_last(),
        shown.drop_last(),
    ) {
        true
    } else {
        shown.last() == ' ' && spaces_inserted(text, shown.drop_last())
    }
}

/// No two equal braces in a row: no `{{`, no `}}`.
pub open spec fn no_doubled_brace(text: Seq<char>) -> bool {
    forall|i: int|
        0 <= i < text.len() - 1 ==> !(brace(#[trigger] text[i]) && text[i] == text[i + 1])
}

/// What `escape_spec` is: spaces inserted into the text, no doubled brace,
/// and the same last character (a text is never made to end in a space).
proof fn lemma_escape(text: Seq<char>)
    ensures
        spaces_inserted(text, escape_spec(text)),
        no_doubled_brace(escape_spec(text)),
        text.len() > 0 ==> escape_spec(text).len() > 0 && escape_spec(text).last() == text.last(),
    decreases text.len(),
{
    if text.len() > 0 {
        let init = text.drop_last();
        lemma_escape(init);
        let before = escape_spec(init);
        let c = text.last();
        if text.len() >= 2 && brace(c) && text[text.len() - 2] == c {
            let spaced = before.push(' ');
            assert(spaced.drop_last() =~= before);
            assert(spaced.push(c).drop_last() =~= spaced);
            assert(spaces_inserted(init, before));
            assert(init.last() == c);
            assert(spaced.last() == ' ');
            assert(spaced.last() != init.last());
            assert(spaces_inserted(init, spaced));
            assert(spaces_inserted(text, spaced.push(c)));
            assert(init.last() == c);
            assert(before.last() == c);
            assert forall|i: int| 0 <= i < spaced.push(c).len() - 1 implies !(brace(
                #[trigger] spaced.push(c)[i],
            ) && spaced.push(c)[i] == spaced.push(c)[i + 1]) by {
                if i < before.len() - 1 {
                    assert(spaced.push(c)[i] == before[i] && spaced.push(c)[i + 1] == before[i
                        + 1]);
                }
            }
        } else {
            let pushed = before.push(c);
            assert(pushed.drop_last() =~= before);
            assert(spaces_inserted(text, pushed));
            assert forall|i: int| 0 <= i < pushed.len() - 1 implies !(brace(#[trigger] pushed[i])
                && pushed[i] == pushed[i + 1]) by {
                if i < before.len() - 1 {
                    assert(pushed[i] == before[i] && pushed[i + 1] == before[i + 1]);
                }
            }
        }
    }
}

} // verus!

/// The query and its cases in words, for the derived message's Strategy.
fn strategy_text(block: &DatadogConfig) -> String {
    let method = method(block);
    let mut lines = Vec::new();
    for (index, query) in block.queries.iter().enumerate() {
        let search = escape_template(query.query.trim()).replace('`', "'");
        if method == "third_party" {
            lines.push(format!("- Root query searches logs: `{search}`"));
            continue;
        }
        let name =
            set(query.name.as_ref()).map_or_else(|| default_query_name(index), str::to_owned);
        let from = query
            .from_
            .as_ref()
            .map_or_else(|| "logs".to_owned(), literal);
        lines.push(format!("- Query `{name}` searches {from}: `{search}`"));
    }
    match window_text(method, block.detection.as_ref()) {
        Some(window) => lines.push(format!(
            "- Detection method: {method}, over a {window} window."
        )),
        None => lines.push(format!("- Detection method: {method}.")),
    }
    let steps = block
        .detection
        .as_ref()
        .and_then(|detection| detection.steps.as_deref())
        .unwrap_or_default();
    for (index, step) in steps.iter().enumerate() {
        let line = format!(
            "- Step `{}`: `{}` over {}",
            step.name,
            escape_template(step.condition.trim()),
            step.window
        );
        match index.checked_sub(1).and_then(|at| steps.get(at)) {
            Some(previous) => lines.push(format!(
                "{line}, within {} of `{}`.",
                step.within.as_deref().unwrap_or_default(),
                previous.name
            )),
            None => lines.push(format!("{line}.")),
        }
    }
    if let Some(schedule) = &block.schedule {
        lines.push(format!(
            "- Runs on the schedule `{}` ({}).",
            escape_template(&schedule.rrule),
            escape_template(&schedule.timezone)
        ));
    }
    for case in &block.cases {
        let label = set(case.name.as_ref()).unwrap_or("A case");
        if let Some(condition) = set(case.condition.as_ref()) {
            lines.push(format!(
                "- {}: `{}`",
                escape_template(label),
                escape_template(condition.trim())
            ));
        } else if let Some(query) = set(case.query.as_ref()) {
            lines.push(format!(
                "- {}: query `{}`",
                escape_template(label),
                escape_template(query.trim()).replace('`', "'")
            ));
        } else {
            lines.push(format!("- {}.", escape_template(label)));
        }
    }
    lines.join("\n")
}

/// The message when the block has none (RFC §7.3): Goal, Strategy and Triage
/// and response, in the sections Datadog's own rules use.
pub fn derive_message(rule: &Rule, block: &DatadogConfig) -> String {
    let mut sections = vec![format!(
        "## Goal\n{}",
        escape_template(rule.description().trim())
    )];
    sections.push(format!("## Strategy\n{}", strategy_text(block)));
    let procedure = rule
        .response()
        .and_then(|response| response.get("procedure"))
        .map(procedure_text)
        .filter(|text| !text.trim().is_empty());
    if let Some(procedure) = procedure {
        sections.push(format!(
            "## Triage and response\n{}",
            escape_template(procedure.trim())
        ));
    }
    sections.join("\n\n")
}

/// `response.procedure` as text: a string as it is, a table's values each on
/// a line.
fn procedure_text(procedure: &Json) -> String {
    match procedure {
        Json::Str(text) => text.clone(),
        Json::Object(fields) => fields
            .iter()
            .filter(|(_, value)| !value.is_null())
            .map(|(key, value)| format!("### {key}\n{}", Json::to_text(value).trim()))
            .collect::<Vec<_>>()
            .join("\n\n"),
        other => Json::to_text(other),
    }
}

/// A name in a tag: lower case, every run of other characters one `-`.
fn slug(text: &str) -> String {
    let mut out = String::new();
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if !out.ends_with('-') && !out.is_empty() {
            out.push('-');
        }
    }
    out.trim_end_matches('-').to_owned()
}

/// The parent of a sub-technique (`T1110.001` → `T1110`): the one reading of
/// an id's parent, [`technique::parent`], proved.
fn parent_technique(id: &str) -> String {
    technique::parent(id)
}

/// The values of `source:` the queries name (`source:okta`), each once, in
/// order. A quoted or grouped value is left out: only a plain term names one
/// source.
pub fn sources(block: &DatadogConfig) -> Vec<String> {
    plain_sources(block.queries.iter().map(|query| query.query.as_str()))
}

/// [`sources`] of the searches themselves.
fn plain_sources<'q>(searches: impl IntoIterator<Item = &'q str>) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for search in searches {
        let mut previous: Option<char> = None;
        let mut rest = search;
        while let Some((head, after)) = rest.split_once("source:") {
            let before = head.chars().next_back().or(previous);
            let starts_a_term =
                before.is_none_or(|ch| ch.is_whitespace() || matches!(ch, '(' | '+'));
            let value: String = after
                .chars()
                .take_while(|ch| !ch.is_whitespace() && !matches!(ch, '(' | ')' | '"' | '\\'))
                .collect();
            let negated = head.ends_with('-')
                || head
                    .trim_end()
                    .rsplit(|ch: char| ch.is_whitespace() || ch == '(')
                    .next()
                    == Some("NOT");
            if starts_a_term && !value.is_empty() && !value.contains(['*', '?']) && !negated {
                let value = value.to_lowercase();
                if !found.contains(&value) {
                    found.push(value);
                }
            }
            previous = Some(':');
            rest = after;
        }
    }
    found
}

/// The prefix of Datadog's rule category tag.
const CATEGORY: &str = "security:";

/// The derived tags (RFC §7.4): `source:`, `tactic:`, `technique:`,
/// `security:attack` and `opentide_uuid:`, all lower case. Techniques come
/// from the rule and the objectives it inherits, sub-techniques as their
/// parents. `security:` is Datadog's rule category: a block that names one
/// (`security:compliance`) keeps it alone.
pub fn derived_tags(cx: &Context<'_>, rule: &Rule, block: &DatadogConfig) -> Vec<String> {
    // A source Datadog would rewrite as a tag is left out: the tag the rule
    // holds would never equal the one compiled.
    let mut tags: Vec<String> = sources(block)
        .into_iter()
        .map(|source| format!("source:{source}"))
        .filter(|tag| tag_problem(tag).is_none())
        .collect();
    let mut techniques: Vec<String> = Vec::new();
    for id in rule_techniques(cx, rule) {
        let parent = parent_technique(&id);
        if !techniques.contains(&parent) {
            techniques.push(parent);
        }
    }
    let mut tactics: Vec<(&str, &str)> = Vec::new();
    let mut technique_tags = Vec::new();
    for id in &techniques {
        let Some(name) = cx.attack.name(id) else {
            continue;
        };
        if attack::non_enterprise(name) {
            continue;
        }
        technique_tags.push(format!("technique:{}-{}", id.to_lowercase(), slug(name)));
        for stage in cx.attack.stages(id) {
            if let Some(tactic) = attack::tactic(&stage)
                && !tactics.contains(&tactic)
            {
                tactics.push(tactic);
            }
        }
    }
    tags.extend(
        attack::TACTIC_ORDER
            .iter()
            .filter(|tactic| tactics.contains(tactic))
            .map(|(name, id)| format!("tactic:{}-{}", id.to_lowercase(), slug(name))),
    );
    tags.extend(technique_tags);
    let has_category = block.tags.iter().flatten().any(|tag| {
        tag.get(..CATEGORY.len())
            .is_some_and(|head| head.eq_ignore_ascii_case(CATEGORY))
    });
    if !has_category {
        tags.push("security:attack".to_owned());
    }
    tags.push(format!("{UUID_TAG}:{}", rule.uuid.to_lowercase()));
    tags
}

/// Every tag the body sends: the block's, the derived ones, the tenant's,
/// and under `PREVIEW` the preview tag, each once, in that order. A tenant
/// tag Datadog would refuse or rewrite fails the compile (`datadog_tag`).
fn tags(
    cx: &Context<'_>,
    rule: &Rule,
    block: &DatadogConfig,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<Vec<String>, CompileError> {
    let mut all: Vec<String> = block.tags.clone().unwrap_or_default();
    // The block's tags are the model's to check, but a `[[modifiers]]` entry
    // rewrites them after validation: they are checked as sent.
    if let Some(problem) = all.iter().find_map(|tag| tag_problem(tag)) {
        return Err(CompileError::new(
            CompileCode::DatadogTag,
            format!("{DISPLAY}: rule {}: tag {problem}", rule.uuid),
            Some("Fix the tag in the block's tags, or in the modifier that sets them"),
        ));
    }
    all.extend(derived_tags(cx, rule, block));
    if let Some(tenant) = tenant {
        for tag in deploy::strings(deploy::setup(tenant, "tags")) {
            if let Some(problem) = tag_problem(&tag) {
                return Err(CompileError::new(
                    CompileCode::DatadogTag,
                    format!(
                        "{DISPLAY}: tenant {}: tag {problem}",
                        deploy::tenant_name(tenant)
                    ),
                    Some("Fix the tag in [tenants.setup] tags of platforms/datadog.toml"),
                ));
            }
            all.push(tag);
        }
    }
    if strategy == StatusStrategy::Preview {
        all.push(PREVIEW_TAG.to_owned());
    }
    let mut unique: Vec<String> = Vec::with_capacity(all.len());
    for tag in all {
        if !unique.contains(&tag) {
            unique.push(tag);
        }
    }
    Ok(unique)
}

/// The body of `rule` under `strategy` on `tenant` (none for a dry run,
/// which shows a notification alias as `<tenant:notifications.ALIAS>` and no
/// tenant tags), RFC §7.2, with the ids of the rules `from: signals` queries
/// name read as `references` says.
pub fn compile_body_with(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
    references: References<'_>,
) -> Result<Json, CompileError> {
    let block = typed_block(rule)?;
    let method = method(&block);
    let mut body = Object::new();
    body.insert("name".into(), rule_name(&rule.name, &block).into());
    body.insert("type".into(), RULE_TYPE.into());
    body.insert(
        "isEnabled".into(),
        Json::Bool(strategy != StatusStrategy::Disablement),
    );
    let cases = block
        .cases
        .iter()
        .map(|entry| case(rule, entry, strategy, tenant))
        .collect::<Result<Vec<_>, _>>()?;
    let third_party: Vec<Json> = if method == "third_party" {
        cases
            .iter()
            .zip(&block.cases)
            .map(|(compiled, case)| third_party_case(compiled, case))
            .collect()
    } else {
        Vec::new()
    };
    if method == "third_party" {
        // Datadog derives `queries` and `cases` from `thirdPartyCases`, and
        // an update that sends them is refused ("Cannot define both
        // thirdPartyCases and queries or cases").
        body.insert("thirdPartyCases".into(), Json::Array(third_party));
    } else {
        let mut queries = Vec::with_capacity(block.queries.len());
        for (index, entry) in block.queries.iter().enumerate() {
            let ids = entry
                .rules
                .iter()
                .flatten()
                .map(|uuid| reference_id(cx, rule, uuid, references))
                .collect::<Result<Vec<_>, _>>()?;
            queries.push(query(index, entry, method, &ids));
        }
        body.insert("queries".into(), Json::Array(queries));
        body.insert("cases".into(), Json::Array(cases));
    }
    let mut options = options(&block)?;
    if method == "third_party"
        && let Json::Object(fields) = &mut options
    {
        fields.insert(
            "thirdPartyRuleOptions".into(),
            third_party_options(rule, &block, strategy, tenant)?,
        );
    }
    body.insert("options".into(), options);
    if let Some(schedule) = &block.schedule {
        let mut out = Object::new();
        out.insert("rrule".into(), schedule.rrule.as_str().into());
        out.insert("timezone".into(), schedule.timezone.as_str().into());
        if let Some(start) = set(schedule.start.as_ref()) {
            out.insert("start".into(), start.into());
        }
        body.insert("schedulingOptions".into(), Json::Object(out));
    }
    if let Some(fields) = block
        .calculated_fields
        .as_ref()
        .filter(|fields| !fields.is_empty())
    {
        body.insert(
            "calculatedFields".into(),
            Json::Array(
                fields
                    .iter()
                    .map(|field| {
                        let mut out = Object::new();
                        out.insert("name".into(), field.name.as_str().into());
                        out.insert("expression".into(), field.expression.as_str().into());
                        Json::Object(out)
                    })
                    .collect(),
            ),
        );
    }
    let signal = block.signal.as_ref();
    let group_signals = signal
        .and_then(|signal| signal.group_by.as_deref())
        .unwrap_or_default();
    if !group_signals.is_empty() {
        body.insert("groupSignalsBy".into(), strings(group_signals));
    }
    body.insert(
        "hasExtendedTitle".into(),
        Json::Bool(signal.is_some_and(|signal| signal.group_in_notification_title == Some(true))),
    );
    let message = set(block.message.as_ref()).map_or_else(
        || derive_message(rule, &block),
        |message| message.trim_end().to_owned(),
    );
    body.insert("message".into(), message.into());
    body.insert(
        "tags".into(),
        tags(cx, rule, &block, strategy, tenant)?.into(),
    );
    exclude(cx, rule, strategy, tenant, &mut body)?;
    Ok(Json::Object(body))
}

/// The block's exclusions, in every query of `body`: `queries`, or a
/// third-party rule's `rootQueries`. A rule to delete is not sent, so no
/// entry holds it back.
fn exclude(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
    body: &mut Object,
) -> Result<(), CompileError> {
    if strategy == StatusStrategy::Deletion {
        return Ok(());
    }
    let tenant = tenant.map(deploy::tenant_name).unwrap_or_default();
    let compiled = |query: &mut Json| -> Result<(), CompileError> {
        let Json::Object(fields) = query else {
            return Ok(());
        };
        let Some(Json::Str(text)) = fields.get_mut("query") else {
            return Ok(());
        };
        *text = crate::exclusions::compile_block(cx, rule, text, PlatformId::Datadog, tenant)
            .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))?;
        Ok(())
    };
    if let Some(Json::Array(queries)) = body.get_mut("queries") {
        queries.iter_mut().try_for_each(compiled)?;
    }
    if let Some(Json::Object(options)) = body.get_mut("options")
        && let Some(Json::Object(third_party)) = options.get_mut("thirdPartyRuleOptions")
        && let Some(Json::Array(queries)) = third_party.get_mut("rootQueries")
    {
        queries.iter_mut().try_for_each(compiled)?;
    }
    Ok(())
}

/// What `rule` deploys under `strategy` on `tenant`.
pub fn compile_rule(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<DatadogRule, CompileError> {
    compile_rule_with(cx, rule, strategy, tenant, References::Placeholders)
}

/// [`compile_rule`], with the ids of the rules `from: signals` queries name
/// read as `references` says.
pub fn compile_rule_with(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
    references: References<'_>,
) -> Result<DatadogRule, CompileError> {
    let body = compile_body_with(cx, rule, strategy, tenant, references)?;
    let name = body
        .get("name")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned();
    Ok(DatadogRule {
        uuid: rule.uuid.clone(),
        name,
        body,
    })
}

/// The body `rule` deploys on `tenant` (none for a dry run), under its
/// block's status.
pub fn compile_deployment(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: Option<&Tenant>,
) -> Result<DatadogRule, CompileError> {
    compile_deployment_with(cx, rule, tenant, References::Placeholders)
}

/// [`compile_deployment`], with the ids of the rules `from: signals` queries
/// name read as `references` says.
pub fn compile_deployment_with(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: Option<&Tenant>,
    references: References<'_>,
) -> Result<DatadogRule, CompileError> {
    let strategy = strategy(cx, rule)?;
    compile_rule_with(cx, rule, strategy, tenant, references)
}

fn request(method: &str, path: String, body: Json) -> Json {
    let mut out = Object::new();
    out.insert("method".into(), method.into());
    out.insert("path".into(), path.into());
    out.insert("body".into(), body);
    Json::Object(out)
}

/// The create call: `POST /security_monitoring/rules` with the body.
pub fn create_request(compiled: &DatadogRule) -> Json {
    request("POST", RULES_PATH.to_owned(), compiled.body.clone())
}

/// The validation call every create and update starts with.
pub fn validation_request(compiled: &DatadogRule) -> Json {
    request("POST", VALIDATION_PATH.to_owned(), compiled.body.clone())
}

/// The update body: the compiled body without `type`, which Datadog's update
/// payload does not take, and with the `version` the `GET` returned (RFC
/// §8.2). The connector also writes in the defaults Datadog holds for what
/// the body leaves out (`opentide_connectors::datadog::update_body`).
pub fn update_body(compiled: &DatadogRule, version: Json) -> Json {
    let mut body = match &compiled.body {
        Json::Object(fields) => fields.clone(),
        _ => Object::new(),
    };
    body.shift_remove("type");
    body.insert("version".into(), version);
    Json::Object(body)
}

/// The update call: `PUT /security_monitoring/rules/{id}`, with the
/// `version` the `GET` returned.
pub fn update_request(compiled: &DatadogRule, rule_id: &str, version: Json) -> Json {
    request(
        "PUT",
        format!("{RULES_PATH}/{rule_id}"),
        update_body(compiled, version),
    )
}

/// The disable call (RFC §8.2): `PUT /security_monitoring/rules/{id}` with
/// `isEnabled: false` and the `version` the `GET` returned, and nothing else.
pub fn disable_request(rule_id: &str, version: Json) -> Json {
    let mut body = Object::new();
    body.insert("isEnabled".into(), Json::Bool(false));
    body.insert("version".into(), version);
    request("PUT", format!("{RULES_PATH}/{rule_id}"), Json::Object(body))
}

/// `at` as `YYYY-MM-DDThh:mm:ssZ`, in UTC.
pub fn utc(at: jiff::Timestamp) -> String {
    at.strftime("%Y-%m-%dT%H:%M:%SZ").to_string()
}

/// A `POST /logs/events/search` body (RFC §8.2): the query, the window,
/// the indexes and storage tier when given, and a page's size; `cursor`
/// continues a search.
pub fn search_body(
    query: &str,
    start: jiff::Timestamp,
    end: jiff::Timestamp,
    limit: usize,
    indexes: &[String],
    cursor: Option<&str>,
) -> Json {
    let mut filter = Object::new();
    filter.insert("query".into(), query.trim().into());
    filter.insert("from".into(), utc(start).into());
    filter.insert("to".into(), utc(end).into());
    if !indexes.is_empty() {
        filter.insert("indexes".into(), indexes.to_vec().into());
    }
    let mut page = Object::new();
    page.insert(
        "limit".into(),
        Json::Int(i64::try_from(limit.min(PAGE_LIMIT)).unwrap_or(1)),
    );
    if let Some(cursor) = cursor {
        page.insert("cursor".into(), cursor.into());
    }
    let mut body = Object::new();
    body.insert("filter".into(), Json::Object(filter));
    body.insert("page".into(), Json::Object(page));
    body.insert("sort".into(), "-timestamp".into());
    Json::Object(body)
}

/// The `--live` check of a search (profile `search`): one event over the
/// minute before `now`.
pub fn live_search_request(query: &str, now: jiff::Timestamp) -> Json {
    let start = now
        .checked_sub(jiff::SignedDuration::from_mins(LIVE_WINDOW_MINUTES))
        .unwrap_or(now);
    request(
        "POST",
        LOGS_SEARCH_PATH.to_owned(),
        search_body(query, start, now, 1, &[], None),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slugs() {
        assert_eq!(slug("Credential Access"), "credential-access");
        assert_eq!(slug("Brute Force"), "brute-force");
        assert_eq!(
            slug("Exploitation for Privilege Escalation"),
            "exploitation-for-privilege-escalation"
        );
        assert_eq!(
            slug("OS Credential Dumping: LSASS"),
            "os-credential-dumping-lsass"
        );
    }

    #[test]
    fn sources_are_the_plain_source_terms() {
        assert_eq!(
            plain_sources(["source:okta @evt.outcome:FAILURE", "source:okta x"]),
            vec!["okta"]
        );
        assert_eq!(
            plain_sources(["(source:cloudtrail OR source:Okta) -source:gcp"]),
            vec!["cloudtrail", "okta"]
        );
        assert_eq!(
            plain_sources(["source:web* @x:source:y", "source:(a OR b)"]),
            Vec::<String>::new()
        );
        assert_eq!(
            plain_sources(["NOT source:gcp source:aws", "(NOT source:x)"]),
            vec!["aws"]
        );
        // #1946: the term checks before and after `source:` never slice
        // inside a character.
        assert_eq!(
            plain_sources(["é source:okta 😀source:x source:É😀 -source:ü"]),
            vec!["okta", "é😀"]
        );
    }

    #[test]
    fn templates_in_rule_text_are_escaped() {
        assert_eq!(escape_template("see {{x}}"), "see { {x} }");
    }

    /// #2597: a run of three or more braces holds no `{{` or `}}` once
    /// escaped, where one replace left `{{{` as `{ {{`; a run of two or
    /// fewer is escaped as before.
    #[test]
    fn brace_runs_hold_no_template() {
        assert_eq!(escape_template("{{{"), "{ { {");
        assert_eq!(escape_template("{{{x}}}"), "{ { {x} } }");
        assert_eq!(escape_template("}}}}"), "} } } }");
        assert_eq!(escape_template("{{}}"), "{ {} }");
        assert_eq!(escape_template("{x}{y} é😀"), "{x}{y} é😀");
        let braces = ['{', '}', 'x', ' '];
        // Every text of up to six of these characters.
        for length in 0..=6_u32 {
            for mut code in 0..4_usize.pow(length) {
                let mut text = String::new();
                for _ in 0..length {
                    text.push(braces[code % 4]);
                    code /= 4;
                }
                let escaped = escape_template(&text);
                assert!(
                    !escaped.contains("{{") && !escaped.contains("}}"),
                    "{text:?} gave {escaped:?}"
                );
                assert_eq!(escaped.replace(' ', ""), text.replace(' ', ""));
                let old = text.replace("{{", "{ {").replace("}}", "} }");
                if !text.contains("{{{") && !text.contains("}}}") {
                    assert_eq!(escaped, old, "{text:?}");
                }
            }
        }
    }

    #[test]
    fn a_sub_technique_is_its_parent() {
        assert_eq!(parent_technique("T1110.001"), "T1110");
        assert_eq!(parent_technique("T1078"), "T1078");
    }
}
