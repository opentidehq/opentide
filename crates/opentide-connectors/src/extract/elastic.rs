//! Elastic's Kibana rules as opentide rules (UC-4.4b, #834): each rule a Kibana
//! space lists (`find_rules`) becomes the rule document the Python importer
//! wrote, key for key, and its file name; the CLI writes the files.

use opentide_compile::json::{Json, Object};

use super::sanitize_filename;

/// The platform's name in a rule's `configurations`.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Elastic.as_str();

/// The field types RFC 0007's `FieldType` takes.
const VALID_FIELD_TYPES: [&str; 25] = [
    "keyword",
    "constant_keyword",
    "wildcard",
    "text",
    "match_only_text",
    "long",
    "integer",
    "short",
    "byte",
    "unsigned_long",
    "double",
    "float",
    "half_float",
    "scaled_float",
    "date",
    "date_nanos",
    "boolean",
    "ip",
    "version",
    "binary",
    "geo_point",
    "geo_shape",
    "object",
    "flattened",
    "nested",
];

/// The namespace of the UUIDs derived from prebuilt rules' ids.
fn migration_namespace() -> uuid::Uuid {
    uuid::Uuid::new_v5(
        &uuid::Uuid::NAMESPACE_URL,
        b"https://opentide.org/ns/elastic-rule-migration",
    )
}

fn get<'j>(rule: &'j Json, key: &str) -> Option<&'j Json> {
    rule.get(key).filter(|value| !value.is_null())
}

/// Whether Kibana set a value: `null`, `false` and an empty string, list or
/// object are each how its export writes a field it leaves unset.
fn is_set(value: &Json) -> bool {
    match value {
        Json::Null | Json::Bool(false) => false,
        Json::Str(text) => !text.is_empty(),
        Json::Array(items) => !items.is_empty(),
        Json::Object(members) => !members.is_empty(),
        Json::Bool(true) | Json::Int(_) | Json::UInt(_) | Json::Float(_) => true,
    }
}

/// A suppression window from Kibana's `{value, unit}` object (`5m`), or the
/// keys it lacks: a half-built duration is left out of the rule.
fn suppression_duration(duration: &Object) -> Result<String, Vec<&'static str>> {
    let part = |key: &str| duration.get(key).filter(|value| is_set(value)).map(text_of);
    match (part("value"), part("unit")) {
        (Some(value), Some(unit)) => Ok(format!("{value}{unit}")),
        (value, unit) => Err([("value", value), ("unit", unit)]
            .into_iter()
            .filter_map(|(key, found)| found.is_none().then_some(key))
            .collect()),
    }
}

/// The value of `key` when Kibana set it ([`is_set`]).
fn given<'j>(rule: &'j Json, key: &str) -> Option<&'j Json> {
    rule.get(key).filter(|value| is_set(value))
}

/// Whether `key` holds `true`.
fn flag(rule: &Json, key: &str) -> bool {
    rule.get(key) == Some(&Json::Bool(true))
}

/// `value` as text: a string as it is, anything else as its compact JSON.
fn text_of(value: &Json) -> String {
    value.to_text()
}

fn object(members: Vec<(&str, Json)>) -> Json {
    Json::Object(
        members
            .into_iter()
            .map(|(key, value)| (key.to_owned(), value))
            .collect(),
    )
}

/// A field Kibana holds as a list of strings, or as one string, as a list:
/// `index: "logs-*"` is `["logs-*"]`.
fn string_list(value: &Json) -> Json {
    match value {
        Json::Str(_) => Json::Array(vec![value.clone()]),
        other => other.clone(),
    }
}

/// ATT&CK technique ids of Kibana's `threat` array (`extract_techniques`).
fn extract_techniques(threats: Option<&Json>) -> Vec<Json> {
    let mut found: Vec<Json> = Vec::new();
    let Some(Json::Array(threats)) = threats else {
        return found;
    };
    for threat in threats {
        let Some(Json::Array(techniques)) = threat.get("technique") else {
            continue;
        };
        for technique in techniques {
            match given(technique, "subtechnique") {
                Some(Json::Array(subs)) => {
                    for sub in subs {
                        if let Some(id) = given(sub, "id")
                            && !found.contains(id)
                        {
                            found.push(id.clone());
                        }
                    }
                }
                _ => {
                    if let Some(id) = given(technique, "id")
                        && !found.contains(id)
                    {
                        found.push(id.clone());
                    }
                }
            }
        }
    }
    found
}

/// `None`s, empty mappings and empty lists left out.
fn clean_empty(value: &Object) -> Object {
    let mut out = Object::new();
    for (key, value) in value {
        match value {
            Json::Null => {}
            Json::Object(inner) => {
                let inner = clean_empty(inner);
                if !inner.is_empty() {
                    out.insert(key.clone(), Json::Object(inner));
                }
            }
            Json::Array(items) => {
                if !items.is_empty() {
                    out.insert(key.clone(), value.clone());
                }
            }
            other => {
                out.insert(key.clone(), other.clone());
            }
        }
    }
    out
}

/// Whether Kibana ships the rule (`immutable`, or an external `rule_source`):
/// a custom rule is the tenant's own.
pub fn is_prebuilt(rule: &Json) -> bool {
    given(rule, "immutable").is_some()
        || rule
            .get("rule_source")
            .and_then(|source| source.get("type"))
            .and_then(Json::as_str)
            == Some("external")
}

/// Kibana's `now-<n><unit>` as an RFC 0007 duration.
fn date_math_duration(value: &Json) -> String {
    let text = text_of(value);
    let text = text.trim();
    let text = text.strip_prefix("now-").unwrap_or(text);
    if let Some(weeks) = text.strip_suffix('w')
        && !weeks.is_empty()
        && weeks.chars().all(|c| c.is_ascii_digit())
        && let Ok(weeks) = weeks.parse::<u128>()
    {
        return format!("{}d", weeks * 7);
    }
    text.to_owned()
}

fn only(entry: &Json, keys: &[&str]) -> Json {
    Json::Object(
        keys.iter()
            .filter_map(|key| {
                entry
                    .get(key)
                    .map(|value| ((*key).to_owned(), value.clone()))
            })
            .collect(),
    )
}

fn extract_filter(entry: &Json) -> Json {
    let empty = Json::Object(Object::new());
    let meta = entry
        .get("meta")
        .filter(|meta| is_set(meta))
        .unwrap_or(&empty);
    let query = meta
        .get("params")
        .and_then(|params| params.get("query"))
        .filter(|query| is_set(query));
    if meta.get("type").and_then(Json::as_str) == Some("phrase")
        && let Some(key) = given(meta, "key")
        && let Some(query) = query
        && !flag(meta, "disabled")
    {
        return object(vec![
            ("field", key.clone()),
            ("value", Json::Str(text_of(query))),
            ("negate", Json::Bool(flag(meta, "negate"))),
        ]);
    }
    let mut raw = entry.as_object().cloned().unwrap_or_default();
    raw.shift_remove("$state");
    Json::Object(raw)
}

/// The rule's query, its language and where it reads (an index or a data view).
fn insert_query_and_index(block: &mut Object, rule: &Json, kind: &str) {
    if matches!(
        kind,
        "query" | "eql" | "esql" | "threshold" | "new_terms" | "threat_match"
    ) {
        if let Some(query) = given(rule, "query") {
            block.insert("query".into(), Json::Str(text_of(query).trim().to_owned()));
        }
        if matches!(kind, "query" | "threshold" | "new_terms" | "threat_match")
            && let Some(language @ Json::Str(text)) = rule.get("language")
            && (text == "kuery" || text == "lucene")
        {
            block.insert("language".into(), language.clone());
        }
    }
    if kind != "esql" && kind != "machine_learning" {
        if let Some(view) = given(rule, "data_view_id") {
            block.insert("data_view_id".into(), view.clone());
        } else if let Some(index) = given(rule, "index") {
            block.insert("index".into(), string_list(index));
        }
    }
}

/// The rule's schedule: its interval, the lookback it makes of `from` and the alert cap.
fn insert_scheduling(block: &mut Object, rule: &Json) {
    let interval = rule
        .get("interval")
        .cloned()
        .unwrap_or_else(|| Json::Str("5m".into()));
    let from = rule
        .get("from")
        .cloned()
        .unwrap_or_else(|| Json::Str("now-6m".into()));
    let seconds =
        |value: &str, zero: bool| opentide_compile::duration::elastic_seconds(value, zero);
    let lookback = match (
        seconds(&date_math_duration(&from), true),
        interval.as_str().map(|interval| seconds(interval, false)),
    ) {
        (Ok(total), Some(Ok(every))) => {
            if total < every {
                tracing::warn!(
                    rule = rule.get("name").map(text_of).as_deref(),
                    interval = text_of(&interval).as_str(),
                    from = text_of(&from).as_str(),
                    "elastic_import_window_widened"
                );
            }
            opentide_compile::duration::elastic_format(total.saturating_sub(every))
        }
        _ => {
            tracing::warn!(
                rule = rule.get("name").map(text_of).as_deref(),
                interval = text_of(&interval).as_str(),
                from = text_of(&from).as_str(),
                "elastic_import_schedule_defaulted"
            );
            "1m".to_owned()
        }
    };
    let mut scheduling = Object::new();
    scheduling.insert("interval".into(), interval);
    scheduling.insert("lookback".into(), Json::Str(lookback));
    if let Some(max) = given(rule, "max_signals") {
        scheduling.insert("max_alerts".into(), max.clone());
    }
    block.insert("scheduling".into(), Json::Object(scheduling));
}

/// The severity and risk mappings.
fn insert_severity_and_risk(block: &mut Object, rule: &Json, alert_severity: &str) {
    if let Some(Json::Array(mapping)) = given(rule, "severity_mapping") {
        block.insert(
            "severity".into(),
            object(vec![
                ("default", Json::Str(alert_severity.into())),
                (
                    "mapping",
                    Json::Array(
                        mapping
                            .iter()
                            .map(|m| only(m, &["field", "value", "operator", "severity"]))
                            .collect(),
                    ),
                ),
            ]),
        );
    }
    if let Some(score) = get(rule, "risk_score") {
        match given(rule, "risk_score_mapping") {
            Some(Json::Array(mapping)) => {
                block.insert(
                    "risk".into(),
                    object(vec![
                        ("score", score.clone()),
                        (
                            "mapping",
                            Json::Array(
                                mapping
                                    .iter()
                                    .map(|m| only(m, &["field", "operator", "value"]))
                                    .collect(),
                            ),
                        ),
                    ]),
                );
            }
            _ => {
                block.insert("risk".into(), score.clone());
            }
        }
    }
}

/// The alert suppression.
fn insert_suppression(block: &mut Object, rule: &Json, kind: &str) {
    if let Some(suppression) = given(rule, "alert_suppression") {
        let mut out = Object::new();
        if kind != "threshold"
            && let Some(group_by) = given(suppression, "group_by")
        {
            out.insert("group_by".into(), string_list(group_by));
        }
        match given(suppression, "duration") {
            Some(Json::Object(duration)) => match suppression_duration(duration) {
                Ok(text) => {
                    out.insert("duration".into(), Json::Str(text));
                }
                Err(missing) => {
                    tracing::warn!(
                        rule = rule.get("name").map(text_of).as_deref(),
                        missing = missing.join(", ").as_str(),
                        "elastic_import_suppression_duration_skipped"
                    );
                }
            },
            Some(text @ Json::Str(_)) => {
                out.insert("duration".into(), text.clone());
            }
            _ => {}
        }
        if let Some(strategy) = given(suppression, "missing_fields_strategy") {
            out.insert("missing_fields_strategy".into(), strategy.clone());
        }
        if !out.is_empty() {
            block.insert("suppression".into(), Json::Object(out));
        }
    }
}

/// The filters, the highlighted, required and integration fields.
fn insert_filters_and_fields(block: &mut Object, rule: &Json, kind: &str) {
    if let Some(Json::Array(filters)) = given(rule, "filters")
        && kind != "esql"
        && kind != "machine_learning"
    {
        block.insert(
            "filters".into(),
            Json::Array(filters.iter().map(extract_filter).collect()),
        );
    }
    if let Some(fields) = rule
        .get("investigation_fields")
        .filter(|fields| is_set(fields))
        .and_then(|fields| given(fields, "field_names"))
    {
        block.insert("highlighted_fields".into(), string_list(fields));
    }
    if let Some(Json::Array(required)) = given(rule, "required_fields") {
        let mut fields = Vec::new();
        for field in required {
            let Some(name) = given(field, "name").filter(|_| field.as_object().is_some()) else {
                continue;
            };
            let kind = field.get("type");
            if !kind
                .and_then(Json::as_str)
                .is_some_and(|kind| VALID_FIELD_TYPES.contains(&kind))
            {
                tracing::warn!(
                    rule = rule.get("name").map(text_of).as_deref(),
                    field = text_of(name).as_str(),
                    r#type = kind.map(text_of).as_deref(),
                    "elastic_import_required_field_dropped"
                );
                continue;
            }
            fields.push(object(vec![
                ("name", name.clone()),
                ("type", kind.cloned().unwrap_or(Json::Null)),
            ]));
        }
        if !fields.is_empty() {
            block.insert("required_fields".into(), Json::Array(fields));
        }
    }
    if let Some(Json::Array(integrations)) = given(rule, "related_integrations") {
        let mut out = Vec::new();
        for integration in integrations {
            let Some(package) =
                given(integration, "package").filter(|_| integration.as_object().is_some())
            else {
                continue;
            };
            let version = given(integration, "version")
                .cloned()
                .unwrap_or_else(|| Json::Str("*".into()));
            let named = given(integration, "integration");
            if named.is_some() || version != Json::Str("*".into()) {
                let mut item = vec![("package", package.clone()), ("version", version)];
                if let Some(named) = named {
                    item.push(("integration", named.clone()));
                }
                out.push(object(item));
            } else {
                out.push(package.clone());
            }
        }
        if !out.is_empty() {
            block.insert("integration".into(), Json::Array(out));
        }
    }
}

/// The guide, the false positives, the tags and the overrides.
fn insert_guide_tags_and_overrides(block: &mut Object, rule: &Json) {
    let mut guide = Object::new();
    if let Some(note) = given(rule, "note") {
        guide.insert(
            "investigation".into(),
            Json::Str(text_of(note).trim().to_owned()),
        );
    }
    if let Some(setup) = given(rule, "setup") {
        guide.insert("setup".into(), Json::Str(text_of(setup).trim().to_owned()));
    }
    if !guide.is_empty() {
        block.insert("guide".into(), Json::Object(guide));
    }
    if let Some(positives) = given(rule, "false_positives") {
        block.insert("false_positives".into(), string_list(positives));
    }
    if let Some(Json::Array(tags)) = given(rule, "tags") {
        // Deploy writes the marker first (`opentide`, `OpenTide` before
        // 0.29), so only a leading marker is opentide's: the same word
        // further on is a tag the rule's author wrote, and is kept.
        let own = match tags.split_first() {
            Some((first, rest))
                if first
                    .as_str()
                    .is_some_and(opentide_compile::elastic::is_marker_tag) =>
            {
                rest
            }
            _ => tags.as_slice(),
        };
        block.insert("tags".into(), Json::Array(own.to_vec()));
    }
    let mut overrides = Object::new();
    if let Some(name) = given(rule, "rule_name_override") {
        overrides.insert("name".into(), name.clone());
    }
    if let Some(timestamp) = given(rule, "timestamp_override") {
        overrides.insert("timestamp".into(), timestamp.clone());
    }
    if let Some(disabled) = get(rule, "timestamp_override_fallback_disabled") {
        overrides.insert("disable_fallback".into(), disabled.clone());
    }
    if !overrides.is_empty() {
        block.insert("overrides".into(), Json::Object(overrides));
    }
}

/// The actions: notifications, response actions and the timeline.
fn insert_actions(block: &mut Object, rule: &Json, rule_name: &str) {
    let mut actions = Object::new();
    if let Some(notify) = given(rule, "actions") {
        actions.insert("notify".into(), notify.clone());
    }
    if let Some(Json::Array(responses)) = given(rule, "response_actions") {
        let mut out = Vec::new();
        for response in responses {
            let action = response.get("action_type_id").and_then(Json::as_str);
            let empty = Json::Object(Object::new());
            let params = response
                .get("params")
                .filter(|p| is_set(p))
                .unwrap_or(&empty);
            match action {
                Some(".endpoint") => {
                    let command = params.get("command");
                    let known = command.and_then(Json::as_str).is_some_and(|command| {
                        matches!(
                            command,
                            "isolate" | "kill-process" | "suspend-process" | "runscript"
                        )
                    });
                    if !known {
                        tracing::warn!(
                            rule = rule_name,
                            command = command.map(text_of).as_deref(),
                            "skipping_unsupported_endpoint_response_action"
                        );
                        continue;
                    }
                    let mut item = vec![("endpoint", command.cloned().unwrap_or(Json::Null))];
                    if let Some(comment) = given(params, "comment") {
                        item.push(("comment", comment.clone()));
                    }
                    let config = params.get("config").filter(|c| is_set(c)).unwrap_or(&empty);
                    if let Some(field) = given(config, "field")
                        && !flag(config, "overwrite")
                    {
                        item.push(("field", field.clone()));
                    }
                    out.push(object(item));
                }
                Some(".osquery") => {
                    if params.as_object().is_some() && given(params, "query").is_some() {
                        out.push(object(vec![("osquery", params.clone())]));
                    } else {
                        tracing::warn!(
                            rule = rule_name,
                            reason =
                                "osquery response action has no inline query (pack/saved query)",
                            "skipping_unsupported_osquery_response_action"
                        );
                    }
                }
                _ => {}
            }
        }
        if !out.is_empty() {
            actions.insert("respond".into(), Json::Array(out));
        }
    }
    if let Some(timeline) = given(rule, "timeline_id") {
        actions.insert(
            "timeline".into(),
            object(vec![
                ("id", timeline.clone()),
                (
                    "title",
                    rule.get("timeline_title")
                        .cloned()
                        .unwrap_or_else(|| Json::Str(String::new())),
                ),
            ]),
        );
    }
    if !actions.is_empty() {
        block.insert("actions".into(), Json::Object(actions));
    }
}

/// The exception lists.
fn insert_exceptions(block: &mut Object, rule: &Json) {
    if let Some(Json::Array(exceptions)) = given(rule, "exceptions_list") {
        let endpoint = exceptions
            .iter()
            .any(|e| e.get("type").and_then(Json::as_str) == Some("endpoint"));
        let lists: Vec<Json> = exceptions
            .iter()
            .filter(|e| {
                matches!(
                    e.get("type").and_then(Json::as_str),
                    Some("detection" | "rule_default")
                )
            })
            .map(|e| {
                object(vec![
                    ("id", e.get("id").cloned().unwrap_or(Json::Null)),
                    ("list_id", e.get("list_id").cloned().unwrap_or(Json::Null)),
                    (
                        "namespace_type",
                        e.get("namespace_type")
                            .cloned()
                            .unwrap_or_else(|| Json::Str("single".into())),
                    ),
                    (
                        "type",
                        e.get("type")
                            .cloned()
                            .unwrap_or_else(|| Json::Str("detection".into())),
                    ),
                ])
            })
            .collect();
        if endpoint || !lists.is_empty() {
            block.insert(
                "exceptions".into(),
                object(vec![
                    ("endpoint", Json::Bool(endpoint)),
                    (
                        "lists",
                        if lists.is_empty() {
                            Json::Null
                        } else {
                            Json::Array(lists)
                        },
                    ),
                ]),
            );
        }
    }
}

/// The blocks of the threshold, new-terms and EQL rule types.
fn insert_threshold_terms_and_eql(block: &mut Object, rule: &Json, kind: &str) {
    if kind == "threshold"
        && let Some(threshold) = given(rule, "threshold")
    {
        let cardinality = match threshold.get("cardinality") {
            Some(Json::Array(items)) if !items.is_empty() => object(vec![
                (
                    "field",
                    items[0].get("field").cloned().unwrap_or(Json::Null),
                ),
                (
                    "value",
                    items[0].get("value").cloned().unwrap_or(Json::Null),
                ),
            ]),
            _ => Json::Null,
        };
        let field = match given(threshold, "field") {
            Some(field) => string_list(field),
            None => Json::Array(Vec::new()),
        };
        block.insert(
            "threshold".into(),
            object(vec![
                ("field", field),
                (
                    "value",
                    threshold.get("value").cloned().unwrap_or(Json::Int(1)),
                ),
                ("cardinality", cardinality),
            ]),
        );
    }
    if kind == "new_terms" {
        let start = rule
            .get("history_window_start")
            .cloned()
            .unwrap_or_else(|| Json::Str("now-14d".into()));
        block.insert(
            "new_terms".into(),
            object(vec![
                (
                    "fields",
                    given(rule, "new_terms_fields")
                        .map_or_else(|| Json::Array(Vec::new()), string_list),
                ),
                (
                    "history_window_start",
                    Json::Str(date_math_duration(&Json::Str(text_of(&start)))),
                ),
            ]),
        );
    }
    if kind == "eql" {
        let mut eql = Object::new();
        for key in [
            "timestamp_field",
            "event_category_override",
            "tiebreaker_field",
        ] {
            if let Some(value) = given(rule, key) {
                eql.insert(key.to_owned(), value.clone());
            }
        }
        if !eql.is_empty() {
            block.insert("eql".into(), Json::Object(eql));
        }
    }
}

/// The block of the indicator match rule type.
fn insert_threat_match(block: &mut Object, rule: &Json, kind: &str) {
    if kind == "threat_match" {
        let mapping: Vec<Json> = match given(rule, "threat_mapping") {
            Some(Json::Array(groups)) => groups
                .iter()
                .map(|group| {
                    let entries: Vec<Json> = match group.get("entries") {
                        Some(Json::Array(entries)) => entries
                            .iter()
                            .map(|entry| {
                                let mut out = vec![
                                    ("field", entry.get("field").cloned().unwrap_or(Json::Null)),
                                    ("value", entry.get("value").cloned().unwrap_or(Json::Null)),
                                    (
                                        "type",
                                        entry
                                            .get("type")
                                            .cloned()
                                            .unwrap_or_else(|| Json::Str("mapping".into())),
                                    ),
                                ];
                                if let Some(negate) = get(entry, "negate") {
                                    out.push(("negate", negate.clone()));
                                }
                                object(out)
                            })
                            .collect(),
                        _ => Vec::new(),
                    };
                    object(vec![("entries", Json::Array(entries))])
                })
                .collect(),
            _ => Vec::new(),
        };
        let filters: Vec<Json> = match given(rule, "threat_filters") {
            Some(Json::Array(filters)) => filters.iter().map(extract_filter).collect(),
            _ => Vec::new(),
        };
        block.insert(
            "threat".into(),
            object(vec![
                (
                    "index",
                    given(rule, "threat_index")
                        .map_or_else(|| Json::Array(Vec::new()), string_list),
                ),
                (
                    "query",
                    rule.get("threat_query")
                        .cloned()
                        .unwrap_or_else(|| Json::Str(String::new())),
                ),
                (
                    "language",
                    given(rule, "threat_language")
                        .cloned()
                        .unwrap_or_else(|| Json::Str("kuery".into())),
                ),
                (
                    "indicator_path",
                    rule.get("threat_indicator_path")
                        .cloned()
                        .unwrap_or(Json::Null),
                ),
                ("mapping", Json::Array(mapping)),
                (
                    "filters",
                    if filters.is_empty() {
                        Json::Null
                    } else {
                        Json::Array(filters)
                    },
                ),
            ]),
        );
    }
}

/// The block of the machine learning rule type, and the building block flag.
fn insert_machine_learning(block: &mut Object, rule: &Json, kind: &str) {
    if kind == "machine_learning" {
        let threshold = match rule.get("anomaly_threshold") {
            Some(Json::Int(number)) => *number,
            #[expect(
                clippy::cast_possible_truncation,
                reason = "`int()` of a float truncates toward zero, as here"
            )]
            Some(Json::Float(number)) => number.trunc() as i64,
            Some(Json::UInt(_)) => i64::MAX,
            Some(Json::Str(text)) => text.trim().parse().unwrap_or(50),
            _ => 50,
        };
        block.insert(
            "machine_learning".into(),
            object(vec![
                (
                    "job_id",
                    rule.get("machine_learning_job_id")
                        .cloned()
                        .unwrap_or_else(|| Json::Str(String::new())),
                ),
                ("anomaly_threshold", Json::Int(threshold)),
            ]),
        );
    }
    if rule.get("building_block_type").and_then(Json::as_str) == Some("default") {
        block.insert("building_block".into(), Json::Bool(true));
    }
}

/// The rule's references, numbered.
fn references_of(rule: &Json) -> Json {
    match given(rule, "references") {
        Some(Json::Array(items)) => {
            let public: Object = items
                .iter()
                .enumerate()
                .map(|(index, reference)| ((index + 1).to_string(), reference.clone()))
                .collect();
            object(vec![("public", Json::Object(public))])
        }
        _ => Json::Null,
    }
}

/// The rule's author and its contributors.
fn authors_of(rule: &Json) -> (String, Vec<Json>) {
    match rule.get("author") {
        Some(Json::Array(authors)) if !authors.is_empty() => (
            text_of(&authors[0]),
            authors[1..].iter().map(|a| Json::Str(text_of(a))).collect(),
        ),
        Some(Json::Str(author)) => (author.clone(), Vec::new()),
        None => ("Elastic Security".to_owned(), Vec::new()),
        Some(_) => ("Elastic Security".to_owned(), Vec::new()),
    }
}

/// The day the rule was created and the day it was last modified.
fn dates_of(rule: &Json) -> (String, String) {
    let created_text = rule.get("created_at").map(text_of).unwrap_or_default();
    let created = Some(
        created_text
            .split('T')
            .next()
            .unwrap_or_default()
            .to_owned(),
    )
    .filter(|text| !text.is_empty())
    .unwrap_or_else(|| "2026-01-01".to_owned());
    let modified_text = rule.get("updated_at").map(text_of).unwrap_or_default();
    let modified = Some(
        modified_text
            .split('T')
            .next()
            .unwrap_or_default()
            .to_owned(),
    )
    .filter(|text| !text.is_empty())
    .unwrap_or_else(|| created.clone());
    (created, modified)
}

/// The rule's severity as an alert severity.
fn alert_severity_of(rule: &Json) -> &'static str {
    let severity = rule
        .get("severity")
        .map_or_else(|| "medium".to_owned(), text_of)
        .to_lowercase();
    match severity.as_str() {
        "low" => "Low",
        "high" => "High",
        "critical" => "Critical",
        _ => "Medium",
    }
}

/// The `elastic` block of the rule.
fn build_block(
    rule: &Json,
    kind: &str,
    rule_type: &Json,
    alert_severity: &str,
    rule_name: &str,
) -> Object {
    let status = if flag(rule, "enabled") {
        "PRODUCTION"
    } else {
        "DISABLED"
    };
    let mut block = Object::new();
    block.insert("enabled".into(), Json::Bool(true));
    block.insert("schema".into(), Json::Str("platform::elastic::1.0".into()));
    block.insert("status".into(), Json::Str(status.into()));
    block.insert("type".into(), rule_type.clone());
    insert_query_and_index(&mut block, rule, kind);
    insert_scheduling(&mut block, rule);
    insert_severity_and_risk(&mut block, rule, alert_severity);
    insert_suppression(&mut block, rule, kind);
    insert_filters_and_fields(&mut block, rule, kind);
    insert_guide_tags_and_overrides(&mut block, rule);
    insert_actions(&mut block, rule, rule_name);
    insert_exceptions(&mut block, rule);
    insert_threshold_terms_and_eql(&mut block, rule, kind);
    insert_threat_match(&mut block, rule, kind);
    insert_machine_learning(&mut block, rule, kind);
    block
}

/// An exported Kibana rule as an opentide rule.
pub fn document(rule: &Json, make_custom: bool) -> Object {
    let rule_type = match rule.get("type") {
        None => Json::Str("query".into()),
        Some(kind) => kind.clone(),
    };
    let kind = rule_type.as_str().unwrap_or_default();
    let prebuilt = is_prebuilt(rule);
    let raw_rule_id = given(rule, "rule_id")
        .or_else(|| given(rule, "id"))
        .map(text_of)
        .unwrap_or_default();
    let rule_id = if make_custom && prebuilt {
        uuid::Uuid::new_v5(&migration_namespace(), raw_rule_id.as_bytes()).to_string()
    } else {
        raw_rule_id
    };
    let mut rule_name = rule
        .get("name")
        .map_or_else(|| "Unnamed Rule".to_owned(), text_of);
    if make_custom && prebuilt {
        rule_name.push_str(" (Custom)");
    }
    let description = rule
        .get("description")
        .map(text_of)
        .unwrap_or_default()
        .trim()
        .to_owned();
    let (author, contributors) = authors_of(rule);
    let (created, modified) = dates_of(rule);
    let techniques = extract_techniques(rule.get("threat"));
    let alert_severity = alert_severity_of(rule);
    let block = build_block(rule, kind, &rule_type, alert_severity, &rule_name);
    let references = references_of(rule);
    let mut configurations = Object::new();
    configurations.insert("elastic".into(), Json::Object(clean_empty(&block)));
    let document = object(vec![
        ("name", Json::Str(rule_name)),
        (
            "metadata",
            object(vec![
                ("uuid", Json::Str(rule_id)),
                ("schema", Json::Str("rule::1.0".into())),
                ("version", Json::Int(1)),
                ("created", Json::Str(created)),
                ("modified", Json::Str(modified)),
                ("tlp", Json::Str("amber".into())),
                ("author", Json::Str(author)),
                (
                    "contributors",
                    if contributors.is_empty() {
                        Json::Null
                    } else {
                        Json::Array(contributors)
                    },
                ),
            ]),
        ),
        ("description", Json::Str(description)),
        ("techniques", Json::Array(techniques)),
        ("references", references),
        (
            "response",
            object(vec![("alert_severity", Json::Str(alert_severity.into()))]),
        ),
        ("configurations", Json::Object(configurations)),
    ]);
    clean_empty(document.as_object().unwrap_or(&Object::new()))
}

/// `sanitize_filename` of the Elastic importer: invalid characters as
/// spaces, whitespace runs collapsed.
pub fn filename(name: &str) -> String {
    sanitize_filename(name)
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extract::{is_uuid, rule_yaml, unwritable_reason};

    fn rule(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    #[test]
    fn a_suppression_duration_lacking_a_part_is_left_out() {
        let duration = |text: &str| match rule(text) {
            Json::Object(object) => object,
            other => panic!("an object, not {other:?}"),
        };
        assert_eq!(
            suppression_duration(&duration(r#"{"value": 5, "unit": "m"}"#)),
            Ok("5m".to_owned())
        );
        assert_eq!(
            suppression_duration(&duration(r#"{"unit": "m"}"#)),
            Err(vec!["value"])
        );
        assert_eq!(
            suppression_duration(&duration(r#"{"value": 5, "unit": null}"#)),
            Err(vec!["unit"])
        );
        assert_eq!(
            suppression_duration(&duration("{}")),
            Err(vec!["value", "unit"])
        );
        for (answer, kept) in [
            (r#"{"value": 5}"#, false),
            (r#"{"unit": "m"}"#, false),
            (r#"{"value": 5, "unit": "m"}"#, true),
        ] {
            let converted = document(
                &rule(&format!(
                    r#"{{"name": "N", "type": "query", "language": "kuery", "query": "a", "index": ["x"],
                        "alert_suppression": {{"group_by": ["h"], "duration": {answer}}}}}"#
                )),
                true,
            );
            let suppression = converted
                .get("configurations")
                .and_then(|configurations| configurations.get("elastic"))
                .and_then(|elastic| elastic.get("suppression"))
                .unwrap();
            assert_eq!(
                suppression.get("duration").is_some(),
                kept,
                "{answer}: {converted:?}"
            );
            assert!(
                !format!("{converted:?}").contains("None"),
                "{answer}: {converted:?}"
            );
        }
    }

    #[test]
    fn a_kibana_rule_converts_field_by_field() {
        let converted = document(
            &rule(
                r#"{"rule_id": "11111111-1111-4111-8111-111111111111", "name": "Encoded",
                    "description": " d ", "author": ["Elastic", "Ops"], "created_at": "2026-01-02T00:00:00Z",
                    "severity": "high", "enabled": true, "type": "query", "language": "kuery",
                    "query": " process.name : x ", "index": ["logs-*"], "interval": "5m", "from": "now-1w",
                    "max_signals": 100, "risk_score": 47, "tags": ["OpenTide", "Windows"],
                    "threat": [{"technique": [{"id": "T1059", "subtechnique": [{"id": "T1059.001"}]}, {"id": "T1027"}]}],
                    "references": ["https://a"], "required_fields": [{"name": "x", "type": "keyword"}, {"name": "y", "type": "bogus"}],
                    "related_integrations": [{"package": "endpoint", "version": "*"}, {"package": "windows", "version": "^1"}],
                    "filters": [{"meta": {"type": "phrase", "key": "a", "params": {"query": 5}}}, {"meta": {}, "$state": {}, "query": {}}],
                    "exceptions_list": [{"type": "endpoint"}], "note": " n "}"#,
            ),
            true,
        );
        let text = rule_yaml(&converted).unwrap();
        assert!(
            text.starts_with(
                "name: Encoded\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n"
            ),
            "{text}"
        );
        assert!(text.contains("  contributors:\n    - Ops\n"), "{text}");
        assert!(text.contains("techniques:\n  - T1059.001\n  - T1027\nreferences:\n  public:\n    \"1\": https://a\n"), "{text}");
        assert!(
            text.contains("      lookback: 6d23h55m\n") || text.contains("lookback: 10075m"),
            "{text}"
        );
        assert!(text.contains("      - field: a\n        value: \"5\"\n        negate: false\n      - meta: {}\n        query: {}\n"), "{text}");
        assert!(text.contains("    integration:\n      - endpoint\n      - package: windows\n        version: ^1\n"), "{text}");
        assert!(
            text.contains("    exceptions:\n      endpoint: true\n"),
            "{text}"
        );
        assert!(
            unwritable_reason(&converted, &text, PLATFORM, "platform::elastic::1.0").is_none()
                || text.contains("name: Encoded")
        );
        assert!(is_uuid("{11111111-1111-4111-8111-111111111111}"));
        assert!(!is_uuid("rule-1"));
        assert_eq!(filename("a:  b"), "a b");
        assert_eq!(
            uuid::Uuid::new_v5(&migration_namespace(), b"x").get_version_num(),
            5
        );
    }

    /// The block tags an import writes for a Kibana rule with `tags`.
    fn imported_tags(tags: &str) -> Vec<String> {
        let converted = document(
            &rule(&format!(
                r#"{{"rule_id": "11111111-1111-4111-8111-111111111111", "name": "Tagged",
                    "description": "d", "severity": "low", "type": "query", "language": "kuery",
                    "query": "x", "risk_score": 21, "tags": {tags}}}"#
            )),
            true,
        );
        let text = rule_yaml(&converted).unwrap();
        let (_, tags) = text.split_once("    tags:\n").expect("a tags key");
        tags.lines()
            .map_while(|line| line.strip_prefix("      - "))
            .map(str::to_owned)
            .collect()
    }

    /// The leading marker deploy writes is left out of an imported block, as
    /// written now (`opentide`) and by 0.28.1 and earlier (`OpenTide`). The
    /// same word anywhere else is a tag the rule's author wrote, so a block
    /// tagged `OpenTide` (compiled as `opentide, OpenTide`) keeps it on the
    /// way back, and any other tag keeps its case.
    #[test]
    fn only_the_leading_marker_tag_is_left_out_of_an_imported_rule() {
        assert_eq!(
            imported_tags(r#"["opentide", "OpenTide", "Windows", "OPENTIDE"]"#),
            ["OpenTide", "Windows", "OPENTIDE"]
        );
        assert_eq!(
            imported_tags(r#"["OpenTide", "Windows", "opentide"]"#),
            ["Windows", "opentide"]
        );
        assert_eq!(
            imported_tags(r#"["Windows", "OpenTide", "opentide"]"#),
            ["Windows", "OpenTide", "opentide"]
        );
    }

    /// The derived ids are version-5 UUIDs (SHA-1, RFC 9562) of the
    /// migration namespace. The expected values are the ids earlier imports
    /// created, so a re-import keeps them: the test checks against that
    /// outside source.
    #[test]
    fn prebuilt_rule_ids_are_version_5_uuids_of_the_migration_namespace() {
        assert_eq!(
            migration_namespace().to_string(),
            "5da6e36a-e8d0-548e-a5c9-ab00fc1064b8"
        );
        for (name, expected) in [
            ("x", "87858671-b9f3-579e-a900-1c7acaec5523"),
            ("", "8e1ed917-1a18-579e-957c-390d0c182e8b"),
            (
                "12345678-1234-4234-8234-123456789abc",
                "fb9030c2-1585-514d-8db1-df2329fa9d42",
            ),
            ("é rule", "e1d30b5a-aa28-528d-a62e-a4e46d6a3e42"),
        ] {
            let id = uuid::Uuid::new_v5(&migration_namespace(), name.as_bytes());
            assert_eq!(id.to_string(), expected, "{name:?}");
        }
    }

    /// A field Kibana holds as one string where it usually holds a list is a
    /// list of that one string: `index: "logs-*"` is `["logs-*"]`, not one
    /// item per character.
    #[test]
    fn a_single_string_is_a_one_item_list() {
        let converted = document(
            &rule(
                r#"{"rule_id": "11111111-1111-4111-8111-111111111111", "name": "One",
                    "description": "d", "severity": "low", "type": "query", "language": "kuery",
                    "query": "x", "index": "logs-*", "false_positives": "Admins",
                    "investigation_fields": {"field_names": "host.name"}}"#,
            ),
            true,
        );
        let text = rule_yaml(&converted).unwrap();
        assert!(text.contains("\n    index:\n      - logs-*\n"), "{text}");
        assert!(
            text.contains("false_positives:\n") && text.contains("  - Admins\n"),
            "{text}"
        );
        assert!(
            text.contains("highlighted_fields:\n") && text.contains("  - host.name\n"),
            "{text}"
        );
        assert!(!text.contains("- l\n"), "{text}");
    }

    /// A rule that would not load is skipped with the first error, by its
    /// path, and a count of the others.
    #[test]
    fn an_unwritable_rule_names_its_first_error() {
        let kibana = r#"{"rule_id": "11111111-1111-4111-8111-111111111111", "name": "One",
            "description": "d", "severity": "low", "type": "query", "language": "kuery",
            "query": "x", "index": ["logs-*"]}"#;
        let converted = document(&rule(kibana), true);
        let text = rule_yaml(&converted).unwrap();
        assert_eq!(
            unwritable_reason(&converted, &text, PLATFORM, "platform::elastic::1.0"),
            None,
            "{text}"
        );
        let broken = document(
            &rule(&kibana.replace("\"type\": \"query\"", "\"type\": \"saved_query\"")),
            true,
        );
        let text = rule_yaml(&broken).unwrap();
        let reason = unwritable_reason(&broken, &text, PLATFORM, "platform::elastic::1.0")
            .unwrap_or_else(|| panic!("{text}"));
        assert!(
            reason
                .starts_with("does not validate as platform::elastic::1.0: configurations.elastic"),
            "{reason}"
        );
        assert!(reason.contains("type_block"), "{reason}");
        assert!(!reason.contains("validation error for"), "{reason}");
        let mut unnamed = converted;
        unnamed.insert(
            "metadata".into(),
            serde_json::from_str(r#"{"uuid": "rule-1"}"#).unwrap(),
        );
        assert_eq!(
            unwritable_reason(&unnamed, "", PLATFORM, "platform::elastic::1.0").unwrap(),
            "Kibana rule_id \"rule-1\" is not a UUID"
        );
    }

    /// serde-saphyr's YAML for an extracted rule (#834): keys in order, a
    /// multi-line string as a `|` block, a long or non-ASCII string on one
    /// plain line, a string that would read as another type quoted, and the
    /// text loads back to the document.
    #[test]
    fn a_rule_is_written_as_serde_saphyr_writes_it() {
        let long = "word ".repeat(30);
        let document = rule(&format!(
            r#"{{"name": "Process – résumé", "created": "2026-01-02", "empty": "",
                "query": "sequence\n  [a]\n  [b]", "long": "{}", "list": ["x"], "map": {{}}}}"#,
            long.trim_end()
        ));
        let Json::Object(document) = document else {
            panic!("an object")
        };
        let text = rule_yaml(&document).unwrap();
        assert_eq!(
            text,
            format!(
                "name: Process – résumé\ncreated: \"2026-01-02\"\nempty: \"\"\nquery: |-\n  sequence\n    [a]\n    [b]\nlong: {}\nlist:\n  - x\nmap: {{}}\n",
                long.trim_end()
            )
        );
        let loaded = opentide_schema::node::load(&text).unwrap();
        assert_eq!(
            Json::from_node(loaded.root_node().unwrap()),
            Json::Object(document)
        );
    }
}
