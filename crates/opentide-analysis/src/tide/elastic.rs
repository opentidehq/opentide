//! `configurations.elastic`: which query language each field holds, and the
//! advisories that compare a query with the block's schedule.
//!
//! [elastic-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/elastic-1.0.md):
//! the language comes from the block, not the platform. `type: esql` is ES|QL,
//! `type: eql` is EQL, `machine_learning` has no query, and the other types
//! take `language` (`kuery` when omitted, or `lucene`). The indicator query
//! `threat.query` takes `threat.language` the same way.

use crate::tide::vocabs::bundled_vocabs;
use crate::tide::yaml::YamlNode;
use crate::tide::yaml_keys::{YamlKey, mapping_keys};
use crate::tide::yaml_scalar::line_keys;
use crate::tide::{IndexedObject, InjectedQuery, remap_span};
use opentide_core::tree::{Node, Value};
use opentide_core::{ByteSpan, Diagnostic, LanguageId, Range, codes, span_to_range};

/// Query language of `configurations.elastic.query`, or of `threat.query`
/// when `rule_type` is `threat_match` and `language` is `threat.language`.
pub fn elastic_query_language(
    rule_type: Option<&str>,
    language: Option<&str>,
) -> Option<LanguageId> {
    match rule_type? {
        "esql" => Some(LanguageId::Esql),
        "eql" => Some(LanguageId::Eql),
        "query" | "threshold" | "new_terms" | "threat_match" => match language {
            None | Some("kuery") => Some(LanguageId::Kuery),
            Some("lucene") => Some(LanguageId::Lucene),
            Some(_) => None,
        },
        _ => None,
    }
}

/// Query language of a `response.procedure.searches[]` entry with
/// `system: elastic`: the entry's `language`. A search's language is never
/// guessed from its text (specifications#58): with no `language`, the query
/// is not analysed.
pub(crate) fn elastic_search_language(language: Option<&str>) -> Option<LanguageId> {
    match language? {
        "esql" => Some(LanguageId::Esql),
        "eql" => Some(LanguageId::Eql),
        "kuery" => Some(LanguageId::Kuery),
        "lucene" => Some(LanguageId::Lucene),
        _ => None,
    }
}

/// A duration in the [elastic-1.0] Durations grammar, in milliseconds:
/// shorthand `[n d][n h][n m][n s]` (lower case, in that order) or ISO 8601
/// `P[nD][T[nH][nM][nS]]`, around whitespace. Zero is returned as `Some(0)`;
/// the caller decides. The grammar is `opentide_core::duration`'s, the one
/// opentide-schema's `elastic_rule_shape` judges a block by; a duration too
/// long for a `u64` of milliseconds is `None`.
pub fn duration_millis(text: &str) -> Option<u64> {
    let seconds = opentide_core::duration::duration_seconds(text.trim(), true).ok()?;
    u64::try_from(seconds).ok()?.checked_mul(1_000)
}

/// `eql_maxspan_window`: an EQL `sequence ... with maxspan=` longer than the
/// rule's window (interval + lookback) cannot match. `eql_maxspan_lookback`:
/// longer than `lookback` alone, a sequence that straddles two runs is
/// missed ([elastic-1.0] Advisories). Defaults are `interval: 5m`,
/// `lookback: 1m`.
pub(crate) fn maxspan_advisories(
    source: &str,
    configurations: Option<Node<'_>>,
    injection: &InjectedQuery,
) -> Vec<Diagnostic> {
    let scheduling = configurations
        .and_then(|c| c.get("elastic"))
        .and_then(|e| e.get("scheduling"));
    let read = |key: &str, default: &str| {
        scheduling
            .and_then(|s| s.get(key))
            .and_then(|v| v.as_str())
            .map(str::to_string)
            .unwrap_or_else(|| default.to_string())
    };
    let interval_text = read("interval", "5m");
    let lookback_text = read("lookback", "1m");
    let (Some(interval), Some(lookback)) = (
        duration_millis(&interval_text),
        duration_millis(&lookback_text),
    ) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (span, maxspan) in opentide_eql::sequence_maxspans(&injection.inner) {
        let (code, message) = if maxspan > interval + lookback {
            (
                codes::EQL_MAXSPAN_WINDOW,
                format!(
                    "EQL maxspan exceeds the rule window, interval + lookback ({interval_text} + {lookback_text}); the sequence cannot fit one run"
                ),
            )
        } else if maxspan > lookback {
            (
                codes::EQL_MAXSPAN_LOOKBACK,
                format!(
                    "EQL maxspan exceeds scheduling.lookback ({lookback_text}); a sequence that straddles two runs is missed"
                ),
            )
        } else {
            continue;
        };
        let host = remap_span(injection, span);
        out.push(
            Diagnostic::warning(code, message, span_to_range(source, host))
                .with_field_path(injection.field_path.clone()),
        );
    }
    out
}

/// Completion docs for `configurations.elastic.type`, `language`, and
/// `threat.language` values: which engine the block's query gets.
pub(crate) fn value_docs(path: &str, value: &str) -> Option<&'static str> {
    match (path, value) {
        ("configurations.elastic.type", "query") => Some(
            "Custom query rule. `query` is Kibana KQL (`language: kuery`, the default) or Lucene (`language: lucene`).",
        ),
        ("configurations.elastic.type", "eql") => {
            Some("Event correlation rule. `query` is EQL; `language` does not apply.")
        }
        ("configurations.elastic.type", "esql") => Some(
            "ES|QL rule. `query` is ES|QL; `language` does not apply. A non-aggregating query needs `METADATA _id` before Kibana 9.4.",
        ),
        ("configurations.elastic.type", "threshold") => Some(
            "Threshold rule. `query` is Kibana KQL or Lucene per `language`; needs a `threshold` block.",
        ),
        ("configurations.elastic.type", "new_terms") => Some(
            "New terms rule. `query` is Kibana KQL or Lucene per `language`; needs `new_terms.fields` and `history_window_start`.",
        ),
        ("configurations.elastic.type", "threat_match") => Some(
            "Indicator match rule. `query` and `threat.query` are Kibana KQL or Lucene per `language` and `threat.language`.",
        ),
        ("configurations.elastic.type", "machine_learning") => Some(
            "Machine learning rule. No query: it needs `machine_learning.job_id` and `anomaly_threshold`.",
        ),
        ("configurations.elastic.language" | "configurations.elastic.threat.language", "kuery") => {
            Some(
                "Kibana Query Language (the default). `field: value`, `and`/`or`/`not`, `*` wildcards outside quotes. Not Microsoft KQL.",
            )
        }
        (
            "configurations.elastic.language" | "configurations.elastic.threat.language",
            "lucene",
        ) => Some(
            "Lucene `query_string` syntax. Upper-case `AND`/`OR`/`NOT`, `field:value`, `[a TO b]` ranges, `/regex/`.",
        ),
        _ => None,
    }
}

/// An Elastic tenant from `.opentide/configurations/platforms/elastic.toml`:
/// its name and its declared `setup.version`, if any (specifications#59).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElasticTenant {
    pub name: String,
    pub version: Option<String>,
}

/// The `[[tenants]]` of an Elastic platform configuration file. A file that
/// does not parse yields no tenants: configuration diagnostics are the
/// configuration engine's job (#64), and unknown means the 8.19 floor.
pub fn elastic_tenants(toml_text: &str) -> Vec<ElasticTenant> {
    let Ok(doc) = toml_text.parse::<toml::Table>() else {
        return Vec::new();
    };
    doc.get("tenants")
        .and_then(|t| t.as_array())
        .map(|tenants| {
            tenants
                .iter()
                .filter_map(|t| {
                    let name = t.get("name")?.as_str()?.to_string();
                    let version = t
                        .get("setup")
                        .and_then(|s| s.get("version"))
                        .and_then(|v| v.as_str())
                        .map(str::to_string);
                    Some(ElasticTenant { name, version })
                })
                .collect()
        })
        .unwrap_or_default()
}

/// The stack an Elastic block's queries must run on: the lowest version
/// declared across its target tenants (the block's `tenants`, or every
/// tenant when omitted). `None` (the 8.19 floor) when there are no tenants,
/// a target is unknown, or a target declares no valid version.
pub(crate) fn stack_target(
    block: Option<Node<'_>>,
    tenants: &[ElasticTenant],
) -> Option<opentide_esql::StackTarget> {
    let named: Vec<&str> = block
        .and_then(|b| b.get("tenants"))
        .and_then(|t| t.as_sequence())
        .map(|s| s.iter().filter_map(|v| v.as_str()).collect())
        .unwrap_or_default();
    let targets: Vec<&ElasticTenant> = if named.is_empty() {
        tenants.iter().collect()
    } else {
        named
            .iter()
            .map(|n| tenants.iter().find(|t| t.name == *n))
            .collect::<Option<_>>()?
    };
    if targets.is_empty() {
        return None;
    }
    let versions: Option<Vec<_>> = targets
        .iter()
        .map(|t| {
            t.version
                .as_deref()
                .and_then(opentide_esql::StackTarget::parse)
        })
        .collect();
    opentide_esql::StackTarget::lowest(versions?)
}

/// Range of the key at `path` (`["configurations", "elastic", ...]`), or of
/// the nearest ancestor key that is written.
pub(crate) fn path_range(source: &str, path: &[&str]) -> Range {
    // The lines first: a block with many findings asks for each one's place, and they place all
    // but the unusual spellings.
    let keys = line_keys(source);
    if !keys.iter().any(|key| key.path_is(path)) {
        return key_range(source, &mapping_keys(source), path);
    }
    key_range(source, &keys, path)
}

/// [`path_range`] in the `keys` of `source`.
fn key_range(source: &str, keys: &[YamlKey], path: &[&str]) -> Range {
    for depth in (1..=path.len()).rev() {
        let want = &path[..depth];
        if let Some(k) = keys.iter().find(|k| k.path_is(want)) {
            return span_to_range(source, k.token(source));
        }
    }
    Range::point(0, 0)
}

/// A YAML list of strings, or a single string, as names.
fn names(value: Option<Node<'_>>) -> Vec<String> {
    match value.map(Node::value) {
        Some(Value::Seq(items)) => items
            .iter()
            .filter_map(|v| v.as_str().map(str::to_string))
            .collect(),
        Some(Value::Str(s)) => vec![s.to_string()],
        _ => Vec::new(),
    }
}

/// The index patterns a rule query reads, from its block: `index` for
/// `configurations.elastic.query`, `threat.index` for the indicator query
/// `threat.query`. `None` when they are not in the block: a `data_view_id`
/// (its fields are Kibana's), or `index` omitted (the tenant's
/// `setup.index`).
pub(crate) fn query_indices(
    configurations: Option<Node<'_>>,
    field_path: &[String],
) -> Option<Vec<String>> {
    let block = configurations?.get("elastic")?;
    let path: Vec<&str> = field_path.iter().map(String::as_str).collect();
    let list = match path.as_slice() {
        ["configurations", "elastic", "query"] => {
            if block.get("data_view_id").is_some_and(|v| !v.is_null()) {
                return None;
            }
            block.get("index")
        }
        ["configurations", "elastic", "threat", "query"] => {
            block.get("threat").and_then(|t| t.get("index"))
        }
        _ => return None,
    };
    let indices = names(list);
    (!indices.is_empty()).then_some(indices)
}

/// The indices of the query at `field_path` when it reads only ECS indices
/// (`opentide_ecs::indices_are_ecs`), so its fields are checked against
/// ECS and the fields `visibility.toml` declares for them. A query whose
/// indices are not known reads none.
pub(crate) fn ecs_indices(
    configurations: Option<Node<'_>>,
    field_path: &[String],
) -> Option<Vec<String>> {
    query_indices(configurations, field_path).filter(|i| opentide_ecs::indices_are_ecs(i))
}

/// The event category field of the EQL query at `field_path`: the block's
/// `eql.event_category_override`, `event.category` when it sets none.
pub(crate) fn eql_category_field<'a>(
    configurations: Option<Node<'a>>,
    field_path: &[String],
) -> &'a str {
    const DEFAULT: &str = "event.category";
    let path: Vec<&str> = field_path.iter().map(String::as_str).collect();
    if path.as_slice() != ["configurations", "elastic", "query"] {
        return DEFAULT;
    }
    configurations
        .and_then(|c| c.get("elastic"))
        .and_then(|b| b.get("eql"))
        .and_then(|e| e.get("event_category_override"))
        .and_then(|v| v.as_str())
        .map(str::trim)
        .filter(|f| !f.is_empty())
        .unwrap_or(DEFAULT)
}

/// Range of `item`, a value listed under the key at `path`: the first place
/// it is written between that key and the next one, else the key.
fn item_range(source: &str, path: &[&str], item: &str) -> Range {
    let keys = mapping_keys(source);
    let written = keys
        .iter()
        .filter(|key| key.item_of(path) || key.path_is(path))
        .filter_map(|key| key.read(source))
        .find(|scalar| scalar.is_placed() && scalar.text() == item);
    if let Some(scalar) = written
        && let (Some(&first), Some(end)) = (
            scalar.map().first(),
            scalar.host_end(item.len().saturating_sub(1)),
        )
    {
        return span_to_range(source, ByteSpan::new(first, end));
    }
    if let Some(i) = keys.iter().position(|k| k.path_is(path)) {
        let key = &keys[i];
        // Past the key itself, so a value equal to the key name is not hit.
        let from = key
            .tail(source)
            .find(':')
            .map_or(key.key_start, |c| key.key_start + c + 1);
        let end = keys.get(i + 1).map_or(source.len(), |next| next.key_start);
        if let Some(at) = source.get(from..end).and_then(|region| region.find(item)) {
            let at = from + at;
            return span_to_range(source, ByteSpan::new(at, at + item.len()));
        }
    }
    path_range(source, path)
}

/// `elastic_dataset_not_declared` for the block's `index` and
/// `threat.index`, against the index patterns the workspace's elastic log
/// sources name (opt-in: nothing when it has none). A `data_view_id` is not
/// checked: `visibility.toml` declares no data views.
pub(crate) fn dataset_declarations(source: &str, block: Node<'_>) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let threat_index = block.get("threat").and_then(|t| t.get("index"));
    for (path, list) in [
        (
            vec!["configurations", "elastic", "index"],
            block.get("index"),
        ),
        (
            vec!["configurations", "elastic", "threat", "index"],
            threat_index,
        ),
    ] {
        for name in names(list) {
            let range = item_range(source, &path, &name);
            if let Some(d) = opentide_ecs::index_not_declared(&name, range) {
                out.push(d.with_field_path(path.iter().map(|p| p.to_string()).collect()));
            }
        }
    }
    out
}

/// Kibana's risk score band for an `alert_severity` value ([elastic-1.0]
/// Severity and risk): Informational and Low map to `low`.
fn risk_band(alert_severity: &str) -> Option<(&'static str, i64, i64)> {
    match alert_severity.to_ascii_lowercase().as_str() {
        "informational" | "low" => Some(("low", 0, 21)),
        "medium" => Some(("medium", 22, 47)),
        "high" => Some(("high", 48, 73)),
        "critical" => Some(("critical", 74, 100)),
        _ => None,
    }
}

/// Techniques a rule inherits through `detection_model`: the objective's
/// `mitre_attack`, else those of its threats.
fn inherited_techniques(detection_model: &str, workspace: &[IndexedObject]) -> Vec<String> {
    let strings = |v: Option<Node<'_>>| -> Vec<String> {
        v.and_then(|v| v.as_sequence())
            .map(|s| {
                s.iter()
                    .filter_map(|t| t.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default()
    };
    let Some(objective) = crate::tide::named_object(workspace, Some("objective"), detection_model)
    else {
        return Vec::new();
    };
    let body = objective.body.node().get("objective");
    let own = strings(body.and_then(|b| b.get("mitre_attack")));
    if !own.is_empty() {
        return own;
    }
    strings(body.and_then(|b| b.get("threats")))
        .iter()
        .filter_map(|id| crate::tide::named_object(workspace, Some("threat"), id))
        .flat_map(|t| {
            strings(
                t.body
                    .node()
                    .get("threat")
                    .and_then(|b| b.get("mitre_attack")),
            )
        })
        .collect()
}

/// [elastic-1.0] Advisories that read the block, not its query (the
/// declared datasets are the query's: [`dataset_declarations`]): `lookback`
/// zero or over an hour, a threshold rule whose `lookback` exceeds its
/// `interval`, an explicit risk score outside its severity's band, and
/// techniques that deploy skips because they are not Enterprise ATT&CK.
pub(crate) fn block_advisories(
    source: &str,
    rule: Node<'_>,
    workspace: &[IndexedObject],
) -> Vec<Diagnostic> {
    let Some(block) = rule.get("configurations").and_then(|c| c.get("elastic")) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    lookback_advisories(source, block, &mut out);
    group_by_advisories(source, block, &mut out);
    risk_advisories(source, rule, block, &mut out);
    technique_advisories(source, rule, workspace, &mut out);
    out
}

/// A warning on `rest`, a path inside `configurations.elastic`.
fn block_warning(source: &str, code: &str, message: String, rest: &[&str]) -> Diagnostic {
    let base = ["configurations", "elastic"];
    let path: Vec<&str> = base.iter().chain(rest).copied().collect();
    let range = path_range(source, &path);
    let path = path.iter().map(|s| s.to_string()).collect();
    Diagnostic::warning(code, message, range).with_field_path(path)
}

/// The `scheduling.lookback` advisories: zero, over an hour, over a
/// threshold rule's interval.
fn lookback_advisories(source: &str, block: Node<'_>, out: &mut Vec<Diagnostic>) {
    let warn =
        |code: &str, message: String, rest: &[&str]| block_warning(source, code, message, rest);
    let scheduling = block.get("scheduling");
    let read = |key: &str| scheduling.and_then(|s| s.get(key)).and_then(|v| v.as_str());
    let lookback_text = read("lookback");
    let interval_text = read("interval").unwrap_or("5m");
    let lookback = lookback_text.map_or(Some(60_000), duration_millis);
    let interval = duration_millis(interval_text);
    if let Some(lookback) = lookback {
        if lookback_text.is_some() && lookback == 0 {
            out.push(warn(
                codes::LOOKBACK_ZERO,
                "scheduling.lookback is zero: the next run starts as this window ends, so late events are missed; Elastic recommends at least 1m".into(),
                &["scheduling", "lookback"],
            ));
        }
        if lookback > 3_600_000 {
            out.push(warn(
                codes::LOOKBACK_LONG,
                "scheduling.lookback exceeds 1h: in Elastic it is overlap added to interval, not the whole query window as in Sentinel".into(),
                &["scheduling", "lookback"],
            ));
        }
        let rule_type = block.get("type").and_then(|v| v.as_str());
        if rule_type == Some("threshold") && interval.is_some_and(|i| lookback > i) {
            out.push(warn(
                codes::THRESHOLD_LOOKBACK,
                format!(
                    "threshold rule's lookback exceeds its interval ({interval_text}): threshold counts are not de-duplicated across overlapping runs"
                ),
                &["scheduling", "lookback"],
            ));
        }
    }
}

/// `suppression.group_by` fields an `esql` query does not output.
fn group_by_advisories(source: &str, block: Node<'_>, out: &mut Vec<Diagnostic>) {
    let warn =
        |code: &str, message: String, rest: &[&str]| block_warning(source, code, message, rest);
    // For `esql`, deploy checks `suppression.group_by` against the query's
    // pre-flight columns ([elastic-1.0] Elasticsearch checks). Compared only
    // when the columns are statically certain.
    if block.get("type").and_then(|v| v.as_str()) == Some("esql") {
        let group_by: Vec<&str> = block
            .get("suppression")
            .and_then(|s| s.get("group_by"))
            .and_then(|g| g.as_sequence())
            .map(|s| s.iter().filter_map(|v| v.as_str()).collect())
            .unwrap_or_default();
        let columns = block
            .get("query")
            .and_then(|q| q.as_str())
            .filter(|_| !group_by.is_empty())
            .and_then(opentide_esql::output_columns);
        if let Some(columns) = columns {
            for field in group_by.iter().filter(|f| !columns.iter().any(|c| c == *f)) {
                out.push(warn(
                    codes::ESQL_GROUP_BY_COLUMN,
                    format!(
                        "suppression.group_by `{field}` is not an output column of the ES|QL query ({}); deploy rejects it",
                        columns.join(", ")
                    ),
                    &["suppression", "group_by"],
                ));
            }
        }
    }
}

/// An explicit risk score outside its severity's band.
fn risk_advisories(source: &str, rule: Node<'_>, block: Node<'_>, out: &mut Vec<Diagnostic>) {
    let warn =
        |code: &str, message: String, rest: &[&str]| block_warning(source, code, message, rest);
    let risk = block.get("risk");
    let score = risk
        .and_then(|r| r.as_i64())
        .map(|s| (s, ["risk"].as_slice()))
        .or_else(|| {
            risk.and_then(|r| r.get("score"))
                .and_then(|s| s.as_i64())
                .map(|s| (s, ["risk", "score"].as_slice()))
        });
    if let Some((score, key)) = score {
        let severity = block.get("severity");
        let level = severity
            .and_then(|s| s.as_str())
            .or_else(|| {
                severity
                    .and_then(|s| s.get("default"))
                    .and_then(|d| d.as_str())
            })
            .or_else(|| {
                rule.get("response")
                    .and_then(|r| r.get("alert_severity"))
                    .and_then(|s| s.as_str())
            })
            .unwrap_or("Informational");
        if let Some((band, low, high)) = risk_band(level)
            && (0..=100).contains(&score)
            && !(low..=high).contains(&score)
        {
            out.push(warn(
                    codes::RISK_BAND,
                    format!(
                        "risk score {score} is outside Kibana's {band} band ({low}–{high}) for alert severity {level}"
                    ),
                    key,
                ));
        }
    }
}

/// Techniques, own or inherited, that Elastic deploy skips as not Enterprise.
fn technique_advisories(
    source: &str,
    rule: Node<'_>,
    workspace: &[IndexedObject],
    out: &mut Vec<Diagnostic>,
) {
    if let Some(att) = bundled_vocabs().get("att&ck") {
        let own: Vec<String> = rule
            .get("techniques")
            .and_then(|t| t.as_sequence())
            .map(|s| {
                s.iter()
                    .filter_map(|t| t.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        let model = rule.get("detection_model").and_then(|m| m.as_str());
        let inherited = model
            .map(|m| inherited_techniques(m, workspace))
            .unwrap_or_default();
        let mut seen = std::collections::BTreeSet::new();
        for (id, is_own) in own
            .iter()
            .map(|t| (t, true))
            .chain(inherited.iter().map(|t| (t, false)))
        {
            if !seen.insert(id.clone()) {
                continue;
            }
            let Some(name) = att.get(id).and_then(|k| k.title.as_deref()) else {
                continue;
            };
            if name.starts_with("Mobile : ") || name.starts_with("Industrial : ") {
                let (key, how) = if is_own {
                    ("techniques", "")
                } else {
                    ("detection_model", ", inherited through detection_model,")
                };
                out.push(
                    Diagnostic::warning(
                        codes::TECHNIQUE_NOT_ENTERPRISE,
                        format!(
                            "{id} ({name}){how} is not Enterprise ATT&CK; Elastic deploy skips it from the rule's threat mapping"
                        ),
                        path_range(source, &[key]),
                    )
                    .with_field_path(vec![key.to_string()]),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn advisory_codes(source: &str, workspace: &[IndexedObject]) -> Vec<String> {
        let rule = crate::tide::yaml::parse(source).unwrap();
        block_advisories(source, rule.node(), workspace)
            .into_iter()
            .map(|d| d.code)
            .collect()
    }

    fn block(extra: &str) -> String {
        format!("name: r\nconfigurations:\n  elastic:\n    type: query\n    query: x\n{extra}")
    }

    /// A key the line reader cannot place, inside a flow mapping, is still
    /// found where it is written.
    #[test]
    fn the_range_of_a_key_in_a_flow_mapping_is_the_keys_own() {
        let source = "configurations:\n  elastic: {type: query}\n";
        let at = source.find("type").unwrap();
        assert_eq!(
            path_range(source, &["configurations", "elastic", "type"]),
            span_to_range(source, ByteSpan::new(at, at + 4))
        );
    }

    #[test]
    fn flow_scalars_fold_and_decode_like_yaml() {
        let inner = |query: &str| -> Vec<String> {
            let src = format!(
                "name: r\nconfigurations:\n  elastic:\n    type: query\n    language: kuery\n    query: {query}\n    status: STAGING\n"
            );
            crate::tide::extract_injections(&src)
                .into_iter()
                .map(|q| {
                    // Every byte of the inner text maps back into the host.
                    assert_eq!(q.host_map.len(), q.inner.len());
                    assert!(q.host_map.iter().all(|&b| b < src.len()));
                    q.inner.to_string()
                })
                .collect()
        };
        // A plain scalar continued on more-indented lines is one query.
        assert_eq!(
            inner("process.name:cmd.exe and\n      host.name:x # note"),
            vec!["process.name:cmd.exe and host.name:x"]
        );
        // YAML double-quoted escapes.
        assert_eq!(
            inner(r#""a\rb \x41\u0042 \"q\" \\""#),
            vec!["a\rb AB \"q\" \\"]
        );
        assert_eq!(inner("'it''s'"), vec!["it's"]);
        // An escape YAML rejects, or a quote that never closes, is not
        // analysed in part.
        assert!(inner(r#""a\qb""#).is_empty());
        assert!(inner("\"a and b").is_empty());
        // A quoted scalar on several lines folds like YAML (#105).
        assert_eq!(inner("\"a and\n      b\""), vec!["a and b"]);
    }

    #[test]
    fn tenants_decide_the_stack_target() {
        let toml = r#"
[platform]
identifier = "elastic"

[[tenants]]
name = "prod"
[tenants.setup]
version = "9.5"

[[tenants]]
name = "legacy"
[tenants.setup]
version = "8.19"

[[tenants]]
name = "unknown"
[tenants.setup]
ssl = true
"#;
        let tenants = elastic_tenants(toml);
        assert_eq!(tenants.len(), 3);
        let block = |names: &str| -> opentide_core::tree::NodeRef {
            crate::tide::yaml::parse(&format!("tenants: [{names}]")).unwrap()
        };
        let target =
            |names: &str| stack_target(Some(block(names).node()), &tenants).map(|t| t.to_string());
        assert_eq!(target("prod"), Some("9.5".into()));
        assert_eq!(target("prod, legacy"), Some("8.19".into()));
        assert_eq!(
            target("prod, unknown"),
            None,
            "a tenant without a version is the floor"
        );
        assert_eq!(target("missing"), None);
        assert_eq!(
            stack_target(None, &tenants),
            None,
            "every tenant, one unknown"
        );
        assert_eq!(
            stack_target(None, &tenants[..1]).map(|t| t.to_string()),
            Some("9.5".into())
        );
        assert_eq!(stack_target(None, &[]), None);
        assert!(elastic_tenants("not toml [").is_empty());
    }

    /// The Elastic block's Kibana KQL runs on its tenants' Kibana: a `not`
    /// inside an unquoted value is text from 9.6 (#3124), and a block with
    /// no known version keeps the finding (the oldest tracked Kibana).
    #[test]
    fn the_tenants_kibana_decides_the_embedded_not() {
        let rule = "name: r\nconfigurations:\n  elastic:\n    type: query\n    language: kuery\n    query: \"message: cannot run\"\n    status: STAGING\n";
        let tenant = |version: &str| {
            elastic_tenants(&format!(
                "[platform]\nidentifier = \"elastic\"\n\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nversion = \"{version}\"\n"
            ))
        };
        let parse_errors = |tenants: &[ElasticTenant]| {
            crate::tide::analyze_queries(rule, tenants)
                .into_iter()
                .flat_map(|q| q.diagnostics)
                .filter(|d| d.code == codes::KUERY_PARSE_ERROR)
                .count()
        };
        assert_eq!(parse_errors(&[]), 1);
        assert_eq!(parse_errors(&tenant("9.5")), 1);
        assert_eq!(parse_errors(&tenant("9.6")), 0);
        assert_eq!(parse_errors(&tenant("serverless")), 0);
    }

    /// A hunt's search is not a rule (ADR 0015 §4): the tenants' stack targets the Elastic block's
    /// queries only, so a search keeps the finding of the oldest tracked Kibana whatever the
    /// tenants declare (#3488: `rule && targeted` as `rule || targeted` survived).
    #[test]
    fn a_hunts_kibana_kql_is_not_targeted_by_the_tenants() {
        let hunt = "name: r\nresponse:\n  procedure:\n    searches:\n      - purpose: p\n        system: elastic\n        language: kuery\n        query: \"message: cannot run\"\n";
        let tenants = elastic_tenants(
            "[platform]\nidentifier = \"elastic\"\n\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nversion = \"9.6\"\n",
        );
        let parse_errors = |tenants: &[ElasticTenant]| {
            crate::tide::analyze_queries(hunt, tenants)
                .into_iter()
                .flat_map(|q| q.diagnostics)
                .filter(|d| d.code == codes::KUERY_PARSE_ERROR)
                .count()
        };
        assert_eq!(parse_errors(&[]), 1);
        assert_eq!(parse_errors(&tenants), 1);
    }

    #[test]
    fn lookback_advisories() {
        assert_eq!(advisory_codes(&block(""), &[]), Vec::<String>::new());
        let zero = block("    scheduling:\n      lookback: 0m\n");
        assert_eq!(advisory_codes(&zero, &[]), vec![codes::LOOKBACK_ZERO]);
        let long = block("    scheduling:\n      lookback: 2h\n");
        assert_eq!(advisory_codes(&long, &[]), vec![codes::LOOKBACK_LONG]);
        let threshold = "name: r\nconfigurations:\n  elastic:\n    type: threshold\n    scheduling:\n      interval: 5m\n      lookback: 10m\n";
        assert_eq!(
            advisory_codes(threshold, &[]),
            vec![codes::THRESHOLD_LOOKBACK]
        );
        let rule = crate::tide::yaml::parse(&zero).unwrap();
        let d = &block_advisories(&zero, rule.node(), &[])[0];
        assert_eq!(d.range.start.line, 6, "points at the lookback key");
        assert_eq!(
            d.field_path.as_deref().unwrap().join("."),
            "configurations.elastic.scheduling.lookback"
        );
    }

    #[test]
    fn esql_group_by_must_be_an_output_column() {
        let rule = |group_by: &str| {
            format!(
                "name: r\nconfigurations:\n  elastic:\n    type: esql\n    query: |\n      FROM logs-* | STATS c = COUNT(*) BY host.name\n    suppression:\n      group_by: [{group_by}]\n"
            )
        };
        assert!(advisory_codes(&rule("host.name"), &[]).is_empty());
        assert_eq!(
            advisory_codes(&rule("user.name"), &[]),
            vec![codes::ESQL_GROUP_BY_COLUMN]
        );
        // Unknown columns (no KEEP or STATS) are never guessed.
        let open = rule("user.name").replace(" | STATS c = COUNT(*) BY host.name", " METADATA _id");
        assert!(advisory_codes(&open, &[]).is_empty());
        // A query cut short on one line (no newline after it) does not
        // parse: no columns to check against (#1498).
        let cut = rule("user.name").replace(
            "query: |\n      FROM logs-* | STATS c = COUNT(*) BY host.name\n",
            "query: \"FROM logs-* | STATS c = COUNT(*) BY host.name | EVAL b =\"\n",
        );
        assert!(advisory_codes(&cut, &[]).is_empty(), "{cut}");
    }

    #[test]
    fn risk_score_band_follows_the_alert_severity() {
        assert!(advisory_codes(&block("    severity: High\n    risk: 73\n"), &[]).is_empty());
        assert_eq!(
            advisory_codes(&block("    severity: High\n    risk: 90\n"), &[]),
            vec![codes::RISK_BAND]
        );
        assert_eq!(
            advisory_codes(
                &block("    severity:\n      default: low\n    risk:\n      score: 50\n"),
                &[]
            ),
            vec![codes::RISK_BAND]
        );
        let from_response = format!(
            "response:\n  alert_severity: Critical\n{}",
            block("    risk: 99\n")
        );
        assert!(advisory_codes(&from_response, &[]).is_empty());
        // Informational is Kibana's low band.
        assert_eq!(
            advisory_codes(&block("    risk: 30\n"), &[]),
            vec![codes::RISK_BAND]
        );
    }

    #[test]
    fn non_enterprise_techniques_are_reported_with_their_source() {
        let own = format!("techniques:\n  - T1059\n  - T1626\n{}", block(""));
        assert_eq!(
            advisory_codes(&own, &[]),
            vec![codes::TECHNIQUE_NOT_ENTERPRISE]
        );
        let objective = IndexedObject::from_body(
            "objectives/o.yaml",
            "objective",
            "o-1",
            "o",
            crate::tide::yaml::parse("objective:\n  threats: [t-1]\n").unwrap(),
        );
        let threat = IndexedObject::from_body(
            "threats/t.yaml",
            "threat",
            "t-1",
            "t",
            crate::tide::yaml::parse("threat:\n  mitre_attack: [T1626, T1059]\n").unwrap(),
        );
        let inherited = format!("detection_model: o-1\n{}", block(""));
        let source = inherited.clone();
        let rule = crate::tide::yaml::parse(&source).unwrap();
        let found = block_advisories(&source, rule.node(), &[objective, threat]);
        assert_eq!(found.len(), 1);
        assert!(
            found[0].message.contains("inherited"),
            "{}",
            found[0].message
        );
        assert_eq!(found[0].range.start.line, 0);
    }

    #[test]
    fn language_follows_type_and_language() {
        assert_eq!(
            elastic_query_language(Some("esql"), None),
            Some(LanguageId::Esql)
        );
        assert_eq!(
            elastic_query_language(Some("eql"), None),
            Some(LanguageId::Eql)
        );
        assert_eq!(
            elastic_query_language(Some("query"), None),
            Some(LanguageId::Kuery)
        );
        assert_eq!(
            elastic_query_language(Some("new_terms"), Some("lucene")),
            Some(LanguageId::Lucene)
        );
        assert_eq!(elastic_query_language(Some("machine_learning"), None), None);
        assert_eq!(elastic_query_language(None, None), None);
    }

    #[test]
    fn durations_follow_the_spec() {
        assert_eq!(duration_millis("5m"), Some(300_000));
        assert_eq!(duration_millis("1h10m"), Some(4_200_000));
        assert_eq!(duration_millis("PT1H"), Some(3_600_000));
        assert_eq!(duration_millis("P1DT2H"), Some(93_600_000));
        assert_eq!(duration_millis("0m"), Some(0));
        assert_eq!(duration_millis("10m1h"), None, "units in d, h, m, s order");
        assert_eq!(duration_millis("1w"), None);
        assert_eq!(duration_millis("PT"), None);
        assert_eq!(duration_millis("1.5h"), None);
    }

    #[test]
    fn query_language_comes_from_siblings_in_any_order() {
        let src = "configurations:\n  elastic:\n    query: |\n      FROM logs-* METADATA _id\n      | LIMIT 1\n    type: esql\n";
        let inj = crate::tide::extract_injections(src);
        assert_eq!(inj.len(), 1);
        assert_eq!(inj[0].language, LanguageId::Esql);
        assert_eq!(&*inj[0].inner, "FROM logs-* METADATA _id\n| LIMIT 1");
    }

    #[test]
    fn single_quoted_kuery_is_unquoted() {
        let src = "configurations:\n  elastic:\n    type: query\n    query: 'event.category : \"process\" and x:''y'''\n";
        let inj = crate::tide::extract_injections(src);
        assert_eq!(inj.len(), 1);
        assert_eq!(inj[0].language, LanguageId::Kuery);
        assert_eq!(&*inj[0].inner, "event.category : \"process\" and x:'y'");
        let at = inj[0].host_map[0];
        assert_eq!(src.get(at..at + 5).unwrap(), "event");
    }

    #[test]
    fn threat_query_takes_threat_language_and_osquery_is_skipped() {
        let src = "\
configurations:
  elastic:
    type: threat_match
    language: lucene
    query: 'event.category:file'
    threat:
      index: [logs-ti_*]
      language: kuery
      query: '@timestamp >= \"now-30d/d\"'
    actions:
      respond:
        - osquery:
            query: SELECT * FROM processes
";
        let inj = crate::tide::extract_injections(src);
        let langs: Vec<_> = inj
            .iter()
            .map(|i| (i.field_path.join("."), i.language))
            .collect();
        assert_eq!(
            langs,
            vec![
                ("configurations.elastic.query".into(), LanguageId::Lucene),
                (
                    "configurations.elastic.threat.query".into(),
                    LanguageId::Kuery
                ),
            ]
        );
    }

    #[test]
    fn elastic_hunts_take_their_declared_language() {
        let src = "\
response:
  procedure:
    searches:
      - purpose: rare parents
        system: elastic
        language: esql
        query: |
          FROM logs-* | STATS c = COUNT(*) BY process.parent.name
      - purpose: no language, not analysed
        system: elastic
        query: process.name:cmd.exe
      - system: sentinel
        language: kuery
        query: SecurityEvent
      - query: 'event.category:process'
        language: kuery
        system: elastic
";
        let inj = crate::tide::extract_injections(src);
        let found: Vec<_> = inj
            .iter()
            .map(|i| (i.field_path.join("."), i.language, &*i.inner))
            .collect();
        assert_eq!(
            found,
            vec![
                (
                    "response.procedure.searches.0.query".into(),
                    LanguageId::Esql,
                    "FROM logs-* | STATS c = COUNT(*) BY process.parent.name"
                ),
                // `language` is Elastic's: a Sentinel hunt is KQL.
                (
                    "response.procedure.searches.2.query".into(),
                    LanguageId::Kql,
                    "SecurityEvent"
                ),
                (
                    "response.procedure.searches.3.query".into(),
                    LanguageId::Kuery,
                    "event.category:process"
                ),
            ]
        );
    }

    #[test]
    fn no_type_means_no_injection() {
        let src = "configurations:\n  elastic:\n    query: x\n";
        assert!(crate::tide::extract_injections(src).is_empty());
    }

    /// #1946: a key's range after multi-byte text.
    #[test]
    fn a_key_range_after_multi_byte_text() {
        let source = "# é😀\nconfigurations:\n  elastic:\n    clé: é\n    index: [é😀]\n";
        let range = path_range(source, &["configurations", "elastic", "index"]);
        assert_eq!((range.start.line, range.start.character), (4, 4));
        let range = item_range(source, &["configurations", "elastic", "index"], "é😀");
        assert_eq!((range.start.line, range.start.character), (4, 12));
    }
}
