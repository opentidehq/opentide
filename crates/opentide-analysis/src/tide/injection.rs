//! Which values of a Tide object are queries, and in which language.
//!
//! A key is a query only at a path opentide models as one, read from the
//! YAML structure ([`crate::tide::yaml_scalar`]), never from a line that happens to
//! say `query:` or `search:`:
//!
//! | Path | Language | Platform |
//! | --- | --- | --- |
//! | `configurations.<platform>.query` | [`language_for_field_path`] | `<platform>` |
//! | `configurations.splunk.search` (legacy splunk::2.x) | SPL | `splunk` |
//! | `configurations.elastic.query`, `configurations.elastic.threat.query` | [`elastic_query_language`] | `elastic` |
//! | `response.procedure.searches.<n>.query` | the entry's `system`, in any key order | the `system` |
//! | `configurations.sysdig.condition`, `configurations.sysdig.macros.<n>.condition` | Falco | `sysdig` |
//! | `configurations.sysdig.output` | Falco output template (`%field` checks) | `sysdig` |
//! | `configurations.{harfanglab,bitdefender}.yara.signature` | YARA, under the platform's profile | the block's key |
//! | `configurations.harfanglab.yara.{strings,condition,imports}` | YARA: the one rule deploy assembles ([`crate::tide::yara`]) | `harfanglab` |
//! | `configurations.exabeam.sequences.<n>.query` | the Exabeam Query Language, profile `rule` | `exabeam` |
//! | `configurations.datadog.queries.<n>.query` | the Datadog search syntax, profile `rule` | `datadog` |
//! | `configurations.sentinel_one.condition.single_event.query` | S1QL 2.0, a STAR rule body | `sentinel_one` |
//! | `configurations.sentinel_one.condition.correlation.sub_queries.<n>.query` | S1QL 2.0, a correlation sub-query (the sub-query's two checks apply) | `sentinel_one` |
//!
//! A hunt's `system` is free text in opentide. It names a language only when
//! it is a platform identifier, spelled as a `configurations` key
//! (`sentinel`, `microsoft_defender`, `splunk`, `carbon_black_cloud`,
//! `graylog`, `crowdstrike`, `google_secops`, `exabeam`, `datadog`,
//! `sentinel_one`, or `elastic` with the entry's `language`). A
//! `sentinel_one` hunt is a PowerQuery pipeline: S1QL's profile `search`,
//! where a rule's body is its profile `rule`.
//! Any other `system` (`Sentinel`,
//! `Splunk ES`, `MDE`) is not analysed: the language is never guessed
//! (specifications#58).
//!
//! Nothing else is a query. A Splunk notable's drilldown search
//! (`configurations.splunk.actions.notable.drilldown.search`) is a template
//! Splunk fills with `$token$` values when an analyst opens the notable: its
//! text is not what runs, and it is not the rule's query.

use std::cell::OnceCell;
use std::collections::HashMap;

use crate::tide::elastic::{elastic_query_language, elastic_search_language};
use crate::tide::span_map::QueryMap;
use crate::tide::yaml_scalar::{YamlKey, mapping_keys, scalar_at, scalar_text};
use crate::tide::{
    InjectedQuery, ScalarPlace, ScalarStyle, language_for_field_path, platform_field_language,
};
use opentide_core::LanguageId;
use opentide_schema::platforms::PlatformId;

/// Every query a Tide object carries, in source order.
pub(crate) fn extract_injections(source: &str) -> Vec<InjectedQuery> {
    let keys = mapping_keys(source);
    let first = FirstKeys::new(&keys);
    let mut out: Vec<InjectedQuery> = keys
        .iter()
        .filter_map(|key| {
            let (language, platform) = query_language(source, &first, key)?;
            injected(source, key, language, platform)
        })
        .collect();
    out.extend(crate::tide::yara::decomposed_injection(source, &keys));
    out.extend(crate::tide::harfanglab_sigma::assembled_injection(
        source, &keys,
    ));
    // A Google SecOps block the engine does not check (no `events` text, or
    // a section text with a label or a header) has no queries: its sections
    // are not one rule.
    if out.iter().any(crate::tide::is_secops_section)
        && !crate::tide::google_secops::checked(source)
    {
        out.retain(|query| !crate::tide::is_secops_section(query));
    }
    out.sort_by_key(|query| query.host_span.start);
    out
}

/// The language of a hunt's query (`response.procedure.searches[].query`),
/// from the entry's `system` and, for Elastic, its `language`. `None` when
/// `system` is not a platform identifier whose queries are checked.
pub fn hunt_query_language(system: &str, language: Option<&str>) -> Option<LanguageId> {
    match PlatformId::parse(system)? {
        PlatformId::Elastic => elastic_search_language(language),
        // Google SecOps searches are YARA-L (a block's `query` is not a key).
        PlatformId::GoogleSecops => Some(LanguageId::Yaral),
        // Exabeam searches are the Exabeam Query Language, profile `search`
        // (a block's queries are its sequences' filters).
        PlatformId::Exabeam => Some(LanguageId::Exabeam),
        // Datadog searches are the Datadog search syntax, profile `search`
        // (a block's queries are `queries[].query`).
        PlatformId::Datadog => Some(LanguageId::Datadog),
        // SentinelOne searches are PowerQuery, S1QL's profile `search` (a
        // block's bodies are under `condition`, profile `rule`).
        PlatformId::SentinelOne => Some(LanguageId::S1ql),
        platform => platform_field_language(platform, &["query"]),
    }
}

/// The first key of each path, found once, and only when a query asks for a sibling's value (a
/// hunt's `system` and `language` are read for each of its searches, #3220): a document with no
/// such query builds nothing.
struct FirstKeys<'a> {
    keys: &'a [YamlKey],
    by_path: OnceCell<HashMap<Vec<&'a str>, &'a YamlKey>>,
}

impl<'a> FirstKeys<'a> {
    fn new(keys: &'a [YamlKey]) -> Self {
        Self {
            keys,
            by_path: OnceCell::new(),
        }
    }

    fn get(&self, path: &[&str]) -> Option<&'a YamlKey> {
        let by_path = self.by_path.get_or_init(|| {
            let mut first = HashMap::with_capacity(self.keys.len());
            for key in self.keys {
                first
                    .entry(key.path.iter().map(String::as_str).collect())
                    .or_insert(key);
            }
            first
        });
        by_path.get(path).copied()
    }
}

/// The language and platform of the query `key` holds, if it holds one.
fn query_language(
    source: &str,
    first: &FirstKeys<'_>,
    key: &YamlKey,
) -> Option<(LanguageId, String)> {
    let value = |path: &[&str]| first.get(path).and_then(|k| scalar_text(source, k));
    let path: Vec<&str> = key.path.iter().map(String::as_str).collect();
    match path.as_slice() {
        ["configurations", "elastic", "query"] => {
            let rule_type = value(&["configurations", "elastic", "type"]);
            let language = value(&["configurations", "elastic", "language"]);
            elastic_query_language(rule_type.as_deref(), language.as_deref())
                .map(|l| (l, "elastic".into()))
        }
        ["configurations", "elastic", "threat", "query"] => {
            let rule_type = value(&["configurations", "elastic", "type"]);
            if rule_type.as_deref() != Some("threat_match") {
                return None;
            }
            let language = value(&["configurations", "elastic", "threat", "language"]);
            elastic_query_language(Some("threat_match"), language.as_deref())
                .map(|l| (l, "elastic".into()))
        }
        ["configurations", "sysdig", "condition" | "output"] => {
            Some((LanguageId::Falco, "sysdig".into()))
        }
        ["configurations", "sysdig", "macros", item, "condition"] if is_index(item) => {
            Some((LanguageId::Falco, "sysdig".into()))
        }
        // Every other block field the platform table names
        // (`platform_field_language`): a `query`, Splunk's `search`, a YARA
        // `signature`, a Google SecOps section, an Exabeam sequence's `query`, a Datadog
        // query's `query`.
        ["configurations", platform, ..] => {
            language_for_field_path(&path).map(|l| (l, (*platform).to_string()))
        }
        ["response", "procedure", "searches", item, "query"] if is_index(item) => {
            let sibling = |name: &str| value(&["response", "procedure", "searches", item, name]);
            let system = sibling("system")?;
            let language = hunt_query_language(&system, sibling("language").as_deref())?;
            Some((language, system))
        }
        _ => None,
    }
}

fn is_index(segment: &str) -> bool {
    !segment.is_empty() && segment.bytes().all(|b| b.is_ascii_digit())
}

/// The query `key` holds as an injection: its value, without the line breaks
/// around it, mapped back onto the source.
fn injected(
    source: &str,
    key: &YamlKey,
    language: LanguageId,
    platform: String,
) -> Option<InjectedQuery> {
    let style = ScalarStyle::of(source.get(key.scalar?..)?.chars().next()?);
    let scalar = scalar_at(source, key.scalar?, key.column)?;
    let text = scalar.text();
    let lead = text.len() - text.trim_start_matches(['\n', '\r']).len();
    let trail = text.len() - text.trim_end_matches(['\n', '\r']).len();
    if lead + trail >= text.len() || text.trim().is_empty() {
        return None;
    }
    // The query's text, map, escapes and span, cut together: a map entry per
    // byte of the text, and well formed (`span_map::query_text`, proved).
    let (
        inner,
        QueryMap {
            map: host_map,
            escapes,
            span,
        },
    ) = scalar.query(lead, trail)?;
    Some(InjectedQuery {
        language,
        platform,
        field_path: key.path.clone(),
        inner,
        host_map,
        escapes,
        host_span: span,
        parts: Vec::new(),
        style,
        place: ScalarPlace::of(source, key),
    })
}

#[cfg(test)]
mod tests;
