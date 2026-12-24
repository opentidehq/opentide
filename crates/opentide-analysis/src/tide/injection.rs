//! Which values of a Tide object are queries, and in which language.
//!
//! A key is a query only at a path opentide models as one, read from the
//! YAML structure ([`crate::tide::yaml_keys`]), never from a line that happens to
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
//! | `configurations.{harfanglab,bitdefender}.yara.signature` (HarfangLab's not when `null`) | YARA, under the platform's profile | the block's key |
//! | `configurations.harfanglab.yara` without `signature` | YARA: the one rule deploy assembles ([`crate::tide::yara`]) | `harfanglab` |
//! | `configurations.harfanglab.sigma` | Sigma: the one document deploy assembles (`crate::tide::harfanglab_sigma`) | `harfanglab` |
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
use crate::tide::yaml_keys::{YamlKey, keys_of};
use crate::tide::yaml_scalar::scalar_text;
use crate::tide::{InjectedQuery, language_for_field_path, platform_field_language};
use opentide_core::LanguageId;
use opentide_core::tree::Node;
use opentide_schema::platforms::PlatformId;

/// The path of `key`, as the lookups take it.
fn key_steps(key: &YamlKey) -> Vec<&str> {
    key.path.iter().map(String::as_str).collect()
}

/// Every query a Tide object carries, in source order: `source` loads as `root`, `None` when it
/// does not load.
pub(crate) fn injections_of(source: &str, root: Option<Node<'_>>) -> Vec<InjectedQuery> {
    let keys = keys_of(source, root);
    let first = FirstKeys::new(&keys);
    let mut read = HashMap::new();
    let mut out: Vec<InjectedQuery> = keys
        .iter()
        .filter_map(|key| {
            let (language, platform) = query_language(source, &first, key)?;
            // What a YARA `signature` or a Google SecOps section deploys is written in the
            // block: an alias is the block's own error (`yara_signature_alias`,
            // `yaral_section_alias`), and its text is not checked.
            if key.is_alias()
                && matches!(language, LanguageId::Yara | LanguageId::Yaral)
                && key
                    .path
                    .first()
                    .is_some_and(|step| step == "configurations")
            {
                return None;
            }
            // A HarfangLab `signature` of `null` is none: deploy assembles the rule
            // (`yara::decomposed_injection`), so the word is no query.
            if key.path_is(&["configurations", "harfanglab", "yara", "signature"])
                && root
                    .and_then(|root| crate::tide::yara::value_at(root, &key_steps(key)))
                    .is_some_and(|node| matches!(node.value(), opentide_core::tree::Value::Null))
            {
                return None;
            }
            injected(source, key, &mut read, language, platform)
        })
        .collect();
    out.extend(crate::tide::yara::decomposed_injection(source, &keys, root));
    out.extend(crate::tide::harfanglab_sigma::assembled_injection(
        source, &keys, root,
    ));
    // A Google SecOps block the engine does not check (no `events` text, or
    // a section text with a label or a header) has no queries: its sections
    // are not one rule.
    if out.iter().any(crate::tide::is_secops_section) && !crate::tide::google_secops::checked(root)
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
) -> Option<(LanguageId, PlatformId)> {
    let value = |path: &[&str]| first.get(path).and_then(|k| scalar_text(source, k));
    let path: Vec<&str> = key.path.iter().map(String::as_str).collect();
    match path.as_slice() {
        ["configurations", "elastic", "query"] => {
            let rule_type = value(&["configurations", "elastic", "type"]);
            let language = value(&["configurations", "elastic", "language"]);
            elastic_query_language(rule_type.as_deref(), language.as_deref())
                .map(|l| (l, PlatformId::Elastic))
        }
        ["configurations", "elastic", "threat", "query"] => {
            let rule_type = value(&["configurations", "elastic", "type"]);
            if rule_type.as_deref() != Some("threat_match") {
                return None;
            }
            let language = value(&["configurations", "elastic", "threat", "language"]);
            elastic_query_language(Some("threat_match"), language.as_deref())
                .map(|l| (l, PlatformId::Elastic))
        }
        ["configurations", "sysdig", "condition" | "output"] => {
            Some((LanguageId::Falco, PlatformId::Sysdig))
        }
        ["configurations", "sysdig", "macros", item, "condition"] if is_index(item) => {
            Some((LanguageId::Falco, PlatformId::Sysdig))
        }
        // Every other block field the platform table names
        // (`platform_field_language`): a `query`, Splunk's `search`, a YARA
        // `signature`, a Google SecOps section, an Exabeam sequence's `query`, a Datadog
        // query's `query`.
        ["configurations", platform, ..] => {
            language_for_field_path(&path).zip(PlatformId::parse(platform))
        }
        ["response", "procedure", "searches", item, "query"] if is_index(item) => {
            let sibling = |name: &str| value(&["response", "procedure", "searches", item, name]);
            let system = sibling("system")?;
            let language = hunt_query_language(&system, sibling("language").as_deref())?;
            Some((language, PlatformId::parse(&system)?))
        }
        _ => None,
    }
}

fn is_index(segment: &str) -> bool {
    !segment.is_empty() && segment.bytes().all(|b| b.is_ascii_digit())
}

/// The query `key` holds as an injection: its value, without the line breaks
/// around it, mapped back onto the source. `read` holds the queries read before by where their
/// scalar starts: one an alias names again is that one, at another path.
fn injected(
    source: &str,
    key: &YamlKey,
    read: &mut HashMap<usize, InjectedQuery>,
    language: LanguageId,
    platform: PlatformId,
) -> Option<InjectedQuery> {
    let at = key.scalar?;
    if let Some(query) = read.get(&at) {
        return Some(InjectedQuery {
            language,
            platform,
            field_path: key.path.clone(),
            ..query.clone()
        });
    }
    let style = key.style(source)?;
    let scalar = key.read(source)?;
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
    let query = InjectedQuery {
        language,
        platform,
        field_path: key.path.clone(),
        inner: inner.into(),
        host_map: host_map.into(),
        escapes: escapes.into(),
        host_span: span,
        parts: Vec::new(),
        style,
        place: key.place(&scalar),
    };
    // A query with no place of its own stands on its key, which no other shares.
    if query.is_placed() {
        read.insert(at, query.clone());
    }
    Some(query)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tide::{AnalyzeInput, analyze};
    use opentide_core::{Diagnostic, codes};

    const HEAD: &str = "name: Rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n";

    /// `(field path, language, platform, inner text)` of each query.
    fn queries(source: &str) -> Vec<(String, LanguageId, String, String)> {
        crate::tide::extract_injections(source)
            .into_iter()
            .map(|q| {
                assert_eq!(q.host_map.len(), q.inner.len(), "{source}");
                (
                    q.field_path.join("."),
                    q.language,
                    q.platform.to_string(),
                    q.inner.to_string(),
                )
            })
            .collect()
    }

    fn row(
        path: &str,
        language: LanguageId,
        platform: &str,
        inner: &str,
    ) -> (String, LanguageId, String, String) {
        (path.into(), language, platform.into(), inner.into())
    }

    fn diagnostics(source: &str) -> Vec<Diagnostic> {
        analyze(AnalyzeInput {
            path: "objects/rules/rule.yaml",
            source,
            elastic_tenants: &[],
        })
        .diagnostics
    }

    /// The source text a diagnostic's range starts at (UTF-16 columns).
    fn text_at<'a>(source: &'a str, d: &Diagnostic) -> &'a str {
        let line = source.lines().nth(d.range.start.line as usize).unwrap();
        let mut units = 0;
        for (i, c) in line.char_indices() {
            if units >= d.range.start.character as usize {
                return line.get(i..).unwrap();
            }
            units += c.len_utf16();
        }
        ""
    }

    #[test]
    fn a_drilldown_search_is_not_the_rule_query() {
        let source = format!(
            "{HEAD}configurations:
  splunk:
    query: |
      index=a | stats count by user
    actions:
      notable:
        drilldown:
          name: Drilldown
          search: '| from datamodel:\"Risk.All_Risk\" | search user=$user|s$'
"
        );
        assert_eq!(
            queries(&source),
            vec![row(
                "configurations.splunk.query",
                LanguageId::Spl,
                "splunk",
                "index=a | stats count by user"
            )]
        );
        let found = diagnostics(&source);
        assert!(
            !found.iter().any(|d| d.code == codes::SPL_UNKNOWN_COMMAND
                || d.code == codes::SPL_PARSE_ERROR
                || d.field_path
                    .as_ref()
                    .is_some_and(|p| p.join(".") == "configurations.splunk.search")),
            "{found:?}"
        );
    }

    #[test]
    fn the_legacy_search_key_is_a_query_only_directly_under_splunk() {
        let source = format!(
            "{HEAD}configurations:\n  splunk:\n    search: index=a | head 1\n  sentinel:\n    search: SecurityEvent\n    query: SecurityEvent | take 1\n"
        );
        assert_eq!(
            queries(&source),
            vec![
                row(
                    "configurations.splunk.search",
                    LanguageId::Spl,
                    "splunk",
                    "index=a | head 1"
                ),
                row(
                    "configurations.sentinel.query",
                    LanguageId::Kql,
                    "sentinel",
                    "SecurityEvent | take 1"
                ),
            ]
        );
    }

    #[test]
    fn a_hunt_takes_its_system_whatever_the_key_order() {
        let source = format!(
            "{HEAD}response:
  procedure:
    searches:
      - purpose: a
        system: sentinel
        query: |
          SigninLogs | where TimeGenerated > ago(1d)
      - purpose: b
        query: |
          index=a | stats count
        system: splunk
      - query: DeviceProcessEvents | take 1
        purpose: c
        system: microsoft_defender
configurations:
  sentinel:
    query: SecurityEvent | take 1
"
        );
        assert_eq!(
            queries(&source),
            vec![
                row(
                    "response.procedure.searches.0.query",
                    LanguageId::Kql,
                    "sentinel",
                    "SigninLogs | where TimeGenerated > ago(1d)"
                ),
                row(
                    "response.procedure.searches.1.query",
                    LanguageId::Spl,
                    "splunk",
                    "index=a | stats count"
                ),
                row(
                    "response.procedure.searches.2.query",
                    LanguageId::Kql,
                    "microsoft_defender",
                    "DeviceProcessEvents | take 1"
                ),
                row(
                    "configurations.sentinel.query",
                    LanguageId::Kql,
                    "sentinel",
                    "SecurityEvent | take 1"
                ),
            ]
        );
    }

    #[test]
    fn a_hunt_finding_is_reported_at_the_hunt() {
        let source = format!(
            "{HEAD}response:\n  procedure:\n    searches:\n    - purpose: b\n      query: |\n        index=a | statz count\n      system: splunk\n"
        );
        let found = diagnostics(&source);
        let unknown = found
            .iter()
            .find(|d| d.code == codes::SPL_UNKNOWN_COMMAND)
            .unwrap_or_else(|| panic!("{found:?}"));
        assert_eq!(
            unknown.field_path.as_ref().map(|p| p.join(".")).as_deref(),
            Some("response.procedure.searches.0.query")
        );
        assert!(
            text_at(&source, unknown).starts_with("statz"),
            "{unknown:?}"
        );
    }

    #[test]
    fn a_hunt_without_a_platform_system_is_not_analysed() {
        // `system` is free text: only a platform identifier names a language.
        let source = format!(
            "{HEAD}response:
  procedure:
    searches:
      - system: Sentinel
        query: SecurityEvent | take 1
      - purpose: no system
        query: SecurityEvent | take 1
      - system: elastic
        query: process.name:cmd.exe
"
        );
        assert_eq!(queries(&source), vec![]);
    }

    #[test]
    fn a_crowdstrike_hunt_is_cql() {
        let source = format!(
            "{HEAD}response:
  procedure:
    searches:
      - system: crowdstrike
        query: '#event_simpleName=DnsRequest'
"
        );
        assert_eq!(
            queries(&source),
            vec![row(
                "response.procedure.searches.0.query",
                LanguageId::Cql,
                "crowdstrike",
                "#event_simpleName=DnsRequest"
            )]
        );
    }

    #[test]
    fn a_graylog_query_and_hunt_are_lucene_in_graylog_s_dialect() {
        let source = format!(
            "{HEAD}configurations:
  graylog:
    query: 'image_lc:/(?i)mshta/'
response:
  procedure:
    searches:
      - system: graylog
        query: 'source:host'
"
        );
        assert_eq!(
            queries(&source),
            vec![
                row(
                    "configurations.graylog.query",
                    LanguageId::Lucene,
                    "graylog",
                    "image_lc:/(?i)mshta/"
                ),
                row(
                    "response.procedure.searches.0.query",
                    LanguageId::Lucene,
                    "graylog",
                    "source:host"
                ),
            ]
        );
        // The block's query is checked in Graylog's dialect, not Elastic's.
        let codes: Vec<String> = diagnostics(&source)
            .into_iter()
            .map(|d| d.code.clone())
            .collect();
        assert_eq!(codes, ["graylog_regex_unsupported"]);
    }

    #[test]
    fn a_query_key_anywhere_else_is_not_a_query() {
        let source = format!(
            "{HEAD}description: |
  query: SecurityEvent
configurations:
  sentinel:
    entity_mapping:
      query: x
    query: SecurityEvent | take 1
    alert:
      search: y
objective:
  query: z
"
        );
        assert_eq!(
            queries(&source),
            vec![row(
                "configurations.sentinel.query",
                LanguageId::Kql,
                "sentinel",
                "SecurityEvent | take 1"
            )]
        );
    }

    #[test]
    fn block_scalars_of_every_style_are_their_value() {
        let cases = [
            ("|", "SigninLogs\n| take 1"),
            ("|-", "SigninLogs\n| take 1"),
            ("|+", "SigninLogs\n| take 1"),
            (">", "SigninLogs | take 1"),
            (">-", "SigninLogs | take 1"),
            (">+", "SigninLogs | take 1"),
            ("|2", "  SigninLogs\n| take 1"),
            (">-2", "  SigninLogs\n| take 1"),
            ("|2-", "  SigninLogs\n| take 1"),
        ];
        for (header, expected) in cases {
            let body = if header.contains('2') {
                "        SigninLogs\n      | take 1\n"
            } else {
                "      SigninLogs\n      | take 1\n"
            };
            let source = format!(
                "{HEAD}configurations:\n  sentinel:\n    query: {header}\n{body}\n    status: x\n"
            );
            assert_eq!(
                queries(&source),
                vec![row(
                    "configurations.sentinel.query",
                    LanguageId::Kql,
                    "sentinel",
                    expected
                )],
                "{header}"
            );
            let found = diagnostics(&source);
            assert!(
                !found.iter().any(|d| d.code.starts_with("kql_")),
                "{header}: {found:?}"
            );
        }
    }

    #[test]
    fn a_finding_in_a_folded_scalar_lands_on_its_source_line_and_column() {
        // `>` folds the lines into one; `|2` keeps the deeper line's spaces.
        for header in [">", ">-", "|2", "|"] {
            let source = format!(
                "{HEAD}configurations:\n  sentinel:\n    query: {header}\n      SecurityEvent\n      | where Account == \"é🔥\"\n      | wher EventID == 1\n    status: x\n"
            );
            let found = diagnostics(&source);
            let d = found
                .iter()
                .find(|d| d.code == codes::KQL_UNKNOWN_OPERATOR)
                .unwrap_or_else(|| panic!("{header}: {found:?}"));
            assert_eq!(d.range.start.line, 9, "{header}: {d:?}");
            assert_eq!(d.range.start.character, 8, "{header}: {d:?}");
            assert!(text_at(&source, d).starts_with("wher"), "{header}");
            assert_eq!(d.range.start.line, d.range.end.line, "{header}");
        }
    }

    #[test]
    fn a_comment_that_folding_carries_over_the_next_lines_is_an_error() {
        // Smoke test B16: `>-` folds the lines into one, so the `//` line
        // comments out every filter after it, and the deployed rule matches
        // every event.
        let body =
            "      SecurityEvent\n      // only failed handles\n      | where EventID == 4656\n";
        for header in [">-", ">"] {
            let source = format!("{HEAD}configurations:\n  sentinel:\n    query: {header}\n{body}");
            let found: Vec<_> = diagnostics(&source)
                .into_iter()
                .filter(|d| d.code == codes::QUERY_FOLDED_COMMENT)
                .collect();
            assert_eq!(found.len(), 1, "{header}: {found:?}");
            let d = &found[0];
            assert_eq!(d.severity, opentide_core::Severity::Error);
            assert_eq!((d.range.start.line, d.range.start.character), (8, 6));
            assert_eq!((d.range.end.line, d.range.end.character), (8, 28));
            assert!(text_at(&source, d).starts_with("// only failed handles"));
            assert!(
                d.message.contains("`| where EventID == 4656`"),
                "{}",
                d.message
            );
            assert_eq!(
                d.field_path.as_deref(),
                Some(&["configurations".into(), "sentinel".into(), "query".into()][..])
            );
        }
        // A plain scalar on several lines folds too.
        let source = format!(
            "{HEAD}configurations:\n  sentinel:\n    query: SecurityEvent\n      // note\n      | take 1\n"
        );
        assert!(
            diagnostics(&source)
                .iter()
                .any(|d| d.code == codes::QUERY_FOLDED_COMMENT)
        );
        // Kept lines (`|`), a comment that ends the query, one followed only
        // by comments or a blank line, and `//` inside a string lose nothing.
        for query in [
            format!("|-\n{body}"),
            "|\n      SecurityEvent\n      // note\n      | take 1\n".to_owned(),
            ">-\n      SecurityEvent | take 1\n      // note\n".to_owned(),
            ">-\n      SecurityEvent\n      // note\n      // more\n".to_owned(),
            ">-\n      SecurityEvent\n      // note\n\n      | take 1\n".to_owned(),
            ">-\n      SecurityEvent\n      | where Url == \"http://x\"\n      | take 1\n"
                .to_owned(),
        ] {
            let source = format!("{HEAD}configurations:\n  sentinel:\n    query: {query}");
            let found = diagnostics(&source);
            assert!(
                !found.iter().any(|d| d.code == codes::QUERY_FOLDED_COMMENT),
                "{query}: {found:?}"
            );
        }
    }

    #[test]
    fn a_quoted_query_is_its_value() {
        // #105: what `yaml.safe_dump` writes for a multi-line string.
        let source = format!(
            "{HEAD}configurations:\n  sentinel:\n    query: \"SecurityEvent\\n| where EventID == 4688\\n| take 1\\n\"\n"
        );
        assert_eq!(
            queries(&source),
            vec![row(
                "configurations.sentinel.query",
                LanguageId::Kql,
                "sentinel",
                "SecurityEvent\n| where EventID == 4688\n| take 1"
            )]
        );
        assert!(
            !diagnostics(&source)
                .iter()
                .any(|d| d.code.starts_with("kql_"))
        );

        let source = format!(
            "{HEAD}configurations:\n  sentinel:\n    query: \"SecurityEvent\\n| wher EventID == 4688\"\n  splunk:\n    query: 'index=a\n      | statz count by ''user'''\n"
        );
        let found = diagnostics(&source);
        let wher = found
            .iter()
            .find(|d| d.code == codes::KQL_UNKNOWN_OPERATOR)
            .expect("wher");
        assert!(
            text_at(&source, wher).starts_with("wher EventID"),
            "{wher:?}"
        );
        let statz = found
            .iter()
            .find(|d| d.code == codes::SPL_UNKNOWN_COMMAND)
            .expect("statz");
        assert_eq!(statz.range.start.line, 9, "{statz:?}");
        assert!(text_at(&source, statz).starts_with("statz"), "{statz:?}");
    }

    #[test]
    fn a_query_on_the_line_below_its_key_is_its_value() {
        let source = format!(
            "{HEAD}configurations:\n  sentinel:\n    query:\n      SecurityEvent\n      | take 1\n"
        );
        assert_eq!(
            queries(&source),
            vec![row(
                "configurations.sentinel.query",
                LanguageId::Kql,
                "sentinel",
                "SecurityEvent | take 1"
            )]
        );
    }

    /// #3125: a quick fix is written into the YAML scalar that holds the
    /// query so that the file loads back with the engine's text in place.
    /// The Kibana KQL `not` fix (`\u006Eot`) in a double-quoted scalar was
    /// inserted as it is, and YAML decoded `\u006E` to `n`: the file read
    /// back as the query the fix was for.
    #[test]
    fn a_quick_fix_reads_back_through_its_scalar_style() {
        let rule = |query: &str| {
            format!(
                "{HEAD}configurations:\n  elastic:\n    type: query\n    language: kuery\n    query: {query}\n"
            )
        };
        for (style, query) in [
            ("plain", "message:cannot run".to_owned()),
            ("double", "\"message: cannot run\"".to_owned()),
            ("single", "'message: cannot run'".to_owned()),
            ("block", "|\n      message: cannot run".to_owned()),
        ] {
            let fixed = if style == "plain" {
                r"message:can\u006Eot run"
            } else {
                r"message: can\u006Eot run"
            };
            let source = rule(&query);
            let found = diagnostics(&source);
            let d = found
                .iter()
                .find(|d| d.code == codes::KUERY_PARSE_ERROR)
                .unwrap_or_else(|| panic!("{style}: {found:?}"));
            let start = opentide_core::position_to_offset(&source, d.range.start);
            let end = opentide_core::position_to_offset(&source, d.range.end);
            let mut edited = source.clone();
            edited.replace_range(start..end, d.suggestion.as_deref().unwrap());
            // As deploy loads the file, and as the editor reads the query.
            let loaded = crate::tide::yaml::parse(&edited).and_then(|root| {
                let query = root
                    .node()
                    .get("configurations")?
                    .get("elastic")?
                    .get("query")?;
                query.as_str().map(|q| q.trim_end().to_owned())
            });
            assert_eq!(loaded.as_deref(), Some(fixed), "{style}: {edited}");
            let read = queries(&edited);
            assert_eq!(read.len(), 1, "{style}: {edited}");
            assert_eq!(read[0].3, fixed, "{style}: {edited}");
            assert!(
                !diagnostics(&edited)
                    .iter()
                    .any(|d| d.code == codes::KUERY_PARSE_ERROR),
                "{style}: {edited}"
            );
        }
    }

    /// The text a suggestion becomes in each style, and the styles that
    /// cannot hold it.
    #[test]
    fn a_suggestion_is_written_for_its_scalar() {
        use super::super::{ScalarStyle as S, host_suggestion as host};
        let text = r#"a\"b'c"#;
        assert_eq!(
            host(S::DoubleQuoted, text, false).as_deref(),
            Some(r#"a\\\"b'c"#)
        );
        assert_eq!(
            host(S::SingleQuoted, text, false).as_deref(),
            Some(r#"a\"b''c"#)
        );
        assert_eq!(host(S::Block, text, false).as_deref(), Some(text));
        assert_eq!(host(S::Plain, text, false).as_deref(), Some(text));
        assert_eq!(host(S::Assembled, text, false), None);
        assert_eq!(host(S::Assembled, "ab", false).as_deref(), Some("ab"));
        // A line break: only a double-quoted scalar holds it, as `\n`.
        assert_eq!(
            host(S::DoubleQuoted, "a\nb", false).as_deref(),
            Some(r"a\nb")
        );
        for style in [S::SingleQuoted, S::Block, S::Plain, S::Assembled] {
            assert_eq!(host(style, "a\nb", false), None, "{style:?}");
            assert_eq!(host(style, "a\rb", false), None, "{style:?}");
        }
        // What ends or changes a plain scalar.
        for text in ["a: b", "a #b", "a\t#b", "a:"] {
            assert_eq!(host(S::Plain, text, false), None, "{text:?}");
            assert_eq!(host(S::Block, text, false).as_deref(), Some(text));
        }
        assert_eq!(host(S::Plain, "\"a", true), None);
        assert_eq!(host(S::Plain, "\"a", false).as_deref(), Some("\"a"));
        assert_eq!(host(S::Plain, "a:b", true).as_deref(), Some("a:b"));
    }

    #[test]
    fn the_style_is_the_scalars_first_character() {
        use super::super::ScalarStyle as S;
        assert_eq!(S::of('"'), S::DoubleQuoted);
        assert_eq!(S::of('\''), S::SingleQuoted);
        assert_eq!(S::of('|'), S::Block);
        assert_eq!(S::of('>'), S::Block);
        assert_eq!(S::of('m'), S::Plain);
    }

    /// #3125 (review of #3178): a fix [`host_suggestion`] lets through but
    /// that the scalar it lands in does not hold is dropped, because the
    /// edited file does not read back with deploy's loader: `#` after a
    /// blank in a plain scalar (a comment), a character YAML refuses raw
    /// outside double quotes (BEL, U+FEFF), a blank at a plain scalar's
    /// edge or a block line's start. `@` marks where the fix goes.
    #[test]
    fn a_fix_is_kept_only_when_it_reads_back() {
        use super::super::{ReadBack, ScalarPlace, ScalarStyle as S, host_suggestion, yaml_fix};
        let case = |style: S, template: &str, text: &str, value: &str| {
            let at = template.find('@').unwrap();
            let source = template.replacen('@', "", 1);
            let at_start = source.get(..at).is_some_and(|b| b.ends_with("q: "));
            let key = crate::tide::yaml_keys::mapping_keys(&source)
                .into_iter()
                .find(|k| k.path_is(&["q"]))
                .unwrap();
            let place = ScalarPlace::of(&source, &key).unwrap();
            yaml_fix(
                &source,
                (style, Some(place)),
                opentide_core::ByteSpan::new(at, at),
                (text, value),
                at_start,
                &mut ReadBack::of(place),
            )
        };
        for (style, template, text, value) in [
            (S::Plain, "q: pre @post\n", "#x ", "pre #x post"),
            (S::Plain, "q: pre\n  @x post\n", "#y ", "pre #y x post"),
            (S::Plain, "q: pre @post\n", "a\u{7}b ", "pre a\u{7}b post"),
            (
                S::SingleQuoted,
                "q: 'pre @post'\n",
                "a\u{7}b ",
                "pre a\u{7}b post",
            ),
            (
                S::Block,
                "q: |-\n  pre @post\n",
                "a\u{7}b ",
                "pre a\u{7}b post",
            ),
            (
                S::Plain,
                "q: pre @post\n",
                "a\u{feff}b ",
                "pre a\u{feff}b post",
            ),
            (
                S::Block,
                "q: |-\n  pre @post\n",
                "a\u{feff}b ",
                "pre a\u{feff}b post",
            ),
            (S::Plain, "q: @post\n", " lead ", " lead post"),
            (S::Plain, "q: pre @\n", " trail ", "pre  trail "),
            (S::Block, "q: |-\n  @post\n", " lead ", " lead post"),
        ] {
            assert_eq!(
                case(style, template, text, value),
                None,
                "{template:?} {text:?}"
            );
        }
        // The same places with text they hold.
        for (style, template, text, value) in [
            (S::Plain, "q: pre @post\n", "x#y ", "pre x#y post"),
            (S::Plain, "q: pre @post\n", "é😀 ", "pre é😀 post"),
            (
                S::SingleQuoted,
                "q: 'pre @post'\n",
                "it's ",
                "pre it's post",
            ),
            (
                S::DoubleQuoted,
                "q: \"pre @post\"\n",
                "a\u{7}\"b ",
                "pre a\u{7}\"b post",
            ),
            (S::DoubleQuoted, "q: \"pre @post\"\n", "#x ", "pre #x post"),
            (S::Block, "q: |-\n  pre @post\n", "#x ", "pre #x post"),
        ] {
            assert!(
                case(style, template, text, value).is_some(),
                "{template:?} {text:?}"
            );
        }
        // Text from several scalars cannot be read back as one: only text
        // every style holds as it is.
        for text in ["#x", "a #x", " lead", "trail ", "a\u{7}b", "a\u{feff}b"] {
            assert_eq!(host_suggestion(S::Assembled, text, false), None, "{text:?}");
        }
    }

    /// #3125: Falco's `append_to_rule` fix is on the value it replaces. It
    /// was on the key, so applying it wrote the rule's name over
    /// `append_to_rule`.
    #[test]
    fn the_append_to_rule_fix_replaces_the_rule_name() {
        for value in [
            "Terminal shell in containr",
            "'Terminal shell in containr'",
            "\"Terminal shell in containr\"",
        ] {
            let source = format!(
                "{HEAD}configurations:\n  sysdig:\n    append_to_rule: {value}\n    condition: proc.name = bash\n"
            );
            let root = crate::tide::yaml::parse(&source).unwrap();
            let block = root
                .node()
                .get("configurations")
                .and_then(|c| c.get("sysdig"));
            let found = super::super::falco::tuning_diagnostics(&source, block.unwrap());
            let d = found
                .iter()
                .find(|d| d.code == codes::FALCO_UNKNOWN_RULE)
                .unwrap_or_else(|| panic!("{value}: {found:?}"));
            let start = opentide_core::position_to_offset(&source, d.range.start);
            let end = opentide_core::position_to_offset(&source, d.range.end);
            let mut edited = source.clone();
            edited.replace_range(start..end, d.suggestion.as_deref().unwrap());
            let read = crate::tide::yaml::parse(&edited).and_then(|root| {
                let rule = root.node().get("configurations")?.get("sysdig")?;
                rule.get("append_to_rule")?.as_str().map(str::to_owned)
            });
            assert_eq!(
                read.as_deref(),
                Some("Terminal shell in container"),
                "{edited}"
            );
        }
    }

    /// #3125 (review of #3178): a query with many fixable findings reads its
    /// fixes back in time linear in its length: only the edited scalar is
    /// re-read, within its budget (`ReadBack`). A read-back of the whole
    /// file per fix parsed 1,000 times the file here.
    #[test]
    fn the_read_back_is_linear_in_the_query() {
        use super::super::{READ_BACK_BYTES, ReadBack};
        let stages: String = (0..1_000).map(|_| "      | wher x == 1\n").collect();
        let source = format!(
            "{HEAD}configurations:\n  sentinel:\n    query: |\n      DeviceEvents\n{stages}"
        );
        READ_BACK_BYTES.with(|bytes| bytes.set(0));
        let found = diagnostics(&source);
        let read = READ_BACK_BYTES.with(std::cell::Cell::get);
        let fixed = found
            .iter()
            .filter(|d| d.code == codes::KQL_UNKNOWN_OPERATOR && d.suggestion.is_some())
            .count();
        assert!(fixed > 0, "{found:?}");
        assert!(
            read <= ReadBack::FACTOR * source.len() + ReadBack::SLACK,
            "{read} bytes re-read for a {}-byte file",
            source.len()
        );
        // The first fix is kept, and reads back.
        let d = found
            .iter()
            .find(|d| d.code == codes::KQL_UNKNOWN_OPERATOR)
            .unwrap();
        assert_eq!(d.suggestion.as_deref(), Some("where"));
    }

    /// The editor's fix replaces the word an unknown KQL operator or SPL
    /// command starts with: letters, digits, `_` and `-`, up to where the
    /// finding ends, and the finding itself for any other code.
    #[test]
    fn a_fix_replaces_the_word_the_unknown_stage_starts_with() {
        use super::super::edit_span;
        let kql = codes::KQL_UNKNOWN_OPERATOR;
        let spl = codes::SPL_UNKNOWN_COMMAND;
        let inner = "x | foo-bar_1 y";
        assert_eq!(edit_span(kql, inner, 4, 15), (4, 13));
        assert_eq!(edit_span(spl, inner, 4, 15), (4, 13));
        assert_eq!(edit_span(kql, "x | wher x == 1", 4, 15), (4, 8));
        assert_eq!(edit_span(kql, "x | é_1-z+", 4, 12), (4, 10));
        // The word stops at the finding's end, and a stage with no word
        // keeps the finding.
        assert_eq!(edit_span(kql, "x | foo-bar", 4, 7), (4, 7));
        assert_eq!(edit_span(kql, "x | (y)", 4, 7), (4, 7));
        assert_eq!(edit_span(kql, "x", 9, 12), (9, 12));
        assert_eq!(edit_span(codes::KQL_PARSE_ERROR, inner, 4, 15), (4, 15));
    }

    /// A scalar's fixes may re-read `FACTOR` times its length and `SLACK`
    /// bytes more, and each read-back takes the bytes it parsed
    /// (`before + written + after`) out of what is left.
    #[test]
    fn a_read_back_takes_the_bytes_it_parsed_from_its_budget() {
        use super::super::{ReadBack, ScalarPlace, reads_back};
        let source = "q: pre post\n";
        let key = crate::tide::yaml_keys::mapping_keys(source)
            .into_iter()
            .find(|k| k.path_is(&["q"]))
            .unwrap();
        let place = ScalarPlace::of(source, &key).unwrap();
        assert_eq!((place.start, place.end), (3, 11));
        let mut budget = ReadBack::of(place);
        assert_eq!(ReadBack::SLACK, 16_384);
        assert_eq!(budget.left, 8 * 8 + 16_384);
        let before = budget.left;
        // `pre`, `-abc-`, `post`: 3 + 5 + 4 bytes.
        let span = opentide_core::ByteSpan::new(6, 7);
        assert!(reads_back(
            source,
            (place, span),
            "-abc-",
            "pre-abc-post",
            &mut budget
        ));
        assert_eq!(before - budget.left, 12);
        // Text past the slack is refused, with the budget left alone; text
        // within it is read.
        let mut budget = ReadBack::of(place);
        let big = "a".repeat(10_000);
        assert!(reads_back(
            source,
            (place, span),
            &big,
            &format!("pre{big}post"),
            &mut budget
        ));
        let left = budget.left;
        let too_big = "a".repeat(20_000);
        assert!(!reads_back(
            source,
            (place, span),
            &too_big,
            &format!("pre{too_big}post"),
            &mut budget
        ));
        assert_eq!(budget.left, left);
    }

    /// A fix that starts with a YAML indicator may go in the middle of a
    /// plain scalar: only at the scalar's first byte would it change what
    /// the scalar is. ES|QL's quoting of a reserved word starts with a
    /// backtick.
    #[test]
    fn a_fix_with_an_indicator_goes_in_the_middle_of_a_plain_scalar() {
        let source = format!(
            "{HEAD}response:\n  procedure:\n    searches:\n      - purpose: x\n        system: elastic\n        language: esql\n        query: FROM logs-* METADATA _id | INLINE STATS BY\n"
        );
        let found = diagnostics(&source);
        let d = found
            .iter()
            .find(|d| d.code == codes::ESQL_PARSE_ERROR && d.message.contains("keyword here"))
            .unwrap_or_else(|| panic!("{found:?}"));
        assert_eq!(d.suggestion.as_deref(), Some("`BY`"));
    }

    /// A finding that is not empty keeps one character of width, even where
    /// the engine's end position is clamped back to its start (a column past
    /// the end of a line is the line's end): `start + width` is the least end,
    /// so a finding at byte 2 of `ab` / `cd` takes the line feed after it.
    #[test]
    fn a_finding_past_the_end_of_a_line_keeps_one_character() {
        use super::super::{ReadBack, remap_diagnostic};
        use opentide_core::{LineIndex, Position, Range};
        let source =
            format!("{HEAD}configurations:\n  sentinel:\n    query: |\n      ab\n      cd\n");
        let found = crate::tide::extract_injections(&source);
        let [inj] = found.as_slice() else {
            panic!("{found:?}")
        };
        assert_eq!(&*inj.inner, "ab\ncd");
        let lines = LineIndex::new(&source);
        let inner = LineIndex::new(&inj.inner);
        let remap = |from: (u32, u32), to: (u32, u32)| {
            let d = Diagnostic::error(
                codes::KQL_PARSE_ERROR,
                "x",
                Range {
                    start: Position::new(from.0, from.1),
                    end: Position::new(to.0, to.1),
                },
            );
            let budget = &mut ReadBack::of(inj.place.unwrap());
            let d = remap_diagnostic(&source, (&lines, &inner), inj, d, budget);
            let offset = |p: Position| opentide_core::position_to_offset(&source, p);
            (offset(d.range.start), offset(d.range.end))
        };
        let ab = source.find("ab\n").unwrap();
        let cd = source.find("cd\n").unwrap();
        // Inside a line: as given.
        assert_eq!(remap((0, 0), (0, 2)), (ab, ab + 2));
        // Empty stays empty.
        assert_eq!(remap((0, 2), (0, 2)), (ab + 2, ab + 2));
        // Not empty, but its end is clamped to its start: one byte wide, the
        // line feed. A column well past the line's end is the same.
        assert_eq!(remap((0, 2), (0, 3)), (ab + 2, ab + 3));
        assert_eq!(remap((0, 2), (0, 9)), (ab + 2, ab + 3));
        assert_eq!(remap((1, 0), (1, 2)), (cd, cd + 2));
    }

    /// #3125: a fix in a query inside a list item reads back too (the
    /// re-read scalar keeps its key's column).
    #[test]
    fn a_fix_in_a_list_item_reads_back() {
        let source = format!(
            "{HEAD}response:\n  procedure:\n    searches:\n      - purpose: x\n        system: sentinel\n        query: |\n          DeviceEvents\n          | wher x == 1\n"
        );
        let found = diagnostics(&source);
        let d = found
            .iter()
            .find(|d| d.code == codes::KQL_UNKNOWN_OPERATOR)
            .unwrap_or_else(|| panic!("{found:?}"));
        assert_eq!(d.suggestion.as_deref(), Some("where"));
    }

    /// #3125 (review of #3178): a code action's title and the CLI's `try:`
    /// show the engine's text, not the text written for a quoted scalar.
    #[test]
    fn a_suggestion_shows_the_engines_text() {
        use super::super::shown_suggestion as shown;
        let source = format!(
            "{HEAD}configurations:\n  elastic:\n    type: query\n    language: kuery\n    query: \"message: cannot run\"\n"
        );
        let at = source.find("cannot").unwrap();
        assert_eq!(shown(&source, at, r"\\u006Eot"), r"\u006Eot");
        let single = source.replace('"', "'");
        assert_eq!(shown(&single, at, "it''s"), "it's");
        let plain = source.replace("\"message: cannot run\"", "message:cannot run");
        let at = plain.find("cannot").unwrap();
        assert_eq!(shown(&plain, at, r"\u006Eot"), r"\u006Eot");
        // Outside every query, the text as it is.
        assert_eq!(shown(&source, 0, r"\\x"), r"\\x");
        // A double-quoted value that is not a query reads back too.
        let other = format!("{HEAD}title: \"v\"\n");
        let at = other.find("\"v").unwrap() + 1;
        assert_eq!(shown(&other, at, r"\\x"), r"\x");
    }

    #[test]
    fn elastic_queries_keep_their_platform() {
        let source = "configurations:\n  elastic:\n    type: eql\n    query: >-\n      process where\n      true\n";
        assert_eq!(
            queries(source),
            vec![row(
                "configurations.elastic.query",
                LanguageId::Eql,
                "elastic",
                "process where true"
            )]
        );
    }
}
