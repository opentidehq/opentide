//! Fields a workspace declares for Graylog in `visibility.toml` (#4143): a
//! declared field is never a `graylog_schema_field` near miss, and its type
//! decides `graylog_analyzed_field`. Each case runs through the public
//! analysis entries, a query file under `--platform graylog` and a Tide YAML
//! rule's Graylog block, with the catalog entered on the test's thread.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{
    AnalyzeRequest, Catalog, MemoryWorkspace, QueryRequest, analyze, analyze_query, enter_catalog,
};
use opentide_core::{LanguageId, codes};

const GRAYLOG: &str = r#"[[logsources]]
name = "Firewall"
description = "Perimeter firewall."
system = "graylog"

[logsources.columns]
soruce_ip = { type = "ip", description = "The sender, as the firewall spells it" }
fw_note = { type = "text" }
"#;
/// The same field on a log source of another platform.
const SENTINEL: &str = r#"[[logsources]]
name = "Firewall_CL"
description = "x"
system = "sentinel"

[logsources.columns]
soruce_ip = { type = "string" }
"#;

fn rule(query: &str) -> String {
    format!(
        r#"name: Graylog declared fields

metadata:
  uuid: 00000000-0000-4000-8003-000000004143
  schema: rule::1.0
  version: 1
  created: "2026-01-01"
  modified: "2026-01-02"
  tlp: clear
  author: Detection Engineering
description: |
  A Graylog filter on a field a workspace declares.
status: STAGING
severity: Medium
response:
  alert_severity: Medium
configurations:
  graylog:
    enabled: true
    schema: platform::graylog::1.0
    status: STAGING
    streams: firewall
    query: '{query}'
"#
    )
}

/// `(code, message)` of the findings with `code` in a query file.
fn in_query_file(query: &str, code: &str) -> Vec<String> {
    analyze_query(&QueryRequest::new(LanguageId::Lucene, query).with_platform(Some("graylog")))
        .into_iter()
        .filter(|d| d.code == code)
        .map(|d| d.message)
        .collect()
}

/// The same, in the Graylog block of a Tide YAML rule.
fn in_rule(query: &str, code: &str) -> Vec<String> {
    let text = rule(query);
    let uri = "rule.yaml";
    let host = MemoryWorkspace {
        files: vec![(uri.into(), text.clone())],
    };
    analyze(
        &host,
        AnalyzeRequest {
            uri: uri.into(),
            language: LanguageId::TideYaml,
            text,
        },
    )
    .diagnostics
    .into_iter()
    .filter(|d| d.code == code)
    .map(|d| d.message)
    .collect()
}

fn catalog(visibility: Option<&str>) -> opentide_analysis::CatalogScope {
    enter_catalog(&Catalog {
        visibility: visibility.map(str::to_string),
        ..Catalog::default()
    })
    .unwrap()
}

const NEAR_MISS: &str = "`soruce_ip` is not a field of the Graylog Schema; did you mean `source_ip`? A field the schema lacks matches nothing unless the messages hold it";
const ANALYSED: &str = "`fw_note` is analysed (tokenised and lower-cased), so a regex on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes";

#[test]
fn a_workspace_without_the_declaration_gets_the_near_miss_warning() {
    for visibility in [None, Some(SENTINEL)] {
        let _scope = catalog(visibility);
        assert_eq!(
            in_query_file("soruce_ip:1.1.1.1", codes::GRAYLOG_SCHEMA_FIELD),
            [NEAR_MISS]
        );
        assert_eq!(
            in_rule("soruce_ip:1.1.1.1", codes::GRAYLOG_SCHEMA_FIELD),
            [NEAR_MISS]
        );
        assert!(in_query_file("fw_note:/a.*/", codes::GRAYLOG_ANALYZED_FIELD).is_empty());
    }
}

#[test]
fn a_declared_graylog_field_silences_the_warning_in_a_query_and_in_a_rule() {
    let _scope = catalog(Some(GRAYLOG));
    assert!(in_query_file("soruce_ip:1.1.1.1", codes::GRAYLOG_SCHEMA_FIELD).is_empty());
    assert!(in_rule("soruce_ip:1.1.1.1", codes::GRAYLOG_SCHEMA_FIELD).is_empty());
    // Only what is declared: another near miss still warns.
    assert_eq!(
        in_query_file("soruce_ip:1 AND user_nmae:a", codes::GRAYLOG_SCHEMA_FIELD).len(),
        1
    );
    // The declared type: `text` is analysed.
    assert_eq!(
        in_query_file("fw_note:/a.*/", codes::GRAYLOG_ANALYZED_FIELD),
        [ANALYSED]
    );
    assert_eq!(
        in_rule("fw_note:/a.*/", codes::GRAYLOG_ANALYZED_FIELD),
        [ANALYSED]
    );
}
