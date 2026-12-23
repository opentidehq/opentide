//! The query inside ES|QL's `KQL("…")` and `QSTR("…")` in an Elastic rule (#4475): its findings
//! at their place in the YAML, and ECS fields for hover and completion inside the string.

use opentide_analysis::{
    AnalyzeRequest, Diagnostic, LanguageId, MemoryWorkspace, Severity, analyze, codes, completions,
    hover,
};

const PATH: &str = "/w/objects/rules/esql.yaml";

fn rule(query: &str) -> String {
    format!(
        "name: Elastic\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000000ec\n  schema: rule::1.1\nconfigurations:\n  elastic:\n    type: esql\n    language: esql\n    query: {query}\n"
    )
}

fn host(text: &str) -> MemoryWorkspace {
    MemoryWorkspace {
        files: vec![(PATH.into(), text.into())],
    }
}

fn found(text: &str, code: &str) -> Vec<Diagnostic> {
    analyze(
        &host(text),
        AnalyzeRequest {
            uri: PATH.into(),
            language: LanguageId::TideYaml,
            text: text.into(),
        },
    )
    .diagnostics
    .into_iter()
    .filter(|d| d.code == code)
    .collect()
}

fn text_at<'t>(text: &'t str, d: &Diagnostic) -> &'t str {
    let at = |p| opentide_core::position_to_offset(text, p);
    text.get(at(d.range.start)..at(d.range.end))
        .unwrap_or_default()
}

/// Through a block scalar, and through a double-quoted one whose escapes are YAML's over ES|QL's.
#[test]
fn a_finding_lands_at_its_place_in_the_yaml() {
    for query in [
        "|\n      FROM logs-* METADATA _id\n      | WHERE KQL(\"\"\"host.name:\"é\" and source.ip:foo\"\"\")",
        "|\n      FROM logs-* METADATA _id\n      | WHERE KQL(\"host.name:\\\"é\\\" and source.ip:foo\")",
        "\"FROM logs-* METADATA _id | WHERE KQL(\\\"host.name:\\\\\\\"é\\\\\\\" and source.ip:foo\\\")\"",
    ] {
        let text = rule(query);
        let d = found(&text, codes::ECS_TYPE_MISMATCH);
        assert_eq!(d.len(), 1, "{text}\n{d:?}");
        assert_eq!(d[0].severity, Severity::Error);
        assert_eq!(text_at(&text, &d[0]), "foo", "{text}");
    }
    let text = rule("FROM logs-* METADATA _id | WHERE KQL(\"a:1 and (b:2\")");
    assert_eq!(found(&text, codes::KUERY_PARSE_ERROR).len(), 1);
    let text = rule("FROM logs-* METADATA _id | WHERE QSTR(\"a:1 AND (b:2\")");
    assert!(!found(&text, codes::LUCENE_PARSE_ERROR).is_empty());
}

#[test]
fn hover_and_completion_know_the_fields_inside_the_string() {
    let labels = |text: &str, at: usize| -> Vec<String> {
        completions(&host(text), LanguageId::TideYaml, text, at)
            .into_iter()
            .map(|i| i.label)
            .collect()
    };
    for function in ["KQL", "QSTR"] {
        let text = rule(&format!(
            "|\n      FROM logs-*\n      | WHERE {function}(\"process.name:x and host.na\")"
        ));
        let at = text.find("process.name").unwrap() + 3;
        let docs = hover(&host(&text), LanguageId::TideYaml, &text, at).expect("hover");
        assert!(docs.contains("process.name"), "{docs}");

        let at = text.find("host.na").unwrap() + "host.na".len();
        let found = labels(&text, at);
        assert!(found.contains(&"host.name".to_owned()), "{found:?}");
        // An ES|QL function is no part of the inner query.
        assert!(!found.contains(&"CIDR_MATCH".to_owned()), "{found:?}");
        // The allowed values of a field, with no quotes that would end the string.
        let text = text.replace("host.na", "event.outcome:");
        let at = text.find("outcome:").unwrap() + "outcome:".len();
        assert!(labels(&text, at).contains(&"success".to_owned()));
        // Outside the string, ES|QL's own names.
        let at = text.find(function).unwrap();
        assert!(labels(&text, at).contains(&"CIDR_MATCH".to_owned()));
    }
}
