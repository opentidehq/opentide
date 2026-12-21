//! CIM data model checks on SPL (#115): a near miss of a CIM field or data
//! model is an error with a suggestion; a field a site adds, and every field
//! after `drop_dm_object_name`, is not.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{AnalyzeRequest, MemoryWorkspace, analyze, analyze_queries};
use opentide_core::{Diagnostic, LanguageId, Severity, codes};
use std::path::PathBuf;

fn read(name: &str) -> String {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    std::fs::read_to_string(root.join("crates/testdata/conformance/cim").join(name)).unwrap()
}

fn diagnostics(language: LanguageId, uri: &str, text: String) -> Vec<Diagnostic> {
    let host = MemoryWorkspace {
        files: vec![(uri.into(), text.clone())],
    };
    analyze(
        &host,
        AnalyzeRequest {
            uri: uri.into(),
            language,
            text,
        },
    )
    .diagnostics
}

/// `(code, text under the range, suggestion)` for the CIM codes.
fn cim(diagnostics: &[Diagnostic], source: &str) -> Vec<(String, String, Option<String>)> {
    diagnostics
        .iter()
        .filter(|d| {
            d.code == codes::SPL_UNKNOWN_DATAMODEL || d.code == codes::SPL_UNKNOWN_DATAMODEL_FIELD
        })
        .map(|d| {
            assert_eq!(d.severity, Severity::Error, "{d:?}");
            assert_eq!(d.range.start.line, d.range.end.line);
            let line = source.lines().nth(d.range.start.line as usize).unwrap();
            let text =
                line[d.range.start.character as usize..d.range.end.character as usize].to_string();
            (d.code.clone(), text, d.suggestion.clone())
        })
        .collect()
}

#[test]
fn raw_spl_reports_near_misses_only() {
    let source = read("datamodel-fields.spl");
    let found = diagnostics(LanguageId::Spl, "datamodel-fields.spl", source.clone());
    assert_eq!(
        cim(&found, &source),
        vec![
            (
                codes::SPL_UNKNOWN_DATAMODEL_FIELD.to_string(),
                "Processes.proces_name".to_string(),
                Some("Processes.process_name".to_string()),
            ),
            (
                codes::SPL_UNKNOWN_DATAMODEL.to_string(),
                "Endpont.Processes".to_string(),
                Some("Endpoint.Processes".to_string()),
            ),
        ]
    );
}

#[test]
fn acceptance_examples_from_the_issue() {
    let typo = "| tstats count from datamodel=Endpoint.Processes by Processes.proces_name";
    let found = diagnostics(LanguageId::Spl, "a.spl", typo.into());
    assert_eq!(
        cim(&found, typo),
        vec![(
            codes::SPL_UNKNOWN_DATAMODEL_FIELD.to_string(),
            "Processes.proces_name".to_string(),
            Some("Processes.process_name".to_string()),
        )]
    );
    let dropped = "| tstats count from datamodel=Endpoint.Processes by Processes.process_name | `drop_dm_object_name(Processes)` | table process_name";
    let found = diagnostics(LanguageId::Spl, "b.spl", dropped.into());
    assert!(cim(&found, dropped).is_empty(), "{found:?}");
}

#[test]
fn a_splunk_audit_field_typo_is_an_error_and_an_incomplete_es_model_is_not_checked() {
    let typo =
        "| tstats count from datamodel=Splunk_Audit.Search_Activity by Search_Activity.search_typ";
    let found = diagnostics(LanguageId::Spl, "audit.spl", typo.into());
    assert_eq!(
        cim(&found, typo),
        vec![(
            codes::SPL_UNKNOWN_DATAMODEL_FIELD.to_string(),
            "Search_Activity.search_typ".to_string(),
            Some("Search_Activity.search_type".to_string()),
        )]
    );
    // Enterprise Security's Notable_Events field list is incomplete: never checked.
    let es = "| tstats count from datamodel=Incident_Management.Notable_Events by Notable_Events.anything_at_all";
    let found = diagnostics(LanguageId::Spl, "es.spl", es.into());
    assert!(cim(&found, es).is_empty(), "{found:?}");
}

#[test]
fn tide_splunk_query_block_reports_the_field_in_object_coordinates() {
    let source = read("datamodel-fields.rule.yaml");
    let found = diagnostics(
        LanguageId::TideYaml,
        "datamodel-fields.rule.yaml",
        source.clone(),
    );
    assert_eq!(
        cim(&found, &source),
        vec![(
            codes::SPL_UNKNOWN_DATAMODEL_FIELD.to_string(),
            "Processes.proces_name".to_string(),
            Some("Processes.process_name".to_string()),
        )]
    );
    let host = MemoryWorkspace { files: Vec::new() };
    let reports = analyze_queries(&host, &source);
    let splunk = reports
        .iter()
        .find(|r| r.language == LanguageId::Spl)
        .expect("the splunk query is analyzed");
    assert_eq!(splunk.field_path, ["configurations", "splunk", "query"]);
    assert!(
        splunk
            .diagnostics
            .iter()
            .any(|d| d.code == codes::SPL_UNKNOWN_DATAMODEL_FIELD)
    );
}

/// `(code, text under the range, suggestion, severity)` of the findings of `code`.
fn findings(
    diagnostics: &[Diagnostic],
    source: &str,
    code: &str,
) -> Vec<(String, Option<String>, Severity)> {
    diagnostics
        .iter()
        .filter(|d| d.code == code)
        .map(|d| {
            let line = source.lines().nth(d.range.start.line as usize).unwrap();
            let text =
                line[d.range.start.character as usize..d.range.end.character as usize].to_string();
            (text, d.suggestion.clone(), d.severity)
        })
        .collect()
}

#[test]
fn an_unexpected_cim_value_is_a_hint_and_never_a_warning() {
    let source = "| tstats count from datamodel=Authentication where Authentication.action=sucess by Authentication.user";
    let found = diagnostics(LanguageId::Spl, "a.spl", source.into());
    assert_eq!(
        findings(&found, source, codes::SPL_DATAMODEL_VALUE),
        vec![(
            "sucess".to_string(),
            Some("success".to_string()),
            Severity::Hint
        )]
    );
    // The values are completions first: a listed one, in any case, says nothing.
    let source = "| tstats count from datamodel=Authentication where Authentication.action=Success";
    let found = diagnostics(LanguageId::Spl, "b.spl", source.into());
    assert!(findings(&found, source, codes::SPL_DATAMODEL_VALUE).is_empty());
    assert!(
        found
            .iter()
            .all(|d| d.severity == Severity::Hint || d.code != codes::SPL_DATAMODEL_VALUE),
        "{found:?}"
    );
}

#[test]
fn a_tag_scoped_search_warns_about_a_near_miss_of_the_datasets_fields() {
    let source = "index=win tag=authentication action=failure reason_idd=4 | stats count by user";
    let found = diagnostics(LanguageId::Spl, "a.spl", source.into());
    assert_eq!(
        findings(&found, source, codes::SPL_UNKNOWN_DATAMODEL_FIELD),
        vec![(
            "reason_idd".to_string(),
            Some("reason_id".to_string()),
            Severity::Warning
        )]
    );
    // A field a stage created is the search's own.
    let source = "tag=authentication | eval reason_idd=1 | search reason_idd=4";
    let found = diagnostics(LanguageId::Spl, "b.spl", source.into());
    assert!(findings(&found, source, codes::SPL_UNKNOWN_DATAMODEL_FIELD).is_empty());
    // A raw search without a CIM tag is nobody's dataset.
    let source = "index=win reason_idd=4";
    let found = diagnostics(LanguageId::Spl, "c.spl", source.into());
    assert!(findings(&found, source, codes::SPL_UNKNOWN_DATAMODEL_FIELD).is_empty());
}

#[test]
fn tide_splunk_query_block_reports_the_tag_scoped_field() {
    let source = read("datamodel-fields.rule.yaml").replace(
        "      | tstats count from datamodel=Endpoint.Processes\n        where Processes.process_name=\"cmd.exe\"\n        by Processes.dest Processes.proces_name\n      | `drop_dm_object_name(Processes)`\n      | table dest process_name\n",
        "      tag=process tag=report process_nam=\"cmd.exe\"\n      | stats count by dest\n",
    );
    assert!(source.contains("tag=process"), "{source}");
    let found = diagnostics(LanguageId::TideYaml, "tag-scoped.rule.yaml", source.clone());
    assert_eq!(
        findings(&found, &source, codes::SPL_UNKNOWN_DATAMODEL_FIELD),
        vec![(
            "process_nam".to_string(),
            Some("process_name".to_string()),
            Severity::Warning
        )]
    );
}
