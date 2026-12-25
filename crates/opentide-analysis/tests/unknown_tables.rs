//! A table the Sentinel catalog does not list is a warning, never an error: the
//! engine cannot see the workspace's tables (#111). The Azure Monitor and
//! Defender XDR tables are known (#113).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{AnalyzeRequest, MemoryWorkspace, analyze};
use opentide_core::{Diagnostic, LanguageId, Severity, codes};
use std::path::PathBuf;

fn read(name: &str) -> String {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    std::fs::read_to_string(root.join("crates/testdata/conformance/tables").join(name)).unwrap()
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

fn unknown_tables(diagnostics: &[Diagnostic], source: &str) -> Vec<(String, Severity)> {
    diagnostics
        .iter()
        .filter(|d| d.code == codes::KQL_UNKNOWN_TABLE)
        .map(|d| {
            let line = source.lines().nth(d.range.start.line as usize).unwrap();
            let start = d.range.start.character as usize;
            let name: String = line[start..]
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            (name, d.severity)
        })
        .collect()
}

#[test]
fn raw_kql_file_warns_on_tables_the_catalog_does_not_list() {
    let source = read("unknown-tables.kql");
    let found = diagnostics(LanguageId::Kql, "unknown-tables.kql", source.clone());
    assert!(
        found.iter().all(|d| d.severity != Severity::Error),
        "{found:?}"
    );
    assert_eq!(
        unknown_tables(&found, &source),
        vec![
            ("MyCustomLog_CL".into(), Severity::Warning),
            ("VendorFirewallEvents".into(), Severity::Warning),
        ]
    );
}

#[test]
fn tide_query_block_warns_of_unknown_tables_and_a_near_miss_of_a_known_one() {
    let source = read("unknown-tables.rule.yaml");
    let found = diagnostics(
        LanguageId::TideYaml,
        "unknown-tables.rule.yaml",
        source.clone(),
    );
    // The fixture's detection model is not in the workspace; only the query matters here.
    // The unknown tables stay warnings; `SigninLog`, one edit from `SigninLogs`,
    // has a code of its own, a warning too while the workspace declares nothing.
    assert_eq!(
        unknown_tables(&found, &source),
        vec![
            ("MyCustomLog_CL".into(), Severity::Warning),
            ("VendorFirewallEvents".into(), Severity::Warning),
        ]
    );
    let near: Vec<_> = found
        .iter()
        .filter(|d| d.code == codes::KQL_TABLE_MISSPELT)
        .collect();
    assert_eq!(near.len(), 1, "{found:?}");
    let misspelt = near[0];
    assert_eq!(misspelt.severity, Severity::Warning);
    assert_eq!(misspelt.suggestion.as_deref(), Some("SigninLogs"));
    assert_eq!(
        misspelt.message,
        "'SigninLog' is not a table opentide knows; did you mean 'SigninLogs'? If the workspace \
         holds a table or a function of that name, declare it in visibility.toml"
    );
}
