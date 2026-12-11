//! The Sysdig conformance gate (#3454): hand-written rules in Sysdig's shape,
//! one or more per source Sysdig runs custom rules on, in
//! `crates/testdata/conformance/sysdig/`.
//!
//! - Every rule under `valid/` has no finding of any kind: its condition, its
//!   output and its block are checked as `lint` checks them (the object's own
//!   analysis and [`analyze_blocks`]), against the Sysdig profile of its
//!   source.
//! - Every rule under `invalid/` names the code it must raise in its first
//!   line (`Expected code: falco_unknown_field.`), and raises it as its only
//!   error code;
//!   or, for a name the tenant could define (a misspelt macro), a warning
//!   with its suggestion (`Expected warning: falco_unknown_macro
//!   (spawned_process).`), until a tenant snapshot makes it an error (#3493).
//!
//! The rules are written by hand: none is Sysdig's own rule text.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{
    AnalyzeRequest, Diagnostic, LanguageId, MemoryWorkspace, Severity, analyze, analyze_blocks,
};
use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

/// Every source a custom rule may name (`opentide_core::sysdig`).
const SOURCES: [&str; 10] = [
    "syscall",
    "k8s_audit",
    "awscloudtrail",
    "okta",
    "github",
    "guardduty",
    "azure_entra",
    "azure_platformlogs",
    "gcp_auditlog",
    "windows",
];

fn corpus(kind: &str) -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/sysdig")
        .join(kind);
    let mut out: Vec<(String, String)> = fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "yaml"))
        .map(|p| {
            (
                format!("{kind}/{}", p.file_name().unwrap().to_string_lossy()),
                fs::read_to_string(&p).unwrap(),
            )
        })
        .collect();
    out.sort();
    out
}

/// Every finding `lint` reports for the object: its own analysis and its
/// Sysdig block's.
fn findings(path: &str, text: &str) -> Vec<Diagnostic> {
    let host = MemoryWorkspace {
        files: vec![(path.into(), text.into())],
    };
    analyze(
        &host,
        AnalyzeRequest {
            uri: path.into(),
            language: LanguageId::TideYaml,
            text: text.into(),
        },
    )
    .diagnostics
    .into_iter()
    .chain(analyze_blocks(&host, text))
    .collect()
}

/// The block's `source`.
fn source_of(text: &str) -> String {
    text.lines()
        .find_map(|l| l.trim().strip_prefix("source: "))
        .unwrap()
        .to_string()
}

#[test]
fn every_valid_rule_has_no_finding() {
    let rules = corpus("valid");
    assert!(!rules.is_empty());
    for (path, text) in rules {
        let found: Vec<String> = findings(&path, &text)
            .into_iter()
            .map(|d| format!("{}: {}", d.code, d.message))
            .collect();
        assert!(found.is_empty(), "{path}: {found:?}");
    }
}

#[test]
fn every_invalid_rule_raises_the_error_it_names() {
    let rules = corpus("invalid");
    assert!(!rules.is_empty());
    for (path, text) in rules {
        let first = text.lines().next().unwrap();
        if let Some((_, rest)) = first.split_once("Expected warning: ") {
            // `code (suggestion).`: a fault the tenant could define away.
            let (code, suggestion) = rest
                .trim_end_matches(").")
                .split_once(" (")
                .unwrap_or_else(|| panic!("{path}: no `code (suggestion)`"));
            let found = findings(&path, &text);
            assert!(
                found.iter().any(|d| d.code == code
                    && d.severity == Severity::Warning
                    && d.suggestion.as_deref() == Some(suggestion)),
                "{path}: expected a warning {code} suggesting {suggestion}, found {:?}",
                found
                    .iter()
                    .map(|d| (&d.code, d.severity, &d.suggestion))
                    .collect::<Vec<_>>()
            );
            continue;
        }
        let expected = first
            .split_once("Expected code: ")
            .map(|(_, c)| c.trim_end_matches('.'))
            .unwrap_or_else(|| panic!("{path}: the first line names no expected code"));
        let found = findings(&path, &text);
        // Exactly that error: an unrelated one does not hide behind it.
        let errors: BTreeSet<&str> = found
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            errors == BTreeSet::from([expected]),
            "{path}: expected only the error {expected}, found {:?}",
            found
                .iter()
                .map(|d| (&d.code, d.severity, &d.message))
                .collect::<Vec<_>>()
        );
    }
}

/// The gate covers every source a custom rule may name, valid and invalid.
#[test]
fn every_custom_source_has_a_valid_rule_and_every_checked_one_a_typo() {
    let valid: BTreeSet<String> = corpus("valid").iter().map(|(_, t)| source_of(t)).collect();
    let invalid: BTreeSet<String> = corpus("invalid")
        .iter()
        .map(|(_, t)| source_of(t))
        .collect();
    for source in SOURCES {
        assert!(valid.contains(source), "no valid rule for {source}");
    }
    // azure_platformlogs and gcp_auditlog take fields Sysdig's reference
    // pages name beyond what the tenant serves, and Sysdig accepts names
    // neither lists (`gcp.resourceType`): a typo there is not provably one.
    for source in SOURCES
        .iter()
        .filter(|s| !matches!(**s, "azure_platformlogs" | "gcp_auditlog"))
    {
        assert!(invalid.contains(*source), "no invalid rule for {source}");
    }
    // The registry and this list agree.
    let custom: BTreeSet<&str> = opentide_core::sysdig::SOURCES
        .iter()
        .filter(|s| s.custom_rules)
        .map(|s| s.name)
        .collect();
    assert_eq!(custom, SOURCES.into_iter().collect());
}
