//! SentinelOne's public STAR rule bodies (`crates/testdata/conformance/external/s1ql/`, the MIT
//! licensed `Sentinel-One/detection-as-code`, sources in its `SOURCES.md`), each unmodified, and
//! a `.broken.s1ql` twin of each with one injected fault, whose expected code `FAULTS.toml`
//! names.
//!
//! Every public body is free of errors, and of warnings but the reasoned exceptions below; a
//! correlation sub-query is also held to the two checks Tide runs on it only
//! (`s1ql_subquery_too_long`, `s1ql_subquery_leading_not`). Every twin reports its fault's code
//! as an error or warning, and a twin that does not parse reports that alone.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{LanguageId, QueryPosition, QueryRequest, Severity, analyze_query_at};
use opentide_core::Diagnostic;

const DIR: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../testdata/conformance/external/s1ql"
);

/// The findings of `text` as a `sentinel_one` rule body is checked (`validate query --position
/// rule`).
fn rule(text: &str) -> Vec<Diagnostic> {
    analyze_query_at(
        &QueryRequest::new(LanguageId::S1ql, text).with_platform(Some("sentinel_one")),
        QueryPosition::Rule,
    )
}

fn read(name: &str) -> String {
    std::fs::read_to_string(format!("{DIR}/{name}")).expect(name)
}

/// `(file, fault, code)` of each body of `FAULTS.toml`.
fn faults() -> Vec<(String, String, String)> {
    let text = read("FAULTS.toml");
    let faults: toml::Value = toml::from_str(&text).expect("FAULTS.toml is TOML");
    faults["body"]
        .as_array()
        .expect("[[body]]")
        .iter()
        .map(|b| {
            let field = |key: &str| b[key].as_str().expect("a string").to_owned();
            (field("file"), field("fault"), field("code"))
        })
        .collect()
}

/// Every body of the directory: the files that are not twins.
fn bodies() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(DIR)
        .expect("the directory")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .filter(|name| {
            std::path::Path::new(name)
                .extension()
                .is_some_and(|extension| extension == "s1ql")
                && !name.contains(".broken.")
        })
        .collect();
    names.sort();
    names
}

fn is_sub_query(name: &str) -> bool {
    name.contains("-subquery-")
}

#[test]
fn every_public_body_is_clean() {
    let bodies = bodies();
    assert_eq!(bodies.len(), 12, "{bodies:?}");
    for name in &bodies {
        let found: Vec<(String, String)> = rule(&read(name))
            .into_iter()
            .map(|d| (d.code, d.message))
            .collect();
        assert!(found.is_empty(), "{name}: {found:?}");
    }
}

/// The checks Tide adds to a correlation sub-query find nothing in the public ones.
#[test]
fn every_public_sub_query_is_clean_as_a_sub_query() {
    let mut checked = 0;
    for name in bodies().iter().filter(|name| is_sub_query(name)) {
        let found: Vec<String> =
            opentide_s1ql::analyze_with(&read(name), &opentide_s1ql::Context::SUB_QUERY)
                .diagnostics
                .into_iter()
                .map(|d| d.code)
                .collect();
        assert!(found.is_empty(), "{name}: {found:?}");
        checked += 1;
    }
    assert_eq!(checked, 7);
}

#[test]
fn every_body_has_a_twin_and_a_fault() {
    let faults = faults();
    let bodies = bodies();
    assert_eq!(
        faults
            .iter()
            .map(|(file, ..)| file.clone())
            .collect::<Vec<_>>()
            .len(),
        bodies.len()
    );
    for name in &bodies {
        assert!(
            faults.iter().any(|(file, ..)| file == name),
            "{name} has no entry in FAULTS.toml"
        );
        let twin = name.replace(".s1ql", ".broken.s1ql");
        assert_ne!(read(&twin), read(name), "{twin} is its body");
    }
}

#[test]
fn every_broken_twin_reports_its_fault() {
    for (file, fault, code) in faults() {
        let twin = file.replace(".s1ql", ".broken.s1ql");
        let found = rule(&read(&twin));
        assert!(
            found
                .iter()
                .any(|d| d.code == code && d.severity != Severity::Hint),
            "{twin} ({fault}): wanted {code}, got {:?}",
            found.iter().map(|d| &d.code).collect::<Vec<_>>()
        );
        if code == "s1ql_parse_error" || code == "s1ql_pipe_in_rule" {
            // A query that does not parse gets its one syntax finding and nothing else.
            assert_eq!(found.len(), 1, "{twin} ({fault}): {found:?}");
        }
    }
}
