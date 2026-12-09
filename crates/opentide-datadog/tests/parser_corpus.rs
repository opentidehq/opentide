//! The parser over every Datadog query of the corpora: the corpus fixtures, Datadog's published
//! queries and their broken twins. The tree holds every byte, no toolkit guard fires on these
//! small inputs (an error is the grammar's), and a valid fixture parses without an error. The
//! published queries' verdicts are `published.rs`'s, each fixture's production the corpus
//! gate's (`opentide-analysis`).

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_datadog::{debug_errors, debug_roundtrip};
use opentide_parse::ErrorKind;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata");

/// `(name, query)` of each corpus fixture: its first line is its `prod:` tag, not the query.
fn fixtures() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(format!("{ROOT}/corpus/datadog")).expect("the corpus") {
        let path = entry.expect("an entry").path();
        let text = std::fs::read_to_string(&path).expect("a file");
        let query = text.lines().skip(1).collect::<Vec<_>>().join("\n");
        out.push((path.display().to_string(), query));
    }
    out.sort();
    out
}

/// The queries of a JSON Lines file of `conformance/external/datadog/`.
fn jsonl(name: &str) -> Vec<String> {
    let text = std::fs::read_to_string(format!("{ROOT}/conformance/external/datadog/{name}"))
        .expect("a JSON Lines file");
    text.lines()
        .map(|line| {
            let row: serde_json::Value = serde_json::from_str(line).expect("JSON");
            row["query"].as_str().expect("a query").to_owned()
        })
        .collect()
}

/// Every query of the corpora, each with a name for a failure's message.
fn every_query() -> Vec<(String, String)> {
    let mut out = fixtures();
    let published = jsonl("published.jsonl");
    assert_eq!(published.len(), 2_895);
    let broken = jsonl("broken.jsonl");
    assert!(!broken.is_empty());
    out.extend(
        published
            .into_iter()
            .chain(broken)
            .map(|query| (format!("{query:?}"), query)),
    );
    out
}

#[test]
fn the_tree_holds_every_byte_of_every_query() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    for (name, query) in every_query() {
        let (text, _) = debug_roundtrip(&query);
        assert_eq!(text, query, "{name}");
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}

#[test]
fn no_guard_fires_on_the_corpora() {
    for (name, query) in every_query() {
        let errors = debug_errors(&query);
        assert!(
            errors.iter().all(|e| e.kind == ErrorKind::Syntax),
            "{name}: {errors:?}"
        );
    }
}

#[test]
fn a_valid_fixture_parses_without_an_error() {
    let fixtures = fixtures();
    assert!(fixtures.len() >= 44, "found {} fixtures", fixtures.len());
    for (name, query) in fixtures {
        if name.contains("__valid") {
            let errors = debug_errors(&query);
            assert!(errors.is_empty(), "{name}: {errors:?}");
        }
    }
}
