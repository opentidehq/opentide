//! The lexer over every Datadog query of the corpora: the corpus fixtures, Datadog's published
//! queries and their broken twins. Its lexemes tile each query, and a valid fixture has no error
//! token. The million-character tokens on a 1 MB stack are `parser_depth.rs`'s.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_datadog::{SyntaxKind as K, debug_lex};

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

/// Asserts that the lexemes of `source` tile it: each starts where the last ended, and together
/// they are its text. The number of error tokens.
fn tiles(source: &str, what: &str) -> usize {
    let lexemes = debug_lex(source);
    let mut at = 0;
    let mut errors = 0;
    for (kind, range) in &lexemes {
        assert_eq!(range.start, at, "{what}: a gap or an overlap at byte {at}");
        assert!(
            range.end > range.start,
            "{what}: an empty lexeme at byte {at}"
        );
        at = range.end;
        if *kind == K::ERROR_TOKEN {
            errors += 1;
        }
    }
    assert_eq!(at, source.len(), "{what}: the lexemes stop at byte {at}");
    errors
}

#[test]
fn lexemes_tile_every_fixture_and_a_valid_one_has_no_error_token() {
    let fixtures = fixtures();
    assert!(fixtures.len() >= 44, "found {} fixtures", fixtures.len());
    for (name, query) in fixtures {
        let errors = tiles(&query, &name);
        assert!(
            name.contains("__invalid") || errors == 0,
            "{name}: {errors} error tokens"
        );
    }
}

#[test]
fn lexemes_tile_every_published_query_and_broken_twin() {
    let published = jsonl("published.jsonl");
    assert_eq!(published.len(), 2_895);
    let broken = jsonl("broken.jsonl");
    assert!(!broken.is_empty());
    for query in published.iter().chain(&broken) {
        tiles(query, &format!("{query:?}"));
    }
}
