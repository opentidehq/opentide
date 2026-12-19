//! The lexer over every S1QL query of the corpora: the corpus fixtures, the queries the tests
//! share (`support/queries.rs`) and their broken twins. Its lexemes tile each query, and a valid
//! fixture has no error token. The million-character tokens on a 1 MB stack are
//! `parser_depth.rs`'s.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_s1ql::{SyntaxKind as K, debug_lex};

#[path = "support/queries.rs"]
mod queries;

const CORPUS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata/corpus/s1ql");

/// `(name, query)` of each corpus fixture: its first line is its `prod:` tag, not the query.
fn fixtures() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(CORPUS).expect("the corpus") {
        let path = entry.expect("an entry").path();
        let text = std::fs::read_to_string(&path).expect("a file");
        let query = text.lines().skip(1).collect::<Vec<_>>().join("\n");
        out.push((path.display().to_string(), query));
    }
    out.sort();
    out
}

/// Asserts that the lexemes of `source` tile it: each starts where the last ended, and together
/// they are its text. The kinds of the lexemes.
fn tiles(source: &str, what: &str) -> Vec<K> {
    let lexemes = debug_lex(source);
    let mut at = 0;
    for (_, range) in &lexemes {
        assert_eq!(range.start, at, "{what}: a gap or an overlap at byte {at}");
        assert!(
            range.end > range.start,
            "{what}: an empty lexeme at byte {at}"
        );
        at = range.end;
    }
    assert_eq!(at, source.len(), "{what}: the lexemes stop at byte {at}");
    lexemes.into_iter().map(|(k, _)| k).collect()
}

#[test]
fn lexemes_tile_every_fixture_and_a_valid_one_has_no_error_token() {
    let fixtures = fixtures();
    assert!(fixtures.len() >= 34, "found {} fixtures", fixtures.len());
    for (name, query) in fixtures {
        let kinds = tiles(&query, &name);
        assert!(
            name.contains("__invalid") || !kinds.contains(&K::ERROR_TOKEN),
            "{name}: an error token"
        );
    }
}

#[test]
fn lexemes_tile_every_shared_query_and_broken_twin() {
    for query in queries::VALID.iter().chain(queries::BROKEN) {
        tiles(query, &format!("{query:?}"));
    }
}

#[test]
fn a_valid_shared_query_has_no_error_token() {
    for query in queries::VALID {
        let kinds = tiles(query, query);
        assert!(!kinds.contains(&K::ERROR_TOKEN), "{query:?}: {kinds:?}");
    }
}
