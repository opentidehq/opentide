//! The parser over every S1QL query of the corpora: the corpus fixtures, the queries the tests
//! share and their broken twins. The tree holds every byte, no toolkit guard fires on these
//! small inputs (an error is the grammar's), a valid fixture and a valid query parse without an
//! error and a broken one has at least one. Each fixture's production is the corpus gate's
//! (`opentide-analysis`).

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_parse::ErrorKind;
use opentide_s1ql::{debug_errors, debug_roundtrip};

#[path = "support/queries.rs"]
mod queries;

const CORPUS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata/corpus/s1ql");

/// `(file name, query)` of each corpus fixture: its first line is its `prod:` tag, not the query.
/// The file's name alone, never its path, whose separator is `\\` on Windows (#4123).
fn fixtures() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(CORPUS).expect("the corpus") {
        let entry = entry.expect("an entry");
        let text = std::fs::read_to_string(entry.path()).expect("a file");
        let query = text.lines().skip(1).collect::<Vec<_>>().join("\n");
        out.push((entry.file_name().to_string_lossy().into_owned(), query));
    }
    out.sort();
    out
}

/// Every query of the corpora, each with a name for a failure's message.
fn every_query() -> Vec<(String, String)> {
    let mut out = fixtures();
    out.extend(
        queries::VALID
            .iter()
            .chain(queries::BROKEN)
            .map(|q| (format!("{q:?}"), (*q).to_owned())),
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
fn a_valid_fixture_parses_without_an_error_and_an_invalid_one_has_one() {
    let fixtures = fixtures();
    assert!(fixtures.len() >= 34, "found {} fixtures", fixtures.len());
    for (name, query) in fixtures {
        let errors = debug_errors(&query);
        if name.contains("__valid") {
            assert!(errors.is_empty(), "{name}: {errors:?}");
        } else {
            assert!(!errors.is_empty(), "{name}: parsed without an error");
        }
    }
}

#[test]
fn a_shared_query_parses_or_not_as_its_list_says() {
    for query in queries::VALID {
        let errors = debug_errors(query);
        assert!(errors.is_empty(), "{query:?}: {errors:?}");
    }
    for query in queries::BROKEN {
        assert!(!debug_errors(query).is_empty(), "{query:?} parsed");
    }
}

/// Invalid fixtures of a production that is one token (or whose fault is a lexical one): the
/// node cannot hold the error, which falls in the node around it.
const UNLOCATED: &[(&str, &str)] = &[
    (
        "all_fields__invalid.s1ql",
        "a pipe ends the query: the error is the pipe's, in the root",
    ),
    (
        "literal__invalid.s1ql",
        "an unterminated string is an error token of the lexer",
    ),
    (
        "regex_shorthand__invalid.s1ql",
        "an unterminated `$\"` is error tokens of the lexer",
    ),
    (
        "shortcut_field__invalid.s1ql",
        "a `#` with no name is an error token of the lexer",
    ),
];

/// The error of an invalid fixture falls inside the production its tag names: what the corpus
/// gate of `opentide-analysis` reads.
#[test]
fn an_invalid_fixture_fails_inside_its_production() {
    for (file, query) in fixtures() {
        let file = file.as_str();
        let Some(production) = file.strip_suffix("__invalid.s1ql") else {
            continue;
        };
        if UNLOCATED.iter().any(|(f, _)| *f == file) {
            continue;
        }
        let errors = opentide_s1ql::debug_error_kinds(&query);
        assert!(
            errors
                .iter()
                .any(|within| within.iter().any(|k| k == production)),
            "{file}: no error inside `{production}`: {errors:?}"
        );
    }
}
