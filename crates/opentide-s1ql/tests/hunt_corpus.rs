//! The reader of a hunt (`opentide_s1ql::hunt`) over every query of the hunts' corpus
//! and of the lowering's cases.

#![expect(
    clippy::unwrap_used,
    reason = "a panic in a test's helper is a failed test"
)]

use opentide_parse::ast::AstNode;
use opentide_s1ql::ast;
use opentide_s1ql::hunt::read;

/// The queries of `powerquery.json`, whose strings a JSON reader would give.
fn case_queries() -> Vec<String> {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../opentide-lower/tests/cases/powerquery.json"
    );
    let text = std::fs::read_to_string(path).unwrap();
    text.split("\"query\": \"")
        .skip(1)
        .map(|rest| {
            let mut out = String::new();
            let mut chars = rest.chars();
            while let Some(c) = chars.next() {
                match c {
                    '"' => break,
                    '\\' => match chars.next().unwrap() {
                        'n' => out.push('\n'),
                        't' => out.push('\t'),
                        'u' => {
                            let hex: String = chars.by_ref().take(4).collect();
                            let code = u32::from_str_radix(&hex, 16).unwrap();
                            out.push(char::from_u32(code).unwrap());
                        }
                        other => out.push(other),
                    },
                    other => out.push(other),
                }
            }
            out
        })
        .collect()
}

#[test]
fn every_query_of_the_corpus_and_of_the_cases_is_read() {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/corpus/s1ql-search"
    );
    let mut queries = case_queries();
    assert!(queries.len() > 100, "{}", queries.len());
    for entry in std::fs::read_dir(root).unwrap() {
        let text = std::fs::read_to_string(entry.unwrap().path()).unwrap();
        queries.push(text.lines().skip(1).collect::<Vec<_>>().join("\n"));
    }
    for query in queries {
        let (root, error) = opentide_s1ql::tree(&query, true);
        let Some(parsed) = ast::Query::cast(root) else {
            continue;
        };
        let made = read(&parsed);
        if error.is_none() {
            assert!(
                made.is_some() || query.trim().is_empty(),
                "{query} is not read"
            );
        }
    }
}
