//! Holds [`opentide_kuery::elasticsearch`] to what live clusters answered: which queries
//! Elasticsearch 9.2.0's `KQL()` refuses, and which of the others 8.19.8 reads otherwise
//! (`scripts/engine/oracles/elasticsearch/kql_verdicts.py`).

#![expect(
    clippy::unwrap_used,
    reason = "a test: a recorded line that does not read is a failed test"
)]

use opentide_core::Severity;
use opentide_kuery::elasticsearch;

/// The recorded queries, each with the rows 8.19 and 9.2 return: -1 for a refusal.
fn verdicts() -> Vec<(i64, i64, String)> {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/oracles/elasticsearch/kql-verdicts.tsv"
    );
    let text = std::fs::read_to_string(path).unwrap();
    text.lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let mut columns = line.splitn(3, '\t');
            let mut next = || columns.next().unwrap();
            (
                next().parse().unwrap(),
                next().parse().unwrap(),
                unquote(next()),
            )
        })
        .collect()
}

/// The text of a JSON string, whose only escapes here are `\"`, `\\` and `\n`.
fn unquote(json: &str) -> String {
    let body = json.strip_prefix('"').unwrap().strip_suffix('"').unwrap();
    let mut out = String::new();
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        out.push(match c {
            '\\' => match chars.next().unwrap() {
                'n' => '\n',
                c @ ('"' | '\\') => c,
                c => panic!("{json}: \\{c}"),
            },
            c => c,
        });
    }
    out
}

/// Queries of keywords read as text that 8.19 groups otherwise with no newer form in them.
/// Exact: a row the module comes to agree on leaves the list.
const KEYWORD_TEXT: [&str; 1] = ["not b:1 x and not not or not not and a: 0"];

#[test]
fn a_query_has_an_error_when_elasticsearch_refuses_it() {
    let verdicts = verdicts();
    assert!(verdicts.len() > 700);
    let wrong: Vec<_> = verdicts
        .iter()
        .filter(|(_, rows, query)| {
            let refused = elasticsearch::analyze(query, |_| false)
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error);
            refused != (*rows < 0)
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A query that 8.19 answers otherwise has a newer form, and one without such a form does not.
#[test]
fn the_newer_forms_are_the_ones_8_19_reads_otherwise() {
    let wrong: Vec<_> = verdicts()
        .into_iter()
        .filter(|(old, new, query)| {
            *new >= 0 && old != new && elasticsearch::newer_grammar(query).is_empty()
        })
        .map(|(.., query)| query)
        .collect();
    assert_eq!(wrong, KEYWORD_TEXT);
    // A list 8.19 refuses, a `not` it reads as text, a `not` between words.
    for (query, form) in [
        ("a:(1 or 0)", elasticsearch::NewerForm::ValueList),
        ("a:not 1", elasticsearch::NewerForm::NotValue),
        ("a:(not 1)", elasticsearch::NewerForm::NotValue),
        ("a:1 not 0", elasticsearch::NewerForm::InnerNot),
    ] {
        let found = elasticsearch::newer_grammar(query);
        assert_eq!(found.len(), 1, "{query}: {found:?}");
        assert_eq!(found[0].0, form, "{query}");
    }
    for query in ["a:1 or a:0", "not a:1", "a:(1)", "a:1 not", "a:\"x not y\""] {
        assert!(elasticsearch::newer_grammar(query).is_empty(), "{query}");
    }
}
