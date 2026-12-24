//! What the tree of a query means, and the findings only Elasticsearch's reading has. The
//! verdicts recorded from live clusters are in `tests/elasticsearch_verdicts.rs`.

use super::*;
use opentide_core::Severity;

/// The rows Elasticsearch 9.2.0 returned for each query over [`rows`]'s eight documents: the
/// tree groups `and`, `or` and `not` as Elasticsearch does.
#[test]
fn a_tree_selects_the_rows_elasticsearch_returned() {
    for (query, expected) in [
        ("a:1 and b:1 or c:1", 3),
        ("a:1 or b:1 and c:1", 5),
        ("a:1 and b:1 or c:1 and a:0", 2),
        ("a:0 or b:1 and c:1 or a:1", 6),
        ("a:1 or b:1 or c:1 and a:0", 7),
        ("not a:1 and b:1 or c:1", 3),
        ("not not b:1", 4),
        ("not(a:1)", 4),
        ("a:1 and(b:1)", 2),
        ("(a:1 and b:1) or c:1", 5),
        ("a:(1 or 0 and x)", 0),
        ("a:(1 and 0 or 1)", 4),
        ("a:(x or 1 and 0)", 0),
        ("a:(not 1 or x)", 4),
        ("a:not 1", 4),
        ("a:not not 1", 4),
        ("a:1 or b:(0 and 1 or 1) and c:1", 5),
        ("a:1 and", 0),
        ("a:1 or b:1 and", 4),
        ("a:1 and or b:1", 4),
        ("a:1 and or", 0),
        ("a:1 or or or b:1", 6),
        ("not or b:1", 4),
        ("not not or b:1", 8),
        ("b:1 and not", 0),
        ("a:\"1\" and b:1", 2),
    ] {
        let (root, parse) = &*parse_memo(query);
        assert!(parse.errors.is_empty(), "{query}");
        assert_eq!(rows(root, query), expected, "{query}");
    }
}

fn found(query: &str, code: &str) -> Vec<Diagnostic> {
    analyze(query, |_| false)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == code)
        .collect()
}

/// `and` and `or` side by side are reported where the two parsers group them differently, at
/// the operator that differs, and nowhere else.
#[test]
fn mixed_operators_warn_where_kibana_groups_otherwise() {
    for (query, at) in [
        ("a:1 and b:1 or c:1", 12),
        ("a:1 and b:1 and b:0 or c:1", 20),
        ("(a:1 and b:1 or c:1) and b:1", 13),
        ("a:(1 or 0 and x)", 10),
    ] {
        let d = found(query, codes::KUERY_MIXED_OPERATORS);
        assert_eq!(d.len(), 1, "{query}: {d:?}");
        assert_eq!(d[0].severity, Severity::Warning, "{query}");
        assert_eq!(d[0].range.start.character, at, "{query}");
        // Kibana's own reading has no such finding.
        assert!(
            crate::analyze(query, |_| false)
                .diagnostics
                .iter()
                .all(|d| d.code != codes::KUERY_MIXED_OPERATORS)
        );
    }
    for query in [
        "a:1 or b:1 and c:1",
        "(a:1 and b:1) or c:1",
        "a:1 and (b:1 or c:1)",
        "a:(1 and 0 or 1)",
        "a:1 and b:1 and c:1",
        // Elasticsearch refuses this one: there is no grouping to explain.
        "a:1 and b:1 or c:1)",
    ] {
        assert!(
            found(query, codes::KUERY_MIXED_OPERATORS).is_empty(),
            "{query}"
        );
    }
}

/// What Kibana's grammar refuses and Elasticsearch's takes, and the other way round.
#[test]
fn the_two_grammars_refuse_different_queries() {
    let kibana = |q: &str| {
        !crate::analyze(q, |_| false)
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    };
    for query in ["not not a:1", "not(a:1)"] {
        assert!(parses(query) && !kibana(query), "{query}");
    }
    for query in ["a:1\u{a0}and b:1", "a:{ 1 }"] {
        assert!(!parses(query), "{query}");
    }
}

/// A string that runs on past `\\\\"` is an error where the query then fails, and a warning where
/// it parses all the same. The finding is at the backslash pair.
#[test]
fn a_string_that_runs_on_is_an_error_when_the_query_fails() {
    for (query, severity, at) in [
        (r#"ab:"x\\" and b:"1""#, Severity::Error, 5),
        (r#"ab:"x\\" y\""#, Severity::Warning, 5),
        (r#"a:"\\"""#, Severity::Warning, 3),
    ] {
        let d = found(query, codes::KUERY_PARSE_ERROR);
        assert_eq!(d.len(), 1, "{query}: {d:?}");
        assert_eq!(d[0].severity, severity, "{query}");
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (at, at + 2),
            "{query}"
        );
    }
}

/// A string that runs on replaces only the parser's error after it: an earlier syntax error and
/// the findings that are no syntax error stay.
#[test]
fn a_string_that_runs_on_keeps_the_findings_before_it() {
    let columns = |query: &str, code: &str| -> Vec<u32> {
        found(query, code)
            .iter()
            .map(|d| d.range.start.character)
            .collect()
    };
    // `1 "x…` has no `and`: the parser's error is at the string's opening quote.
    let query = r#"a:1 "x\\" and b:"1""#;
    assert_eq!(columns(query, codes::KUERY_PARSE_ERROR), [4, 6]);
    let query = r#"powershell and a:"x\\" y\""#;
    assert_eq!(columns(query, codes::KUERY_FREE_TEXT), [0]);
}

/// `"\\"` is one backslash and ends the string: only a later `"` makes Elasticsearch read on.
#[test]
fn a_string_of_one_backslash_with_no_later_quote_is_clean() {
    let d = analyze(r#"a:"\\""#, |_| false).diagnostics;
    assert!(d.is_empty(), "{d:?}");
}

/// A surrogate is refused, quoted or not, and the finding covers the whole escape. An escaped
/// backslash before the `u`, and the code points on either side of the surrogates, are text.
#[test]
fn a_surrogate_escape_is_an_error_over_the_escape() {
    for (query, at) in [
        (r"a:\uD800", 2),
        (r"a:x\uDFFF", 3),
        (r#"a:"\uD800""#, 3),
        (r#"a:"xy\udbff""#, 5),
    ] {
        let d = found(query, codes::KUERY_PARSE_ERROR);
        assert_eq!(d.len(), 1, "{query}: {d:?}");
        assert_eq!(
            d[0].message,
            "Elasticsearch rejects a surrogate in a `\\uXXXX` escape; write the character itself"
        );
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (at, at + 6),
            "{query}"
        );
    }
    for query in [r"a:\\uD800", r#"a:"\\uD800""#, r"a:\uD7FF", r"a:\uE000"] {
        let d = found(query, codes::KUERY_PARSE_ERROR);
        assert!(d.is_empty(), "{query}: {d:?}");
    }
}

/// A `\u` needs four hex digits, quoted or not; in a quoted string the finding is at the `\u`.
#[test]
fn a_u_escape_needs_four_hex_digits() {
    assert!(parses(r"a:\u00e9x"));
    assert!(!parses(r"a:\uZZZZ"));
    let d = found(r#"a:"xy\uZZZZ""#, codes::KUERY_PARSE_ERROR);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(
        (d[0].range.start.character, d[0].range.end.character),
        (5, 7)
    );
}

/// The findings both readings share name the parser that reads the query.
#[test]
fn a_shared_finding_names_the_parser_that_reads_the_query() {
    let escape = r#"a:"C:\temp""#;
    assert_eq!(
        found(escape, codes::KUERY_ESCAPE)[0].message,
        "Elasticsearch turns `\\t` inside quotes into a control character; write `\\\\t` for a backslash"
    );
    assert_eq!(
        found("powershell", codes::KUERY_FREE_TEXT)[0].message,
        "`powershell` has no field, so Elasticsearch searches it in every field (`index.query.default_field`); name the field (`field:powershell`)"
    );
    let kibana = crate::analyze(escape, |_| false).diagnostics;
    assert_eq!(
        kibana[0].message,
        "Kibana turns `\\t` inside quotes into a control character; write `\\\\t` for a backslash"
    );
}

/// A long run of `and`s and `or`s, or of `not`s, is read in one pass and gives a tree.
#[test]
fn long_runs_of_keywords_end() {
    for word in ["and ", "or ", "not ", "not and ", "a:1 or and "] {
        let query = word.repeat(4_000);
        let _ = parses(&query);
        assert_eq!(parse(&query).0.text().to_string(), query, "{word}");
    }
}

/// How many of the eight documents `a`, `b`, `c` in {0, 1} the query's tree selects: what
/// Elasticsearch counted for it. A value other than `0` and `1` matches none.
fn rows(root: &SyntaxNode, source: &str) -> i64 {
    let count = (0..8_u8)
        .filter(|&doc| holds(root, None, source, doc))
        .count();
    i64::try_from(count).unwrap()
}

fn holds(node: &SyntaxNode, field: Option<&str>, source: &str, doc: u8) -> bool {
    let matches = |field: &str, value: &str| {
        let bit = match field {
            "a" => doc & 1,
            "b" => doc >> 1 & 1,
            "c" => doc >> 2 & 1,
            _ => return false,
        };
        value.trim_matches('"') == bit.to_string()
    };
    let mut children = node.children();
    match node.kind() {
        K::AndQuery | K::AndList => children.all(|c| holds(&c, field, source, doc)),
        K::OrQuery | K::OrList => children.any(|c| holds(&c, field, source, doc)),
        K::NotQuery | K::NotList => !holds_first(node, field, source, doc),
        K::SourceFile | K::Group | K::ValueList => holds_first(node, field, source, doc),
        K::FieldValueExpression => {
            let field = children.next().unwrap();
            let name = crate::check::text(field.text_range(), source);
            let value = crate::check::field_value(node).unwrap();
            match value.as_node() {
                Some(n) if n.kind() != K::UnquotedLiteral => holds(n, Some(name), source, doc),
                _ => matches(name, crate::check::text(value.text_range(), source)),
            }
        }
        K::UnquotedLiteral => matches(
            field.unwrap_or(""),
            crate::check::text(node.text_range(), source),
        ),
        K::ValueExpression => {
            let value = crate::check::text(node.text_range(), source);
            ["a", "b", "c"].iter().any(|f| matches(f, value))
        }
        kind => panic!("{kind:?}"),
    }
}

/// The first operand of `node`: a node, or a quoted string of a value list.
fn holds_first(node: &SyntaxNode, field: Option<&str>, source: &str, doc: u8) -> bool {
    node.children()
        .next()
        .is_some_and(|c| holds(&c, field, source, doc))
}
