//! The queries inside `KQL("…")` and `QSTR("…")` (#4475): each finding, fix, token and cursor at
//! its place in the string.

use super::*;
use crate::{analyze, analyze_with};

/// The code, severity and text of each finding but the `METADATA` advisory's.
fn found(query: &str) -> Vec<(String, Severity, String)> {
    found_on(query, None)
}

fn found_on(query: &str, target: Option<StackTarget>) -> Vec<(String, Severity, String)> {
    let lines = LineIndex::new(query);
    analyze_with(query, target)
        .diagnostics
        .into_iter()
        .filter(|d| d.code != codes::ESQL_METADATA_ID)
        .map(|d| {
            let span = lines.offset(d.range.start)..lines.offset(d.range.end);
            (d.code, d.severity, query.get(span).unwrap().to_owned())
        })
        .collect()
}

fn one(query: &str) -> (String, Severity, String) {
    let mut all = found(query);
    assert_eq!(all.len(), 1, "{query}: {all:?}");
    all.remove(0)
}

fn is(code: &str, severity: Severity, at: &str) -> (String, Severity, String) {
    (code.to_owned(), severity, at.to_owned())
}

#[test]
fn a_kql_string_is_checked_as_elasticsearchs_kql() {
    for (query, expected) in [
        (
            r#"FROM i | WHERE KQL("a:1 and (b:2") | LIMIT 1"#,
            is(codes::KUERY_PARSE_ERROR, Severity::Error, ""),
        ),
        // Escapes before the finding move it, in a string and not in a raw one.
        (
            r#"FROM i | WHERE KQL("a:\"é\\\\x\" and b:1 or c:2")"#,
            is(codes::KUERY_MIXED_OPERATORS, Severity::Warning, "or"),
        ),
        (
            r#"FROM i | WHERE kql("""a:"é\\x" and b:1 or c:2""")"#,
            is(codes::KUERY_MIXED_OPERATORS, Severity::Warning, "or"),
        ),
        (
            r#"FROM i | WHERE x == 1 AND NOT KQL("fóo")"#,
            is(codes::KUERY_FREE_TEXT, Severity::Hint, "fóo"),
        ),
    ] {
        assert_eq!(one(query), expected, "{query}");
    }
    for query in [
        r#"FROM i | WHERE KQL("a:1 and not b:\"x y\"")"#,
        r#"FROM i | WHERE KQL("")"#,
        // What the text does not hold is left alone, and so is another function's string.
        r"FROM i | WHERE KQL(?query)",
        r#"FROM i | WHERE KQL(CONCAT("a:(", "1)"))"#,
        r#"FROM i | WHERE STARTS_WITH(a, "a:(")"#,
        r#"FROM i | WHERE a == "KQL(\"a:(\")""#,
    ] {
        assert!(found(query).is_empty(), "{query}: {:?}", found(query));
    }
}

#[test]
fn a_qstr_string_is_checked_as_lucene() {
    let query = r#"FROM i | WHERE QSTR("a:1 AND (b:2")"#;
    let all = found(query);
    assert_eq!(all[0].0, codes::LUCENE_PARSE_ERROR, "{all:?}");
    // `QSTR` is lenient: a regexp Lucene refuses matches nothing, unless the options say not.
    assert_eq!(
        one(r#"FROM i | WHERE QSTR("a:/fo[o/")"#).1,
        Severity::Warning
    );
    assert_eq!(
        one(r#"FROM i | WHERE QSTR("a:/fo[o/", {"lenient": false})"#).1,
        Severity::Error
    );
    assert_eq!(
        one(r#"FROM i | WHERE QSTR("a:/fo[o/", {"lenient": true})"#).1,
        Severity::Warning
    );
    // A default field makes a term without a field what was meant.
    assert_eq!(
        one(r#"FROM i | WHERE QSTR("a:1 b")"#).0,
        codes::LUCENE_BARE_TERM
    );
    assert!(found(r#"FROM i | WHERE QSTR("a:1 b", {"default_field": "c"})"#).is_empty());
}

/// A regexp with no field fails a strict query, and a range's operator is no part of its value.
#[test]
fn a_strict_qstr_fails_where_elasticsearch_does() {
    assert_eq!(
        one(r#"FROM i | WHERE QSTR("/cm[d/", {"lenient": false})"#).1,
        Severity::Error
    );
    for options in ["", r#", {"lenient": false}"#] {
        for text in ["event.duration:>=5", "source.ip:<10.0.0.9"] {
            let query = format!(r#"FROM logs-* | WHERE QSTR("{text}"{options})"#);
            assert!(found(&query).is_empty(), "{query}: {:?}", found(&query));
        }
    }
}

/// Quotes inside end the string early: the ES|QL error is the finding, not the half query's.
#[test]
fn a_string_a_quote_ends_early_is_not_read() {
    let all = found(r#"FROM logs-* | WHERE KQL("source.ip:"10.0.0.0/8"")"#);
    assert!(
        all.iter().all(|d| d.0 == codes::ESQL_PARSE_ERROR),
        "{all:?}"
    );
    assert!(!all.is_empty());
}

/// The offsets a search finds are the line table's, on every boundary of a text with lines.
#[test]
fn a_searched_offset_is_the_tables() {
    let text = "a:é😀\nb:\"ü\" or 😀\n\n";
    let lines = LineIndex::new(text);
    for (at, _) in text.char_indices().chain([(text.len(), ' ')]) {
        assert_eq!(offset_of(&lines, text, lines.position(at)), at);
    }
}

/// A string with an invalid escape has no value: the escape is the one finding.
#[test]
fn an_invalid_escape_is_the_only_finding() {
    let all = found(r#"FROM i | WHERE KQL("a:C\Users and (")"#);
    assert_eq!(all.len(), 1, "{all:?}");
    assert_eq!(all[0].0, codes::ESQL_PARSE_ERROR);
}

/// A fix is written as the string writes it, so accepting it gives the query meant.
#[test]
fn a_fix_is_escaped_as_the_string_is() {
    let call = |raw: &str| {
        let query = format!("FROM i | WHERE KQL({raw})");
        let tree = crate::syntax_tree(&query);
        tree.descendants()
            .find_map(|n| super::query(&n, &query))
            .unwrap()
    };
    let quoted = call(r#""a""#);
    assert_eq!(
        quoted.written("\"a\\b\"\t\n\r").unwrap(),
        r#"\"a\\b\"\t\n\r"#
    );
    let raw = call(r#""""a""""#);
    assert_eq!(raw.written(r#""a\b""#).unwrap(), r#""a\b""#);
    assert_eq!(raw.written("\"\"\""), None);
    assert_eq!(raw.written("a\nb"), None);
}

#[test]
fn a_form_8_19_does_not_have_is_gated() {
    let on = |target: &str, query: &str| found_on(query, Some(StackTarget::parse(target).unwrap()));
    for (query, at) in [
        (r#"FROM i | WHERE KQL("a:1 and b:(1 or 2)")"#, "(1 or 2)"),
        (r#"FROM i | WHERE KQL("a:\"1\" and b:not 1")"#, "not 1"),
        (r#"FROM i | WHERE KQL("a:x not y")"#, "x not y"),
    ] {
        assert_eq!(
            one(query),
            is(codes::ESQL_UNAVAILABLE, Severity::Information, at)
        );
        assert_eq!(
            on("8.19", query),
            [is(codes::ESQL_UNAVAILABLE, Severity::Warning, at)]
        );
        assert!(on("9.2", query).is_empty(), "{query}");
        // The same words in Lucene are no such form.
        let lucene = query.replace("KQL", "QSTR");
        assert!(
            found(&lucene)
                .iter()
                .all(|d| d.0 != codes::ESQL_UNAVAILABLE)
        );
    }
}

#[test]
fn ecs_fields_are_checked_where_the_indices_are_ecs() {
    // A value the field cannot hold fails `KQL`; `QSTR` skips the clause.
    assert_eq!(
        one(r#"FROM logs-* | WHERE KQL("host.name:\"a\" and source.ip:foo")"#),
        is(codes::ECS_TYPE_MISMATCH, Severity::Error, "foo")
    );
    let query = r#"FROM logs-* | WHERE QSTR("source.ip:foo")"#;
    assert_eq!(
        one(query),
        is(codes::ECS_TYPE_MISMATCH, Severity::Warning, "foo")
    );
    assert_eq!(
        one(r#"FROM logs-* | WHERE QSTR("source.ip:foo", {"lenient": "false"})"#).1,
        Severity::Error
    );
    assert_eq!(
        one(r#"FROM logs-* | WHERE KQL("process.nmae:x")"#),
        is(codes::ECS_UNKNOWN_FIELD, Severity::Warning, "process.nmae")
    );
    assert!(found(r#"FROM other | WHERE KQL("source.ip:foo")"#).is_empty());
}

/// The tokens are the quotes and the query's own, in order, apart and inside the string.
#[test]
fn the_string_is_highlighted_as_its_query() {
    let tokens = |query: &str| -> Vec<(String, String)> {
        let tokens = analyze(query).tokens;
        for pair in tokens.windows(2) {
            assert!(pair[0].span.end <= pair[1].span.start, "{query}: {pair:?}");
        }
        tokens
            .into_iter()
            .map(|t| {
                (
                    query.get(t.span.start..t.span.end).unwrap().to_owned(),
                    t.capture,
                )
            })
            .collect()
    };
    let has = |found: &[(String, String)], text: &str, capture: &str| {
        assert!(
            found.iter().any(|(t, c)| t == text && c == capture),
            "{text} {capture}: {found:?}"
        );
    };
    let found = tokens(r#"FROM i | WHERE KQL("a.b:\"x\" and c:1") AND d == "e""#);
    has(&found, "\"", "string");
    has(&found, "a.b", "property");
    has(&found, r#"\"x\""#, "string");
    has(&found, "and", "keyword");
    has(&found, "\"e\"", "string");
    let found = tokens(r#"FROM i | WHERE QSTR("""a:1 AND b:2""")"#);
    has(&found, "\"\"\"", "string");
    has(&found, "AND", "keyword");
    assert_eq!(
        tokens(r#"FROM i | WHERE KQL("")"#)
            .iter()
            .filter(|t| t.0 == "\"")
            .count(),
        2
    );
}

/// The query at the `^` of `marked`: its language, and its text with the `^` back.
fn at(marked: &str) -> Option<(LanguageId, String)> {
    let offset = marked.find('^').unwrap();
    let query = query_at(&marked.replacen('^', "", 1), offset)?;
    let mut text = query.text;
    text.insert(query.offset, '^');
    Some((query.language, text))
}

#[test]
fn the_cursor_is_in_the_query_of_its_string() {
    let kql = |text: &str| Some((LanguageId::Kuery, text.to_owned()));
    for (marked, expected) in [
        (
            r#"FROM i | WHERE KQL("host.na^me:1") | LIMIT 1"#,
            kql("host.na^me:1"),
        ),
        (r#"FROM i | WHERE KQL("^")"#, kql("^")),
        (r#"FROM i | WHERE KQL("a^")"#, kql("a^")),
        (
            r#"FROM i | WHERE KQL ( "a:\"1\" and b^:\\x")"#,
            kql("a:\"1\" and b^:\\x"),
        ),
        (
            r#"FROM i | WHERE KQL("""a:"1" and b^:x""")"#,
            kql("a:\"1\" and b^:x"),
        ),
        // Not closed yet: what is typed so far.
        (r#"FROM i | WHERE KQL("a:1 and pro^"#, kql("a:1 and pro^")),
        (r#"FROM i | WHERE KQL("a:1 and pro^)"#, kql("a:1 and pro^")),
        // The function's name in backquotes (#5359).
        (r#"FROM i | WHERE `kql`("a:1 and pro^"#, kql("a:1 and pro^")),
        (r#"FROM i | WHERE `kql`("^"#, kql("^")),
        (
            r#"FROM i | WHERE KQL("""a:"1" and pro^"#,
            kql("a:\"1\" and pro^"),
        ),
        ("FROM i\n| WHERE KQL(\"pro^\n| LIMIT 1", kql("pro^")),
        (
            r#"FROM i | WHERE KQL("a") AND QSTR("b^")"#,
            Some((LanguageId::Lucene, "b^".to_owned())),
        ),
        // Outside the string, in another string, in a comment.
        (r#"FROM i | WHERE KQL(^"a")"#, None),
        (r#"FROM i | WHERE KQL("a"^)"#, None),
        (r#"FROM i | WHERE KQL("""a"""^)"#, None),
        (r#"FROM i | WHERE KQL("a", {"default_field": "b^"})"#, None),
        (r#"FROM i | WHERE CONCAT("a^")"#, None),
        (r#"FROM i | WHERE x == "KQL(\"a^\")""#, None),
        (r#"FROM i // KQL("a^"#, None),
        ("FROM i | WHERE KQL(\"a\n| WHERE b^", None),
        // Right after a backslash there is no value yet.
        (r#"FROM i | WHERE KQL("a\^"#, None),
    ] {
        assert_eq!(at(marked), expected, "{marked}");
    }
    assert_eq!(query_at("é", 1), None);
    assert_eq!(query_at("KQL(\"", 99), None);
}
