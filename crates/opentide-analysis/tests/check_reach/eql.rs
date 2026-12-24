//! EQL. Operators and functions are case-sensitive, so no letter-case form, and
//! the `sequence` and `until` terms stand in `[ ]`:
//! <https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax>.
//! Assumed (that page does not say): comments are `//` and `/* */`, and
//! parentheses group a condition.

use super::{Form, Language, LanguageId, Row, at_spaces, row};

const SEQ: &str = "sequence with maxspan=1m [ process where true ] [ network where true ]";

fn rows() -> Vec<Row> {
    let q = |code, query: &str| row(code, query, "");
    vec![
        q("eql_parse_error", "process where (a == 1"),
        q("eql_unknown_function", "process where startswit(a, \"b\")"),
        q(
            "eql_unsupported",
            "process where child of [ process where true ]",
        ),
        q(
            "eql_maxspan_unit",
            "sequence with maxspan=1w [ process where true ] [ network where true ]",
        ),
        q("eql_function_arity", "process where length(a, b) > 1"),
        q("eql_case_sensitive", "PROCESS where true"),
        q("eql_literal_wildcard", "process where a == \"cmd*\""),
        q("eql_nested_comment", "/* a /* b */ c */ process where true"),
        q(
            "eql_expression_depth",
            &format!("process where {}a == 1{}", "(".repeat(600), ")".repeat(600)),
        ),
        q("eql_argument_type", "process where length(1) > 1"),
        q("eql_field_comparison", "process where a == b"),
        q(
            "eql_runs_ignored",
            "sequence with maxspan=1m [ process where true ] with runs=1.5 [ network where true ]",
        ),
        q(
            "eql_until_term",
            &format!("{SEQ} until ![ file where true ]"),
        ),
        q("eql_regex", "process where a regex \"a<b\""),
        q(
            "eql_maxspan_missing",
            "sequence [ process where true ] [ network where true ]",
        ),
        q("eql_not_boolean", "process where \"a\""),
    ]
}

/// The condition of a one-event query.
fn condition(q: &str) -> Option<(&str, &str)> {
    (!q.starts_with("sequence") && !q.starts_with('/'))
        .then(|| q.split_once(" where "))
        .flatten()
}

/// A one-event query, the only kind a `[ ]` term holds.
fn event(q: &str) -> Option<&str> {
    (!q.starts_with("sequence")).then_some(q)
}

const INDICES: &str = "needs the index patterns that only a rule's block names";

pub fn language() -> Language {
    Language {
        id: LanguageId::Eql,
        also: &["ecs_"],
        rows: rows(),
        forms: vec![
            Form {
                name: "parentheses",
                write: |q, _| {
                    let (event, c) = condition(q)?;
                    Some(format!("{event} where ((({c})))"))
                },
            },
            Form {
                name: "sequence term",
                write: |q, _| {
                    let q = event(q)?;
                    Some(format!(
                        "sequence with maxspan=1m [ {q} ] [ network where true ]"
                    ))
                },
            },
            Form {
                name: "sample term",
                write: |q, _| {
                    let q = event(q)?;
                    Some(format!("sample by h [ {q} ] [ network where true ]"))
                },
            },
            Form {
                name: "until term",
                write: |q, _| event(q).map(|q| format!("{SEQ} until [ {q} ]")),
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
            Form {
                name: "line comments and CRLF",
                write: |q, _| Some(format!("// (\r\n{} // ]\r\n", at_spaces(q, " // [ \"\r\n"))),
            },
            Form {
                name: "block comments",
                write: |q, _| (!q.starts_with('/')).then(|| at_spaces(q, " /* ] ) \" */ ")),
            },
        ],
        clean: ("process where a == 1", ""),
        unrowed: &[
            ("ecs_type_mismatch", INDICES),
            ("ecs_unknown_field", INDICES),
            ("ecs_unknown_value", INDICES),
            ("ecs_unexpected_event_type", INDICES),
            (
                "eql_maxspan_window",
                "needs a rule block's interval and lookback",
            ),
            ("eql_maxspan_lookback", "needs a rule block's lookback"),
        ],
        exceptions: &[],
    }
}
