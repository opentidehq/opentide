//! CQL. Comments are `//` to the end of the line and `/* */`, and `{ }` holds a
//! subquery in `join`, `case` and `match`. Assumed: `CrowdStrike`'s library
//! refused the fetch, so these are the forms opentide's own lexer and grammar
//! read, with no vendor link. No letter-case form: none is documented here.

use super::{Form, Language, LanguageId, Row, at_spaces, row};

fn rows() -> Vec<Row> {
    vec![
        row("cql_parse_error", "!", ""),
        row("cql_unknown_function", "nosuch()", ""),
        row("cql_free_text_after_aggregate", "groupBy(a) | \"x\"", ""),
        row("cql_regex_flag", "/x/ab", ""),
        row("cql_string_escape", "a=\"a\\qb\"", ""),
        row("cql_missing_parameter", "x := lower()", ""),
        row("cql_link_outside_correlate", "a <=> b", ""),
        row("cql_removed_function", "rdns(ip)", ""),
        row("cql_parameter_value", "head(300000)", ""),
        row("cql_deprecated_function", "lowercase(x)", ""),
        row("cql_unnamed_argument", "count(aid, cid)", ""),
        row("cql_assignment_as", "x := count(as=y)", ""),
        row("cql_duplicate_parameter", "sort(field=a, field=b)", ""),
        row("cql_match_guard", "x match { count() => * }", ""),
        row(
            "cql_event_function_after_aggregate",
            "groupBy(a) | !eventSize()",
            "",
        ),
        row("cql_unknown_parameter", "match(field=a, value=\"x\")", ""),
        row("cql_unknown_field", "#Vendor=okta process.nmae=x", ""),
        row("cql_unknown_event", "x | \"#event_simpleName\"=Pro", ""),
        row(
            "cql_event_field_near_miss",
            "#event_simpleName=DataEgress | size=1",
            "",
        ),
        row(
            "cql_regex_group_under_or",
            "type=FOO or /disk_free=(?<space>[0-9]+)/",
            "",
        ),
        row(
            "cql_correlate_placement",
            "createEvents([\"a=1\"]) | correlate(a: { y=1 })",
            "",
        ),
        row(
            "cql_correlate_aggregate",
            "createEvents([\"a=1\"]) | correlate(a: { y=1 })",
            "",
        )
        .on("crowdstrike")
        .as_rule(),
    ]
}

/// `Schema` reads no name after a `join`, the names of its own subquery included.
const JOIN: &str = "fault #4775: no field name inside a `join` subquery is read";

const EXCEPTIONS: &[(&str, &str, &str)] = &[
    ("cql_unknown_field", "join subquery", JOIN),
    ("cql_event_field_near_miss", "join subquery", JOIN),
];

pub fn language() -> Language {
    Language {
        id: LanguageId::Cql,
        also: &[],
        rows: rows(),
        forms: vec![
            Form {
                name: "after a filter",
                write: |q, _| Some(format!("z=1 | {q}")),
            },
            Form {
                name: "join subquery",
                write: |q, _| Some(format!("join({{ {q} }}, field=aid)")),
            },
            Form {
                name: "case branch",
                write: |q, _| Some(format!("case {{ z=1 | {q}; * }}")),
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
            Form {
                name: "line comments",
                write: |q, _| {
                    Some(format!(
                        "// {{\r\n{} // }}\r\n",
                        at_spaces(q, " // | \"\r\n")
                    ))
                },
            },
            Form {
                name: "block comments",
                write: |q, _| Some(at_spaces(q, " /* | ) */ ")),
            },
        ],
        clean: ("aid=1 | groupBy(aid)", ""),
        unrowed: &[],
        exceptions: EXCEPTIONS,
    }
}
