//! ES|QL. Keywords are case-insensitive and comments are `//` and `/* */`:
//! <https://www.elastic.co/docs/reference/query-languages/esql/esql-syntax>.
//! Assumed (that page does not say): command and function names take any case,
//! column and index names do not, and `FORK` branches and `FROM` subqueries
//! nest a query.

use super::{Form, Language, LanguageId, Row, at_spaces, joined, row, words};

const F: &str = "FROM logs-* METADATA _id";

fn rows() -> Vec<Row> {
    vec![
        row("esql_parse_error", F, "WHERE (x == 1"),
        row("esql_unknown_command", F, "WHER x == 1"),
        row("esql_unknown_function", F, "EVAL y = TO_STRNG(x)"),
        row("esql_unavailable", F, "FUSE").on("elastic"),
        row("esql_metadata_id", "FROM logs-*", "WHERE x == 1"),
        row("esql_unknown_type", F, "EVAL y = x::strng"),
        row("esql_pattern", F, "WHERE x LIKE \"a\\\\.b\""),
        row(
            "esql_expression_depth",
            F,
            &format!("WHERE {}x == 1{}", "(".repeat(600), ")".repeat(600)),
        ),
        row("ecs_type_mismatch", F, "WHERE source.ip LIKE \"10.*\""),
        row("ecs_unknown_field", F, "WHERE process.nmae == \"a\""),
        row("ecs_unknown_value", F, "WHERE event.category == \"proces\""),
        row(
            "ecs_unexpected_event_type",
            F,
            "WHERE event.category == \"process\" AND event.type == \"connection\"",
        ),
    ]
}

const LOWERED: &[&str] = &[
    "and", "or", "not", "like", "rlike", "in", "is", "null", "by", "as", "on", "with", "metadata",
    "asc", "desc", "true", "false",
];

/// Commands, keywords and function names in the other case.
fn other_case(text: &str) -> String {
    words(text, |before, word, after| {
        let before = before.trim_end();
        let command = before.is_empty() || before.ends_with('|') || before.ends_with('(');
        let keyword = LOWERED.iter().any(|k| word.eq_ignore_ascii_case(k));
        if command && word.chars().all(|c| !c.is_ascii_lowercase())
            || keyword
            || after.starts_with('(')
        {
            word.chars()
                .map(|c| {
                    if c.is_ascii_uppercase() {
                        c.to_ascii_lowercase()
                    } else {
                        c.to_ascii_uppercase()
                    }
                })
                .collect()
        } else {
            word.to_owned()
        }
    })
}

pub fn language() -> Language {
    Language {
        id: LanguageId::Esql,
        also: &["ecs_"],
        rows: rows(),
        forms: vec![
            Form {
                name: "fork branch",
                write: |s, t| (!t.is_empty()).then(|| format!("{s} | FORK ({t}) (WHERE true)")),
            },
            Form {
                name: "from subquery",
                write: |s, t| Some(format!("FROM (FROM a METADATA _id), ({})", joined(s, t))),
            },
            Form {
                name: "parenthesized predicate",
                write: |s, t| {
                    let t = t.strip_prefix("WHERE ")?;
                    let (p, rest) = t.split_once(" | ").map_or((t, None), |(p, r)| (p, Some(r)));
                    let first = format!("WHERE ({p}) AND true");
                    let tail = rest.map_or_else(|| first.clone(), |r| format!("{first} | {r}"));
                    Some(joined(s, &tail))
                },
            },
            Form {
                name: "other letter case",
                write: |s, t| Some(other_case(&joined(s, t))),
            },
            Form {
                name: "CRLF",
                write: |s, t| Some(at_spaces(&joined(s, t), "\r\n")),
            },
            Form {
                name: "line comments and CRLF",
                write: |s, t| {
                    Some(format!(
                        "// (\r\n{} // )\r\n",
                        at_spaces(&joined(s, t), " // | \"\r\n")
                    ))
                },
            },
            Form {
                name: "block comments",
                write: |s, t| Some(at_spaces(&joined(s, t), " /* | ) \" */ ")),
            },
        ],
        clean: (F, "WHERE x == 1 AND y LIKE \"a*\" | KEEP x, _id"),
        unrowed: &[(
            "esql_group_by_column",
            "a suppression field of a rule block, not of the query",
        )],
        exceptions: &[],
    }
}
