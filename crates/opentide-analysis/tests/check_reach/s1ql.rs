//! S1QL, as opentide's spec records it from `SentinelOne`'s references and live
//! cases (`SentinelOne` publishes no grammar): `//` comments to the end of the
//! line, keywords in any case, parentheses group
//! (<https://github.com/opentidehq/specifications/blob/main/specs/languages/s1ql-1.0.md>).

use super::{Form, Language, LanguageId, Row, at_spaces, row, words};

fn rows() -> Vec<Row> {
    vec![
        row("s1ql_parse_error", "a = (1", ""),
        row("s1ql_bare_star", "*", ""),
        row("s1ql_backtick", "`a` = 1", ""),
        row("s1ql_pipe_in_rule", "a = 1 | limit 1", ""),
        row("s1ql_unparenthesised_negation", "!a contains 'x'", ""),
        row("s1ql_shortcut_field", "#cmdline contains 'x'", ""),
        row("s1ql_literal_backslash", "a = '\\d'", ""),
        row("s1ql_unknown_function", "nope(a)", ""),
        row("s1ql_indexed_array", "a[0] = 1", ""),
        row(
            "s1ql_regex_too_long",
            &format!("a matches \"{}\"", "b".repeat(1001)),
            "",
        ),
        row("s1ql_regex_dot", "a matches $\"a.b\"", ""),
        row("s1ql_not_star", "a != *", ""),
        row("s1ql_hyphen_field", "a.b-c.d = 1", ""),
        row("s1ql_null_comparison", "a = null", ""),
        row("s1ql_ocsf_field", "actor.user.nme = 'x'", ""),
        row("s1ql_legacy_operator", "a In ('x')", ""),
        row("s1ql_bracket_key", "a[\"k\"] = 1", ""),
        row("s1ql_contradiction", "x = 1 x = 2", ""),
        row("s1ql_field_near_miss", "endpoint.nam = 'x'", ""),
        row("s1ql_all_field_search", "* matches 'x'", ""),
        row("s1ql_regex_backslash", "a matches \"\\d\"", ""),
        row("s1ql_anycase_eq", "a =:anycase 'x'", ""),
        row("s1ql_ocsf_value", "severity_id = 7", ""),
        row("s1ql_any_quoted_field", "any(a, r'b') = 'x'", ""),
        row("s1ql_event_type_case", "event.category = 'PROCESS'", ""),
    ]
}

/// The keywords of the language, which any case spells.
fn upper_keywords(q: &str) -> String {
    words(q, |_, word, _| match word {
        "and" | "or" | "not" | "in" | "contains" | "matches" | "null" | "anycase" => {
            word.to_ascii_uppercase()
        }
        _ => word.to_owned(),
    })
}

/// The spec: the code is about how the query starts.
const START: &str = "not there: only a `*` that starts the query is refused";
/// The spec: the top-level AND chain only, not inside parentheses or a `not`.
const CHAIN: &str = "not there: only the top-level AND chain is read";

const EXCEPTIONS: &[(&str, &str, &str)] = &[
    ("s1ql_bare_star", "group", START),
    ("s1ql_bare_star", "nested groups", START),
    ("s1ql_bare_star", "negated group", START),
    ("s1ql_contradiction", "group", CHAIN),
    ("s1ql_contradiction", "nested groups", CHAIN),
    ("s1ql_contradiction", "negated group", CHAIN),
];

pub fn language() -> Language {
    Language {
        id: LanguageId::S1ql,
        also: &[],
        rows: rows(),
        forms: vec![
            Form {
                name: "group",
                write: |q, _| Some(format!("({q}) and z = 1")),
            },
            Form {
                name: "nested groups",
                write: |q, _| Some(format!("z = 1 or (y = 2 and ({q}))")),
            },
            Form {
                name: "negated group",
                write: |q, _| Some(format!("z = 1 and not ({q})")),
            },
            Form {
                name: "upper keywords",
                write: |q, _| Some(upper_keywords(q)),
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
            Form {
                name: "comments and CRLF",
                write: |q, _| Some(format!("// (\r\n{} // )\r\n", at_spaces(q, " // | \"\r\n"))),
            },
        ],
        clean: ("a = 1 and b contains 'x'", ""),
        unrowed: &[
            (
                "s1ql_unknown_command",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_sort_direction",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_columns_star",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_command_position",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_duplicate_let",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_ambiguous_hyphen",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_named_subquery",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_first_last_without_sort",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_nolimit_subquery",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_dot_quote",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_presence_in_expression",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_subquery_position",
                "a hunt's pipeline: `analyze_query_at` reads no hunt profile",
            ),
            (
                "s1ql_subquery_too_long",
                "only a correlation sub-query in an object draws it",
            ),
            (
                "s1ql_subquery_leading_not",
                "only a correlation sub-query in an object draws it",
            ),
        ],
        exceptions: EXCEPTIONS,
    }
}
