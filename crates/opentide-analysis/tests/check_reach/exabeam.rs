//! Exabeam Query Language. `AND`, `OR`, `NOT`, `TO`, `IN` and the filter
//! functions are read in any case, line breaks only separate terms, there are
//! no comments and parentheses group a filter
//! (<https://github.com/opentidehq/specifications/blob/main/specs/languages/exabeam-1.0.md>,
//! which pins `Exabeam`'s own pages).

use super::{Form, Language, LanguageId, Row, at_spaces, row, words};

fn rows() -> Vec<Row> {
    vec![
        row("exabeam_parse_error", "a:\"b\" AND", ""),
        row("exabeam_bare_wildcard", "*", ""),
        row("exabeam_leading_slash", "/var/log", ""),
        row("exabeam_advanced_in_rule", "vendor:\"a\" | LIMIT 1", "")
            .on("exabeam")
            .as_rule(),
        row("exabeam_free_text_special", "a-b!", ""),
        row("exabeam_unknown_field", "vendr:\"x\"", ""),
        row("exabeam_unquoted_value", "a:b", ""),
        row("exabeam_unknown_function", "ago(\"1\")", ""),
        row("exabeam_implicit_and", "a:\"1\" b:\"2\"", ""),
        row("exabeam_single_group", "(?i)a", ""),
        row("exabeam_pipe_misuse", "ES|QL", ""),
        row("exabeam_not_equal", "a != 5", ""),
        row("exabeam_foreach_position", "FOREACH", ""),
        row("exabeam_string_field_number", "user:5", ""),
        row("exabeam_keyword_case", "Limit 100", ""),
        row("exabeam_time_exact", "time:hour", ""),
        row("exabeam_regex", "a:RGX(\"(\")", ""),
        row("exabeam_unknown_value", "outcome:true", ""),
        row("exabeam_foreach_reference", "a:@x", ""),
        row("exabeam_range", "src_ip:[a TO 1]", ""),
        row(
            "exabeam_mixed_boolean",
            "a:\"1\" or b:\"2\" and c:\"3\"",
            "",
        ),
        row("exabeam_ipv6_range", "src_ip:[fd00::/8]", ""),
        row("exabeam_implicit_operator", "a:\"1\" NOT b:\"2\"", ""),
        row("exabeam_clause_order", "process where true |", ""),
        row("exabeam_legacy_regex", "file_path:\"/tmp/\"", ""),
        row("exabeam_function_arity", "process_name:WLD()", ""),
        row(
            "exabeam_group_by_column",
            "SELECT a GROUP-BY c WHERE product:x",
            "",
        ),
        row(
            "exabeam_reserved_alias",
            "SELECT user FROM WHERE outcome:\"fail\"",
            "",
        ),
        row(
            "exabeam_wildcard_in_phrase",
            "process_command_line:\"powershell * -enc\"",
            "",
        ),
        row("exabeam_context_table_or", "user IN \"T\" OR a:\"b\"", ""),
        row(
            "exabeam_context_table_limit",
            "user IN \"A\" AND src_ip IN \"B\" AND host IN \"C\"",
            "",
        ),
        row(
            "exabeam_group_by_select_star",
            "SELECT * WHERE activity_type:\"app-login\" GROUP-BY user",
            "",
        ),
        row(
            "exabeam_foreach_clause",
            "vendor:\"a\" | FOREACH dest_host [ SELECT src_host WHERE src_host: @dest_host GROUP-BY src_host ]",
            "",
        ),
        row(
            "exabeam_rgx_extract_limit",
            "SELECT RGX_EXTRACT(\"a(b)\") AS x1, RGX_EXTRACT(\"c(d)\") AS x2, RGX_EXTRACT(\"e(f)\") AS x3, RGX_EXTRACT(\"g(h)\") AS x4 WHERE vendor:\"Microsoft\"",
            "",
        ),
        row(
            "exabeam_pipe_limit",
            "FROM logs-* METADATA _id | WHERE a == 1 | EVAL b = a + 1 | DISSECT m \"%{x}\" | GROK m \"%{IP:ip}\" | ENRICH p ON h | RENAME b AS c | DROP a | KEEP _id, @timestamp, c",
            "",
        ),
    ]
}

/// A filter that can stand in parentheses: no clause and no stage.
fn filter(q: &str) -> Option<&str> {
    let clause = ["SELECT", "WHERE", "FOREACH", "Limit", "|"]
        .iter()
        .any(|c| q.contains(c));
    (!clause).then_some(q)
}

/// The words the language reads in any case, in upper case or in lower case.
fn operators(q: &str, upper: bool) -> String {
    words(q, |_, word, _| {
        let known = ["and", "or", "not", "to", "in", "rgx", "rgxi", "wld", "wldi"];
        match (known.iter().any(|k| word.eq_ignore_ascii_case(k)), upper) {
            (true, true) => word.to_ascii_uppercase(),
            (true, false) => word.to_ascii_lowercase(),
            (false, _) => word.to_owned(),
        }
    })
}

/// The spec: a query that starts with `/`.
const START: &str = "not there: the code is about how the query starts";

const EXCEPTIONS: &[(&str, &str, &str)] = &[
    ("exabeam_leading_slash", "group", START),
    ("exabeam_leading_slash", "nested groups", START),
    ("exabeam_leading_slash", "negated group", START),
];

pub fn language() -> Language {
    Language {
        id: LanguageId::Exabeam,
        also: &[],
        rows: rows(),
        forms: vec![
            Form {
                name: "group",
                write: |q, _| filter(q).map(|q| format!("({q}) AND z:\"1\"")),
            },
            Form {
                name: "nested groups",
                write: |q, _| filter(q).map(|q| format!("z:\"1\" OR (y:\"2\" AND ({q}))")),
            },
            Form {
                name: "negated group",
                write: |q, _| filter(q).map(|q| format!("z:\"1\" AND NOT ({q})")),
            },
            Form {
                name: "upper operators",
                write: |q, _| Some(operators(q, true)),
            },
            Form {
                name: "lower operators",
                write: |q, _| Some(operators(q, false)),
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
        ],
        clean: ("vendor:\"Microsoft\" AND user:\"a\"", ""),
        unrowed: &[
            (
                "exabeam_sequences",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_correlation",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_threshold_function",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_threshold_operator",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_threshold_value",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_group_by",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_duration",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_severity",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_outcome",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_email",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_schedule",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_name_length",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_context_table_trigger",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_name_duplicate",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_outcome_silent",
                "reads a rule's block, not a query on its own",
            ),
            (
                "exabeam_correlation_window",
                "reads a rule's block, not a query on its own",
            ),
        ],
        exceptions: EXCEPTIONS,
    }
}
