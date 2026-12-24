//! Lucene. `AND`, `OR` and `NOT` are operators in upper case only, so no
//! letter-case form, and parentheses group:
//! <https://lucene.apache.org/core/9_0_0/queryparser/org/apache/lucene/queryparser/classic/package-summary.html>.
//! That page documents no comments; that a query may span lines is assumed.

use super::{Form, Language, LanguageId, Row, at_spaces, row};

fn rows() -> Vec<Row> {
    let q = |code, query| row(code, query, "");
    vec![
        q("lucene_parse_error", "x:(a"),
        q("lucene_lowercase_operator", "x:a and y:b"),
        q("lucene_mixed_operators", "a:1 OR b:2 AND c:3"),
        q("lucene_escape", "path:\"C:\\Windows\""),
        q("lucene_kuery_syntax", "bytes >= 10"),
        q("lucene_regexp", "x:/a<b/"),
        q("lucene_fuzzy", "x:b~1.5"),
        q("lucene_range_operator", "f:> 10"),
        q("lucene_unescaped_slash", "path:/var/log AND x:1"),
        q("lucene_bare_term", "user.name:alice bob"),
        q("lucene_looks_like_kuery", "a:1 and b >= 2"),
        q("cbc_unknown_field", "process_nmae:cmd.exe").on("carbon_black_cloud"),
        q("graylog_leading_wildcard", "x:*abc").on("graylog"),
        q("graylog_regex_unsupported", "x:/a\\b/").on("graylog"),
        q("graylog_regex_operator", "x:/a#b/").on("graylog"),
        q("graylog_regex_quote", "x:/a\"b\"c/").on("graylog"),
        q("graylog_open_range", "x:[5 TO *]").on("graylog"),
        q("graylog_double_backslash", "x:a\\\\\\\\b").on("graylog"),
        q("graylog_analyzed_field", "message:/foo.*/").on("graylog"),
        q("graylog_schema_field", "soruce_ip:a").on("graylog"),
        q("lucene_elasticsearch_only", "bytes:>10").on("carbon_black_cloud"),
    ]
}

const BLOCK: &str = "reads a rule's block, not a query on its own";

const INDICES: &str = "needs the index patterns that only a rule's block names";

pub fn language() -> Language {
    Language {
        id: LanguageId::Lucene,
        also: &["ecs_", "graylog_", "cbc_"],
        rows: rows(),
        forms: vec![
            Form {
                name: "group",
                write: |q, _| Some(format!("({q}) AND z:1")),
            },
            Form {
                name: "nested groups",
                write: |q, _| Some(format!("z:1 OR (y:2 AND ({q}))")),
            },
            Form {
                name: "negated group",
                write: |q, _| Some(format!("z:1 AND NOT ({q})")),
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
        ],
        clean: ("x:a AND y:b", ""),
        unrowed: &[
            ("ecs_type_mismatch", INDICES),
            ("ecs_unknown_field", INDICES),
            ("ecs_unknown_value", INDICES),
            ("ecs_unexpected_event_type", INDICES),
            ("graylog_query_blank", BLOCK),
            ("graylog_list_shape", BLOCK),
            ("graylog_schedule", BLOCK),
            ("graylog_event_limit", BLOCK),
            ("graylog_aggregation", BLOCK),
            ("graylog_event_field", BLOCK),
            ("graylog_event_key", BLOCK),
            ("graylog_priority", BLOCK),
            ("graylog_field_name", BLOCK),
            ("graylog_overlapping_window", BLOCK),
            ("graylog_all_streams", BLOCK),
        ],
        exceptions: &[(
            "graylog_open_range",
            "CRLF",
            "not there: only a space divides a range, so the form is a syntax error",
        )],
    }
}
