//! Datadog search syntax. `AND`, `OR` and `NOT` are operators in upper case
//! only, so no letter-case form, and parentheses group
//! (<https://docs.datadoghq.com/logs/explorer/search_syntax/>). The same page
//! documents no comments; that a query may span lines is assumed (opentide's
//! spec, specs/languages/datadog-1.0.md).

use super::{Form, Language, LanguageId, Row, at_spaces, row};

fn rows() -> Vec<Row> {
    vec![
        row("datadog_parse_error", "a:(b", ""),
        row("datadog_range", "@a:[1", ""),
        row("datadog_regex", "^", ""),
        row("datadog_curly_quote", "@a:“x”", ""),
        row("datadog_symbol_operator", "!a", ""),
        row("datadog_unescaped_special", "b!", ""),
        row("datadog_detached_operator", "- a", ""),
        row("datadog_unescaped_colon", "a:b:c", ""),
        row("datadog_calculated_field_in_rule", "#env:*", "")
            .on("datadog")
            .as_rule(),
        row("datadog_full_text_in_rule", "*:8443", "")
            .on("datadog")
            .as_rule(),
        row("datadog_comparison_without_colon", "@d<=-1", ""),
        row("datadog_pipelines_only", "\"é\": x", ""),
        row("datadog_wildcard_in_phrase", "@a:\"a?b\"", ""),
        row("datadog_slash_regex", "@x:/\\d$/", ""),
        row("datadog_mixed_boolean", "a OR b c", ""),
        row("datadog_cidr", "CIDR(@ip)", ""),
        row("datadog_duration_in_rule", "@d:<-2days", "")
            .on("datadog")
            .as_rule(),
        row("datadog_lowercase_operator", "a:x and b:y", ""),
        row("datadog_unknown_attribute", "ocsf.nope:1", ""),
        row("datadog_or_free_text", "@a:\"x y\" OR 42", ""),
        row("datadog_cidr_as_value", "@ip:10.0.0.0/8", "")
            .on("datadog")
            .as_rule(),
        row("datadog_ocsf_attribute", "@ocsf.tmp_org2:x", ""),
        row("datadog_ocsf_value", "@ocsf.severity_id:7", ""),
    ]
}

pub fn language() -> Language {
    Language {
        id: LanguageId::Datadog,
        also: &[],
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
        clean: ("source:okta AND @evt.outcome:FAILURE", ""),
        unrowed: &[
            (
                "datadog_method_unsupported",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_duration",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_window_order",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_query_name",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_measure",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_detection_option",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_signal_group_by",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_condition",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_severity",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_case_name",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_tag",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_third_party",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_sequence",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_schedule",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_calculated_field",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_rule_reference",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_condition_mixed",
                "reads a rule's block, not a query on its own",
            ),
            (
                "datadog_message_template",
                "reads a rule's block, not a query on its own",
            ),
        ],
        exceptions: &[],
    }
}
