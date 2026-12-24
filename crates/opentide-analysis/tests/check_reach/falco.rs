//! Falco conditions. `and`, `or` and `not` join them and parentheses group them
//! (<https://falco.org/docs/concepts/rules/conditions/>). That a condition may
//! span lines is assumed (a YAML block scalar keeps its line breaks). The page
//! documents no comments and no other letter case, so neither is a form.

use super::{Form, Language, LanguageId, Row, at_spaces, row};

fn rows() -> Vec<Row> {
    vec![
        row("falco_parse_error", "proc.name = (", ""),
        row("falco_unknown_macro", "nomacro", ""),
        row("falco_append_condition", " or proc.name = x", "")
            .on("sysdig")
            .as_rule(),
        row("falco_no_evttype", "proc.name = x", ""),
        row("falco_unknown_field", "a.b=c", ""),
        row("falco_unknown_list", "proc.name in nolist", ""),
        row("falco_deprecated_field", "evt.dir = <", ""),
        row("falco_value_type", "evt.num = x", ""),
        row("falco_unknown_event", "evt.type=nosuch", ""),
        row("falco_misplaced_list", "shell_binaries", ""),
        row("falco_field_argument", "proc.name[1] = x", ""),
        row("falco_operator_type", "evt.num contains 0", ""),
        row("falco_unsafe_na_check", "ka.user.name = <NA>", ""),
        row("falco_invalid_regex", "proc.name regex '('", ""),
        row("falco_newer_syntax", "proc.name = anyof ()", ""),
        row("falco_modifier_unsupported", "proc.name = anyof ()", "")
            .on("sysdig")
            .as_rule(),
        row("falco_regex_simple", "proc.name regex bash", ""),
        row("falco_transformer", "tolower(proc.pid) = 1", ""),
        row("falco_field_as_value", "proc.name = proc.pname", ""),
        row(
            "falco_transformer_as_value",
            "proc.name = \"tolower(x)\"",
            "",
        ),
        row("falco_rhs_field", "proc.name = val(proc.pid)", ""),
    ]
}

/// The form names an `evt.type` beside the condition, which is what was missing.
const TYPED: &str = "not there: the form itself names an event type";

const EXCEPTIONS: &[(&str, &str, &str)] = &[
    ("falco_no_evttype", "group", TYPED),
    ("falco_no_evttype", "negated group", TYPED),
];

pub fn language() -> Language {
    Language {
        id: LanguageId::Falco,
        also: &[],
        rows: rows(),
        forms: vec![
            Form {
                name: "group",
                write: |q, _| {
                    (!q.starts_with(" or ")).then(|| format!("({q}) and evt.type = open"))
                },
            },
            Form {
                name: "nested groups",
                write: |q, _| {
                    (!q.starts_with(" or "))
                        .then(|| format!("evt.type = open or (fd.num = 1 and ({q}))"))
                },
            },
            Form {
                name: "negated group",
                write: |q, _| {
                    (!q.starts_with(" or ")).then(|| format!("evt.type = open and not ({q})"))
                },
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(at_spaces(q, "\r\n")),
            },
        ],
        clean: ("evt.type = open and proc.name = bash", ""),
        unrowed: &[
            (
                "falco_definition_name",
                "reads a rules file or a definition, not a condition on its own",
            ),
            (
                "falco_definition_cycle",
                "reads a rules file or a definition, not a condition on its own",
            ),
            (
                "falco_output_syntax",
                "reads a rules file or a definition, not a condition on its own",
            ),
            (
                "falco_exception",
                "reads a rules file or a definition, not a condition on its own",
            ),
            (
                "falco_unknown_source",
                "reserved: nothing reports it (`tests/falco_rules.rs`)",
            ),
            (
                "falco_unknown_rule",
                "reads a rules file or a definition, not a condition on its own",
            ),
            (
                "falco_bare_list_operand",
                "only a Sysdig rule whose source is `k8s_audit` draws it",
            ),
        ],
        exceptions: EXCEPTIONS,
    }
}
