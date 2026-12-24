//! KQL. Everything is case-sensitive, so no letter-case form
//! (<https://learn.microsoft.com/en-us/kusto/query/>). Comments are `//` to the
//! end of the line (<https://learn.microsoft.com/en-us/kusto/query/comment>).

use super::{Form, Language, LanguageId, Row, at_spaces, joined, row};

const T: &str = "SecurityEvent";

fn rows() -> Vec<Row> {
    vec![
        row("kql_control_command_unsupported", ".show tables", ""),
        row("kql_unknown_operator", T, "wher EventID == 1"),
        row("kql_unknown_function", T, "extend x = tostrin(EventID)"),
        row("kql_deprecated_function", T, "extend x = makelist(Account)"),
        row(
            "kql_function_unavailable",
            T,
            "extend x = FileProfile(Account)",
        )
        .on("sentinel"),
        row(
            "kql_deprecated_operator",
            T,
            "where Account containscs \"a\"",
        ),
        row("kql_unknown_table", "NoSuchTable", "take 1").on("microsoft_defender"),
        row("kql_table_misspelt", "SecurityEvnt", "take 1"),
        row("kql_render_not_valid", T, "render timechart"),
        row("kql_parse_error", T, "where (EventID == 1"),
        row(
            "kql_where_not_first",
            T,
            "sort by TimeGenerated | where EventID == 1",
        ),
        row("kql_unscoped_search", "search \"mimikatz\"", ""),
        row("kql_unscoped_union", "union *", ""),
        row(
            "kql_wildcard_table",
            "search in (SecurityEvent, *) \"error\"",
            "take 1",
        ),
        row(
            "kql_join_summarize_before_project",
            T,
            "join kind=inner (SigninLogs) on $left.Account == $right.UserPrincipalName | project Account",
        ),
        row(
            "kql_rule_search_star",
            "search *",
            "where TimeGenerated > ago(1h)",
        )
        .on("sentinel")
        .as_rule(),
        row(
            "kql_rule_union_star",
            "union *",
            "where TimeGenerated > ago(1h)",
        )
        .on("sentinel")
        .as_rule(),
        row("kql_unknown_column", T, "where Acount == \"a\""),
        row("kql_type_mismatch", T, "where EventID has \"a\""),
        row(
            "kql_unknown_value",
            "_Im_NetworkSession",
            "where EventResult == \"Sucess\"",
        ),
        row(
            "kql_asim_parameter",
            "_Im_NetworkSession(starttim=ago(1h))",
            "take 1",
        ),
    ]
}

/// A control command is its whole request: anywhere else it does not parse
/// (<https://learn.microsoft.com/en-us/kusto/query/>).
const COMMAND: &str = "not there: a control command is a request of its own";
/// The subqueries of these operators are not read by these checks: the
/// performance checks read `TabularExpression` nodes only (`check.rs`,
/// `pipelines`), and the schema walk does not check inside them
/// (`schema/new_tree.rs`, `operator`).
const SUBQUERY: &str = "fault #4774: nothing inside this operator's subquery is checked";

const EXCEPTIONS: &[(&str, &str, &str)] = &[
    ("kql_control_command_unsupported", "parentheses", COMMAND),
    ("kql_control_command_unsupported", "let body", COMMAND),
    (
        "kql_control_command_unsupported",
        "let function body",
        COMMAND,
    ),
    ("kql_control_command_unsupported", "materialize", COMMAND),
    ("kql_control_command_unsupported", "join side", COMMAND),
    ("kql_control_command_unsupported", "union arm", COMMAND),
    ("kql_control_command_unsupported", "in subquery", COMMAND),
    ("kql_control_command_unsupported", "toscalar", COMMAND),
    ("kql_where_not_first", "fork arm", SUBQUERY),
    ("kql_where_not_first", "partition subquery", SUBQUERY),
    ("kql_where_not_first", "mv-apply subquery", SUBQUERY),
    ("kql_where_not_first", "facet with", SUBQUERY),
    ("kql_join_summarize_before_project", "fork arm", SUBQUERY),
    (
        "kql_join_summarize_before_project",
        "partition subquery",
        SUBQUERY,
    ),
    (
        "kql_join_summarize_before_project",
        "mv-apply subquery",
        SUBQUERY,
    ),
    ("kql_join_summarize_before_project", "facet with", SUBQUERY),
    ("kql_unknown_column", "fork arm", SUBQUERY),
    ("kql_unknown_column", "partition subquery", SUBQUERY),
    ("kql_unknown_column", "mv-apply subquery", SUBQUERY),
    ("kql_unknown_column", "facet with", SUBQUERY),
    ("kql_type_mismatch", "fork arm", SUBQUERY),
    ("kql_type_mismatch", "partition subquery", SUBQUERY),
    ("kql_type_mismatch", "mv-apply subquery", SUBQUERY),
    ("kql_type_mismatch", "facet with", SUBQUERY),
    ("kql_unknown_value", "fork arm", SUBQUERY),
    ("kql_unknown_value", "partition subquery", SUBQUERY),
    ("kql_unknown_value", "mv-apply subquery", SUBQUERY),
    ("kql_unknown_value", "facet with", SUBQUERY),
];

/// The operators that hold a subquery of their own input.
fn subquery_forms() -> Vec<Form> {
    vec![
        Form {
            name: "fork arm",
            write: |s, t| (!t.is_empty()).then(|| format!("{s} | fork ({t}) (count)")),
        },
        // <https://learn.microsoft.com/en-us/kusto/query/partition-operator>
        Form {
            name: "partition subquery",
            write: |s, t| (!t.is_empty()).then(|| format!("{s} | partition by TenantId ({t})")),
        },
        // <https://learn.microsoft.com/en-us/kusto/query/mv-apply-operator>
        Form {
            name: "mv-apply subquery",
            write: |s, t| {
                (!t.is_empty()).then(|| format!("{s} | mv-apply z = pack_array(1) on ({t})"))
            },
        },
        // <https://learn.microsoft.com/en-us/kusto/query/facet-operator>
        Form {
            name: "facet with",
            write: |s, t| (!t.is_empty()).then(|| format!("{s} | facet by TenantId with ({t})")),
        },
    ]
}

pub fn language() -> Language {
    let mut forms = vec![
        Form {
            name: "parentheses",
            write: |s, t| Some(format!("({})", joined(s, t))),
        },
        Form {
            name: "parenthesized predicate",
            write: |s, t| {
                let p = t.strip_prefix("where ")?;
                (!p.contains('|')).then(|| format!("{s} | where (({p})) and true"))
            },
        },
        Form {
            name: "let body",
            write: |s, t| Some(format!("let x = {};\nx", joined(s, t))),
        },
        Form {
            name: "let function body",
            write: |s, t| Some(format!("let f = () {{ {} }};\nf()", joined(s, t))),
        },
        Form {
            name: "materialize",
            write: |s, t| Some(format!("let x = materialize({});\nx", joined(s, t))),
        },
        Form {
            name: "join side",
            write: |s, t| {
                Some(format!(
                    "SigninLogs | join kind=inner ({}) on TenantId",
                    joined(s, t)
                ))
            },
        },
        Form {
            name: "union arm",
            write: |s, t| Some(format!("union (SigninLogs), ({})", joined(s, t))),
        },
        Form {
            name: "in subquery",
            write: |s, t| {
                Some(format!(
                    "SigninLogs | where TenantId in (({}))",
                    joined(s, t)
                ))
            },
        },
        Form {
            name: "toscalar",
            write: |s, t| {
                Some(format!(
                    "SigninLogs | extend y = toscalar({} | count)",
                    joined(s, t)
                ))
            },
        },
        Form {
            name: "CRLF",
            write: |s, t| Some(at_spaces(&joined(s, t), "\r\n")),
        },
        Form {
            name: "comments and CRLF",
            write: |s, t| {
                Some(format!(
                    "// (\r\n{} // )\r\n",
                    at_spaces(&joined(s, t), " // | \"\r\n")
                ))
            },
        },
    ];
    forms.extend(subquery_forms());
    Language {
        id: LanguageId::Kql,
        also: &[],
        rows: rows(),
        forms,
        clean: (T, "where EventID == 1 and Account has \"a\""),
        unrowed: &[
            (
                "kql_rule_too_long",
                "a length of the whole text: every form keeps it",
            ),
            (
                "kql_table_not_declared",
                "needs a workspace's visibility.toml, which a raw query has none of",
            ),
        ],
        exceptions: EXCEPTIONS,
    }
}
