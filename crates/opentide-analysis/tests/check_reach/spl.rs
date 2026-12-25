//! SPL. The `by` and `as` keywords take any case and `AND`, `OR` and `NOT` must
//! be upper case:
//! <https://help.splunk.com/en/splunk-enterprise/search/spl-search-reference/9.4/introduction/understanding-spl-syntax>.
//! Assumed (no page fetched says it): command names are case-insensitive, and
//! comments are ```` ```text``` ````.

use super::{Form, Language, LanguageId, Row, at_spaces, joined, row, words};

const S: &str = "index=main";

fn rows() -> Vec<Row> {
    vec![
        row("spl_unknown_command", S, "stat count by host"),
        row("spl_parse_error", S, "stats count by ("),
        row("spl_wildcard", "*cmd*", ""),
        row("spl_leading_not", "NOT host=a", ""),
        row(
            "spl_subsearch_truncation",
            S,
            "join host [ search index=b ]",
        ),
        row("spl_search_operator", "index=main user==a", ""),
        row("spl_type_mismatch", S, "where len(user)=\"5\""),
        row("spl_command_arguments", S, "dedup user, host, user"),
        row("spl_function_arguments", S, "eval x=len(a, b)"),
        row("spl_unknown_function", S, "eval x=lenn(a)"),
        row("spl_empty_command", S, "fields"),
        row("spl_empty_stage", S, "stats count |"),
        row("spl_command_without_pipe", "stats count by host", ""),
        row(
            "spl_unknown_datamodel",
            "",
            "tstats count from datamodel=Endpont.Processes by Processes.user",
        ),
        row(
            "spl_unknown_datamodel_field",
            "",
            "tstats count from datamodel=Endpoint.Processes by Processes.proces_name",
        ),
        row(
            "spl_datamodel_value",
            "",
            "tstats count from datamodel=Authentication where Authentication.action=sucess by Authentication.user",
        ),
    ]
}

/// `text` as a subsearch writes it: `search` in front unless it starts with
/// a generating command.
fn sub(s: &str, t: &str) -> String {
    let q = joined(s, t);
    if q.starts_with('|') || q.starts_with("search ") {
        q
    } else {
        format!("search {q}")
    }
}

const EMPTY_STAGE: &str = "not there: inside `[ ]` the trailing `|` is reported as \
                           spl_parse_error, an error where the plain form warns (assumed)";
const EXPLICIT_SEARCH: &str = "not there: after an explicit `search` the command's name is a \
                               term to look for";

/// Unlike the start of a search, a subsearch's first word is its command
/// (seen on Splunk 10, #4776).
const SUBSEARCH_START: &str = "not there: the first word inside `[ ]` runs as a command, with or \
                               without a pipe";

const EXCEPTIONS: &[(&str, &str, &str)] = &[
    (
        "spl_command_without_pipe",
        "subsearch without search",
        SUBSEARCH_START,
    ),
    ("spl_empty_stage", "subsearch", EMPTY_STAGE),
    ("spl_empty_stage", "subsearch without search", EMPTY_STAGE),
    ("spl_empty_stage", "append", EMPTY_STAGE),
    ("spl_empty_stage", "join side", EMPTY_STAGE),
    ("spl_empty_stage", "nested subsearch", EMPTY_STAGE),
    ("spl_empty_stage", "appendpipe", EMPTY_STAGE),
    ("spl_command_without_pipe", "subsearch", EXPLICIT_SEARCH),
    ("spl_command_without_pipe", "append", EXPLICIT_SEARCH),
    ("spl_command_without_pipe", "join side", EXPLICIT_SEARCH),
    (
        "spl_command_without_pipe",
        "nested subsearch",
        EXPLICIT_SEARCH,
    ),
];

pub fn language() -> Language {
    Language {
        id: LanguageId::Spl,
        also: &[],
        rows: rows(),
        forms: vec![
            Form {
                name: "subsearch",
                write: |s, t| Some(format!("index=a [ {} ]", sub(s, t))),
            },
            Form {
                name: "subsearch without search",
                write: |s, t| Some(format!("index=a [ {} ]", joined(s, t))),
            },
            Form {
                name: "parenthesized search terms",
                write: |s, t| {
                    let terms = s.strip_prefix("index=main ")?;
                    Some(joined(&format!("index=main (({terms}))"), t))
                },
            },
            Form {
                name: "append",
                write: |s, t| Some(format!("index=a | append [ {} ]", sub(s, t))),
            },
            Form {
                name: "join side",
                write: |s, t| Some(format!("index=a | join host [ {} ]", sub(s, t))),
            },
            Form {
                name: "nested subsearch",
                write: |s, t| {
                    Some(format!(
                        "index=a | append [ search index=b | append [ {} ] ]",
                        sub(s, t)
                    ))
                },
            },
            Form {
                name: "appendpipe",
                write: |s, t| {
                    (!s.is_empty() && !t.is_empty()).then(|| format!("{s} | appendpipe [ {t} ]"))
                },
            },
            Form {
                name: "upper-case commands",
                write: |s, t| {
                    Some(words(&joined(s, t), |before, word, _| {
                        let before = before.trim_end();
                        let command = before.ends_with('|') || before.ends_with('[');
                        if command || word == "by" || word == "as" {
                            word.to_uppercase()
                        } else {
                            word.to_owned()
                        }
                    }))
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
                        "{} ```]```\r\n",
                        at_spaces(&joined(s, t), " ```| [ \"```\r\n")
                    ))
                },
            },
        ],
        clean: ("index=main host=a", "stats count by host | where count > 1"),
        unrowed: &[(
            "spl_dataset_not_declared",
            "needs a workspace's visibility.toml, which a raw query has none of",
        )],
        exceptions: EXCEPTIONS,
    }
}
