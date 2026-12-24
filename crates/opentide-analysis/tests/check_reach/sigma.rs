//! Sigma. A rule is YAML, so `#` starts a comment and lines may end in CRLF
//! (<https://yaml.org/spec/1.2.2/>). A condition takes parentheses and may be a
//! list, each entry a condition of its own
//! (<https://sigmahq.io/sigma-specification/specification/sigma-rules-specification.html>).
//! That page states no letter case for `and`, `or` and `not`, so no such form.

use super::{Form, Language, LanguageId, Row, row};

fn rows() -> Vec<Row> {
    vec![
        row("sigma_parse_error", "title: \"a\n", ""),
        row("sigma_attribute_type", "title: [a]\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  condition: s\n", ""),
        row("sigma_missing_attribute", "title: t\n", ""),
        row("sigma_unknown_attribute", "nope: 1\ntitle: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  condition: s\n", ""),
        row("sigma_duplicate_key", "title: u\ntitle: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  condition: s\n", ""),
        row("sigma_unknown_logsource", "title: x\nlogsource: {}\ndetection:\n  s:\n    Image: a\n  condition: s\n", "").on("harfanglab"),
        row("sigma_unknown_identifier", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  condition: nosuch\n", ""),
        row("sigma_pattern_matches_none", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  condition: 1 of sel*\n", ""),
        row("sigma_modifier_combination", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image|contains|re: a\n  condition: s\n", ""),
        row("sigma_modifier_unsupported", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image|exists: true\n  condition: s\n", "").on("harfanglab"),
        row("sigma_unknown_modifier", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image|bogus: b\n  condition: s\n", ""),
        row("sigma_aggregation", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  condition: s | count() < 5\n", ""),
        row("sigma_all_of_them", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  condition: all of them\n", ""),
        row("sigma_invalid_regex", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image|re: '('\n  condition: s\n", "").on("harfanglab"),
        row("sigma_unused_identifier", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    Image: a\n  u:\n    Image: b\n  condition: s\n", ""),
        row("sigma_unknown_field", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    a: b\n  condition: s\n", ""),
        row("sigma_comparison_decimal", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    ProcessId|gt: 1.5\n  condition: s\n", "").on("harfanglab"),
        row("sigma_invalid_cidr", "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    CommandLine|cidr: '10.0.0.300/8'\n  condition: s\n", ""),
    ]
}

/// The rule with its condition line rewritten by `write`.
fn condition(q: &str, write: impl Fn(&str) -> String) -> Option<String> {
    let (head, rest) = q.split_once("  condition: ")?;
    let (line, tail) = rest.split_once('\n').unwrap_or((rest, ""));
    Some(format!("{head}{}\n{tail}", write(line)))
}

/// Sigma 1 aggregation syntax follows a whole condition.
const WHOLE: &str = "not there: an aggregation follows the whole condition, not a group";
/// The open string takes the comment, and its quote closes it.
const QUOTE: &str = "not there: the comment's quote closes the string";

const EXCEPTIONS: &[(&str, &str, &str)] = &[
    ("sigma_aggregation", "parenthesized condition", WHOLE),
    ("sigma_parse_error", "comments", QUOTE),
];

pub fn language() -> Language {
    Language {
        id: LanguageId::Sigma,
        also: &[],
        rows: rows(),
        forms: vec![
            Form {
                name: "parenthesized condition",
                write: |q, _| condition(q, |line| format!("  condition: (({line}))")),
            },
            Form {
                name: "condition list",
                write: |q, _| condition(q, |line| format!("  condition:\n    - {line}")),
            },
            Form {
                name: "CRLF",
                write: |q, _| Some(q.replace('\n', "\r\n")),
            },
            Form {
                name: "comments",
                write: |q, _| Some(format!("# (\n{}", q.replace('\n', " # | ) \"\n"))),
            },
        ],
        clean: (
            "title: Whoami\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    Image|endswith: a\n  condition: selection\n",
            "",
        ),
        unrowed: &[],
        exceptions: EXCEPTIONS,
    }
}
