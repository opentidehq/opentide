//! What an operator says where an expression is due, and what a parenthesis
//! inside `dynamic(...)` leaves open.

use opentide_kql::inspect::token_kinds;
use opentide_kql::{Dialect, analyze};

/// Every finding of `source`: its code, its columns and its message.
fn findings(source: &str) -> Vec<(String, u32, u32, String)> {
    analyze(source, Dialect::Core)
        .diagnostics
        .into_iter()
        .map(|d| {
            (
                d.code,
                d.range.start.character,
                d.range.end.character,
                d.message,
            )
        })
        .collect()
}

fn syntax_error(start: u32, end: u32, message: &str) -> (String, u32, u32, String) {
    let message = format!("KQL syntax error: {message}");
    ("kql_parse_error".to_owned(), start, end, message)
}

/// Only an operator's name with a hyphen is called a keyword there, not every
/// word of the language.
#[test]
fn a_word_where_an_expression_is_due_is_a_keyword_only_with_a_hyphen() {
    for operator in ["==", "!has"] {
        let source = format!("T | where {operator}");
        let end = 10 + u32::try_from(operator.len()).expect("a short operator");
        let expected = syntax_error(10, end, "expected an expression");
        assert_eq!(findings(&source), [expected], "{source}");
    }
    let message = "`top-nested` is a keyword; to use it as a name, bracket it as ['top-nested']";
    assert_eq!(
        findings("T | extend x = top-nested"),
        [syntax_error(15, 25, message)]
    );
}

/// A parenthesis inside `dynamic(...)` closes its own only, so what follows is
/// still JSON: `['a']` is an array there, not the name `a`. So the tokens say
/// too where the parser refuses the call before it.
#[test]
fn a_parenthesis_inside_dynamic_leaves_the_json_open() {
    for source in [
        "print dynamic([datetime (2024-01-01), ['a']])",
        "print dynamic([f(g(1)), ['a']])",
    ] {
        let kinds = token_kinds(source);
        assert_eq!(
            kinds[kinds.len() - 6..],
            [
                "COMMA",
                "L_BRACKET",
                "STRING",
                "R_BRACKET",
                "R_BRACKET",
                "R_PAREN"
            ],
            "{source}"
        );
    }
}
