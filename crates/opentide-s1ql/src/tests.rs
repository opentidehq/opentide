//! Unit tests of the checks, one section per code: each has a case that reports it and one that
//! must not, and the cases are written so that a change of a comparison, a boundary or a
//! severity fails one.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use super::*;
use crate::catalog::Catalog;
use crate::check;
use opentide_core::{Severity, codes};

/// `(code, severity)` of each diagnostic of `source` as a rule body.
fn report(source: &str) -> Vec<(String, Severity)> {
    analyze(source)
        .diagnostics
        .into_iter()
        .map(|d| (d.code, d.severity))
        .collect()
}

/// The codes of `source`'s diagnostics, in order.
fn found(source: &str) -> Vec<String> {
    report(source).into_iter().map(|(c, _)| c).collect()
}

/// Asserts that `source` has exactly the diagnostics `expected` (code, severity).
#[track_caller]
fn assert_report(source: &str, expected: &[(&str, Severity)]) {
    let got = report(source);
    let got: Vec<(&str, Severity)> = got.iter().map(|(c, s)| (c.as_str(), *s)).collect();
    assert_eq!(got, expected, "{source:?}");
}

#[track_caller]
fn assert_error(source: &str, code: &str) {
    assert_report(source, &[(code, Severity::Error)]);
}

#[track_caller]
fn assert_warning(source: &str, code: &str) {
    assert_report(source, &[(code, Severity::Warning)]);
}

#[track_caller]
fn assert_clean(source: &str) {
    assert_report(source, &[]);
}

/// The span of the first diagnostic of `source`, as text.
fn first_span(source: &str) -> String {
    let result = analyze(source);
    let d = result.diagnostics.first().expect("a diagnostic");
    let lines = LineIndex::new(source);
    source[lines.offset(d.range.start)..lines.offset(d.range.end)].to_owned()
}

// ---- s1ql_parse_error ----------------------------------------------------------------------

#[test]
fn a_query_that_parses_has_no_syntax_error() {
    for source in [
        "",
        "// only a comment",
        "a = 1",
        "(a = 1)",
        "a = 'x' // trailing",
        "\u{feff}a = 1",
    ] {
        assert!(
            !found(source).contains(&codes::S1QL_PARSE_ERROR.to_owned()),
            "{source:?}"
        );
    }
}

#[test]
fn a_syntax_error_is_one_diagnostic_and_no_other_check() {
    for source in [
        "(a = 1",
        "a = 1)",
        "a AND",
        "a =",
        "()",
        "a in ()",
        "a in (b)",
        "a matches:anycase 'x'",
        "a = 'unterminated",
        "a = 'C:\\",
        "7zip = 1",
        "a -> b",
        "a ? b",
        "resources[*.name = 'x'",
        "any() = 'x'",
        "lower(a",
    ] {
        // Whatever else the text holds (`a != *`, `#hash`), only the syntax error is reported.
        let with_more = format!("{source} and b != * and #c = null");
        assert_error(source, codes::S1QL_PARSE_ERROR);
        assert_error(&with_more, codes::S1QL_PARSE_ERROR);
    }
}

#[test]
fn a_syntax_error_is_at_the_token_where_the_parser_stopped() {
    assert_eq!(first_span("a = 1 )"), ")");
    assert_eq!(first_span("a ="), "");
    assert_eq!(first_span("(a = 1"), "");
    assert_eq!(first_span("a = 1 b = ] c"), "]");
    let d = &analyze("a = 1 )").diagnostics[0];
    assert!(d.message.contains("near `)`"), "{}", d.message);
    let d = &analyze("a =").diagnostics[0];
    assert!(d.message.contains("S1QL syntax error"), "{}", d.message);
}

/// The message names the kind of string that never closed: a backslash is no part of a raw or a
/// triple-quoted string.
#[test]
fn an_unclosed_string_says_what_kind_it_is() {
    let message = |source: &str| analyze(source).diagnostics[0].message.clone();
    for source in ["a = 'x", "a = \"x", "a = 'x\\'"] {
        assert!(
            message(source).contains("a backslash escapes"),
            "{source:?}"
        );
    }
    for source in ["a = \"\"\"x", "a = \"\"\"\"", "\"\"\"\"", "a = \"\"\"x\"\""] {
        let text = message(source);
        assert!(
            text.contains("triple-quoted string is never closed"),
            "{source:?}: {text}"
        );
        assert!(!text.contains("backslash"), "{source:?}: {text}");
    }
    for source in ["a = r'x", "a = R\"x"] {
        let text = message(source);
        assert!(
            text.contains("raw string is never closed"),
            "{source:?}: {text}"
        );
        assert!(!text.contains("backslash escapes"), "{source:?}: {text}");
    }
    let text = message("a = $\"x");
    assert!(
        text.contains("shorthand `$\"…\"` is never closed"),
        "{text}"
    );
    // A `$` with no quote opens no shorthand: the field name of a hunt, in a rule body, or a `$`
    // that stands apart from its name.
    for source in ["$name = 'x'", "a = $ x"] {
        let text = message(source);
        assert!(text.contains("a `$` stands only"), "{source:?}: {text}");
        assert!(!text.contains("never closed"), "{source:?}: {text}");
    }
}

/// A backslash outside a string escapes nothing when the text ends: there is no string to close.
#[test]
fn a_backslash_with_nothing_after_it_is_no_unclosed_string() {
    for source in ["\\", "a = x\\", "a = 'x' \\"] {
        let text = &analyze(source).diagnostics[0].message;
        assert!(text.contains("this one has none"), "{source:?}: {text}");
    }
}

/// An operator with a modifier it does not take, where no operand is before it, is still named.
#[test]
fn a_bad_modifier_with_no_left_side_is_named() {
    let text = &analyze("matches:anycase 'x'").diagnostics[0].message;
    assert!(
        text.contains("this operator does not take that modifier"),
        "{text}"
    );
}

/// A `->` says it is a lambda, which a rule body does not take.
#[test]
fn an_arrow_says_it_is_a_lambda() {
    let d = &analyze("a -> b").diagnostics[0];
    assert_eq!(d.code, codes::S1QL_PARSE_ERROR);
    assert!(d.message.contains(crate::parser::LAMBDA), "{}", d.message);
}

/// A message quotes at most 40 characters of the query, cut on a character boundary.
#[test]
fn a_syntax_error_quotes_a_bounded_stretch() {
    let long = "x".repeat(500);
    let d = &analyze(&format!("a = 1 {long} ] ")).diagnostics[0];
    assert!(d.message.len() < 200, "{}", d.message.len());
    // The offending token is `]` here; make the token long: a name.
    let d = &analyze(&format!("a = ) {long}")).diagnostics[0];
    assert!(d.message.len() < 200, "{}", d.message.len());
    let d = &analyze(&format!("a = 1 7{long}")).diagnostics[0];
    assert!(
        d.message
            .contains(&format!("{}…", "7".to_owned() + &"x".repeat(39))),
        "{}",
        d.message
    );
    assert!(d.message.len() < 200, "{}", d.message.len());
    // 41 two-byte characters: 40 of them and the ellipsis, never a split character.
    let d = &analyze(&format!("a = 1 7{}", "é".repeat(60))).diagnostics[0];
    assert!(
        d.message.contains(&format!("7{}…", "é".repeat(39))),
        "{}",
        d.message
    );
    // A token of exactly 40 characters is quoted whole.
    let d = &analyze(&format!("a = 1 7{}", "x".repeat(39))).diagnostics[0];
    assert!(
        d.message.contains(&format!("`7{}`", "x".repeat(39))),
        "{}",
        d.message
    );
}

#[test]
fn a_digit_led_word_that_is_no_number_is_a_syntax_error() {
    assert_error("7zip = 1", codes::S1QL_PARSE_ERROR);
    assert_error("a = 1.2.3", codes::S1QL_PARSE_ERROR);
    assert_clean("a = 1_000.5");
}

#[test]
fn modifiers_are_checked_against_the_operator() {
    assert_clean("a contains:matchcase 'x'");
    assert_clean("a contains:anycase 'x'");
    assert_clean("a matches:matchcase 'x'");
    assert_clean("a starts_with:matchcase 'x'");
    assert_clean("a ends_with:matchcase 'x'");
    assert_clean("a in:anycase ('x')");
    assert_error("a matches:anycase 'x'", codes::S1QL_PARSE_ERROR);
    assert_error("a starts_with:anycase 'x'", codes::S1QL_PARSE_ERROR);
    assert_error("a ends_with:anycase 'x'", codes::S1QL_PARSE_ERROR);
    assert_error("a in:matchcase ('x')", codes::S1QL_PARSE_ERROR);
    // A word that is not a keyword with a colon is a name.
    assert_clean("in:foo = 1");
}

// ---- s1ql_pipe_in_rule ---------------------------------------------------------------------

#[test]
fn a_pipe_is_the_pipe_code_at_the_pipe() {
    assert_error("a = 1 | limit 1", codes::S1QL_PIPE_IN_RULE);
    assert_eq!(first_span("a = 1 | limit 1"), "|");
    assert_error("(a = 1 | group by x)", codes::S1QL_PIPE_IN_RULE);
    assert_error("| limit 1", codes::S1QL_PIPE_IN_RULE);
    assert_eq!(first_span("(a = 1 | b | c"), "|");
}

/// A pipe is a syntax error at its own offset: the first of the two by offset gets the one
/// diagnostic, which is the pipe's only when the pipe comes first.
#[test]
fn an_earlier_syntax_error_wins_over_a_pipe_and_a_pipe_wins_over_a_later_one() {
    for source in [
        "(a = ] | b",
        "a = ) | limit 1",
        "a = 7zip | limit 1",
        "a = 1 b = ] | c",
        "a @ b | c",
        "a = 1.2.3 | limit 1",
    ] {
        assert_error(source, codes::S1QL_PARSE_ERROR);
        let near = first_span(source);
        assert_ne!(near, "|", "{source:?}");
    }
    assert_eq!(first_span("(a = ] | b | c"), "]");
    assert_error("a = 1 | b = ]", codes::S1QL_PIPE_IN_RULE);
    assert_error("a = | limit 1", codes::S1QL_PIPE_IN_RULE);
    assert_error("a = 1 | b @ c", codes::S1QL_PIPE_IN_RULE);
    assert_error("a = (1 | b", codes::S1QL_PIPE_IN_RULE);
}

/// The first pipe is read off the tree only before the first character the lexer refuses.
#[test]
fn the_first_pipe_is_none_after_a_refused_character() {
    let pipe = |source: &str| check::first_pipe(&crate::parser::parse(source).0);
    assert_eq!(
        pipe("a = 1 | b @ c"),
        Some(opentide_core::ByteSpan::new(6, 7))
    );
    assert_eq!(pipe("a @ b | c"), None);
    assert_eq!(pipe("a = 1"), None);
}

#[test]
fn a_double_pipe_a_string_and_a_comment_hold_no_pipe() {
    assert_clean("a = 1 || b = 2");
    assert_clean("a = 'x | y'");
    assert_clean("a = 1 // | limit 1");
    assert_clean("a matches 'x|y'");
    assert_clean("a = r'x|y'");
    assert_clean("a = \"\"\"x|y\"\"\"");
}

#[test]
fn a_pipe_after_a_character_the_lexer_refuses_is_a_syntax_error() {
    // The lexer's refusal comes first: that error is the one reported.
    assert_error("a = 'x | limit 1", codes::S1QL_PARSE_ERROR);
}

// ---- s1ql_bare_star ------------------------------------------------------------------------

#[test]
fn a_star_that_is_no_search_is_refused() {
    assert_error("*", codes::S1QL_BARE_STAR);
    assert_error("* = 'x'", codes::S1QL_BARE_STAR);
    assert_error("// c\n *", codes::S1QL_BARE_STAR);
    assert_error("* and a = 1", codes::S1QL_BARE_STAR);
    assert_eq!(first_span("  *"), "*");
}

#[test]
fn a_star_that_is_presence_or_a_search_is_not() {
    assert_clean("a = *");
    assert_clean("a = 1 and b = *");
    assert_clean("!(a = *)");
    assert_clean("a * 2 > 3");
    assert_warning("* contains 'x'", codes::S1QL_ALL_FIELD_SEARCH);
    assert_warning("* matches 'x'", codes::S1QL_ALL_FIELD_SEARCH);
    assert_warning("* contains:matchcase 'x'", codes::S1QL_ALL_FIELD_SEARCH);
}

/// SentinelOne documents `field = 'x' * contains 'y'` (the PowerQuery references' pitfalls and
/// the long-running-query API page): a `*` whose next token is `contains` or `matches` starts a
/// term of its own, after an operand too.
#[test]
fn a_star_before_a_text_operator_after_a_term_is_a_search_not_a_product() {
    for source in [
        "dataSource.name='MySource' * contains 'evil.com'",
        "dataSource.name = 'MySource' * matches 'evil[.]com'",
        "a = 1 * contains:matchcase 'x'",
        "a = 1 * CONTAINS:ANYCASE 'x'",
        "a = 1 * matches:matchcase 'x'",
        "a = (1) * contains 'x'",
        "lower(a) * contains 'x'",
    ] {
        assert!(crate::debug_errors(source).is_empty(), "{source:?}");
        assert_warning(source, codes::S1QL_ALL_FIELD_SEARCH);
    }
    // A bad modifier is the operator's error, not a multiplication's.
    assert_error("a = 1 * matches:anycase 'x'", codes::S1QL_PARSE_ERROR);
    // Every other `*` after an operand is a multiplication.
    for source in [
        "a * 2 > 3",
        "a = b * c",
        "a * in ('x')",
        "a * starts_with 'x'",
    ] {
        assert!(
            !found(source).contains(&codes::S1QL_ALL_FIELD_SEARCH.to_owned()),
            "{source:?}"
        );
    }
}

// ---- s1ql_not_star -------------------------------------------------------------------------

#[test]
fn a_star_after_not_equal_is_refused() {
    assert_error("src.process.name != *", codes::S1QL_NOT_STAR);
    assert_error("a = 1 and b != *", codes::S1QL_NOT_STAR);
    assert_clean("src.process.name != 'x'");
    assert_clean("src.process.name = *");
    assert_clean("src.process.name != null");
    assert_clean("a != b");
}

// ---- s1ql_null_comparison ------------------------------------------------------------------

#[test]
fn a_comparison_with_null_is_refused() {
    assert_error("src.process.name = null", codes::S1QL_NULL_COMPARISON);
    assert_error("src.process.name == null", codes::S1QL_NULL_COMPARISON);
    assert_error("src.process.name == NULL", codes::S1QL_NULL_COMPARISON);
    assert_clean("src.process.name != null");
    assert_clean("src.process.name = 'null'");
    assert_clean("src.process.name = *");
    assert_clean("src.process.name > 1");
}

// ---- s1ql_unparenthesised_negation ---------------------------------------------------------

#[test]
fn a_negation_that_binds_to_the_field_is_refused() {
    assert_error(
        "!src.process.name contains 'svchost'",
        codes::S1QL_UNPARENTHESISED_NEGATION,
    );
    assert_error("NOT a = 'y'", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("not a != 'y'", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("not a == 'y'", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("not a in ('x')", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("not a contains 'x'", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("not a matches 'x'", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error(
        "not a starts_with 'x'",
        codes::S1QL_UNPARENTHESISED_NEGATION,
    );
    assert_error("not a ends_with 'x'", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("!a.b", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("a = 1 and !b", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("a not in ('x', 'y')", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("a not contains 'x'", codes::S1QL_UNPARENTHESISED_NEGATION);
    assert_error("a NOT MATCHES 'x'", codes::S1QL_UNPARENTHESISED_NEGATION);
}

#[test]
fn a_negation_of_a_group_or_a_call_is_right() {
    assert_clean("!(a contains 'x')");
    assert_clean("NOT (a = 'y')");
    assert_clean("!net_rfc1918(dst.ip.address)");
    assert_clean("not lower(a) = 'x'");
    assert_clean("!(a = 1) and !(b = 2)");
    // A `not` no comparison follows is left to SentinelOne's reading (a text search).
    assert_clean("a = 1 not b");
    assert_clean("a = 1 and not b");
}

#[test]
fn the_negation_is_reported_at_the_negated_text() {
    assert_eq!(first_span("!a.b contains 'x'"), "!a.b");
    assert_eq!(first_span("a not in ('x')"), "not in");
}

// ---- s1ql_legacy_operator ------------------------------------------------------------------

#[test]
fn a_1_0_operator_is_an_error() {
    for source in [
        "a ContainsCIS 'x'",
        "a StartsWithCIS 'x'",
        "a EndsWithCIS 'x'",
        "a RegExp 'x'",
        "a In Contains ('x')",
        "a In AnyCase ('x')",
    ] {
        assert_error(source, codes::S1QL_LEGACY_OPERATOR);
    }
    assert_eq!(first_span("a In  Contains ('x')"), "In  Contains");
}

#[test]
fn the_2_0_spellings_are_not_legacy() {
    assert_clean("a contains 'x'");
    assert_clean("a containscis 'x'");
    assert_clean("a regexp 'x'");
    assert_clean("a = 'ContainsCIS'");
    assert_clean("a in ('x')");
    assert_clean("a IN ('x')");
    assert_clean("a in:anycase ('x')");
}

#[test]
fn the_word_in_before_a_list_is_a_warning() {
    assert_warning("a In ('x')", codes::S1QL_LEGACY_OPERATOR);
    assert_eq!(first_span("a In ('x')"), "In");
}

// ---- s1ql_shortcut_field -------------------------------------------------------------------

#[test]
fn a_shortcut_is_refused() {
    assert_error("#hash = 'abc'", codes::S1QL_SHORTCUT_FIELD);
    assert_error("#cmdline contains 'x'", codes::S1QL_SHORTCUT_FIELD);
    assert_error("#notinthecatalogue = 1", codes::S1QL_SHORTCUT_FIELD);
    assert_eq!(first_span("a = 1 and #hash = 'abc'"), "#hash");
    assert_clean("field\\#name = 1");
    assert_clean("a = '#hash'");
    assert_clean("a = 1 // #hash");
}

// ---- s1ql_any_quoted_field -----------------------------------------------------------------

#[test]
fn a_quoted_name_in_a_field_set_is_refused() {
    assert_error(
        "any(actor.email, 'Source User') = 'x'",
        codes::S1QL_ANY_QUOTED_FIELD,
    );
    assert_error("all(a, \"b\") contains 'x'", codes::S1QL_ANY_QUOTED_FIELD);
    assert_error("ANY(a, r'b') = 'x'", codes::S1QL_ANY_QUOTED_FIELD);
    assert_eq!(first_span("any(a, 'b c') = 'x'"), "'b c'");
    assert_clean("any(actor.email, Source\\ User) contains 'x'");
    assert_clean("any(a, b) = 'x'");
    assert_clean("all(a) = 'x'");
}

// ---- s1ql_indexed_array and s1ql_bracket_key -----------------------------------------------

#[test]
fn an_indexed_array_is_refused_and_the_wildcard_is_not() {
    assert_error("resources[0].name = 'x'", codes::S1QL_INDEXED_ARRAY);
    assert_error("a[12] = 1", codes::S1QL_INDEXED_ARRAY);
    assert_eq!(first_span("resources[0].name = 'x'"), "[0]");
    assert_clean("resources[*].name = 'x'");
    assert_clean("resources.name = 'x'");
}

#[test]
fn a_quoted_indexed_name_is_refused_where_a_field_stands() {
    assert_error("'a[0].b'", codes::S1QL_INDEXED_ARRAY);
    assert_error("x = 1 and 'a[0].b'", codes::S1QL_INDEXED_ARRAY);
    assert_error("x = 1 or 'a[0].b'", codes::S1QL_INDEXED_ARRAY);
    assert_error("x = 1 'a[0].b'", codes::S1QL_INDEXED_ARRAY);
    assert_clean("x = 'a[0].b'");
    assert_clean("x contains ('a[0].b')");
    assert_clean("('a[0].b')");
    assert_clean("x = 1 and ('a[0].b')");
    assert_clean("lower('a[0].b') = 1");
    assert_clean("'a[*].b'");
    assert_clean("'a[b].c'");
    assert_clean("'[0]'");
}

/// A quoted name is the left side of a comparison too, outside any group; free text that holds
/// `name[1]` is no name (SentinelOne's linter matches the whole string against
/// `[A-Za-z_][\w.]*\[\d+\][\w.]*`).
#[test]
fn a_quoted_indexed_name_on_the_left_of_a_comparison_is_refused() {
    assert_error("'a[0].b' = 'x'", codes::S1QL_INDEXED_ARRAY);
    assert_error("'a[0].b' == 'x'", codes::S1QL_INDEXED_ARRAY);
    assert_error("'a[0].b' contains 'x'", codes::S1QL_INDEXED_ARRAY);
    assert_error("'a[0].b' matches 'x'", codes::S1QL_INDEXED_ARRAY);
    assert_error("'a[0].b' in ('x', 'y')", codes::S1QL_INDEXED_ARRAY);
    assert_error("x = 1 and 'a[0].b' = 'x'", codes::S1QL_INDEXED_ARRAY);
    assert_error("x = 1 or 'a[0].b' contains 'x'", codes::S1QL_INDEXED_ARRAY);
    assert_eq!(first_span("x = 1 and 'a[0].b' = 'x'"), "'a[0].b'");
    // On the right, in a group, or as a call's argument it is a value.
    assert_clean("x = 'a[0].b'");
    assert_clean("x contains 'a[0].b'");
    assert_clean("('a[0].b' = 'x')");
    assert_clean("x = 1 and ('a[0].b' contains 'x')");
    assert_clean("lower('a[0].b') = 'x'");
    assert_clean("'a[*].b' = 'x'");
}

#[test]
fn free_text_that_holds_an_index_is_not_a_field_name() {
    for text in [
        "failed for user list[1] now",
        "list[1] now",
        "see list[1]",
        "a[0] b",
        "a[0].b[1]",
        "a[0",
        "a[]",
        "a[x]",
        "1a[0]",
        "[0]",
        ".a[0]",
        "a-b[0]",
    ] {
        assert_clean(&format!("'{text}'"));
        assert_clean(&format!("'{text}' = 'x'"));
    }
    for name in ["a[0]", "a[12].b", "_a.b[3].c.d", "a.b[0]", "a[0].b"] {
        assert_error(&format!("'{name}'"), codes::S1QL_INDEXED_ARRAY);
        assert_error(&format!("'{name}' = 'x'"), codes::S1QL_INDEXED_ARRAY);
    }
}

#[test]
fn a_bracketed_key_is_refused() {
    assert_error("a.b['key'] = 'x'", codes::S1QL_BRACKET_KEY);
    assert_error("a[\"k\"] = 1", codes::S1QL_BRACKET_KEY);
    assert_error("a[r'k'] = 1", codes::S1QL_BRACKET_KEY);
    assert_eq!(first_span("a.b['key'] = 'x'"), "['key']");
    assert_clean("a.b[*] = 'x'");
}

// ---- s1ql_backtick -------------------------------------------------------------------------

#[test]
fn the_backtick_message_names_what_to_write() {
    let message = |source: &str| analyze(source).diagnostics[0].message.clone();
    assert!(message("`src.process.name` = 'x'").contains("write src.process.name bare"));
    assert!(!message("`a`").contains("(the closing"));
    // No name between the backticks, or a name with a space: no `write  bare`.
    for source in ["`", "a = `", "`` = 1", "`a b` = 1", "`abc def"] {
        let text = message(source);
        assert!(
            text.contains("name the field without backticks"),
            "{source:?}: {text}"
        );
        assert!(!text.contains("write  bare"), "{source:?}: {text}");
    }
    assert!(message("`abc").contains("the closing backtick is missing"));
}

#[test]
fn a_backtick_name_is_refused() {
    assert_error("`src.process.name` = 'x'", codes::S1QL_BACKTICK);
    assert_error("`unterminated", codes::S1QL_BACKTICK);
    assert_eq!(first_span("a = 1 and `b` = 2"), "`b`");
    assert_clean("a = 'x`y'");
    assert_clean("a = 1 // `b`");
    assert_clean("a = r'`b`'");
}

// ---- s1ql_anycase_eq -----------------------------------------------------------------------

#[test]
fn an_anycase_equality_is_refused() {
    assert_error("a =:anycase 'x'", codes::S1QL_ANYCASE_EQ);
    assert_error("a ==:anycase 'x'", codes::S1QL_ANYCASE_EQ);
    assert_error("a =:ANYCASE 'x'", codes::S1QL_ANYCASE_EQ);
    assert_eq!(first_span("a ==:anycase 'x'"), "==:anycase");
    assert_clean("a in:anycase ('x')");
    assert_clean("a = 'x'");
    // A colon after the name that follows is the name's own.
    assert_clean("a =:anycasex");
}

// ---- s1ql_unknown_function -----------------------------------------------------------------

#[test]
fn a_call_the_catalogue_does_not_list_is_refused() {
    assert_error("round(a) > 1", codes::S1QL_UNKNOWN_FUNCTION);
    assert_error("count_distinct(a) > 1", codes::S1QL_UNKNOWN_FUNCTION);
    assert_error("a.round(1) > 1", codes::S1QL_UNKNOWN_FUNCTION);
    assert_error("lower(a).round(1) > 1", codes::S1QL_UNKNOWN_FUNCTION);
    assert_eq!(first_span("a = 1 and round(b) > 1"), "round");
    assert_clean("lower(a) = 'x'");
    assert_clean("LOWER(a) = 'x'");
    assert_clean("a.substr(1) = 'x'");
    assert_clean("lower(a).len() > 1");
    assert_clean("net_ipsubnet(a, '10.0.0.0/8')");
    // `any` and `all` are field sets, not calls; a name that is no call is a field.
    assert_clean("any(a, b) = 1");
    assert_clean("round = 1");
}

// ---- s1ql_regex_backslash ------------------------------------------------------------------

#[test]
fn a_dropped_backslash_before_a_letter_or_an_operator_is_an_error() {
    for pattern in [
        r"a matches '\d+'",
        r"a matches '\w'",
        r"a matches 'x\+'",
        r"a matches 'x\*'",
        r"a matches 'x\?'",
        r"a matches 'x\(y\)'",
        r"a matches 'x\['",
        r"a matches 'x\]'",
        r"a matches 'x\{2}'",
        r"a matches 'x\|y'",
        r"a matches '\^x'",
        r"a matches 'x\$'",
        r"a matches '[a\-z]'",
        r"a matches '\0'",
        r"a matches ('x', '\d')",
        r#"a matches "\d""#,
        r"a matches:matchcase '\d'",
    ] {
        assert_error(pattern, codes::S1QL_REGEX_BACKSLASH);
    }
}

#[test]
fn a_dropped_backslash_before_other_punctuation_is_a_warning() {
    for pattern in [
        r"a matches 'x\.exe'",
        r"a matches 'x\@y'",
        r"a matches 'x\#y'",
        r"a matches 'x\%y'",
        r"a matches 'x\_y'",
        r"a matches 'x\~y'",
    ] {
        assert_warning(pattern, codes::S1QL_REGEX_BACKSLASH);
    }
}

#[test]
fn a_dropped_backslash_that_changes_nothing_is_not_reported() {
    for pattern in [
        r"a matches 'x\/y'",
        r"a matches 'x\:y'",
        r"a matches 'x\-y'",
        r"a matches 'x\ y'",
        r"a matches '\\d+'",
        r"a matches '\\\\.'",
        r"a matches 'it\'s'",
        r#"a matches "say \"x\"""#,
        r"a matches r'\d+'",
        r"a matches R'\d+'",
        r#"a matches r"\d+""#,
        r#"a matches """\d+""""#,
        r#"a = $"\d+""#,
        r"a contains '\d+'",
    ] {
        assert!(
            !found(pattern).contains(&codes::S1QL_REGEX_BACKSLASH.to_owned()),
            "{pattern}"
        );
    }
}

#[test]
fn the_first_error_wins_over_a_warning_of_the_same_pattern() {
    assert_error(r"a matches 'x\.y\d'", codes::S1QL_REGEX_BACKSLASH);
    assert_error(r"a matches 'x\d\.y'", codes::S1QL_REGEX_BACKSLASH);
    assert_eq!(first_span(r"a matches '\d'"), r"'\d'");
}

#[test]
fn a_dash_is_a_class_range_only_inside_brackets() {
    assert_error(r"a matches '[a\-z]'", codes::S1QL_REGEX_BACKSLASH);
    assert_clean(r"a matches 'a\-z'");
    assert_clean(r"a matches '[a-z]\-x'");
    assert_error(r"a matches '[a-z]\d'", codes::S1QL_REGEX_BACKSLASH);
    // A class that is closed no longer is one.
    assert_clean(r"a matches '[a]\-b'");
}

/// A `[` after a backslash the string keeps (`\\[`) is the regex's escaped bracket, not a class.
#[test]
fn a_bracket_after_a_kept_backslash_opens_no_class() {
    assert_clean(r"a matches '\\[\-\\]'");
    assert_clean(r"a matches '\\[a\-z\\]'");
    // Two kept backslashes are an escaped backslash: the bracket after them opens a class.
    assert_error(r"a matches '\\\\[a\-z]'", codes::S1QL_REGEX_BACKSLASH);
    assert_error(r"a matches '[a\-z]'", codes::S1QL_REGEX_BACKSLASH);
    // And a `]` after one does not close the class it is in.
    assert_error(r"a matches '[\\]\-]'", codes::S1QL_REGEX_BACKSLASH);
}

// ---- s1ql_literal_backslash ----------------------------------------------------------------

#[test]
fn a_single_backslash_in_a_plain_string_is_a_warning() {
    assert_warning(r"a = 'C:\Temp'", codes::S1QL_LITERAL_BACKSLASH);
    assert_warning(r#"a = "C:\Temp""#, codes::S1QL_LITERAL_BACKSLASH);
    assert_warning(r"a in ('x', 'C:\Temp')", codes::S1QL_LITERAL_BACKSLASH);
    assert_warning(r"a contains 'C:\Temp'", codes::S1QL_LITERAL_BACKSLASH);
    assert_warning(r"a = 'x\.y'", codes::S1QL_LITERAL_BACKSLASH);
    assert_eq!(first_span(r"a = 'C:\Temp'"), r"'C:\Temp'");
}

#[test]
fn a_kept_escape_a_raw_string_and_a_pattern_have_no_literal_backslash() {
    assert_clean(r"a = 'C:\\Temp'");
    assert_clean(r"a = 'it\'s'");
    assert_clean(r#"a = "say \"x\"""#);
    assert_clean(r"a = r'C:\Temp'");
    assert_clean(r#"a = """C:\Temp""""#);
    assert_clean(r"a = ''");
    assert_clean(r#"$"C:\Temp""#);
    // The pattern of `matches` has its own check.
    assert!(!found(r"a matches '\d'").contains(&codes::S1QL_LITERAL_BACKSLASH.to_owned()));
}

#[test]
fn the_text_before_a_matches_is_no_pattern() {
    // The literal on the left of `matches` is a plain string; one after an `and` is a plain one.
    assert_eq!(
        found(r"'C:\x' matches 'a' and b = 'C:\y'"),
        [codes::S1QL_LITERAL_BACKSLASH, codes::S1QL_LITERAL_BACKSLASH]
    );
    assert_eq!(
        found(r"a matches 'x' and b = 'C:\y'"),
        [codes::S1QL_LITERAL_BACKSLASH]
    );
}

// ---- s1ql_regex_dot ------------------------------------------------------------------------

#[test]
fn an_unescaped_dot_between_word_characters_is_a_warning() {
    assert_warning("a matches 'a.b'", codes::S1QL_REGEX_DOT);
    assert_warning("a matches 'evil.com'", codes::S1QL_REGEX_DOT);
    assert_warning("a matches 'x_.y'", codes::S1QL_REGEX_DOT);
    assert_warning("a matches '1.2'", codes::S1QL_REGEX_DOT);
    assert_warning("a matches ('ok', 'a.b')", codes::S1QL_REGEX_DOT);
    assert_warning("a matches r'a.b'", codes::S1QL_REGEX_DOT);
    assert_warning(r"a matches 'x\\\\y.z'", codes::S1QL_REGEX_DOT);
}

#[test]
fn an_escaped_dot_and_the_dots_that_mean_any_character_are_not() {
    assert_clean(r"a matches 'a\\.b'");
    assert_clean(r"a matches r'a\.b'");
    assert_clean("a matches '.*'");
    assert_clean("a matches 'a.*b'");
    assert_clean("a matches 'a.'");
    assert_clean("a matches '.a'");
    assert_clean("a matches 'a .b'");
    assert_clean("a matches '[a.b]'");
    assert_clean("a = 'a.b'");
    assert_clean("a contains 'a.b'");
}

/// The `$"…"` shorthand is a `matches` pattern with single backslashes: the dot and the length
/// checks read the text as written, and no backslash check applies.
#[test]
fn the_regex_shorthand_gets_the_dot_and_the_length_checks() {
    assert_warning(r#"$"a.b""#, codes::S1QL_REGEX_DOT);
    assert_warning(r#"$"evil.com""#, codes::S1QL_REGEX_DOT);
    assert_clean(r#"$"a\.b""#);
    assert_clean(r#"$"a.*b""#);
    assert_clean(r#"$"[a.b]""#);
    assert_clean(r#"$"powershell\s+-enc""#);
    // 1,000 bytes as written fit, 1,001 do not; a backslash counts as the byte it is.
    assert_clean(&format!("$\"{}\"", "x".repeat(1000)));
    assert_error(
        &format!("$\"{}\"", "x".repeat(1001)),
        codes::S1QL_REGEX_TOO_LONG,
    );
    assert_clean(&format!("$\"{}\"", "\\d".repeat(500)));
    assert_error(
        &format!("$\"{}\"", "\\d".repeat(501)),
        codes::S1QL_REGEX_TOO_LONG,
    );
    // A dot finding and a length finding are each reported; a single backslash is no finding.
    assert_report(
        &format!("$\"a.b{}\"", "x".repeat(1000)),
        &[
            (codes::S1QL_REGEX_TOO_LONG, Severity::Error),
            (codes::S1QL_REGEX_DOT, Severity::Warning),
        ],
    );
}

#[test]
fn a_pattern_with_a_backslash_finding_has_no_dot_finding() {
    assert_error(r"a matches 'a\d.b'", codes::S1QL_REGEX_BACKSLASH);
    assert_warning(r"a matches 'a\.b'", codes::S1QL_REGEX_BACKSLASH);
    assert_report(
        r"a matches 'a.b' and c matches 'x\d'",
        &[
            (codes::S1QL_REGEX_DOT, Severity::Warning),
            (codes::S1QL_REGEX_BACKSLASH, Severity::Error),
        ],
    );
}

// ---- s1ql_regex_too_long -------------------------------------------------------------------

#[test]
fn a_pattern_of_more_than_a_thousand_bytes_is_refused() {
    let at = |n: usize| format!("a matches '{}'", "x".repeat(n));
    assert_clean(&at(1000));
    assert_error(&at(1001), codes::S1QL_REGEX_TOO_LONG);
    assert_error(
        &format!("a matches r'{}'", "x".repeat(1001)),
        codes::S1QL_REGEX_TOO_LONG,
    );
    assert_clean(&format!("a matches r'{}'", "x".repeat(1000)));
    assert_error(
        &format!("a matches \"\"\"{}\"\"\"", "x".repeat(1001)),
        codes::S1QL_REGEX_TOO_LONG,
    );
    assert_error(
        &format!("a matches ('y', '{}')", "x".repeat(1001)),
        codes::S1QL_REGEX_TOO_LONG,
    );
    assert_error(
        &format!("a matches:matchcase '{}'", "x".repeat(1001)),
        codes::S1QL_REGEX_TOO_LONG,
    );
}

#[test]
fn the_length_counts_the_bytes_after_the_escapes_are_read() {
    // 600 doubled backslashes are 1,200 bytes of source and 600 of pattern.
    assert_clean(&format!("a matches '{}'", "\\\\".repeat(600)));
    // 501 two-byte characters are 1,002 bytes.
    assert_error(
        &format!("a matches '{}'", "é".repeat(501)),
        codes::S1QL_REGEX_TOO_LONG,
    );
    assert_clean(&format!("a matches '{}'", "é".repeat(500)));
    // Only a `matches` pattern is held to the ceiling.
    assert_clean(&format!("a = '{}'", "x".repeat(2000)));
    assert_clean(&format!("a contains '{}'", "x".repeat(2000)));
}

// ---- s1ql_contradiction --------------------------------------------------------------------

#[test]
fn one_field_equal_to_two_literals_is_a_contradiction() {
    assert_error("x = 'a' AND x = 'b'", codes::S1QL_CONTRADICTION);
    assert_error("x = 1 x = 2", codes::S1QL_CONTRADICTION);
    assert_error("x == 'a' and x = 'b'", codes::S1QL_CONTRADICTION);
    assert_error("x = 'a' && y = 1 && x = 'b'", codes::S1QL_CONTRADICTION);
    assert_error("x = 1 and x = '2'", codes::S1QL_CONTRADICTION);
    assert_error("x = true and x = false", codes::S1QL_CONTRADICTION);
    assert_error("x = -1 and x = 1", codes::S1QL_CONTRADICTION);
    // An `or` inside a string is no `or`.
    assert_error("x = 'or' and x = '||'", codes::S1QL_CONTRADICTION);
    assert_eq!(first_span("x = 'a' and x = 'b'"), "x = 'b'");
}

#[test]
fn one_contradiction_is_reported_once_per_field() {
    assert_eq!(
        found("x = 1 and x = 2 and x = 3 and y = 'a' and y = 'b'"),
        [codes::S1QL_CONTRADICTION, codes::S1QL_CONTRADICTION]
    );
}

/// `[*]` is any element: two elements can each carry one of the values.
#[test]
fn a_field_with_an_accessor_is_no_contradiction() {
    assert_clean("resources[*].name = 'a' and resources[*].name = 'b'");
    assert_clean("resources[*].name = 'a' resources[*].name = 'b'");
    assert_clean("a.b[*].c = 1 and a.b[*].c = 2");
    // The field next to it, without one, still is.
    assert_error(
        "resources[*].name = 'a' and resources[*].name = 'b' and x = 1 and x = 2",
        codes::S1QL_CONTRADICTION,
    );
}

/// Only a `-` before a number makes it negative: `!1` and `not 1` are no literal of the field.
#[test]
fn a_negation_that_is_no_minus_is_no_value_of_the_field() {
    assert!(!found("x = !1 and x = 1").contains(&codes::S1QL_CONTRADICTION.to_owned()));
    assert!(!found("x = not 1 and x = 1").contains(&codes::S1QL_CONTRADICTION.to_owned()));
    assert_error("x = -1 and x = 1", codes::S1QL_CONTRADICTION);
}

#[test]
fn the_same_literal_twice_or_an_or_is_no_contradiction() {
    assert_clean("x = 'a' and x = 'a'");
    assert_clean("x = 1 and x = 1.0");
    assert_clean("x = 1 and x = '1'");
    assert_clean("x = 1_000 and x = 1000");
    assert_clean("x = 'a' and y = 'b'");
    assert_clean("x = 'a' or x = 'b'");
    assert_clean("x = 'a' || x = 'b'");
    assert_clean("x = 'a' and x = 'b' or y = 1");
    assert_clean("x = 'a' and (y = 1 or x = 'b')");
    assert_clean("x = 'a' and (x = 'b')");
    assert_clean("x = 'a' and !(x = 'b')");
    assert_clean("x = 'a' and not (x = 'b')");
    assert_clean("x != 'a' and x != 'b'");
    assert_clean("x in ('a') and x in ('b')");
    assert_clean("x contains 'a' and x contains 'b'");
    assert_clean("x = y and x = z");
    assert_clean("x = 'a'");
    assert_clean("x.y = 'a' and x.z = 'b'");
    assert_clean("x = 'a' and X = 'b'");
}

/// The specification judges a rule body with no `or` anywhere, one in a group included.
#[test]
fn an_or_in_a_group_leaves_the_chain_of_a_rule_body_unjudged() {
    assert_clean("x = 'a' and x = 'b' and (y = 1 or z = 2)");
    assert_clean("x = 'a' and x = 'b' and (y = 1 || z = 2)");
    assert_error(
        "x = 'a' and x = 'b' and (y = 1 and z = 2)",
        codes::S1QL_CONTRADICTION,
    );
}

// ---- s1ql_hyphen_field ---------------------------------------------------------------------

#[test]
fn a_hyphen_between_two_dotted_parts_is_a_warning() {
    assert_warning(
        "src.process.pid-tgt.process.pid > 3",
        codes::S1QL_HYPHEN_FIELD,
    );
    assert_warning("a.b-c.d = 1", codes::S1QL_HYPHEN_FIELD);
    assert_warning("a.b-c.d-e.f = 1", codes::S1QL_HYPHEN_FIELD);
    assert_eq!(first_span("x = 1 and a.b-c.d = 1"), "a.b-c.d");
}

#[test]
fn a_hyphen_that_is_a_subtraction_or_part_of_a_word_is_not() {
    assert_clean("a.b - c.d > 3");
    assert_clean("a.b -c.d > 3");
    assert_clean("a-b = 1");
    assert_clean("a.b-c = 1");
    assert_clean("a-b.c = 1");
    assert_clean("src.process.name = 1");
    assert_clean("a.b\\-c.d = 1");
    assert_clean("a = 'x.y-z.w'");
    assert_clean("a.b-1.d = 1");
}

// ---- s1ql_all_field_search -----------------------------------------------------------------

#[test]
fn an_all_fields_search_is_a_warning_at_any_position() {
    assert_warning("* contains 'evil.com'", codes::S1QL_ALL_FIELD_SEARCH);
    assert_warning("a = 1 and * matches 'x'", codes::S1QL_ALL_FIELD_SEARCH);
    assert_eq!(first_span("* contains 'x'"), "*");
    assert_clean("a contains 'x'");
    assert_clean("a = *");
    assert_clean("a * 2 > 1");
}

// ---- s1ql_event_type_case ------------------------------------------------------------------

#[test]
fn a_value_that_matches_a_catalogue_value_only_without_case_is_a_warning() {
    assert_warning(
        "event.type = 'process creation'",
        codes::S1QL_EVENT_TYPE_CASE,
    );
    assert_warning(
        "event.type == 'PROCESS CREATION'",
        codes::S1QL_EVENT_TYPE_CASE,
    );
    assert_warning(
        "event.type != 'process creation'",
        codes::S1QL_EVENT_TYPE_CASE,
    );
    assert_warning(
        "event.type in ('Process Creation', 'file modification')",
        codes::S1QL_EVENT_TYPE_CASE,
    );
    assert_warning("event.category = 'PROCESS'", codes::S1QL_EVENT_TYPE_CASE);
    assert_eq!(
        first_span("event.type = 'process creation'"),
        "'process creation'"
    );
}

#[test]
fn an_exact_value_an_unknown_one_and_the_other_operators_are_not() {
    assert_clean("event.type = 'Process Creation'");
    assert_clean("event.category = 'process'");
    assert_clean("event.type = 'Not A Documented Type'");
    assert_clean("event.type in:anycase ('process creation')");
    assert_clean("event.type contains 'process creation'");
    assert_clean("event.type = 5");
    assert_clean("event.type = event.category");
    assert_clean("other.type = 'process creation'");
    assert_clean("event.kind = 'process creation'");
    assert_clean("event.type[*] = 'process creation'");
}

// ---- s1ql_field_near_miss ------------------------------------------------------------------

/// The diagnostics of `source`: (code, severity, suggestion, the text of the range).
fn hints(source: &str) -> Vec<(String, Severity, Option<String>, String)> {
    let lines = LineIndex::new(source);
    analyze(source)
        .diagnostics
        .into_iter()
        .map(|d| {
            let text = source[lines.offset(d.range.start)..lines.offset(d.range.end)].to_owned();
            (d.code, d.severity, d.suggestion, text)
        })
        .collect()
}

/// Asserts that `source` has exactly one finding, the hint for `written`, suggesting `meant`.
#[track_caller]
fn assert_near_miss(source: &str, written: &str, meant: &str) {
    assert_eq!(
        hints(source),
        [(
            codes::S1QL_FIELD_NEAR_MISS.to_owned(),
            Severity::Hint,
            Some(meant.to_owned()),
            written.to_owned()
        )],
        "{source:?}"
    );
}

#[test]
fn a_field_one_edit_from_a_catalogued_one_is_a_hint_with_the_suggestion() {
    // A transposition, a deletion, an insertion, a substitution, a case slip: one edit each.
    assert_near_miss(
        "src.process.nmae = 'cmd.exe'",
        "src.process.nmae",
        "src.process.name",
    );
    assert_near_miss(
        "src.process.nam = 'cmd.exe'",
        "src.process.nam",
        "src.process.name",
    );
    assert_near_miss(
        "src.process.namee = 'cmd.exe'",
        "src.process.namee",
        "src.process.name",
    );
    assert_near_miss(
        "src.process.namx = 'cmd.exe'",
        "src.process.namx",
        "src.process.name",
    );
    assert_near_miss(
        "src.process.Name = 'cmd.exe'",
        "src.process.Name",
        "src.process.name",
    );
    assert_near_miss(
        "endpoint.nam contains 'dc'",
        "endpoint.nam",
        "endpoint.name",
    );
    // `suggests Replacement`: the suggestion is the name to write in its place.
    assert_eq!(
        codes::suggestion_kind(codes::S1QL_FIELD_NEAR_MISS),
        Some(codes::SuggestionKind::Replacement)
    );
}

#[test]
fn the_hint_is_never_an_error_or_a_warning_and_follows_the_nearest_field() {
    let report = report("src.process.nmae = 'x'");
    assert_eq!(
        report,
        [(codes::S1QL_FIELD_NEAR_MISS.to_owned(), Severity::Hint)]
    );
    // `src.process.pid` and `src.process.uid` are both one edit from `src.process.pxd`'s
    // neighbours; of the catalogued fields within the bound the shared rule picks the
    // nearest start: a name one edit from two fields suggests the better-matching one.
    let result = hints("tgt.process.pid2 = 1");
    assert_eq!(result.len(), 1);
    assert_eq!(result[0].2.as_deref(), Some("tgt.process.pid"));
}

#[test]
fn the_bound_is_one_edit_and_two_from_sixteen_characters() {
    // 15 characters: one edit is a hint, two are not.
    assert_eq!("src.process.pid".len(), 15);
    assert_near_miss("src.process.pix = 1", "src.process.pix", "src.process.pid");
    assert_clean("src.process.pxx = 1");
    // The written name's length decides: 15 characters, two edits from a 16-character field.
    assert_eq!("tgt.process.nam".len(), 15);
    assert_near_miss("tgt.process.nam = 1", "tgt.process.nam", "tgt.process.name");
    assert_eq!("tgt.process.na".len(), 14);
    assert_clean("tgt.process.na = 1");
    // 16 characters, two edits (a swap and a substitution): a hint.
    assert_eq!("tgt.process.nmaa".len(), 16);
    assert_near_miss(
        "tgt.process.nmaa = 1",
        "tgt.process.nmaa",
        "tgt.process.name",
    );
    // 17 characters, two insertions: a hint; three are not.
    assert_near_miss(
        "src.process.pidxx = 1",
        "src.process.pidxx",
        "src.process.pid",
    );
    assert_clean("src.process.pidxxx = 1");
    // Two edits and the lengths differ by two: the length screen keeps it.
    assert_near_miss(
        "src.process.cmdlinexx = 1",
        "src.process.cmdlinexx",
        "src.process.cmdline",
    );
}

#[test]
fn a_catalogued_field_and_a_name_that_is_not_near_one_have_no_hint() {
    for field in &Catalog::cached().fields {
        let source = format!("{} = 1", field.name);
        assert_eq!(hints(&source), [], "{source}");
    }
    // Third-party and custom fields: far from every catalogued name.
    assert_clean("vendor.custom.field = 'x'");
    assert_clean("EventType = 'Process Creation' AND TgtProcName contains 'cmd.exe'");
    assert_clean("a.b = 1");
}

#[test]
fn a_name_under_a_catalogued_prefix_is_not_a_near_miss_of_it() {
    // Objects the catalogue lists fields under: a child it does not list is a field of its own.
    assert_clean("src.process.integrityLevel = 'x'");
    assert_clean("tgt.process.parent.name = 'x'");
    assert_clean("event.network.sourcePort = 1");
    assert_clean("endpoint.vendor.custom = 1");
    assert_clean("winEventLog.data.event.eventData.targetUserName = 'x'");
    assert_clean("indicator.metadata.tactics = 'x'");
    // Only a near miss of a sibling is reported.
    assert_near_miss(
        "event.network.directon = 'x'",
        "event.network.directon",
        "event.network.direction",
    );
}

#[test]
fn a_one_segment_name_is_a_field_only_where_a_comparison_or_a_field_set_says_so() {
    // A bare word is a text search, and `message` is a word.
    assert_clean("messages");
    assert_clean("timestamps severty");
    assert_clean("messages and severities");
    // The left side of a comparison, and an argument of `any()` and `all()`, are fields.
    assert_near_miss("messagee = 'x'", "messagee", "message");
    assert_near_miss("severty in (3, 4)", "severty", "severity");
    assert_near_miss(
        "any(messagee, src.process.name) = 'x'",
        "messagee",
        "message",
    );
    assert_near_miss(
        "all(src.process.name, messagee) contains 'x'",
        "messagee",
        "message",
    );
    // The right side is not the left: one hint, for the left.
    assert_near_miss("messagee = messages", "messagee", "message");
    // A dotted or colon name is a field wherever it stands.
    assert_near_miss("src.process.nmae", "src.process.nmae", "src.process.name");
    assert_near_miss(
        "a = src.process.nmae",
        "src.process.nmae",
        "src.process.name",
    );
    assert_near_miss("sca:ingestTim > 1", "sca:ingestTim", "sca:ingestTime");
    assert_near_miss(
        "lower(src.process.nmae) = 'x'",
        "src.process.nmae",
        "src.process.name",
    );
}

#[test]
fn an_accessor_an_escape_a_hyphen_or_a_parse_error_have_no_hint() {
    assert_clean("src.process.nmae[*].x = 1");
    assert_clean("resources[*].name = 1");
    assert_clean("src.process.nmae\\ = 1");
    assert_eq!(
        found("src.process.pid-tgt.process.pid > 3"),
        [codes::S1QL_HYPHEN_FIELD]
    );
    // No other check runs on a query that does not parse.
    assert_error("src.process.nmae = ", codes::S1QL_PARSE_ERROR);
}

#[test]
fn the_hint_sits_beside_the_other_findings_and_hover_is_unchanged() {
    assert_eq!(
        found("src.process.nmae = null"),
        [codes::S1QL_NULL_COMPARISON, codes::S1QL_FIELD_NEAR_MISS]
    );
    let findings = findings("src.process.nmae = 'x'", &Context::RULE);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0].suggestion.as_deref(), Some("src.process.name"));
    // Hover tells a catalogued field and says nothing of one that is not.
    assert!(hover("src.process.name = 1", 5).is_some());
    assert!(hover("src.process.nmae = 1", 5).is_none());
}

/// What the near-miss lookup was before its index: every field measured, the fields under the
/// name's first segment kept when there are any.
fn nearest_by_scanning(name: &str) -> Option<&'static str> {
    let first = |path: &str| path.split_once('.').map_or(path.len(), |(f, _)| f.len());
    let root = &name[..first(name)];
    let len = name.chars().count();
    let limit = if len >= 16 { 2 } else { 1 };
    let fields = &Catalog::cached().fields;
    let rooted = fields.iter().any(|f| &f.name[..first(&f.name)] == root);
    let near = fields
        .iter()
        .map(|f| f.name.as_str())
        .filter(|c| !rooted || &c[..first(c)] == root)
        .filter(|c| c.chars().count().abs_diff(len) <= limit)
        .filter(|c| strsim::osa_distance(c, name) <= limit);
    opentide_core::suggest::best(name, near)
}

/// Every catalogued name, and spellings of it one and two edits away of each kind, a name under an
/// uncatalogued root, and a few with characters beyond ASCII; each with the name it came from (empty
/// for those that came from none).
pub(crate) fn misspellings() -> Vec<(String, String)> {
    let mut names: Vec<(String, String)> = [
        "zzz.process.name",
        "src.process",
        "naïve.field",
        "src.prócess.pid",
        "src.process.pid.",
        "",
        "x",
    ]
    .map(|name| (String::new(), name.to_owned()))
    .into();
    for field in &Catalog::cached().fields {
        let chars: Vec<char> = field.name.chars().collect();
        let mut push = |spelling: Vec<char>| {
            names.push((field.name.clone(), spelling.into_iter().collect()));
        };
        push(chars.clone());
        for at in 0..chars.len() {
            let mut deleted = chars.clone();
            deleted.remove(at);
            let mut inserted = chars.clone();
            inserted.insert(at, 'q');
            let mut substituted = chars.clone();
            substituted[at] = if chars[at] == 'q' { 'w' } else { 'q' };
            let mut swapped = chars.clone();
            if at + 1 < chars.len() {
                swapped.swap(at, at + 1);
            }
            let mut twice = deleted.clone();
            twice.insert(0, 'z');
            let mut apart = substituted.clone();
            apart.swap(0, 1);
            apart.pop();
            for spelling in [deleted, inserted, substituted, swapped, twice, apart] {
                push(spelling);
            }
        }
    }
    names
}

#[test]
fn the_field_index_finds_what_scanning_every_field_finds() {
    let mut hits = 0;
    for (_, name) in misspellings() {
        let fast = check::nearest(&name);
        assert_eq!(fast, nearest_by_scanning(&name), "{name:?}");
        hits += usize::from(fast.is_some());
    }
    assert!(hits > 1000, "the sample must reach the suggestions: {hits}");
}

// ---- Tide-only checks ----------------------------------------------------------------------

fn sub_query(source: &str) -> Vec<(String, Severity)> {
    analyze_with(source, &Context::SUB_QUERY)
        .diagnostics
        .into_iter()
        .map(|d| (d.code, d.severity))
        .collect()
}

#[test]
fn a_sub_query_of_more_than_8192_characters_is_refused() {
    let text = |n: usize| format!("a = '{}'", "x".repeat(n - "a = ''".len()));
    assert_eq!(sub_query(&text(8192)), []);
    assert_eq!(
        sub_query(&text(8193)),
        [(codes::S1QL_SUBQUERY_TOO_LONG.to_owned(), Severity::Error)]
    );
    // Characters, not bytes: 8,192 two-byte characters fit.
    assert_eq!(sub_query(&format!("a = '{}'", "é".repeat(8192 - 6))), []);
    assert_eq!(
        sub_query(&format!("a = '{}'", "é".repeat(8192 - 5))),
        [(codes::S1QL_SUBQUERY_TOO_LONG.to_owned(), Severity::Error)]
    );
    // The same text as a rule body is fine.
    assert_clean(&text(9000));
}

#[test]
fn the_length_diagnostic_covers_what_is_past_the_cap() {
    let source = format!("a = '{}'", "x".repeat(8200));
    let result = analyze_with(&source, &Context::SUB_QUERY);
    let d = &result.diagnostics[0];
    let lines = LineIndex::new(&source);
    assert_eq!(lines.offset(d.range.start), 8192);
    assert_eq!(lines.offset(d.range.end), source.len());
}

#[test]
fn a_sub_query_that_starts_with_a_bang_is_a_warning() {
    assert_eq!(
        sub_query("!(a = 1) AND b = 2"),
        [(
            codes::S1QL_SUBQUERY_LEADING_NOT.to_owned(),
            Severity::Warning
        )]
    );
    assert_eq!(
        sub_query("// why\n  !(a = 1)"),
        [(
            codes::S1QL_SUBQUERY_LEADING_NOT.to_owned(),
            Severity::Warning
        )]
    );
    assert_eq!(sub_query("a = 1 AND !(b = 2)"), []);
    assert_eq!(sub_query("NOT (a = 1) AND b = 2"), []);
    assert_eq!(sub_query("(!(a = 1))"), []);
    // A rule body and a file are not sub-queries.
    assert_clean("!(a = 1) AND b = 2");
}

// ---- The walk, the highlight, the engine ---------------------------------------------------

/// The walk visits each element of the tree once (ADR 0014 §5a): checks and highlight share it.
#[test]
fn one_walk_visits_each_element_once() {
    let source = "a = 1 and !(b contains:matchcase ('x', 'y')) or lower(c).len() > 2 // c\n\
                  any(d, e) = * x matches 'a.b' and #h and `q` and r[0].s = $\"x\"";
    let (root, _) = parser::parse(source);
    let elements = root.descendants_with_tokens().count();
    let before = check::visits();
    let mut tokens = 0;
    check::walk(&root, source, Context::RULE, |_, _| tokens += 1);
    assert_eq!(check::visits() - before, elements);
    assert!(tokens > 0);
    // `analyze_with` walks once too: the highlight is not a second walk.
    let before = check::visits();
    let result = analyze_with(source, &Context::RULE);
    assert_eq!(check::visits() - before, elements);
    assert!(!result.tokens.is_empty());
}

#[test]
fn the_highlight_has_the_captures_of_the_spec() {
    let spec = opentide_highlight::HighlightSpec::shared().expect("spec");
    let source = "src.process.name = 'a' and !(b contains:matchcase ('x', 1_0)) && c matches r'\\d' \
                  || d in:anycase (true, false) any(e, f) = null lower(g) = * round(h) > 1 \
                  #hash i ? j : k resources[*].m = $\"re\" // why\n| n";
    let tokens = crate::highlight(spec, source);
    let capture_of = |text: &str| {
        let start = source.find(text).expect(text);
        tokens
            .iter()
            .find(|t| t.span.start == start)
            .map(|t| t.capture.clone())
    };
    assert_eq!(capture_of("src.process.name").as_deref(), Some("property"));
    assert_eq!(capture_of("'a'").as_deref(), Some("string"));
    assert_eq!(capture_of("=").as_deref(), Some("operator"));
    assert_eq!(capture_of("and").as_deref(), Some("keyword"));
    assert_eq!(capture_of("!").as_deref(), Some("operator"));
    assert_eq!(capture_of("(b").as_deref(), Some("punctuation.bracket"));
    assert_eq!(capture_of("contains:matchcase").as_deref(), Some("keyword"));
    assert_eq!(capture_of("1_0").as_deref(), Some("number"));
    assert_eq!(capture_of("&&").as_deref(), Some("keyword"));
    assert_eq!(capture_of("matches").as_deref(), Some("keyword"));
    assert_eq!(capture_of("r'\\d'").as_deref(), Some("string"));
    assert_eq!(capture_of("||").as_deref(), Some("keyword"));
    assert_eq!(capture_of("in:anycase").as_deref(), Some("keyword"));
    assert_eq!(capture_of("true").as_deref(), Some("boolean"));
    assert_eq!(capture_of("false").as_deref(), Some("boolean"));
    assert_eq!(capture_of("any(e").as_deref(), Some("function.builtin"));
    let e = source.find("any(e").expect("any(e") + 4;
    assert_eq!(
        tokens
            .iter()
            .find(|t| t.span.start == e)
            .map(|t| t.capture.as_str()),
        Some("property")
    );
    assert_eq!(capture_of("null").as_deref(), Some("constant"));
    assert_eq!(capture_of("lower").as_deref(), Some("function.builtin"));
    assert_eq!(capture_of("round").as_deref(), Some("function"));
    assert_eq!(capture_of("#hash").as_deref(), Some("variable"));
    assert_eq!(capture_of("?").as_deref(), Some("operator"));
    assert_eq!(capture_of("resources").as_deref(), Some("property"));
    assert_eq!(capture_of("[*").as_deref(), Some("punctuation.bracket"));
    assert_eq!(capture_of("$\"re\"").as_deref(), Some("string"));
    assert_eq!(capture_of("// why").as_deref(), Some("comment"));
    assert_eq!(capture_of("| n").as_deref(), Some("error"));
    let last = tokens.last().expect("a token");
    assert_eq!(
        (last.span.start, last.capture.as_str()),
        (source.len() - 1, "error")
    );
}

#[test]
fn the_engine_is_the_analysis_behind_the_shared_interface() {
    use opentide_highlight::QueryEngine;
    let engine = Engine;
    assert_eq!(engine.language(), opentide_core::LanguageId::S1ql);
    let setting = opentide_highlight::Setting::default();
    let result = engine.analyze_for("a != *", &setting);
    assert_eq!(result.diagnostics.len(), 1);
    assert_eq!(result.diagnostics[0].code, codes::S1QL_NOT_STAR);
    assert!(!engine.highlight("a = 1").is_empty());
    assert!(engine.hover("src.process.name = 1", 3, &setting).is_some());
    assert!(!engine.completions("", 0, &setting).is_empty());
    assert!(engine.signature_help("lower(", 6, &setting).is_some());
}

/// The engine's hover is the crate's: a name's, and none off every name.
#[test]
fn the_engines_hover_is_the_crates() {
    use opentide_highlight::QueryEngine;
    let setting = opentide_highlight::Setting::default();
    let source = "lower(a) = 'x'";
    assert_eq!(Engine.hover(source, 2, &setting), hover(source, 2));
    assert!(hover(source, 2).is_some());
    assert_eq!(Engine.hover(source, 9, &setting), None);
}

#[test]
fn findings_are_the_diagnostics_without_the_line_table() {
    let findings = findings("a != * and b = null", &Context::RULE);
    let codes: Vec<&str> = findings.iter().map(|f| f.code).collect();
    assert_eq!(codes, [codes::S1QL_NOT_STAR, codes::S1QL_NULL_COMPARISON]);
    assert!(findings[0].span.start < findings[1].span.start);
    let broken = crate::findings("(a", &Context::RULE);
    assert_eq!(broken.len(), 1);
    assert_eq!(broken[0].code, codes::S1QL_PARSE_ERROR);
}

#[test]
fn diagnostics_come_in_document_order() {
    assert_eq!(
        found("b = null and a != * and #c = 1"),
        [
            codes::S1QL_NULL_COMPARISON,
            codes::S1QL_NOT_STAR,
            codes::S1QL_SHORTCUT_FIELD
        ]
    );
}

#[test]
fn the_debug_hooks_describe_the_tree() {
    let (error, kinds) = debug_kinds("a = 1");
    assert!(!error);
    assert!(kinds.contains(&"comparison".to_owned()) && kinds.contains(&"field".to_owned()));
    assert!(debug_kinds("a =").0);
    assert!(parses("a = 1") && !parses("a ="));
    assert!(debug_node_kinds().contains(&"field_set".to_owned()));
    assert!(!debug_node_kinds().contains(&"error".to_owned()));
    let within = debug_error_kinds("(a = 1");
    assert_eq!(within.len(), 1);
    assert!(within[0].contains(&"paren_expr".to_owned()), "{within:?}");
    assert_eq!(
        debug_roundtrip("a = 'x"),
        ("a = 'x".to_owned(), debug_errors("a = 'x").len())
    );
    assert!(debug_tree("a = 1").starts_with("QUERY@0..5"));
    assert!(!debug_lex("a = 1").is_empty());
}

#[test]
fn sentinelones_real_fields_beyond_the_tables_are_not_near_misses() {
    // The OS-source process role (`osSrc.process.*`) is two edits from `src.process.*`: a role of
    // its own, catalogued, and never a typo of the other (#4133 review).
    for name in [
        "osSrc.process.name",
        "osSrc.process.cmdline",
        "osSrc.process.storyline.id",
        "osSrc.process.parent.image.sha256",
        "src.process.netConnCount",
    ] {
        assert!(Catalog::cached().field(name).is_some(), "{name}");
        assert_clean(&format!("{name} = 'x'"));
    }
    // A field of one root is compared with the fields of that root only: neither an uncatalogued
    // `osSrc` field nor an uncatalogued `src` twin of a catalogued `osSrc` field is a near miss.
    assert_clean("osSrc.process.pid = 1");
    assert_clean("osSrc.process.integrityLevel = 'x'");
    assert_clean("src.process.image.md5 = 'x'");
    assert_clean("src.process.parent.image.sha1 = 'x'");
    // Within a root, a typo is still a hint; under an unknown root, every field is a candidate.
    assert_near_miss(
        "osSrc.process.nmae = 'x'",
        "osSrc.process.nmae",
        "osSrc.process.name",
    );
    assert_near_miss(
        "scr.process.name = 'x'",
        "scr.process.name",
        "src.process.name",
    );
    assert_near_miss("Endpoint.name = 'x'", "Endpoint.name", "endpoint.name");
}

// ---- mutants of #4102 (#4164) ---------------------------------------------------------------

/// A byte-order mark is whitespace at the start of the text only: a method call later in the
/// text still touches the call before it.
#[test]
fn a_byte_order_mark_does_not_part_a_later_method_from_its_call() {
    let source = "\u{feff}lower(a).len() = 1";
    assert!(crate::debug_errors(source).is_empty());
    let tree = crate::debug_tree(source);
    assert!(tree.contains("CALL@3..17"), "{tree}");
    assert!(tree.contains("IDENT@11..15 \".len\""), "{tree}");
}

/// A method is a link of the chain only when it is a `.name` that touches the call before it:
/// after a blank, or without its dot, it is no link.
#[test]
fn a_method_link_touches_the_call_and_starts_with_a_dot() {
    let calls = |tree: &str| -> Vec<String> {
        tree.lines()
            .map(str::trim)
            .filter(|l| l.starts_with("CALL@"))
            .map(str::to_owned)
            .collect()
    };
    let tree = crate::debug_tree("lower(a).len() = 1");
    assert_eq!(calls(&tree), ["CALL@0..14", "CALL@0..8"], "{tree}");
    // Not a link: a call of its own after the blank, or after the call with no dot.
    for (source, expected) in [
        ("lower(a) .len() = 1", ["CALL@0..8", "CALL@9..15"]),
        ("lower(a)len() = 1", ["CALL@0..8", "CALL@8..13"]),
    ] {
        let tree = crate::debug_tree(source);
        assert_eq!(calls(&tree), expected, "{source}: {tree}");
    }
}

/// `matches` with a modifier it does not take is still a text operator: the `*` before it starts
/// a search, never a product.
#[test]
fn a_star_before_matches_with_a_bad_modifier_is_a_search() {
    let source = "a = 1 * matches:anycase 'x'";
    let tree = crate::debug_tree(source);
    assert!(tree.contains("ALL_FIELDS@6..7"), "{tree}");
    let errors = crate::debug_errors(source);
    assert_eq!(errors.len(), 1, "{tree}");
    assert!(
        errors[0]
            .message
            .starts_with("this operator does not take that modifier"),
        "{tree}"
    );
}

/// Each link of a method chain leaves the level it entered: more chains, one after the other,
/// than the nesting limit never reach it.
#[test]
fn method_chains_one_after_another_leave_their_levels() {
    let chains = crate::parser::MAX_DEPTH as usize + 1;
    let source = format!("{}a = 1", "lower(s).len() = 1 and ".repeat(chains));
    assert!(crate::debug_errors(&source).is_empty());
}

/// In a hunt too, for a prefix and for a method or a path after a group.
#[test]
fn prefixes_and_methods_of_a_hunt_leave_their_levels() {
    let terms = crate::parser::MAX_DEPTH as usize + 1;
    for source in [
        format!("a = 1{}", " and -a".repeat(terms)),
        format!("a = 1 | let x = 1{}", " + (a).b".repeat(terms)),
    ] {
        let errors = crate::debug_errors_as(&source, true);
        assert!(errors.is_empty(), "{:?}", errors.first());
    }
}

/// A method follows a field with an accessor, a call and a group in a rule body as in a hunt (#5101).
#[test]
fn a_method_follows_any_operand_it_touches() {
    for (source, links) in [
        ("a[*].name.len() > 3", 1),
        ("a[*].len() > 3", 1),
        ("a[*].foo('x','y') = 1", 1),
        ("a[*].foo('x').bar(2) = 1", 2),
        ("(a + b).len() > 3", 1),
        ("not (a + b).len()", 1),
        ("x and (a).b.len() > 3", 1),
        ("f(a).len().b", 1),
    ] {
        let rule = crate::debug_tree_as(source, false);
        assert!(crate::debug_errors(source).is_empty(), "{source}: {rule}");
        assert_eq!(
            rule.matches("METHOD_CALL").count(),
            links,
            "{source}: {rule}"
        );
        assert_eq!(rule, crate::debug_tree_as(source, true), "{source}");
    }
    // What does not touch the operand is a term of its own, and a `(` that does not is a group. No
    // path goes on from a `*` or a literal, and nothing from a list.
    for source in [
        "a[*] .len()",
        "a[*].b (c)",
        "(a) .b",
        "a = 'x'.b",
        "a = *.exe",
        "a in ('b').c()",
    ] {
        let rule = crate::debug_tree_as(source, false);
        assert!(crate::debug_errors(source).is_empty(), "{source}: {rule}");
        assert!(!rule.contains("METHOD_CALL"), "{source}: {rule}");
    }
}

/// An unquoted glob is a comparison with `*` and a name, so the check of `!= *` sees it, in a hunt
/// too.
#[test]
fn an_unquoted_glob_is_no_path_of_a_star() {
    assert_error("tgt.file.name != *.exe", codes::S1QL_NOT_STAR);
    let hunt = crate::debug_tree_as("| filter tgt.file.name != *.exe", true);
    assert!(!hunt.contains("METHOD_CALL"), "{hunt}");
    let found = crate::analyze_with("| filter tgt.file.name != *.exe", &crate::Context::SEARCH);
    assert!(
        found
            .diagnostics
            .iter()
            .any(|d| d.code == codes::S1QL_NOT_STAR),
        "{:?}",
        found.diagnostics
    );
    let hunt = crate::debug_tree_as("| let d = 'a,b'.split(',').len()", true);
    assert_eq!(hunt.matches("METHOD_CALL").count(), 2, "{hunt}");
}

/// A modifier the operator does not take is reported at the operator, not after it.
#[test]
fn a_bad_modifier_is_reported_where_it_stands() {
    for (source, at) in [
        ("a matches:anycase 'x'", 2),
        ("x and a matches:anycase 'x'", 8),
    ] {
        let first = crate::debug_errors(source)
            .first()
            .map(|e| usize::from(e.anchor(source.len())));
        assert_eq!(first, Some(at), "{source}");
    }
}

/// A comparison takes one operator and its right side, wherever it stands: after it, and after the
/// AND or OR that holds it, only a looser operator goes on (#5073).
#[test]
fn a_comparison_takes_one_operator_wherever_it_stands() {
    let refused = [
        ("a = 1 = 2", 6),
        ("x and a = 1 = 2", 12),
        ("x or a = 1 = 2", 11),
        ("x a = 1 = 2", 8),
        ("x and y or a = 1 contains 'b'", 17),
        ("a in ('b') = 1", 11),
        ("a in ('b') + 1", 11),
        ("x and a in ('b') * 2", 17),
        ("f(x and a = 1 = 2)", 14),
    ];
    for (source, at) in refused {
        let errors = crate::debug_errors(source);
        let first = errors.first().map(|e| usize::from(e.anchor(source.len())));
        assert_eq!(first, Some(at), "{source}");
    }
    for source in [
        "(x and a = 1) = 2",
        "x and (a = 1) = 2",
        "x and a = 1 and b = 2 or c = 3",
        "a = 1 + 2 * 3 b = 4 - 5",
        "a in ('b') * contains 'c'",
        "a in ('b') c = 1",
    ] {
        assert!(crate::debug_errors(source).is_empty(), "{source}");
    }
}

/// A name may start with a backslash, which escapes the character after it.
#[test]
fn a_name_may_start_with_a_backslash() {
    assert_eq!(crate::debug_lex("\\foo = 1")[0], (SyntaxKind::IDENT, 0..4));
    assert!(crate::debug_errors("\\foo = 1").is_empty());
}

// ---- s1ql_ocsf_field -----------------------------------------------------------------------

/// Asserts that `source` has exactly one finding, the OCSF hint for `written`, suggesting `meant`.
#[track_caller]
fn assert_ocsf(source: &str, written: &str, meant: &str) {
    assert_eq!(
        hints(source),
        [(
            codes::S1QL_OCSF_FIELD.to_owned(),
            Severity::Hint,
            Some(meant.to_owned()),
            written.to_owned()
        )],
        "{source:?}"
    );
}

#[test]
fn a_misspelt_ocsf_segment_with_a_resolving_fix_is_a_hint_with_the_whole_path() {
    // The first segment, a segment of an object, and the last segment.
    assert_ocsf(
        "src_endpiont.ip = '10.0.0.1'",
        "src_endpiont.ip",
        "src_endpoint.ip",
    );
    assert_ocsf(
        "actor.usr.name = 'root'",
        "actor.usr.name",
        "actor.user.name",
    );
    assert_ocsf(
        "actor.user.nmae = 'root'",
        "actor.user.nmae",
        "actor.user.name",
    );
    // Wherever the name stands, not only on a comparison's left side.
    assert_ocsf("a = actor.usr.name", "actor.usr.name", "actor.user.name");
    assert_ocsf(
        "lower(actor.usr.name) = 'x'",
        "actor.usr.name",
        "actor.user.name",
    );
    assert_eq!(
        codes::suggestion_kind(codes::S1QL_OCSF_FIELD),
        Some(codes::SuggestionKind::Replacement)
    );
}

#[test]
fn the_ocsf_hint_says_what_is_wrong_and_what_to_write() {
    let source = "x = 1 and src_endpiont.ip = '10.0.0.1'";
    let result = analyze(source);
    assert_eq!(result.diagnostics.len(), 1);
    let d = &result.diagnostics[0];
    assert_eq!(
        d.message,
        "`src_endpiont.ip` is not an OCSF attribute path; did you mean `src_endpoint.ip`? (OCSF \
         fixes its attribute names, so a misspelling never matches an OCSF-normalised event; \
         other sources carry fields of their own, so this is a hint)"
    );
    let lines = LineIndex::new(source);
    let start = lines.offset(d.range.start);
    assert_eq!((start, lines.offset(d.range.end)), (10, 25));
    let findings = findings(source, &Context::RULE);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0].span, ByteSpan::new(10, 25));
    assert_eq!(findings[0].suggestion.as_deref(), Some("src_endpoint.ip"));
}

#[test]
fn a_miss_whose_fix_still_fails_further_on_has_no_hint() {
    // `usr` is `user`, but `nmae` is no attribute of the user: the path stays wrong.
    assert_clean("actor.usr.nmae = 'x'");
    assert_clean("src_endpiont.ipp = 'x'");
    // A segment that is no near miss of any attribute of its object.
    assert_clean("actor.zzzzzz.name = 'x'");
    assert_clean("vendor.custom.field = 'x'");
}

#[test]
fn the_bound_of_the_ocsf_hint_is_one_edit_and_two_from_sixteen_characters() {
    // `connection_info` is 15 characters: one edit is a hint, two are not.
    assert_eq!("connection_info".len(), 15);
    assert_ocsf(
        "connection_infa.direction = 'x'",
        "connection_infa.direction",
        "connection_info.direction",
    );
    assert_clean("connaction_infa.direction = 'x'");
    // `tunnel_interface` is 16: two edits (two substitutions) are a hint, three are not.
    assert_eq!("tunnel_interface".len(), 16);
    assert_ocsf(
        "tannel_interfice.ip = 'x'",
        "tannel_interfice.ip",
        "tunnel_interface.ip",
    );
    assert_clean("tannel_intarfice.ip = 'x'");
    // The segment's length decides, not the path's: both clean paths above are over 16 characters.
}

#[test]
fn the_ocsf_edits_are_counted_as_written_so_a_case_slip_is_an_edit_per_letter() {
    // The specification counts the edits as `s1ql_field_near_miss` does: over the characters as
    // written, case significant (`opentide_ocsf::near_miss` alone would fold the case).
    assert_clean("ACTOR.user.name = 1");
    assert_clean("SRC_ENDPOINT.ip = 1");
    assert_clean("Src_Endpoit.ip = 1");
    assert_clean("actor.USER.name = 1");
    assert_clean("actor.user.NAME = 1");
    // One case edit is one edit, at the first segment and deeper.
    assert_ocsf("User.name = 1", "User.name", "user.name");
    assert_ocsf("actor.User.name = 1", "actor.User.name", "actor.user.name");
    assert_ocsf("actor.user.Name = 1", "actor.user.Name", "actor.user.name");
}

#[test]
fn a_path_ocsf_resolves_has_no_hint() {
    assert_clean("actor.user.name = 'root'");
    assert_clean("actor.user.email_addr = 'a@b.c'");
    assert_clean("src_endpoint.ip = '10.0.0.1'");
    assert_clean("severity_id = 5");
    assert_clean("class_uid = 3002");
    // Free-form: anything under `unmapped`, and under a `json_t` attribute.
    assert_clean("unmapped.anything.here = 1");
    assert_clean("unmapped.src_endpiont.ip = 1");
}

#[test]
fn a_name_under_one_of_sentinelones_roots_is_never_an_ocsf_hint() {
    // `s1ql_field_near_miss`'s business, unchanged.
    assert_near_miss(
        "src.process.nmae = 1",
        "src.process.nmae",
        "src.process.name",
    );
    // An uncatalogued child of a catalogued root is a field of its own, and no OCSF typo: `src`
    // is the first segment of catalogued fields.
    assert_clean("src.endpiont.ip = 1");
    assert_clean("event.usr.name = 1");
    // `url` is an OCSF object (`url.path`) and the first segment of catalogued fields.
    assert_clean("url.pth = 1");
}

#[test]
fn a_one_segment_name_is_never_an_ocsf_hint() {
    assert_clean("clas_uid = 1");
    assert_clean("severity_idd = 5");
    assert_clean("any(clas_uid, src_endpiont) = 1");
    assert_clean("clas_uid");
}

#[test]
fn a_colon_an_accessor_an_escape_or_a_hyphen_join_has_no_ocsf_hint() {
    // Each of these is one edit from `actor.user.name` but for the character that excludes it.
    assert_clean("actor.us:r.name = 1");
    assert_clean("actor.us\\er.name = 1");
    assert_clean("actor.usr[*].name = 1");
    assert_clean("actor.usr.name[*] = 1");
    assert_eq!(found("actor.us-r.name = 1"), [codes::S1QL_HYPHEN_FIELD]);
    assert_eq!(
        found("actor.usr.name-actor.usr.name > 3"),
        [codes::S1QL_HYPHEN_FIELD]
    );
    // The same without the character is a hint.
    assert_ocsf("actor.usr.name = 1", "actor.usr.name", "actor.user.name");
}

#[test]
fn a_path_being_typed_has_no_ocsf_hint() {
    assert_clean("actor. = 1");
    assert_clean("actor..name = 1");
    assert_clean(".actor.name = 1");
    assert_clean("actor.usr. = 1");
}

#[test]
fn a_scalar_parent_has_no_ocsf_hint() {
    // `severity_id` is an integer: `foo` is no typo of anything under it.
    assert_clean("severity_id.foo = 1");
    assert_clean("severity_id.nam = 1");
    assert_clean("class_uid.x = 1");
}

#[test]
fn a_field_has_one_finding_and_a_real_ocsf_path_is_no_sentinelone_near_miss() {
    // Each of the two hints alone, never both.
    assert_eq!(found("src.process.nmae = 1"), [codes::S1QL_FIELD_NEAR_MISS]);
    assert_eq!(found("actor.usr.name = 1"), [codes::S1QL_OCSF_FIELD]);
    // No attribute path OCSF resolves, to a depth of four objects, is a near miss of a
    // SentinelOne field, in any position: a real path is one OCSF-normalised events carry.
    // (None is today: the closest, `file.name` and `site.name`, are two edits apart at nine
    // characters; this holds the line when the catalogues change.)
    let mut frontier = vec![String::new()];
    let mut seen = 0;
    for _ in 0..4 {
        let mut next = Vec::new();
        for parent in &frontier {
            for attribute in opentide_ocsf::children(parent) {
                let path = if parent.is_empty() {
                    attribute.name.clone()
                } else {
                    format!("{parent}.{}", attribute.name)
                };
                if Catalog::cached().field(&path).is_none() {
                    let source = format!("{path} = 1");
                    assert!(
                        !found(&source).contains(&codes::S1QL_FIELD_NEAR_MISS.to_owned()),
                        "{source}"
                    );
                    assert!(
                        !found(&source).contains(&codes::S1QL_OCSF_FIELD.to_owned()),
                        "{source}"
                    );
                    seen += 1;
                }
                next.push(path);
            }
        }
        frontier = next;
    }
    assert!(seen > 1_000, "{seen}");
}

#[test]
fn the_ocsf_hint_sits_beside_the_other_findings() {
    assert_eq!(
        found("actor.usr.name = null"),
        [codes::S1QL_NULL_COMPARISON, codes::S1QL_OCSF_FIELD]
    );
}

#[test]
fn the_root_gate_rejects_only_what_the_ocsf_near_miss_would_not_find() {
    let roots: Vec<&str> = opentide_ocsf::catalog()
        .root_attributes()
        .iter()
        .map(String::as_str)
        .collect();
    let (mut reached, mut missed) = (0, 0);
    for root in &roots {
        let chars: Vec<char> = root.chars().collect();
        let mut variants: Vec<String> = Vec::new();
        for i in 0..chars.len() {
            // A deletion, a substitution, an insertion, then the same again a character along:
            // one edit, and (from the second pass) two.
            for pass in 0..2 {
                let mut c = chars.clone();
                c.remove(i);
                let mut d = chars.clone();
                d[i] = 'z';
                let mut e = chars.clone();
                e.insert(i, 'z');
                for mut v in [c, d, e] {
                    if pass == 1 {
                        let at = (i + 3).min(v.len().saturating_sub(1));
                        if let Some(slot) = v.get_mut(at) {
                            *slot = 'q';
                        }
                    }
                    variants.push(v.into_iter().collect());
                }
            }
            if i + 1 < chars.len() {
                let mut t = chars.clone();
                t.swap(i, i + 1);
                variants.push(t.into_iter().collect());
            }
        }
        for v in variants {
            let found = opentide_ocsf::near_miss(&v, roots.iter().copied()).is_some();
            // Exact for a segment of lower-case ASCII: the gate is the near miss's verdict.
            assert_eq!(check::root_in_reach(&v), found, "{v:?} of {root}");
            if found {
                reached += 1;
            } else {
                missed += 1;
            }
        }
    }
    // Both sides of the bound were exercised, at 15, 16 and longer lengths.
    assert!(reached > 1_000 && missed > 1_000, "{reached} {missed}");
    // Upper case and non-ASCII are never rejected (the near miss folds the case).
    assert!(check::root_in_reach("ZZZZZZ"));
    assert!(check::root_in_reach("é"));
    assert!(!check::root_in_reach("zzzzzz"));
}

// ---- s1ql_ocsf_value -----------------------------------------------------------------------

/// Asserts that `source` has exactly the hints `expected`: (the literal's text, the suggestion).
#[track_caller]
fn assert_ocsf_values(source: &str, expected: &[(&str, Option<&str>)]) {
    let expected: Vec<_> = expected
        .iter()
        .map(|(written, meant)| {
            (
                codes::S1QL_OCSF_VALUE.to_owned(),
                Severity::Hint,
                meant.map(str::to_owned),
                (*written).to_owned(),
            )
        })
        .collect();
    assert_eq!(hints(source), expected, "{source:?}");
}

#[test]
fn a_number_outside_an_ocsf_enum_is_a_hint_on_the_literal() {
    // An id at the event's root, a one-segment name, and one of an object.
    assert_ocsf_values("severity_id = 7", &[("7", None)]);
    assert_ocsf_values("class_uid = 9999", &[("9999", None)]);
    // A long, as `type_uid` is, and an integer.
    assert_ocsf_values("type_uid = 300250", &[("300250", None)]);
    assert_ocsf_values("actor.user.type_id = 5", &[("5", None)]);
    assert_ocsf_values("evidences.actor.user.type_id = 5", &[("5", None)]);
    assert_eq!(
        codes::suggestion_kind(codes::S1QL_OCSF_VALUE),
        Some(codes::SuggestionKind::Replacement)
    );
}

#[test]
fn a_value_of_the_enum_is_no_ocsf_hint() {
    for source in [
        "severity_id = 0",
        "severity_id = 6",
        "severity_id = 99",
        "severity_id in (3, 4, 5)",
        "class_uid = 3002",
        "class_uid = 201001",
        "type_uid = 300201",
        "activity_id = 40",
        "actor.user.type_id = 1",
    ] {
        assert_clean(source);
    }
}

#[test]
fn the_ocsf_value_hint_reads_the_equality_operators_and_no_other() {
    for op in ["=", "==", "!="] {
        assert_ocsf_values(&format!("severity_id {op} 7"), &[("7", None)]);
    }
    for op in ["in", "in:anycase", "IN"] {
        assert_ocsf_values(&format!("severity_id {op} (7)"), &[("7", None)]);
    }
    // An ordering is a range: `< 7` is every severity but `Other`.
    for op in ["<", "<=", ">", ">="] {
        assert_clean(&format!("severity_id {op} 7"));
    }
    assert_clean("severity_id contains '7'");
    assert_clean("severity_id matches '7'");
    assert_clean("severity_id starts_with '7'");
    // Refused for itself: the operator is wrong, whatever the value.
    assert_error("severity_id =:anycase 7", codes::S1QL_ANYCASE_EQ);
}

#[test]
fn each_bad_literal_of_a_list_is_a_hint_of_its_own() {
    assert_ocsf_values("severity_id in (4, 7, 5)", &[("7", None)]);
    assert_ocsf_values(
        "severity_id in (7, 4, '8', -1, 'High')",
        &[
            ("7", None),
            ("'8'", None),
            ("-1", None),
            ("'High'", Some("4")),
        ],
    );
}

#[test]
fn a_number_is_read_by_its_value() {
    // Digits in groups, a fraction of zeros, a quoted number, which S1QL converts.
    for source in [
        "class_uid = 3_002",
        "severity_id = 4.0",
        "severity_id = 4.00",
        "severity_id = '4'",
        "severity_id = \"4\"",
        "severity_id = r'4'",
        "severity_id = \"\"\"4\"\"\"",
        "severity_id = '4.0'",
        "severity_id = -0",
    ] {
        assert_clean(source);
    }
    for literal in [
        "4.5",
        "4.05",
        "-4",
        "7_0",
        "'7'",
        "'-4'",
        "'4.5'",
        "99999999999999999999",
    ] {
        assert_ocsf_values(&format!("severity_id = {literal}"), &[(literal, None)]);
    }
    assert_ocsf_values("severity_id in (-4, 4)", &[("-4", None)]);
}

#[test]
fn a_caption_is_a_hint_with_its_number_as_the_suggestion() {
    assert_ocsf_values("severity_id = 'High'", &[("'High'", Some("4"))]);
    assert_ocsf_values("severity_id != 'high'", &[("'high'", Some("4"))]);
    assert_ocsf_values(
        "class_uid = 'Authentication'",
        &[("'Authentication'", Some("3002"))],
    );
    assert_ocsf_values("actor.user.type_id = 'Admin'", &[("'Admin'", Some("2"))]);
    // A caption only some class gives the number: `activity_id` 1 is `Create` first.
    assert_ocsf_values("activity_id = 'Logon'", &[("'Logon'", Some("1"))]);
    // A caption two classes number differently names no one number.
    assert_ocsf_values("activity_id = 'Create'", &[("'Create'", None)]);
    // Neither a number nor a caption.
    assert_ocsf_values("severity_id = 'urgent'", &[("'urgent'", None)]);
    assert_ocsf_values("severity_id = ''", &[("''", None)]);
}

#[test]
fn the_ocsf_value_hint_says_what_the_attribute_takes() {
    let message = |source: &str| {
        let result = analyze(source);
        assert_eq!(result.diagnostics.len(), 1, "{source}");
        result.diagnostics[0].message.clone()
    };
    let end = "so an OCSF-normalised event never carries it";
    let why = "(other sources may have a field of this name, so this is a hint)";
    let takes = "(it takes 0, 1, 2, 3, 4, 5, 6, 99)";
    assert_eq!(
        message("severity_id = '7'"),
        format!("`'7'` is not a value of `severity_id` in OCSF 1.10.0 {takes}, {end} {why}")
    );
    assert_eq!(
        message("severity_id = 'high'"),
        format!(
            "`High` is the caption of 4, and `severity_id` holds a number in OCSF 1.10.0 {takes}, \
             {end}; did you mean `4`? {why}"
        )
    );
    assert_eq!(
        message("severity_id = 'urgent'"),
        format!(
            "this string is no number, and `severity_id` holds a number in OCSF 1.10.0 {takes}, \
             {end} {why}"
        )
    );
    let text = message("activity_id = 'Create'");
    assert!(
        text.starts_with(
            "`Create` is the caption of 1 or 6, by the event's class, and `activity_id` holds a \
             number in OCSF 1.10.0 (it takes "
        ) && text.contains(" values), so")
            && !text.contains("did you mean"),
        "{text}"
    );
}

#[test]
fn an_extension_uid_ocsfs_catalogue_lacks_is_no_ocsf_value_hint() {
    // SentinelOne's own alerts are `class_uid` 99602001, of an extension the catalogue lacks.
    for source in [
        "dataSource.name = 'alert' class_uid = 99602001",
        "class_uid = 400000",
        "type_uid = 9960200101",
        "type_uid = 40000000",
        "category_uid = 30",
    ] {
        assert_clean(source);
    }
    // Below the boundary, and a platform extension's class that does not exist.
    assert_ocsf_values("class_uid = 399999", &[("399999", None)]);
    assert_ocsf_values("class_uid = 201099", &[("201099", None)]);
    assert_ocsf_values("type_uid = 39999999", &[("39999999", None)]);
    assert_ocsf_values("category_uid = 29", &[("29", None)]);
    // The name decides, not the size.
    assert_ocsf_values("severity_id = 400000", &[("400000", None)]);
}

#[test]
fn a_field_that_is_no_ocsf_enum_has_no_ocsf_value_hint() {
    for source in [
        // Under one of SentinelOne's own roots, or a path OCSF lacks.
        "event.severity_id = 7",
        "src.severity_id = 7",
        "url.category_ids = 7777",
        "vendor.severity_id = 7",
        "Severity_id = 7",
        // Free-form, no enum, not an integer.
        "unmapped.severity_id = 7",
        "src_endpoint.port = 7",
        "time = 7",
        "actor.user.name = 7",
        "http_request.http_method = 'FETCH'",
        "is_alert = 7",
        // The names beside the ids are text any source writes.
        "class_name = 'Nothing'",
        "severity = 'urgent'",
        "status = 'odd'",
        // No whole path on the left.
        "flag_ids[*] = 777",
        "lower(severity_id) = 7",
        "any(severity_id, status_id) = 7",
        "7 = severity_id",
    ] {
        assert_clean(source);
    }
}

#[test]
fn what_is_no_literal_value_is_no_ocsf_value_hint() {
    for source in [
        "severity_id = true",
        "severity_id = false",
        "severity_id = *",
        "severity_id != null",
        "severity_id in (true, false)",
        "severity_id = status_id",
        "severity_id = abs(7)",
        "severity_id = 7 + 1",
        "severity_id = -status_id",
        "severity_id = -'7'",
        "severity_id",
    ] {
        assert_clean(source);
    }
    assert_error("severity_id = null", codes::S1QL_NULL_COMPARISON);
}

#[test]
fn the_ocsf_value_hint_sits_beside_the_other_findings() {
    assert_eq!(
        found("severity_id = 7 and severity_id = 4"),
        [codes::S1QL_OCSF_VALUE, codes::S1QL_CONTRADICTION]
    );
    // A misspelt path has its own hint, and its value none.
    assert_eq!(
        found("actor.usr.type_id = 5"),
        [codes::S1QL_OCSF_FIELD],
        "the path, not the value"
    );
}

mod search;
