//! What the proof takes on trust, the five questions about a token's text, and hunts that one
//! wrong turn of the pipeline would read differently.

use super::{EXPECTED_LITERAL, NO_COMMA, NO_PIPE, begins, ends, holds, is, pipeline, stem};
use crate::{parses, parses_search};

#[test]
fn the_trusted_questions_about_a_text_answer_as_their_contracts_say() {
    assert!(is("Group", "gROUP"));
    assert!(!is("group", "groups") && !is("", "by"));
    assert_eq!(
        [stem("a:b:c"), stem(":b"), stem("ab"), stem("")],
        ["a", "", "ab", ""]
    );
    // First, last, in the middle, and nowhere.
    let texts = [".ab", "ab.", "a.b", "ab", ".", ""];
    let asked = |question: fn(&str, char) -> bool| texts.map(|text| question(text, '.'));
    assert_eq!(asked(begins), [true, false, false, false, true, false]);
    assert_eq!(asked(ends), [false, true, false, false, true, false]);
    assert_eq!(asked(holds), [true, true, true, false, true, false]);
}

#[test]
fn a_hunt_is_read_by_the_rule_of_the_place_it_stands_in() {
    for query in [
        "a = 1 | parse from a.b'x$y$'",
        "a = 1 | let y = f(func(x) -> 1)",
        // `where` is a word of a call in a stage that computes; in a filter it is a field.
        "f(x where)",
        // `func` without an arrow is a call.
        "a = 1 | let y = f(func(x))",
        "a = 1 | let y = f(count(x where y = 1))",
        // A check says why this is no value, not the grammar.
        "a = 1 | let y = (x | limit 1)",
        "a = 1 | group y = (x | limit 1)",
        "a in (x = 1 | group 1 by a)",
        // A subquery whose filter starts with a literal, a sign or an operator word.
        "a in ('foo' contains 'f' | group 1 by a)",
        "a in (5 > 3 | group 1 by a)",
        "a in (-5 < x | group 1 by a)",
        "a in (true ? x : y | group 1 by a)",
        "a in ('foo' 'bar' | group 1 by a)",
        "a in (+x = 5 | group 1 by a)",
        "a in (contains = 1 | group 1 by a)",
        "a in (-5, 'b')",
        "a in (-5)",
    ] {
        assert!(parses_search(query), "{query}");
    }
    for query in [
        // A pipeline in a group, anywhere but in `let`, `columns` and `group`.
        "a = 1 | compare y = (x | limit 1)",
        "a in ('foo' 'bar')",
        "a in ('foo' + 'bar')",
        "a in (x)",
        "a in (x, y)",
        // The left side of a subquery is one field name.
        r#"a.b"k" in (x = 1 | group 1 by a)"#,
    ] {
        assert!(!parses_search(query), "{query}");
    }
    assert!(!parses(r#"any(a.b"k") = 1"#));
}

/// The look ahead for a lambda's arrow has no end of its own.
#[test]
fn a_lambda_takes_any_number_of_parameters() {
    let query = |parameters: usize| {
        let names = vec!["p"; parameters].join(",");
        format!("a = 1 | let y = f(func({names}) -> 1)")
    };
    assert!(parses_search(&query(1)));
    assert!(parses_search(&query(70_000)));
}

/// What a mistake in the parentheses after `in` is told: a list and a subquery are both shown, but
/// for what starts as a query does.
#[test]
fn a_list_gone_wrong_is_told_what_a_list_is() {
    let error = |query: &str| crate::debug_errors_as(query, true).remove(0).message;
    for query in [
        "a in ('x' 'y')",
        "a in (-1 2)",
        "a in (+1)",
        "a in (contains 'x')",
    ] {
        assert_eq!(error(query), NO_COMMA, "{query}");
    }
    assert_eq!(error("a in (b = 'x')"), NO_PIPE);
    assert_eq!(error("a in (b, 'x')"), EXPECTED_LITERAL);
    assert_eq!(error("any(b, c) in ('x' 'y')"), pipeline::SUBQUERY_FIELD);
}
