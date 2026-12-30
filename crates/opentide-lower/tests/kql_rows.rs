//! Kusto: what an unnamed column is called, and what `dcount()` reads as its accuracy.

use opentide_kql::Dialect;
use opentide_lower::kql::lower;

/// The module of a query that is lowered without giving up.
fn module(query: &str) -> String {
    let lowered = lower(query, Dialect::Sentinel).unwrap_or_else(|e| panic!("{query}: {e}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// The accuracy of `dcount()` is a number or the name of one; anything else is read by nobody, so the
/// call is a box. A number in parentheses is an expression, and not a literal.
#[test]
fn the_accuracy_of_dcount_is_a_literal_or_a_name() {
    let boxed = |accuracy: &str| {
        module(&format!("T | summarize dcount(a, {accuracy})")).contains("\"box\":\"dcount\"")
    };
    assert!(!boxed("2"));
    assert!(boxed("(2)"));
}

/// A column that has no name of its own is named for what it is made of: an index of a literal key,
/// or the literal that a function asks for.
#[test]
fn an_unnamed_column_is_named_for_its_literal() {
    let made = module("T | project a['b']");
    assert!(made.contains("\"set\":[[\"a_b\","), "{made}");
    let made = module("T | project column_ifexists('x', 1)");
    assert!(made.contains("\"set\":[[\"x\","), "{made}");
}

/// `count` `let`s, each of a number.
fn lets(count: usize) -> String {
    let each: Vec<String> = (0..count).map(|k| format!("let a{k} = {k};\n")).collect();
    each.concat()
}

/// Whether the whole query is one box, for what its names stand for.
fn is_one_box(query: &str) -> bool {
    module_of_any(query).contains("\"box\":\"kql\"")
}

/// The module of a query, however it was lowered.
fn module_of_any(query: &str) -> String {
    let lowered = lower(query, Dialect::Sentinel).unwrap_or_else(|e| panic!("{e}"));
    lowered.module.write()
}

/// Each `let` looks for itself among those of the query: one part for each, and one more for each
/// eight that it is looked for among. A query that makes two million parts is one box: 3999 `let`s
/// make 1,999,500 and 4000 make 2,004,000.
#[test]
fn each_let_is_counted_by_the_number_that_it_is_looked_for_among() {
    assert!(!is_one_box(&(lets(3999) + "print 1")));
    assert!(is_one_box(&(lets(4000) + "print 1")));
}

/// Each `let` that a box names is nine parts more, and one for each eight `let`s that were looked
/// through for it, beside one for each 64 bytes of its text, of which these have none. With all of
/// them in one box, 2808 `let`s make 1,999,296 parts and 2809 make 2,000,008.
#[test]
fn the_lets_that_a_box_names_are_counted_by_their_number_and_their_text() {
    let named = |count: usize| {
        let names: Vec<String> = (0..count).map(|k| format!("a{k}")).collect();
        format!("{}T | evaluate foo('{}')", lets(count), names.join(" "))
    };
    assert!(!is_one_box(&named(2808)));
    assert!(is_one_box(&named(2809)));
}
