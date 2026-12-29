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
