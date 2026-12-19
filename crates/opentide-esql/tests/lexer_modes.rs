//! The lexer's modes follow a command's words: only `ON` at the command's own
//! level, in `FILLNULL` and `HIGHLIGHT`, starts a name pattern (where `*` is
//! part of a word). Any other word leaves an expression an expression.

use opentide_esql::debug_kinds;

/// Whether the query parses, and the node kinds it has.
fn parsed(query: &str) -> Vec<&'static str> {
    let (broken, kinds) = debug_kinds(query);
    assert!(!broken, "should parse: {query}: {kinds:?}");
    kinds
}

#[test]
fn a_highlight_query_is_an_expression_up_to_its_on() {
    // `x*y` is a product: the words before `ON` do not start a name pattern.
    let kinds = parsed("FROM a | HIGHLIGHT x*y ON b* WITH {}");
    assert!(kinds.contains(&"binary_expression"), "{kinds:?}");
    // After the `ON`, `b*` is one pattern.
    assert!(kinds.contains(&"name_pattern"), "{kinds:?}");
}

#[test]
fn on_in_another_command_is_a_name_in_an_expression() {
    for query in [
        "FROM a | EVAL y = a*on*2",
        "FROM a | WHERE x*on*2 > 1",
        "FROM a | STATS c = COUNT(*) BY on*1",
    ] {
        let kinds = parsed(query);
        assert!(kinds.contains(&"binary_expression"), "{query}: {kinds:?}");
        assert!(!kinds.contains(&"name_pattern"), "{query}: {kinds:?}");
    }
}

#[test]
fn on_starts_the_names_of_fillnull_and_highlight() {
    for query in [
        "FROM a | FILLNULL 0 ON b*, c",
        "FROM a | HIGHLIGHT \"q\" ON b*, c WITH {}",
    ] {
        let kinds = parsed(query);
        assert!(kinds.contains(&"name_pattern"), "{query}: {kinds:?}");
    }
}
