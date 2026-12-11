//! The kind of each punctuation and operator token the parser writes, and
//! `tree_has_error`'s answer, asserted on the tree's text.

use opentide_exabeam::{debug_parse, tree_has_error};

/// `kind@start..end "text"` is one line of the tree.
fn has_token(source: &str, token: &str) {
    let tree = debug_parse(source);
    assert!(
        tree.lines().any(|line| line.trim_start() == token),
        "{token} not in the tree of {source:?}:\n{tree}"
    );
}

#[test]
fn a_dot_between_context_tables_is_a_dot_token() {
    has_token(r#"a IN "T"."C""#, r#".@8..9 ".""#);
}

#[test]
fn the_star_of_an_aggregate_is_a_star_token() {
    has_token("SELECT count(*) AS n", r#"*@13..14 "*""#);
}

#[test]
fn each_comparison_operator_is_a_token_of_its_own_kind() {
    has_token("a <= 5", r#"<=@2..4 "<=""#);
    has_token("a >= 5", r#">=@2..4 ">=""#);
    has_token("a < 5", r#"<@2..3 "<""#);
    has_token("a > 5", r#">@2..3 ">""#);
    has_token("a == 5", r#"==@2..4 "==""#);
    has_token("a != 5", r#"not_equal@2..4 "!=""#);
    has_token("a:<5", r#"<@2..3 "<""#);
    has_token("a:>=5", r#">=@2..4 ">=""#);
}

#[test]
fn tree_has_error_tells_a_clean_query_from_a_broken_one() {
    assert!(!tree_has_error("a:b"));
    assert!(!tree_has_error("a:b AND c:d"));
    assert!(tree_has_error("a:b)"));
    assert!(tree_has_error("(a:b"));
}
