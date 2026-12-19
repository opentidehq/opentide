//! `opentide_kql::inspect::syntax_tree`: the tree of a query that parses, for
//! the backtest classification in `opentide-analysis`.

use opentide_kql::inspect::syntax_tree;

#[test]
fn a_query_that_parses_gives_its_whole_tree() {
    let source = "SigninLogs | where ResultType == 0 | take 5";
    let tree = syntax_tree(source).expect("a query that parses");
    assert_eq!(tree.text().to_string(), source);
}

#[test]
fn a_query_with_a_syntax_error_gives_no_tree() {
    assert!(syntax_tree("SigninLogs | where").is_none());
    assert!(syntax_tree("SigninLogs | take 5 |").is_none());
}
