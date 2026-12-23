//! The typed AST of `s1ql.ungram` (`src/generated/ast.rs`, written by `cargo xtask codegen`,
//! kept current by `codegen --check`) and its conformance: every tree of the corpus and of the
//! shared queries that parses without an error has the shape the `.ungram` states, node by node.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_parse::ast::AstNode;
use opentide_parse::conformance::{Visits, assert_accessors, check};
use opentide_s1ql::ast::{self, RULES};

#[path = "support/queries.rs"]
mod queries;

/// The corpus fixtures' queries and the shared ones.
fn all_queries() -> Vec<String> {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata/corpus/s1ql");
    let mut out: Vec<String> = queries::VALID.iter().map(|q| (*q).to_owned()).collect();
    for entry in std::fs::read_dir(root).expect("the corpus") {
        let text = std::fs::read_to_string(entry.expect("an entry").path()).expect("a file");
        out.push(text.lines().skip(1).collect::<Vec<_>>().join("\n"));
    }
    out
}

/// The fixtures of the hunts (profile `search`).
fn search_queries() -> Vec<String> {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/corpus/s1ql-search"
    );
    std::fs::read_dir(root)
        .expect("the corpus")
        .map(|entry| {
            let text = std::fs::read_to_string(entry.expect("an entry").path()).expect("a file");
            text.lines().skip(1).collect::<Vec<_>>().join("\n")
        })
        .collect()
}

#[test]
fn every_tree_that_parses_conforms_to_the_ungram() {
    let (mut checked, mut bad) = (0, Vec::new());
    for query in all_queries() {
        let (root, errors) = opentide_s1ql::debug_syntax(&query);
        if errors > 0 {
            continue;
        }
        checked += 1;
        let mismatches = check(&root, RULES, opentide_s1ql::debug_grammar());
        if !mismatches.is_empty() {
            bad.push(format!("{query:?}: {mismatches:?}"));
        }
    }
    assert!(checked > 80, "{checked} trees checked");
    // The broken twins parse with errors, and the tree of a broken query is no subject here.
    assert!(queries::BROKEN.len() > 30);
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// Node kinds of `s1ql.ungram` no tree can have, each with the reason.
const UNREACHABLE: &[(&str, &str)] = &[];

/// Every accessor of every node of the trees returns what the grammar declares for it, a child
/// of the node it came from, in order, and the accessors together account for every child node;
/// and the trees have a node of every kind of the grammar bar `UNREACHABLE`.
#[test]
fn every_accessor_agrees_with_the_grammar_on_the_trees() {
    let mut visits = Visits::default();
    for query in all_queries() {
        let (root, errors) = opentide_s1ql::debug_syntax(&query);
        if errors == 0 {
            visits.merge(ast::exercise(&root, opentide_s1ql::debug_grammar()));
        }
    }
    // The nodes of a pipeline stand only in a hunt.
    for query in search_queries() {
        let (root, errors) = opentide_s1ql::debug_syntax_as(&query, true);
        if errors == 0 {
            visits.merge(ast::exercise(&root, opentide_s1ql::debug_grammar()));
        }
    }
    assert_accessors(&visits, RULES, UNREACHABLE);
}

#[test]
fn the_accessors_read_the_tree() {
    let (root, _) = opentide_s1ql::debug_syntax(
        "a.b = 1 and c.d not in ('x', -2) and lower(e).len() > 3 and any(f, g) contains 'h'",
    );
    let query = ast::Query::cast(root).expect("a query");
    let ast::Expr::AndExpr(and) = query.expr().expect("an expression") else {
        panic!("an AND at the top");
    };
    let mut terms = and.exprs();
    let Some(ast::Expr::Comparison(first)) = terms.next() else {
        panic!("a comparison first");
    };
    assert!(matches!(first.lhs(), Some(ast::Expr::Field(_))));
    assert_eq!(
        first.operator().map(|t| t.text().to_owned()),
        Some("=".into())
    );
    assert!(matches!(
        first.rhs(),
        Some(ast::Operand::Expr(ast::Expr::Literal(_)))
    ));
    let Some(ast::Expr::Comparison(second)) = terms.next() else {
        panic!("a comparison second");
    };
    assert!(second.not_token().is_some());
    let Some(ast::Operand::List(list)) = second.rhs() else {
        panic!("a list");
    };
    let signs: Vec<bool> = list.literals().map(|l| l.sign().is_some()).collect();
    assert_eq!(signs, [false, true]);
    let Some(ast::Expr::Comparison(third)) = terms.next() else {
        panic!("a comparison third");
    };
    let Some(ast::Expr::Call(call)) = third.lhs() else {
        panic!("a call");
    };
    assert_eq!(
        call.name().map(|t| t.text().to_owned()),
        Some(".len".into())
    );
    assert!(call.receiver().is_some_and(|r| r.arg_list().is_some()));
    let Some(ast::Expr::Comparison(fourth)) = terms.next() else {
        panic!("a comparison fourth");
    };
    let Some(ast::Expr::FieldSet(set)) = fourth.lhs() else {
        panic!("a field set");
    };
    assert_eq!(set.field_args().count(), 2);
    assert!(set.function().is_some());
}
