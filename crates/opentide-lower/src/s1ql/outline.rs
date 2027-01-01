//! What the session is told of a query's tree before anything is made of it: the
//! connectives it writes, each with its parts.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::{SyntaxKind, SyntaxNode, ast};

use crate::seal::Connective;
use crate::session::Session;

use super::Told;

/// Tells the session every connective the query writes, from the tree and
/// before anything is made of it.
pub(super) fn outline(root: &SyntaxNode, session: &mut Session<'_>) {
    super::tell(session, &connectives(root));
}

/// Every connective the query writes, in the order of its nodes: a chain of one
/// connective is one, whatever its parentheses. An `or` that chooses a value is
/// no connective.
// unproved(library): it reads a `rowan` tree
pub(super) fn connectives(root: &SyntaxNode) -> Vec<Told> {
    let mut told = Vec::new();
    for node in root.descendants() {
        let Some(expr) = ast::Expr::cast(node.clone()) else {
            continue;
        };
        match &expr {
            ast::Expr::AndExpr(_) | ast::Expr::OrExpr(_) => {
                if continues(&node) {
                    continue;
                }
                let what = if node.kind() == SyntaxKind::AND_EXPR {
                    Connective::All
                } else {
                    Connective::Any
                };
                let parts = operands(&expr);
                if what == Connective::Any && is_a_value(&node) && !parts.iter().all(is_predicate) {
                    continue;
                }
                let parts: Vec<ByteSpan> =
                    parts.iter().map(|part| spanned(part.syntax())).collect();
                told.push((spanned(&node), what, parts));
            }
            ast::Expr::PrefixExpr(prefix) if negates(prefix) => {
                if let Some(operand) = prefix.operand() {
                    let of = spanned(strip(operand).syntax());
                    told.push((spanned(&node), Connective::Not, vec![of]));
                }
            }
            _ => {}
        }
    }
    told
}

/// Whether an expression stands where its value is asked, and not whether it holds:
/// in a comparison, in arithmetic, as an argument, as a branch of a ternary, as what a
/// command names or orders by.
// unproved(library): it reads a `rowan` tree
fn is_a_value(node: &SyntaxNode) -> bool {
    let mut of = node.clone();
    while let Some(parent) = of.parent() {
        match parent.kind() {
            SyntaxKind::PAREN_EXPR => of = parent,
            SyntaxKind::PREFIX_EXPR => {
                return !ast::PrefixExpr::cast(parent).is_some_and(|of| negates(&of));
            }
            SyntaxKind::TERNARY_EXPR => {
                return ast::TernaryExpr::cast(parent)
                    .and_then(|of| of.condition())
                    .is_none_or(|condition| *condition.syntax() != of);
            }
            kind => {
                return matches!(
                    kind,
                    SyntaxKind::COMPARISON
                        | SyntaxKind::ADD_EXPR
                        | SyntaxKind::MUL_EXPR
                        | SyntaxKind::ARG_LIST
                        | SyntaxKind::METHOD_CALL
                        | SyntaxKind::ASSIGNMENT
                        | SyntaxKind::SORT_KEY
                        | SyntaxKind::LAMBDA
                        | SyntaxKind::FROM_CLAUSE
                        | SyntaxKind::LOOKUP_KEY
                        | SyntaxKind::ON_CLAUSE
                );
            }
        }
    }
    false
}

/// Whether a chain's node is a part of a chain of the same connective.
// unproved(library): it reads a `rowan` tree
fn continues(node: &SyntaxNode) -> bool {
    let mut above = node.parent();
    while let Some(parent) = above {
        if parent.kind() != SyntaxKind::PAREN_EXPR {
            return parent.kind() == node.kind();
        }
        above = parent.parent();
    }
    false
}

/// Where a node is.
// unproved(library): it reads a `rowan` tree
pub(super) fn spanned(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The expression inside any parentheses.
// unproved(library): it reads a `rowan` tree
fn strip(mut of: ast::Expr) -> ast::Expr {
    while let ast::Expr::ParenExpr(paren) = &of {
        let Some(inner) = paren.expr() else { break };
        of = inner;
    }
    of
}

/// Whether a prefix is `!` or `not`.
// unproved(library): it reads a `rowan` tree
fn negates(of: &ast::PrefixExpr) -> bool {
    of.operator()
        .is_some_and(|op| matches!(op.kind(), SyntaxKind::BANG | SyntaxKind::NOT_KW))
}

/// The operands of a chain of one connective, whatever its parentheses, in the
/// order written.
// unproved(library): it reads a `rowan` tree
fn operands(of: &ast::Expr) -> Vec<ast::Expr> {
    let kind = of.syntax().kind();
    let mut found = Vec::new();
    let mut open = vec![of.clone()];
    while let Some(next) = open.pop() {
        let next = strip(next);
        let parts: Vec<ast::Expr> = match &next {
            ast::Expr::AndExpr(all) if next.syntax().kind() == kind => all.exprs().collect(),
            ast::Expr::OrExpr(any) if next.syntax().kind() == kind => any.exprs().collect(),
            _ => {
                found.push(next);
                continue;
            }
        };
        open.extend(parts.into_iter().rev());
    }
    found
}

/// Whether an expression is a predicate by itself, so that its value is true or
/// false.
// unproved(library): it reads a `rowan` tree
fn is_predicate(of: &ast::Expr) -> bool {
    match strip(of.clone()) {
        ast::Expr::AndExpr(_) | ast::Expr::Comparison(_) | ast::Expr::RegexShorthand(_) => true,
        ast::Expr::PrefixExpr(prefix) => negates(&prefix),
        _ => false,
    }
}
