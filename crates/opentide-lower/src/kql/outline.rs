//! What a query's tree says of itself, before anything is made of it: every
//! connective with its parts, and every stage.
//!
//! Verus: out of scope (rule 4): it walks a `rowan` tree

use opentide_core::ByteSpan;
use opentide_kql::SyntaxNode;
use opentide_kql::ast::{Argument, Expr, FunctionCall, SourceFile, TabularOperator};
use opentide_parse::ast::AstNode as _;

use super::read::{bare, other_half, span};
use crate::seal::Connective;
use crate::session::Session;

/// Tells a session of every connective and every stage of a query.
pub(super) fn draw(session: &mut Session<'_>, file: &SourceFile) {
    for node in file.syntax().descendants() {
        if TabularOperator::can_cast(node.kind()) && is_stage(&node) {
            // A `take` right after a `sort` is one stage with it.
            match other_half(&node) {
                Some(take) if take.index() > node.index() => {
                    session.stage(ByteSpan::new(span(&node).start, span(&take).end));
                }
                Some(_) => {}
                None => session.stage(span(&node)),
            }
        }
        if let Some(of) = Expr::cast(node)
            && let Some((what, parts)) = connective(&of)
            && !continues(&of, what)
            && !pairs_keys(&of)
        {
            let parts: Vec<ByteSpan> = parts.iter().map(|p| span(p.syntax())).collect();
            session.connective(span(of.syntax()), what, &parts);
        }
    }
}

/// `union` and `range` are stages only after a `|`; so are the others.
fn is_stage(node: &SyntaxNode) -> bool {
    node.parent().is_some_and(|p| {
        matches!(
            p.kind(),
            opentide_kql::SyntaxKind::TABULAR_EXPRESSION | opentide_kql::SyntaxKind::SUBQUERY
        )
    })
}

/// A connective, with its parts, those of a chain of one connective in one
/// list.
pub(super) fn connective(of: &Expr) -> Option<(Connective, Vec<Expr>)> {
    let (what, first) = parts(of)?;
    if what == Connective::Not {
        return Some((what, first));
    }
    let mut all = Vec::new();
    let mut rest: Vec<Expr> = first.into_iter().rev().collect();
    while let Some(part) = rest.pop() {
        match parts(&part) {
            Some((inner, more)) if inner == what => rest.extend(more.into_iter().rev()),
            _ => all.push(part),
        }
    }
    Some((what, all))
}

fn parts(of: &Expr) -> Option<(Connective, Vec<Expr>)> {
    match of {
        Expr::AndExpr(of) => Some((Connective::All, of.exprs().map(|e| bare(&e)).collect())),
        Expr::OrExpr(of) => Some((Connective::Any, of.exprs().map(|e| bare(&e)).collect())),
        Expr::FunctionCall(of) => Some((Connective::Not, vec![negated(of)?])),
        _ => None,
    }
}

/// What `not(…)` negates.
fn negated(of: &FunctionCall) -> Option<Expr> {
    if of.name()?.text() != "not" {
        return None;
    }
    let mut arguments = of.arguments();
    match (arguments.next(), arguments.next()) {
        (Some(Argument::Expr(one)), None) => Some(bare(&one)),
        _ => None,
    }
}

/// Whether an expression is a part of the same chain above it.
fn continues(of: &Expr, what: Connective) -> bool {
    if what == Connective::Not {
        return false;
    }
    let mut above = of.syntax().parent();
    while let Some(node) = above {
        match Expr::cast(node.clone()) {
            Some(Expr::ParenExpr(_)) => above = node.parent(),
            Some(outer) => return parts(&outer).is_some_and(|(outer, _)| outer == what),
            None => return false,
        }
    }
    false
}

/// Whether an `and` stands between the pairs of keys of a `join`: it is a list
/// of them, not a condition.
fn pairs_keys(of: &Expr) -> bool {
    use opentide_kql::SyntaxKind::{JOIN_OPERATOR, LOOKUP_OPERATOR};
    let mut above = of.syntax().parent();
    while let Some(node) = above {
        if matches!(node.kind(), JOIN_OPERATOR | LOOKUP_OPERATOR) {
            return true;
        }
        match Expr::cast(node.clone()) {
            Some(Expr::ParenExpr(_) | Expr::AndExpr(_)) => above = node.parent(),
            _ => return false,
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use opentide_kql::Dialect;

    use super::*;

    /// What the session is told of a query's connectives, each as the text it is at.
    fn told(query: &str) -> Vec<String> {
        let file = super::super::read::parsed(query, Dialect::Sentinel).expect("a query");
        let mut session = Session::new(super::super::profile().unwrap(), query);
        draw(&mut session, &file);
        let text = |at: (usize, usize)| query.get(at.0..at.1).unwrap_or_default();
        let shapes = session.outline().shapes.iter();
        shapes
            .map(|one| {
                let of: Vec<&str> = one.of.iter().map(|&at| text(at)).collect();
                format!("{:?} {} of {}", one.what, text(one.at), of.join(" | "))
            })
            .collect()
    }

    /// Each `and`, `or` and `not()` is told once, a chain as one, whatever its parentheses.
    #[test]
    fn every_connective_is_told_from_the_tree() {
        assert_eq!(
            told("T | where (a or b) or not(c and d)"),
            [
                "Any (a or b) or not(c and d) of a | b | not(c and d)",
                "Not not(c and d) of c and d",
                "All c and d of c | d",
            ]
        );
    }
}
