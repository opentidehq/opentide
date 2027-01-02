//! What an ES|QL query has, as the session is told it: every connective and every stage.
//! It is read from the parser's tree and not from [`opentide_esql::reading`], so that a
//! mistake of the reader does not hide here.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks what
//! comes out

use opentide_core::ByteSpan;
use opentide_esql::reading::Query;
use opentide_esql::{SyntaxKind as K, SyntaxNode, syntax_tree};
use vstd::prelude::*;

use crate::seal::Connective;
use crate::session::Session;

/// Tells the session of every connective and every stage of a query, but for those in a part
/// that is gone ([`is_dropped`]).
// unproved(library): it walks the parser's `rowan` tree, which Verus cannot read
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        final(s).keeps(*old(s)),
)]
pub fn told(s: &mut Session<'_>, source: &str, query: &Query) {
    let root = syntax_tree(source);
    let Some(tree) = root.children().find(|n| n.kind() == K::QUERY) else {
        return;
    };
    connectives(s, &tree, query);
    for node in tree.descendants() {
        if is_command(&node) && !wraps(&node) && !is_dropped(query, at(&node)) {
            s.stage(at(&node));
        }
    }
}

/// Whether a place is in a part of a condition that is gone once the reader wrote it anew as
/// Elasticsearch does ([`Query::dropped`]). A query that such a part looks in is gone with it.
// unproved(no-promise): what the reader says is gone is asked of the reader
fn is_dropped(query: &Query, here: ByteSpan) -> bool {
    let holds = |part: &ByteSpan| part.start <= here.start && here.end <= part.end;
    query.dropped.iter().any(holds)
}

/// Where a node is, without the space around it.
// unproved(library): it reads a `rowan` node
fn at(node: &SyntaxNode) -> ByteSpan {
    let of = node.text_range();
    ByteSpan::new(usize::from(of.start()), usize::from(of.end()))
}

/// Whether a node is the same as what it holds: parentheses, or a `+` before a value.
// unproved(library): it reads a `rowan` node
fn is_around(node: &SyntaxNode) -> bool {
    node.kind() == K::PARENTHESIZED_EXPRESSION
        || node.kind() == K::UNARY_EXPRESSION
            && !node.children_with_tokens().any(|c| c.kind() == K::MINUS)
}

/// What parentheses and each `+` hold.
// unproved(library): it walks `rowan` nodes
fn bare(node: &SyntaxNode) -> SyntaxNode {
    let mut node = node.clone();
    while is_around(&node) {
        match node.children().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

/// The parts of a chain of one connective, whatever its parentheses.
// unproved(library): it walks `rowan` nodes
fn chain(node: &SyntaxNode, kind: K) -> Vec<SyntaxNode> {
    let mut out = Vec::new();
    let mut stack: Vec<SyntaxNode> = node.children().collect();
    stack.reverse();
    while let Some(part) = stack.pop() {
        let part = bare(&part);
        if part.kind() == kind {
            let first = stack.len();
            stack.extend(part.children());
            if let Some(more) = stack.get_mut(first..) {
                more.reverse();
            }
        } else {
            out.push(part);
        }
    }
    out
}

/// Tells the session of every connective in a tree, but for those that the reader wrote anew
/// as Elasticsearch does, and those in a part that is gone then ([`Query::simplified`] and
/// [`Query::dropped`]).
// unproved(library): it walks a `rowan` tree
fn connectives(s: &mut Session<'_>, root: &SyntaxNode, query: &Query) {
    for node in root.descendants() {
        let here = at(&node);
        if query.simplified.contains(&here) || is_dropped(query, here) {
            continue;
        }
        let what = match node.kind() {
            K::AND_EXPRESSION => Connective::All,
            K::OR_EXPRESSION => Connective::Any,
            K::NOT_EXPRESSION => {
                let of: Vec<_> = node.children().map(|n| at(&bare(&n))).collect();
                s.connective(at(&node), Connective::Not, &of);
                continue;
            }
            _ => continue,
        };
        let mut above = node.parent();
        while let Some(parent) = &above {
            if !is_around(parent) {
                break;
            }
            above = parent.parent();
        }
        if above.is_some_and(|parent| parent.kind() == node.kind()) {
            continue;
        }
        let of: Vec<_> = chain(&node, node.kind()).iter().map(at).collect();
        s.connective(at(&node), what, &of);
    }
}

/// Whether a node is a command of a pipeline.
// unproved(library): it reads a `rowan` node
fn is_command(node: &SyntaxNode) -> bool {
    node.kind() != K::QUERY
        && node.parent().is_some_and(|parent| {
            matches!(
                parent.kind(),
                K::QUERY | K::SOURCE_SUBQUERY | K::FORK_BRANCH
            )
        })
}

/// Whether a command is a `FROM` of one subquery and of no index: it is that
/// subquery, which has its own stages.
// unproved(library): it walks a `rowan` node
fn wraps(node: &SyntaxNode) -> bool {
    matches!(node.kind(), K::FROM_COMMAND | K::TS_COMMAND)
        && node.children().all(|n| n.kind() != K::INDEX_PATTERN)
        && node
            .children()
            .filter(|n| n.kind() == K::SOURCE_SUBQUERY)
            .count()
            == 1
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the session is told of a query: its stages and its connectives, each as the text
    /// it is at.
    fn told_of(query: &str) -> (Vec<String>, Vec<String>) {
        let mut s = Session::new(super::super::profile(), query);
        let read = opentide_esql::reading::read(query).unwrap().unwrap();
        told(&mut s, query, &read);
        let text = |at: (usize, usize)| query.get(at.0..at.1).unwrap_or_default().to_owned();
        let outline = s.outline();
        let stages = outline.stages.iter().map(|&at| text(at)).collect();
        let shapes = outline.shapes.iter().map(|one| {
            let of: Vec<String> = one.of.iter().map(|&at| text(at)).collect();
            format!("{:?} {} of {}", one.what, text(one.at), of.join(" | "))
        });
        (stages, shapes.collect())
    }

    /// What the reader wrote anew is not told, and what is inside a side that stays is.
    #[test]
    fn only_what_the_reader_wrote_anew_is_left_out() {
        let (_, shapes) = told_of("FROM a | WHERE b OR b OR CASE(x AND y, true, false)");
        assert_eq!(shapes, ["All x AND y of x | y"]);
        let (_, shapes) = told_of("FROM a | WHERE b OR (b AND CASE(x AND y, true, false))");
        assert_eq!(shapes, [""; 0]);
        let (_, shapes) = told_of("FROM a | WHERE b OR x == 1 OR y == 2");
        assert_eq!(shapes.len(), 1);
    }

    /// Each `AND`, `OR` and `NOT` is told once, a chain as one, and each command is a stage.
    #[test]
    fn every_connective_and_stage_is_told_from_the_tree() {
        let (stages, shapes) = told_of("FROM a | WHERE (x OR y) OR NOT (z AND w) | LIMIT 1");
        assert_eq!(
            stages,
            ["FROM a", "WHERE (x OR y) OR NOT (z AND w)", "LIMIT 1"]
        );
        assert_eq!(
            shapes,
            [
                "Any (x OR y) OR NOT (z AND w) of x | y | NOT (z AND w)",
                "Not NOT (z AND w) of z AND w",
                "All z AND w of z | w",
            ]
        );
    }

    /// A `FROM` of one subquery and no index is that subquery, which has its own stages; of two,
    /// or beside an index, it is a stage too.
    #[test]
    fn a_from_that_only_wraps_a_subquery_is_no_stage() {
        let (stages, _) = told_of("FROM (FROM a)");
        assert_eq!(stages, ["FROM a"]);
        let (stages, _) = told_of("FROM (FROM a), (FROM b)");
        assert_eq!(stages, ["FROM (FROM a), (FROM b)", "FROM a", "FROM b"]);
        let (stages, _) = told_of("FROM i, (FROM a)");
        assert_eq!(stages, ["FROM i, (FROM a)", "FROM a"]);
    }
}
