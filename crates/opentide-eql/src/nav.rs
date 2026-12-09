//! Spans and text of the rowan tree as the analysis reports them: a node spans its first to its
//! last visible token (whitespace and comments around it are not part of it), and a node that
//! stands for one token spans that token. Found by walking the first or the last children down,
//! never by recursion.

use crate::highlight::is_leaf;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_core::ByteSpan;
use rowan::{NodeOrToken, TextRange};
use std::collections::HashMap;

/// A child the analysis sees: a node, or a token that is not trivia.
fn visible(element: &rowan::SyntaxElement<crate::syntax::Lang>) -> bool {
    crate::step();
    match element {
        NodeOrToken::Node(_) => true,
        NodeOrToken::Token(t) => !t.kind().is_trivia(),
    }
}

/// The range of a node's own first token that is not trivia, else its whole range.
fn own_token_range(node: &SyntaxNode) -> TextRange {
    node.children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .find(|t| !t.kind().is_trivia())
        .map_or_else(|| node.text_range(), |t| t.text_range())
}

/// One step of [`edge`]'s walk down from `node`: the child to go on from, or where the walk ends.
enum Edge {
    Down(SyntaxNode),
    At(usize),
}

fn edge_step(node: &SyntaxNode, first: bool) -> Edge {
    let at = |r: TextRange| usize::from(if first { r.start() } else { r.end() });
    if is_leaf(node.kind()) {
        return Edge::At(at(own_token_range(node)));
    }
    // The last child is found from the end: a run's node, or the error node a query too
    // deep leaves, can hold thousands of children.
    let child = if first {
        node.children_with_tokens().find(visible)
    } else {
        std::iter::successors(node.last_child_or_token(), |c| c.prev_sibling_or_token())
            .find(visible)
    };
    match child {
        Some(NodeOrToken::Node(child)) => Edge::Down(child),
        Some(NodeOrToken::Token(token)) => Edge::At(at(token.text_range())),
        None => Edge::At(at(own_token_range(node))),
    }
}

/// Where the first (`first`) or the last visible child of `node`, and so on down, starts or ends.
fn edge(node: &SyntaxNode, first: bool) -> usize {
    let mut node = node.clone();
    loop {
        match edge_step(&node, first) {
            Edge::Down(child) => node = child,
            Edge::At(at) => return at,
        }
    }
}

/// The edges [`edge`] found, by node: every node a walk passed ends at the same place, so the
/// span of a node below one already spanned is a lookup, not a walk of its own. `hover` spans
/// one node at each level of a path, and the analysis one expression at each level of a nest
/// the parser found a problem in; each was a walk down the rest of it: quadratic in the depth
/// of a query nested to the parser's limit.
#[derive(Default)]
pub(crate) struct Edges(HashMap<(SyntaxNode, bool), usize>);

impl Edges {
    fn edge(&mut self, node: &SyntaxNode, first: bool) -> usize {
        let mut path = Vec::new();
        let mut current = node.clone();
        let at = loop {
            if let Some(&at) = self.0.get(&(current.clone(), first)) {
                break at;
            }
            let step = edge_step(&current, first);
            path.push(current);
            match step {
                Edge::Down(child) => current = child,
                Edge::At(at) => break at,
            }
        };
        for passed in path {
            self.0.insert((passed, first), at);
        }
        at
    }

    pub(crate) fn span(&mut self, node: &SyntaxNode) -> ByteSpan {
        if node.kind() == K::SOURCE_FILE {
            return ByteSpan::new(0, usize::from(node.text_range().end()));
        }
        ByteSpan::new(self.edge(node, true), self.edge(node, false))
    }
}

/// The span of `node`.
pub(crate) fn span(node: &SyntaxNode) -> ByteSpan {
    if node.kind() == K::SOURCE_FILE {
        return ByteSpan::new(0, usize::from(node.text_range().end()));
    }
    ByteSpan::new(edge(node, true), edge(node, false))
}

/// The text of `node`'s span.
pub(crate) fn text<'a>(node: &SyntaxNode, source: &'a str) -> &'a str {
    let s = span(node);
    source.get(s.start..s.end).unwrap_or("")
}

/// The span of `node`'s first visible child (a keyword, most often).
pub(crate) fn first_child_span(node: &SyntaxNode) -> ByteSpan {
    match node.children_with_tokens().find(visible) {
        Some(NodeOrToken::Node(child)) => span(&child),
        Some(NodeOrToken::Token(token)) => {
            let r = token.text_range();
            ByteSpan::new(usize::from(r.start()), usize::from(r.end()))
        }
        None => span(node),
    }
}

/// What stands at byte `offset`, for hover: the text of the deepest node or token whose span
/// holds it (a node standing for one token as a whole), and the kind of the node it stands in.
/// Each level takes the first visible child that starts at or before `offset` and ends after
/// it; between children, the node itself.
pub(crate) fn element_at<'a>(
    root: &SyntaxNode,
    offset: usize,
    source: &'a str,
) -> (&'a str, Option<K>) {
    let mut node = root.clone();
    let mut edges = Edges::default();
    loop {
        if node != *root && is_leaf(node.kind()) {
            return (text(&node, source), node.parent().map(|p| p.kind()));
        }
        let mut next = None;
        for child in node.children_with_tokens() {
            crate::step();
            // A span lies in its element's range: only an element whose range holds `offset`
            // needs its span, a walk down its edges.
            let whole = child.text_range();
            if usize::from(whole.end()) <= offset {
                continue;
            }
            if offset < usize::from(whole.start()) {
                break;
            }
            let range = match &child {
                NodeOrToken::Node(n) => edges.span(n),
                NodeOrToken::Token(t) if t.kind() != K::WHITESPACE => {
                    let r = t.text_range();
                    ByteSpan::new(usize::from(r.start()), usize::from(r.end()))
                }
                NodeOrToken::Token(_) => continue,
            };
            if range.end <= offset {
                continue;
            }
            if offset < range.start {
                break;
            }
            next = Some((child, range));
            break;
        }
        match next {
            Some((NodeOrToken::Node(child), _)) => node = child,
            Some((NodeOrToken::Token(_), range)) => {
                return (
                    source.get(range.start..range.end).unwrap_or(""),
                    Some(node.kind()),
                );
            }
            None => return (text(&node, source), node.parent().map(|p| p.kind())),
        }
    }
}
