//! What the lowering reads of an SPL tree: its parts, its texts, and the
//! connectives and stages that the module is then held to.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree

use opentide_core::ByteSpan;
use opentide_spl::SyntaxKind as K;
use opentide_spl::SyntaxNode as Node;

use super::place::Places;
use crate::seal::Connective;
use crate::session::Session;

/// The child nodes.
pub(super) fn nodes(of: &Node) -> Vec<Node> {
    of.children().collect()
}

/// The first child of a kind.
pub(super) fn child(of: &Node, kind: K) -> Option<Node> {
    of.children().find(|n| n.kind() == kind)
}

/// Whether a node has such a token of its own.
pub(super) fn has(of: &Node, kind: K) -> bool {
    tokens(of).contains(&kind)
}

/// The kinds of a node's own tokens, without white space and comments.
pub(super) fn tokens(of: &Node) -> Vec<K> {
    of.children_with_tokens()
        .filter_map(|e| e.as_token().map(|t| t.kind()))
        .filter(|k| !matches!(k, K::WHITESPACE | K::COMMENT))
        .collect()
}

/// A node's text without the white space around it.
pub(super) fn text(of: &Node) -> String {
    of.text().to_string().trim().to_owned()
}

/// A node's own text in small letters: an option's name, a command's.
pub(super) fn word(of: &Node) -> String {
    text(of).to_lowercase()
}

/// The first word of a stage: its command.
pub(super) fn command(of: &Node) -> String {
    of.children_with_tokens()
        .find(|e| !matches!(e.kind(), K::WHITESPACE | K::COMMENT))
        .map(|e| {
            e.as_token()
                .map(|t| t.text().to_owned())
                .or_else(|| e.as_node().map(text))
                .unwrap_or_default()
                .to_lowercase()
        })
        .unwrap_or_default()
}

/// What a quoted word holds between its quotes, as it is written, and the
/// quote; `None` for a word without.
pub(super) fn quoted(of: &str) -> Option<(&str, char)> {
    let quote = of.chars().next().filter(|c| matches!(c, '"' | '\''))?;
    let inside = of.strip_prefix(quote)?;
    Some((inside.strip_suffix(quote).unwrap_or(inside), quote))
}

/// A string of `eval`, `where`, `rex` and `regex`: `\"` is a quote and `\\` a
/// backslash; any other backslash stands for itself.
pub(super) fn unescaped(of: &str) -> String {
    let mut out = String::with_capacity(of.len());
    let mut rest = of.chars().peekable();
    while let Some(c) = rest.next() {
        match (c, rest.peek().copied()) {
            ('\\', Some(next @ ('\\' | '"'))) => {
                out.push(next);
                rest.next();
            }
            _ => out.push(c),
        }
    }
    out
}

/// The name a field, an alias or a table is written with. Single quotes are a
/// part of it: they take a name out of them in an expression alone.
pub(super) fn name(of: &Node) -> String {
    let written = text(of);
    match quoted(&written) {
        Some((inside, '"')) => unescaped(inside),
        _ => written,
    }
}

/// The options of a stage, `name=value`, wherever they stand in it.
pub(super) fn options(of: &Node) -> Vec<(String, Node)> {
    let here = |n: &Node| {
        matches!(
            n.kind(),
            K::COMMAND_OPTION | K::DEDUP_OPTION | K::TSTATS_OPTION
        )
    };
    of.children()
        .flat_map(|n| {
            if matches!(n.kind(), K::ARGUMENT_LIST | K::BY_CLAUSE | K::OVER_CLAUSE) {
                n.children().filter(here).collect::<Vec<_>>()
            } else {
                Some(n).filter(here).into_iter().collect()
            }
        })
        .map(|n| {
            let written = text(&n);
            let name = written.split('=').next().unwrap_or_default().trim();
            (name.to_lowercase(), n)
        })
        .collect()
}

/// The value of an option, without its quotes.
pub(super) fn value(option: &Node) -> String {
    let written = text(option);
    let value = written.split_once('=').map_or("", |(_, v)| v).trim();
    match quoted(value) {
        Some((inside, '"')) => unescaped(inside),
        _ => value.to_owned(),
    }
}

/// `t`, `true` and `1`, or `f`, `false` and `0`.
pub(super) fn flag(option: &Node) -> Option<bool> {
    match value(option).to_lowercase().as_str() {
        "t" | "true" | "1" => Some(true),
        "f" | "false" | "0" => Some(false),
        _ => None,
    }
}

/// A condition as its connectives, whatever its parentheses: a chain of one
/// connective is one part.
pub(super) enum Cond {
    /// `and`, written or not.
    All(Vec<Cond>),
    /// `or`.
    Any(Vec<Cond>),
    /// `not`, with where it is.
    Not(Box<Cond>, (usize, usize)),
    /// One of two, and not both.
    Xor(Box<Cond>, Box<Cond>),
    /// Anything else.
    One(Node),
}

fn range(of: &Node) -> (usize, usize) {
    // A node may end in white space, which is no part of what it says.
    let start = usize::from(of.text_range().start());
    let whole = of.text().to_string();
    (start, start + whole.trim_end().len())
}

impl Cond {
    /// Where it is.
    pub(super) fn range(&self) -> (usize, usize) {
        match self {
            Self::All(of) | Self::Any(of) => (
                of.first().map_or(0, |c| c.range().0),
                of.last().map_or(0, |c| c.range().1),
            ),
            Self::Not(_, at) => *at,
            Self::Xor(a, b) => (a.range().0, b.range().1),
            Self::One(node) => range(node),
        }
    }

    fn all(of: Vec<Self>) -> Self {
        Self::chain(of, true)
    }

    fn any(of: Vec<Self>) -> Self {
        Self::chain(of, false)
    }

    fn chain(of: Vec<Self>, and: bool) -> Self {
        let mut flat = Vec::with_capacity(of.len());
        for one in of {
            match one {
                Self::All(more) if and => flat.extend(more),
                Self::Any(more) if !and => flat.extend(more),
                one => flat.push(one),
            }
        }
        if flat.len() == 1
            && let Some(one) = flat.pop()
        {
            return one;
        }
        if and {
            Self::All(flat)
        } else {
            Self::Any(flat)
        }
    }
}

/// An expression of `eval` or `where` as a condition: `None` where it has no
/// connective at its top, and is a comparison, a call or a value.
pub(super) fn condition(of: &Node) -> Cond {
    match of.kind() {
        K::PAREN_EXPR => match of.children().next() {
            Some(inner) => condition(&inner),
            None => Cond::One(of.clone()),
        },
        K::UNARY_EXPR if tokens(of).iter().any(|k| is_not(*k)) => match of.children().next() {
            Some(inner) => Cond::Not(Box::new(condition(&inner)), range(of)),
            None => Cond::One(of.clone()),
        },
        K::BIN_EXPR => {
            let joins = tokens(of);
            let parts: Vec<Node> = nodes(of);
            let and = |k: &K| matches!(k, K::AND_KW | K::AND_LOWER_KW);
            let or = |k: &K| matches!(k, K::OR_KW | K::OR_LOWER_KW | K::XOR_KW);
            if joins.is_empty() || parts.len() != joins.len() + 1 {
                Cond::One(of.clone())
            } else if joins.iter().all(and) {
                Cond::all(parts.iter().map(condition).collect())
            } else if joins.iter().all(or) {
                let mut parts = parts.iter().map(condition);
                let mut held: Vec<Cond> = parts.next().into_iter().collect();
                for (join, part) in joins.iter().zip(parts) {
                    if *join == K::XOR_KW {
                        let before = Cond::any(std::mem::take(&mut held));
                        held.push(Cond::Xor(Box::new(before), Box::new(part)));
                    } else {
                        held.push(part);
                    }
                }
                Cond::any(held)
            } else {
                Cond::One(of.clone())
            }
        }
        _ => Cond::One(of.clone()),
    }
}

fn is_not(k: K) -> bool {
    matches!(k, K::NOT_KW | K::NOT_LOWER_KW | K::BANG)
}

/// The words of a search that say when, and are no condition.
const WHEN: [&str; 6] = [
    "earliest",
    "latest",
    "_index_earliest",
    "_index_latest",
    "starttimeu",
    "endtimeu",
];

/// `earliest=-1h`: the word and its value.
pub(super) fn when(of: &Node) -> Option<(String, String)> {
    let written = text(of);
    let (name, value) = written.split_once('=')?;
    let name = name.trim().to_lowercase();
    let value = value.trim();
    let value = quoted(value).map_or(value, |(inside, _)| inside);
    (of.kind() == K::FIELD_VALUE && WHEN.contains(&name.as_str())).then(|| (name, value.to_owned()))
}

/// The terms of a search as a condition, `NOT` before `OR` before `AND`, and
/// the terms that set the window. `None` where nothing is asked.
pub(super) fn search(of: &Node, generates: bool) -> (Option<Cond>, Vec<Node>) {
    let mut times = Vec::new();
    let mut and: Vec<Cond> = Vec::new();
    let mut or: Vec<Cond> = Vec::new();
    let mut nots: Vec<usize> = Vec::new();
    let mut joined = false;
    for item in of.children() {
        let start = usize::from(item.text_range().start());
        if item.kind() == K::SEARCH_BOOLEAN {
            match text(&item).as_str() {
                "NOT" => nots.push(start),
                "OR" => joined = true,
                _ => {}
            }
            continue;
        }
        if generates && nots.is_empty() && !joined && when(&item).is_some() {
            times.push(item);
            continue;
        }
        let mut one = match item.kind() {
            K::SEARCH_GROUP => {
                match child(&item, K::SEARCH_EXPRESSION).and_then(|inner| search(&inner, false).0) {
                    Some(inner) => inner,
                    None => continue,
                }
            }
            _ => Cond::One(item.clone()),
        };
        let end = range(&item).1;
        for from in nots.drain(..).rev() {
            one = Cond::Not(Box::new(one), (from, end));
        }
        if joined {
            or.push(one);
        } else {
            if !or.is_empty() {
                and.push(Cond::any(std::mem::take(&mut or)));
            }
            or.push(one);
        }
        joined = false;
    }
    if !or.is_empty() {
        and.push(Cond::any(or));
    }
    ((!and.is_empty()).then(|| Cond::all(and)), times)
}

/// Whether a stage begins its pipeline, so that a search there reads the index.
pub(super) fn first(stage: &Node) -> bool {
    stage.parent().is_none_or(|p| {
        p.children()
            .next()
            .is_some_and(|n| n.text_range() == stage.text_range())
    })
}

/// The condition a node is, where it is one.
fn connected(node: &Node) -> Option<Cond> {
    match node.kind() {
        K::BARE_SEARCH => search(node, first(node)).0,
        K::SEARCH_EXPRESSION => {
            let reads = node.parent().is_some_and(|p| {
                p.kind() == K::TSTATS_COMMAND || (p.kind() == K::SEARCH_COMMAND && first(&p))
            });
            search(node, reads).0
        }
        K::BIN_EXPR | K::UNARY_EXPR | K::PAREN_EXPR => Some(condition(node)),
        _ => None,
    }
}

/// Whether a connective stands anywhere in a node.
pub(super) fn joins(of: &Node) -> bool {
    let mut todo = vec![of.clone()];
    while let Some(node) = todo.pop() {
        if !matches!(connected(&node), Some(Cond::One(_)) | None) {
            return true;
        }
        todo.extend(node.children());
    }
    false
}

/// Tells a session every stage and every connective a tree has.
pub(super) fn outline(of: &Node, places: &Places<'_>, session: &mut Session<'_>) {
    let mut todo = vec![of.clone()];
    while let Some(node) = todo.pop() {
        if node.kind() == K::PIPELINE {
            for stage in node.children() {
                session.stage(places.span(range(&stage)));
            }
        }
        let cond = connected(&node);
        match cond {
            Some(Cond::One(_)) | None => todo.extend(node.children()),
            Some(cond) => said(&cond, places, session, &mut todo),
        }
    }
}

fn said(cond: &Cond, places: &Places<'_>, session: &mut Session<'_>, todo: &mut Vec<Node>) {
    let at = places.span(cond.range());
    let spans =
        |of: &[Cond]| -> Vec<ByteSpan> { of.iter().map(|c| places.span(c.range())).collect() };
    match cond {
        Cond::All(of) | Cond::Any(of) => {
            let what = if matches!(cond, Cond::All(_)) {
                Connective::All
            } else {
                Connective::Any
            };
            session.connective(at, what, &spans(of));
            for one in of {
                said(one, places, session, todo);
            }
        }
        Cond::Not(of, _) => {
            session.connective(at, Connective::Not, &[places.span(of.range())]);
            said(of, places, session, todo);
        }
        Cond::Xor(a, b) => {
            said(a, places, session, todo);
            said(b, places, session, todo);
        }
        Cond::One(node) => todo.push(node.clone()),
    }
}

/// Where a node is, without the white space after it.
pub(super) fn at(of: &Node) -> (usize, usize) {
    range(of)
}
