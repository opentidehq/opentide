//! A list of Lucene's clauses as `all`, `any` and `not`.
//!
//! Verus: out of scope (rule 4): it reads a tree; `crate::seal` checks what comes
//! out

use opentide_core::ByteSpan;
use opentide_lucene::reading::{Clause, Name, Part, Query, Role, Says};

use crate::kuery::words;
use crate::seal::Connective;
use crate::session::Session;

/// A part of a query.
pub struct Node<'p> {
    /// Its place.
    pub at: ByteSpan,
    /// What it is.
    pub is: Is<'p>,
}

/// What a part of a query is.
pub enum Is<'p> {
    /// Every one of them.
    All(Vec<Node<'p>>),
    /// One of them, or more.
    Any(Vec<Node<'p>>),
    /// Not it.
    Not(Box<Node<'p>>),
    /// What is asked of a field.
    Asks(Option<&'p Name>, &'p Query),
    /// Clauses whose reading nobody states.
    Unstated,
}

impl Node<'_> {
    /// Moves its places to where its text begins in another query.
    pub fn move_by(&mut self, by: usize) {
        self.at = ByteSpan::new(self.at.start + by, self.at.end + by);
        match &mut self.is {
            Is::All(of) | Is::Any(of) => of.iter_mut().for_each(|n| n.move_by(by)),
            Is::Not(of) => of.move_by(by),
            Is::Asks(..) | Is::Unstated => {}
        }
    }
}

/// What a query's tree is, and the clauses that change no result.
///
/// `solr` is for Carbon Black's grammar, of which nobody states how `AND` and `OR`
/// bind side by side, or what a list of nothing but `NOT` finds within another.
pub fn read<'p>(part: &'p Part, solr: bool, idle: &mut Vec<ByteSpan>) -> Node<'p> {
    clauses(part, solr, true, idle)
}

fn clauses<'p>(part: &'p Part, solr: bool, top: bool, idle: &mut Vec<ByteSpan>) -> Node<'p> {
    let (of, mixed) = match &part.says {
        Says::Asks(name, query) => {
            return Node {
                at: part.at,
                is: Is::Asks(name.as_ref(), query),
            };
        }
        Says::List { of, mixed } => (of, *mixed),
    };
    let here = |is| Node { at: part.at, is };
    let has = |role| of.iter().any(|c| c.role == role);
    let required = has(Role::Must);
    let negative = of.iter().all(|c| c.role == Role::Not);
    if solr && (mixed || negative && !top)
        || required && has(Role::Should) && (!lasting(of) || shifting(of))
    {
        return here(Is::Unstated);
    }
    let (mut wanted, mut others) = (Vec::new(), Vec::new());
    for clause in of {
        match clause.role {
            Role::Should if required => idle.push(clause.whole),
            Role::Should => wanted.push(clauses(&clause.part, solr, false, idle)),
            Role::Must => others.push(clauses(&clause.part, solr, false, idle)),
            Role::Not => {
                let of = clauses(&clause.part, solr, false, idle);
                others.push(Node {
                    at: clause.whole,
                    is: Is::Not(Box::new(of)),
                });
            }
        }
    }
    if let (Some(first), Some(last)) = (wanted.first(), wanted.last()) {
        let at = ByteSpan::new(first.at.start, last.at.end);
        if others.is_empty() {
            return chain(part.at, wanted, false);
        }
        others.insert(0, chain(at, wanted, false));
    }
    chain(part.at, others, true)
}

/// Whether a required clause is there whatever the field: one of a text without a
/// word is none for a field cut into words, and then the others count.
fn lasting(of: &[Clause]) -> bool {
    let mut musts = of.iter().filter(|c| c.role == Role::Must);
    musts.any(|c| !gone(&c.part)) || of.iter().all(|c| !gone(&c.part))
}

/// Whether a clause that may be none comes after an optional one: an `AND` that
/// follows it then makes the optional one required.
fn shifting(of: &[Clause]) -> bool {
    let after = of.iter().skip_while(|c| c.role != Role::Should);
    after
        .into_iter()
        .any(|c| c.role != Role::Should && gone(&c.part))
}

/// Whether a part may be none.
fn gone(part: &Part) -> bool {
    match &part.says {
        Says::Asks(_, Query::Text { text, .. }) => words::doubtful(text),
        Says::Asks(..) => false,
        Says::List { of, .. } => of.iter().all(|c| gone(&c.part)),
    }
}

/// Some parts as one: a chain of one connective is one list, whatever its
/// parentheses.
fn chain(at: ByteSpan, of: Vec<Node<'_>>, all: bool) -> Node<'_> {
    let mut parts = Vec::new();
    for node in of {
        match node.is {
            Is::All(of) if all => parts.extend(of),
            Is::Any(of) if !all => parts.extend(of),
            is => parts.push(Node { at: node.at, is }),
        }
    }
    match (parts.pop(), parts.is_empty()) {
        (Some(only), true) => only,
        (last, _) => {
            parts.extend(last);
            let is = if all { Is::All(parts) } else { Is::Any(parts) };
            Node { at, is }
        }
    }
}

/// Tells the session of every connective.
pub fn connectives(s: &mut Session<'_>, node: &Node<'_>) {
    let (what, of) = match &node.is {
        Is::All(of) => (Connective::All, of.iter().collect()),
        Is::Any(of) => (Connective::Any, of.iter().collect()),
        Is::Not(of) => (Connective::Not, vec![&**of]),
        Is::Asks(..) | Is::Unstated => return,
    };
    let places: Vec<ByteSpan> = of.iter().map(|n| n.at).collect();
    s.connective(node.at, what, &places);
    for node in of {
        connectives(s, node);
    }
}
