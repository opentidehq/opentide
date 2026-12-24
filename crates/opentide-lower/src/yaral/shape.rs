//! How high a plan stands: what keeps a long or deep query inside the nesting
//! that a small stack and a module allow.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;

use crate::form::{Argument, Boxed, Json, Plan, Predicate, Term, Why};
use crate::words::BoxRows;

/// The most filters or columns in a row before they are written as one, so
/// that a long section does not nest a plan past what a module may.
pub(super) const APART: usize = 8;

/// The most objects above one another in a plan: its nodes, predicates and
/// terms together. The check of a module takes stack for each, and on a stack
/// of 1 MB a debug build fails a little above this. A module that nests past it
/// is written as a box.
pub(super) const TALL: usize = 30;

/// The most inputs whose joins are written. Each takes at least one level.
pub(super) const INPUTS: usize = TALL;

/// The whole query as a box, where its plan would nest too far.
pub(super) fn too_tall(at: ByteSpan) -> Plan {
    let of = Boxed::new(
        "yaral.nesting",
        Why::Unsupported,
        vec![Argument::Of(Term::text("a plan that nests this deeply"))],
    );
    Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[])
}

/// How many objects of a draft are above one another, counted without
/// recursion.
pub(super) fn height(draft: &Json) -> usize {
    let mut todo = vec![(draft, 1)];
    let mut most = 0;
    while let Some((one, high)) = todo.pop() {
        match &one.kind {
            opentide_mir::Kind::Object(members) => {
                most = most.max(high);
                todo.extend(members.iter().map(|(_, value)| (value, high + 1)));
            }
            opentide_mir::Kind::List(items) => todo.extend(items.iter().map(|item| (item, high))),
            _ => {}
        }
    }
    most
}

/// The filters in the order they are written, or their `and` where there are
/// many.
pub(super) fn filtered(mut plan: Plan, mut filters: Vec<(Predicate, ByteSpan)>) -> Plan {
    if filters.len() > APART {
        let start = filters.iter().map(|(_, s)| s.start).min().unwrap_or(0);
        let end = filters.iter().map(|(_, s)| s.end).max().unwrap_or(start);
        let all = filters.drain(..).map(|(f, _)| f).collect();
        let at = ByteSpan::new(start, end);
        return plan.filter(Predicate::all(all).at(at, &[])).at(at, &[]);
    }
    for (filter, at) in filters {
        plan = plan.filter(filter).at(at, &[]);
    }
    plan
}

/// The columns, each in the order it is written: one `map` for those that read
/// none of each other.
pub(super) fn mapped(mut plan: Plan, columns: Vec<(String, Term, ByteSpan)>) -> Plan {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut first: Option<ByteSpan> = None;
    for (name, term, at) in columns {
        let depends = set
            .iter()
            .any(|(made, _)| *made == name || reads(term.draft(), made));
        if depends && let Some(at) = first.take() {
            plan = plan.map(std::mem::take(&mut set)).at(at, &[]);
        }
        first.get_or_insert(at);
        set.push((name, term));
    }
    match first {
        Some(at) => plan.map(set).at(at, &[]),
        None => plan,
    }
}

/// Whether a term reads a column of this name.
fn reads(of: &Json, name: &str) -> bool {
    let mut todo = vec![of];
    while let Some(one) = todo.pop() {
        match &one.kind {
            opentide_mir::Kind::Object(members) => {
                for (key, value) in members {
                    if key == "field"
                        && matches!(&value.kind, opentide_mir::Kind::Str(s) if s == name)
                    {
                        return true;
                    }
                    todo.push(value);
                }
            }
            opentide_mir::Kind::List(items) => todo.extend(items),
            _ => {}
        }
    }
    false
}

/// The most terms above one another in arithmetic. A chain of operators nests
/// one term for each, so a long one is a box of its own, and the rest of the
/// query is lowered.
pub(super) const HIGH: usize = 22;
