//! How high a plan stands: what keeps a long or deep query inside the nesting
//! that a small stack and a module allow.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;

use crate::form::{Argument, Boxed, Plan, Predicate, Term, Why};
use crate::words::BoxRows;

/// The most filters or columns in a row before they are written as one, so
/// that a long section does not nest a plan past what a module may.
pub(super) const APART: usize = 8;

/// The deepest a plan is written, counted in nodes above one another. A join,
/// an unnest and a value that reads the one before it each add one. A module
/// that nests much further does not fit a small stack.
pub(super) const TALL: usize = 24;

/// The whole query as a box, where its plan would nest too far.
pub(super) fn too_tall(at: ByteSpan) -> Plan {
    let of = Boxed::new(
        "yaral.nesting",
        Why::Unsupported,
        vec![Argument::Of(Term::text(
            "a plan of this many nodes above one another",
        ))],
    );
    Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[])
}

/// How many nodes of a plan are above one another, counted without recursion.
pub(super) fn height(plan: &Plan) -> usize {
    let mut todo = vec![(plan.draft(), 1)];
    let mut most = 0;
    while let Some((one, tall)) = todo.pop() {
        match &one.kind {
            opentide_mir::Kind::Object(members) => {
                for (key, value) in members {
                    let below = matches!(key.as_str(), "input" | "left" | "right" | "inputs");
                    most = most.max(tall);
                    if below {
                        todo.push((value, tall + 1));
                    }
                }
            }
            opentide_mir::Kind::List(items) => {
                todo.extend(items.iter().map(|item| (item, tall)));
            }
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
fn reads(of: &crate::form::Json, name: &str) -> bool {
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
