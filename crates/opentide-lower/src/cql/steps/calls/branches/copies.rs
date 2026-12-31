//! A branch that assigns several fields, where a value copies a field: `y := n | z := m`.
//!
//! An assignment after another is asked of the event that the other one changed. A literal
//! is the same of every event, and a field that was not set before is what the event came
//! with, so the one `map` of the usual form, which reads every value from the row as it came,
//! gives what the assignments give one after another.
//!
//! What is proved: a value that names a field is that field ([`lemma_source`]), and what it
//! says of an event is what a field may hold ([`lemma_plain_settled`]).
use opentide_cql::reading::{Expr, Kind};
use vstd::prelude::*;

use crate::cql::expr::starred;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};

#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::super::super::super::meaning::{self, Asked, DEPTH, Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::read::filters::genuine;
#[cfg(verus_keep_ghost)]
use super::super::super::Event;
#[cfg(verus_keep_ghost)]
use super::{flow, of_event, steady};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// The field that a value names, where it is a field and no pattern of names.
pub(super) open spec fn source(expr: Expr) -> Option<Text> {
    match expr.is {
        Kind::Name(name) => if name@.len() > 0 && !name@.contains('*') {
            Some(name@)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a value is that of a field, whatever it is asked of.
pub(super) open spec fn copies(says: flow::Says, name: Text) -> bool {
    &&& name.len() > 0
    &&& forall|q: Asked| #[trigger] says(q) == field(q, name)
}

/// Whether a value is a literal or a copy of a field.
pub(super) open spec fn plain(says: flow::Says) -> bool {
    steady(says) || exists|name: Text| #[trigger] copies(says, name)
}

/// Whether a field is none of those that are assigned.
pub(super) open spec fn unset(had: Seq<(Text, flow::Says)>, name: Text) -> bool {
    forall|i: int| 0 <= i < had.len() ==> (#[trigger] had[i]).0 != name
}

/// Whether a value is the same behind some assignments as before them: a literal, or a copy
/// of a field that none of them sets.
pub(super) open spec fn follows(says: flow::Says, had: Seq<(Text, flow::Says)>) -> bool {
    steady(says) || exists|name: Text| #[trigger] copies(says, name) && unset(had, name)
}

/// A value that names a field is that field.
pub(super) proof fn lemma_source(expr: Expr, depth: nat)
    requires
        source(expr) is Some,
        depth < DEPTH,
    ensures
        copies(|q: Asked| meaning::value(q, expr, depth), source(expr)->0),
{
    let says = |q: Asked| meaning::value(q, expr, depth);
    let name = source(expr)->0;
    assert forall|q: Asked| #[trigger] says(q) == field(q, name) by {
        assert(meaning::value(q, expr, depth) == field(q, name));
    }
}

/// A literal or a copy says of an event what a field may hold.
pub(super) proof fn lemma_plain_settled(
    g: Ground,
    query: Text,
    cols: Layout,
    e: Event,
    says: flow::Says,
)
    requires
        genuine(g, query, cols, e),
        plain(says),
    ensures
        settled(says(of_event(g, query, cols, e))),
        one_string(says(of_event(g, query, cols, e))),
{
    let q = of_event(g, query, cols, e);
    if !steady(says) {
        let name = choose|name: Text| #[trigger] copies(says, name);
        assert(says(q) == field(q, name));
        lemma_field_settled(g, query, cols, crate::cql::stages::read::filters::row_of(e), name);
    }
}

} // verus!

/// The field that a value copies, where it is a field and no pattern of names.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> source(*expr) == Some(name@),
        r is None ==> source(*expr) is None,
)]
pub(super) fn source_of(expr: &Expr) -> Option<&str> {
    match &expr.is {
        Kind::Name(name) if !name.is_empty() && !starred(name) => Some(name.as_str()),
        _ => None,
    }
}
