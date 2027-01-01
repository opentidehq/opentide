//! A branch that assigns several fields: `y := lower(x) | z := "k" | w := n`.
//!
//! An assignment after another is asked of the event that the other one changed. A literal
//! is the same of every event, and a field that was not set before is what the event came
//! with, so the one `map` of the usual form, which reads every value from the row as it came,
//! gives what the assignments give one after another.
//!
//! The first assignment of a branch may assign any value: the events that it changes are rows
//! again where what it says is what a field may hold, which it is in every run of the module
//! ([`lemma_settles`]), so a flow only has to say what it gives on those ([`lemma_weaker_met`]).
//!
//! What is proved besides: a value that names a field is that field ([`lemma_source`]).
use opentide_cql::reading::{Expr, Kind};
use vstd::prelude::*;

use crate::cql::expr::starred;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::columns::settled;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::{May, Shape, arranged, events, flows, in_turn, sits, sound};
#[cfg(verus_keep_ghost)]
use super::super::super::super::meaning::{self, Asked, DEPTH, Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::read::filters::{genuine, row_of};
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::{of_event, set_ok, steady};
#[cfg(verus_keep_ghost)]
use crate::cql::flow;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};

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

/// Whether there is a run with these plans on this ground.
pub(super) open spec fn met(names: Names, g: Ground) -> bool {
    exists|w: World| #[trigger] has_plans(w, names) && ground(w) == g
}

/// Whether what some assignments say of each event that is a row's, on this ground, is what a
/// field may hold.
pub(super) open spec fn settles(
    g: Ground,
    query: Text,
    cols: Layout,
    to: Seq<(Text, flow::Says)>,
) -> bool {
    forall|i: int, e: Event|
        #![trigger to[i], genuine(g, query, cols, e)]
        0 <= i < to.len() && genuine(g, query, cols, e) ==> settled(
            to[i].1(of_event(g, query, cols, e)),
        ) && one_string(to[i].1(of_event(g, query, cols, e)))
}

/// The grounds that some assignments settle on.
pub(super) open spec fn settling(query: Text, cols: Layout, to: Seq<(Text, flow::Says)>) -> spec_fn(
    Ground,
) -> bool {
    |g: Ground| settles(g, query, cols, to)
}

/// Fewer assignments settle where more do.
pub(super) proof fn lemma_fewer_settle(
    g: Ground,
    query: Text,
    cols: Layout,
    had: Seq<(Text, flow::Says)>,
    more: (Text, flow::Says),
)
    requires
        settles(g, query, cols, had.push(more)),
    ensures
        settles(g, query, cols, had),
{
    let to = had.push(more);
    assert forall|i: int, e: Event|
        #![trigger had[i], genuine(g, query, cols, e)]
        0 <= i < had.len() && genuine(g, query, cols, e) implies settled(
        had[i].1(of_event(g, query, cols, e)),
    ) && one_string(had[i].1(of_event(g, query, cols, e))) by {
        assert(to[i] == had[i]);
    }
}

/// The values that are lowered settle wherever there is a run with their plans.
pub(super) proof fn lemma_settles(
    names: Names,
    query: Text,
    cols: Layout,
    set: Seq<(String, Term, bool)>,
    to: Seq<(Text, flow::Says)>,
    g: Ground,
)
    requires
        met(names, g),
        set.len() == to.len(),
        forall|i: int| 0 <= i < set.len() ==> set_ok(names, query, cols, #[trigger] set[i], to[i]),
    ensures
        settles(g, query, cols, to),
{
    let w = choose|w: World| #[trigger] has_plans(w, names) && ground(w) == g;
    assert forall|i: int, e: Event|
        #![trigger to[i], genuine(g, query, cols, e)]
        0 <= i < to.len() && genuine(g, query, cols, e) implies settled(
        to[i].1(of_event(g, query, cols, e)),
    ) && one_string(to[i].1(of_event(g, query, cols, e))) by {
        assert(set_ok(names, query, cols, set[i], to[i]));
        assert(has_plans(w, names) && sound(ground(w), query, cols, row_of(e)));
    }
}

/// A flow need only allow more where there is a run with its plans.
pub(super) proof fn lemma_weaker_met(j: formal::Json, names: Names, s: Shape, may: May, more: May)
    requires
        flows(j, names, s, may),
        forall|g: Ground, a: Events| #[trigger] may(g, a) && met(names, g) ==> more(g, a),
    ensures
        flows(j, names, s, more),
{
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && sits(ground(w), s, more, rows)) by {
        let g = ground(w);
        assert(table(w, p, at) matches Ok(rows) && sits(g, s, may, rows));
        let rows = table(w, p, at)->Ok_0;
        assert(met(names, g));
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies more(
            g,
            arranged(events(g, s, rows), order),
        ) by {
            assert(may(g, arranged(events(g, s, rows), order)));
        }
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
