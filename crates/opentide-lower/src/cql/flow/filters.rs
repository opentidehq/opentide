//! A filter node as the stage that keeps what a condition holds of.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_less};
#[cfg(verus_keep_ghost)]
use crate::told::{tells, true_when};

#[cfg(verus_keep_ghost)]
use super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{genuine, passing, row_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// Of what may be behind a flow, only the events of its rows.
pub open spec fn of_rows(may: May, query: Text, cols: Layout) -> May {
    |g: Ground, events: Events|
        may(g, events) && forall|i: int|
            0 <= i < events.len() ==> genuine(g, query, cols, #[trigger] events[i])
}

/// The event of a sound row is one of the flow's rows.
pub proof fn lemma_genuine(g: Ground, query: Text, cols: Layout, row: Record)
    requires
        sound(g, query, cols, row),
    ensures
        row_of(event_of(g, query, cols, row)) == row,
        genuine(g, query, cols, event_of(g, query, cols, row)),
{
    assert(event_of(g, query, cols, row)(Seq::empty()) == Value::Map(row));
}

/// What may be behind a flow may be said of the events of its rows alone.
pub proof fn lemma_of_rows(j: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(j, names, s, may),
    ensures
        flows(j, names, s, of_rows(may, s.query, s.cols)),
{
    let less = of_rows(may, s.query, s.cols);
    let was = |g: Ground, rows: Table| sits(g, s, may, rows);
    let is = |g: Ground, rows: Table| sits(g, s, less, rows);
    assert forall|g: Ground, rows: Table| #[trigger] was(g, rows) implies is(g, rows) by {
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies less(
            g,
            arranged(events(g, s, rows), order),
        ) by {
            let all = arranged(events(g, s, rows), order);
            assert forall|i: int| 0 <= i < all.len() implies genuine(
                g,
                s.query,
                s.cols,
                #[trigger] all[i],
            ) by {
                let at = order[i];
                assert(0 <= at < rows.len());
                assert(fit(g, s, rows[at].row));
                lemma_genuine(g, s.query, s.cols, rows[at].row);
            }
        }
    }
    lemma_table_less(j, names, was, is);
}

/// A filter node whose condition is true exactly when `says` does of a row that fits
/// is the stage that keeps the events `says` holds of.
pub proof fn lemma_filtered(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    test: Predicate,
    said: spec_fn(Asked) -> bool,
)
    requires
        flows(input, names, s, may),
        an_order(s.by),
        true_there(names, s.query, s.cols, test, said),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Filter { input: q, condition }
                && says_plan(input, *q) && says(test.formal(), condition)),
    ensures
        flows(j, names, s, behind(may, passing(s.query, s.cols, said))),
{
    let holds = |g: Ground, e: Event| said(asked(g, s.query, s.cols, row_of(e)));
    let less = of_rows(may, s.query, s.cols);
    lemma_of_rows(input, names, s, may);
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && #[trigger] has_plans(w, names) implies filters_by(
        w,
        p,
        input,
        s,
        holds,
    ) by {
        let g = ground(w);
        if let means::Plan::Filter { input: q, condition } = p {
            assert forall|here: Scope| fit(g, s, here.row) implies #[trigger] tells(
                w,
                condition,
                here,
                holds(g, event_of(g, s.query, s.cols, here.row)),
            ) by {
                assert(sound(g, s.query, s.cols, here.row));
                lemma_genuine(g, s.query, s.cols, here.row);
                assert(true_when(w, test, here, said(asked(g, s.query, s.cols, here.row))));
            }
        }
    }
    lemma_filter_flows(j, input, names, s, less, holds);
    let (a, b) = (behind(less, only(holds)), behind(may, passing(s.query, s.cols, said)));
    assert forall|g: Ground, after: Events| #[trigger] a(g, after) == b(g, after) by {
        let is = |e: Event| holds(g, e);
        let meant = |e: Event| said(asked(g, s.query, s.cols, row_of(e)));
        assert(is =~= meant);
        if a(g, after) {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                less(g, before) && #[trigger] only(holds)(g, before, made) && all_alike(made, after);
            assert(may(g, before) && passing(s.query, s.cols, said)(g, before, made));
        }
        if b(g, after) {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                may(g, before) && #[trigger] passing(s.query, s.cols, said)(g, before, made)
                    && all_alike(made, after);
            assert(less(g, before) && only(holds)(g, before, made));
        }
    }
    assert(a =~= b);
}

} // verus!
