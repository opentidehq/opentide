//! A filter as a stage.
//!
//! What a condition says of an event is what it says of the row that the event is,
//! with what the pipeline has made of the columns so far.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Filter;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Stage, asked, behind, each_by, event_of, sound};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, holds};
#[cfg(verus_keep_ghost)]
use super::super::{self as stages, Event, Events, rows};

verus! {

/// Whether what is asked of a row is so.
pub type Test = spec_fn(Asked) -> bool;

/// What the named groups of a condition give: each name, with what it takes of what is
/// asked of a row. `Missing` where the expression is not found there.
pub type Captures = Seq<(Text, spec_fn(Asked) -> Value)>;

/// What the groups of a name give a row: what the first of them to give a value gives.
pub open spec fn first_there(of: Captures, name: Text, q: Asked) -> Value
    decreases of.len(),
{
    if of.len() == 0 {
        Value::Missing
    } else if of.last().0 == name {
        or_else(first_there(of.drop_last(), name, q), of.last().1(q))
    } else {
        first_there(of.drop_last(), name, q)
    }
}

/// The row that an event is: what it holds under the empty name.
pub open spec fn row_of(e: Event) -> Record {
    e(Seq::empty())->Map_0
}

/// Whether an event is that of a row of a pipeline that has made these columns.
pub open spec fn genuine(g: Ground, query: Text, cols: Layout, e: Event) -> bool {
    sound(g, query, cols, row_of(e)) && e == event_of(g, query, cols, row_of(e))
}

/// What a stage is asked of in a run, besides its events.
pub open spec fn asked_of_stage(g: Ground) -> stages::Asked {
    stages::Asked { env: g.env, now: g.run.now, start: g.run.start }
}

/// The events that a condition holds of, as they are and in their order
/// ([`rows::filter`]).
pub open spec fn passing(query: Text, cols: Layout, says: Test) -> Stage {
    |g: Ground, before: Events, after: Events|
        {
            &&& forall|i: int|
                0 <= i < before.len() ==> genuine(g, query, cols, #[trigger] before[i])
            &&& rows::filter(
                asked_of_stage(g),
                before,
                |e: Event| says(asked(g, query, cols, row_of(e))),
                after,
            )
        }
}

/// What the named groups make of one event: each field of a group's name holds what
/// the group takes, and what it held where the group takes nothing.
pub open spec fn takes(query: Text, cols: Layout, of: Captures) -> spec_fn(
    Ground,
    Event,
    Event,
) -> bool {
    |g: Ground, x: Event, y: Event|
        {
            &&& genuine(g, query, cols, x)
            &&& forall|name: Text|
                name.len() > 0 ==> #[trigger] y(name) == rows::assigned(
                    x,
                    name,
                    first_there(of, name, asked(g, query, cols, row_of(x))),
                )(name)
        }
}

/// What may be behind the named groups of a condition, which add their fields to each
/// event (functions-regex: "Fields with the names of the groups will be added to the
/// events").
pub open spec fn and_captured(may: May, query: Text, cols: Layout, of: Captures) -> May {
    if of.len() == 0 {
        may
    } else {
        behind(may, each_by(takes(query, cols, of)))
    }
}

/// A filter of CQL: the events it holds for.
pub open spec fn filtered(query: Text, cols: Layout, filter: Filter, depth: nat) -> Stage {
    passing(query, cols, |q: Asked| holds(q, filter, depth))
}

} // verus!
