//! A filter as a stage.
//!
//! What a condition says of an event is what it says of the row that the event is,
//! with what the pipeline has made of the columns so far.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Filter;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Stage, asked, event_of, sound};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, holds};
#[cfg(verus_keep_ghost)]
use super::super::{self as stages, Event, Events, rows};

verus! {

/// Whether what is asked of a row is so.
pub type Test = spec_fn(Asked) -> bool;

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

/// A filter of CQL: the events it holds for.
pub open spec fn filtered(query: Text, cols: Layout, filter: Filter, depth: nat) -> Stage {
    passing(query, cols, |q: Asked| holds(q, filter, depth))
}

} // verus!
