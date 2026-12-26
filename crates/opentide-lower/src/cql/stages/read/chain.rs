//! What a search reads, and its stages one after another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::time_or_missing;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, all_alike, arranged, event_of};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::super::Events;

verus! {

/// Whether an event is one a search reads: of its source, and its time in the window
/// of the run.
pub open spec fn searched_event(g: Ground) -> spec_fn(opentide_semantics::env::Event) -> bool {
    |v: opentide_semantics::env::Event|
        {
            &&& nodes::named(seq!["events"@], v.source)
            &&& g.run.start matches Some(t) ==> t < v.time || (t == v.time
                && opentide_semantics::keys::first_in(g.run.edges))
            &&& g.run.end matches Some(t) ==> v.time < t || (t == v.time
                && opentide_semantics::keys::last_in(g.run.edges))
        }
}

/// The events of the source in the window of the run.
pub open spec fn searched_events(g: Ground) -> Seq<opentide_semantics::env::Event> {
    g.run.events.filter(searched_event(g))
}

/// Their rows.
pub open spec fn searched_rows(g: Ground) -> Table {
    searched_events(g).map_values(
        |v: opentide_semantics::env::Event|
            Tuple { row: nodes::event_row(v), behind: Set::empty().insert(v.id) },
    )
}

/// What a search reads: the events of the source in the window, in any order.
pub open spec fn searched(query: Text, cols: Layout) -> May {
    |g: Ground, after: Events|
        exists|order: Seq<int>| #[trigger]
            is_order(order, searched_rows(g).len()) && all_alike(
                arranged(
                    searched_rows(g).map_values(|t: Tuple| event_of(g, query, cols, t.row)),
                    order,
                ),
                after,
            )
}

} // verus!
