//! What a stage that nothing computes may give. It leaves open what it does, within
//! what is known of its rows: that it gives each event again, with at most some fields
//! changed; a part of the events, so changed; or any events at all.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::BoxRows;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Does, Stage, each_by};
#[cfg(verus_keep_ghost)]
use super::super::{Event, Events, rows};

verus! {

/// Whether an event is another but for some fields. Where they are not named, any
/// field may differ.
pub open spec fn but_for(x: Event, y: Event, fields: Option<Set<Text>>) -> bool {
    fields matches Some(of) ==> forall|name: Text|
        name.len() > 0 && !of.contains(name) ==> #[trigger] y(name) == x(name)
}

/// What a box makes of an event.
pub open spec fn changed(fields: Option<Set<Text>>) -> Does {
    |g: crate::told::plans::Ground, x: Event, y: Event| but_for(x, y, fields)
}

/// Whether numbers below a bound rise from each to the next.
pub open spec fn rising(at: Seq<int>, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < n
    &&& forall|i: int, k: int| 0 <= i < k < at.len() ==> #[trigger] at[i] < #[trigger] at[k]
}

/// Whether some events are a part of others: each of those once at most, in the order
/// they had.
pub open spec fn part_of(before: Events, after: Events) -> bool {
    exists|at: Seq<int>| #[trigger]
        rising(at, before.len()) && after == at.map_values(|i: int| before[i])
}

/// Some of the events, as they were.
pub open spec fn a_part() -> Stage {
    |g: crate::told::plans::Ground, before: Events, after: Events| part_of(before, after)
}

/// A part of the events, each changed as `does` says.
pub open spec fn some_by(does: Does) -> Stage {
    |g: crate::told::plans::Ground, before: Events, after: Events|
        exists|some: Events| #[trigger]
            part_of(before, some) && rows::each(some, |x: Event, y: Event| does(g, x, y), after)
}

/// Any events at all.
pub open spec fn any_events() -> Stage {
    |g: crate::told::plans::Ground, before: Events, after: Events| true
}

/// What a box leaves open, by what is known of its rows and the fields it may write.
pub open spec fn left_open(rows: BoxRows, fields: Option<Set<Text>>) -> Stage {
    match rows {
        BoxRows::Each => each_by(changed(fields)),
        BoxRows::Some => some_by(changed(fields)),
        BoxRows::Any => any_events(),
    }
}

} // verus!
