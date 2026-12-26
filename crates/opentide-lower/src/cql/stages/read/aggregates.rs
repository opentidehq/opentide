//! The aggregate functions, read from a call: the rows each may give and the columns
//! those have.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Event as Where, Layout, args_of, argument};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Events, aggregates, in_any_order};
#[cfg(verus_keep_ghost)]
use super::columns::{name_in, of_parameters, once_each, rows_asked, switch};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// The rows an aggregate function may give for the events of a group.
pub type Aggregator = spec_fn(Asked, Events, Events) -> bool;

/// What a call of an aggregate function is read as.
pub ghost struct Reading {
    pub gives: Aggregator,
    /// The fields its rows may have, and whether each holds a number.
    pub columns: Seq<(Text, bool)>,
}

/// The name of a result: what `as` says, else the page's.
pub open spec fn result_name(call: Call, left_out: Text) -> Option<Text> {
    let named = match argument(args_of(call), "as"@) {
        None => Some(left_out),
        Some(arg) => name_in(arg),
    };
    match named {
        Some(name) => if name.len() > 0 {
            Some(name)
        } else {
            None
        },
        None => None,
    }
}

/// `count()`: "field", "distinct" and "as" (functions-count). Only a field has
/// distinct values.
pub open spec fn count_reading(call: Call) -> Option<Reading> {
    let args = args_of(call);
    let field = match argument(args, "field"@) {
        None => Some(None),
        Some(arg) => match name_in(arg) {
            Some(name) => if name.len() > 0 {
                Some(Some(name))
            } else {
                None
            },
            None => None,
        },
    };
    let distinct = switch(args, "distinct"@, false);
    match (result_name(call, aggregates::count_as()), field, distinct) {
        (Some(name), Some(field), Some(distinct)) => if !call.stray && of_parameters(
            args,
            seq!["field"@, "distinct"@, "as"@],
        ) && once_each(args) && (field is None ==> !distinct) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        aggregates::count(q, before, field, distinct, name, after),
                    columns: seq![(name, true)],
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// A function that stands as a stage of its own: the events of the search are one
/// group. It may read them in any order.
pub open spec fn alone(reading: Reading) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|read: Events| #[trigger]
            in_any_order(before, read) && (reading.gives)(rows_asked(g), read, after)
}

/// The columns of the rows a grouping gives, before any is set: the events of the
/// search are gone.
pub open spec fn gathered() -> Layout {
    Layout {
        made: Set::empty(),
        numbers: Set::empty(),
        lists: Set::empty(),
        changed: true,
        no_time: true,
        event: Where::Lost,
        elements: Map::empty(),
        around: Seq::empty(),
    }
}

} // verus!
