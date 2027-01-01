//! What a stage that nothing computes may give: what LogScale answered when it was
//! asked. What is answered is left open, and so is what the box was asked of it; that
//! the events after it hold it is not. A box that answers row by row gives each event
//! again with what the answer for it has, or a part of them, so made. One that answers
//! all at once gives the rows of its answer.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Reply, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{columns_of, present_rows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, holds, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::BoxRows;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Does, Stage, each_by};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::{Event, Events, rows};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Whether an event is another but for some fields. Where they are not named, any
/// field may differ.
pub open spec fn but_for(x: Event, y: Event, fields: Option<Set<Text>>) -> bool {
    fields matches Some(of) ==> forall|name: Text|
        name.len() > 0 && !of.contains(name) ==> #[trigger] y(name) == x(name)
}

/// Whether a box named `name` was asked of some rows in this run, and answered `v`.
/// Which of the askings of that name it was is left open, and so what it was asked with.
pub open spec fn answered_by(g: Ground, name: Text, v: Value) -> bool {
    exists|ask: Ask| #[trigger]
        (g.env.boxes)(ask) == Reply::Gives(v) && ask.call.name == name && ask.inputs.len() > 0
            && ask.call.holds is None
}

/// What an answer for a row has under the column of a field.
pub open spec fn answer_of(v: Value, field: Text) -> Value {
    value_at(columns_of(v), column_of(field))
}

/// A field whose column says what it holds, whatever columns the pipeline has made. The
/// name of an element, `a[0]`, may be read from the column of the whole array, which the
/// stage does not know of: of such a name nothing is said unless the box names it.
pub open spec fn plain(field: Text) -> bool {
    field.len() > 0 && field.last() != ']'
}

/// A plain field that is read from its column also while the rows are the events of the
/// search, where `@timestamp`, `@ingesttimestamp` and `@id` are read from what the event
/// was sent with. Of those three, nothing is said where a box that names no columns
/// answers with one of them.
pub open spec fn read_as_column(field: Text) -> bool {
    plain(field) && field != "@timestamp"@ && field != "@ingesttimestamp"@ && field != "@id"@
}

/// What a box that answers row by row puts into the fields of an event that it may write.
/// Where it names them, each holds what the answer has, and nothing where the answer
/// lacks the column. Where it names none, a field holds what the answer has where it has
/// the column, and what it held where it has not.
pub open spec fn written_from(v: Value, fields: Option<Set<Text>>, x: Event, y: Event) -> bool {
    match fields {
        Some(of) => forall|f: Text|
            f.len() > 0 && of.contains(f) ==> #[trigger] y(f) == answer_of(v, f),
        None => forall|f: Text|
            #![trigger y(f)]
            {
                &&& plain(f) && !holds(columns_of(v), column_of(f)) ==> y(f) == x(f)
                &&& read_as_column(f) && holds(columns_of(v), column_of(f)) ==> y(f) == answer_of(
                    v,
                    f,
                )
            },
    }
}

/// What a box makes of an event that it keeps or drops by nothing: what LogScale answered
/// for it is in the fields it may write, and the others are as they were.
pub open spec fn row_says(name: Text, fields: Option<Set<Text>>) -> Does {
    |g: Ground, x: Event, y: Event|
        but_for(x, y, fields) && exists|v: Value| #[trigger]
            answered_by(g, name, v) && written_from(v, fields, x, y)
}

/// The same of an event that a box keeps which may leave one out: its answer is there.
pub open spec fn kept_says(name: Text, fields: Option<Set<Text>>) -> Does {
    |g: Ground, x: Event, y: Event|
        but_for(x, y, fields) && exists|v: Value| #[trigger]
            answered_by(g, name, v) && !(v is Missing) && written_from(v, fields, x, y)
}

/// When a box may leave an event out: its answer for it is missing.
pub open spec fn may_go(name: Text) -> spec_fn(Ground, Event) -> bool {
    |g: Ground, x: Event| answered_by(g, name, Value::Missing)
}

/// Whether numbers below a bound rise from each to the next.
pub open spec fn rising(at: Seq<int>, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < n
    &&& forall|i: int, k: int| 0 <= i < k < at.len() ==> #[trigger] at[i] < #[trigger] at[k]
}

/// Whether some events are a part of others: each of those once at most, in the order
/// they had, and none left out but as `gone` allows.
pub open spec fn part_of(
    g: Ground,
    gone: spec_fn(Ground, Event) -> bool,
    before: Events,
    after: Events,
) -> bool {
    exists|at: Seq<int>| #[trigger]
        rising(at, before.len()) && after == at.map_values(|i: int| before[i]) && forall|i: int|
            0 <= i < before.len() && !at.contains(i) ==> gone(g, #[trigger] before[i])
}

/// Some of the events, as they were.
pub open spec fn a_part(gone: spec_fn(Ground, Event) -> bool) -> Stage {
    |g: Ground, before: Events, after: Events| part_of(g, gone, before, after)
}

/// A part of the events, each changed as `does` says.
pub open spec fn some_by(does: Does, gone: spec_fn(Ground, Event) -> bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|some: Events| #[trigger]
            part_of(g, gone, before, some) && rows::each(
                some,
                |x: Event, y: Event| does(g, x, y),
                after,
            )
}

/// What an event holds that is made of one row of an answer to all rows: in each plain
/// field what the row has under its column. It may hold nothing in a field that the box
/// does not name, and `@timestamp` may be nothing: it is read from the time of an event,
/// which a row of an answer has not, unless the pipeline has made its column.
pub open spec fn all_from(r: Value, fields: Option<Set<Text>>, y: Event) -> bool {
    forall|f: Text|
        #![trigger y(f)]
        plain(f) ==> {
            ||| y(f) == answer_of(r, f)
            ||| f == "@timestamp"@ && y(f) is Missing
            ||| fields matches Some(of) && !of.contains(f) && y(f) is Missing
        }
}

/// The events are the rows of one answer, in some order.
pub open spec fn from_all(name: Text, fields: Option<Set<Text>>) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|v: Value| #[trigger]
            answered_by(g, name, v) && after.len() == present_rows(v).len() && exists|
                order: Seq<int>,
            | #[trigger]
                is_order(order, present_rows(v).len()) && forall|i: int|
                    0 <= i < after.len() ==> all_from(
                        present_rows(v)[order[i]],
                        fields,
                        #[trigger] after[i],
                    )
}

/// What a box of this name leaves open, by what is known of its rows and the fields it
/// may write. It is unfolded only where a box is proved or shown not to hold something:
/// the stages that may be a box are many, and none of their proofs reads it.
#[verifier::opaque]
pub open spec fn left_open(name: Text, rows: BoxRows, fields: Option<Set<Text>>) -> Stage {
    match rows {
        BoxRows::Each => each_by(row_says(name, fields)),
        BoxRows::Some => some_by(kept_says(name, fields), may_go(name)),
        BoxRows::Any => from_all(name, fields),
    }
}

/// A box of this name that answers all at once: what stands where nothing reads a stage.
pub open spec fn all_box(name: Text) -> Stage {
    left_open(name, BoxRows::Any, None)
}

} // verus!
