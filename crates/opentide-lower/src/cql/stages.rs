//! What the stages of a CQL pipeline mean, apart from their lowering: the words
//! that every part of the meaning is said in.
//!
//! A stage takes some events and gives some events. What it means is a relation:
//! which events, in which order, it may give for those it was given. Where a page of
//! LogScale leaves something to the engine, the relation allows each of the answers.
//! Nothing here speaks of a module, and the lowering is proved to stay within it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

pub mod aggregates;
pub mod arrays;
pub mod joins;
pub mod named;
pub mod parsed;
pub mod read;
pub mod rows;

verus! {

/// An event as a pipeline has it: what each field holds, and `Missing` for a field
/// that it does not have.
pub type Event = spec_fn(Text) -> Value;

/// The events between two stages, in the order in which the pipeline has them. Two
/// stages that say nothing of an order may see them in different ones.
pub type Events = Seq<Event>;

/// What a stage is asked of, besides its events.
pub ghost struct Asked {
    /// What the engine answers where no page says it: `second(env, id)` for an open
    /// value of the profile, by its name there.
    pub env: Env,
    /// When the query was issued, in nanoseconds since the epoch.
    pub now: int,
    /// Where its window begins, in nanoseconds since the epoch; none where it has no
    /// start.
    pub start: Option<int>,
    /// Where its window ends, in nanoseconds since the epoch; none where the run says no
    /// end, and then it ends when it was issued.
    pub end: Option<int>,
}

/// The text that a value is: "values have no types: they are strings, read as the
/// context asks". `Missing` has none, and reads as the empty text.
pub open spec fn text_of(v: Value) -> Text {
    match as_text(v) {
        Some(text) => text,
        None => Seq::empty(),
    }
}

/// The number that a value reads as, an `Int` or a `Real`; `Missing` where it is none.
pub open spec fn number_of(v: Value) -> Value {
    match number(v) {
        Some(n) => n,
        None => Value::Missing,
    }
}

/// Whether a field holds something.
pub open spec fn there(v: Value) -> bool {
    !(v is Missing)
}

/// Whether two values are one value: "5 and \"5\" are one", and no value is one with
/// no value alone.
pub open spec fn same(a: Value, b: Value) -> bool {
    there(a) == there(b) && (there(a) ==> text_of(a) == text_of(b))
}

/// The digits of a number that is not negative.
pub open spec fn digits(n: nat) -> Text
    decreases n,
{
    let last = seq![(('0' as u32) + (n % 10)) as u32 as char];
    if n < 10 {
        last
    } else {
        digits(n / 10) + last
    }
}

/// The field that holds an element of an array: "an array is several fields named
/// `a[0]`, `a[1]` and so on".
pub open spec fn nth(array: Text, i: nat) -> Text {
    array + seq!['['] + digits(i) + seq![']']
}

/// An event with a field set, or removed where the value is `Missing`.
pub open spec fn set(e: Event, field: Text, v: Value) -> Event {
    |name: Text|
        if name == field {
            v
        } else {
            e(name)
        }
}

/// Whether these are the same events, each as often, in any order.
pub open spec fn in_any_order(before: Events, after: Events) -> bool {
    exists|order: Seq<int>|
        #![trigger is_order(order, before.len())]
        is_order(order, before.len()) && after =~= order.map_values(|i: int| before[i])
}

} // verus!
