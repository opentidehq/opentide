//! Which copies an event has.
//!
//! "With unmodified expressions, each element in the repeated field is treated individually. If an
//! event's repeated field contains n elements, then the query is applied on n copies of the event"
//! (repeated fields). Nested ones are copied "at both levels (parent and child)" (known issues),
//! and two that are apart give every pair. "An event with no element keeps one copy, in which the
//! field has its zero value" (profile, "lists").
//!
//! Which fields are repeated is read from the event: a list is one. A copy is the element that it
//! has of each list, by the names down to the list.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Query;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::data::{dotted, first_field};
#[cfg(verus_keep_ghost)]
use super::reads::{Use, all_uses, reading_parts};

verus! {

/// The element that a copy has of each list.
pub type Copy = Map<Seq<Text>, nat>;

/// The copies that a path, read from its name `done` on in a record, makes of one copy.
pub open spec fn along(r: Record, names: Seq<Text>, done: nat, copy: Copy) -> Seq<Copy>
    decreases names.len() - done, 0nat,
{
    if done >= names.len() {
        seq![copy]
    } else {
        match first_field(r, names.skip(done as int), 1) {
            None => seq![copy],
            Some(k) => if k == 0 || done + k > names.len() {
                seq![copy]
            } else {
                let at = done + k;
                let found = value_at(r, dotted(names.skip(done as int).take(k as int)));
                let list = names.take(at as int);
                match found {
                    Value::List(items) => if items.len() == 0 {
                        seq![copy]
                    } else if copy.dom().contains(list) {
                        if copy[list] < items.len() {
                            inside(items[copy[list] as int], names, at, copy)
                        } else {
                            seq![copy]
                        }
                    } else {
                        Seq::new(
                            items.len(),
                            |i: int|
                                if 0 <= i < items.len() {
                                    inside(items[i], names, at, copy.insert(list, i as nat))
                                } else {
                                    Seq::empty()
                                },
                        ).flatten()
                    },
                    _ => inside(found, names, at, copy),
                }
            },
        }
    }
}

/// The same below a value that the path has come to.
pub open spec fn inside(item: Value, names: Seq<Text>, done: nat, copy: Copy) -> Seq<Copy>
    decreases names.len() - done, 1nat,
{
    match item {
        Value::Map(r) => along(r, names, done, copy),
        _ => seq![copy],
    }
}

/// The copies of an event for some paths.
pub open spec fn copies_of(r: Record, paths: Seq<Seq<Text>>) -> Seq<Copy>
    decreases paths.len(),
{
    if paths.len() == 0 {
        seq![Map::empty()]
    } else {
        copies_of(r, paths.drop_last()).map_values(
            |c: Copy| along(r, paths.last(), 0, c),
        ).flatten()
    }
}

/// The paths of a variable that are read one element at a time.
pub open spec fn unnested_of(read: Seq<Use>, var: Text) -> Seq<Seq<Text>> {
    read.filter(|u: Use| u.var == var && u.unnests).map_values(|u: Use| u.names)
}

/// The paths that make copies of the events of a variable.
pub open spec fn unnested(query: Query, var: Text) -> Seq<Seq<Text>> {
    unnested_of(all_uses(reading_parts(query)), var)
}

} // verus!
