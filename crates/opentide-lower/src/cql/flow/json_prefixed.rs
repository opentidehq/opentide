//! `parseJson()` with a prefix: a name that does not start with the prefix keeps the
//! event's value, whatever the leaves of the JSON value are.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{json_event, json_leaves, json_put, under};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{Nulls, assign_all};
#[cfg(verus_keep_ghost)]
use super::json_top::lemma_assigned;

verus! {

/// The names and values that the stage assigns.
spec fn assigns(
    x: Event,
    j: Json,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    written: spec_fn(Json) -> Value,
) -> Seq<(Text, Value)> {
    let leaves = json_leaves(j, Seq::empty());
    Seq::new(
        leaves.len(),
        |m: int|
            (
                prefix + leaves[m].0,
                json_put(
                    x,
                    prefix + leaves[m].0,
                    leaves[m].1,
                    written(leaves[m].1),
                    nulls,
                    exclude_empty,
                    replaces,
                ),
            ),
    )
}

/// A name that does not start with the prefix is none that is assigned.
proof fn lemma_outside(
    x: Event,
    j: Json,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    written: spec_fn(Json) -> Value,
    name: Text,
)
    requires
        !under(prefix, name),
    ensures
        assign_all(x, assigns(x, j, prefix, nulls, exclude_empty, replaces, written))(name) == x(
            name,
        ),
{
    let leaves = json_leaves(j, Seq::empty());
    let to = assigns(x, j, prefix, nulls, exclude_empty, replaces, written);
    assert forall|m: int| 0 <= m < to.len() implies (#[trigger] to[m]).0 != name by {
        assert((prefix + leaves[m].0).take(prefix.len() as int) =~= prefix);
    }
    lemma_assigned(x, to, name, Value::Missing);
}

/// A name that does not start with the prefix is as it was in the event of any leaves.
pub proof fn lemma_json_outside(
    x: Event,
    j: Json,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    written: spec_fn(Json) -> Value,
    name: Text,
)
    requires
        !under(prefix, name),
    ensures
        ({
            let leaves = json_leaves(j, Seq::empty());
            let values = Seq::new(leaves.len(), |m: int| written(leaves[m].1));
            json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces)(name) == x(name)
        }),
{
    let leaves = json_leaves(j, Seq::empty());
    let values = Seq::new(leaves.len(), |m: int| written(leaves[m].1));
    let to = assigns(x, j, prefix, nulls, exclude_empty, replaces, written);
    assert(json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces) == assign_all(
        x,
        to,
    )) by {
        assert(Seq::new(
            leaves.len(),
            |i: int|
                (
                    prefix + leaves[i].0,
                    json_put(
                        x,
                        prefix + leaves[i].0,
                        leaves[i].1,
                        values[i],
                        nulls,
                        exclude_empty,
                        replaces,
                    ),
                ),
        ) =~= to);
    }
    lemma_outside(x, j, prefix, nulls, exclude_empty, replaces, written, name);
}

} // verus!
