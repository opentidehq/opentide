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
use super::super::stages::parsed::{
    but_open, json_event, json_leaves, json_put, named_twice, one_leaf_left, under,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::assigned;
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
    written: spec_fn((Text, Json)) -> Value,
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
                    written(leaves[m]),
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
    written: spec_fn((Text, Json)) -> Value,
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

/// Of the values that are assigned to one name, the event has that of one of them.
proof fn lemma_assigned_some(x: Event, to: Seq<(Text, Value)>, name: Text) -> (k: int)
    requires
        exists|i: int| 0 <= i < to.len() && (#[trigger] to[i]).0 == name,
    ensures
        0 <= k < to.len(),
        to[k].0 == name,
        assign_all(x, to)(name) == assigned(x, name, to[k].1)(name),
        to[k].1 is Missing ==> forall|i: int|
            0 <= i < to.len() && (#[trigger] to[i]).0 == name ==> to[i].1 is Missing,
    decreases to.len(),
{
    let last = to.len() - 1;
    let rest = to.drop_last();
    assert(assign_all(x, to) == assigned(assign_all(x, rest), to[last].0, to[last].1));
    if to[last].0 == name && !(to[last].1 is Missing) {
        last
    } else if exists|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == name {
        let k = lemma_assigned_some(x, rest, name);
        assert(rest[k] == to[k]);
        assert(to[k].1 is Missing ==> forall|i: int|
            0 <= i < to.len() && (#[trigger] to[i]).0 == name ==> to[i].1 is Missing) by {
            if to[k].1 is Missing {
                assert forall|i: int|
                    0 <= i < to.len() && (#[trigger] to[i]).0
                        == name implies to[i].1 is Missing by {
                    if i < last {
                        assert(rest[i] == to[i]);
                    }
                }
            }
        }
        k
    } else {
        let i = choose|i: int| 0 <= i < to.len() && (#[trigger] to[i]).0 == name;
        assert(i == last) by {
            if i < last {
                assert(rest[i] == to[i]);
            }
        }
        lemma_assigned(x, rest, name, Value::Missing);
        assert forall|i: int| 0 <= i < to.len() && (#[trigger] to[i]).0 == name implies i
            == last by {
            if i < last {
                assert(rest[i] == to[i]);
            }
        }
        last
    }
}

/// The event of all the leaves is one that [`but_open`] allows.
pub proof fn lemma_made_open(
    x: Event,
    j: Json,
    values: Seq<Value>,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
)
    requires
        values.len() == json_leaves(j, Seq::empty()).len(),
    ensures
        but_open(
            json_event(
                x,
                json_leaves(j, Seq::empty()),
                values,
                prefix,
                nulls,
                exclude_empty,
                replaces,
            ),
            x,
            j,
            values,
            prefix,
            nulls,
            exclude_empty,
            replaces,
        ),
{
    let leaves = json_leaves(j, Seq::empty());
    let made = json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces);
    assert forall|name: Text|
        name.len() > 0 && #[trigger] named_twice(leaves, prefix, name) implies exists|i: int|
     #[trigger]
        one_leaf_left(made, x, leaves, values, prefix, nulls, exclude_empty, replaces, name, i) by {
        lemma_made_leaf(x, leaves, values, prefix, nulls, exclude_empty, replaces, name);
    }
}

/// A name that a leaf is written to has in the event of all the leaves what one of the
/// leaves of that name writes there.
pub proof fn lemma_made_leaf(
    x: Event,
    leaves: Seq<(Text, Json)>,
    values: Seq<Value>,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    name: Text,
)
    requires
        named_twice(leaves, prefix, name),
    ensures
        exists|i: int| #[trigger]
            one_leaf_left(
                json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces),
                x,
                leaves,
                values,
                prefix,
                nulls,
                exclude_empty,
                replaces,
                name,
                i,
            ),
{
    let to = Seq::new(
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
    );
    let made = json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces);
    assert(made == assign_all(x, to));
    let (a, b) = choose|a: int, b: int|
        0 <= a < b < leaves.len() && prefix + (#[trigger] leaves[a]).0 == name && prefix + (
        #[trigger] leaves[b]).0 == name;
    assert(to[a].0 == name);
    let k = lemma_assigned_some(x, to, name);
    assert(to[k].1 == json_put(x, name, leaves[k].1, values[k], nulls, exclude_empty, replaces));
    assert(json_put(x, name, leaves[k].1, values[k], nulls, exclude_empty, replaces) is Missing
        ==> forall|i: int|
        0 <= i < leaves.len() && prefix + (#[trigger] leaves[i]).0 == name ==> json_put(
            x,
            name,
            leaves[i].1,
            values[i],
            nulls,
            exclude_empty,
            replaces,
        ) is Missing) by {
        if to[k].1 is Missing {
            assert forall|i: int|
                0 <= i < leaves.len() && prefix + (#[trigger] leaves[i]).0 == name implies json_put(
                x,
                name,
                leaves[i].1,
                values[i],
                nulls,
                exclude_empty,
                replaces,
            ) is Missing by {
                assert(to[i].0 == name);
            }
        }
    }
    assert(one_leaf_left(made, x, leaves, values, prefix, nulls, exclude_empty, replaces, name, k));
}

/// A name that does not start with the prefix is as it was in the event of any leaves.
pub proof fn lemma_json_outside(
    x: Event,
    j: Json,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    written: spec_fn((Text, Json)) -> Value,
    name: Text,
)
    requires
        !under(prefix, name),
    ensures
        ({
            let leaves = json_leaves(j, Seq::empty());
            let values = Seq::new(leaves.len(), |m: int| written(leaves[m]));
            json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces)(name) == x(name)
        }),
{
    let leaves = json_leaves(j, Seq::empty());
    let values = Seq::new(leaves.len(), |m: int| written(leaves[m]));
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
