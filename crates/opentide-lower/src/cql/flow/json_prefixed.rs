//! `parseJson()` with a prefix, in the names that `get` can be asked for: a name that
//! does not start with the prefix keeps the event's value, and the prefix with a plain
//! key after it has what the member of that key writes. Of an array, such a name keeps
//! the event's value too.
//!
//! This is the meaning's side only. The lowering of `parseJson()` is not proved.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, parses};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    element_path, element_runs, json_event, json_gives, json_leaves, json_put, json_written,
    member_path, member_runs, nameless,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{Nulls, assign_all};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, text_of, there};
#[cfg(verus_keep_ghost)]
use super::json_top::{
    is_member, lemma_assigned, lemma_flat_all, lemma_flat_has, lemma_of_member, marked, nests,
    plain_name, top_put,
};

verus! {

/// Whether a name starts with the prefix.
pub open spec fn under(prefix: Text, name: Text) -> bool {
    prefix.len() <= name.len() && name.take(prefix.len() as int) == prefix
}

/// What the stage leaves in the prefix with a plain key after it.
pub open spec fn keyed_field(
    x: Event,
    j: Json,
    name: Text,
    key: Text,
    nulls: Nulls,
    exclude_empty: bool,
    written: spec_fn(Json) -> Value,
) -> Value {
    match j {
        Json::Object(members) => if exists|i: int| #[trigger] is_member(members, key, i) {
            let leaf = members[choose|i: int| #[trigger] is_member(members, key, i)].1;
            let v = top_put(leaf, written(leaf), nulls, exclude_empty);
            if !nests(leaf) && there(v) {
                v
            } else {
                x(name)
            }
        } else {
            x(name)
        },
        _ => x(name),
    }
}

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

/// Every element of an array writes marked names.
proof fn lemma_list_marked(items: Seq<Json>)
    requires
        items.len() > 0,
    ensures
        forall|m: int|
            0 <= m < json_leaves(Json::List(items), Seq::empty()).len() ==> marked(
                (#[trigger] json_leaves(Json::List(items), Seq::empty())[m]).0,
            ),
{
    let parts = element_runs(items, Seq::empty());
    assert(json_leaves(Json::List(items), Seq::empty()) == parts.flatten());
    let says = |one: (Text, Json)| marked(one.0);
    assert forall|i: int, m: int| 0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
        #[trigger] parts[i][m],
    ) by {
        let at = element_path(Seq::empty(), i as nat);
        assert(at.len() > 0 && at[0] == '[');
        assert(parts[i] == json_leaves(items[i], at));
        lemma_under_bracket(items[i], at);
    }
    lemma_flat_all(parts, says);
}

/// A name that starts with `[` writes names that start so.
proof fn lemma_under_bracket(j: Json, at: Text)
    requires
        at.len() > 0,
        at[0] == '[',
    ensures
        forall|m: int|
            0 <= m < json_leaves(j, at).len() ==> marked((#[trigger] json_leaves(j, at)[m]).0),
{
    assert(marked(at)) by {
        assert(at[0] == '[');
    }
    lemma_of_member(at, j);
    if !nests(j) {
        assert(json_leaves(j, at) == seq![(at, j)]);
    }
}

/// A leaf of a plain key is the member of that key, and each member without parts is
/// such a leaf.
proof fn lemma_key_leaves(members: Seq<(Text, Json)>, key: Text)
    requires
        parses(Json::Object(members)),
        members.len() > 0,
        forall|i: int| 0 <= i < members.len() ==> (#[trigger] members[i]).0.len() > 0,
        plain_name(key),
    ensures
        ({
            let leaves = json_leaves(Json::Object(members), Seq::empty());
            let there_is = exists|i: int| #[trigger] is_member(members, key, i);
            let leaf = members[choose|i: int| #[trigger] is_member(members, key, i)].1;
            &&& forall|m: int|
                0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == key ==> there_is && !nests(
                    leaf,
                ) && leaves[m].1 == leaf
            &&& there_is && !nests(leaf) ==> exists|m: int|
                0 <= m < leaves.len() && #[trigger] leaves[m] == (key, leaf)
        }),
{
    reveal(parses);
    let leaves = json_leaves(Json::Object(members), Seq::empty());
    let parts = member_runs(members, Seq::empty());
    assert(leaves == parts.flatten());
    let there_is = exists|i: int| #[trigger] is_member(members, key, i);
    let at = choose|i: int| #[trigger] is_member(members, key, i);
    let leaf = members[at].1;
    let says = |one: (Text, Json)| one.0 == key ==> there_is && !nests(leaf) && one.1 == leaf;
    assert forall|i: int, m: int| 0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
        #[trigger] parts[i][m],
    ) by {
        let (own, value) = members[i];
        assert(member_path(Seq::empty(), own) == own);
        lemma_of_member(own, value);
        assert(parts[i] == json_leaves(value, own));
        if parts[i][m].0 == key {
            assert(!nests(value));
            assert(parts[i][m] == (own, value));
            assert(is_member(members, key, i));
            assert(is_member(members, key, at));
            if i < at {
                assert(members[i].0 != members[at].0);
            } else if at < i {
                assert(members[at].0 != members[i].0);
            }
        }
    }
    lemma_flat_all(parts, says);
    assert forall|m: int| 0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == key implies there_is
        && !nests(leaf) && leaves[m].1 == leaf by {
        assert(says(parts.flatten()[m]));
    }
    if there_is && !nests(leaf) {
        assert(member_path(Seq::empty(), key) == key);
        lemma_of_member(key, leaf);
        assert(parts[at] == json_leaves(leaf, key));
        assert(parts[at][0] == (key, leaf));
        lemma_flat_has(parts, at, 0);
    }
}

/// The prefix and a plain key have what the member of that key writes.
proof fn lemma_keyed(
    x: Event,
    j: Json,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    written: spec_fn(Json) -> Value,
    key: Text,
)
    requires
        parses(j),
        !nameless(j),
        (j matches Json::Object(members) && members.len() > 0) || (j matches Json::List(items)
            && items.len() > 0),
        plain_name(key),
        (prefix + key)[0] != '@',
    ensures
        assign_all(x, assigns(x, j, prefix, nulls, exclude_empty, replaces, written))(prefix + key)
            == keyed_field(x, j, prefix + key, key, nulls, exclude_empty, written),
{
    let leaves = json_leaves(j, Seq::empty());
    let to = assigns(x, j, prefix, nulls, exclude_empty, replaces, written);
    let name = prefix + key;
    // A name assigned is the prefix and a leaf's path.
    assert forall|m: int| 0 <= m < to.len() && (#[trigger] to[m]).0 == name implies leaves[m].0
        == key by {
        assert(leaves[m].0 =~= (prefix + leaves[m].0).skip(prefix.len() as int));
        assert(key =~= name.skip(prefix.len() as int));
    }
    match j {
        Json::List(items) => {
            lemma_list_marked(items);
            assert forall|m: int| 0 <= m < to.len() implies (#[trigger] to[m]).0 != name by {
                if to[m].0 == name {
                    assert(marked(leaves[m].0));
                }
            }
            lemma_assigned(x, to, name, Value::Missing);
        },
        Json::Object(members) => {
            assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).0.len()
                > 0 by {}
            lemma_key_leaves(members, key);
            let there_is = exists|i: int| #[trigger] is_member(members, key, i);
            let leaf = members[choose|i: int| #[trigger] is_member(members, key, i)].1;
            let v = if there_is && !nests(leaf) {
                top_put(leaf, written(leaf), nulls, exclude_empty)
            } else {
                Value::Missing
            };
            assert forall|m: int| 0 <= m < to.len() && (#[trigger] to[m]).0 == name implies to[m].1
                == v by {
                assert(leaves[m].0 == key);
            }
            lemma_assigned(x, to, name, v);
            if there_is && !nests(leaf) {
                let m = choose|m: int| 0 <= m < leaves.len() && #[trigger] leaves[m] == (key, leaf);
                assert(to[m].0 == name);
            } else {
                assert forall|m: int| 0 <= m < to.len() implies (#[trigger] to[m]).0 != name by {
                    if to[m].0 == name {
                        assert(leaves[m].0 == key);
                    }
                }
            }
        },
        _ => {},
    }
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

/// `parseJson()` allows, of an event whose field reads as an object or an array with
/// something in it, one event that keeps every name without the prefix and has in the
/// prefix with a plain key what the member of that key writes.
pub proof fn lemma_json_prefixed(
    g: Ground,
    x: Event,
    field: Text,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    j: Json,
    written: spec_fn(Json) -> Value,
)
    requires
        there(x(field)),
        read_json(text_of(x(field))) == Some(j),
        parses(j),
        !nameless(j),
        (j matches Json::Object(members) && members.len() > 0) || (j matches Json::List(items)
            && items.len() > 0),
        forall|m: int|
            #![trigger json_leaves(j, Seq::empty())[m]]
            0 <= m < json_leaves(j, Seq::empty()).len() ==> json_written(
                json_leaves(j, Seq::empty())[m].1,
                written(json_leaves(j, Seq::empty())[m].1),
            ),
    ensures
        exists|y: Event|
            {
                &&& #[trigger] json_gives(field, prefix, nulls, exclude_empty, replaces)(
                    g,
                    x,
                    Some(y),
                )
                &&& forall|name: Text| !under(prefix, name) ==> #[trigger] y(name) == x(name)
                &&& forall|key: Text|
                    plain_name(key) && (prefix + key)[0] != '@' ==> #[trigger] y(prefix + key)
                        == keyed_field(x, j, prefix + key, key, nulls, exclude_empty, written)
            },
{
    let leaves = json_leaves(j, Seq::empty());
    let values = Seq::new(leaves.len(), |m: int| written(leaves[m].1));
    let y = json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces);
    let to = assigns(x, j, prefix, nulls, exclude_empty, replaces, written);
    assert(y == assign_all(x, to)) by {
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
    assert(json_gives(field, prefix, nulls, exclude_empty, replaces)(g, x, Some(y))) by {
        assert forall|m: int| 0 <= m < leaves.len() implies json_written(
            (#[trigger] leaves[m]).1,
            values[m],
        ) by {}
    }
    assert forall|name: Text| !under(prefix, name) implies #[trigger] y(name) == x(name) by {
        lemma_outside(x, j, prefix, nulls, exclude_empty, replaces, written, name);
    }
    assert forall|key: Text| plain_name(key) && (prefix + key)[0] != '@' implies #[trigger] y(
        prefix + key,
    ) == keyed_field(x, j, prefix + key, key, nulls, exclude_empty, written) by {
        lemma_keyed(x, j, prefix, nulls, exclude_empty, replaces, written, key);
    }
}

} // verus!
