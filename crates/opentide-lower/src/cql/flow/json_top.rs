//! `parseJson()` of an object, for the names that a member of the object can have
//! itself: no `.`, no `[`, and no `@` first. For such a name, what the meaning writes
//! ([`super::super::stages::parsed::json_leaves`]) is what the member of that name
//! gives, which is what `get` reads of the parsed object.
//!
//! An empty object is left out, and so is one with a member of an empty name: the meaning names the members
//! under it as if they were members of the whole object, which no page says.
//!
//! This is the meaning's side only. The lowering of `parseJson()` is not proved.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, entries, parses, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, over, place, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    element_path, element_runs, json_event, json_gives, json_leaves, json_put, json_written,
    leaves_written, member_leaves, member_path, member_runs, said_number, unsaid_leaf,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{Nulls, assign_all, json_value};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, text_of, there};
#[cfg(verus_keep_ghost)]
use super::json_prefixed::lemma_made_open;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;

verus! {

/// Whether a text has a `.` or a `[`.
pub open spec fn marked(name: Text) -> bool {
    exists|k: int| 0 <= k < name.len() && (#[trigger] name[k] == '.' || name[k] == '[')
}

/// A name that only a member of the whole object writes.
pub open spec fn plain_name(name: Text) -> bool {
    name.len() > 0 && !marked(name) && name[0] != '@'
}

/// Whether a value has parts with names of their own.
pub open spec fn nests(j: Json) -> bool {
    match j {
        Json::List(items) => items.len() > 0,
        Json::Object(members) => members.len() > 0,
        _ => false,
    }
}

/// Whether the member of an object at a place has a name.
pub open spec fn is_member(members: Seq<(Text, Json)>, name: Text, i: int) -> bool {
    0 <= i < members.len() && members[i].0 == name
}

/// What a leaf writes under a plain name.
pub open spec fn top_put(leaf: Json, v: Value, nulls: Nulls, exclude_empty: bool) -> Value {
    if leaf is List || leaf is Object || unsaid_leaf(leaf) {
        v
    } else {
        json_value(v, nulls, exclude_empty)
    }
}

/// What the stage leaves in a plain name: the event's own value where no member has
/// the name, where the member has parts, or where it writes nothing.
pub open spec fn top_field(
    x: Event,
    members: Seq<(Text, Json)>,
    name: Text,
    nulls: Nulls,
    exclude_empty: bool,
    written: spec_fn((Text, Json)) -> Value,
) -> Value {
    if exists|i: int| #[trigger] is_member(members, name, i) {
        let leaf = members[choose|i: int| #[trigger] is_member(members, name, i)].1;
        let v = top_put(leaf, written((name, leaf)), nulls, exclude_empty);
        if !nests(leaf) && there(v) {
            v
        } else {
            x(name)
        }
    } else {
        x(name)
    }
}

/// Each of a flattened run is in one of its runs.
pub(super) proof fn lemma_flat_all<A>(parts: Seq<Seq<A>>, says: spec_fn(A) -> bool)
    requires
        forall|i: int, k: int|
            0 <= i < parts.len() && 0 <= k < parts[i].len() ==> says(#[trigger] parts[i][k]),
    ensures
        forall|m: int| 0 <= m < parts.flatten().len() ==> says(#[trigger] parts.flatten()[m]),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let rest = parts.drop_first();
        assert forall|i: int, k: int| 0 <= i < rest.len() && 0 <= k < rest[i].len() implies says(
            #[trigger] rest[i][k],
        ) by {
            assert(rest[i] == parts[i + 1]);
            assert(says(parts[i + 1][k]));
        }
        lemma_flat_all(rest, says);
        assert(parts.flatten() == parts.first() + rest.flatten());
        assert forall|m: int| 0 <= m < parts.flatten().len() implies says(
            #[trigger] parts.flatten()[m],
        ) by {
            if m < parts.first().len() {
                assert(says(parts[0][m]));
            } else {
                assert(parts.flatten()[m] == rest.flatten()[m - parts.first().len()]);
            }
        }
    }
}

/// Each of each run is in the flattened run.
pub(super) proof fn lemma_flat_has<A>(parts: Seq<Seq<A>>, i: int, k: int)
    requires
        0 <= i < parts.len(),
        0 <= k < parts[i].len(),
    ensures
        exists|m: int|
            0 <= m < parts.flatten().len() && #[trigger] parts.flatten()[m] == parts[i][k],
    decreases parts.len(),
{
    let rest = parts.drop_first();
    assert(parts.flatten() == parts.first() + rest.flatten());
    if i == 0 {
        assert(parts.flatten()[k] == parts[i][k]);
    } else {
        assert(rest[i - 1] == parts[i]);
        lemma_flat_has(rest, i - 1, k);
        let m = choose|m: int|
            0 <= m < rest.flatten().len() && #[trigger] rest.flatten()[m] == rest[i - 1][k];
        assert(parts.flatten()[m + parts.first().len()] == parts[i][k]);
    }
}

/// A path with a mark, put after a text.
proof fn lemma_marks(at: Text, then: Text)
    requires
        then.len() > 0,
        then[0] == '.' || then[0] == '[',
    ensures
        marked(at + then),
{
    assert((at + then)[at.len() as int] == then[0]);
}

/// Every name under a marked path is marked.
pub(super) proof fn lemma_marked_below(j: Json, at: Text)
    requires
        marked(at),
    ensures
        forall|m: int|
            0 <= m < json_leaves(j, at).len() ==> marked((#[trigger] json_leaves(j, at)[m]).0),
    decreases j, 1nat,
{
    let says = |leaf: (Text, Json)| marked(leaf.0);
    match j {
        Json::List(items) => {
            if items.len() > 0 {
                let parts = element_runs(items, at);
                assert(json_leaves(j, at) == parts.flatten());
                assert forall|i: int, m: int|
                    0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                    #[trigger] parts[i][m],
                ) by {
                    let under = element_path(at, i as nat);
                    assert(under[at.len() as int] == '[');
                    assert(parts[i] == json_leaves(items[i], under));
                    lemma_marked_below(items[i], under);
                }
                lemma_flat_all(parts, says);
            }
        },
        Json::Object(members) => {
            if members.len() > 0 {
                let parts = member_runs(members, at);
                assert(member_leaves(members, at) == parts.flatten());
                assert forall|i: int, m: int|
                    0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                    #[trigger] parts[i][m],
                ) by {
                    let under = member_path(at, members[i].0);
                    assert(under[at.len() as int] == '.');
                    assert(parts[i] == json_leaves(members[i].1, under));
                    lemma_marked_below(members[i].1, under);
                }
                lemma_flat_all(parts, says);
            }
        },
        _ => {},
    }
}

/// A member of the whole object writes its own name, or marked ones.
pub(super) proof fn lemma_of_member(key: Text, j: Json)
    requires
        key.len() > 0,
    ensures
        !nests(j) ==> json_leaves(j, key) == seq![(key, j)],
        nests(j) ==> forall|m: int|
            0 <= m < json_leaves(j, key).len() ==> marked((#[trigger] json_leaves(j, key)[m]).0),
{
    let says = |leaf: (Text, Json)| marked(leaf.0);
    match j {
        Json::List(items) => {
            if items.len() > 0 {
                let parts = element_runs(items, key);
                assert(json_leaves(j, key) == parts.flatten());
                assert forall|i: int, m: int|
                    0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                    #[trigger] parts[i][m],
                ) by {
                    let under = element_path(key, i as nat);
                    assert(under[key.len() as int] == '[');
                    assert(parts[i] == json_leaves(items[i], under));
                    lemma_marked_below(items[i], under);
                }
                lemma_flat_all(parts, says);
            }
        },
        Json::Object(members) => {
            if members.len() > 0 {
                let parts = member_runs(members, key);
                assert(member_leaves(members, key) == parts.flatten());
                assert forall|i: int, m: int|
                    0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                    #[trigger] parts[i][m],
                ) by {
                    let under = member_path(key, members[i].0);
                    assert(under[key.len() as int] == '.');
                    assert(parts[i] == json_leaves(members[i].1, under));
                    lemma_marked_below(members[i].1, under);
                }
                lemma_flat_all(parts, says);
            }
        },
        _ => {},
    }
}

/// What a name has once several are assigned, where all that assign it give one value.
pub(super) proof fn lemma_assigned(e: Event, to: Seq<(Text, Value)>, name: Text, v: Value)
    requires
        forall|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name ==> to[k].1 == v,
    ensures
        assign_all(e, to)(name) == if there(v) && exists|k: int|
            0 <= k < to.len() && (#[trigger] to[k]).0 == name {
            v
        } else {
            e(name)
        },
    decreases to.len(),
{
    if to.len() > 0 {
        let rest = to.drop_last();
        assert forall|k: int|
            0 <= k < rest.len() && (#[trigger] rest[k]).0 == name implies rest[k].1 == v by {
            assert(rest[k] == to[k]);
        }
        lemma_assigned(e, rest, name, v);
        if exists|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).0 == name {
            let k = choose|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).0 == name;
            assert(to[k] == rest[k]);
        }
        if exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name {
            let k = choose|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name;
            if k < rest.len() {
                assert(rest[k] == to[k]);
            }
        }
    }
}

/// `parseJson()` without a prefix allows, of an event whose field reads as an object,
/// one event that has in every plain name what the member of that name writes.
pub proof fn lemma_json_top(
    g: Ground,
    x: Event,
    field: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    members: Seq<(Text, Json)>,
    written: spec_fn((Text, Json)) -> Value,
)
    requires
        there(x(field)),
        read_json(text_of(x(field))) == Some(Json::Object(members)),
        parses(Json::Object(members)),
        members.len() > 0,
        forall|i: int| 0 <= i < members.len() ==> (#[trigger] members[i]).0.len() > 0,
        forall|m: int|
            #![trigger member_leaves(members, Seq::empty())[m]]
            0 <= m < member_leaves(members, Seq::empty()).len() ==> json_written(
                member_leaves(members, Seq::empty())[m].1,
                written(member_leaves(members, Seq::empty())[m]),
                g.env,
                said_number(
                    g.env,
                    x(field),
                    Seq::empty(),
                    Seq::<char>::empty() + member_leaves(members, Seq::empty())[m].0,
                ),
            ),
    ensures
        exists|y: Event|
            {
                &&& #[trigger] json_gives(field, Seq::empty(), nulls, exclude_empty, replaces)(
                    g,
                    x,
                    Some(y),
                )
                &&& forall|name: Text| #[trigger]
                    plain_name(name) ==> y(name) == top_field(
                        x,
                        members,
                        name,
                        nulls,
                        exclude_empty,
                        written,
                    )
            },
{
    reveal(parses);
    let j = Json::Object(members);
    let leaves = json_leaves(j, Seq::empty());
    let values = Seq::new(leaves.len(), |m: int| written(leaves[m]));
    let prefix = Seq::<char>::empty();
    let y = json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces);
    let to = Seq::new(
        leaves.len(),
        |m: int|
            (
                prefix + leaves[m].0,
                json_put(
                    x,
                    prefix + leaves[m].0,
                    leaves[m].1,
                    values[m],
                    nulls,
                    exclude_empty,
                    replaces,
                ),
            ),
    );
    assert(y == assign_all(x, to));
    lemma_made_open(x, Json::Object(members), values, prefix, nulls, exclude_empty, replaces);
    assert(leaves == member_leaves(members, Seq::empty()));
    assert forall|m: int| 0 <= m < leaves.len() implies json_written(
        (#[trigger] leaves[m]).1,
        values[m],
        g.env,
        said_number(g.env, x(field), prefix, prefix + leaves[m].0),
    ) by {}
    assert(leaves_written(
        g.env,
        y,
        x,
        x(field),
        j,
        values,
        prefix,
        nulls,
        exclude_empty,
        replaces,
    ));
    assert(Some(y)->Some_0 == y);
    assert(read_json(text_of(x(field)))->Some_0 == j);
    assert(json_gives(field, prefix, nulls, exclude_empty, replaces)(g, x, Some(y)));
    assert forall|name: Text| #[trigger] plain_name(name) implies y(name) == top_field(
        x,
        members,
        name,
        nulls,
        exclude_empty,
        written,
    ) by {
        lemma_top_name(x, field, nulls, exclude_empty, replaces, members, written, name);
    }
}

/// One plain name of [`lemma_json_top`].
proof fn lemma_top_name(
    x: Event,
    field: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
    members: Seq<(Text, Json)>,
    written: spec_fn((Text, Json)) -> Value,
    name: Text,
)
    requires
        parses(Json::Object(members)),
        members.len() > 0,
        forall|i: int| 0 <= i < members.len() ==> (#[trigger] members[i]).0.len() > 0,
        plain_name(name),
    ensures
        ({
            let leaves = json_leaves(Json::Object(members), Seq::empty());
            let prefix = Seq::<char>::empty();
            let values = Seq::new(leaves.len(), |m: int| written(leaves[m]));
            json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces)(name)
                == top_field(x, members, name, nulls, exclude_empty, written)
        }),
{
    reveal(parses);
    let j = Json::Object(members);
    let leaves = json_leaves(j, Seq::empty());
    let prefix = Seq::<char>::empty();
    let values = Seq::new(leaves.len(), |m: int| written(leaves[m]));
    let to = Seq::new(
        leaves.len(),
        |m: int|
            (
                prefix + leaves[m].0,
                json_put(
                    x,
                    prefix + leaves[m].0,
                    leaves[m].1,
                    values[m],
                    nulls,
                    exclude_empty,
                    replaces,
                ),
            ),
    );
    assert(json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces) == assign_all(
        x,
        to,
    ));
    let there_is = exists|i: int| #[trigger] is_member(members, name, i);
    let at = choose|i: int| #[trigger] is_member(members, name, i);
    let leaf = members[at].1;
    lemma_leaf_named(members, name);
    let v = if there_is && !nests(leaf) {
        top_put(leaf, written((name, leaf)), nulls, exclude_empty)
    } else {
        Value::Missing
    };
    assert forall|m: int| 0 <= m < to.len() && (#[trigger] to[m]).0 == name implies to[m].1
        == v by {
        assert(prefix + leaves[m].0 =~= leaves[m].0);
    }
    lemma_assigned(x, to, name, v);
    if there_is && !nests(leaf) {
        let m = choose|m: int| 0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == name;
        assert(prefix + leaves[m].0 =~= name);
        assert(to[m].0 == name);
    } else {
        assert(!exists|m: int| 0 <= m < to.len() && (#[trigger] to[m]).0 == name) by {
            assert forall|m: int| 0 <= m < to.len() implies (#[trigger] to[m]).0 != name by {
                assert(prefix + leaves[m].0 =~= leaves[m].0);
            }
        }
    }
}

/// Of the leaves of an object, one has a name without `.` or `[` only where a member of
/// that name has no parts, and it is that member's.
pub(super) proof fn lemma_leaf_named(members: Seq<(Text, Json)>, name: Text)
    requires
        parses(Json::Object(members)),
        members.len() > 0,
        forall|i: int| 0 <= i < members.len() ==> (#[trigger] members[i]).0.len() > 0,
        !marked(name),
    ensures
        ({
            let leaves = json_leaves(Json::Object(members), Seq::empty());
            let there_is = exists|i: int| #[trigger] is_member(members, name, i);
            let leaf = members[choose|i: int| #[trigger] is_member(members, name, i)].1;
            &&& forall|m: int|
                0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == name ==> there_is && !nests(
                    leaf,
                ) && leaves[m].1 == leaf
            &&& there_is && !nests(leaf) ==> exists|m: int|
                0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == name
        }),
{
    reveal(parses);
    let leaves = json_leaves(Json::Object(members), Seq::empty());
    let parts = member_runs(members, Seq::empty());
    assert(leaves == parts.flatten());
    let there_is = exists|i: int| #[trigger] is_member(members, name, i);
    let at = choose|i: int| #[trigger] is_member(members, name, i);
    let leaf = members[at].1;
    // A leaf of this name is the member's own.
    let says = |one: (Text, Json)| one.0 == name ==> there_is && !nests(leaf) && one.1 == leaf;
    assert forall|i: int, m: int| 0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
        #[trigger] parts[i][m],
    ) by {
        let (key, value) = members[i];
        assert(member_path(Seq::empty(), key) == key);
        lemma_of_member(key, value);
        assert(parts[i] == json_leaves(value, key));
        if parts[i][m].0 == name {
            assert(!nests(value));
            assert(parts[i][m] == (key, value));
            assert(is_member(members, name, i));
            assert(is_member(members, name, at));
            if i < at {
                assert(members[i].0 != members[at].0);
            } else if at < i {
                assert(members[at].0 != members[i].0);
            }
        }
    }
    lemma_flat_all(parts, says);
    assert forall|m: int| 0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == name implies there_is
        && !nests(leaf) && leaves[m].1 == leaf by {
        assert(says(parts.flatten()[m]));
    }
    if there_is && !nests(leaf) {
        assert(member_path(Seq::empty(), name) == name);
        lemma_of_member(name, leaf);
        assert(parts[at][0] == (name, leaf));
        lemma_flat_has(parts, at, 0);
        let m = choose|m: int|
            0 <= m < parts.flatten().len() && #[trigger] parts.flatten()[m] == parts[at][0];
        assert(leaves[m].0 == name);
    }
}

/// What `get` reads of a parsed object under a name is the member of that name.
pub proof fn lemma_get_member(members: Seq<(Text, Json)>, name: Text, i: int)
    requires
        parses(Json::Object(members)),
        is_member(members, name, i),
    ensures
        get(value_of(Json::Object(members)), Value::Str(name)) == value_of(members[i].1),
{
    reveal(parses);
    let all = entries(members);
    assert forall|k: int| 0 <= k < all.len() && k != i implies (#[trigger] all[k]).0 != name by {
        if k < i {
            assert(members[k].0 != members[i].0);
        } else {
            assert(members[i].0 != members[k].0);
        }
    }
    lemma_last_place(all, name, i);
    lemma_over(Seq::empty(), all, name);
}

proof fn lemma_last_place(r: Seq<(Text, Value)>, name: Text, i: int)
    requires
        0 <= i < r.len(),
        r[i].0 == name,
        forall|k: int| 0 <= k < r.len() && k != i ==> (#[trigger] r[k]).0 != name,
    ensures
        place(r, name) == i,
    decreases r.len(),
{
    if i < r.len() - 1 {
        let rest = r.drop_last();
        assert forall|k: int| 0 <= k < rest.len() && k != i implies (#[trigger] rest[k]).0
            != name by {
            assert(rest[k] == r[k]);
        }
        lemma_last_place(rest, name, i);
    }
}

} // verus!
