//! `parseJson()` of nested objects: where no key of the object, at any depth, is empty or
//! has a `.` or a `[`, the leaf that the meaning names `a.b`
//! ([`super::super::stages::parsed::json_leaves`]) is what stands at the key `b` of the
//! key `a`, which a chain of `get`s reads of the parsed object; and every such value
//! without parts is a leaf of that name.
//!
//! This is the meaning's side only. The lowering of `parseJson()` is not proved.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, parses, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    element_path, element_runs, json_leaves, member_leaves, member_path, member_runs,
};
#[cfg(verus_keep_ghost)]
use super::json_top::{is_member, lemma_get_member, marked, nests};

verus! {

/// A key that a dotted name can be cut back into.
pub open spec fn plain_key(key: Text) -> bool {
    key.len() > 0 && !marked(key)
}

/// Whether every key of a value, at any depth outside arrays, is such a key.
pub open spec fn plain_keys(j: Json) -> bool
    decreases j,
{
    match j {
        Json::Object(members) => forall|i: int|
            0 <= i < members.len() ==> plain_key((#[trigger] members[i]).0) && plain_keys(
                members[i].1,
            ),
        _ => true,
    }
}

/// Whether every key of a path is such a key.
pub open spec fn plain_path(path: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < path.len() ==> plain_key(#[trigger] path[i])
}

/// The name of the field at a path under a name.
pub open spec fn joined(at: Text, path: Seq<Text>) -> Text
    decreases path.len(),
{
    if path.len() == 0 {
        at
    } else {
        joined(member_path(at, path[0]), path.drop_first())
    }
}

/// What stands at a path of keys.
pub open spec fn walk(j: Json, path: Seq<Text>) -> Option<Json>
    decreases path.len(),
{
    if path.len() == 0 {
        Some(j)
    } else {
        match j {
            Json::Object(members) => if exists|i: int| #[trigger] is_member(members, path[0], i) {
                walk(
                    members[choose|i: int| #[trigger] is_member(members, path[0], i)].1,
                    path.drop_first(),
                )
            } else {
                None
            },
            _ => None,
        }
    }
}

/// What a chain of `get`s reads.
pub open spec fn read_path(v: Value, path: Seq<Text>) -> Value
    decreases path.len(),
{
    if path.len() == 0 {
        v
    } else {
        read_path(get(v, Value::Str(path[0])), path.drop_first())
    }
}

/// Nothing, or what begins with a mark.
spec fn opens(tail: Text) -> bool {
    tail.len() == 0 || tail[0] == '.' || tail[0] == '['
}

/// Two keys, each with what may follow one, are cut apart in one way.
proof fn lemma_cut(a: Text, s: Text, b: Text, t: Text)
    requires
        !marked(a),
        !marked(b),
        opens(s),
        opens(t),
        a + s == b + t,
    ensures
        a == b,
        s == t,
{
    if a.len() < b.len() {
        assert((a + s).len() == (b + t).len());
        assert((a + s)[a.len() as int] == s[0]);
        assert((b + t)[a.len() as int] == b[a.len() as int]);
    }
    if b.len() < a.len() {
        assert((a + s).len() == (b + t).len());
        assert((b + t)[b.len() as int] == t[0]);
        assert((a + s)[b.len() as int] == a[b.len() as int]);
    }
    assert(a =~= (a + s).take(a.len() as int));
    assert(b =~= (b + t).take(b.len() as int));
    assert(s =~= (a + s).skip(a.len() as int));
    assert(t =~= (b + t).skip(b.len() as int));
}

/// A joined name is the name it starts from and then, if any, a `.` and more.
proof fn lemma_joined(at: Text, path: Seq<Text>) -> (tail: Text)
    requires
        at.len() > 0,
    ensures
        joined(at, path) == at + tail,
        path.len() == 0 ==> tail.len() == 0,
        path.len() > 0 ==> tail.len() > 0 && tail[0] == '.',
    decreases path.len(),
{
    if path.len() == 0 {
        assert(at + Seq::<char>::empty() =~= at);
        Seq::empty()
    } else {
        let under = member_path(at, path[0]);
        let more = lemma_joined(under, path.drop_first());
        let tail = seq!['.'] + path[0] + more;
        assert(under + more =~= at + tail);
        tail
    }
}

/// What the meaning's leaf under a name says of the value there.
spec fn sits(leaf: (Text, Json), j: Json, at: Text) -> bool {
    &&& at.len() <= leaf.0.len()
    &&& leaf.0 == at + leaf.0.skip(at.len() as int)
    &&& opens(leaf.0.skip(at.len() as int))
    &&& leaf.0 == at ==> !nests(j) && leaf.1 == j
    &&& forall|path: Seq<Text>|
        plain_path(path) && leaf.0 == #[trigger] joined(at, path) ==> walk(j, path) == Some(leaf.1)
            && !nests(leaf.1)
}

/// Each of a flattened run is in one of its runs.
proof fn lemma_flat_all<A>(parts: Seq<Seq<A>>, says: spec_fn(A) -> bool)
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

/// Every leaf under a name sits there.
proof fn lemma_sits(j: Json, at: Text)
    requires
        at.len() > 0,
        parses(j),
        plain_keys(j),
    ensures
        forall|m: int|
            0 <= m < json_leaves(j, at).len() ==> sits(#[trigger] json_leaves(j, at)[m], j, at),
    decreases j,
{
    reveal(parses);
    let says = |leaf: (Text, Json)| sits(leaf, j, at);
    if !nests(j) {
        assert(json_leaves(j, at) == seq![(at, j)]);
        assert(at.skip(at.len() as int) =~= Seq::empty());
        assert(at + Seq::<char>::empty() =~= at);
        assert forall|path: Seq<Text>|
            plain_path(path) && at == #[trigger] joined(at, path) implies walk(j, path) == Some(
            j,
        ) by {
            let tail = lemma_joined(at, path);
            assert((at + tail).len() == at.len() + tail.len());
        }
        return;
    }
    match j {
        Json::List(items) => {
            let parts = element_runs(items, at);
            assert(json_leaves(j, at) =~= parts.flatten());
            assert forall|i: int, m: int|
                0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                #[trigger] parts[i][m],
            ) by {
                let under = element_path(at, i as nat);
                assert(parts[i] == json_leaves(items[i], under));
                assert(parses(items[i]));
                assert(under[at.len() as int] == '[');
                // Arrays may hold any keys: a leaf under one has a `[` after `at`.
                lemma_element(items[i], under);
                let leaf = parts[i][m];
                assert(leaf.0.skip(at.len() as int)[0] == under[at.len() as int]) by {
                    assert(leaf.0[at.len() as int] == leaf.0.take(
                        under.len() as int,
                    )[at.len() as int]);
                }
                assert(under =~= at + under.skip(at.len() as int));
                assert(leaf.0 =~= at + leaf.0.skip(at.len() as int)) by {
                    assert(leaf.0.take(at.len() as int) =~= leaf.0.take(under.len() as int).take(
                        at.len() as int,
                    ));
                    assert(under.take(at.len() as int) =~= at);
                }
                assert forall|path: Seq<Text>|
                    plain_path(path) && leaf.0 == #[trigger] joined(at, path) implies false by {
                    if path.len() > 0 {
                        lemma_after_name(at, path);
                    } else {
                        assert(leaf.0.len() > at.len());
                    }
                }
            }
            lemma_flat_all(parts, says);
        },
        Json::Object(members) => {
            let parts = member_runs(members, at);
            assert(json_leaves(j, at) == member_leaves(members, at));
            assert(member_leaves(members, at) == parts.flatten());
            assert forall|i: int, m: int|
                0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                #[trigger] parts[i][m],
            ) by {
                let key = members[i].0;
                let under = member_path(at, key);
                assert(parts[i] == json_leaves(members[i].1, under));
                assert(plain_key(key) && plain_keys(members[i].1));
                assert(parses(members[i].1));
                lemma_sits(members[i].1, under);
                let leaf = parts[i][m];
                assert(sits(leaf, members[i].1, under));
                let more = leaf.0.skip(under.len() as int);
                let tail = seq!['.'] + key + more;
                assert(leaf.0 =~= at + tail);
                assert(leaf.0.skip(at.len() as int) =~= tail);
                assert forall|path: Seq<Text>|
                    plain_path(path) && leaf.0 == #[trigger] joined(at, path) implies walk(j, path)
                    == Some(leaf.1) && !nests(leaf.1) by {
                    if path.len() == 0 {
                        assert((at + tail).len() > at.len());
                        assert(joined(at, path) == at);
                        assert(false);
                    } else {
                        let rest = path.drop_first();
                        let next = member_path(at, path[0]);
                        let then = lemma_joined(next, rest);
                        assert(plain_key(path[0]));
                        assert(next + then =~= at + (seq!['.'] + (path[0] + then)));
                        assert(tail =~= seq!['.'] + (key + more));
                        assert(key + more =~= (at + tail).skip(at.len() + 1int));
                        assert(path[0] + then =~= (next + then).skip(at.len() + 1int));
                        lemma_cut(key, more, path[0], then);
                        assert(leaf.0 == joined(under, rest));
                        assert(plain_path(rest)) by {
                            assert forall|k: int| 0 <= k < rest.len() implies plain_key(
                                #[trigger] rest[k],
                            ) by {
                                assert(rest[k] == path[k + 1]);
                            }
                        }
                        lemma_chosen(members, path[0], i);
                        assert(walk(members[i].1, rest) == Some(leaf.1) && !nests(leaf.1));
                        assert(is_member(members, path[0], i));
                        assert((choose|c: int| #[trigger] is_member(members, path[0], c)) == i);
                        assert(walk(j, path) == walk(members[i].1, rest));
                    }
                }
            }
            lemma_flat_all(parts, says);
        },
        _ => {},
    }
}

/// Every leaf under a name starts with it.
proof fn lemma_element(j: Json, at: Text)
    ensures
        forall|m: int|
            0 <= m < json_leaves(j, at).len() ==> starts(#[trigger] json_leaves(j, at)[m].0, at),
    decreases j,
{
    let says = |leaf: (Text, Json)| starts(leaf.0, at);
    if !nests(j) {
        assert(json_leaves(j, at) == seq![(at, j)]);
        assert(at.take(at.len() as int) =~= at);
        return;
    }
    match j {
        Json::List(items) => {
            let parts = element_runs(items, at);
            assert(json_leaves(j, at) =~= parts.flatten());
            assert forall|i: int, m: int|
                0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                #[trigger] parts[i][m],
            ) by {
                let under = element_path(at, i as nat);
                assert(parts[i] == json_leaves(items[i], under));
                lemma_element(items[i], under);
                assert(under.take(at.len() as int) =~= at);
                lemma_starts(parts[i][m].0, under, at);
            }
            lemma_flat_all(parts, says);
        },
        Json::Object(members) => {
            let parts = member_runs(members, at);
            assert(json_leaves(j, at) == member_leaves(members, at));
            assert(member_leaves(members, at) == parts.flatten());
            assert forall|i: int, m: int|
                0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                #[trigger] parts[i][m],
            ) by {
                let under = member_path(at, members[i].0);
                assert(parts[i] == json_leaves(members[i].1, under));
                lemma_element(members[i].1, under);
                if at.len() > 0 {
                    assert(under.take(at.len() as int) =~= at);
                    lemma_starts(parts[i][m].0, under, at);
                } else {
                    assert(parts[i][m].0.take(0) =~= at);
                }
            }
            lemma_flat_all(parts, says);
        },
        _ => {},
    }
}

spec fn starts(name: Text, at: Text) -> bool {
    at.len() <= name.len() && name.take(at.len() as int) == at
}

proof fn lemma_starts(name: Text, under: Text, at: Text)
    requires
        starts(name, under),
        starts(under, at),
    ensures
        starts(name, at),
{
    assert(name.take(at.len() as int) =~= name.take(under.len() as int).take(at.len() as int));
}

/// A longer joined name has a `.` right after the name it starts from.
proof fn lemma_after_name(at: Text, path: Seq<Text>)
    requires
        at.len() > 0,
        path.len() > 0,
    ensures
        joined(at, path).len() > at.len(),
        joined(at, path)[at.len() as int] == '.',
{
    let tail = lemma_joined(at, path);
    assert((at + tail)[at.len() as int] == tail[0]);
}

/// The member that a name chooses is the one that has it.
pub(super) proof fn lemma_chosen(members: Seq<(Text, Json)>, name: Text, i: int)
    requires
        parses(Json::Object(members)),
        is_member(members, name, i),
    ensures
        (choose|k: int| #[trigger] is_member(members, name, k)) == i,
{
    reveal(parses);
    let k = choose|k: int| #[trigger] is_member(members, name, k);
    assert(is_member(members, name, k));
    let all = Json::Object(members)->Object_0;
    assert(parses(Json::Object(members)));
    assert(all == members);
    if k < i {
        assert(all[k].0 != all[i].0);
    }
    if i < k {
        assert(all[i].0 != all[k].0);
    }
}

/// The leaf that the meaning names by a path is what stands at the path, and what a
/// chain of `get`s reads there.
pub proof fn lemma_path_of_leaf(members: Seq<(Text, Json)>, path: Seq<Text>, m: int)
    requires
        parses(Json::Object(members)),
        plain_keys(Json::Object(members)),
        path.len() > 0,
        plain_path(path),
        0 <= m < member_leaves(members, Seq::empty()).len(),
        member_leaves(members, Seq::empty())[m].0 == joined(Seq::empty(), path),
    ensures
        walk(Json::Object(members), path) == Some(member_leaves(members, Seq::empty())[m].1),
        !nests(member_leaves(members, Seq::empty())[m].1),
        read_path(value_of(Json::Object(members)), path) == value_of(
            member_leaves(members, Seq::empty())[m].1,
        ),
{
    reveal(parses);
    let j = Json::Object(members);
    let parts = member_runs(members, Seq::empty());
    let name = joined(Seq::empty(), path);
    let rest = path.drop_first();
    assert(plain_key(path[0]));
    assert(member_path(Seq::empty(), path[0]) == path[0]);
    let then = lemma_joined(path[0], rest);
    assert(plain_path(rest)) by {
        assert forall|k: int| 0 <= k < rest.len() implies plain_key(#[trigger] rest[k]) by {
            assert(rest[k] == path[k + 1]);
        }
    }
    assert(name == joined(path[0], rest));
    assert(name == path[0] + then);
    let says = |leaf: (Text, Json)|
        leaf.0 == name ==> walk(j, path) == Some(leaf.1) && !nests(leaf.1);
    assert forall|i: int, k: int| 0 <= i < parts.len() && 0 <= k < parts[i].len() implies says(
        #[trigger] parts[i][k],
    ) by {
        let key = members[i].0;
        assert(plain_key(key) && plain_keys(members[i].1));
        assert(parses(members[i].1));
        assert(member_path(Seq::empty(), key) == key);
        assert(parts[i] == json_leaves(members[i].1, key));
        lemma_sits(members[i].1, key);
        let leaf = parts[i][k];
        assert(sits(leaf, members[i].1, key));
        if leaf.0 == name {
            let more = leaf.0.skip(key.len() as int);
            assert(leaf.0 == key + more && opens(more));
            lemma_cut(key, more, path[0], then);
            assert(leaf.0 == joined(key, rest));
            assert(walk(members[i].1, rest) == Some(leaf.1) && !nests(leaf.1));
            assert(is_member(members, path[0], i));
            lemma_chosen(members, path[0], i);
        }
    }
    lemma_flat_all(parts, says);
    assert(says(parts.flatten()[m]));
    lemma_read(j, path);
}

/// A chain of `get`s reads what stands at a path.
pub proof fn lemma_read(j: Json, path: Seq<Text>)
    requires
        parses(j),
        walk(j, path) is Some,
    ensures
        read_path(value_of(j), path) == value_of(walk(j, path)->0),
    decreases path.len(),
{
    if path.len() > 0 {
        reveal(parses);
        let members = j->Object_0;
        let i = choose|i: int| #[trigger] is_member(members, path[0], i);
        lemma_get_member(members, path[0], i);
        assert(parses(members[i].1));
        lemma_read(members[i].1, path.drop_first());
    }
}

/// Each of each run is in the flattened run.
proof fn lemma_flat_has<A>(parts: Seq<Seq<A>>, i: int, k: int)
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

/// A value without parts that stands at a path is a leaf of the path's name.
pub proof fn lemma_leaf_of_path(j: Json, at: Text, path: Seq<Text>)
    requires
        plain_path(path),
        walk(j, path) is Some,
        !nests(walk(j, path)->0),
    ensures
        exists|m: int|
            0 <= m < json_leaves(j, at).len() && #[trigger] json_leaves(j, at)[m] == (
                joined(at, path),
                walk(j, path)->0,
            ),
    decreases path.len(),
{
    if path.len() == 0 {
        assert(json_leaves(j, at) == seq![(at, j)]);
        assert(json_leaves(j, at)[0] == (at, j));
    } else {
        let members = j->Object_0;
        let i = choose|i: int| #[trigger] is_member(members, path[0], i);
        let under = member_path(at, path[0]);
        let rest = path.drop_first();
        assert(plain_path(rest)) by {
            assert forall|k: int| 0 <= k < rest.len() implies plain_key(#[trigger] rest[k]) by {
                assert(rest[k] == path[k + 1]);
            }
        }
        lemma_leaf_of_path(members[i].1, under, rest);
        let k = choose|k: int|
            0 <= k < json_leaves(members[i].1, under).len() && #[trigger] json_leaves(
                members[i].1,
                under,
            )[k] == (joined(under, rest), walk(members[i].1, rest)->0);
        let parts = member_runs(members, at);
        assert(json_leaves(j, at) == member_leaves(members, at));
        assert(member_leaves(members, at) == parts.flatten());
        assert(parts[i] == json_leaves(members[i].1, under));
        lemma_flat_has(parts, i, k);
        let m = choose|m: int|
            0 <= m < parts.flatten().len() && #[trigger] parts.flatten()[m] == parts[i][k];
        assert(json_leaves(j, at)[m] == (joined(at, path), walk(j, path)->0));
    }
}

} // verus!
