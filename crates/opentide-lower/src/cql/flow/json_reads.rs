//! The ways to read a name with `.` in it: every cut of the name into keys. The meaning's
//! leaf of that name stands at one of them, and a value that stands at any of them is a
//! leaf of that name.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, parses, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::child;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    element_path, element_runs, json_leaves, member_path, member_runs,
};
#[cfg(verus_keep_ghost)]
use super::json_path::{joined, walk};
#[cfg(verus_keep_ghost)]
use super::json_terms::bracketed;
#[cfg(verus_keep_ghost)]
use super::json_top::{is_member, lemma_flat_all, lemma_get_member, nests};

verus! {

// ---- Cuts of a name
/// Some keys with a `.` between each two.
pub open spec fn dot_joined(keys: Seq<Text>) -> Text
    decreases keys.len(),
{
    if keys.len() == 0 {
        Seq::empty()
    } else if keys.len() == 1 {
        keys[0]
    } else {
        keys[0] + seq!['.'] + dot_joined(keys.drop_first())
    }
}

/// Whether no part has a `.`.
pub open spec fn no_dots(parts: Seq<Text>) -> bool {
    forall|i: int, k: int|
        0 <= i < parts.len() && 0 <= k < parts[i].len() ==> (#[trigger] parts[i][k]) != '.'
}

/// The ways to join some parts into keys: at each joint the two are one key, or two. In
/// the order in which the lowering lists them, with the first joint changing fastest.
pub open spec fn cuts(parts: Seq<Text>) -> Seq<Seq<Text>>
    decreases parts.len(),
{
    if parts.len() <= 1 {
        seq![parts]
    } else {
        let rest = cuts(parts.drop_first());
        Seq::new(
            2 * rest.len(),
            |i: int|
                if i % 2 == 0 {
                    seq![parts[0]] + rest[i / 2]
                } else {
                    rest[i / 2].update(0, parts[0] + seq!['.'] + rest[i / 2][0])
                },
        )
    }
}

/// One more key behind some, with a `.` before it.
pub proof fn lemma_joined_push(keys: Seq<Text>, key: Text)
    requires
        keys.len() > 0,
    ensures
        dot_joined(keys.push(key)) == dot_joined(keys) + seq!['.'] + key,
    decreases keys.len(),
{
    let all = keys.push(key);
    assert(all.drop_first() =~= keys.drop_first().push(key));
    if keys.len() == 1 {
        assert(keys.drop_first().push(key) =~= seq![key]);
        assert(dot_joined(seq![key]) == key);
    } else {
        lemma_joined_push(keys.drop_first(), key);
        assert(dot_joined(all) =~= dot_joined(keys) + seq!['.'] + key);
    }
}

proof fn lemma_joined_front(a: Text, keys: Seq<Text>)
    requires
        keys.len() > 0,
    ensures
        dot_joined(seq![a] + keys) == a + seq!['.'] + dot_joined(keys),
        dot_joined(keys.update(0, a + seq!['.'] + keys[0])) == a + seq!['.'] + dot_joined(keys),
{
    assert((seq![a] + keys).drop_first() =~= keys);
    let u = keys.update(0, a + seq!['.'] + keys[0]);
    if keys.len() > 1 {
        assert(u.drop_first() =~= keys.drop_first());
        assert(dot_joined(u) =~= a + seq!['.'] + dot_joined(keys));
    }
}

/// Every cut joins back to the name.
pub proof fn lemma_cuts_join(parts: Seq<Text>)
    requires
        parts.len() > 0,
    ensures
        cuts(parts).len() > 0,
        forall|i: int|
            0 <= i < cuts(parts).len() ==> (#[trigger] cuts(parts)[i]).len() > 0 && dot_joined(
                cuts(parts)[i],
            ) == dot_joined(parts),
    decreases parts.len(),
{
    if parts.len() > 1 {
        let tail = parts.drop_first();
        lemma_cuts_join(tail);
        let rest = cuts(tail);
        assert forall|i: int| 0 <= i < cuts(parts).len() implies (#[trigger] cuts(parts)[i]).len()
            > 0 && dot_joined(cuts(parts)[i]) == dot_joined(parts) by {
            let r = rest[i / 2];
            assert(r.len() > 0 && dot_joined(r) == dot_joined(tail));
            lemma_joined_front(parts[0], r);
        }
    }
}

/// Where the first `.` of `a.s` is, for an `a` without one.
proof fn lemma_first_dot(a: Text, s: Text, b: Text, t: Text)
    requires
        forall|k: int| 0 <= k < a.len() ==> a[k] != '.',
        forall|k: int| 0 <= k < b.len() ==> b[k] != '.',
        a + seq!['.'] + s == b + seq!['.'] + t,
    ensures
        a == b,
        s == t,
{
    let (x, y) = (a + seq!['.'] + s, b + seq!['.'] + t);
    if a.len() < b.len() {
        assert(x[a.len() as int] == '.');
        assert(y[a.len() as int] == b[a.len() as int]);
    }
    if b.len() < a.len() {
        assert(y[b.len() as int] == '.');
        assert(x[b.len() as int] == a[b.len() as int]);
    }
    assert(a =~= x.take(a.len() as int));
    assert(b =~= y.take(b.len() as int));
    assert(s =~= x.skip(a.len() + 1int));
    assert(t =~= y.skip(b.len() + 1int));
}

/// Every way to write the name as keys is one of the cuts.
pub proof fn lemma_cut_listed(parts: Seq<Text>, keys: Seq<Text>)
    requires
        parts.len() > 0,
        no_dots(parts),
        keys.len() > 0,
        dot_joined(keys) == dot_joined(parts),
    ensures
        exists|i: int| 0 <= i < cuts(parts).len() && #[trigger] cuts(parts)[i] == keys,
    decreases parts.len(), dot_joined(parts).len(),
{
    let p0 = parts[0];
    assert forall|k: int| 0 <= k < p0.len() implies p0[k] != '.' by {
        assert(parts[0][k] != '.');
    }
    let first = keys[0];
    let dotted = exists|k: int| 0 <= k < first.len() && first[k] == '.';
    if parts.len() == 1 {
        assert forall|k: int| 0 <= k < p0.len() implies dot_joined(keys)[k] != '.' by {}
        if keys.len() > 1 {
            assert(dot_joined(keys)[first.len() as int] == '.');
        }
        assert(keys =~= parts);
        assert(cuts(parts)[0] == parts);
    } else {
        let tail = parts.drop_first();
        let s = dot_joined(tail);
        assert(dot_joined(parts) == p0 + seq!['.'] + s);
        assert(no_dots(tail)) by {
            assert forall|i: int, k: int| 0 <= i < tail.len() && 0 <= k < tail[i].len() implies (
            #[trigger] tail[i][k]) != '.' by {
                assert(parts[i + 1][k] != '.');
            }
        }
        let rest = cuts(tail);
        if !dotted {
            // The first key is the first part, and the others cut the rest.
            if keys.len() == 1 {
                assert(dot_joined(parts)[p0.len() as int] == '.');
                assert(false);
            }
            let others = keys.drop_first();
            lemma_first_dot(p0, s, first, dot_joined(others));
            lemma_cut_listed(tail, others);
            let j = choose|j: int| 0 <= j < rest.len() && #[trigger] rest[j] == others;
            assert(keys =~= seq![p0] + rest[j]);
            assert((2 * j) % 2 == 0 && (2 * j) / 2 == j) by (nonlinear_arith);
            assert(cuts(parts)[2 * j] == keys);
        } else {
            let k = lemma_dot_place(first);
            let (a, b) = (first.take(k), first.skip(k + 1));
            assert(first =~= a + seq!['.'] + b);
            let others = keys.update(0, b);
            lemma_joined_front(a, others);
            assert(others.update(0, a + seq!['.'] + others[0]) =~= keys);
            lemma_first_dot(p0, s, a, dot_joined(others));
            lemma_cut_listed(tail, others);
            let j = choose|j: int| 0 <= j < rest.len() && #[trigger] rest[j] == others;
            assert(keys =~= rest[j].update(0, p0 + seq!['.'] + rest[j][0]));
            assert((2 * j + 1) % 2 == 1 && (2 * j + 1) / 2 == j) by (nonlinear_arith);
            assert(cuts(parts)[2 * j + 1] == keys);
        }
    }
}

/// The place of the first `.` of a text that has one.
proof fn lemma_dot_place(s: Text) -> (at: int)
    requires
        exists|k: int| 0 <= k < s.len() && s[k] == '.',
    ensures
        0 <= at < s.len(),
        s[at] == '.',
        forall|k: int| 0 <= k < at ==> s[k] != '.',
    decreases s.len(),
{
    if s[0] == '.' {
        0
    } else {
        let rest = s.drop_first();
        let k = choose|k: int| 0 <= k < s.len() && s[k] == '.';
        assert(rest[k - 1] == '.');
        let at = lemma_dot_place(rest);
        assert forall|j: int| 0 <= j < at + 1 implies s[j] != '.' by {
            if j > 0 {
                assert(s[j] == rest[j - 1]);
            }
        }
        assert(s[at + 1] == rest[at]);
        at + 1
    }
}

// ---- What is read along a path
/// What a chain of `get`s reads.
pub open spec fn got(v: Value, keys: Seq<Text>) -> Value
    decreases keys.len(),
{
    if keys.len() == 0 {
        v
    } else {
        child(got(v, keys.drop_last()), keys.last())
    }
}

/// Whether the chain goes through an array, or ends at one: its elements have names of
/// their own.
pub open spec fn off_the_way(v: Value, keys: Seq<Text>) -> bool {
    exists|i: int| 0 < i <= keys.len() && bracketed(#[trigger] got(v, keys.take(i)))
}

proof fn lemma_got_front(v: Value, keys: Seq<Text>)
    requires
        keys.len() > 0,
    ensures
        got(v, keys) == got(child(v, keys[0]), keys.drop_first()),
    decreases keys.len(),
{
    let rest = keys.drop_first();
    if keys.len() == 1 {
        assert(keys.drop_last() =~= Seq::empty());
        assert(rest =~= Seq::empty());
        assert(got(v, keys.drop_last()) == v);
    } else {
        lemma_got_front(v, keys.drop_last());
        assert(keys.drop_last().drop_first() =~= rest.drop_last());
        assert(keys.drop_last()[0] == keys[0]);
    }
}

// ---- The leaves and the paths
/// A leaf without `[` under a name stands at a path of keys, and its name is theirs.
pub proof fn lemma_path_under(j: Json, at: Text, m: int)
    requires
        at.len() > 0,
        parses(j),
        0 <= m < json_leaves(j, at).len(),
        forall|k: int|
            0 <= k < json_leaves(j, at)[m].0.len() ==> json_leaves(j, at)[m].0[k] != '[',
    ensures
        exists|path: Seq<Text>|
            walk(j, path) == Some(json_leaves(j, at)[m].1) && json_leaves(j, at)[m].0
                == #[trigger] joined(at, path),
    decreases j,
{
    reveal(parses);
    let leaf = json_leaves(j, at)[m];
    if !nests(j) {
        assert(json_leaves(j, at) == seq![(at, j)]);
        let path = Seq::<Text>::empty();
        assert(walk(j, path) == Some(j));
        assert(joined(at, path) == at);
    } else {
        match j {
            Json::List(items) => {
                let parts = element_runs(items, at);
                assert(json_leaves(j, at) =~= parts.flatten());
                let says = |one: (Text, Json)| has_element(one.0);
                assert forall|i: int, k: int|
                    0 <= i < parts.len() && 0 <= k < parts[i].len() implies says(
                    #[trigger] parts[i][k],
                ) by {
                    let under = element_path(at, i as nat);
                    assert(parts[i] == json_leaves(items[i], under));
                    assert(under[at.len() as int] == '[');
                    lemma_starts_with(items[i], under);
                    let one = parts[i][k];
                    assert(one.0.take(under.len() as int)[at.len() as int] == '[');
                    assert(one.0[at.len() as int] == '[');
                }
                lemma_flat_all(parts, says);
                assert(says(parts.flatten()[m]));
                assert(false);
            },
            Json::Object(members) => {
                let (i, k) = lemma_member_of_leaf(members, at, m);
                let key = members[i].0;
                let under = member_path(at, key);
                assert(parses(members[i].1));
                lemma_path_under(members[i].1, under, k);
                let more = choose|path: Seq<Text>|
                    walk(members[i].1, path) == Some(leaf.1) && leaf.0 == #[trigger] joined(
                        under,
                        path,
                    );
                let path = seq![key] + more;
                assert(path.drop_first() =~= more);
                assert(joined(at, path) == joined(under, more));
                super::json_path::lemma_chosen(members, key, i);
                assert(is_member(members, path[0], i));
                assert(walk(j, path) == Some(leaf.1));
            },
            _ => {},
        }
    }
}

spec fn has_element(name: Text) -> bool {
    exists|k: int| 0 <= k < name.len() && #[trigger] name[k] == '['
}

/// Every leaf under a name starts with it.
pub(in crate::cql) proof fn lemma_starts_with(j: Json, at: Text)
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
                lemma_starts_with(items[i], under);
                assert(under.take(at.len() as int) =~= at);
                lemma_starts(parts[i][m].0, under, at);
            }
            lemma_flat_all(parts, says);
        },
        Json::Object(members) => {
            let parts = member_runs(members, at);
            assert(json_leaves(j, at) =~= parts.flatten());
            assert forall|i: int, m: int|
                0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                #[trigger] parts[i][m],
            ) by {
                let under = member_path(at, members[i].0);
                assert(parts[i] == json_leaves(members[i].1, under));
                lemma_starts_with(members[i].1, under);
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

pub(in crate::cql) open spec fn starts(name: Text, at: Text) -> bool {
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

/// Which member's leaves a leaf of an object is among.
pub(in crate::cql) proof fn lemma_member_of_leaf(members: Seq<(Text, Json)>, at: Text, m: int) -> (place: (int, int))
    requires
        0 <= m < member_runs(members, at).flatten().len(),
    ensures
        0 <= place.0 < members.len(),
        0 <= place.1 < json_leaves(members[place.0].1, member_path(at, members[place.0].0)).len(),
        member_runs(members, at).flatten()[m] == json_leaves(
            members[place.0].1,
            member_path(at, members[place.0].0),
        )[place.1],
{
    let parts = member_runs(members, at);
    let (i, k) = lemma_flat_index(parts, m);
    assert(parts[i] == json_leaves(members[i].1, member_path(at, members[i].0)));
    (i, k)
}

proof fn lemma_flat_index<A>(parts: Seq<Seq<A>>, m: int) -> (place: (int, int))
    requires
        0 <= m < parts.flatten().len(),
    ensures
        0 <= place.0 < parts.len(),
        0 <= place.1 < parts[place.0].len(),
        parts.flatten()[m] == parts[place.0][place.1],
    decreases parts.len(),
{
    assert(parts.len() > 0);
    let rest = parts.drop_first();
    assert(parts.flatten() == parts.first() + rest.flatten());
    if m < parts.first().len() {
        (0, m)
    } else {
        let (i, k) = lemma_flat_index(rest, m - parts.first().len());
        assert(rest[i] == parts[i + 1]);
        (i + 1, k)
    }
}

/// A value without parts that stands at a path is a leaf of the path's name.
pub proof fn lemma_leaf_at(j: Json, at: Text, path: Seq<Text>) -> (m: int)
    requires
        walk(j, path) is Some,
        !nests(walk(j, path)->0),
    ensures
        0 <= m < json_leaves(j, at).len(),
        json_leaves(j, at)[m] == (joined(at, path), walk(j, path)->0),
    decreases path.len(),
{
    if path.len() == 0 {
        assert(json_leaves(j, at) == seq![(at, j)]);
        0
    } else {
        let members = j->Object_0;
        let i = choose|i: int| #[trigger] is_member(members, path[0], i);
        let under = member_path(at, path[0]);
        let rest = path.drop_first();
        let k = lemma_leaf_at(members[i].1, under, rest);
        let parts = member_runs(members, at);
        assert(json_leaves(j, at) =~= parts.flatten());
        assert(parts[i] == json_leaves(members[i].1, under));
        super::json_top::lemma_flat_has(parts, i, k);
        let m = choose|m: int|
            0 <= m < parts.flatten().len() && #[trigger] parts.flatten()[m] == parts[i][k];
        m
    }
}

/// What a chain of `get`s reads of an object, where it does not go through an array, is
/// what stands at the path, and nothing where nothing does.
#[verifier::spinoff_prover]
pub proof fn lemma_got_walk(j: Json, path: Seq<Text>)
    requires
        parses(j),
        j is Object || path.len() == 0 || !nests(j),
        !off_the_way(value_of(j), path),
    ensures
        got(value_of(j), path) == match walk(j, path) {
            Some(there) => value_of(there),
            None => Value::Missing,
        },
    decreases path.len(),
{
    reveal(parses);
    let v = value_of(j);
    if path.len() > 0 {
        let rest = path.drop_first();
        lemma_got_front(v, path);
        match j {
            Json::Object(members) => {
                if exists|i: int| #[trigger] is_member(members, path[0], i) {
                    let i = choose|i: int| #[trigger] is_member(members, path[0], i);
                    let then = members[i].1;
                    lemma_step(members, path, i);
                    lemma_got_walk(then, rest);
                } else {
                    lemma_value_of_object(members);
                    lemma_no_member(members, path[0]);
                    assert(child(v, path[0]) is Missing);
                    lemma_got_missing(rest);
                }
            },
            _ => {
                assert(!nests(j) || j is List);
                lemma_child_of_scalar(j, path[0]);
                lemma_got_missing(rest);
            },
        }
    }
}

/// One step of [`lemma_got_walk`]: into the member of the first key.
#[verifier::spinoff_prover]
proof fn lemma_step(members: Seq<(Text, Json)>, path: Seq<Text>, i: int)
    requires
        parses(Json::Object(members)),
        path.len() > 0,
        is_member(members, path[0], i),
        !off_the_way(value_of(Json::Object(members)), path),
    ensures
        parses(members[i].1),
        child(value_of(Json::Object(members)), path[0]) == value_of(members[i].1),
        !off_the_way(value_of(members[i].1), path.drop_first()),
        members[i].1 is Object || path.drop_first().len() == 0 || !nests(members[i].1),
{
    let v = value_of(Json::Object(members));
    let then = members[i].1;
    let rest = path.drop_first();
    assert(parses(then)) by {
        reveal(parses);
        assert(parses(members[i].1));
    }
    lemma_get_member(members, path[0], i);
    lemma_value_of_object(members);
    assert(child(v, path[0]) == value_of(then));
    assert(!off_the_way(value_of(then), rest)) by {
        if off_the_way(value_of(then), rest) {
            let k = choose|k: int|
                0 < k <= rest.len() && bracketed(#[trigger] got(value_of(then), rest.take(k)));
            lemma_got_front(v, path.take(k + 1));
            assert(path.take(k + 1).drop_first() =~= rest.take(k));
            assert(path.take(k + 1)[0] == path[0]);
            assert(bracketed(got(v, path.take(k + 1))));
        }
    }
    if rest.len() > 0 && then is List {
        lemma_list_bracketed(then);
        assert(got(v, path.take(1)) == value_of(then)) by {
            assert(path.take(1).drop_last() =~= Seq::empty());
            assert(path.take(1).last() == path[0]);
            assert(got(v, Seq::empty()) == v);
        }
        assert(bracketed(got(v, path.take(1))));
    }
}

proof fn lemma_got_missing(keys: Seq<Text>)
    ensures
        got(Value::Missing, keys) == Value::Missing,
    decreases keys.len(),
{
    if keys.len() > 0 {
        lemma_got_missing(keys.drop_last());
    }
}

proof fn lemma_list_bracketed(j: Json)
    requires
        j is List,
    ensures
        bracketed(value_of(j)),
{
    reveal_with_fuel(value_of, 1);
    reveal_with_fuel(opentide_semantics::json::shown, 1);
    reveal_with_fuel(opentide_semantics::json::json_text, 1);
}

proof fn lemma_value_of_object(members: Seq<(Text, Json)>)
    ensures
        value_of(Json::Object(members)) == Value::Map(
            opentide_semantics::value::over(
                Seq::empty(),
                opentide_semantics::json::entries(members),
            ),
        ),
{
    reveal_with_fuel(value_of, 1);
}

proof fn lemma_no_member(members: Seq<(Text, Json)>, name: Text)
    requires
        !(exists|i: int| #[trigger] is_member(members, name, i)),
    ensures
        child(value_of(Json::Object(members)), name) is Missing,
{
    let all = opentide_semantics::json::entries(members);
    lemma_value_of_object(members);
    assert(!super::json_plain::has_name(all, name)) by {
        if super::json_plain::has_name(all, name) {
            let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).0 == name;
            assert(is_member(members, name, i));
        }
    }
    opentide_semantics::kept_columns::lemma_over(Seq::empty(), all, name);
    super::json_plain::lemma_no_name(all, name);
    super::json_plain::lemma_get_map(
        opentide_semantics::value::over(Seq::empty(), all),
        name,
    );
}

/// A scalar has no member.
proof fn lemma_child_of_scalar(j: Json, name: Text)
    requires
        !(j is Object),
        !nests(j),
    ensures
        child(value_of(j), name) is Missing,
{
    reveal_with_fuel(value_of, 1);
    if j is List {
        let v = value_of(j);
        assert(opentide_semantics::value::listed(v) =~= Seq::empty());
        let parts = opentide_semantics::value::listed(v).map_values(
            |x: Value|
                if opentide_semantics::value::one(x) is Map {
                    opentide_semantics::value::value_at(
                        opentide_semantics::value::one(x)->Map_0,
                        name,
                    )
                } else {
                    Value::Missing
                },
        );
        assert(parts =~= Seq::empty());
        let all = parts.map_values(|v: Value| opentide_semantics::value::listed(v));
        assert(all =~= Seq::empty());
        assert(all.flatten() =~= Seq::empty());
        assert(all.flatten().filter(|v: Value| !(v is Missing)) =~= Seq::empty()) by {
            reveal(Seq::filter);
        }
    } else {
        reveal_with_fuel(opentide_semantics::value::one, 2);
        super::json_plain::lemma_child_scalar(value_of(j), name);
    }
}

} // verus!

verus! {

/// A joined name from a key that is not empty is the keys with a `.` between each two.
pub proof fn lemma_joined_dots(keys: Seq<Text>)
    requires
        keys.len() > 0,
        keys[0].len() > 0,
    ensures
        joined(Seq::empty(), keys) == dot_joined(keys),
{
    let rest = keys.drop_first();
    assert(member_path(Seq::empty(), keys[0]) == keys[0]);
    lemma_joined_under(keys[0], rest);
    if keys.len() == 1 {
        assert(rest =~= Seq::empty());
    }
}

proof fn lemma_joined_under(at: Text, keys: Seq<Text>)
    requires
        at.len() > 0,
    ensures
        keys.len() == 0 ==> joined(at, keys) == at,
        keys.len() > 0 ==> joined(at, keys) == at + seq!['.'] + dot_joined(keys),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let under = member_path(at, keys[0]);
        let rest = keys.drop_first();
        assert(under == at + seq!['.'] + keys[0]);
        lemma_joined_under(under, rest);
        if rest.len() > 0 {
            assert(joined(at, keys) =~= at + seq!['.'] + dot_joined(keys));
        } else {
            assert(dot_joined(keys) == keys[0]);
        }
    }
}

/// What stands at a path is what a chain of `get`s reads there, and no value on the way
/// to it is an array.
pub proof fn lemma_walk_got(j: Json, keys: Seq<Text>)
    requires
        parses(j),
        walk(j, keys) is Some,
    ensures
        got(value_of(j), keys) == value_of(walk(j, keys)->0),
        forall|i: int| 0 < i < keys.len() ==> !bracketed(#[trigger] got(value_of(j), keys.take(i))),
    decreases keys.len(),
{
    let v = value_of(j);
    if keys.len() > 0 {
        let rest = keys.drop_first();
        let members = j->Object_0;
        let i = choose|i: int| #[trigger] is_member(members, keys[0], i);
        let then = members[i].1;
        assert(parses(then)) by {
            reveal(parses);
            assert(parses(members[i].1));
        }
        lemma_get_member(members, keys[0], i);
        lemma_value_of_object(members);
        assert(child(v, keys[0]) == value_of(then));
        lemma_walk_got(then, rest);
        lemma_got_front(v, keys);
        assert forall|n: int| 0 < n < keys.len() implies !bracketed(
            #[trigger] got(v, keys.take(n)),
        ) by {
            lemma_got_front(v, keys.take(n));
            assert(keys.take(n).drop_first() =~= rest.take(n - 1));
            assert(keys.take(n)[0] == keys[0]);
            if n > 1 {
                assert(!bracketed(got(value_of(then), rest.take(n - 1))));
            } else {
                assert(rest.take(0) =~= Seq::empty());
                assert(got(value_of(then), rest.take(0)) == value_of(then));
                // The way goes on, so what stands here is an object.
                assert(walk(then, rest) is Some && rest.len() > 0);
                assert(then is Object);
                lemma_object_not_bracketed(then);
            }
        }
    }
}

proof fn lemma_object_not_bracketed(j: Json)
    requires
        j is Object,
    ensures
        !bracketed(value_of(j)),
{
    reveal_with_fuel(value_of, 1);
    reveal_with_fuel(opentide_semantics::json::shown, 1);
    reveal_with_fuel(opentide_semantics::json::json_text, 1);
}

} // verus!
