//! Where `parseJson()` with `handleNull` `keep` or `empty` finds the text of a `null`: at
//! the end of a path of keys whose last key the object above has without a value. What is
//! found there is a leaf that is `null`, and a `null` leaf is found, save in an object with
//! more members than a whole number counts, of which the meaning says nothing
//! ([`uncounted_null`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, entries, parses, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, over, place, value_at, with};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::child;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::uncounted_null;
#[cfg(verus_keep_ghost)]
use super::json_path::walk;
#[cfg(verus_keep_ghost)]
use super::json_plain::lemma_get_map;
#[cfg(verus_keep_ghost)]
use super::json_reads::{dot_joined, got, lemma_got_walk, lemma_walk_got, off_the_way};
#[cfg(verus_keep_ghost)]
use super::json_terms::{bracketed, key_found, lemma_key_found, lemma_key_null_missing};
#[cfg(verus_keep_ghost)]
use super::json_top::{is_member, lemma_get_member};

verus! {

/// Whether a value is of one of the kinds that a case of a path reads or passes over.
pub open spec fn kinded(u: Value) -> bool {
    u is Str || u is Int || u is Real || u is Bool || u is Map || u is List
}

/// What the null case gives along a path of keys: the mark where the path does not go
/// through an array, no value is at its end and the object above is found to have the
/// last key with a null. `lone` is the case in the choice of the one path of a name,
/// which is reached for a value of no kind that JSON has.
pub open spec fn null_along(of: Value, keys: Seq<Text>, mark: Text, lone: bool) -> Value {
    if keys.len() > 0 && !off_the_way(of, keys) && (got(of, keys) is Missing || (lone && !kinded(
        got(of, keys),
    ))) && key_found(got(of, keys.drop_last()), keys.last()) {
        Value::Str(mark)
    } else {
        Value::Missing
    }
}

/// A path one key longer than one that leads to an object leads to its member.
proof fn lemma_walk_push(j: Json, keys: Seq<Text>, key: Text, i: int)
    requires
        parses(j),
        walk(j, keys) matches Some(Json::Object(members)) && is_member(members, key, i),
    ensures
        walk(j, keys.push(key)) == Some(walk(j, keys)->0->Object_0[i].1),
    decreases keys.len(),
{
    reveal(parses);
    let all = keys.push(key);
    let members = j->Object_0;
    assert(all.drop_first() =~= if keys.len() == 0 {
        Seq::empty()
    } else {
        keys.drop_first().push(key)
    });
    let at = choose|c: int| #[trigger] is_member(members, all[0], c);
    if keys.len() == 0 {
        assert(j->Object_0 == walk(j, keys)->0->Object_0);
        assert(is_member(members, all[0], i));
        assert(at == i) by {
            assert(is_member(members, all[0], at));
        }
        reveal_with_fuel(walk, 2);
    } else {
        assert(all[0] == keys[0]);
        assert(exists|c: int| #[trigger] is_member(members, keys[0], c));
        assert(parses(members[at].1));
        lemma_walk_push(members[at].1, keys.drop_first(), key, i);
    }
}

/// A record has no more columns than were put in it.
proof fn lemma_with_len(r: Record, name: Text, v: Value)
    ensures
        with(r, name, v).len() <= r.len() + 1,
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_with_len(r.drop_last(), name, v);
    }
}

proof fn lemma_over_len(r: Record, other: Record)
    ensures
        over(r, other).len() <= r.len() + other.len(),
    decreases other.len(),
{
    if other.len() > 0 {
        lemma_over_len(r, other.drop_last());
        lemma_with_len(over(r, other.drop_last()), other.last().0, other.last().1);
    }
}

/// A name that a record holds is that of one of its columns.
proof fn lemma_held_at(r: Record, name: Text) -> (i: int)
    requires
        holds(r, name),
    ensures
        0 <= i < r.len(),
        r[i].0 == name,
    decreases r.len(),
{
    if r.last().0 == name {
        r.len() - 1
    } else {
        assert(place(r, name) == place(r.drop_last(), name));
        lemma_held_at(r.drop_last(), name)
    }
}

/// What is found is a leaf that is `null`.
pub proof fn lemma_found_null(j: Json, keys: Seq<Text>, mark: Text, lone: bool)
    requires
        parses(j),
        j is Object,
        !(null_along(value_of(j), keys, mark, lone) is Missing),
    ensures
        walk(j, keys) == Some(Json::Null),
{
    hide(key_found);
    let v = value_of(j);
    let above = keys.drop_last();
    let last = keys.last();
    assert(!off_the_way(v, above)) by {
        assert forall|i: int| 0 < i <= above.len() implies !bracketed(
            #[trigger] got(v, above.take(i)),
        ) by {
            assert(above.take(i) =~= keys.take(i));
        }
    }
    lemma_key_found(got(v, above), last);
    lemma_key_null_missing(got(v, above), last);
    lemma_got_walk(j, above);
    let there = walk(j, above);
    assert(there is Some);
    let t = there->0;
    assert(got(v, above) == value_of(t));
    assert(t is Object) by {
        reveal_with_fuel(value_of, 1);
    }
    let members = t->Object_0;
    let r = over(Seq::empty(), entries(members));
    assert(value_of(t) == Value::Map(r)) by {
        reveal_with_fuel(value_of, 1);
    }
    lemma_over(Seq::empty(), entries(members), last);
    assert(!holds(Seq::<(Text, Value)>::empty(), last)) by {
        assert(place(Seq::<(Text, Value)>::empty(), last) == -1);
    }
    let i = lemma_held_at(entries(members), last);
    assert(is_member(members, last, i));
    lemma_walk_parses(j, above);
    lemma_get_member(members, last, i);
    lemma_get_map(r, last);
    assert(keys =~= above.push(last));
    assert(got(v, keys) == child(got(v, above), last));
    assert(value_of(members[i].1) is Missing) by {
        reveal_with_fuel(value_of, 1);
    }
    lemma_walk_push(j, above, last, i);
    assert(members[i].1 is Null) by {
        reveal(parses);
        assert(parses(members[i].1));
        reveal_with_fuel(value_of, 1);
    }
}

/// What a path leads to parses.
proof fn lemma_walk_parses(j: Json, keys: Seq<Text>)
    requires
        parses(j),
        walk(j, keys) is Some,
    ensures
        parses(walk(j, keys)->0),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let members = j->Object_0;
        let i = choose|i: int| #[trigger] is_member(members, keys[0], i);
        assert(parses(members[i].1)) by {
            reveal(parses);
        }
        lemma_walk_parses(members[i].1, keys.drop_first());
    }
}

/// A `null` leaf is found, where its name is not one of an object with more members than a
/// whole number counts.
pub proof fn lemma_null_found(j: Json, keys: Seq<Text>, mark: Text, lone: bool)
    requires
        parses(j),
        j is Object,
        keys.len() > 0,
        walk(j, keys) == Some(Json::Null),
        !uncounted_null(j, dot_joined(keys)),
    ensures
        null_along(value_of(j), keys, mark, lone) == Value::Str(mark),
{
    hide(key_found);
    let v = value_of(j);
    let above = keys.drop_last();
    let last = keys.last();
    lemma_walk_got(j, keys);
    assert(got(v, keys) is Missing) by {
        reveal_with_fuel(value_of, 1);
    }
    assert(!off_the_way(v, keys)) by {
        assert forall|i: int| 0 < i <= keys.len() implies !bracketed(
            #[trigger] got(v, keys.take(i)),
        ) by {
            if i == keys.len() {
                assert(keys.take(i) =~= keys);
            }
        }
    }
    let (t, i) = lemma_parent(j, keys);
    let members = t->Object_0;
    lemma_walk_got(j, above);
    let r = over(Seq::empty(), entries(members));
    assert(got(v, above) == Value::Map(r)) by {
        reveal_with_fuel(value_of, 1);
    }
    lemma_walk_parses(j, above);
    lemma_get_member(members, last, i);
    lemma_get_map(r, last);
    assert(value_at(r, last) is Missing) by {
        reveal_with_fuel(value_of, 1);
    }
    lemma_over(Seq::empty(), entries(members), last);
    assert(holds(entries(members), last)) by {
        lemma_holds_at(entries(members), last, i);
    }
    lemma_key_null_missing(got(v, above), last);
    lemma_counted(j, keys);
    lemma_over_len(Seq::empty(), entries(members));
    lemma_fits_below(r.len() as int, members.len() as int);
    lemma_key_found(got(v, above), last);
}

proof fn lemma_holds_at(r: Record, name: Text, i: int)
    requires
        0 <= i < r.len(),
        r[i].0 == name,
    ensures
        holds(r, name),
    decreases r.len(),
{
    if r.last().0 != name {
        assert(i < r.len() - 1);
        lemma_holds_at(r.drop_last(), name, i);
        assert(place(r, name) == place(r.drop_last(), name));
    }
}

proof fn lemma_fits_below(n: int, m: int)
    requires
        0 <= n <= m,
        fits(m),
    ensures
        fits(n),
{
}

/// The object above the end of a path, and which of its members the path ends at.
proof fn lemma_parent(j: Json, keys: Seq<Text>) -> (r: (Json, int))
    requires
        keys.len() > 0,
        walk(j, keys) is Some,
    ensures
        walk(j, keys.drop_last()) == Some(r.0),
        r.0 matches Json::Object(members) && is_member(members, keys.last(), r.1) && members[r.1].1
            == walk(j, keys)->0,
    decreases keys.len(),
{
    let members = j->Object_0;
    let i = choose|i: int| #[trigger] is_member(members, keys[0], i);
    assert(exists|c: int| #[trigger] is_member(members, keys[0], c));
    let rest = keys.drop_first();
    assert(walk(j, keys) == walk(members[i].1, rest));
    if keys.len() == 1 {
        assert(keys.drop_last() =~= Seq::empty());
        assert(rest =~= Seq::empty());
        (j, i)
    } else {
        let (t, k) = lemma_parent(members[i].1, rest);
        assert(keys.drop_last().drop_first() =~= rest.drop_last());
        assert(keys.drop_last()[0] == keys[0]);
        assert(rest.last() == keys.last());
        assert(walk(j, keys.drop_last()) == walk(members[i].1, rest.drop_last()));
        (t, k)
    }
}

/// Where the name of a path to a `null` is not uncounted, the object above it is counted.
proof fn lemma_counted(j: Json, keys: Seq<Text>)
    requires
        keys.len() > 0,
        walk(j, keys) == Some(Json::Null),
        !uncounted_null(j, dot_joined(keys)),
    ensures
        walk(j, keys.drop_last()) matches Some(Json::Object(members)) && fits(members.len() as int),
    decreases keys.len(),
{
    let members = j->Object_0;
    let i = choose|i: int| #[trigger] is_member(members, keys[0], i);
    assert(exists|c: int| #[trigger] is_member(members, keys[0], c));
    let rest = keys.drop_first();
    let name = dot_joined(keys);
    assert(walk(j, keys) == walk(members[i].1, rest));
    assert(members[i].0 == keys[0]);
    if keys.len() == 1 {
        assert(keys.drop_last() =~= Seq::empty());
        assert(rest =~= Seq::empty());
        assert(name == keys[0]);
        if !fits(members.len() as int) {
            assert(members[i].1 is Null && name == members[i].0);
            assert(uncounted_null(j, name));
        }
    } else {
        let key = keys[0];
        let behind = dot_joined(rest);
        assert(name == key + seq!['.'] + behind);
        assert(name.take(key.len() as int) =~= key);
        assert(name[key.len() as int] == '.');
        assert(name.skip(key.len() as int + 1) =~= behind);
        if uncounted_null(members[i].1, behind) {
            assert(members[i].0 == key);
            assert(uncounted_null(j, name));
        }
        lemma_counted(members[i].1, rest);
        assert(keys.drop_last().drop_first() =~= rest.drop_last());
        assert(keys.drop_last()[0] == keys[0]);
        assert(walk(j, keys.drop_last()) == walk(members[i].1, rest.drop_last()));
    }
}

} // verus!
