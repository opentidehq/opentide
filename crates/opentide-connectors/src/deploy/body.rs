//! What a connector may change in a compiled body before it sends it.
//!
//! A platform's compile makes the body; the connector then adds what only the
//! tenant knows: the version it read, the fields a person manages there. Any
//! other difference would deploy a rule nobody compiled (#4804). So a
//! connector changes the top level of a body through the three functions here,
//! and never by hand.
//!
//! Proved with Verus, over the members of the object: [`set`] and [`unset`]
//! leave every other field as it was, and [`complete`] leaves every field the
//! body has where it was and as it was, adding only fields it is given.
//! A normal build erases the specs and proofs.

use opentide_compile::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use opentide_core::json::{
    index_of, insert_member, keys_of, lemma_index_of, lemma_insert, lemma_value_kept, unique_keys,
};
use vstd::prelude::*;

/// `body` with `value` under `key`, in the place of the value it had.
#[verus_spec(
    ensures
        value_of(final(body)@, key@) == Some(value),
        same_but(old(body)@, final(body)@, key@),
)]
pub(crate) fn set(body: &mut Object, key: &str, value: Json) {
    let key = key.to_owned();
    body.put(key, value);
    proof! {
        lemma_unique_before(old(body)@, key, value);
        lemma_insert(old(body)@, key, value);
        assert forall|other: Seq<char>| other != key@ implies
            #[trigger] value_of(body@, other) == value_of(old(body)@, other) by {
            lemma_value_kept(old(body)@, key, value, other);
        }
    }
}

/// `body` without `key`.
#[verus_spec(
    ensures
        value_of(final(body)@, key@) is None,
        same_but(old(body)@, final(body)@, key@),
)]
pub(crate) fn unset(body: &mut Object, key: &str) {
    body.take(key);
    proof! { lemma_taken(old(body)@, body@, key@); }
}

/// `body` completed with the fields of `held` it does not have: what the
/// tenant holds and the compiled body says nothing of.
#[verus_spec(
    ensures completes(old(body)@, held@, final(body)@),
)]
pub(crate) fn complete(body: &mut Object, held: Vec<(String, Json)>) {
    let mut left = held;
    proof! { assert(body@.take(body@.len() as int) =~= body@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            left.len() <= held.len(),
            left@ == held@.skip(held.len() - left.len()),
            completes(old(body)@, held@.take(held.len() - left.len()), body@),
        decreases left.len(),
    ))]
    while !left.is_empty() {
        proof_decl! {
            let ghost at = held.len() - left.len();
            let ghost was = body@;
        }
        // A handful of fields: moving the rest up costs nothing.
        let (key, value) = left.remove(0);
        if body.member(&key).is_none() {
            body.put(key, value);
        }
        proof! {
            lemma_completes_one(old(body)@, held@, at as int, was, body@);
        }
    }
    proof! { assert(held@.take(held.len() as int) =~= held@); }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The value of `key`, if `members` has it.
pub open spec fn value_of(members: Seq<(String, Json)>, key: Seq<char>) -> Option<Json> {
    match index_of(members, key) {
        Some(i) => Some(members[i].1),
        None => None,
    }
}

/// Every field but `key` has the value it had, or is still absent.
pub open spec fn same_but(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    key: Seq<char>,
) -> bool {
    forall|other: Seq<char>|
        other != key ==> #[trigger] value_of(after, other) == value_of(before, other)
}

/// `after` is `before`, each field in its place with its value, then fields of
/// `held` and nothing else; and it has every field `held` has.
pub open spec fn completes(
    before: Seq<(String, Json)>,
    held: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
) -> bool {
    &&& before.len() <= after.len()
    &&& after.take(before.len() as int) == before
    &&& forall|i: int| before.len() <= i < after.len() ==> held.contains(#[trigger] after[i])
    &&& forall|j: int| 0 <= j < held.len() ==> keys_of(after).contains((#[trigger] held[j]).0@)
}

/// The keys were unique before an insert that leaves them unique.
proof fn lemma_unique_before(members: Seq<(String, Json)>, key: String, value: Json)
    requires
        unique_keys(insert_member(members, key, value)),
    ensures
        unique_keys(members),
{
    let after = insert_member(members, key, value);
    lemma_index_of(members, key@);
    assert forall|i: int, j: int| 0 <= i < j < members.len() implies #[trigger] members[i].0@
        != #[trigger] members[j].0@ by {
        assert(after[i].0@ == members[i].0@);
        assert(after[j].0@ == members[j].0@);
    }
}

/// One more field of `held`, added when the body has none of its name.
proof fn lemma_completes_one(
    before: Seq<(String, Json)>,
    held: Seq<(String, Json)>,
    at: int,
    was: Seq<(String, Json)>,
    now: Seq<(String, Json)>,
)
    requires
        0 <= at < held.len(),
        completes(before, held.take(at), was),
        now == if index_of(was, held[at].0@) is None {
            was.push(held[at])
        } else {
            was
        },
    ensures
        completes(before, held.take(at + 1), now),
{
    let key = held[at].0@;
    let one = held.take(at + 1);
    lemma_index_of(was, key);
    assert(now.take(before.len() as int) =~= was.take(before.len() as int));
    assert forall|i: int| before.len() <= i < now.len() implies one.contains(#[trigger] now[i]) by {
        if i < was.len() {
            assert(now[i] == was[i]);
            let j = choose|j: int| 0 <= j < at && held.take(at)[j] == was[i];
            assert(one[j] == now[i]);
        } else {
            assert(one[at] == now[i]);
        }
    }
    assert forall|j: int| 0 <= j < one.len() implies keys_of(now).contains(
        (#[trigger] one[j]).0@,
    ) by {
        if j < at {
            assert(held.take(at)[j] == one[j]);
            let k = choose|k: int| 0 <= k < was.len() && keys_of(was)[k] == one[j].0@;
            assert(keys_of(now)[k] == one[j].0@);
        } else if index_of(was, key) is None {
            assert(keys_of(now)[was.len() as int] == key);
        }
    }
}

/// Taking `key` out leaves every other field's value.
proof fn lemma_taken(before: Seq<(String, Json)>, after: Seq<(String, Json)>, key: Seq<char>)
    requires
        unique_keys(before),
        match index_of(before, key) {
            Some(i) => after == before.remove(i),
            None => after == before,
        },
    ensures
        value_of(after, key) is None,
        same_but(before, after, key),
{
    lemma_index_of(before, key);
    lemma_index_of(after, key);
    if let Some(i) = index_of(before, key) {
        assert forall|a: int, b: int| 0 <= a < b < after.len() implies #[trigger] after[a].0@
            != #[trigger] after[b].0@ by {
            let c = if a < i {
                a
            } else {
                a + 1
            };
            let d = if b < i {
                b
            } else {
                b + 1
            };
            assert(after[a] == before[c] && after[b] == before[d]);
        }
        if keys_of(after).contains(key) {
            let a = choose|a: int| 0 <= a < after.len() && keys_of(after)[a] == key;
            let c = if a < i {
                a
            } else {
                a + 1
            };
            assert(before[c].0@ == key);
        }
        assert forall|other: Seq<char>| other != key implies #[trigger] value_of(after, other)
            == value_of(before, other) by {
            lemma_index_of(before, other);
            lemma_index_of(after, other);
            match index_of(before, other) {
                Some(k) => {
                    let m = if k < i {
                        k
                    } else {
                        k - 1
                    };
                    assert(after[m] == before[k]);
                    assert(keys_of(after)[m] == other);
                },
                None => {
                    if keys_of(after).contains(other) {
                        let a = choose|a: int| 0 <= a < after.len() && keys_of(after)[a] == other;
                        let c = if a < i {
                            a
                        } else {
                            a + 1
                        };
                        assert(keys_of(before)[c] == other);
                    }
                },
            }
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn object(text: &str) -> Object {
        match Json::parse(text).unwrap() {
            Json::Object(members) => members,
            other => panic!("{other:?}"),
        }
    }

    fn text(body: Object) -> String {
        Json::Object(body).to_compact()
    }

    #[test]
    fn a_field_is_set_in_its_place_or_last_and_the_others_stay() {
        let mut body = object(r#"{"a":1,"enabled":false,"b":[2]}"#);
        set(&mut body, "enabled", Json::Bool(true));
        set(&mut body, "version", Json::Int(3));
        assert_eq!(text(body), r#"{"a":1,"enabled":true,"b":[2],"version":3}"#);
    }

    #[test]
    fn a_field_taken_out_leaves_the_others_in_order() {
        let mut body = object(r#"{"a":1,"type":"x","b":2}"#);
        unset(&mut body, "type");
        unset(&mut body, "absent");
        assert_eq!(text(body), r#"{"a":1,"b":2}"#);
    }

    #[test]
    fn a_body_is_completed_and_never_overwritten() {
        let mut body = object(r#"{"a":1,"b":null}"#);
        let held = object(r#"{"c":3,"b":9,"d":4}"#).into_iter().collect();
        complete(&mut body, held);
        assert_eq!(text(body), r#"{"a":1,"b":null,"c":3,"d":4}"#);
    }
}
