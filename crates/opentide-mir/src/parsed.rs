//! The value `parse_json` gives for JSON that is read (specs/mir.md,
//! "Functions"), which is not one for each text that is JSON.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::form::depth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{entries, parses, value_of as meant};
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value as Means, in_order, over, texts, with};

#[cfg(verus_keep_ghost)]
use crate::constant::pairs_of;
use crate::constant::{plain, set};
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, members, sized};
#[cfg(verus_keep_ghost)]
use crate::shape::{lemma_within, within};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};

verus! {

/// Whether a record has a name.
spec fn named(r: Record, name: Text) -> bool {
    exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name
}

/// The names of a record with one more last.
proof fn lemma_named_push(r: Record, last: (Text, Means), name: Text)
    ensures
        named(r.push(last), name) <==> named(r, name) || last.0 == name,
{
    let all = r.push(last);
    if named(r, name) {
        let i = choose|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name;
        assert(all[i].0 == name);
    }
    if last.0 == name {
        assert(all[r.len() as int].0 == name);
    }
    if named(all, name) {
        let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).0 == name;
        if i < r.len() {
            assert(r[i].0 == name);
        }
    }
}

/// A record in order grows with a name exactly when it had it not.
proof fn lemma_grows(r: Record, name: Text, v: Means)
    requires
        in_order(r),
    ensures
        in_order(with(r, name, v)),
        with(r, name, v).len() == r.len() + if named(r, name) {
            0int
        } else {
            1
        },
        forall|n: Text| #[trigger]
            named(with(r, name, v), n) <==> named(r, n) || n == name,
    decreases r.len(),
{
    let out = with(r, name, v);
    if r.len() == 0 {
        assert(out =~= r.push((name, v)));
        assert forall|n: Text| #[trigger] named(out, n) <==> named(r, n) || n == name by {
            lemma_named_push(r, (name, v), n);
        }
    } else {
        let less = r.drop_last();
        let last = r.last();
        assert(r =~= less.push(last));
        assert(last == r[r.len() - 1]);
        lemma_texts(last.0, name);
        assert(in_order(less));
        if texts(last.0, name) is Before {
            assert forall|i: int| 0 <= i < r.len() implies texts((#[trigger] r[i]).0, name) is Before by {
                if i < r.len() - 1 {
                    assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                    lemma_texts_go_on(r[i].0, last.0, name);
                }
            }
            if named(r, name) {
                let i = choose|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name;
                lemma_texts(r[i].0, name);
            }
            assert forall|n: Text| #[trigger] named(out, n) <==> named(r, n) || n == name by {
                lemma_named_push(r, (name, v), n);
            }
        } else if texts(last.0, name) is Tied {
            assert forall|n: Text| #[trigger] named(out, n) <==> named(r, n) || n == name by {
                lemma_named_push(less, (name, v), n);
                lemma_named_push(less, last, n);
            }
        } else {
            lemma_grows(less, name, v);
            let before = with(less, name, v);
            assert(out == before.push(last));
            assert forall|i: int| 0 <= i < before.len() implies texts(
                (#[trigger] before[i]).0,
                last.0,
            ) is Before by {
                let n = before[i].0;
                assert(named(before, n));
                if n != name {
                    let k = choose|k: int| 0 <= k < less.len() && (#[trigger] less[k]).0 == n;
                    assert(r[k] == less[k]);
                }
            }
            lemma_named_push(less, last, name);
            assert forall|n: Text| #[trigger] named(out, n) <==> named(r, n) || n == name by {
                lemma_named_push(before, last, n);
                lemma_named_push(less, last, n);
            }
        }
    }
}

} // verus!

/// The value that `parse_json` gives for a JSON value, or `None` when it fails
/// on it: "it names a key twice in one object, or holds a number beyond the
/// greatest double".
#[verus_spec(r =>
    requires
        sized(*j),
    ensures
        match r {
            Some(v) => parses(json(*j)) && value_of(v) == meant(json(*j)),
            None => !parses(json(*j)),
        },
    decreases depth(json(*j)), 1nat,
)]
pub(crate) fn parse(j: &Json) -> Option<Value> {
    proof! {
        reveal(parses);
        lemma_within(*j);
    }
    match &j.kind {
        Kind::Huge(..) => match plain(j) {
            Value::Missing => None,
            v => Some(v),
        },
        Kind::List(of) => {
            let mut all: Vec<Value> = Vec::new();
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    json(*j) == opentide_semantics::json::Json::List(jsons(of@)),
                    forall|k: int| 0 <= k < of@.len() ==> within(#[trigger] of@[k], *j),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> parses(json(#[trigger] of@[k])),
                    forall|k: int| 0 <= k < i ==> value_of(#[trigger] all@[k]) == meant(json(of@[k])),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                let Some(v) = parse(&of[i]) else {
                    proof! {
                        reveal(parses);
                        assert(!parses(jsons(of@)[i as int]));
                    }
                    return None;
                };
                all.push(v);
                i += 1;
            }
            proof! { assert(values_of(all) =~= meant(json(*j))->List_0); }
            Some(Value::List(all))
        }
        Kind::Object(of) => object(j, of),
        _ => Some(plain(j)),
    }
}

/// The same for an object.
#[verus_spec(r =>
    requires
        sized(*j),
        j.kind == Kind::Object(*of),
    ensures
        match r {
            Some(v) => parses(json(*j)) && value_of(v) == meant(json(*j)),
            None => !parses(json(*j)),
        },
    decreases depth(json(*j)), 0nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
fn object(j: &Json, of: &Vec<(String, Json)>) -> Option<Value> {
    let mut all: Vec<(String, Value)> = Vec::new();
    let mut i: usize = 0;
    proof! {
        lemma_within(*j);
        assert(pairs_of(of@.take(0)) =~= Seq::empty());
        assert(record_of(all) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            json(*j) == opentide_semantics::json::Json::Object(members(of@)),
            forall|k: int| 0 <= k < of@.len() ==> within((#[trigger] of@[k]).1, *j),
            record_of(all) == over(Seq::empty(), pairs_of(of@.take(i as int))),
            in_order(record_of(all)),
            forall|n: Text| #[trigger] named(record_of(all), n) <==> exists|k: int|
                0 <= k < i && (#[trigger] of@[k]).0@ == n,
            forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] of@[a]).0@ != (#[trigger] of@[b]).0@,
            forall|k: int| 0 <= k < i ==> parses(json((#[trigger] of@[k]).1)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let Some(v) = parse(&of[i].1) else {
            proof! {
                reveal(parses);
                assert(!parses(members(of@)[i as int].1));
            }
            return None;
        };
        let many = all.len();
        proof! { lemma_grows(record_of(all), of@[i as int].0@, value_of(v)); }
        set(&mut all, of[i].0.clone(), v);
        if all.len() == many {
            proof! {
                reveal(parses);
                let k = choose|k: int| 0 <= k < i && (#[trigger] of@[k]).0@ == of@[i as int].0@;
                assert(members(of@)[k].0 == members(of@)[i as int].0);
            }
            return None;
        }
        proof! {
            let next = pairs_of(of@.take(i as int + 1));
            assert(next.drop_last() =~= pairs_of(of@.take(i as int)));
        }
        i += 1;
    }
    proof! {
        reveal(parses);
        assert(of@.take(of@.len() as int) =~= of@);
        assert(pairs_of(of@) =~= entries(members(of@)));
    }
    Some(Value::Map(all))
}
