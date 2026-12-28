//! The value of a constant: any JSON value, or one of a type that JSON does
//! not have.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, depth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json as Form, entries, value_of as meant};
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::digits_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Value as Means, in_order, over, texts, with};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use crate::big::Big;
use crate::cast::written;
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, members, signed as of_digits, sized};
#[cfg(verus_keep_ghost)]
use crate::key_order::{lemma_texts_chain, lemma_texts_turn};
use crate::nearest::nearest;
use crate::ratio::signed;
use crate::read::characters;
use crate::shape::{Problem, find, wrong};
#[cfg(verus_keep_ghost)]
use crate::shape::{lemma_inside, lemma_sound, lemma_within, sound, within};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
use crate::{address, moment};

/// Which of two texts comes first, by code point.
#[verus_spec(r =>
    ensures
        r == match texts(a@, b@) {
            Order::Before => Ordering::Less,
            Order::Tied => Ordering::Equal,
            Order::After => Ordering::Greater,
        },
)]
pub(crate) fn compare(a: &str, b: &str) -> Ordering {
    // Neither is copied, so this costs no more than the part they share.
    let (mut first, mut second) = (a.chars(), b.chars());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first.obeys_prophetic_iter_laws(),
            second.obeys_prophetic_iter_laws(),
            texts(a@, b@) == texts(first.remaining(), second.remaining()),
        decreases first.remaining().len(),
    ))]
    loop {
        proof! {
            assert(first.remaining().len() > 0 ==> first.remaining().drop_first()
                =~= first.remaining().skip(1));
            assert(second.remaining().len() > 0 ==> second.remaining().drop_first()
                =~= second.remaining().skip(1));
        }
        match (first.next(), second.next()) {
            (Some(one), Some(other)) => {
                let (one, other) = (one as u32, other as u32);
                if one < other {
                    return Ordering::Less;
                }
                if one > other {
                    return Ordering::Greater;
                }
            }
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (None, None) => return Ordering::Equal,
        }
    }
}

/// Gives a name a value, in place of the one it has.
#[verus_spec(
    ensures
        record_of(*final(all)) == with(record_of(*old(all)), name@, value_of(v)),
)]
pub(crate) fn set(all: &mut Vec<(String, Value)>, name: String, v: Value) {
    let mut i = all.len();
    proof_decl! {
        let ghost was = record_of(*all);
        let ghost held = all@;
        let ghost entry = (name@, value_of(v));
    }
    proof! {
        assert(was.take(i as int) =~= was);
        assert(was.skip(i as int) =~= Seq::empty());
        assert(with(was, entry.0, entry.1) + Seq::empty() =~= with(was, entry.0, entry.1));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == held,
            was == record_of(*all),
            was == record_of(*old(all)),
            was.len() == all@.len(),
            entry == (name@, value_of(v)),
            with(was, entry.0, entry.1) == with(was.take(i as int), entry.0, entry.1) + was.skip(i as int),
        ensures
            i == 0 || texts(was[i - 1].0, entry.0) is Before,
        decreases i,
    ))]
    while i > 0 {
        proof! {
            assert(was.take(i as int).last() == was[i - 1]);
            assert(was.take(i as int).drop_last() =~= was.take(i - 1));
            assert(was[i - 1].0 == all@[i - 1].0@);
        }
        match compare(all[i - 1].0.as_str(), name.as_str()) {
            Ordering::Less => break,
            Ordering::Equal => {
                proof! { assert(with(was.take(i as int), entry.0, entry.1) == was.take(i - 1).push(entry)); }
                all.set(i - 1, (name, v));
                proof! {
                    assert(record_of(*all) =~= was.take(i - 1).push(entry) + was.skip(i as int));
                }
                return;
            }
            Ordering::Greater => {
                proof! {
                    assert(with(was.take(i - 1), entry.0, entry.1).push(was[i - 1]) + was.skip(i as int)
                        =~= with(was.take(i - 1), entry.0, entry.1) + was.skip(i - 1));
                }
                i -= 1;
            }
        }
    }
    // One place more and no spare ones: rows are counted by their columns.
    let _ = all.try_reserve_exact(1);
    all.insert(i, (name, v));
    proof! {
        if i > 0 {
            assert(was.take(i as int).last() == was[i - 1]);
        }
        assert(record_of(*all) =~= was.take(i as int).push(entry) + was.skip(i as int));
        assert(i == 0 ==> was.take(0).push(entry) =~= seq![entry]);
    }
}

/// The same for a record whose names stand in order, the place found by
/// halving: a look from the back would take time with the square of the number
/// of names that come in another order.
#[verus_spec(
    requires
        in_order(record_of(*old(all))),
    ensures
        record_of(*final(all)) == with(record_of(*old(all)), name@, value_of(v)),
        in_order(record_of(*final(all))),
)]
fn set_in_order(all: &mut Vec<(String, Value)>, name: String, v: Value) {
    proof_decl! {
        let ghost was = record_of(*all);
        let ghost entry = (name@, value_of(v));
    }
    let mut low: usize = 0;
    let mut high: usize = all.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= all@.len(),
            all@ == old(all)@,
            was == record_of(*all),
            was.len() == all@.len(),
            in_order(was),
            entry == (name@, value_of(v)),
            forall|k: int| 0 <= k < low ==> texts((#[trigger] was[k]).0, entry.0) is Before,
            forall|k: int| high <= k < was.len() ==> !(texts((#[trigger] was[k]).0, entry.0) is Before),
        decreases high - low,
    ))]
    while low < high {
        let middle = low + (high - low) / 2;
        let found = compare(all[middle].0.as_str(), name.as_str());
        proof! { assert(was[middle as int].0 == all@[middle as int].0@); }
        if matches!(found, Ordering::Less) {
            proof! {
                assert forall|k: int| 0 <= k < middle implies texts((#[trigger] was[k]).0, entry.0) is Before by {
                    lemma_texts_chain(was[k].0, was[middle as int].0, entry.0);
                }
            }
            low = middle + 1;
        } else {
            proof! {
                assert forall|k: int| middle < k < was.len() implies !(texts((#[trigger] was[k]).0, entry.0) is Before) by {
                    lemma_texts_chain(was[middle as int].0, was[k].0, entry.0);
                    lemma_texts_turn(was[middle as int].0, was[k].0);
                }
            }
            high = middle;
        }
    }
    let here =
        low < all.len() && matches!(compare(all[low].0.as_str(), name.as_str()), Ordering::Equal);
    proof! {
        lemma_place_in(was, entry, low as int, here);
        if low < all@.len() {
            assert(was[low as int].0 == all@[low as int].0@);
        }
    }
    if here {
        all.set(low, (name, v));
        proof! { assert(record_of(*all) =~= was.update(low as int, entry)); }
    } else {
        // One place more and no spare ones: rows are counted by their columns.
        let _ = all.try_reserve_exact(1);
        all.insert(low, (name, v));
        proof! { assert(record_of(*all) =~= was.insert(low as int, entry)); }
    }
}

verus! {

/// What stands behind the place of a name, all after it, stays behind.
proof fn lemma_behind(was: Record, name: Seq<char>, v: Means, p: int)
    requires
        0 <= p <= was.len(),
        forall|k: int| p <= k < was.len() ==> texts((#[trigger] was[k]).0, name) is After,
    ensures
        with(was, name, v) == with(was.take(p), name, v) + was.skip(p),
    decreases was.len(),
{
    if p == was.len() {
        assert(was.take(p) =~= was);
        assert(with(was, name, v) + was.skip(p) =~= with(was, name, v));
    } else {
        let less = was.drop_last();
        assert(was.last() == was[was.len() - 1]);
        lemma_behind(less, name, v, p);
        assert(less.take(p) =~= was.take(p));
        assert((with(less.take(p), name, v) + less.skip(p)).push(was.last()) =~= with(
            was.take(p),
            name,
            v,
        ) + was.skip(p));
    }
}

/// What a record in order is with a name's value, at the place of the name:
/// the first not before it.
proof fn lemma_place_in(was: Record, entry: (Seq<char>, Means), p: int, here: bool)
    requires
        in_order(was),
        0 <= p <= was.len(),
        forall|k: int| 0 <= k < p ==> texts((#[trigger] was[k]).0, entry.0) is Before,
        forall|k: int| p <= k < was.len() ==> !(texts((#[trigger] was[k]).0, entry.0) is Before),
        here == (p < was.len() && texts(was[p].0, entry.0) is Tied),
    ensures
        with(was, entry.0, entry.1) == if here {
            was.update(p, entry)
        } else {
            was.insert(p, entry)
        },
        in_order(with(was, entry.0, entry.1)),
{
    let (name, v) = entry;
    let from = if here {
        p + 1
    } else {
        p
    };
    if here {
        lemma_keys(Key::Str(was[p].0), Key::Str(name));
    }
    assert forall|k: int| from <= k < was.len() implies texts((#[trigger] was[k]).0, name) is After
        && texts(name, was[k].0) is Before by {
        lemma_texts_turn(was[k].0, name);
        if k > p {
            assert(texts(was[p].0, was[k].0) is Before);
            lemma_texts_turn(was[p].0, name);
            lemma_keys(Key::Str(was[p].0), Key::Str(name));
            lemma_texts_chain(name, was[p].0, was[k].0);
            lemma_texts_turn(name, was[k].0);
        } else {
            lemma_keys(Key::Str(was[k].0), Key::Str(name));
        }
    }
    lemma_behind(was, name, v, from);
    let low = was.take(from);
    if here {
        assert(low.last() == was[p]);
        assert(low.drop_last() =~= was.take(p));
        assert(was.take(p).push(entry) + was.skip(from) =~= was.update(p, entry));
    } else {
        if p > 0 {
            assert(low.last() == was[p - 1]);
            assert(with(low, name, v) == low.push(entry));
        } else {
            assert(with(low, name, v) =~= low.push(entry));
        }
        assert(low.push(entry) + was.skip(from) =~= was.insert(p, entry));
    }
    let now = with(was, name, v);
    assert forall|i: int, j: int| 0 <= i < j < now.len() implies texts(
        (#[trigger] now[i]).0,
        (#[trigger] now[j]).0,
    ) is Before by {
        if here {
            assert(now[i].0 == was[i].0);
            assert(now[j].0 == was[j].0) by {
                if j == p {
                    lemma_keys(Key::Str(was[p].0), Key::Str(name));
                }
            }
        } else if i == p {
            assert(now[j] == was[j - 1]);
        } else if j == p {
            assert(now[i] == was[i]);
        } else {
            assert(now[i] == was[if i < p {
                i
            } else {
                i - 1
            }]);
            assert(now[j] == was[if j < p {
                j
            } else {
                j - 1
            }]);
        }
    }
}

} // verus!

verus! {

/// The first members of an object as values with names.
pub(crate) open(crate) spec fn pairs_of(of: Seq<(String, Json)>) -> Record {
    Seq::new(of.len(), |i: int| (of[i].0@, meant(json(of[i].1))))
}

} // verus!

/// A whole number that 64 bits do not hold, as a double; `missing` for one that
/// none is near.
#[verus_spec(r =>
    requires
        forall|k: int| 0 <= k < digits@.len() ==> '0' <= #[trigger] digits@[k] <= '9',
    ensures
        value_of(r) == match opentide_semantics::number::nearest(
            of_digits(minus, digits_value(digits@)),
            1,
        ) {
            Some(bits) => value_of(Value::Real(bits)),
            None => value_of(Value::Missing),
        },
)]
fn huge(minus: bool, digits: &str) -> Value {
    let size = written(&characters(digits));
    match nearest(minus, &size, &Big::of(1)) {
        Some(bits) => Value::Real(bits),
        None => Value::Missing,
    }
}

/// The value a JSON value writes.
#[verus_spec(r =>
    requires
        sized(*j),
    ensures
        value_of(r) == meant(json(*j)),
    decreases depth(json(*j)),
)]
pub(crate) fn plain(j: &Json) -> Value {
    proof! { lemma_within(*j); }
    match &j.kind {
        Kind::Huge(minus, digits) => huge(*minus, digits.as_str()),
        Kind::Null => Value::Missing,
        Kind::Bool(b) => Value::Bool(*b),
        Kind::Int(n) => Value::Int(*n),
        Kind::Real(bits) => Value::Real(*bits),
        Kind::Str(s) => Value::Str(s.clone()),
        Kind::List(of) => {
            let mut all: Vec<Value> = Vec::new();
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    forall|k: int| 0 <= k < of@.len() ==> within(#[trigger] of@[k], *j),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> value_of(#[trigger] all@[k]) == meant(json(of@[k])),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                let v = plain(&of[i]);
                all.push(v);
                i += 1;
            }
            proof! { assert(values_of(all) =~= meant(json(*j))->List_0); }
            Value::List(all)
        }
        Kind::Object(of) => {
            let mut all: Vec<(String, Value)> = Vec::new();
            let mut i: usize = 0;
            proof! {
                assert(pairs_of(of@.take(0)) =~= Seq::empty());
                assert(record_of(all) =~= Seq::empty());
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    forall|k: int| 0 <= k < of@.len() ==> within((#[trigger] of@[k]).1, *j),
                    record_of(all) == over(Seq::empty(), pairs_of(of@.take(i as int))),
                    in_order(record_of(all)),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                let v = plain(&of[i].1);
                set_in_order(&mut all, of[i].0.clone(), v);
                proof! {
                    let next = pairs_of(of@.take(i as int + 1));
                    assert(next.drop_last() =~= pairs_of(of@.take(i as int)));
                }
                i += 1;
            }
            proof! {
                assert(of@.take(of@.len() as int) =~= of@);
                assert(pairs_of(of@) =~= entries(members(of@)));
            }
            Value::Map(all)
        }
    }
}

/// A text as the time, duration or address it writes.
#[verus_spec(r =>
    with Ghost(j): Ghost<Form>,
    requires
        get(j, "const"@) == Some(Form::Str(s@)),
        get(j, "type"@) == Some(Form::Str(kind@)),
    ensures
        match r {
            Some(v) => form::constant(j) == Some(value_of(v)),
            None => form::constant(j) is None,
        },
)]
fn typed(s: &str, kind: &str) -> Option<Value> {
    proof! { reveal(form::constant); }
    if kind == "time" {
        return Some(Value::Time(moment::time(s)?));
    }
    if kind == "duration" {
        return Some(Value::Duration(moment::duration(s)?));
    }
    if kind != "ip" {
        return None;
    }
    let n = address::network(s)?;
    if n.prefix.is_some() {
        return None;
    }
    Some(Value::Ip(n.six, n.number))
}

/// The value of `{"const": v}`, with `"type"` for a time, a duration, an
/// address and a double.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(v) => form::constant(json(*j)) == Some(value_of(v)),
            Err(_) => form::constant(json(*j)) is None,
        },
)]
pub(crate) fn constant(j: &Json) -> Result<Value, Problem> {
    proof! { reveal(form::constant); }
    let Some(v) = find(j, "const") else {
        return Err(wrong(j, "`const` is missing"));
    };
    let Some(kind) = find(j, "type") else {
        proof! { lemma_sound(*v); }
        return Ok(plain(v));
    };
    proof! { lemma_inside(*v); }
    let Kind::Str(kind_name) = &kind.kind else {
        return Err(wrong(kind, "a type is time, duration, ip or real"));
    };
    let kind_name = kind_name.as_str();
    proof! { assert(json(*kind) == Form::Str(kind_name@)); }
    match &v.kind {
        Kind::Str(s) => {
            proof_with! { Ghost(json(*j)) }
            let read = typed(s.as_str(), kind_name);
            if let Some(v) = read {
                return Ok(v);
            }
        }
        Kind::Real(bits) => {
            if kind_name == "real" {
                return Ok(Value::Real(*bits));
            }
        }
        Kind::Int(n) => {
            if kind_name == "real" {
                let n = signed(*n);
                if let Some(bits) = nearest(n.minus, &n.size, &Big::of(1)) {
                    return Ok(Value::Real(bits));
                }
            }
        }
        _ => {}
    }
    Err(wrong(v, "this constant is not of its type"))
}
