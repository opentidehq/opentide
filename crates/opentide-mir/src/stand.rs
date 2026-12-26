//! How two values stand, and whether they are one as keys (specs/mir.md,
//! "Values").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Value as Means, key, key_lists, key_maps, keys, numbers, rank, scaled, two_to,
};

use crate::constant::compare;
#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::double::{doubles, signed, turned, whole_to_double, wholes};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};

verus! {

/// The key a value is to the definition.
pub open spec fn key_of(of: Value) -> Key {
    key(value_of(of))
}

} // verus!

/// The place of a value's type; a list of one has none here.
#[verus_spec(r =>
    requires
        value_of(*of) matches Means::List(all) ==> all.len() != 1,
    ensures
        r == rank(key_of(*of)),
)]
pub(crate) fn type_rank(of: &Value) -> i64 {
    match of {
        Value::Missing => 0,
        Value::Bool(_) => 1,
        Value::Int(_) | Value::Real(_) => 2,
        Value::Duration(_) => 3,
        Value::Time(_) => 4,
        Value::Ip(..) => 5,
        Value::Str(_) => 6,
        Value::List(_) => 7,
        Value::Map(_) => 8,
    }
}

/// The value a list of one is.
#[verus_spec(r =>
    ensures
        match r {
            Some(only) => {
                &&& key_of(*of) == key_of(*only)
                &&& *of matches Value::List(all) && all@.len() == 1 && *only == all@[0]
            },
            None => value_of(*of) matches Means::List(all) ==> all.len() != 1,
        },
)]
fn only(of: &Value) -> Option<&Value> {
    match of {
        Value::List(all) if all.len() == 1 => {
            proof! { assert(values_of(*all)[0] == value_of(all@[0])); }
            Some(&all[0])
        }
        _ => None,
    }
}

/// Which of two values comes first: numbers by size, exactly, texts by code
/// point, lists and maps part by part, and two types in a fixed order. It has
/// no limit of its own on how deep they nest: see [`Value`].
#[verus_spec(r =>
    ensures
        r == ordering(keys(key_of(*a), key_of(*b))),
    decreases *a, *b,
)]
pub fn stand(a: &Value, b: &Value) -> Ordering {
    if let Some(a) = only(a) {
        return stand(a, b);
    }
    if let Some(b) = only(b) {
        return stand(a, b);
    }
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => signed(as_number(*x), as_number(*y)),
        (Value::Int(x), Value::Int(y)) => {
            proof! { crate::double::lemma_times(*x as int, *y as int, 1074); }
            signed(*x, *y)
        }
        (Value::Real(x), Value::Real(y)) => doubles(*x, *y),
        (Value::Int(x), Value::Real(y)) => whole_to_double(*x, *y),
        (Value::Real(x), Value::Int(y)) => {
            let size = turned(whole_to_double(*y, *x));
            proof! { assert(size == ordering(numbers(scaled(*x), *y * two_to(1074)))); }
            size
        }
        (Value::Duration(x), Value::Duration(y)) | (Value::Time(x), Value::Time(y)) => {
            signed(*x, *y)
        }
        (Value::Ip(..), Value::Ip(..)) => stand_addresses(a, b),
        (Value::Str(x), Value::Str(y)) => compare(x.as_str(), y.as_str()),
        (Value::List(x), Value::List(y)) => stand_lists(x, y),
        (Value::Map(x), Value::Map(y)) => stand_maps(x, y),
        _ => signed(type_rank(a), type_rank(b)),
    }
}

/// Two addresses: IPv4 before IPv6, then by number.
#[verus_spec(r =>
    requires
        *a is Ip,
        *b is Ip,
    ensures
        r == ordering(keys(key_of(*a), key_of(*b))),
)]
fn stand_addresses(a: &Value, b: &Value) -> Ordering {
    let (Value::Ip(six, number), Value::Ip(other_six, other)) = (a, b) else {
        return Ordering::Equal;
    };
    if *six == *other_six {
        wholes(*number, *other)
    } else if *other_six {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

/// Two lists, neither of one value.
#[verus_spec(r =>
    requires
        x@.len() != 1,
        y@.len() != 1,
    ensures
        r == ordering(keys(key(Means::List(values_of(*x))), key(Means::List(values_of(*y))))),
    decreases *x, *y,
)]
fn stand_lists(x: &Vec<Value>, y: &Vec<Value>) -> Ordering {
    proof_decl! {
        let ghost first = key(Means::List(values_of(*x)));
        let ghost second = key(Means::List(values_of(*y)))->List_0;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= x@.len(),
            i <= y@.len(),
            x@.len() != 1,
            y@.len() != 1,
            first == key(Means::List(values_of(*x))),
            second == key(Means::List(values_of(*y)))->List_0,
            key_lists(first, second, 0) == key_lists(first, second, i as nat),
        decreases x@.len() - i,
    ))]
    while i < x.len() && i < y.len() {
        proof! {
            assert(first->List_0[i as int] == key(values_of(*x)[i as int]));
            assert(second[i as int] == key(values_of(*y)[i as int]));
        }
        let here = stand(&x[i], &y[i]);
        if !matches!(here, Ordering::Equal) {
            return here;
        }
        i += 1;
    }
    lengths(x.len(), y.len())
}

/// Two maps.
#[verus_spec(r =>
    ensures
        r == ordering(keys(key(Means::Map(record_of(*x))), key(Means::Map(record_of(*y))))),
    decreases *x, *y,
)]
fn stand_maps(x: &Vec<(String, Value)>, y: &Vec<(String, Value)>) -> Ordering {
    proof_decl! {
        let ghost first = key(Means::Map(record_of(*x)));
        let ghost second = key(Means::Map(record_of(*y)))->Map_0;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= x@.len(),
            i <= y@.len(),
            first == key(Means::Map(record_of(*x))),
            second == key(Means::Map(record_of(*y)))->Map_0,
            key_maps(first, second, 0) == key_maps(first, second, i as nat),
        decreases x@.len() - i,
    ))]
    while i < x.len() && i < y.len() {
        proof! {
            assert(first->Map_0[i as int] == (x@[i as int].0@, key(record_of(*x)[i as int].1)));
            assert(second[i as int] == (y@[i as int].0@, key(record_of(*y)[i as int].1)));
        }
        let names = compare(x[i].0.as_str(), y[i].0.as_str());
        if !matches!(names, Ordering::Equal) {
            return names;
        }
        let here = stand(&x[i].1, &y[i].1);
        if !matches!(here, Ordering::Equal) {
            return here;
        }
        i += 1;
    }
    lengths(x.len(), y.len())
}

/// "`false` before `true`."
#[verus_spec(r =>
    ensures
        r == if of { 1int } else { 0int },
)]
fn as_number(of: bool) -> i64 {
    if of { 1 } else { 0 }
}

/// How two lengths stand.
#[verus_spec(r =>
    ensures
        r == ordering(numbers(a as int, b as int)),
)]
pub(crate) fn lengths(a: usize, b: usize) -> Ordering {
    a.cmp(&b)
}

/// Whether two values are one as keys: numbers by value, and a list of one as
/// what it holds.
#[verus_spec(r =>
    ensures
        r == (key_of(*a) == key_of(*b)),
)]
pub fn same_key(a: &Value, b: &Value) -> bool {
    proof! { lemma_keys(key_of(*a), key_of(*b)); }
    matches!(stand(a, b), Ordering::Equal)
}

/// Whether two rows are one as keys.
#[verus_spec(r =>
    ensures
        r == (key(Means::Map(record_of(*a))) == key(Means::Map(record_of(*b)))),
)]
pub(crate) fn same_row(a: &Vec<(String, Value)>, b: &Vec<(String, Value)>) -> bool {
    proof! { lemma_keys(key(Means::Map(record_of(*a))), key(Means::Map(record_of(*b)))); }
    matches!(stand_maps(a, b), Ordering::Equal)
}
