//! The order of keys is one that a sort and a binary search can go by
//! (specs/mir.md, "Values" and "Keys, order and frames").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Text, key, key_lists, key_maps, keys, numbers, rank, texts, turned,
};

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::stand::{lengths, stand};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

verus! {

/// Whether `ac` is how a stands to c, when `ab` and `bc` are how a stands to b
/// and b to c.
pub open(crate) spec fn chained(ab: Order, bc: Order, ac: Order) -> bool {
    &&& ab is Tied ==> ac == bc
    &&& bc is Tied ==> ac == ab
    &&& ab == bc ==> ac == ab
}

/// Texts turn round.
pub(crate) proof fn lemma_texts_turn(a: Text, b: Text)
    ensures
        texts(b, a) == turned(texts(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts_turn(a.skip(1), b.skip(1));
    }
}

/// Texts chain.
pub(crate) proof fn lemma_texts_chain(a: Text, b: Text, c: Text)
    ensures
        chained(texts(a, b), texts(b, c), texts(a, c)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        lemma_texts_chain(a.skip(1), b.skip(1), c.skip(1));
    }
}

/// Keys turn round.
pub(crate) proof fn lemma_turn(a: Key, b: Key)
    ensures
        keys(b, a) == turned(keys(a, b)),
    decreases a, 1nat, 0nat,
{
    match (a, b) {
        (Key::Str(x), Key::Str(y)) => lemma_texts_turn(x, y),
        (Key::List(_), Key::List(_)) => lemma_lists_turn(a, b, 0),
        (Key::Map(_), Key::Map(_)) => lemma_maps_turn(a, b, 0),
        _ => {},
    }
}

/// So do lists, from a place on.
proof fn lemma_lists_turn(a: Key, b: Key, i: nat)
    requires
        a is List,
        b is List,
    ensures
        key_lists(b, a->List_0, i) == turned(key_lists(a, b->List_0, i)),
    decreases a, 0nat, b->List_0.len() - i,
{
    let (x, y) = (a->List_0, b->List_0);
    if i < x.len() && i < y.len() {
        lemma_turn(x[i as int], y[i as int]);
        lemma_lists_turn(a, b, i + 1);
    }
}

/// And maps.
proof fn lemma_maps_turn(a: Key, b: Key, i: nat)
    requires
        a is Map,
        b is Map,
    ensures
        key_maps(b, a->Map_0, i) == turned(key_maps(a, b->Map_0, i)),
    decreases a, 0nat, b->Map_0.len() - i,
{
    let (x, y) = (a->Map_0, b->Map_0);
    if i < x.len() && i < y.len() {
        lemma_texts_turn(x[i as int].0, y[i as int].0);
        lemma_turn(x[i as int].1, y[i as int].1);
        lemma_maps_turn(a, b, i + 1);
    }
}

/// Keys chain: what is before what is before a key is before it.
pub(crate) proof fn lemma_chain(a: Key, b: Key, c: Key)
    ensures
        chained(keys(a, b), keys(b, c), keys(a, c)),
    decreases a, 1nat, 0nat,
{
    match (a, b, c) {
        (Key::Str(x), Key::Str(y), Key::Str(z)) => lemma_texts_chain(x, y, z),
        (Key::List(_), Key::List(_), Key::List(_)) => lemma_lists_chain(a, b, c, 0),
        (Key::Map(_), Key::Map(_), Key::Map(_)) => lemma_maps_chain(a, b, c, 0),
        _ => {
            lemma_keys(a, b);
            lemma_keys(b, c);
        },
    }
}

/// So do lists, from a place on.
proof fn lemma_lists_chain(a: Key, b: Key, c: Key, i: nat)
    requires
        a is List,
        b is List,
        c is List,
    ensures
        chained(key_lists(a, b->List_0, i), key_lists(b, c->List_0, i), key_lists(a, c->List_0, i)),
    decreases a, 0nat, a->List_0.len() - i,
{
    let (x, y, z) = (a->List_0, b->List_0, c->List_0);
    if i < x.len() && i < y.len() && i < z.len() {
        lemma_chain(x[i as int], y[i as int], z[i as int]);
        lemma_lists_chain(a, b, c, i + 1);
    }
}

/// And maps.
proof fn lemma_maps_chain(a: Key, b: Key, c: Key, i: nat)
    requires
        a is Map,
        b is Map,
        c is Map,
    ensures
        chained(key_maps(a, b->Map_0, i), key_maps(b, c->Map_0, i), key_maps(a, c->Map_0, i)),
    decreases a, 0nat, a->Map_0.len() - i,
{
    let (x, y, z) = (a->Map_0, b->Map_0, c->Map_0);
    if i < x.len() && i < y.len() && i < z.len() {
        lemma_texts_chain(x[i as int].0, y[i as int].0, z[i as int].0);
        lemma_chain(x[i as int].1, y[i as int].1, z[i as int].1);
        lemma_maps_chain(a, b, c, i + 1);
    }
}

/// Some values as one key: the list of theirs.
pub open(crate) spec fn whole(of: Vec<Value>) -> Key {
    Key::List(as_keys(values_of(of)))
}

/// They are one key when their values are.
pub(crate) proof fn lemma_whole(a: Vec<Value>, b: Vec<Value>)
    ensures
        whole(a) == whole(b) <==> as_keys(values_of(a)) == as_keys(values_of(b)),
{
}

} // verus!

/// How the values of two keys stand, value by value.
#[verus_spec(r =>
    ensures
        r == ordering(keys(whole(*a), whole(*b))),
)]
pub(crate) fn stand_keys(a: &Vec<Value>, b: &Vec<Value>) -> Ordering {
    proof_decl! {
        let ghost first = whole(*a);
        let ghost second = as_keys(values_of(*b));
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            i <= b@.len(),
            first == whole(*a),
            second == as_keys(values_of(*b)),
            key_lists(first, second, 0) == key_lists(first, second, i as nat),
        decreases a@.len() - i,
    ))]
    while i < a.len() && i < b.len() {
        proof! {
            assert(first->List_0[i as int] == key(value_of(a@[i as int])));
            assert(second[i as int] == key(value_of(b@[i as int])));
        }
        let here = stand(&a[i], &b[i]);
        if !matches!(here, Ordering::Equal) {
            return here;
        }
        i += 1;
    }
    lengths(a.len(), b.len())
}
