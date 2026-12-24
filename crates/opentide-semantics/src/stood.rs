//! The order of keys (specs/mir.md, "Values"): two are tied only when they are
//! one.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::records::lemma_texts;
use crate::value::{Key, Text};
#[cfg(verus_keep_ghost)]
use crate::value::{key_lists, key_maps, keys};

verus! {

/// Two keys are tied exactly when they are the same.
pub proof fn lemma_keys(a: Key, b: Key)
    ensures
        keys(a, b) is Tied <==> a == b,
    decreases a, 1nat, 0nat,
{
    match (a, b) {
        (Key::Str(x), Key::Str(y)) => lemma_texts(x, y),
        (Key::List(x), Key::List(y)) => {
            lemma_key_lists(a, y, 0);
            assert(x =~= y <==> a == b);
        },
        (Key::Map(x), Key::Map(y)) => {
            lemma_key_maps(a, y, 0);
            assert(x =~= y <==> a == b);
        },
        _ => {},
    }
}

/// Two lists are tied when they are as long and the same from there on.
proof fn lemma_key_lists(a: Key, y: Seq<Key>, i: nat)
    requires
        a is List,
    ensures
        key_lists(a, y, i) is Tied <==> {
            &&& a->List_0.len() == y.len()
            &&& forall|k: int| i <= k < y.len() ==> #[trigger] a->List_0[k] == y[k]
        },
    decreases a, 0nat, y.len() - i,
{
    let x = a->List_0;
    if i < x.len() && i < y.len() {
        lemma_keys(x[i as int], y[i as int]);
        lemma_key_lists(a, y, i + 1);
    }
}

/// So are two maps.
proof fn lemma_key_maps(a: Key, y: Seq<(Text, Key)>, i: nat)
    requires
        a is Map,
    ensures
        key_maps(a, y, i) is Tied <==> {
            &&& a->Map_0.len() == y.len()
            &&& forall|k: int| i <= k < y.len() ==> #[trigger] a->Map_0[k] == y[k]
        },
    decreases a, 0nat, y.len() - i,
{
    let x = a->Map_0;
    if i < x.len() && i < y.len() {
        lemma_texts(x[i as int].0, y[i as int].0);
        lemma_keys(x[i as int].1, y[i as int].1);
        lemma_key_maps(a, y, i + 1);
    }
}

} // verus!
