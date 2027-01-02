//! The values that a `summarize` reads are parts of its stage, so a walk of them ends: a
//! `toscalar` in one has stages of its own (#5243).
//!
//! Verus: proved in #6154
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::picked::picked_values;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{item_value, values_in};
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{Said, read_of, said, tested};
#[cfg(verus_keep_ghost)]
use crate::kql::picked::pick_of;
#[cfg(verus_keep_ghost)]
use crate::kql::tree::{Argument, Does, Expr, Gives, Item, Says, Stage};

verus! {

/// Whether the first is a part of the second, however deep.
pub(in crate::kql) open spec fn is_part<A, B>(part: A, of: B) -> bool {
    is_smaller_than_lexicographic((part,), (of,))
}

/// The items are those of a `summarize`: its keys or its aggregates.
pub(in crate::kql) open spec fn are_items_of(items: Seq<Item>, s: Stage) -> bool {
    s.is matches Does::Summarize(aggs, keys) && (items == aggs@ || items == keys@)
}

/// Whether an item has a value.
pub(in crate::kql) open spec fn has_value(it: Item) -> bool {
    match it.gives {
        Gives::Named(_, Some(_)) | Gives::Unnamed(_) => true,
        _ => false,
    }
}

/// The value of an item is less than the stage.
pub(in crate::kql) proof fn lemma_item_less(s: Stage, items: Seq<Item>, i: int)
    requires
        are_items_of(items, s),
        0 <= i < items.len(),
        has_value(items[i]),
    ensures
        is_part(item_value(items[i]), s),
{
    if let Does::Summarize(aggs, keys) = s.is {
        assert(is_part(aggs@, s));
        assert(is_part(keys@, s));
        assert(is_part(items[i], items));
        match items[i].gives {
            Gives::Named(_, Some(e)) => {
                assert(is_part(e, items[i]));
            },
            Gives::Unnamed(e) => {
                assert(is_part(e, items[i]));
            },
            _ => {},
        }
    }
}

/// An argument of a call is less than the call.
pub(in crate::kql) proof fn lemma_argument_less(e: Expr, i: int)
    requires
        e.says matches Says::Call(c) && 0 <= i < c.args@.len(),
    ensures
        e.says matches Says::Call(c) && is_part(c.args@[i], e),
        e.says matches Says::Call(c) && (c.args@[i] matches Argument::Of(x) ==> is_part(x, e)),
{
    if let Says::Call(c) = e.says {
        assert(is_part(c.args@, e));
        assert(is_part(c.args@[i], c.args@));
    }
}

/// So are an aggregate's test and its value.
pub(in crate::kql) proof fn lemma_asks_less(e: Expr)
    ensures
        tested(e) matches Some(x) ==> is_part(x, e),
        read_of(e) matches Some(x) ==> is_part(x, e),
{
    if said(e) is Some {
        if let Says::Call(c) = e.says {
            assert forall|i: int| 0 <= i < c.args@.len() implies (
            #[trigger] c.args@[i] matches Argument::Of(x) ==> is_part(x, e)) by {
                lemma_argument_less(e, i);
            }
        }
    }
}

/// Whether what an aggregate asks is read of parts of the stage.
pub(in crate::kql) open spec fn asks_within(of: Said, s: Stage) -> bool {
    &&& of.test matches Some(x) ==> is_part(x, s)
    &&& of.value matches Some(x) ==> is_part(x, s)
}

/// An item that is an aggregate asks parts of its stage.
pub(in crate::kql) proof fn lemma_asks_within(s: Stage, aggs: Seq<Item>, i: int)
    requires
        are_items_of(aggs, s),
        0 <= i < aggs.len(),
        has_value(aggs[i]),
        said(item_value(aggs[i])) is Some,
    ensures
        asks_within(said(item_value(aggs[i]))->0, s),
{
    lemma_item_less(s, aggs, i);
    lemma_asks_less(item_value(aggs[i]));
}

/// And what a picked row is found by.
pub(in crate::kql) proof fn lemma_picked_less(
    s: Stage,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    at: int,
    i: int,
)
    requires
        are_items_of(keys, s),
        are_items_of(aggs, s),
        0 <= at < aggs.len(),
        pick_of(aggs[at]) is Some,
        forall|k: int| 0 <= k < keys.len() ==> has_value(#[trigger] keys[k]),
        0 <= i < picked_values(keys, seq![aggs[at]]).len(),
    ensures
        is_part(picked_values(keys, seq![aggs[at]])[i], s),
{
    if i < keys.len() {
        lemma_item_less(s, keys, i);
        assert(values_in(keys)[i] == item_value(keys[i]));
    } else {
        lemma_item_less(s, aggs, at);
        lemma_argument_less(item_value(aggs[at]), 0);
    }
}

/// And the key that `top` orders by.
pub(in crate::kql) proof fn lemma_key_less(s: Stage)
    ensures
        s.is matches Does::Top(_, sorts) ==> forall|j: int|
            0 <= j < sorts@.len() ==> ((#[trigger] sorts@[j]).by matches Some(e) ==> is_part(e, s)),
        s.is matches Does::Sort(sorts) ==> forall|j: int|
            0 <= j < sorts@.len() ==> ((#[trigger] sorts@[j]).by matches Some(e) ==> is_part(e, s)),
{
    if let Does::Top(_, sorts) = s.is {
        assert(is_part(sorts, s));
        assert forall|j: int| 0 <= j < sorts@.len() implies ((#[trigger] sorts@[j]).by matches Some(
            e,
        ) ==> is_part(e, s)) by {
            vstd::seq::lemma_seq_index_decreases(sorts@, j);
            assert(is_part(sorts@[j], s));
            assert(is_part(sorts@[j].by, s));
        }
    }
    if let Does::Sort(sorts) = s.is {
        assert(is_part(sorts, s));
        assert forall|j: int| 0 <= j < sorts@.len() implies ((#[trigger] sorts@[j]).by matches Some(
            e,
        ) ==> is_part(e, s)) by {
            vstd::seq::lemma_seq_index_decreases(sorts@, j);
            assert(is_part(sorts@[j], s));
            assert(is_part(sorts@[j].by, s));
        }
    }
}

} // verus!
