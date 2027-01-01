//! Every row of a `sequence` has its turn: it stands in the one order of all of
//! them (specs/mir.md, "`sequence`"), however the engine picks among ties.
use vstd::prelude::*;

use opentide_semantics::env::{Env, Site, is_order, picked, shuffled};
use opentide_semantics::function::{placed, sorted};
use opentide_semantics::sequence::{Entry, once_each};
use opentide_semantics::value::Order;

verus! {

/// Whether some row is this one.
pub open(crate) spec fn is_among(all: Seq<Entry>, one: Entry) -> bool {
    exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).who == one.who
}

/// An item put in its place leaves the others there.
proof fn lemma_placed_has<T>(items: Seq<T>, x: T, by: spec_fn(T, T) -> Order, one: T)
    requires
        items.contains(one) || x == one,
    ensures
        placed(items, x, by).contains(one),
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        let less = placed(items.drop_last(), x, by);
        let all = less.push(items.last());
        if items.last() == one {
            assert(all[less.len() as int] == one);
        } else {
            if items.contains(one) {
                let i = choose|i: int| 0 <= i < items.len() && items[i] == one;
                assert(items.drop_last()[i] == one);
            }
            lemma_placed_has(items.drop_last(), x, by, one);
            let i = choose|i: int| 0 <= i < less.len() && less[i] == one;
            assert(all[i] == one);
        }
    } else {
        let all = items.push(x);
        if x == one {
            assert(all[items.len() as int] == one);
        } else {
            let i = choose|i: int| 0 <= i < items.len() && items[i] == one;
            assert(all[i] == one);
        }
    }
}

/// Items in order are all there.
pub(crate) proof fn lemma_sorted_has<T>(items: Seq<T>, by: spec_fn(T, T) -> Order, one: T)
    requires
        items.contains(one),
    ensures
        sorted(items, by).contains(one),
    decreases items.len(),
{
    let i = choose|i: int| 0 <= i < items.len() && items[i] == one;
    if i < items.len() - 1 {
        assert(items.drop_last()[i] == one);
        lemma_sorted_has(items.drop_last(), by, one);
    }
    lemma_placed_has(sorted(items.drop_last(), by), items.last(), by, one);
}

/// The numbers below `n`, each once, are all of them.
proof fn lemma_order_has(s: Seq<int>, n: nat, one: int)
    requires
        is_order(s, n),
        0 <= one < n,
    ensures
        s.contains(one),
{
    let below = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(s.no_duplicates());
    s.unique_seq_to_set();
    assert(s.to_set().subset_of(below)) by {
        assert forall|x: int| s.to_set().contains(x) implies #[trigger] below.contains(x) by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(0 <= s[i] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(s.to_set(), below);
    assert(s.to_set().contains(one));
}

/// Items in an order that the engine picks are all there.
proof fn lemma_shuffled_has<T>(e: Env, site: Site, items: Seq<T>, one: T)
    requires
        items.contains(one),
    ensures
        shuffled(e, site, items).contains(one),
{
    let n = items.len();
    let i = choose|i: int| 0 <= i < items.len() && items[i] == one;
    let s = picked(e, site, n);
    assert(is_order(s, n));
    lemma_order_has(s, n, i);
    let k = choose|k: int| 0 <= k < s.len() && s[k] == i;
    assert(shuffled(e, site, items)[k] == one);
}

/// Of rows each once, each is there.
proof fn lemma_once_has(rows: Seq<Entry>, i: int)
    requires
        0 <= i < rows.len(),
    ensures
        is_among(once_each(rows), rows[i]),
    decreases rows.len(),
{
    let before = once_each(rows.drop_last());
    let all = once_each(rows);
    if i < rows.len() - 1 {
        lemma_once_has(rows.drop_last(), i);
        assert(rows.drop_last()[i] == rows[i]);
        let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k]).who == rows[i].who;
        assert(all[k] == before[k]);
    } else if !(exists|k: int|
        0 <= k < before.len() && (#[trigger] before[k]).who == rows.last().who) {
        assert(all[before.len() as int] == rows.last());
    }
}

/// Every row is in the one order of all.
pub(crate) proof fn lemma_all_among(
    e: Env,
    site: Site,
    rows: Seq<Entry>,
    from: spec_fn(Entry, Entry) -> Order,
    by: spec_fn(Entry, Entry) -> Order,
)
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> is_among(
                sorted(shuffled(e, site, sorted(once_each(rows), from)), by),
                #[trigger] rows[i],
            ),
{
    let once = once_each(rows);
    let mixed = shuffled(e, site, sorted(once, from));
    assert forall|i: int| 0 <= i < rows.len() implies is_among(
        sorted(mixed, by),
        #[trigger] rows[i],
    ) by {
        lemma_once_has(rows, i);
        let k = choose|k: int| 0 <= k < once.len() && (#[trigger] once[k]).who == rows[i].who;
        assert(once.contains(once[k]));
        lemma_sorted_has(once, from, once[k]);
        lemma_shuffled_has(e, site, sorted(once, from), once[k]);
        lemma_sorted_has(mixed, by, once[k]);
        let all = sorted(mixed, by);
        let j = choose|j: int| 0 <= j < all.len() && all[j] == once[k];
        assert(all[j].who == rows[i].who);
    }
}

} // verus!
