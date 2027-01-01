//! `window.median` and `window.range`: of which values of the aggregates that the lowering makes
//! of them the pages' are floats.
//!
//! What is proved: the value at half the rank of an odd count of numbers, which `percentile`
//! gives by its nearest method in whatever order it reads them, is as a float the middle one
//! that the pages have ([`lemma_middle`]); and the least and the greatest as floats are the two
//! elements of the pages' range ([`lemma_range`]). Of an even count the pages leave the median
//! open. That `outcome` casts the values to floats, and how it puts the two aggregates of each
//! together, is not proved.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{percentile, summed};
use opentide_semantics::env::Env;
use opentide_semantics::function::{extreme, placed, sorted};
use opentide_semantics::number::{down, fraction};
use opentide_semantics::stood::lemma_keys;
use opentide_semantics::value::{Key, Order, Value, key, keys};
use opentide_semantics::words::Method;
use vstd::prelude::*;
use vstd::relations::{sorted_by, total_ordering};

use super::meaning::stages::outcomes::{as_float, ascending, is_median, is_of};
use super::totals::{
    are_apart, are_operands, are_single, lemma_all_read, lemma_extreme_turned, lemma_names,
    lemma_turned, turned_to,
};
use crate::told::rows::{lemma_key_chain, lemma_key_turn, lemma_placed_slot, slot};

verus! {

/// How two values stand.
pub(crate) open spec fn stand() -> spec_fn(Value, Value) -> Order {
    |a: Value, b: Value| keys(key(a), key(b))
}

/// Whether a key does not stand behind another.
spec fn not_after() -> spec_fn(Key, Key) -> bool {
    |a: Key, b: Key| !(keys(a, b) is After)
}

/// The keys of some values.
spec fn keys_of(xs: Seq<Value>) -> Seq<Key> {
    xs.map_values(|v: Value| key(v))
}

/// That is a total order of the keys.
proof fn lemma_total_order()
    ensures
        total_ordering(not_after()),
{
    let r = not_after();
    assert forall|x: Key| #[trigger] r(x, x) by {
        lemma_keys(x, x);
    }
    assert forall|x: Key, y: Key| #[trigger] r(x, y) && #[trigger] r(y, x) implies x == y by {
        lemma_key_turn(x, y);
        lemma_keys(x, y);
    }
    assert forall|x: Key, y: Key, z: Key| #[trigger] r(x, y) && #[trigger] r(y, z) implies r(
        x,
        z,
    ) by {
        lemma_key_chain(x, y, z);
    }
    assert forall|x: Key, y: Key| #[trigger] r(x, y) || #[trigger] r(y, x) by {
        lemma_key_turn(x, y);
    }
}

/// Sorted values are the same values, and none stands before an earlier one.
proof fn lemma_sorted_values(items: Seq<Value>)
    ensures
        sorted(items, stand()).to_multiset() == items.to_multiset(),
        sorted(items, stand()).len() == items.len(),
        sorted_by(keys_of(sorted(items, stand())), not_after()),
    decreases items.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        lemma_sorted_values(front);
        lemma_total_order();
        let rest = sorted(front, stand());
        lemma_placed_slot(rest, x, stand());
        let k = slot(rest, x, stand());
        let out = sorted(items, stand());
        assert(out == rest.insert(k, x));
        assert(out.remove(k) =~= rest);
        vstd::seq_lib::to_multiset_remove(out, k);
        vstd::seq_lib::to_multiset_build(front, x);
        assert(front.push(x) =~= items);
        out.to_multiset_ensures();
        assert(out.contains(x)) by {
            assert(out[k] == x);
        }
        assert(out.to_multiset() =~= items.to_multiset());
        let (r, was, now) = (not_after(), keys_of(rest), keys_of(out));
        assert forall|i: int, j: int| 0 <= i < j < now.len() implies #[trigger] r(
            now[i],
            now[j],
        ) by {
            if i == k {
                assert(out[j] == rest[j - 1]);
                assert(stand()(rest[j - 1], x) is After);
                lemma_key_turn(key(rest[j - 1]), key(x));
            } else if j == k {
                assert(out[i] == rest[i]);
                assert(!(stand()(rest[k - 1], x) is After));
                assert(r(was[k - 1], key(x)));
                if i < k - 1 {
                    assert(r(was[i], was[k - 1]));
                }
            } else {
                let (a, b) = (
                    if i < k {
                        i
                    } else {
                        i - 1
                    },
                    if j < k {
                        j
                    } else {
                        j - 1
                    },
                );
                assert(out[i] == rest[a] && out[j] == rest[b]);
                assert(r(was[a], was[b]));
            }
        }
    }
}

/// Sorting keeps how many there are.
pub(crate) proof fn lemma_sorted_len(items: Seq<Value>)
    ensures
        sorted(items, |a: Value, b: Value| keys(key(a), key(b))).len() == items.len(),
{
    lemma_sorted_values(items);
    assert((|a: Value, b: Value| keys(key(a), key(b))) =~= stand());
}

/// Values that are one where they stand alike have one order, however they stood.
pub(crate) proof fn lemma_sorted_turned(xs: Seq<Value>, ys: Seq<Value>)
    requires
        xs.to_multiset() == ys.to_multiset(),
        are_apart(xs),
    ensures
        sorted(xs, stand()) == sorted(ys, stand()),
{
    let (a, b) = (sorted(xs, stand()), sorted(ys, stand()));
    lemma_sorted_values(xs);
    lemma_sorted_values(ys);
    lemma_total_order();
    crate::told::pending::order::lemma_map_multiset(a, b, |v: Value| key(v));
    vstd::seq_lib::lemma_sorted_unique(keys_of(a), keys_of(b), not_after());
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    xs.to_multiset_ensures();
    ys.to_multiset_ensures();
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(keys_of(a)[i] == keys_of(b)[i]);
        assert(a.contains(a[i]) && b.contains(b[i]));
        assert(a.to_multiset().count(a[i]) > 0 && b.to_multiset().count(b[i]) > 0);
        assert(xs.to_multiset().count(a[i]) > 0 && xs.to_multiset().count(b[i]) > 0);
        assert(xs.contains(a[i]) && xs.contains(b[i]));
        let m = choose|m: int| 0 <= m < xs.len() && xs[m] == a[i];
        let n = choose|n: int| 0 <= n < xs.len() && xs[n] == b[i];
        assert(key(xs[m]) == key(xs[n]));
    }
    assert(a =~= b);
}

/// The value at half the rank of an odd count of numbers is, as a float, the pages' median.
pub(super) proof fn lemma_middle(xs: Seq<Value>, order: Seq<int>)
    requires
        opentide_semantics::env::is_order(order, xs.len()),
        are_single(xs) && are_operands(xs) && are_apart(xs),
        xs.len() > 0,
    ensures
        ({
            let read = summed(turned_to(xs, order));
            is_median(
                as_float(percentile(sorted(read, stand()), Value::Int(50), Method::Nearest)),
                xs,
            )
        }),
{
    let ys = turned_to(xs, order);
    lemma_all_read(xs, order);
    lemma_turned(xs, order);
    lemma_sorted_turned(xs, ys);
    let all = sorted(ys, stand());
    lemma_sorted_values(xs);
    assert(ascending(xs) == all) by {
        assert(stand() =~= |a: Value, b: Value| keys(key(a), key(b)));
    }
    let n = xs.len() as int;
    if n % 2 == 1 {
        assert(fraction(Value::Int(50)) == (50int, 1int));
        assert(-down(-(50 * n), 100) - 1 == n / 2) by {
            assert(down(-(50 * n), 100) == (-(50 * n)) / 100);
        }
    }
}

/// The least and the greatest of some values are, as floats, the pages' range.
pub(super) proof fn lemma_range(e: Env, search: bool, xs: Seq<Value>, order: Seq<int>)
    requires
        opentide_semantics::env::is_order(order, xs.len()),
        are_apart(xs),
        xs.len() > 0,
    ensures
        ({
            let ys = turned_to(xs, order);
            is_of(
                e,
                search,
                "window.range"@,
                xs,
                false,
                Value::List(seq![as_float(extreme(ys, false)), as_float(extreme(ys, true))]),
            )
        }),
{
    let ys = turned_to(xs, order);
    lemma_names();
    lemma_turned(xs, order);
    lemma_extreme_turned(xs, ys, false);
    lemma_extreme_turned(xs, ys, true);
}

} // verus!
