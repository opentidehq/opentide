//! The least and the greatest of the numbers a field holds: `min()` and `max()`. The module's
//! aggregate reads the values in an order that the engine picks for it, and the meaning in the
//! order of the node; the least and the greatest are the same number in both, though not
//! always the same value (a whole number and the double that equals it are two values, one key).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{extreme, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Value, key, keys, numbers};
use vstd::prelude::*;

verus! {

/// The number that a key is.
pub open spec fn num(k: Key) -> int {
    match k {
        Key::Number(n) => n,
        _ => 0,
    }
}

/// The values of some places, in an order.
pub open spec fn through(order: Seq<int>, base: Seq<Value>) -> Seq<Value> {
    order.map_values(|i: int| base[i])
}

/// Whether every value has a number for its key.
pub open spec fn all_numbers(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> key(#[trigger] xs[i]) is Number
}

/// Whether a value is a whole number, a double or none.
pub open spec fn a_number(v: Value) -> bool {
    v is Int || v is Real || v is Missing
}

/// What the order of two keys that are numbers is.
proof fn lemma_keys_numbers(a: int, b: int)
    ensures
        keys(Key::Number(a), Key::Number(b)) == numbers(a, b),
{
    reveal_with_fuel(keys, 2);
}

/// The least or the greatest of numbers is one of them, and no other is further.
pub proof fn lemma_extreme_best(xs: Seq<Value>, g: bool)
    requires
        all_numbers(xs),
        xs.len() > 0,
    ensures
        xs.contains(extreme(xs, g)),
        key(extreme(xs, g)) is Number,
        forall|i: int|
            0 <= i < xs.len() ==> if g {
                num(key(#[trigger] xs[i])) <= num(key(extreme(xs, g)))
            } else {
                num(key(xs[i])) >= num(key(extreme(xs, g)))
            },
    decreases xs.len(),
{
    reveal_with_fuel(extreme, 2);
    if xs.len() == 1 {
        assert(xs[0] == extreme(xs, g));
        assert(xs.contains(xs[0]));
    } else {
        let rest = xs.drop_last();
        assert(all_numbers(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies key(#[trigger] rest[i]) is Number by {
                assert(rest[i] == xs[i]);
            }
        }
        lemma_extreme_best(rest, g);
        let best = extreme(rest, g);
        let last = xs.last();
        assert(key(last) is Number) by {
            assert(xs[xs.len() - 1] == last);
        }
        assert(rest.contains(best));
        let (a, b) = (num(key(last)), num(key(best)));
        lemma_keys_numbers(a, b);
        let stands = keys(key(last), key(best));
        assert(stands == numbers(a, b));
        let r = extreme(xs, g);
        assert(r == if (g && stands is After) || (!g && stands is Before) {
            last
        } else {
            best
        });
        assert forall|i: int| 0 <= i < xs.len() implies if g {
            num(key(#[trigger] xs[i])) <= num(key(r))
        } else {
            num(key(xs[i])) >= num(key(r))
        } by {
            if i < rest.len() {
                assert(rest[i] == xs[i]);
            } else {
                assert(xs[i] == last);
            }
        }
        if r == last {
            assert(xs.contains(last)) by {
                assert(xs[xs.len() - 1] == last);
            }
        } else {
            assert(r == best);
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == best;
            assert(xs[k] == best);
        }
    }
}

/// The same numbers, in whatever order, have one least and one greatest.
pub proof fn lemma_extreme_same_items(xs: Seq<Value>, ys: Seq<Value>, g: bool)
    requires
        all_numbers(xs),
        all_numbers(ys),
        forall|v: Value| xs.contains(v) <==> ys.contains(v),
    ensures
        key(extreme(xs, g)) == key(extreme(ys, g)),
{
    if xs.len() == 0 {
        assert(ys.len() == 0) by {
            if ys.len() > 0 {
                assert(ys.contains(ys[0]));
                assert(xs.contains(ys[0]));
            }
        }
        reveal_with_fuel(extreme, 1);
    } else {
        assert(ys.len() > 0) by {
            assert(xs.contains(xs[0]));
            assert(ys.contains(xs[0]));
        }
        lemma_extreme_best(xs, g);
        lemma_extreme_best(ys, g);
        let (r, s) = (extreme(xs, g), extreme(ys, g));
        assert(ys.contains(r));
        assert(xs.contains(s));
        let i = choose|i: int| 0 <= i < ys.len() && ys[i] == r;
        let j = choose|j: int| 0 <= j < xs.len() && xs[j] == s;
        assert(num(key(r)) == num(key(s)));
    }
}

/// Values whose keys are those of other values, one by one, have the least and the
/// greatest of the same key.
pub proof fn lemma_extreme_by_keys(xs: Seq<Value>, ys: Seq<Value>, g: bool)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> key(#[trigger] xs[i]) == key(ys[i]),
    ensures
        key(extreme(xs, g)) == key(extreme(ys, g)),
    decreases xs.len(),
{
    reveal_with_fuel(extreme, 2);
    if xs.len() >= 2 {
        let (rest, more) = (xs.drop_last(), ys.drop_last());
        assert forall|i: int| 0 <= i < rest.len() implies key(#[trigger] rest[i]) == key(
            more[i],
        ) by {
            assert(rest[i] == xs[i] && more[i] == ys[i]);
        }
        lemma_extreme_by_keys(rest, more, g);
        assert(key(xs.last()) == key(ys.last())) by {
            assert(xs[xs.len() - 1] == xs.last() && ys[ys.len() - 1] == ys.last());
        }
    } else if xs.len() == 1 {
        assert(key(xs[0]) == key(ys[0]));
    }
}

/// An order of all rows has each of them.
// algebra: replace with `algebra::orders::lemma_is_order` once PR 5 is in
pub proof fn lemma_order_covers(order: Seq<int>, len: nat, x: int)
    requires
        is_order(order, len),
        0 <= x < len,
    ensures
        order.contains(x),
{
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, len as int);
    vstd::set_lib::lemma_int_range(0, len as int);
    assert forall|y: int| order.to_set().contains(y) implies all.contains(y) by {
        let k = choose|k: int| 0 <= k < order.len() && order[k] == y;
        assert(0 <= order[k] < len);
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), all);
    assert(order.to_set().contains(x));
}

/// What a filter leaves of a sequence has what is in the sequence and meets the test.
proof fn lemma_filter_has<A>(s: Seq<A>, p: spec_fn(A) -> bool, x: A)
    ensures
        s.filter(p).contains(x) <==> s.contains(x) && p(x),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        let last = s.last();
        lemma_filter_has(rest, p, x);
        assert(s.contains(x) <==> rest.contains(x) || x == last) by {
            if s.contains(x) {
                let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                if i < s.len() - 1 {
                    assert(rest[i] == x);
                }
            }
            if rest.contains(x) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
                assert(s[i] == x);
            }
            if x == last {
                assert(s[s.len() - 1] == x);
            }
        }
        let before = rest.filter(p);
        if p(last) {
            assert(s.filter(p) =~= before.push(last));
            assert(s.filter(p).contains(x) <==> before.contains(x) || x == last) by {
                if s.filter(p).contains(x) {
                    let i = choose|i: int| 0 <= i < s.filter(p).len() && s.filter(p)[i] == x;
                    if i < before.len() {
                        assert(before[i] == x);
                    }
                }
                if before.contains(x) {
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
                    assert(s.filter(p)[i] == x);
                }
                if x == last {
                    assert(s.filter(p)[before.len() as int] == x);
                }
            }
        } else {
            assert(s.filter(p) =~= before);
        }
    }
}

/// The values of some places, in an order, that are present: those of any place of the
/// table, whatever the order.
pub proof fn lemma_present_has(order: Seq<int>, base: Seq<Value>, x: Value)
    requires
        is_order(order, base.len()),
    ensures
        present(through(order, base)).contains(x) <==> !(x is Missing) && exists|
            j: int,
        | 0 <= j < base.len() && base[j] == x,
{
    let mapped = through(order, base);
    lemma_filter_has(mapped, |v: Value| !(v is Missing), x);
    if mapped.contains(x) {
        let k = choose|k: int| 0 <= k < mapped.len() && mapped[k] == x;
        assert(0 <= order[k] < base.len());
        assert(base[order[k]] == x);
    }
    if exists|j: int| 0 <= j < base.len() && base[j] == x {
        let j = choose|j: int| 0 <= j < base.len() && base[j] == x;
        assert(order.contains(j)) by {
            lemma_order_covers(order, base.len(), j);
        }
        let k = choose|k: int| 0 <= k < order.len() && order[k] == j;
        assert(mapped[k] == x);
    }
}

/// The least and the greatest of the numbers that some values are do not depend on the
/// order in which they are read.
pub proof fn lemma_extreme_orders(base: Seq<Value>, a: Seq<int>, b: Seq<int>, g: bool)
    requires
        is_order(a, base.len()),
        is_order(b, base.len()),
        forall|j: int| 0 <= j < base.len() && !(base[j] is Missing) ==> key(#[trigger] base[j]) is Number,
    ensures
        key(extreme(present(through(a, base)), g)) == key(
            extreme(present(through(b, base)), g),
        ),
{
    let (xs, ys) = (present(through(a, base)), present(through(b, base)));
    assert(all_numbers(xs)) by {
        assert forall|i: int| 0 <= i < xs.len() implies key(#[trigger] xs[i]) is Number by {
            assert(xs.contains(xs[i]));
            lemma_present_has(a, base, xs[i]);
            let j = choose|j: int| 0 <= j < base.len() && base[j] == xs[i];
        }
    }
    assert(all_numbers(ys)) by {
        assert forall|i: int| 0 <= i < ys.len() implies key(#[trigger] ys[i]) is Number by {
            assert(ys.contains(ys[i]));
            lemma_present_has(b, base, ys[i]);
            let j = choose|j: int| 0 <= j < base.len() && base[j] == ys[i];
        }
    }
    assert forall|v: Value| xs.contains(v) <==> ys.contains(v) by {
        lemma_present_has(a, base, v);
        lemma_present_has(b, base, v);
    }
    lemma_extreme_same_items(xs, ys, g);
}

/// What is present of two series of values with the same keys, and the same places that are
/// none, has the same keys.
pub proof fn lemma_present_keys(order: Seq<int>, base: Seq<Value>, other: Seq<Value>)
    requires
        forall|j: int| 0 <= j < order.len() ==> 0 <= #[trigger] order[j] < base.len(),
        base.len() == other.len(),
        forall|j: int|
            0 <= j < base.len() ==> (base[j] is Missing) == (#[trigger] other[j] is Missing),
        forall|j: int|
            0 <= j < base.len() && !(base[j] is Missing) ==> key(#[trigger] base[j]) == key(
                other[j],
            ),
    ensures
        present(through(order, base)).len() == present(through(order, other)).len(),
        forall|k: int|
            0 <= k < present(through(order, base)).len() ==> key(
                #[trigger] present(through(order, base))[k],
            ) == key(present(through(order, other))[k]),
    decreases order.len(),
{
    reveal(Seq::filter);
    let (m, n) = (through(order, base), through(order, other));
    if order.len() > 0 {
        let rest = order.drop_last();
        assert forall|j: int| 0 <= j < rest.len() implies 0 <= #[trigger] rest[j] < base.len() by {
            assert(rest[j] == order[j]);
        }
        lemma_present_keys(rest, base, other);
        assert(m.drop_last() =~= through(rest, base));
        assert(n.drop_last() =~= through(rest, other));
        let (u, w) = (present(m.drop_last()), present(n.drop_last()));
        let at = order.last();
        assert(order[order.len() - 1] == at);
        assert(m.last() == base[at] && n.last() == other[at]);
        assert(0 <= at < base.len());
        if !(m.last() is Missing) {
            assert(!(n.last() is Missing));
            assert(present(m) =~= u.push(m.last()));
            assert(present(n) =~= w.push(n.last()));
            assert forall|k: int| 0 <= k < present(m).len() implies key(
                #[trigger] present(m)[k],
            ) == key(present(n)[k]) by {
                if k < u.len() {
                    assert(present(m)[k] == u[k] && present(n)[k] == w[k]);
                }
            }
        } else {
            assert(n.last() is Missing);
            assert(present(m) =~= u);
            assert(present(n) =~= w);
        }
    }
}

} // verus!
