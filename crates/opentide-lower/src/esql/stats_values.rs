//! What an aggregate reads and gives, whatever order the engine hands it the values in:
//! the counts, the least and the greatest of some values are those of [`stages`](super::stages).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{
    deviation, mean, sort_of, squares, sum, summed, total, variance,
};
use opentide_semantics::env::{Table, is_order};
use opentide_semantics::function::{different, extreme, present};
use opentide_semantics::number::{clocked, fraction, operand};
use opentide_semantics::value::{
    Key, Order, Record, Value, key, keys, lemma_one_is_settled, listed, one, turned,
};
use opentide_semantics::words::{OfOne, Over};
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::seq_lib::group_to_multiset_ensures;

use super::stages::{as_sorted, compared_values, is_extreme, is_sum, read_values, reordered};
use crate::told::groups::each::{elements_of, read_of};
use crate::told::rows::{lemma_key_chain, lemma_key_turn};

verus! {

/// Whether a value is no map, and no list with a null, a list or a map in it, as no field of
/// Elasticsearch gives one: it drops the nulls of an array and flattens what is nested.
pub(super) open spec fn flat(v: Value) -> bool {
    &&& !(v is Map)
    &&& v matches Value::List(items) ==> forall|i: int|
        0 <= i < items.len() ==> !((#[trigger] items[i]) is Missing) && is_plain(items[i])
}

/// The same, and it is no list of nothing, which no column of Elasticsearch holds: a field
/// without a value is missing.
pub(super) open spec fn whole_value(v: Value) -> bool {
    flat(v) && v != Value::List(Seq::empty())
}

/// Whether a value is no list and no map.
pub(super) open spec fn is_plain(v: Value) -> bool {
    !(v is List) && !(v is Map)
}

/// Such a value is one of a column.
pub(super) proof fn lemma_plain_whole(v: Value)
    requires
        is_plain(v),
    ensures
        whole_value(v),
{
}

// The order of the values ----------------------------------------------------------
/// The order of the places without one of them: those after it count one less.
spec fn without_place(p: Seq<int>, j: int) -> Seq<int> {
    Seq::new(
        (p.len() - 1) as nat,
        |i: int|
            if p[i] < j {
                p[i]
            } else {
                p[i] - 1
            },
    )
}

/// The items that an order takes are the same, each as often.
pub(super) proof fn lemma_taken<A>(a: Seq<A>, p: Seq<int>)
    requires
        is_order(p, a.len()),
    ensures
        p.map_values(|i: int| a[i]).to_multiset() == a.to_multiset(),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    let n = a.len();
    let b = p.map_values(|i: int| a[i]);
    if n == 0 {
        assert(b =~= a);
    } else {
        let j = p[n - 1];
        let rest = a.remove(j);
        let q = without_place(p, j);
        assert(is_order(q, (n - 1) as nat)) by {
            assert forall|i: int| 0 <= i < n - 1 implies 0 <= #[trigger] q[i] < n - 1 by {
                assert(p[i] != j);
            }
            assert forall|i: int, k: int| 0 <= i < k < n - 1 implies #[trigger] q[i]
                != #[trigger] q[k] by {
                assert(p[i] != p[k]);
            }
        }
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] b.drop_last()[i] == rest[q[i]] by {
            assert(p[i] != j);
            assert(b[i] == a[p[i]]);
        }
        assert(b.drop_last() =~= q.map_values(|i: int| rest[i]));
        lemma_taken(rest, q);
        assert(b =~= b.drop_last().push(a[j]));
        assert(b.to_multiset() =~= b.drop_last().to_multiset().insert(a[j]));
        assert(rest.to_multiset() =~= a.to_multiset().remove(a[j]));
        assert(a.contains(a[j]));
        assert(b.to_multiset() =~= a.to_multiset());
    }
}

/// Those that are there, each as often as it was.
proof fn lemma_present_counts(s: Seq<Value>)
    ensures
        present(s).to_multiset() == s.to_multiset().filter(|v: Value| !(v is Missing)),
    decreases s.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    reveal(Seq::filter);
    let there = |v: Value| !(v is Missing);
    if s.len() == 0 {
        assert(present(s) =~= s);
        assert(present(s).to_multiset() =~= s.to_multiset().filter(there));
    } else {
        let less = s.drop_last();
        lemma_present_counts(less);
        assert(s =~= less.push(s.last()));
        assert(s.to_multiset() =~= less.to_multiset().insert(s.last()));
        if there(s.last()) {
            assert(present(s) =~= present(less).push(s.last()));
            assert(present(s).to_multiset() =~= present(less).to_multiset().insert(s.last()));
        } else {
            assert(present(s) =~= present(less));
        }
        assert(present(s).to_multiset() =~= s.to_multiset().filter(there));
    }
}

/// The values that are there of some in an order are those that are there, each as often.
pub(super) proof fn lemma_present_taken(all: Seq<Value>, order: Seq<int>)
    requires
        is_order(order, all.len()),
    ensures
        present(order.map_values(|i: int| all[i])).to_multiset() == present(all).to_multiset(),
        present(order.map_values(|i: int| all[i])).len() == present(all).len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    lemma_taken(all, order);
    let taken = order.map_values(|i: int| all[i]);
    lemma_present_counts(taken);
    lemma_present_counts(all);
    assert(present(taken).to_multiset().len() == present(taken).len());
    assert(present(all).to_multiset().len() == present(all).len());
}

// What is read ---------------------------------------------------------------------
/// The elements that are there of two runs of values.
proof fn lemma_present_add(a: Seq<Value>, b: Seq<Value>)
    ensures
        present(a + b) == present(a) + present(b),
    decreases b.len(),
{
    reveal(Seq::filter);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(present(a) + present(b) =~= present(a));
    } else {
        lemma_present_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(present(a + b) =~= present(a) + present(b));
    }
}

/// Values that are all there stay.
proof fn lemma_all_present(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is Missing),
    ensures
        present(of) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert(of.last() == of[of.len() - 1]);
        assert forall|i: int| 0 <= i < of.drop_last().len() implies !((
        #[trigger] of.drop_last()[i]) is Missing) by {
            assert(of[i] == of.drop_last()[i]);
        }
        lemma_all_present(of.drop_last());
        assert(present(of) =~= of);
    } else {
        assert(present(of) =~= of);
    }
}

/// What an aggregate that reads each element has of one value is what the engine reads.
proof fn lemma_present_of_one(v: Value)
    requires
        flat(v),
    ensures
        present(elements_of(true, v)) == if one(v) is Missing {
            Seq::empty()
        } else {
            listed(one(v))
        },
{
    let read = elements_of(true, v);
    match v {
        Value::List(items) => {
            assert forall|i: int| 0 <= i < read.len() implies #[trigger] read[i] == items[i] && !(
            read[i] is Missing) by {
                assert(!(items[i] is List) && !(items[i] is Missing));
            }
            assert(read =~= items);
            lemma_all_present(read);
            if items.len() == 1 {
                assert(!(items[0] is List));
                assert(one(v) == items[0]);
                assert(listed(one(v)) =~= items);
            } else {
                assert(one(v) == v);
            }
        },
        _ => {
            assert(read =~= seq![v]);
            reveal_with_fuel(Seq::filter, 2);
            assert(seq![v].drop_last() =~= Seq::<Value>::empty());
            if v is Missing {
                assert(present(read) =~= Seq::<Value>::empty());
            } else {
                lemma_all_present(read);
            }
        },
    }
}

/// What an aggregate reads of some rows, but for the nulls, is what the engine reads of
/// their values.
pub(super) proof fn lemma_read_rows(
    rows: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    values: Seq<Value>,
)
    requires
        values.len() == members.len(),
        forall|k: int|
            0 <= k < members.len() ==> one(#[trigger] values[k]) == one(
                value(rows[members[k]].row),
            ),
        forall|k: int| 0 <= k < members.len() ==> flat(value(rows[#[trigger] members[k]].row)),
    ensures
        present(read_of(true, rows, members, value)) == read_values(values),
    decreases members.len(),
{
    if members.len() == 0 {
        reveal(Seq::filter);
        assert(present(Seq::<Value>::empty()) =~= Seq::<Value>::empty());
        assert(values =~= Seq::<Value>::empty());
    } else {
        let less = members.drop_last();
        let last = members.len() - 1;
        let before = values.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies one(#[trigger] before[k]) == one(
            value(rows[less[k]].row),
        ) by {
            assert(before[k] == values[k] && less[k] == members[k]);
        }
        assert forall|k: int| 0 <= k < less.len() implies flat(
            value(rows[#[trigger] less[k]].row),
        ) by {
            assert(less[k] == members[k]);
        }
        lemma_read_rows(rows, less, value, before);
        let v = value(rows[members.last()].row);
        assert(members.last() == members[last] && values.last() == values[last]);
        assert(flat(value(rows[members[last]].row)));
        lemma_present_of_one(v);
        lemma_present_add(read_of(true, rows, less, value), elements_of(true, v));
        assert(one(values.last()) == one(v));
    }
}

// The least and the greatest ---------------------------------------------------------
/// The least of some values is one of them, and none is before it.
proof fn lemma_extreme(of: Seq<Value>, greatest: bool)
    requires
        of.len() > 0,
    ensures
        of.contains(extreme(of, greatest)),
        forall|j: int|
            0 <= j < of.len() ==> keys(key(#[trigger] of[j]), key(extreme(of, greatest)))
                != if greatest {
                Order::After
            } else {
                Order::Before
            },
    decreases of.len(),
{
    let best = extreme(of, greatest);
    let past = if greatest {
        Order::After
    } else {
        Order::Before
    };
    if of.len() == 1 {
        assert(of[0] == best);
        lemma_key_turn(key(best), key(best));
    } else {
        let less = of.drop_last();
        let last = of.last();
        assert(last == of[of.len() - 1]);
        lemma_extreme(less, greatest);
        let before = extreme(less, greatest);
        assert forall|x: Value| less.contains(x) implies of.contains(x) by {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == x;
            assert(of[i] == x);
        }
        assert(of.contains(last));
        assert forall|j: int| 0 <= j < of.len() implies keys(key(#[trigger] of[j]), key(best))
            != past by {
            lemma_key_turn(key(best), key(best));
            if j < less.len() {
                assert(less[j] == of[j]);
                assert(keys(key(less[j]), key(before)) != past);
                lemma_key_chain(key(of[j]), key(last), key(before));
                lemma_key_turn(key(of[j]), key(last));
            }
        }
    }
}

/// The least of some values in another order is a least of them: two that are tied may
/// change places.
pub(super) proof fn lemma_extreme_taken(of: Seq<Value>, taken: Seq<Value>, greatest: bool)
    requires
        taken.to_multiset() == of.to_multiset(),
        forall|j: int| 0 <= j < of.len() ==> as_sorted(#[trigger] of[j]) == of[j],
    ensures
        is_extreme(of, greatest, extreme(taken, greatest)),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    assert(taken.len() == of.len()) by {
        assert(taken.to_multiset().len() == taken.len());
        assert(of.to_multiset().len() == of.len());
    }
    if of.len() > 0 {
        lemma_extreme(taken, greatest);
        let v = extreme(taken, greatest);
        assert(taken.to_multiset().count(v) > 0);
        assert(of.contains(v));
        let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
        assert(as_sorted(of[i]) == of[i]);
        assert forall|j: int| 0 <= j < of.len() implies !(compared_values(#[trigger] of[j], v)
            == if greatest {
            Order::After
        } else {
            Order::Before
        }) by {
            assert(of.contains(of[j]));
            assert(of.to_multiset().count(of[j]) > 0);
            assert(taken.contains(of[j]));
            let k = choose|k: int| 0 <= k < taken.len() && taken[k] == of[j];
            assert(as_sorted(of[j]) == of[j]);
            assert(keys(key(taken[k]), key(v)) != if greatest {
                Order::After
            } else {
                Order::Before
            });
        }
        assert(v == of[i]);
    }
}

// Sums -------------------------------------------------------------------------------
/// Whether a value is a number.
pub(super) open spec fn is_number(v: Value) -> bool {
    v is Int || v is Real
}

/// One fraction more in a sum of some.
spec fn plus(a: (int, int), b: (int, int)) -> (int, int) {
    (a.0 * b.1 + b.0 * a.1, a.1 * b.1)
}

/// Which of two is added first changes nothing, not even how the fraction is written.
proof fn lemma_plus_turn(a: (int, int), b: (int, int), c: (int, int))
    ensures
        plus(plus(a, b), c) == plus(plus(a, c), b),
{
    let ((n, d), (m, e), (k, f)) = (a, b, c);
    assert((n * e + m * d) * f == (n * e) * f + (m * d) * f) by (nonlinear_arith);
    assert((n * f + k * d) * e == (n * f) * e + (k * d) * e) by (nonlinear_arith);
    assert((n * e) * f == (n * f) * e) by (nonlinear_arith);
    assert((m * d) * f == m * (d * f)) by (nonlinear_arith);
    assert(k * (d * e) == (k * d) * e) by (nonlinear_arith);
    assert((d * e) * f == (d * f) * e) by (nonlinear_arith);
}

/// The sum of some values is that of all but one and it.
proof fn lemma_sum_less(of: Seq<Value>, j: int)
    requires
        0 <= j < of.len(),
    ensures
        sum(of) == plus(sum(of.remove(j)), fraction(of[j])),
    decreases of.len(),
{
    let last = of.len() - 1;
    if j == last {
        assert(of.remove(j) =~= of.drop_last());
    } else {
        let less = of.drop_last();
        lemma_sum_less(less, j);
        assert(of.remove(j).drop_last() =~= less.remove(j));
        assert(of.remove(j).last() == of.last());
        lemma_plus_turn(sum(less.remove(j)), fraction(of[j]), fraction(of.last()));
    }
}

/// The sum of some values is the same in any order.
proof fn lemma_sum_taken(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        sum(a) == sum(b),
        a.len() == b.len(),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    assert(a.to_multiset().len() == a.len() && b.to_multiset().len() == b.len());
    if a.len() > 0 {
        let x = b.last();
        assert(b[b.len() - 1] == x && b.contains(x));
        assert(a.to_multiset().count(x) > 0);
        assert(a.contains(x));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
        assert(b.remove(b.len() - 1) =~= b.drop_last());
        assert(a.remove(j).to_multiset() =~= a.to_multiset().remove(x));
        assert(b.drop_last().to_multiset() =~= b.to_multiset().remove(x));
        lemma_sum_taken(a.remove(j), b.drop_last());
        lemma_sum_less(a, j);
        assert(sum(b) == plus(sum(b.drop_last()), fraction(x)));
    }
}

/// What a sum is of, of numbers, is those numbers.
proof fn lemma_summed(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> is_number(#[trigger] of[i]),
    ensures
        summed(of) == of,
{
    let read = of.map_values(
        |v: Value|
            match operand(v) {
                Some(v) => v,
                None => Value::Missing,
            },
    );
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] read[i] == of[i] && !(
    read[i] is Missing) by {
        assert(is_number(of[i]));
        assert(one(of[i]) == of[i]);
    }
    assert(read =~= of);
    lemma_all_present(read);
}

/// The sum of the squares of some values is that of all but one and its square.
proof fn lemma_squares_less(of: Seq<Value>, j: int)
    requires
        0 <= j < of.len(),
    ensures
        squares(of) == plus(
            squares(of.remove(j)),
            (fraction(of[j]).0 * fraction(of[j]).0, fraction(of[j]).1 * fraction(of[j]).1),
        ),
    decreases of.len(),
{
    let last = of.len() - 1;
    if j == last {
        assert(of.remove(j) =~= of.drop_last());
    } else {
        let less = of.drop_last();
        lemma_squares_less(less, j);
        assert(of.remove(j).drop_last() =~= less.remove(j));
        assert(of.remove(j).last() == of.last());
        let (m, e) = fraction(of[j]);
        let (n, d) = fraction(of.last());
        lemma_plus_turn(squares(less.remove(j)), (m * m, e * e), (n * n, d * d));
    }
}

/// The sum of the squares of some values is the same in any order.
proof fn lemma_squares_taken(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        squares(a) == squares(b),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    assert(a.to_multiset().len() == a.len() && b.to_multiset().len() == b.len());
    if a.len() > 0 {
        let x = b.last();
        assert(b[b.len() - 1] == x && b.contains(x));
        assert(a.to_multiset().count(x) > 0);
        assert(a.contains(x));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
        assert(b.remove(b.len() - 1) =~= b.drop_last());
        assert(a.remove(j).to_multiset() =~= a.to_multiset().remove(x));
        assert(b.drop_last().to_multiset() =~= b.to_multiset().remove(x));
        lemma_squares_taken(a.remove(j), b.drop_last());
        lemma_squares_less(a, j);
    }
}

/// The sum, the mean and the variance of some numbers in another order are theirs.
pub(super) proof fn lemma_added_taken(of: Seq<Value>, taken: Seq<Value>, whole: bool)
    requires
        taken.to_multiset() == of.to_multiset(),
        forall|j: int| 0 <= j < of.len() ==> (#[trigger] of[j]) is Int || of[j] is Real && !whole,
    ensures
        summed(taken) == taken,
        total(taken) == total(of),
        mean(taken) == mean(of),
        taken.len() == of.len(),
        forall|over: Over, one: OfOne| #[trigger]
            variance(taken, over, one) == variance(of, over, one),
        forall|over: Over, one: OfOne| #[trigger]
            deviation(taken, over, one) == deviation(of, over, one),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    lemma_sum_taken(taken, of);
    lemma_squares_taken(taken, of);
    assert forall|j: int| 0 <= j < taken.len() implies of.contains(#[trigger] taken[j]) by {
        assert(taken.contains(taken[j]));
        assert(taken.to_multiset().count(taken[j]) > 0);
    }
    assert forall|j: int| 0 <= j < of.len() implies taken.contains(#[trigger] of[j]) by {
        assert(of.contains(of[j]));
        assert(of.to_multiset().count(of[j]) > 0);
    }
    assert forall|j: int| 0 <= j < taken.len() implies is_number(#[trigger] taken[j]) by {
        assert(of.contains(taken[j]));
    }
    lemma_summed(taken);
    assert(sort_of(taken) == sort_of(of)) by {
        if forall|j: int| 0 <= j < of.len() ==> (#[trigger] of[j]) is Int {
            assert forall|j: int| 0 <= j < taken.len() implies (#[trigger] taken[j]) is Int by {
                assert(of.contains(taken[j]));
            }
        } else {
            let j = choose|j: int| 0 <= j < of.len() && !((#[trigger] of[j]) is Int);
            assert(taken.contains(of[j]));
            let k = choose|k: int| 0 <= k < taken.len() && taken[k] == of[j];
            assert(!(taken[k] is Int));
            assert forall|i: int| 0 <= i < taken.len() implies !clocked(#[trigger] taken[i]) by {
                assert(is_number(taken[i]));
            }
            assert forall|i: int| 0 <= i < of.len() implies !clocked(#[trigger] of[i]) by {}
        }
    }
}

/// `SUM` is the exact sum, and null past a `long`.
pub(super) proof fn lemma_is_sum(values: Seq<Value>, whole: bool)
    requires
        forall|j: int|
            0 <= j < values.len() ==> (#[trigger] values[j]) is Int || values[j] is Real && !whole,
    ensures
        is_sum(
            values,
            whole,
            if values.len() == 0 {
                Value::Missing
            } else {
                total(values)
            },
        ),
        is_plain(total(values)),
        is_plain(mean(values)),
{
}

// Counts of different values --------------------------------------------------------------
/// The keys of the different ones of some values: each of their keys, once.
pub(super) proof fn lemma_different_keys(of: Seq<Value>)
    ensures
        ({
            let found = different(of).map_values(|v: Value| key(v));
            &&& found.no_duplicates()
            &&& forall|k: Key| #[trigger]
                found.contains(k) <==> of.map_values(|v: Value| key(v)).contains(k)
        }),
    decreases of.len(),
{
    let keyed = |v: Value| key(v);
    if of.len() == 0 {
        assert(of.map_values(keyed) =~= Seq::<Key>::empty());
    } else {
        let (rest, last) = (of.drop_last(), of.last());
        lemma_different_keys(rest);
        let before = different(rest);
        let was = before.map_values(keyed);
        let all = of.map_values(keyed);
        assert(all =~= rest.map_values(keyed).push(key(last)));
        assert(opentide_semantics::test::has_key(before, last) <==> was.contains(key(last))) by {
            if opentide_semantics::test::has_key(before, last) {
                let j = choose|j: int|
                    0 <= j < before.len() && key(#[trigger] before[j]) == key(last);
                assert(was[j] == key(last));
            }
            if was.contains(key(last)) {
                let j = choose|j: int| 0 <= j < was.len() && was[j] == key(last);
                assert(key(before[j]) == key(last));
            }
        }
        let found = different(of).map_values(keyed);
        if !was.contains(key(last)) {
            assert(found =~= was.push(key(last)));
        } else {
            assert(found =~= was);
        }
        assert forall|k: Key| #[trigger] found.contains(k) <==> all.contains(k) by {
            vstd::seq_lib::lemma_seq_contains_after_push(rest.map_values(keyed), key(last), k);
            vstd::seq_lib::lemma_seq_contains_after_push(was, key(last), k);
        }
    }
}

/// A key of some values is one of the same values in another order.
proof fn lemma_key_kept(a: Seq<Value>, b: Seq<Value>, k: Key)
    requires
        a.to_multiset() == b.to_multiset(),
        a.map_values(|v: Value| key(v)).contains(k),
    ensures
        b.map_values(|v: Value| key(v)).contains(k),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    let keyed = |v: Value| key(v);
    let i = choose|i: int| 0 <= i < a.len() && a.map_values(keyed)[i] == k;
    assert(a.contains(a[i]));
    assert(b.to_multiset().count(a[i]) > 0);
    assert(b.contains(a[i]));
    let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
    assert(b.map_values(keyed)[j] == k);
}

/// So many different values are in some of them, whatever their order.
pub(super) proof fn lemma_different_taken(a: Seq<Value>, b: Seq<Value>)
    requires
        b.to_multiset() == a.to_multiset(),
    ensures
        different(a).len() == different(b).len(),
{
    let keyed = |v: Value| key(v);
    lemma_different_keys(a);
    lemma_different_keys(b);
    let (x, y) = (different(a).map_values(keyed), different(b).map_values(keyed));
    assert forall|k: Key| #[trigger] x.contains(k) <==> y.contains(k) by {
        if a.map_values(keyed).contains(k) {
            lemma_key_kept(a, b, k);
        }
        if b.map_values(keyed).contains(k) {
            lemma_key_kept(b, a, k);
        }
    }
    assert(x.to_set() =~= y.to_set());
    x.unique_seq_to_set();
    y.unique_seq_to_set();
}

/// The different ones of some values are among them.
pub(super) proof fn lemma_different_of(of: Seq<Value>)
    ensures
        forall|i: int| 0 <= i < different(of).len() ==> of.contains(#[trigger] different(of)[i]),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_different_of(less);
        assert(of[of.len() - 1] == of.last());
        assert forall|i: int| 0 <= i < different(of).len() implies of.contains(
            #[trigger] different(of)[i],
        ) by {
            if i < different(less).len() {
                assert(different(of)[i] == different(less)[i]);
                assert(less.contains(different(less)[i]));
                let j = choose|j: int| 0 <= j < less.len() && less[j] == different(less)[i];
                assert(of[j] == different(of)[i]);
            }
        }
    }
}

/// Whether a value is at a place of some, or one that is equal to it.
spec fn goes(of: Seq<Value>, v: Value, at: int) -> bool {
    0 <= at < of.len() && key(of[at]) == key(v)
}

/// The different ones of some values in another order are those of the values, in an order
/// that the engine picks, where the ones that are equal are written alike; and none of them
/// is a list.
pub(super) proof fn lemma_values_arranged(of: Seq<Value>, taken: Seq<Value>)
    requires
        taken.to_multiset() == of.to_multiset(),
        forall|a: int, b: int|
            0 <= a < of.len() && 0 <= b < of.len() && key(#[trigger] of[a]) == key(#[trigger] of[b])
                ==> of[a] == of[b],
        forall|a: int| 0 <= a < of.len() ==> is_plain(#[trigger] of[a]),
    ensures
        reordered(different(of), different(taken)),
        forall|i: int| 0 <= i < different(taken).len() ==> is_plain(#[trigger] different(taken)[i]),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    let keyed = |v: Value| key(v);
    let (mine, theirs) = (different(of), different(taken));
    let (x, y) = (mine.map_values(keyed), theirs.map_values(keyed));
    lemma_different_keys(of);
    lemma_different_keys(taken);
    lemma_different_of(of);
    lemma_different_of(taken);
    lemma_different_taken(of, taken);
    let places = Seq::new(
        theirs.len(),
        |i: int| choose|j: int| #[trigger] goes(mine, theirs[i], j),
    );
    assert forall|i: int| 0 <= i < theirs.len() implies goes(mine, theirs[i], #[trigger] places[i])
        && mine[places[i]] == theirs[i] && of.contains(theirs[i]) by {
        assert(y[i] == key(theirs[i]) && y.contains(y[i]));
        lemma_key_kept(taken, of, y[i]);
        assert(x.contains(y[i]));
        let j = choose|j: int| 0 <= j < x.len() && x[j] == y[i];
        assert(key(mine[j]) == key(theirs[i]));
        assert(goes(mine, theirs[i], j));
        assert(goes(mine, theirs[i], places[i]));
        assert(taken.contains(theirs[i]));
        assert(taken.to_multiset().count(theirs[i]) > 0);
        assert(of.contains(theirs[i]));
        assert(of.contains(mine[places[i]]));
        let a = choose|a: int| 0 <= a < of.len() && of[a] == theirs[i];
        let b = choose|b: int| 0 <= b < of.len() && of[b] == mine[places[i]];
        assert(key(of[a]) == key(of[b]));
    }
    assert(is_order(places, mine.len())) by {
        assert forall|i: int| 0 <= i < places.len() implies 0 <= #[trigger] places[i]
            < mine.len() by {
            assert(goes(mine, theirs[i], places[i]));
        }
        assert forall|i: int, k: int| 0 <= i < k < places.len() implies #[trigger] places[i]
            != #[trigger] places[k] by {
            assert(goes(mine, theirs[i], places[i]) && goes(mine, theirs[k], places[k]));
            assert(y[i] != y[k]);
        }
    }
    assert(theirs =~= places.map_values(|i: int| mine[i]));
    assert forall|i: int| 0 <= i < theirs.len() implies is_plain(#[trigger] theirs[i]) by {
        assert(goes(mine, theirs[i], places[i]) && of.contains(theirs[i]));
    }
}

} // verus!
