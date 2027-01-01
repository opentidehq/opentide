//! What an aggregate of the module gives of some values is what the pages say that the
//! function gives of them (`meaning::stages::outcomes::is_of`), whatever the order in which
//! the engine reads them.
//!
//! The values are single and none is `missing`, as those of a field that has its zero value
//! where an event lacks it are ([`are_single`]). Not every function of the lowering gives what
//! the pages say for all such values; [`is_same`] says of each for which.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{
    self, aggregated, exact_variance, sort_of, squares, sum, summed,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs::lemma_filter_all;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, is_order, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{self, RealFunction, real_function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, extreme, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{fraction, operand, real_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, keys, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{OfOne, Over};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::{
    cap, deviation, is_of, is_picked, of_nothing, of_one, smaller, to_microseconds, zeros_left_out,
};
#[cfg(verus_keep_ghost)]
use crate::told::pending::order::lemma_map_multiset;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_key_chain, lemma_key_turn};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_is_order, second};

#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- Which values
/// Whether each value is there and is no list of one.
pub open spec fn are_single(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Missing) && one(xs[i]) == xs[i]
}

/// Whether values that stand alike are one value: a whole number and the double that equals
/// it are two values that stand alike, and which of them is the least is by their order.
pub open spec fn are_apart(xs: Seq<Value>) -> bool {
    forall|i: int, j: int|
        0 <= i < xs.len() && 0 <= j < xs.len() && key(#[trigger] xs[i]) == key(#[trigger] xs[j])
            ==> xs[i] == xs[j]
}

/// Whether each value is a number, a time or a duration, and no text of one.
pub open spec fn are_operands(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> operand(#[trigger] xs[i]) == Some(xs[i])
}

/// Whether each value is a time of whole microseconds, or no time.
pub open spec fn are_microseconds(xs: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < xs.len() ==> ((#[trigger] xs[i]) matches Value::Time(n) ==> n % 1_000 == 0)
}

/// The aggregate of the module that the lowering makes of a function of many rows.
pub open spec fn is_agg_of(e: Env, search: bool, name: Text, a: means::Aggregate) -> bool {
    if name == "count"@ {
        a.agg is Count
    } else if name == "count_distinct"@ {
        a.agg is Distinct
    } else if name == "sum"@ {
        a.agg is Sum
    } else if name == "avg"@ || name == "window.avg"@ {
        a.agg is Avg
    } else if name == "min"@ || name == "earliest"@ {
        a.agg is Min
    } else if name == "max"@ || name == "latest"@ {
        a.agg is Max
    } else if name == "array"@ || name == "array_distinct"@ {
        &&& if name == "array"@ {
            a.agg is List
        } else {
            a.agg is Distincts
        }
        &&& taken_if(e, a.max) == Some(cap(search))
        &&& a.empty is None
    } else if name == "window.variance"@ {
        a.agg matches means::Agg::Variance(over, _) && taken(e, over) is Sample
    } else if name == "window.stddev"@ {
        a.agg matches means::Agg::Stdev(over, _) && taken(e, over) is Sample
    } else if name == "stddev"@ {
        a.agg matches means::Agg::Stdev(over, _) && taken(e, over) == if second(
            e,
            "yaral:stdev_over"@,
        ) {
            Over::Population
        } else {
            Over::Sample
        }
    } else {
        false
    }
}

/// For which values the lowering of a function gives what the pages say. All but the counts
/// and the arrays need a value, since the lowering gives none of no value and the pages leave
/// open (`empty_aggregate`) whether that is zero. The first and the last time need whole
/// microseconds, to which the pages cut them and the lowering does not. A variance needs two
/// values: that of one is open on both sides (`stdev_one`), each with the other way first.
/// The deviations also need a variance that is a double as it is, as that of 1 and 3 is: the
/// meaning has the root of the rounded variance and the module that of the exact one, and they
/// may differ in the last digit, as for 0, 0 and 5. No page says which digit it is.
pub open spec fn is_same(name: Text, xs: Seq<Value>) -> bool {
    if name == "count"@ || name == "count_distinct"@ || name == "array"@ {
        true
    } else if name == "array_distinct"@ {
        are_apart(xs)
    } else if name == "sum"@ || name == "avg"@ || name == "window.avg"@ {
        xs.len() > 0 && are_operands(xs)
    } else if name == "min"@ || name == "max"@ {
        xs.len() > 0 && are_apart(xs)
    } else if name == "earliest"@ || name == "latest"@ {
        xs.len() > 0 && are_apart(xs) && are_microseconds(xs)
    } else if name == "window.variance"@ {
        xs.len() > 1 && are_operands(xs)
    } else if name == "stddev"@ || name == "window.stddev"@ {
        xs.len() > 1 && are_operands(xs) && has_exact_variance(xs, Over::Sample) && (name
            == "stddev"@ ==> has_exact_variance(xs, Over::Population))
    } else {
        false
    }
}

/// Whether the variance of some values is a double as it is, with nothing to round.
pub open spec fn has_exact_variance(xs: Seq<Value>, over: Over) -> bool {
    let (n, d) = exact_variance(xs, over);
    real_value(n, d) matches Value::Real(r) && exact::over(
        fraction(Value::Real(r)).0,
        fraction(Value::Real(r)).1,
    ) == exact::over(n, d)
}

/// Then the root of the variance is that of what it is rounded to.
proof fn lemma_exact_root(xs: Seq<Value>, over: Over, one: OfOne, other: OfOne)
    requires
        xs.len() > 1,
        has_exact_variance(xs, over),
    ensures
        aggregate::deviation(xs, over, one) == deviation(xs, over, other),
{
    let (n, d) = exact_variance(xs, over);
    let r = real_value(n, d)->Real_0;
    let (a, b) = fraction(Value::Real(r));
    reveal(real_function);
    assert(real_function(RealFunction::Sqrt, (n, d), (n, d)) == real_function(
        RealFunction::Sqrt,
        (a, b),
        (a, b),
    ));
}

/// Values in another order.
pub open spec fn turned_to(xs: Seq<Value>, order: Seq<int>) -> Seq<Value> {
    order.map_values(|i: int| xs[i])
}

// ---- The same values in another order
/// Another order has each value as often.
pub proof fn lemma_turned(xs: Seq<Value>, order: Seq<int>)
    requires
        is_order(order, xs.len()),
    ensures
        turned_to(xs, order).to_multiset() == xs.to_multiset(),
        turned_to(xs, order).len() == xs.len(),
        forall|v: Value| turned_to(xs, order).contains(v) <==> xs.contains(v),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let n = xs.len();
    let ids = Seq::new(n, |i: int| i);
    assert(is_order(ids, n));
    lemma_is_order(order, n);
    lemma_is_order(ids, n);
    order.lemma_multiset_has_no_duplicates();
    ids.lemma_multiset_has_no_duplicates();
    assert(order.to_multiset() =~= ids.to_multiset()) by {
        assert forall|i: int| #[trigger]
            order.to_multiset().count(i) == ids.to_multiset().count(i) by {
            vstd::seq_lib::to_multiset_contains(order, i);
            vstd::seq_lib::to_multiset_contains(ids, i);
            assert(order.contains(i) <==> ids.contains(i));
        }
    }
    let at = |i: int| xs[i];
    lemma_map_multiset(order, ids, at);
    assert(ids.map_values(at) =~= xs);
    let ys = turned_to(xs, order);
    assert(ys =~= order.map_values(at));
    assert forall|v: Value| ys.contains(v) <==> xs.contains(v) by {
        vstd::seq_lib::to_multiset_contains(ys, v);
        vstd::seq_lib::to_multiset_contains(xs, v);
    }
}

/// What stands in each place of one stands in some place of the other.
proof fn lemma_at_other(xs: Seq<Value>, ys: Seq<Value>, i: int) -> (j: int)
    requires
        forall|v: Value| ys.contains(v) <==> xs.contains(v),
        0 <= i < ys.len(),
    ensures
        0 <= j < xs.len(),
        xs[j] == ys[i],
{
    assert(ys.contains(ys[i]));
    assert(xs.contains(ys[i]));
    choose|j: int| 0 <= j < xs.len() && xs[j] == ys[i]
}

/// One more value in a sum.
pub open spec fn added(so_far: (int, int), v: Value) -> (int, int) {
    let (m, e) = fraction(v);
    (so_far.0 * e + m * so_far.1, so_far.1 * e)
}

/// One more value in a sum of squares.
pub open spec fn squared(so_far: (int, int), v: Value) -> (int, int) {
    let (m, e) = fraction(v);
    (so_far.0 * (e * e) + m * m * so_far.1, so_far.1 * (e * e))
}

/// A sum is made value by value.
proof fn lemma_sum_folds(xs: Seq<Value>)
    ensures
        sum(xs) == xs.fold_left((0, 1), |s: (int, int), v: Value| added(s, v)),
        squares(xs) == xs.fold_left((0, 1), |s: (int, int), v: Value| squared(s, v)),
    decreases xs.len(),
{
    reveal_with_fuel(Seq::fold_left, 2);
    if xs.len() > 0 {
        lemma_sum_folds(xs.drop_last());
    }
}

/// Two values can be added in either order.
proof fn lemma_added_either(n: int, d: int, a: int, b: int, p: int, q: int)
    ensures
        (n * b + a * d) * q + p * (d * b) == (n * q + p * d) * b + a * (d * q),
        d * b * q == d * q * b,
{
    assert((n * b + a * d) * q == n * b * q + a * d * q) by (nonlinear_arith);
    assert((n * q + p * d) * b == n * q * b + p * d * b) by (nonlinear_arith);
    assert(n * b * q == n * q * b) by (nonlinear_arith);
    assert(p * (d * b) == p * d * b) by (nonlinear_arith);
    assert(a * (d * q) == a * d * q) by (nonlinear_arith);
    assert(d * b * q == d * q * b) by (nonlinear_arith);
}

/// The sum and the sum of squares do not depend on the order.
proof fn lemma_sums_turned(xs: Seq<Value>, ys: Seq<Value>)
    requires
        xs.to_multiset() == ys.to_multiset(),
    ensures
        sum(xs) == sum(ys),
        squares(xs) == squares(ys),
{
    let f = |s: (int, int), v: Value| added(s, v);
    let g = |s: (int, int), v: Value| squared(s, v);
    assert(vstd::seq_lib::commutative_foldl(f)) by {
        assert forall|x: Value, y: Value, s: (int, int)| #[trigger]
            f(f(s, x), y) == f(f(s, y), x) by {
            let ((a, b), (p, q)) = (fraction(x), fraction(y));
            lemma_added_either(s.0, s.1, a, b, p, q);
        }
    }
    assert(vstd::seq_lib::commutative_foldl(g)) by {
        assert forall|x: Value, y: Value, s: (int, int)| #[trigger]
            g(g(s, x), y) == g(g(s, y), x) by {
            let ((a, b), (p, q)) = (fraction(x), fraction(y));
            lemma_added_either(s.0, s.1, a * a, b * b, p * p, q * q);
        }
    }
    vstd::seq_lib::lemma_fold_left_permutation(xs, ys, f, (0int, 1int));
    vstd::seq_lib::lemma_fold_left_permutation(xs, ys, g, (0int, 1int));
    lemma_sum_folds(xs);
    lemma_sum_folds(ys);
}

/// Of what sort the values are does not either.
proof fn lemma_sort_turned(xs: Seq<Value>, ys: Seq<Value>)
    requires
        forall|v: Value| ys.contains(v) <==> xs.contains(v),
    ensures
        sort_of(xs) == sort_of(ys),
{
    assert forall|i: int| 0 <= i < xs.len() implies ys.contains(#[trigger] xs[i]) by {
        assert(xs.contains(xs[i]));
    }
    assert forall|i: int| 0 <= i < ys.len() implies xs.contains(#[trigger] ys[i]) by {
        assert(ys.contains(ys[i]));
    }
}

/// The least or the greatest of some values is one of them, and none is further.
proof fn lemma_extreme_stands(xs: Seq<Value>, greatest: bool)
    requires
        xs.len() > 0,
    ensures
        xs.contains(extreme(xs, greatest)),
        forall|i: int|
            0 <= i < xs.len() ==> {
                let stands = keys(key(#[trigger] xs[i]), key(extreme(xs, greatest)));
                if greatest {
                    !(stands is After)
                } else {
                    !(stands is Before)
                }
            },
    decreases xs.len(),
{
    reveal_with_fuel(extreme, 2);
    let r = extreme(xs, greatest);
    if xs.len() == 1 {
        assert(xs[0] == r);
        lemma_keys(key(r), key(r));
    } else {
        let rest = xs.drop_last();
        lemma_extreme_stands(rest, greatest);
        let best = extreme(rest, greatest);
        let last = xs[xs.len() - 1];
        lemma_keys(key(r), key(r));
        if r == best {
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == best;
            assert(xs[k] == best);
        }
        assert forall|i: int| 0 <= i < xs.len() implies {
            let stands = keys(key(#[trigger] xs[i]), key(r));
            if greatest {
                !(stands is After)
            } else {
                !(stands is Before)
            }
        } by {
            if i < rest.len() {
                assert(rest[i] == xs[i]);
                lemma_key_chain(key(xs[i]), key(best), key(last));
                lemma_key_chain(key(best), key(last), key(xs[i]));
                lemma_key_turn(key(xs[i]), key(best));
                lemma_key_turn(key(xs[i]), key(last));
                lemma_key_turn(key(best), key(last));
                lemma_keys(key(xs[i]), key(best));
            }
        }
    }
}

/// So of values that are one where they stand alike it is the same in every order.
pub(super) proof fn lemma_extreme_turned(xs: Seq<Value>, ys: Seq<Value>, greatest: bool)
    requires
        xs.len() > 0,
        ys.len() > 0,
        are_apart(xs),
        forall|v: Value| ys.contains(v) <==> xs.contains(v),
    ensures
        extreme(xs, greatest) == extreme(ys, greatest),
        xs.contains(extreme(xs, greatest)),
{
    lemma_extreme_stands(xs, greatest);
    lemma_extreme_stands(ys, greatest);
    let (r, s) = (extreme(xs, greatest), extreme(ys, greatest));
    assert(ys.contains(r) && xs.contains(s));
    let i = choose|i: int| 0 <= i < xs.len() && xs[i] == s;
    let j = choose|j: int| 0 <= j < ys.len() && ys[j] == r;
    let k = choose|k: int| 0 <= k < xs.len() && xs[k] == r;
    assert(xs[i] == s && ys[j] == r && xs[k] == r);
    lemma_key_turn(key(r), key(s));
    lemma_keys(key(r), key(s));
    assert(key(xs[i]) == key(xs[k]));
}

/// The keys of some values.
pub open spec fn keys_of(xs: Seq<Value>) -> Seq<Key> {
    xs.map_values(|v: Value| key(v))
}

/// The different ones of some values are among them, each key once and each key there.
pub(super) proof fn lemma_different_keys(xs: Seq<Value>)
    ensures
        keys_of(different(xs)).no_duplicates(),
        forall|k: Key| keys_of(different(xs)).contains(k) <==> keys_of(xs).contains(k),
        forall|i: int| 0 <= i < different(xs).len() ==> xs.contains(#[trigger] different(xs)[i]),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let rest = xs.drop_last();
        let last = xs.last();
        lemma_different_keys(rest);
        let before = different(rest);
        let all = different(xs);
        let (kr, kb, ka, kx) = (keys_of(rest), keys_of(before), keys_of(all), keys_of(xs));
        assert(kx =~= kr.push(key(last)));
        assert(has_key(before, last) <==> kb.contains(key(last))) by {
            if has_key(before, last) {
                let i = choose|i: int|
                    0 <= i < before.len() && key(#[trigger] before[i]) == key(last);
                assert(kb[i] == key(last));
            }
            if kb.contains(key(last)) {
                let i = choose|i: int| 0 <= i < kb.len() && kb[i] == key(last);
                assert(key(before[i]) == key(last));
            }
        }
        assert forall|k: Key| kx.contains(k) <==> kr.contains(k) || k == key(last) by {
            if kr.contains(k) {
                let i = choose|i: int| 0 <= i < kr.len() && kr[i] == k;
                assert(kx[i] == k);
            }
            assert(kx[kx.len() - 1] == key(last));
        }
        if !has_key(before, last) {
            assert(ka =~= kb.push(key(last)));
            assert forall|k: Key| ka.contains(k) <==> kb.contains(k) || k == key(last) by {
                if kb.contains(k) {
                    let i = choose|i: int| 0 <= i < kb.len() && kb[i] == k;
                    assert(ka[i] == k);
                }
                assert(ka[ka.len() - 1] == key(last));
            }
            assert forall|i: int, j: int|
                0 <= i < ka.len() && 0 <= j < ka.len() && i != j implies ka[i] != ka[j] by {
                if i < kb.len() {
                    assert(kb.contains(kb[i]));
                }
                if j < kb.len() {
                    assert(kb.contains(kb[j]));
                }
            }
        }
        assert forall|i: int| 0 <= i < all.len() implies xs.contains(#[trigger] all[i]) by {
            if i < before.len() {
                assert(all[i] == before[i]);
                let j = choose|j: int| 0 <= j < rest.len() && rest[j] == before[i];
                assert(xs[j] == before[i]);
            } else {
                assert(xs[xs.len() - 1] == last);
            }
        }
    }
}

/// How many are different does not depend on the order.
proof fn lemma_different_turned(xs: Seq<Value>, ys: Seq<Value>)
    requires
        forall|v: Value| ys.contains(v) <==> xs.contains(v),
    ensures
        different(xs).len() == different(ys).len(),
        forall|k: Key| keys_of(different(xs)).contains(k) <==> keys_of(different(ys)).contains(k),
{
    lemma_different_keys(xs);
    lemma_different_keys(ys);
    let (kx, ky) = (keys_of(xs), keys_of(ys));
    assert forall|k: Key| kx.contains(k) <==> ky.contains(k) by {
        if kx.contains(k) {
            let i = choose|i: int| 0 <= i < kx.len() && kx[i] == k;
            let j = lemma_at_other(ys, xs, i);
            assert(ky[j] == k);
        }
        if ky.contains(k) {
            let i = choose|i: int| 0 <= i < ky.len() && ky[i] == k;
            let j = lemma_at_other(xs, ys, i);
            assert(kx[j] == k);
        }
    }
    let (dx, dy) = (keys_of(different(xs)), keys_of(different(ys)));
    assert forall|k: Key| dx.contains(k) <==> dy.contains(k) by {
        assert(kx.contains(k) <==> ky.contains(k));
        assert(dx.contains(k) <==> kx.contains(k));
        assert(dy.contains(k) <==> ky.contains(k));
    }
    dx.unique_seq_to_set();
    dy.unique_seq_to_set();
    assert(dx.to_set() =~= dy.to_set());
}

/// The first so many of some values in another order are a pick of them.
proof fn lemma_first_picked(xs: Seq<Value>, order: Seq<int>, many: nat)
    requires
        is_order(order, xs.len()),
        many <= xs.len(),
    ensures
        is_picked(Value::List(turned_to(xs, order).take(many as int)), xs, many),
{
    let at = order.take(many as int);
    assert(turned_to(xs, order).take(many as int) =~= at.map_values(|i: int| xs[i]));
    assert forall|i: int, j: int| 0 <= i < at.len() && 0 <= j < at.len() && i != j implies at[i]
        != at[j] by {
        assert(at[i] == order[i] && at[j] == order[j]);
        if i < j {
            assert(order[i] != order[j]);
        } else {
            assert(order[j] != order[i]);
        }
    }
    assert(at.no_duplicates());
}

/// Where the value of a key stands.
pub open spec fn place_of(xs: Seq<Value>, k: Key) -> int {
    choose|i: int| 0 <= i < xs.len() && key(#[trigger] xs[i]) == k
}

/// The first so many of the different ones, in another order, are a pick of the different ones.
proof fn lemma_different_picked(xs: Seq<Value>, ys: Seq<Value>, many: nat)
    requires
        are_apart(xs),
        forall|v: Value| ys.contains(v) <==> xs.contains(v),
        many <= different(ys).len(),
    ensures
        is_picked(Value::List(different(ys).take(many as int)), different(xs), many),
{
    lemma_different_keys(xs);
    lemma_different_keys(ys);
    lemma_different_turned(xs, ys);
    let (dx, dy) = (different(xs), different(ys));
    let at = Seq::new(many, |i: int| place_of(dx, key(dy[i])));
    assert forall|i: int| 0 <= i < many implies 0 <= #[trigger] at[i] < dx.len() && dx[at[i]]
        == dy[i] by {
        let k = key(dy[i]);
        assert(keys_of(dy)[i] == k);
        assert(keys_of(dy).contains(k));
        assert(keys_of(dx).contains(k));
        let n = choose|n: int| 0 <= n < keys_of(dx).len() && keys_of(dx)[n] == k;
        assert(key(dx[n]) == k);
        let j = at[i];
        assert(0 <= j < dx.len() && key(dx[j]) == k);
        assert(xs.contains(dx[j]));
        assert(ys.contains(dy[i]));
        assert(xs.contains(dy[i]));
        let a = choose|a: int| 0 <= a < xs.len() && xs[a] == dx[j];
        let b = choose|b: int| 0 <= b < xs.len() && xs[b] == dy[i];
        assert(key(xs[a]) == key(xs[b]));
    }
    assert forall|i: int, j: int| 0 <= i < at.len() && 0 <= j < at.len() && i != j implies at[i]
        != at[j] by {
        assert(dx[at[i]] == dy[i] && dx[at[j]] == dy[j]);
        assert(keys_of(dy)[i] == key(dy[i]) && keys_of(dy)[j] == key(dy[j]));
    }
    assert(at.no_duplicates());
    assert(dy.take(many as int) =~= at.map_values(|i: int| dx[i]));
}

// ---- What an aggregate reads
/// All single values are read as they are.
pub proof fn lemma_all_read(xs: Seq<Value>, order: Seq<int>)
    requires
        is_order(order, xs.len()),
        are_single(xs),
    ensures
        order.map_values(|i: int| one(xs[i])) == turned_to(xs, order),
        present(turned_to(xs, order)) == turned_to(xs, order),
        are_operands(xs) ==> summed(turned_to(xs, order)) == turned_to(xs, order),
{
    let ys = turned_to(xs, order);
    assert(order.map_values(|i: int| one(xs[i])) =~= ys);
    assert forall|i: int| 0 <= i < ys.len() implies ys[i] == xs[order[i]] && !(
    #[trigger] ys[i] is Missing) by {
        assert(0 <= order[i] < xs.len());
    }
    lemma_filter_all(ys, |v: Value| !(v is Missing));
    if are_operands(xs) {
        let read = ys.map_values(
            |v: Value|
                match operand(v) {
                    Some(v) => v,
                    None => Value::Missing,
                },
        );
        assert(read =~= ys) by {
            assert forall|i: int| 0 <= i < ys.len() implies read[i] == ys[i] by {
                assert(0 <= order[i] < xs.len());
                assert(operand(xs[order[i]]) == Some(xs[order[i]]));
            }
        }
    }
}

/// The aggregate that the lowering makes of a function gives of some values, in any order,
/// what the pages say that the function gives of them.
#[verifier::spinoff_prover]
pub proof fn lemma_total(
    e: Env,
    search: bool,
    name: Text,
    a: means::Aggregate,
    xs: Seq<Value>,
    order: Seq<int>,
)
    requires
        is_order(order, xs.len()),
        are_single(xs),
        is_agg_of(e, search, name, a),
        is_same(name, xs),
    ensures
        ({
            let every = order.map_values(|i: int| one(xs[i]));
            is_of(e, search, name, xs, false, aggregated(e, a, every, present(every)))
        }),
{
    let every = order.map_values(|i: int| one(xs[i]));
    let ys = turned_to(xs, order);
    lemma_all_read(xs, order);
    lemma_turned(xs, order);
    let v = aggregated(e, a, every, present(every));
    lemma_names();
    if name == "count"@ {
    } else if name == "count_distinct"@ {
        lemma_different_turned(xs, ys);
    } else if name == "sum"@ || name == "avg"@ || name == "window.avg"@ || name
        == "window.variance"@ || name == "stddev"@ || name == "window.stddev"@ {
        lemma_sums_turned(xs, ys);
        lemma_sort_turned(xs, ys);
        if name == "stddev"@ || name == "window.stddev"@ {
            let (over, one) = (taken(e, a.agg->Stdev_0), taken(e, a.agg->Stdev_1));
            assert(aggregate::deviation(xs, over, one) == aggregate::deviation(ys, over, one));
            lemma_exact_root(xs, over, one, of_one(e));
        }
    } else if name == "min"@ || name == "earliest"@ {
        lemma_extreme_turned(xs, ys, false);
        lemma_whole(e, xs, false);
    } else if name == "max"@ || name == "latest"@ {
        lemma_extreme_turned(xs, ys, true);
        lemma_whole(e, xs, true);
    } else if name == "array"@ {
        let many = smaller(xs.len(), cap(search));
        lemma_first_picked(xs, order, many);
        assert(v == Value::List(ys.take(many as int))) by {
            assert(ys.take(ys.len() as int) =~= ys);
            assert(ys.len() == 0 ==> ys =~= Seq::<Value>::empty());
        }
    } else {
        assert(name == "array_distinct"@);
        lemma_different_turned(xs, ys);
        let all = different(ys);
        let many = smaller(all.len(), cap(search));
        lemma_different_picked(xs, ys, many);
        assert(v == Value::List(all.take(many as int))) by {
            assert(all.take(all.len() as int) =~= all);
            assert(all.len() == 0 ==> all =~= Seq::<Value>::empty());
        }
    }
}

/// The names of the functions are different texts.
pub proof fn lemma_names()
    ensures
        distinct_names(),
{
    letters!["count" "count_distinct" "sum" "avg" "min" "max" "earliest" "latest" "stddev" "array" "array_distinct" "window.avg" "window.median" "window.range" "window.stddev" "window.variance" "window.first" "window.last"];
    assert("window.first"@.len() == 12 && "window.last"@.len() == 11 && "window.first"@[7] == 'f'
        && "window.range"@[7] == 'r');
    assert("window.median"@[7] == 'm' && "window.stddev"@[7] == 's');
    assert("window.avg"@.len() == 10 && "window.range"@.len() == 12 && "window.median"@.len() == 13
        && "window.stddev"@.len() == 13 && "window.variance"@.len() == 15);
    assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[1] == 'i' && "max"@[1] == 'a' && "min"@[0]
        == 'm' && "max"@[0] == 'm');
    assert("latest"@[0] == 'l' && "stddev"@[0] == 's');
    assert("count"@[0] == 'c' && "array"@[0] == 'a');
    assert("count_distinct"@[0] == 'c' && "array_distinct"@[0] == 'a');
}

/// What [`lemma_names`] says of the names that one length does not tell apart.
pub open spec fn distinct_names() -> bool {
    &&& "count"@.len() == 5 && "array"@.len() == 5 && "count"@ != "array"@
    &&& "count_distinct"@.len() == 14 && "array_distinct"@.len() == 14 && "count_distinct"@
        != "array_distinct"@
    &&& "sum"@.len() == 3 && "avg"@.len() == 3 && "min"@.len() == 3 && "max"@.len() == 3
    &&& "sum"@ != "avg"@ && "sum"@ != "min"@ && "sum"@ != "max"@ && "avg"@ != "min"@ && "avg"@
        != "max"@ && "min"@ != "max"@
    &&& "earliest"@.len() == 8 && "latest"@.len() == 6 && "stddev"@.len() == 6 && "latest"@
        != "stddev"@
    &&& "window.avg"@.len() == 10 && "window.range"@.len() == 12 && "window.first"@.len() == 12
    &&& "window.first"@ != "window.range"@ && "window.last"@.len() == 11
    &&& "window.median"@.len() == 13 && "window.stddev"@.len() == 13 && "window.median"@
        != "window.stddev"@
    &&& "window.variance"@.len() == 15
}

/// A time of whole microseconds is the same when it is cut to them or rounded.
proof fn lemma_whole(e: Env, xs: Seq<Value>, greatest: bool)
    requires
        xs.contains(extreme(xs, greatest)),
    ensures
        are_microseconds(xs) ==> to_microseconds(e, extreme(xs, greatest)) == extreme(xs, greatest),
{
    if are_microseconds(xs) {
        let i = choose|i: int| 0 <= i < xs.len() && xs[i] == extreme(xs, greatest);
        if let Value::Time(n) = xs[i] {
            assert(n % 1_000 == 0);
            assert((n + 500) / 1_000 * 1_000 == n && n / 1_000 * 1_000 == n);
        }
    }
}

} // verus!
