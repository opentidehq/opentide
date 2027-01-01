//! The mean of the numbers a field holds: `avg()`. The module's aggregate adds the values in an
//! order that the engine picks for it, and the meaning in the order of the node. It reads a
//! whole number as a whole number where the meaning may read a double. The exact sum is the
//! same in both, so the mean, the double nearest to that sum over their number, is the same.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    doublings, fraction, nearest, nearest_size, real_value, rounded,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{mean, sum};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::folds_extreme::through;
#[cfg(verus_keep_ghost)]
use super::sort_page::lemma_two_to_positive;
#[cfg(verus_keep_ghost)]
use crate::told::lemma_is_order;
#[cfg(verus_keep_ghost)]
use crate::told::pending::order::lemma_map_multiset;

verus! {

/// A whole number or a double as a number of units of 2^-1074; nothing for no value.
pub open spec fn units(v: Value) -> int {
    match v {
        Value::Int(n) => n * (two_to(1074) as int),
        Value::Real(r) => scaled(r),
        _ => 0,
    }
}

/// One for a value, nothing for none.
pub open spec fn one_of(v: Value) -> int {
    if v is Missing {
        0
    } else {
        1
    }
}

/// What some values add up to, each read by `f`.
pub open spec fn added(xs: Seq<Value>, f: spec_fn(Value) -> int) -> int {
    xs.fold_left(0int, |so_far: int, v: Value| so_far + f(v))
}

/// Whether every value is a whole number or a double.
pub open spec fn plain_numbers(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Int || xs[i] is Real
}

proof fn lemma_added_last(xs: Seq<Value>, f: spec_fn(Value) -> int)
    requires
        xs.len() > 0,
    ensures
        added(xs, f) == added(xs.drop_last(), f) + f(xs.last()),
{
    reveal_with_fuel(Seq::fold_left, 2);
}

/// What the values of some places add up to does not depend on the order of the places.
pub proof fn lemma_added_orders(
    base: Seq<Value>,
    a: Seq<int>,
    b: Seq<int>,
    f: spec_fn(Value) -> int,
)
    requires
        is_order(a, base.len()),
        is_order(b, base.len()),
    ensures
        added(through(a, base), f) == added(through(b, base), f),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let n = base.len();
    lemma_is_order(a, n);
    lemma_is_order(b, n);
    a.lemma_multiset_has_no_duplicates();
    b.lemma_multiset_has_no_duplicates();
    assert(a.to_multiset() =~= b.to_multiset()) by {
        assert forall|i: int| #[trigger] a.to_multiset().count(i) == b.to_multiset().count(i) by {
            vstd::seq_lib::to_multiset_contains(a, i);
            vstd::seq_lib::to_multiset_contains(b, i);
            assert(a.contains(i) <==> b.contains(i));
        }
    }
    let at = |i: int| base[i];
    lemma_map_multiset(a, b, at);
    assert(through(a, base) =~= a.map_values(at));
    assert(through(b, base) =~= b.map_values(at));
    let g = |so_far: int, v: Value| so_far + f(v);
    assert(vstd::seq_lib::commutative_foldl(g)) by {
        assert forall|x: Value, y: Value, s: int| #[trigger] g(g(s, x), y) == g(g(s, y), x) by {}
    }
    vstd::seq_lib::lemma_fold_left_permutation(through(a, base), through(b, base), g, 0int);
}

/// What is present adds the same units, and there are as many of them as values.
pub proof fn lemma_added_present(xs: Seq<Value>)
    ensures
        added(present(xs), |v: Value| units(v)) == added(xs, |v: Value| units(v)),
        present(xs).len() == added(xs, |v: Value| one_of(v)),
    decreases xs.len(),
{
    reveal(Seq::filter);
    let (u, c) = (|v: Value| units(v), |v: Value| one_of(v));
    if xs.len() > 0 {
        lemma_added_present(xs.drop_last());
        lemma_added_last(xs, u);
        lemma_added_last(xs, c);
        let (all, less) = (present(xs), present(xs.drop_last()));
        if !(xs.last() is Missing) {
            assert(all =~= less.push(xs.last()));
            assert(all.drop_last() =~= less);
            lemma_added_last(all, u);
        } else {
            assert(all =~= less);
        }
    } else {
        assert(present(xs) =~= Seq::empty());
        reveal_with_fuel(Seq::fold_left, 2);
    }
}

/// The sum of numbers, as a fraction, is their units.
pub proof fn lemma_sum_units(xs: Seq<Value>)
    requires
        plain_numbers(xs),
    ensures
        sum(xs).1 > 0,
        sum(xs).0 * (two_to(1074) as int) == added(xs, |v: Value| units(v)) * sum(xs).1,
    decreases xs.len(),
{
    let u = |v: Value| units(v);
    let two = two_to(1074) as int;
    lemma_two_to_positive(1074);
    if xs.len() == 0 {
        reveal_with_fuel(Seq::fold_left, 2);
        reveal_with_fuel(sum, 2);
        assert(added(xs, u) == 0);
        assert(sum(xs) == (0int, 1int));
        assert(added(xs, |v: Value| units(v)) == 0);
        assert(0 * two == 0 * 1int) by (nonlinear_arith);
    } else {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]) is Int
            || less[i] is Real by {
            assert(less[i] == xs[i]);
        }
        lemma_sum_units(less);
        lemma_added_last(xs, u);
        reveal_with_fuel(sum, 2);
        let (n, d) = sum(less);
        let (m, e) = fraction(xs.last());
        let (k, w) = (added(less, u), units(xs.last()));
        assert(e > 0 && m * two == w * e) by {
            let v = xs[xs.len() - 1];
            assert(v is Int || v is Real);
            if let Value::Int(x) = v {
                assert(x * two * 1 == x * two) by (nonlinear_arith);
            }
        }
        assert(sum(xs) == (n * e + m * d, d * e));
        assert((n * e + m * d) * two == (k + w) * (d * e) && d * e > 0) by (nonlinear_arith)
            requires
                n * two == k * d,
                m * two == w * e,
                d > 0,
                e > 0,
        ;
    }
}

/// How often a divisor is doubled does not depend on what both are multiplied by.
proof fn lemma_doublings_scaled(n: nat, d: nat, k: nat)
    requires
        k > 0,
    ensures
        doublings(n * k, d * k) == doublings(n, d),
    decreases n - d,
{
    let two = two_to(53);
    assert((d * k == 0) == (d == 0)) by (nonlinear_arith)
        requires
            k > 0,
    ;
    assert((n * k < two * (d * k)) == (n < two * d)) by (nonlinear_arith)
        requires
            k > 0,
    ;
    assert((n * k < 2 * (d * k)) == (n < 2 * d)) by (nonlinear_arith)
        requires
            k > 0,
    ;
    if !(d == 0 || n < two * d || n < 2 * d) {
        lemma_doublings_scaled(n, 2 * d, k);
        assert(2 * (d * k) == (2 * d) * k) by (nonlinear_arith);
    }
}

/// Nor does the whole number nearest to a fraction.
proof fn lemma_rounded_scaled(n: int, d: int, k: int)
    requires
        d > 0,
        k > 0,
    ensures
        rounded(n * k, d * k, Half::Even) == rounded(n, d, Half::Even),
{
    assert(d * k > 0) by (nonlinear_arith)
        requires
            d > 0,
            k > 0,
    ;
    let low = n / d;
    let rest = n % d;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    assert(n * k == low * (d * k) + rest * k && 0 <= rest * k < d * k) by (nonlinear_arith)
        requires
            n == d * low + rest,
            0 <= rest < d,
            k > 0,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n * k, d * k, low, rest * k);
    let (small, big) = (2 * (n - low * d), 2 * (n * k - low * (d * k)));
    assert(big == small * k) by (nonlinear_arith)
        requires
            small == 2 * (n - low * d),
            big == 2 * (n * k - low * (d * k)),
    ;
    assert((big == d * k) == (small == d) && (big > d * k) == (small > d)) by (nonlinear_arith)
        requires
            big == small * k,
            k > 0,
    ;
}

/// The double nearest to a fraction over `many` is that of its units over as many.
proof fn lemma_nearest_units(n: int, d: int, total: int, many: int)
    requires
        d > 0,
        many > 0,
        n * (two_to(1074) as int) == total * d,
    ensures
        nearest(n, d * many) == nearest(total * d, d * many * (two_to(1074) as int)),
        nearest(total * d, d * many * (two_to(1074) as int)) == nearest(
            total,
            many * (two_to(1074) as int),
        ),
{
    let two = two_to(1074) as int;
    lemma_two_to_positive(1074);
    let size = |x: int|
        if x < 0 {
            -x
        } else {
            x
        };
    assert((n * two < 0) == (n < 0) && (total * d < 0) == (total < 0) && size(n * two) == size(n)
        * two && size(total * d) == size(total) * d) by (nonlinear_arith)
        requires
            two > 0,
            d > 0,
            size(n * two) == (if n * two < 0 {
                -(n * two)
            } else {
                n * two
            }),
            size(n) == (if n < 0 {
                -n
            } else {
                n
            }),
            size(total * d) == (if total * d < 0 {
                -(total * d)
            } else {
                total * d
            }),
            size(total) == (if total < 0 {
                -total
            } else {
                total
            }),
    ;
    assert(d * many > 0 && many * two > 0 && d * many * two > 0) by (nonlinear_arith)
        requires
            d > 0,
            many > 0,
            two > 0,
    ;
    assert(d * many * two == (d * many) * two && d * many * two == (many * two) * d)
        by (nonlinear_arith);
    lemma_size_scaled(size(n) as nat, (d * many) as nat, two as nat);
    lemma_size_scaled(size(total) as nat, (many * two) as nat, d as nat);
}

/// So the same of the size of the double.
proof fn lemma_size_scaled(n: nat, d: nat, k: nat)
    requires
        d > 0,
        k > 0,
    ensures
        nearest_size(n * k, d * k) == nearest_size(n, d),
{
    let two = two_to(1074);
    let units = n * two;
    assert(n * k * two == units * k) by (nonlinear_arith)
        requires
            units == n * two,
    ;
    lemma_doublings_scaled(units, d, k);
    let power = doublings(units, d);
    let p = two_to(power);
    lemma_two_to_positive(power);
    assert((d * k) * p == (d * p) * k && d * p > 0) by (nonlinear_arith)
        requires
            d > 0,
            p > 0,
    ;
    lemma_rounded_scaled(units as int, (d * p) as int, k as int);
}

/// Two series of numbers that add the same units, as many of them, have one mean.
pub proof fn lemma_means_alike(xs: Seq<Value>, ys: Seq<Value>)
    requires
        plain_numbers(xs),
        plain_numbers(ys),
        xs.len() == ys.len(),
        xs.len() > 0,
        added(xs, |v: Value| units(v)) == added(ys, |v: Value| units(v)),
    ensures
        mean(xs) == mean(ys),
{
    let total = added(xs, |v: Value| units(v));
    let many = xs.len() as int;
    lemma_one_mean(xs, total);
    lemma_one_mean(ys, total);
}

/// The mean of numbers is that of their units.
proof fn lemma_one_mean(xs: Seq<Value>, total: int)
    requires
        plain_numbers(xs),
        xs.len() > 0,
        total == added(xs, |v: Value| units(v)),
    ensures
        mean(xs) == real_value(total, xs.len() * (two_to(1074) as int)),
{
    lemma_sum_units(xs);
    let (n, d) = sum(xs);
    let many = xs.len() as int;
    lemma_nearest_units(n, d, total, many);
    assert forall|i: int| 0 <= i < xs.len() implies !opentide_semantics::number::clocked(
        #[trigger] xs[i],
    ) by {}
}

} // verus!
