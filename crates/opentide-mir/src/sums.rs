//! Sums and means, "added exactly and rounded once" (specs/mir.md,
//! "Aggregates").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{
    Sort as Means, mean as formal_mean, sort_of, sum, total as formal_total,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{self as numbers, clocked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Meant, scaled, two_to};

use crate::arithmetic::{duration, int, operand, time};
use crate::big::Big;
#[cfg(verus_keep_ghost)]
use crate::nearest::lemma_nearest_times;
use crate::quick::quick_total;
use crate::ratio::{Signed, as_int, down, fraction, real_value, signed, wide};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_grows;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

/// What the values of a sum are.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) enum Sort {
    /// All `int`.
    Ints,
    /// Numbers, some `real`.
    Reals,
    /// Durations.
    Durations,
    /// Times.
    Times,
    /// Not one sort.
    Mixed,
}

verus! {

/// What it is to the definition.
pub open(crate) spec fn means_of(of: Sort) -> Means {
    match of {
        Sort::Ints => Means::Ints,
        Sort::Reals => Means::Reals,
        Sort::Durations => Means::Durations,
        Sort::Times => Means::Times,
        Sort::Mixed => Means::Mixed,
    }
}

/// Whether a value may be added.
pub open(crate) spec fn adds(v: Value) -> bool {
    v is Int || v is Real || v is Time || v is Duration
}

} // verus!

/// Which sort some values are.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
    ensures
        means_of(r) == sort_of(values_of(*of)),
)]
pub(crate) fn sorted_as(of: &Vec<Value>) -> Sort {
    let (mut ints, mut plain, mut long, mut at) = (true, true, true, true);
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
            ints == forall|k: int| 0 <= k < i ==> (#[trigger] all[k]) is Int,
            plain == forall|k: int| 0 <= k < i ==> !clocked(#[trigger] all[k]),
            long == forall|k: int| 0 <= k < i ==> (#[trigger] all[k]) is Duration,
            at == forall|k: int| 0 <= k < i ==> (#[trigger] all[k]) is Time,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(all[i as int] == value_of(of@[i as int])); }
        match &of[i] {
            Value::Int(_) => {
                long = false;
                at = false;
            }
            Value::Duration(_) => {
                ints = false;
                plain = false;
                at = false;
            }
            Value::Time(_) => {
                ints = false;
                plain = false;
                long = false;
            }
            _ => {
                ints = false;
                long = false;
                at = false;
            }
        }
        i += 1;
    }
    if ints {
        Sort::Ints
    } else if plain {
        Sort::Reals
    } else if long {
        Sort::Durations
    } else if at {
        Sort::Times
    } else {
        Sort::Mixed
    }
}

verus! {

/// Two ways to write a fraction give one `real`.
pub(crate) proof fn lemma_same_real(n: int, d: int, m: int, e: int)
    requires
        d > 0,
        e > 0,
        n * e == m * d,
    ensures
        numbers::real_value(n, d) == numbers::real_value(m, e),
{
    lemma_nearest_times(n, d, e);
    lemma_nearest_times(m, e, d);
    assert(d * e == e * d) by (nonlinear_arith);
}

/// One more number added, in units of 2^-1074.
proof fn lemma_added(n: int, d: int, m: int, e: int, units: int, one: int, unit: int)
    requires
        units * d == n * unit,
        one * e == m * unit,
    ensures
        (units + one) * (d * e) == (n * e + m * d) * unit,
{
    assert((units + one) * (d * e) == (units * d) * e + (one * e) * d) by (nonlinear_arith);
    assert((n * unit) * e + (m * unit) * d == (n * e + m * d) * unit) by (nonlinear_arith);
}

} // verus!

/// The sum of some values times a unit: 2^1074, or 1 for whole numbers alone.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
        unit.is() != two_to(1074) ==> unit.is() == 1,
        unit.is() != two_to(1074) ==> forall|i: int| 0 <= i < of@.len() ==> !((#[trigger] of@[i]) is Real),
    ensures
        ({
            let (n, d) = sum(values_of(*of));
            d > 0 && signed_of(r) * d == n * unit.is()
        }),
)]
pub(crate) fn added_up(of: &Vec<Value>, unit: &Big) -> Signed {
    let mut out = signed(0);
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! {
        assert(0 * unit.is() == 0) by (nonlinear_arith);
        assert(all.take(0).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
            unit.is() != two_to(1074) ==> unit.is() == 1,
            unit.is() != two_to(1074) ==> forall|i: int| 0 <= i < of@.len() ==> !((#[trigger] of@[i]) is Real),
            sum(all.take(i as int)).1 > 0,
            signed_of(out) * sum(all.take(i as int)).1 == sum(all.take(i as int)).0 * unit.is(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let here = fraction(&of[i]);
        let one = match &of[i] {
            Value::Real(_) => here.top,
            _ => here.top.by(unit),
        };
        proof! {
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
            let (n, d) = sum(all.take(i as int));
            let (m, e) = numbers::fraction(next.last());
            if of@[i as int] is Real {
                assert(unit.is() == two_to(1074) && e == two_to(1074) && signed_of(one) == m);
            } else {
                assert(e == 1 && signed_of(one) == m * unit.is());
                assert(signed_of(one) * 1 == signed_of(one));
            }
            lemma_added(n, d, m, e, signed_of(out), signed_of(one), unit.is() as int);
            assert(d * e > 0) by (nonlinear_arith) requires d > 0, e > 0;
        }
        out = out.plus(&one);
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

verus! {

/// Whole numbers add up to one.
proof fn lemma_whole_sum(of: Seq<Meant>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is Real),
    ensures
        sum(of).1 == 1,
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies !((#[trigger] less[i]) is Real) by {
            assert(less[i] == of[i]);
        }
        lemma_whole_sum(less);
        assert(!(of[of.len() - 1] is Real));
    }
}

/// One whole number more.
proof fn lemma_one_more(of: Seq<Meant>, i: int, was: int, n: int)
    requires
        0 <= i < of.len(),
        sum(of.take(i)) == (was, 1int),
        numbers::fraction(of[i]) == (n, 1int),
    ensures
        sum(of.take(i + 1)) == (was + n, 1int),
{
    let next = of.take(i + 1);
    assert(next.drop_last() =~= of.take(i));
    assert(next.last() == of[i]);
}

} // verus!

/// The sum of whole numbers, while it is far from the largest of 128 bits.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]) && !(of@[i] is Real),
    ensures
        r matches Some(r) ==> r == sum(values_of(*of)).0 && r > i128::MIN,
)]
fn small_sum(of: &Vec<Value>) -> Option<i128> {
    const MOST: i128 = 1 << 100;
    proof! { assert(1i128 << 100 == 0x10_0000_0000_0000_0000_0000_0000i128) by (compute); }
    let mut out: i128 = 0;
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            MOST == 0x10_0000_0000_0000_0000_0000_0000,
            forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]) && !(of@[i] is Real),
            sum(all.take(i as int)) == (out as int, 1int),
            -MOST - 0x1_0000_0000_0000_0000 <= out <= MOST + 0x1_0000_0000_0000_0000,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if out > MOST || out < -MOST {
            return None;
        }
        let (Value::Int(n) | Value::Time(n) | Value::Duration(n)) = &of[i] else {
            return None;
        };
        proof! {
            assert(all[i as int] == value_of(of@[i as int]));
            lemma_one_more(all, i as int, out as int, *n as int);
        }
        out += i128::from(*n);
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Some(out)
}

/// The sum of some values, or their mean.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
        middle ==> of@.len() > 0,
    ensures
        value_of(r) == if middle {
            formal_mean(values_of(*of))
        } else {
            formal_total(values_of(*of))
        },
)]
pub(crate) fn summed(of: &Vec<Value>, middle: bool) -> Value {
    let sort = sorted_as(of);
    proof_decl! { let ghost all = values_of(*of); }
    proof! {
        assert(all.len() == of@.len());
        assert forall|i: int| 0 <= i < of@.len() implies #[trigger] all[i] == value_of(of@[i]) by {}
        lemma_grows(0, 1074);
    }
    if matches!(sort, Sort::Mixed) {
        return Value::Missing;
    }
    let many = Big::of(of.len() as u128);
    if matches!(sort, Sort::Reals) {
        if let Some(r) = quick_total(of, middle) {
            return r;
        }
        let unit = Big::of(1).doubled(1074);
        proof! { assert(1 * two_to(1074) == two_to(1074)); }
        let top = added_up(of, &unit);
        proof_decl! {
            let ghost (n, d) = sum(all);
            let ghost count = many.is() as int;
            let ghost u = unit.is() as int;
        }
        if middle {
            proof! {
                assert(signed_of(top) * (d * count) == n * (u * count)) by (nonlinear_arith)
                    requires signed_of(top) * d == n * u;
                assert(d * count > 0 && u * count > 0) by (nonlinear_arith)
                    requires d > 0, count > 0, u > 0;
                lemma_same_real(n, d * count, signed_of(top), u * count);
            }
            return real_value(&top, &unit.times(&many));
        }
        proof! { lemma_same_real(n, d, signed_of(top), u); }
        return real_value(&top, &unit);
    }
    proof! {
        assert forall|i: int| 0 <= i < of@.len() implies !((#[trigger] of@[i]) is Real) by {
            assert(all[i] == value_of(of@[i]));
        }
        lemma_whole_sum(all);
    }
    let top = match small_sum(of) {
        Some(top) => wide(top),
        None => added_up(of, &Big::of(1)),
    };
    proof! {
        assert(signed_of(top) == sum(all).0) by {
            assert(signed_of(top) * 1 == signed_of(top));
            assert(sum(all).0 * 1 == sum(all).0);
        }
    }
    match (sort, middle) {
        (Sort::Ints, false) => int(as_int(&top)),
        (Sort::Ints, true) => real_value(&top, &many),
        (Sort::Durations, false) => duration(as_int(&top)),
        (Sort::Durations, true) => duration(down(&top, &many)),
        (Sort::Times, true) => time(down(&top, &many)),
        _ => Value::Missing,
    }
}

/// The sum of a list: "`missing` for an empty list and for one with an element
/// that is no number".
#[verus_spec(r =>
    ensures
        value_of(r) == formal::list_sum(values_of(*of)),
)]
pub fn list_sum(of: &Vec<Value>) -> Value {
    let mut all: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost every = values_of(*of); }
    proof! { assert(values_of(all) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            every == values_of(*of),
            every.len() == of@.len(),
            all@.len() == i,
            forall|i: int| 0 <= i < all@.len() ==> adds(#[trigger] all@[i]),
            formal::operands(every.take(i as int)) == Some(values_of(all)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            let next = every.take(i + 1);
            assert(next.drop_last() =~= every.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        let Some(one) = operand(&of[i]) else {
            proof! {
                lemma_no_operand(every, i as int, every.len() as int);
                assert(every.take(every.len() as int) =~= every);
            }
            return Value::Missing;
        };
        proof_decl! { let ghost was = values_of(all); }
        all.push(one);
        proof! { assert(values_of(all) =~= was.push(value_of(one))); }
        i += 1;
    }
    proof! { assert(every.take(i as int) =~= every); }
    if all.is_empty() {
        return Value::Missing;
    }
    summed(&all, false)
}

verus! {

/// One value that cannot be added leaves no sum.
proof fn lemma_no_operand(of: Seq<Meant>, i: int, upto: int)
    requires
        0 <= i < upto <= of.len(),
        numbers::operand(of[i]) is None,
    ensures
        formal::operands(of.take(upto)) is None,
    decreases upto,
{
    let some = of.take(upto);
    assert(some.drop_last() =~= of.take(upto - 1));
    assert(some.last() == of[upto - 1]);
    if i < upto - 1 {
        lemma_no_operand(of, i, upto - 1);
    }
}

} // verus!
