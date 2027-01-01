//! What `sum()` of a field gives: the module casts each value to a real and adds them, the
//! meaning adds the numbers that the values are.
use opentide_semantics::aggregate::{aggregated, own_scope, sum, summed as read_numbers, total};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope, Site, Table, is_order};
use opentide_semantics::form;
use opentide_semantics::function::present;
use opentide_semantics::json as formal;
use opentide_semantics::keys::those;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::number::{
    cast, doublings, int_value, nearest, nearest_size, real_value, rounded,
};
use opentide_semantics::value::{Record, Text, Value, key, one, scaled, two_to};
use opentide_semantics::words::{Fraction, Half, Kind};
use vstd::prelude::*;

use super::super::meaning::{Asked, field};
use super::super::stages::aggregates::{
    above_zero, below_zero, exact_limit, exact_sums, magnitude, numbers_of, past_doubles, summed,
};
use super::super::stages::read::aggregates::{no_truths, plain_in};
use super::super::stages::read::orders::plain;
use super::super::stages::{Event, Events, number_of};
use super::aggregates::members::{places_in, said_in, says_in};
use super::folds::Said;
use super::folds_extreme::{
    a_number, lemma_numbers_of_present, lemma_order_covers, number_base, through,
};
use super::folds_mean::{
    added, lemma_added_orders, lemma_added_present, lemma_nearest_units, lemma_size_scaled,
    lemma_sum_units, lemma_summed_numbers, one_of, plain_numbers, units,
};
use super::sort_reads::reads_as;
use super::{Shape, arranged, asked, events, fit};
use crate::form::{Agg, Term, Value as _};
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
use crate::made::{dressed, lemma_absent, lemma_there, put_in, says_term};
use crate::told::folded::members::lemma_values_of_members;
use crate::told::folded::read_in;
use crate::told::plans::{Ground, Names, ground, has_plans};
use crate::told::rows::within;
use crate::told::{gives, second, worth};

verus! {

proof fn lemma_two_to_sum(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
        two_to(a) > 0,
    decreases a,
{
    if a == 0 {
        assert(two_to(0) == 1);
        assert(two_to(b) == 1 * two_to(b));
    } else {
        lemma_two_to_sum((a - 1) as nat, b);
        let (x, y) = (two_to((a - 1) as nat), two_to(b));
        assert((a - 1) as nat + b == (a + b - 1) as nat);
        assert(two_to(a + b) == 2 * two_to((a + b - 1) as nat));
        assert(two_to(a) == 2 * x);
        assert(2 * (x * y) == (2 * x) * y) by (nonlinear_arith);
    }
}

proof fn lemma_two_to_grows(a: nat, b: nat)
    requires
        a <= b,
    ensures
        0 < two_to(a) <= two_to(b),
{
    lemma_two_to_sum((b - a) as nat, a);
    lemma_two_to_sum(a, 0);
    lemma_two_to_sum((b - a) as nat, 0);
    let (x, y) = (two_to((b - a) as nat), two_to(a));
    assert(x * y >= y) by (nonlinear_arith)
        requires
            x >= 1,
    ;
}

/// A divisor is doubled until the quotient is below 2^53, and no further than leaves it
/// below 2^52 of it where there is one.
proof fn lemma_doublings(n: nat, d: nat)
    requires
        d > 0,
    ensures
        n < two_to(53) * (d * two_to(doublings(n, d))),
        doublings(n, d) > 0 ==> n >= two_to(52) * (d * two_to(doublings(n, d))),
    decreases n - d,
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(0) == 1);
    let most = two_to(53);
    if n < most * d || n < 2 * d {
        assert(most * d >= 2 * d) by (nonlinear_arith)
            requires
                most >= 2,
        ;
        assert(d * 1 == d);
    } else {
        lemma_doublings(n, 2 * d);
        let more = doublings(n, 2 * d);
        let x = two_to(more);
        assert(two_to(1 + more) == 2 * x);
        assert((2 * d) * x == d * (2 * x)) by (nonlinear_arith);
        if more == 0 {
            assert(two_to(52) * (d * 2) == most * d) by (nonlinear_arith)
                requires
                    most == 2 * two_to(52),
            ;
        }
    }
}

/// The whole number nearest to a fraction is no more than half from it.
proof fn lemma_rounded_near(n: int, d: int)
    requires
        d > 0,
        n >= 0,
    ensures
        -d <= 2 * (rounded(n, d, Half::Even) * d - n) <= d,
        rounded(n, d, Half::Even) >= 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    vstd::arithmetic::div_mod::lemma_mod_bound(n, d);
    let low = n / d;
    assert(low >= 0) by (nonlinear_arith)
        requires
            n == d * low + n % d,
            n % d < d,
            n >= 0,
            d > 0,
    ;
    assert(low * d == d * low) by (nonlinear_arith);
    assert((low + 1) * d == low * d + d) by (nonlinear_arith);
}

/// The parts of the nearest double of a fraction: how often the divisor is doubled, and the
/// 53 binary digits.
proof fn lemma_parts(n: nat, d: nat) -> (parts: (nat, int))
    requires
        d > 0,
    ensures
        ({
            let (p, r) = parts;
            let units = n * two_to(1074);
            let by = d * two_to(p);
            &&& nearest_size(n, d) == p * two_to(52) + r
            &&& by > 0
            &&& units < two_to(53) * by
            &&& p > 0 ==> units >= two_to(52) * by && r >= two_to(52)
            &&& 0 <= r <= two_to(53)
            &&& -by <= 2 * (r * by - units) <= by
        }),
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    let units = n * two_to(1074);
    lemma_doublings(units, d);
    let p = doublings(units, d);
    lemma_two_to_sum(p, 0);
    let by = d * two_to(p);
    let x = two_to(p);
    assert(d * x > 0) by (nonlinear_arith)
        requires
            d > 0,
            x > 0,
    ;
    let r = rounded(units as int, by as int, Half::Even);
    lemma_rounded_near(units as int, by as int);
    let most = two_to(53);
    assert(r <= most) by (nonlinear_arith)
        requires
            2 * (r * by - units) <= by,
            units < most * by,
            by > 0,
    ;
    if p > 0 {
        let least = two_to(52);
        assert(r >= least) by (nonlinear_arith)
            requires
                -by <= 2 * (r * by - units),
                units >= least * by,
                by > 0,
        ;
    }
    (p, r)
}

/// The double that has these parts is the digits times the power.
proof fn lemma_scaled_parts(p: nat, r: int)
    requires
        0 <= r <= two_to(53),
        p > 0 ==> r >= two_to(52),
        p * two_to(52) + r < 2047 * two_to(52),
    ensures
        scaled((p * two_to(52) + r) as u64) == r * two_to(p),
        scaled((two_to(63) + (p * two_to(52) + r)) as u64) == -(r * two_to(p)),
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    assert(two_to(0) == 1);
    assert(two_to(1) == 2) by (compute);
    let whole = two_to(52) as int;
    let size = p * whole + r;
    let minus = two_to(63) as int + size;
    assert(size >= 0 && minus < 0x1_0000_0000_0000_0000);
    let bits = size as u64;
    let below = minus as u64;
    // The power and the digits that the bits have.
    let (power, digits) = if r < whole {
        (0int, r)
    } else if r < 2 * whole {
        (p as int + 1, r - whole)
    } else {
        (p as int + 2, 0int)
    };
    assert(size == power * whole + digits);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(size, whole, power, digits);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(size, two_to(63) as int, 0, size);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        minus,
        two_to(63) as int,
        1,
        size,
    );
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        minus,
        whole,
        2048 + power,
        digits,
    );
    assert(bits as nat / two_to(52) % 2048 == power);
    assert(below as nat / two_to(52) % 2048 == power);
    assert(bits as nat % two_to(52) == digits);
    assert(below as nat % two_to(52) == digits);
    assert(bits as nat / two_to(63) == 0);
    assert(below as nat / two_to(63) == 1);
    let value = if power == 0 {
        digits
    } else {
        (whole + digits) * two_to((power - 1) as nat)
    };
    assert(value == r * two_to(p)) by {
        if r < whole {
            assert(p == 0);
        } else if r < 2 * whole {
            assert(whole + digits == r);
        } else {
            assert(r == 2 * whole);
            assert(two_to(p + 1) == 2 * two_to(p));
            let x = two_to(p);
            assert(whole * (2 * x) == (2 * whole) * x) by (nonlinear_arith);
        }
    }
}

/// What the nearest double of a whole number that a field holds is: a double, no more than
/// twice as far from 0, and the number itself up to 2^53.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_nearest_whole(n: int)
    requires
        -two_to(63) <= n <= two_to(63),
    ensures
        nearest(n, 1) is Some,
        -2 * abs(n) * two_to(1074) <= scaled(nearest(n, 1)->0) <= 2 * abs(n) * two_to(1074),
        abs(n) <= two_to(53) ==> scaled(nearest(n, 1)->0) == n * two_to(1074),
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let m = abs(n) as nat;
    let unit = two_to(1074);
    let units = m * unit;
    lemma_two_to_sum(1074, 0);
    let (p, r) = lemma_parts(m, 1);
    let x = two_to(p);
    assert(1 * x == x);
    // At most 2^63 is doubled for at most 2^1086 of the units.
    if p > 1100 {
        lemma_two_to_sum(64, 1074);
        lemma_two_to_grows(1138, p + 52);
        lemma_two_to_sum(p, 52);
        assert(two_to(64) == 0x1_0000_0000_0000_0000) by (compute);
        assert(units < two_to(64) * unit) by (nonlinear_arith)
            requires
                units == m * unit,
                m < two_to(64),
                unit > 0,
        ;
        assert(two_to(52) * x == x * two_to(52)) by (nonlinear_arith);
        assert(false);
    }
    let whole = two_to(52);
    assert(p * whole + r < 2047 * whole) by (nonlinear_arith)
        requires
            p <= 1100,
            r <= 2 * whole,
            whole > 0,
    ;
    lemma_scaled_parts(p, r);
    let size = p * whole + r;
    assert(nearest_size(m, 1) == size);
    let near = r * x;
    assert(near >= 0) by (nonlinear_arith)
        requires
            r >= 0,
            x > 0,
            near == r * x,
    ;
    assert(near <= 2 * units) by {
        if p == 0 {
            assert(two_to(0) == 1);
            assert(x == 1);
            assert(near == r);
        } else {
            assert(units >= whole * x);
            assert(x <= units) by (nonlinear_arith)
                requires
                    units >= whole * x,
                    whole >= 1,
                    x > 0,
            ;
        }
    }
    assert(2 * units == 2 * abs(n) * unit) by (nonlinear_arith)
        requires
            units == m * unit,
            m == abs(n),
    ;
    assert(nearest(n, 1) is Some);
    let bound = 2 * units;
    assert(-2 * abs(n) * unit == -bound && 2 * abs(n) * unit == bound) by (nonlinear_arith)
        requires
            bound == 2 * units,
            units == m * unit,
            m == abs(n),
    ;
    assert(scaled(nearest(n, 1)->0) == (if n < 0 {
        -near
    } else {
        near as int
    }));
    assert(-bound <= scaled(nearest(n, 1)->0) <= bound);
    if abs(n) <= two_to(53) {
        // The digits are the units over the power, with nothing left over.
        if p > 1075 {
            lemma_two_to_grows(1076, p);
            lemma_two_to_sum(2, 1074);
            lemma_two_to_sum(1076, 52);
            lemma_two_to_sum(53, 1074);
            lemma_two_to_grows(53 + 1074, 1076 + 52);
            assert(units <= two_to(53) * unit) by (nonlinear_arith)
                requires
                    units == m * unit,
                    m <= two_to(53),
                    unit > 0,
            ;
            assert(whole * x >= whole * two_to(1076)) by (nonlinear_arith)
                requires
                    x >= two_to(1076),
            ;
            assert(two_to(1076) * whole == whole * two_to(1076)) by (nonlinear_arith);
            assert(false);
        }
        let k: int = if p <= 1074 {
            lemma_two_to_sum((1074 - p) as nat, p);
            let y = two_to((1074 - p) as nat);
            assert(units == (m * y) * x) by (nonlinear_arith)
                requires
                    units == m * unit,
                    unit == y * x,
            ;
            (m * y) as int
        } else {
            assert(p == 1075);
            lemma_two_to_sum(52, 1075);
            lemma_two_to_sum(53, 1074);
            assert(two_to(1075) == 2 * unit);
            assert(m == two_to(53)) by (nonlinear_arith)
                requires
                    units == m * unit,
                    units >= whole * x,
                    x == 2 * unit,
                    m <= two_to(53),
                    two_to(53) == 2 * whole,
                    unit > 0,
            ;
            assert(units == whole * x) by (nonlinear_arith)
                requires
                    units == m * unit,
                    x == 2 * unit,
                    m == 2 * whole,
            ;
            whole as int
        };
        assert(r == k) by (nonlinear_arith)
            requires
                -x <= 2 * (r * x - units) <= x,
                units == k * x,
                x > 0,
        ;
        assert(near == units);
        assert(n * unit == (if n < 0 {
            -units
        } else {
            units as int
        })) by (nonlinear_arith)
            requires
                units == m * unit,
                m == (if n < 0 {
                    -n
                } else {
                    n
                }),
        ;
    }
}

pub(super) open spec fn abs(n: int) -> int {
    if n < 0 {
        -n
    } else {
        n
    }
}

/// The double nearest to a whole number written over a divisor is that of the number.
proof fn lemma_nearest_over(n: int, d: int)
    requires
        d > 0,
    ensures
        nearest(n * d, d) == nearest(n, 1),
{
    assert((n * d < 0) == (n < 0) && abs(n * d) == abs(n) * d) by (nonlinear_arith)
        requires
            d > 0,
            abs(n) == (if n < 0 {
                -n
            } else {
                n
            }),
            abs(n * d) == (if n * d < 0 {
                -(n * d)
            } else {
                n * d
            }),
    ;
    lemma_size_scaled(abs(n) as nat, 1, d as nat);
    assert(1 * d == d);
}

/// A fraction that has no nearest double is past 2^1023.
proof fn lemma_past_greatest(n: int, d: int)
    requires
        d > 0,
        nearest(n, d) is None,
    ensures
        abs(n) >= d * two_to(1023),
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    let m = abs(n) as nat;
    let (p, r) = lemma_parts(m, d as nat);
    let whole = two_to(52);
    assert(p >= 2045) by (nonlinear_arith)
        requires
            p * whole + r >= 2047 * whole,
            r <= 2 * whole,
            whole > 0,
    ;
    let x = two_to(p);
    let unit = two_to(1074);
    let least = two_to(1023);
    lemma_two_to_grows(1023 + 1074, p + 52);
    lemma_two_to_sum(1023, 1074);
    lemma_two_to_sum(p, 52);
    let units = m * unit;
    assert(units >= whole * (d * x));
    assert(m >= d * least) by (nonlinear_arith)
        requires
            units == m * unit,
            units >= whole * (d * x),
            x * whole >= least * unit,
            d > 0,
            unit > 0,
    ;
}

/// The real that the cast of a number gives.
pub(super) open spec fn real_of(x: Value) -> Value {
    match x {
        Value::Int(n) => Value::Real(nearest(n, 1)->0),
        _ => x,
    }
}

/// A number that a field holds: a whole number of 64 bits or a double.
pub(super) open spec fn held_number(x: Value) -> bool {
    x is Real || (x matches Value::Int(n) && -two_to(63) <= n <= two_to(63))
}

/// The units of what the casts give are within twice the magnitudes, and are the units of
/// the numbers where each whole one is at most 2^53.
proof fn lemma_cast_units(xs: Seq<Value>, ms: Seq<Value>)
    requires
        ms == xs.map_values(|x: Value| real_of(x)),
        forall|i: int| 0 <= i < xs.len() ==> held_number(#[trigger] xs[i]),
    ensures
        -2 * magnitude(xs) <= added(ms, |v: Value| units(v)) <= 2 * magnitude(xs),
        (forall|i: int|
            0 <= i < xs.len() ==> (#[trigger] xs[i] matches Value::Int(n) ==> abs(n) <= two_to(53)))
            ==> added(ms, |v: Value| units(v)) == added(xs, |v: Value| units(v)),
    decreases xs.len(),
{
    let u = |v: Value| units(v);
    if xs.len() == 0 {
        reveal_with_fuel(Seq::fold_left, 2);
        assert(ms =~= Seq::empty());
        assert(added(ms, u) == 0 && added(xs, u) == 0 && magnitude(xs) == 0);
    } else {
        let less = xs.drop_last();
        assert(ms.drop_last() =~= less.map_values(|x: Value| real_of(x)));
        assert forall|i: int| 0 <= i < less.len() implies held_number(#[trigger] less[i]) by {
            assert(less[i] == xs[i]);
        }
        lemma_cast_units(less, ms.drop_last());
        lemma_added_end(xs, u);
        lemma_added_end(ms, u);
        let last = xs.last();
        assert(held_number(xs[xs.len() - 1]));
        assert(ms.last() == real_of(last));
        match last {
            Value::Int(n) => {
                lemma_nearest_whole(n);
                lemma_two_to_sum(1074, 0);
                let unit = two_to(1074);
                assert(-2 * abs(n) * unit == -2 * (abs(n) * unit) && 2 * abs(n) * unit == 2 * (abs(
                    n,
                ) * unit)) by (nonlinear_arith);
                assert(abs(n * unit) == abs(n) * unit) by (nonlinear_arith)
                    requires
                        unit > 0,
                        abs(n) == (if n < 0 {
                            -n
                        } else {
                            n as int
                        }),
                        abs(n * unit) == (if n * unit < 0 {
                            -(n * unit)
                        } else {
                            n * unit
                        }),
                ;
                assert(units(last) == n * unit);
                assert(units(ms.last()) == scaled(nearest(n, 1)->0));
                assert(magnitude(xs) == magnitude(less) + abs(n * unit));
            },
            _ => {
                assert(last is Real);
                assert(units(ms.last()) == units(last));
                assert(magnitude(xs) == magnitude(less) + abs(units(last)));
            },
        }
        if forall|i: int|
            0 <= i < xs.len() ==> (#[trigger] xs[i] matches Value::Int(n) ==> abs(n) <= two_to(
                53,
            )) {
            assert forall|i: int| 0 <= i < less.len() implies (
            #[trigger] less[i] matches Value::Int(n) ==> abs(n) <= two_to(53)) by {
                assert(less[i] == xs[i]);
            }
        }
    }
}

proof fn lemma_added_end(xs: Seq<Value>, f: spec_fn(Value) -> int)
    requires
        xs.len() > 0,
    ensures
        added(xs, f) == added(xs.drop_last(), f) + f(xs.last()),
{
    reveal_with_fuel(Seq::fold_left, 2);
}

/// Where all are whole and their sums are exact, the sum of the fractions is their sum,
/// each is at most 2^53 and so is the sum.
#[verifier::spinoff_prover]
proof fn lemma_exact_parts(xs: Seq<Value>) -> (all: int)
    requires
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Int,
    ensures
        sum(xs) == (all, 1int),
        sum(above_zero(xs)).1 == 1,
        sum(below_zero(xs)).1 == 1,
        all == sum(above_zero(xs)).0 + sum(below_zero(xs)).0,
        sum(above_zero(xs)).0 >= 0,
        sum(below_zero(xs)).0 <= 0,
        forall|i: int|
            0 <= i < xs.len() ==> sum(below_zero(xs)).0 <= (#[trigger] xs[i])->Int_0 <= sum(
                above_zero(xs),
            ).0,
        added(xs, |v: Value| units(v)) == all * two_to(1074),
    decreases xs.len(),
{
    reveal(Seq::filter);
    let u = |v: Value| units(v);
    if xs.len() == 0 {
        reveal_with_fuel(Seq::fold_left, 2);
        assert(above_zero(xs) =~= Seq::empty());
        assert(below_zero(xs) =~= Seq::empty());
        reveal_with_fuel(sum, 2);
        assert(0 * two_to(1074) == 0);
        0
    } else {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] is Int by {
            assert(less[i] == xs[i]);
        }
        let before = lemma_exact_parts(less);
        let last = xs.last();
        assert(xs[xs.len() - 1] is Int);
        let n = last->Int_0;
        let (up, down) = (above_zero(xs), below_zero(xs));
        reveal_with_fuel(sum, 2);
        if n > 0 {
            assert(up =~= above_zero(less).push(last));
            assert(down =~= below_zero(less));
            assert(up.drop_last() =~= above_zero(less));
        } else if n < 0 {
            assert(up =~= above_zero(less));
            assert(down =~= below_zero(less).push(last));
            assert(down.drop_last() =~= below_zero(less));
        } else {
            assert(up =~= above_zero(less));
            assert(down =~= below_zero(less));
        }
        lemma_added_end(xs, u);
        let unit = two_to(1074);
        assert((before + n) * unit == before * unit + n * unit) by (nonlinear_arith);
        assert forall|i: int| 0 <= i < xs.len() implies sum(down).0 <= (#[trigger] xs[i])->Int_0
            <= sum(up).0 by {
            if i < less.len() {
                assert(less[i] == xs[i]);
            }
        }
        before + n
    }
}

/// The total that the module reads of the casts is a sum that the meaning allows of the
/// numbers.
pub(super) proof fn lemma_cast_total(xs: Seq<Value>, ms: Seq<Value>)
    requires
        xs.len() > 0,
        ms == xs.map_values(|x: Value| real_of(x)),
        forall|i: int| 0 <= i < xs.len() ==> held_number(#[trigger] xs[i]),
    ensures
        total(ms) is Real || total(ms) is Missing,
        exists|x: Value| #[trigger]
            summed(xs, x) && key(x) == key(total(ms)) && (x is Missing <==> total(ms) is Missing),
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let u = |v: Value| units(v);
    assert forall|i: int| 0 <= i < ms.len() implies #[trigger] ms[i] is Real by {
        assert(held_number(xs[i]));
    }
    assert(plain_numbers(ms));
    lemma_sum_units(ms);
    assert(sum(ms).1 > 0);
    let n = sum(ms).0;
    let d = sum(ms).1;
    let read = added(ms, u);
    let unit = two_to(1074);
    lemma_two_to_sum(1074, 0);
    assert(ms[0] is Real);
    assert(total(ms) == real_value(n, d));
    lemma_cast_units(xs, ms);
    if exact_sums(xs) {
        let all = lemma_exact_parts(xs);
        assert(exact_limit() == two_to(53));
        assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i] matches Value::Int(m)
            ==> abs(m) <= two_to(53)) by {
            assert(xs[i] is Int);
        }
        assert(read == all * unit);
        assert(n == all * d) by (nonlinear_arith)
            requires
                n * unit == read * d,
                read == all * unit,
                unit > 0,
        ;
        lemma_nearest_over(all, d);
        lemma_nearest_whole(all);
        let r = nearest(all, 1)->0;
        assert(total(ms) == Value::Real(r));
        assert(total(xs) == Value::Int(all));
        assert(key(total(xs)) == key(total(ms)));
        assert(summed(xs, total(xs)));
    } else if total(ms) is Missing {
        lemma_past_greatest(n, d);
        let most = two_to(1023);
        lemma_two_to_sum(1023, 1074);
        lemma_two_to_sum(2096, 1);
        assert(two_to(1) == 2) by (compute);
        let high = two_to(2096);
        let size = abs(read);
        assert(size >= most * unit) by (nonlinear_arith)
            requires
                n * unit == read * d,
                abs(n) >= d * most,
                size == abs(read),
                d > 0,
                unit > 0,
        ;
        assert(size <= 2 * magnitude(xs));
        assert(most * unit == high * 2);
        assert(past_doubles(xs));
        assert(summed(xs, Value::Missing));
    } else {
        let x = total(ms);
        assert(summed(xs, x));
    }
}

// ---- What a column of a sum says
/// What `sum()` of no number gives (the profile's `sum_empty`).
pub open spec fn nothing_sum(e: Env) -> Value {
    if second(e, "cql:sum_empty"@) {
        Value::Missing
    } else {
        Value::Int(0)
    }
}

/// Whether a value is the sum of some numbers that are there.
pub open spec fn sum_of(xs: Seq<Value>, v: Value) -> bool {
    exists|x: Value| #[trigger]
        summed(xs, x) && key(x) == key(v) && (x is Missing <==> v is Missing)
}

/// Whether the values of a field are ones that `sum()` is said of.
pub open spec fn summable(read: Events, f: Text) -> bool {
    plain_in(read, f) && no_truths(read, f)
}

/// What the column of `sum()` of a field says of the events it reads.
pub open spec fn says_sum(f: Text) -> Said {
    |e: Env, read: Events, v: Value|
        a_number(v) && (summable(read, f) ==> if numbers_of(read, f).len() > 0 {
            sum_of(numbers_of(read, f), v)
        } else {
            v == nothing_sum(e)
        })
}

/// What the aggregate writes: a double, no value where the sum is past every double, or
/// the text that says that it read no number.
pub open spec fn says_summed(f: Text) -> Said {
    |e: Env, read: Events, v: Value|
        (v is Real || v is Missing || v == Value::Str("nothing"@)) && (summable(read, f)
            ==> if numbers_of(read, f).len() > 0 {
            !(v is Str) && sum_of(numbers_of(read, f), v)
        } else {
            v == Value::Str("nothing"@)
        })
}

/// What the `map` makes of what the aggregate wrote.
pub open spec fn summed_shown(e: Env, v: Value) -> Value {
    if v == Value::Str("nothing"@) {
        nothing_sum(e)
    } else {
        v
    }
}

/// What the `map` makes of the column of the aggregate is what `sum()` says.
pub(in crate::cql) proof fn lemma_sum_shown(f: Text, e: Env, read: Events, v: Value)
    requires
        says_summed(f)(e, read, v),
    ensures
        says_sum(f)(e, read, summed_shown(e, v)),
{
    assert(a_number(summed_shown(e, v)));
}

/// The number that a cast to a real gives of a value.
pub open spec fn cast_real(v: Value) -> Value {
    cast(v, Kind::Real, None, Fraction::Cut)
}

/// The cast of a value that is no bool is the double of the number that it is.
proof fn lemma_cast_number(v: Value)
    requires
        plain(v),
        !(v is Bool),
    ensures
        cast_real(v) == real_of(number_of(v)),
        !(number_of(v) is Missing) ==> held_number(number_of(v)),
        cast_real(v) is Real || cast_real(v) is Missing,
        one(cast_real(v)) == cast_real(v),
{
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    match number_of(v) {
        Value::Int(n) => {
            lemma_nearest_whole(n);
        },
        _ => {},
    }
}

proof fn lemma_present_cast(xs: Seq<Value>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i] is Missing || held_number(xs[i])),
    ensures
        present(xs.map_values(|x: Value| real_of(x))) == present(xs).map_values(
            |x: Value| real_of(x),
        ),
        forall|i: int| 0 <= i < present(xs).len() ==> held_number(#[trigger] present(xs)[i]),
    decreases xs.len(),
{
    reveal(Seq::filter);
    let r = |x: Value| real_of(x);
    let ms = xs.map_values(r);
    if xs.len() == 0 {
        assert(present(ms) =~= present(xs).map_values(r));
    } else {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i] is Missing
            || held_number(less[i])) by {
            assert(less[i] == xs[i]);
        }
        lemma_present_cast(less);
        assert(ms.drop_last() =~= less.map_values(r));
        assert(ms.last() == real_of(xs.last()));
        assert(xs.last() == xs[xs.len() - 1]);
        if xs.last() is Missing {
            assert(present(ms) =~= present(less.map_values(r)));
            assert(present(xs) =~= present(less));
        } else {
            assert(present(xs) =~= present(less).push(xs.last()));
            assert(present(ms) =~= present(less.map_values(r)).push(real_of(xs.last())));
            assert(present(ms) =~= present(xs).map_values(r));
        }
    }
}

/// The total of some doubles is a double or none.
proof fn lemma_doubles_total(ms: Seq<Value>)
    requires
        ms.len() > 0,
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] ms[i] is Real,
    ensures
        total(ms) is Real || total(ms) is Missing,
        total(ms) == real_value(sum(ms).0, sum(ms).1),
{
    assert(ms[0] is Real);
}

/// The sum that the module reads, in the order it picks, says what the meaning says of the
/// events in the order of `turn`.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sum_said(
    g0: Ground,
    s: Shape,
    rows: Table,
    f: Text,
    turn: Seq<int>,
    order: Seq<int>,
    env: Env,
    v: Value,
)
    requires
        f.len() > 0,
        is_order(turn, rows.len()),
        is_order(order, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> fit(g0, s, (#[trigger] rows[i]).row),
        v == (if present(through(order, cast_base(g0, s, rows, f))).len() == 0 {
            Value::Str("nothing"@)
        } else {
            total(present(through(order, cast_base(g0, s, rows, f))))
        }),
    ensures
        says_summed(f)(env, arranged(events(g0, s, rows), turn), v),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    let n = rows.len();
    let base = cast_base(g0, s, rows, f);
    let read = arranged(events(g0, s, rows), turn);
    let ms = present(through(order, base));
    let u = |v: Value| units(v);
    let c = |v: Value| one_of(v);
    assert forall|i: int| 0 <= i < n implies (#[trigger] base[i] is Real || base[i] is Missing) by {
        lemma_cast_shape(field(asked(g0, s.query, s.cols, rows[i].row), f));
    }
    assert forall|i: int| 0 <= i < ms.len() implies #[trigger] ms[i] is Real by {
        let mine = through(order, base);
        mine.lemma_filter_pred(|v: Value| !(v is Missing), i);
        assert(ms.contains(ms[i]));
        mine.lemma_filter_contains_rev(|v: Value| !(v is Missing), ms[i]);
        let k = choose|k: int| 0 <= k < mine.len() && mine[k] == ms[i];
        assert(0 <= order[k] < base.len());
    }
    if ms.len() > 0 {
        lemma_doubles_total(ms);
    }
    if summable(read, f) {
        let other = number_base(g0, s, rows, f);
        assert forall|i: int| 0 <= i < n implies #[trigger] base[i] == real_of(other[i]) && (
        other[i] is Missing || held_number(other[i])) by {
            let value = field(asked(g0, s.query, s.cols, rows[i].row), f);
            lemma_order_covers(turn, n, i);
            let j = choose|j: int| 0 <= j < turn.len() && turn[j] == i;
            assert(read[j] == events(g0, s, rows)[turn[j]]);
            assert(read[j](f) == value);
            lemma_cast_number(value);
        }
        assert forall|j: int| 0 <= j < turn.len() implies 0 <= #[trigger] turn[j] < base.len() by {}
        let meant = through(turn, other);
        let mapped = read.map_values(|e: Event| number_of(e(f)));
        assert(mapped =~= meant) by {
            assert forall|j: int| 0 <= j < mapped.len() implies mapped[j] == meant[j] by {
                assert(read[j] == events(g0, s, rows)[turn[j]]);
            }
        }
        lemma_numbers_of_present(mapped);
        let xs = numbers_of(read, f);
        assert(xs == present(meant));
        assert forall|i: int| 0 <= i < meant.len() implies (#[trigger] meant[i] is Missing
            || held_number(meant[i])) by {
            assert(0 <= turn[i] < base.len());
            assert(base[turn[i]] == real_of(other[turn[i]]));
        }
        lemma_present_cast(meant);
        let theirs = through(turn, base);
        assert(theirs =~= meant.map_values(|x: Value| real_of(x))) by {
            assert forall|j: int| 0 <= j < theirs.len() implies theirs[j] == real_of(meant[j]) by {
                assert(0 <= turn[j] < base.len());
                assert(base[turn[j]] == real_of(other[turn[j]]));
            }
        }
        let ys = present(theirs);
        assert(ys == xs.map_values(|x: Value| real_of(x)));
        lemma_added_orders(base, order, turn, u);
        lemma_added_orders(base, order, turn, c);
        lemma_added_present(through(order, base));
        lemma_added_present(theirs);
        assert(ms.len() == xs.len());
        if xs.len() > 0 {
            lemma_cast_total(xs, ys);
            assert forall|i: int| 0 <= i < ys.len() implies #[trigger] ys[i] is Real by {
                assert(held_number(xs[i]));
            }
            lemma_doubles_total(ys);
            assert(plain_numbers(ms));
            assert(plain_numbers(ys));
            lemma_sum_units(ms);
            lemma_sum_units(ys);
            lemma_same_total(sum(ms).0, sum(ms).1, sum(ys).0, sum(ys).1, added(ms, u));
            assert(total(ms) == total(ys));
            assert(sum_of(xs, total(ms)));
        }
    }
}

/// Two fractions of as many units are one double.
proof fn lemma_same_total(n: int, d: int, m: int, e: int, many: int)
    requires
        d > 0,
        e > 0,
        n * (two_to(1074) as int) == many * d,
        m * (two_to(1074) as int) == many * e,
    ensures
        real_value(n, d) == real_value(m, e),
{
    lemma_two_to_sum(1074, 0);
    let unit = two_to(1074) as int;
    lemma_nearest_units(n, d, many, 1);
    lemma_nearest_units(m, e, many, 1);
    assert(d * 1 == d && e * 1 == e);
}

proof fn lemma_cast_shape(v: Value)
    ensures
        cast_real(v) is Real || cast_real(v) is Missing,
        one(cast_real(v)) == cast_real(v),
{
}

/// What the module reads of each row.
pub open spec fn cast_base(g0: Ground, s: Shape, rows: Table, f: Text) -> Seq<Value> {
    Seq::new(rows.len(), |i: int| cast_real(field(asked(g0, s.query, s.cols, rows[i].row), f)))
}

/// What an aggregate that is `sum()` is read as.
proof fn lemma_sum_aggregate(
    j: formal::Json,
    column: Text,
    of: Term,
    m: formal::Json,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        dressed(j, m),
        put_in(aggregate_json(column, Agg::Sum(of)), "empty"@, formal::Json::Str("nothing"@), m),
    ensures
        a.name == column,
        a.agg is Sum,
        !a.each,
        a.order is None,
        a.condition is None,
        a.estimate is None,
        a.empty == Some(Value::Str("nothing"@)),
        a.of matches Some(x) && says_term(of.formal(), x),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("sum");
    reveal_strlit("estimate");
    reveal_strlit("empty");
    reveal_strlit("skip_missing");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("nothing");
    let base = aggregate_json(column, Agg::Sum(of));
    let all = seq![
        ("name"@, formal::Json::Str(column)),
        ("agg"@, formal::Json::Str("sum"@)),
        ("of"@, of.formal()),
    ];
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(base, "where"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(base, "order"@) is None);
    assert(get(base, "max"@) is None);
    assert(get(base, "estimate"@) is None);
    assert(get(base, "skip_missing"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "max"@) == get(base, "max"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    assert(get(j, "empty"@) == Some(formal::Json::Str("nothing"@)));
    reveal(form::agg);
}

/// An aggregate that is `sum()` of the cast of a field says what the module's column of
/// it says of the events of a group.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_in_sum(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
    m: formal::Json,
)
    requires
        dressed(j, m),
        put_in(aggregate_json(column, Agg::Sum(term)), "empty"@, formal::Json::Str("nothing"@), m),
        f.len() > 0,
        reads_as(
            names,
            s.query,
            s.cols,
            term,
            |q: Asked| field(q, f),
            |e: Env, v: Value| cast_real(v),
        ),
    ensures
        says_in(names, s, j, column, says_summed(f)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, says_summed(f), w, a, rows, members, turn, at, order) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
            members,
            rows.len(),
        ) && is_order(order, members.len()) {
            let g0 = ground(w);
            lemma_sum_aggregate(j, column, term, m, a);
            reveal(opentide_semantics::meaning::agg);
            let value = |row: Record| cast_real(field(asked(g0, s.query, s.cols, row), f));
            let good = |row: Record| fit(g0, s, row);
            let own = own_scope(a, at);
            let x = a.of->Some_0;
            assert forall|here: Scope|
                #![trigger within(here, own)]
                within(here, own) && good(here.row) implies crate::told::gives(
                w,
                x,
                here,
                value(here.row),
            ) by {
                lemma_cast_gives(names, s, term, f, w, x, here);
            }
            lemma_values_of_members(w, a, rows, members, turn, own, value, good);
            let sub = those(rows, members);
            let made = opentide_semantics::meaning::agg(w, a);
            let v = opentide_semantics::aggregate::exact(
                w.env,
                made,
                rows,
                members,
                turn,
                own,
            )->Ok_0.0;
            let picked = choose|o: Seq<int>|
                #![trigger read_in(sub, value, o)]
                is_order(o, members.len()) && v == aggregated(
                    w.env,
                    a,
                    read_in(sub, value, o),
                    present(read_in(sub, value, o)),
                );
            let base = cast_base(g0, s, sub, f);
            assert(read_in(sub, value, picked) =~= through(picked, base));
            let ms = present(through(picked, base));
            assert forall|i: int| 0 <= i < through(picked, base).len() implies a_number(
                #[trigger] through(picked, base)[i],
            ) by {
                assert(0 <= picked[i] < base.len());
                lemma_cast_shape(field(asked(g0, s.query, s.cols, sub[picked[i]].row), f));
            }
            assert(v == (if ms.len() == 0 {
                Value::Str("nothing"@)
            } else {
                total(ms)
            })) by {
                lemma_summed_numbers(through(picked, base));
                reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
            }
            assert forall|i: int| 0 <= i < sub.len() implies fit(
                g0,
                s,
                (#[trigger] sub[i]).row,
            ) by {
                assert(0 <= members[i] < rows.len());
            }
            lemma_sum_said(g0, s, sub, f, order, picked, w.env, v);
        }
    }
}

proof fn lemma_cast_gives(
    names: Names,
    s: Shape,
    term: Term,
    f: Text,
    w: World,
    x: means::Term,
    here: Scope,
)
    requires
        has_plans(w, names),
        says_term(term.formal(), x),
        reads_as(
            names,
            s.query,
            s.cols,
            term,
            |q: Asked| field(q, f),
            |e: Env, v: Value| cast_real(v),
        ),
        fit(ground(w), s, here.row),
    ensures
        gives(w, x, here, cast_real(field(asked(ground(w), s.query, s.cols, here.row), f))),
{
    hide(has_plans);
    hide(crate::cql::flow::sound);
    hide(crate::cql::flow::asked);
    assert(crate::cql::flow::sound(ground(w), s.query, s.cols, here.row));
    assert(worth(w, term, here, cast_real(field(asked(ground(w), s.query, s.cols, here.row), f))));
}

} // verus!
