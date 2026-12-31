//! How far values lie apart, and the value below which some of them lie
//! (specs/mir.md, "Aggregates"): exact, and rounded once.

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{
    deviation as formal_deviation, exact_variance, percentile as formal_percentile, sort_of,
    spread, squares, sum, variance as formal_variance,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{RealFunction, real_function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::is_percent;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number as numbers;
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Meant, two_to};
use opentide_semantics::words::{Half, Method, OfOne, Over};

use crate::arithmetic::{duration, time};
use crate::big::Big;
use crate::bounds::Unsettled;
use crate::keyed::again;
use crate::ratio::{Ratio, Signed, fraction, lowered, real_value, rounded, signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::root::root;
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_grows;
use crate::sums::{Sort, added_up, sorted_as};
#[cfg(verus_keep_ghost)]
use crate::sums::{adds, lemma_same_real, means_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

verus! {

/// One more square added, in units of the unit's square.
proof fn lemma_squared(n: int, d: int, m: int, e: int, squares: int, one: int, unit: int)
    requires
        squares * d == n * (unit * unit),
        one * e == m * unit,
    ensures
        (squares + one * one) * (d * (e * e)) == (n * (e * e) + m * m * d) * (unit * unit),
{
    assert((one * one) * (e * e) == (m * m) * (unit * unit)) by (nonlinear_arith)
        requires
            one * e == m * unit,
    ;
    assert((squares * d) * (e * e) == (n * (unit * unit)) * (e * e)) by (nonlinear_arith)
        requires
            squares * d == n * (unit * unit),
    ;
    let (a, b, u) = (one * one, e * e, unit * unit);
    assert((squares + a) * (d * b) == (squares * d) * b + (a * b) * d) by (nonlinear_arith);
    assert((n * u) * b + ((m * m) * u) * d == (n * b + (m * m) * d) * u) by (nonlinear_arith);
}

/// The variance over whole units.
proof fn lemma_variance(
    n: int,
    d: int,
    s: int,
    t: int,
    all: int,
    square: int,
    unit: int,
    many: int,
    rest: int,
)
    requires
        d > 0,
        t > 0,
        unit > 0,
        many > 0,
        rest > 0,
        all * d == n * unit,
        square * t == s * (unit * unit),
    ensures
        many * rest * t * (d * d) > 0,
        many * rest * (unit * unit) > 0,
        (many * s * (d * d) - n * n * t) * (many * rest * (unit * unit)) == (many * square - all
            * all) * (many * rest * t * (d * d)),
{
    let (dd, uu, mr) = (d * d, unit * unit, many * rest);
    assert(dd > 0 && uu > 0 && mr > 0) by (nonlinear_arith)
        requires
            d > 0,
            unit > 0,
            many > 0,
            rest > 0,
            dd == d * d,
            uu == unit * unit,
            mr == many * rest,
    ;
    assert(mr * t > 0) by (nonlinear_arith)
        requires
            mr > 0,
            t > 0,
    ;
    assert(mr * t * dd > 0) by (nonlinear_arith)
        requires
            mr * t > 0,
            dd > 0,
    ;
    assert(mr * uu > 0) by (nonlinear_arith)
        requires
            mr > 0,
            uu > 0,
    ;
    assert((all * all) * dd == (n * n) * uu) by (nonlinear_arith)
        requires
            all * d == n * unit,
            dd == d * d,
            uu == unit * unit,
    ;
    let (nn, aa, sq) = (n * n, all * all, many * square);
    let (x, y, tdd) = (many * s * dd, nn * t, t * dd);
    assert(x * uu == (many * dd) * (s * uu)) by (nonlinear_arith)
        requires
            x == many * s * dd,
    ;
    assert((many * dd) * (square * t) == sq * tdd) by (nonlinear_arith)
        requires
            sq == many * square,
            tdd == t * dd,
    ;
    assert(y * uu == t * (nn * uu)) by (nonlinear_arith)
        requires
            y == nn * t,
    ;
    assert(t * (aa * dd) == aa * tdd) by (nonlinear_arith)
        requires
            tdd == t * dd,
    ;
    assert(x * uu == sq * tdd && y * uu == aa * tdd);
    let (left, right) = (x - y, sq - aa);
    assert(left * uu == right * tdd) by (nonlinear_arith)
        requires
            x * uu == sq * tdd,
            y * uu == aa * tdd,
            left == x - y,
            right == sq - aa,
    ;
    assert(left * (mr * uu) == mr * (left * uu)) by (nonlinear_arith);
    assert(mr * (right * tdd) == right * (mr * tdd)) by (nonlinear_arith);
    assert(mr * tdd == mr * t * dd) by (nonlinear_arith)
        requires
            tdd == t * dd,
    ;
}

} // verus!

/// The sum of the squares of some numbers, in units of 2^-2148.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
        unit.is() == two_to(1074),
    ensures
        ({
            let (n, d) = squares(values_of(*of));
            d > 0 && signed_of(r) * d == n * (unit.is() * unit.is())
        }),
)]
fn squared_up(of: &Vec<Value>, unit: &Big) -> Signed {
    let mut out = signed(0);
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = values_of(*of);
        let ghost u = unit.is() as int;
    }
    proof! {
        assert(0 * (u * u) == 0) by (nonlinear_arith);
        assert(all.take(0).len() == 0);
        lemma_grows(0, 1074);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            u == unit.is(),
            u == two_to(1074),
            forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
            squares(all.take(i as int)).1 > 0,
            signed_of(out) * squares(all.take(i as int)).1 == squares(all.take(i as int)).0 * (u * u),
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
            let (n, d) = squares(all.take(i as int));
            let (m, e) = numbers::fraction(next.last());
            if of@[i as int] is Real {
                assert(e == u && signed_of(one) == m);
            } else {
                assert(e == 1 && signed_of(one) == m * u);
                assert(signed_of(one) * 1 == signed_of(one));
            }
            lemma_squared(n, d, m, e, signed_of(out), signed_of(one), u);
            assert(d * (e * e) > 0) by (nonlinear_arith) requires d > 0, e > 0;
        }
        out = out.plus(&one.times(&one));
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// The exact variance of some values, or what they have in place of one.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        of@.len() > 0,
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
    ensures
        match r {
            Ok(r) => {
                let (n, d) = exact_variance(values_of(*of), over);
                &&& d > 0 && r.under.is() > 0
                &&& n * r.under.is() == signed_of(r.top) * d
                &&& forall|made: spec_fn(int, int) -> Meant| #[trigger] spread(
                    values_of(*of), over, of_one, made) == made(n, d)
            },
            Err(r) => forall|made: spec_fn(int, int) -> Meant| #[trigger] spread(
                values_of(*of), over, of_one, made) == value_of(r),
        },
)]
fn spread_of(of: &Vec<Value>, over: Over, of_one: OfOne) -> Result<Ratio, Value> {
    let many = of.len();
    let rest = match over {
        Over::Sample => many - 1,
        Over::Population => many,
    };
    proof! { assert(values_of(*of).len() == many); }
    if rest == 0 {
        return Err(match of_one {
            OfOne::Zero => Value::Int(0),
            OfOne::Missing => Value::Missing,
        });
    }
    if !matches!(sorted_as(of), Sort::Ints | Sort::Reals) {
        return Err(Value::Missing);
    }
    let unit = Big::of(1).doubled(1074);
    proof! {
        assert(1 * two_to(1074) == two_to(1074));
        lemma_grows(0, 1074);
    }
    let sum_of = added_up(of, &unit);
    let squares_of = squared_up(of, &unit);
    let (many, rest) = (Big::of(many as u128), Big::of(rest as u128));
    let top = squares_of.by(&many).plus(&sum_of.times(&sum_of).turned());
    let under = many.times(&rest).times(&unit.times(&unit));
    proof! {
        let all = values_of(*of);
        let ((n, d), (s, t)) = (sum(all), squares(all));
        let a = signed_of(sum_of);
        let q = signed_of(squares_of);
        let m = many.is() as int;
        assert(d > 0 && t > 0);
        assert(q * m == m * q) by (nonlinear_arith);
        lemma_variance(n, d, s, t, a, q, unit.is() as int, m, rest.is() as int);
    }
    Ok(Ratio { top, under })
}

/// The variance of some values.
#[verus_spec(r =>
    requires
        of@.len() > 0,
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
    ensures
        value_of(r) == formal_variance(values_of(*of), over, of_one),
)]
pub(crate) fn variance(of: &Vec<Value>, over: Over, of_one: OfOne) -> Value {
    match spread_of(of, over, of_one) {
        Ok(by) => {
            proof! {
                let (n, d) = exact_variance(values_of(*of), over);
                lemma_same_real(n, d, signed_of(by.top), by.under.is() as int);
            }
            real_value(&by.top, &by.under)
        }
        Err(v) => v,
    }
}

/// The standard deviation of some values; `Unsettled` when `MOST_BITS`
/// (`crate::bounds`) do not settle it.
#[verus_spec(r =>
    requires
        of@.len() > 0,
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
    ensures
        r matches Ok(r) ==> value_of(r) == formal_deviation(values_of(*of), over, of_one),
)]
pub(crate) fn deviation(of: &Vec<Value>, over: Over, of_one: OfOne) -> Result<Value, Unsettled> {
    match spread_of(of, over, of_one) {
        Ok(by) => {
            let r = root(&by)?;
            proof! {
                reveal(real_function);
                let (n, d) = exact_variance(values_of(*of), over);
                lemma_over(n, d, signed_of(by.top), by.under.is() as int);
                assert(r == real_function(RealFunction::Sqrt, ratio_of(by), (n, d)));
            }
            Ok(match r {
                Some(bits) => Value::Real(bits),
                None => Value::Missing,
            })
        }
        Err(v) => Ok(v),
    }
}

verus! {

/// A part of a whole, rounded down, is no more than the whole: of `k`, `n` in
/// `under` hundredths.
proof fn lemma_part_down(n: int, under: int, k: int)
    requires
        0 <= n <= 100 * under,
        under > 0,
        k >= 0,
    ensures
        0 <= numbers::down(n * k, 100 * under) <= k,
        -k <= numbers::down(-(n * k), 100 * under) <= 0,
{
    let (x, m) = (n * k, 100 * under);
    assert(0 <= x <= m * k) by (nonlinear_arith)
        requires
            x == n * k,
            0 <= n <= m,
            k >= 0,
    ;
    lemma_fundamental_div_mod(x, m);
    lemma_fundamental_div_mod(-x, m);
    let (q, r) = (x / m, x % m);
    assert(0 <= q <= k) by (nonlinear_arith)
        requires
            x == m * q + r,
            0 <= r < m,
            0 <= x <= m * k,
            m > 0,
    ;
    let (q, r) = ((-x) / m, (-x) % m);
    assert(-k <= q <= 0) by (nonlinear_arith)
        requires
            -x == m * q + r,
            0 <= r < m,
            0 <= x <= m * k,
            m > 0,
    ;
}

} // verus!

/// The value below which p in a hundred of some lie, these being in order;
/// nothing when p is not from 0 to 100.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        of@.len() > 0,
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
    ensures
        r matches Some(r) ==> value_of(r) == formal_percentile(values_of(*of), value_of(*p), method),
        is_percent(value_of(*p)) ==> r is Some,
)]
pub(crate) fn percentile(of: &Vec<Value>, p: &Value, method: Method) -> Option<Value> {
    let many = of.len();
    proof_decl! { let ghost given = p; }
    let p = fraction(p);
    let hundred = Big::of(100).times(&p.under);
    proof! {
        assert(values_of(*of).len() == many);
        assert(hundred.is() > 0) by (nonlinear_arith)
            requires hundred.is() == 100 * p.under.is(), p.under.is() > 0;
        if is_percent(value_of(*given)) {
            reveal(is_percent);
            lemma_part_down(signed_of(p.top), p.under.is() as int, many as int);
            lemma_part_down(signed_of(p.top), p.under.is() as int, many - 1);
        }
    }
    if matches!(method, Method::Nearest) {
        let (low, _) = lowered(&p.top.by(&Big::of(many as u128)).turned(), &hundred)?;
        let nth = -low - 1;
        let at = if nth < 0 {
            0
        } else if nth >= many as i128 {
            many - 1
        } else {
            usize::try_from(nth).ok()?
        };
        proof! { assert(values_of(*of)[at as int] == value_of(of@[at as int])); }
        return Some(again(&of[at]));
    }
    let (low, part) = lowered(&p.top.by(&Big::of((many - 1) as u128)), &hundred)?;
    let low = usize::try_from(low).ok()?;
    if low >= many {
        return None;
    }
    let high = if low + 1 < many { low + 1 } else { low };
    proof! {
        assert(values_of(*of)[low as int] == value_of(of@[low as int]));
        assert(values_of(*of)[high as int] == value_of(of@[high as int]));
    }
    Some(between(of, low, high, &part, &hundred))
}

verus! {

/// The value this far between two.
pub open(crate) spec fn at_part(of: Seq<Meant>, low: int, high: int, part: int, y: int) -> Meant {
    let ((a, b), (g, h)) = (numbers::fraction(of[low]), numbers::fraction(of[high]));
    let (top, under) = (a * h * y + (g * b - a * h) * part, b * h * y);
    match sort_of(of) {
        opentide_semantics::aggregate::Sort::Ints | opentide_semantics::aggregate::Sort::Reals => {
            numbers::real_value(top, under)
        },
        opentide_semantics::aggregate::Sort::Durations => numbers::duration(
            numbers::rounded(top, under, Half::Even),
        ),
        opentide_semantics::aggregate::Sort::Times => numbers::time(
            numbers::rounded(top, under, Half::Even),
        ),
        opentide_semantics::aggregate::Sort::Mixed => Meant::Missing,
    }
}

} // verus!

/// The value this far between two.
#[verus_spec(r =>
    requires
        low < of@.len(),
        high < of@.len(),
        y.is() > 0,
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
    ensures
        value_of(r) == at_part(values_of(*of), low as int, high as int, part.is() as int, y.is() as int),
)]
fn between(of: &Vec<Value>, low: usize, high: usize, part: &Big, y: &Big) -> Value {
    let (a, g) = (fraction(&of[low]), fraction(&of[high]));
    let first = a.top.by(&g.under);
    let away = g.top.by(&a.under).plus(&a.top.by(&g.under).turned());
    let top = first.by(y).plus(&away.by(part));
    let bottom = a.under.times(&g.under);
    let under = bottom.times(y);
    proof! {
        assert(values_of(*of)[low as int] == value_of(of@[low as int]));
        assert(values_of(*of)[high as int] == value_of(of@[high as int]));
        assert(bottom.is() > 0) by (nonlinear_arith)
            requires bottom.is() == a.under.is() * g.under.is(), a.under.is() > 0, g.under.is() > 0;
        assert(under.is() > 0) by (nonlinear_arith)
            requires under.is() == bottom.is() * y.is(), bottom.is() > 0, y.is() > 0;
    }
    match sorted_as(of) {
        Sort::Ints | Sort::Reals => real_value(&top, &under),
        Sort::Durations => duration(rounded(&top, &under, Half::Even)),
        Sort::Times => time(rounded(&top, &under, Half::Even)),
        Sort::Mixed => Value::Missing,
    }
}
