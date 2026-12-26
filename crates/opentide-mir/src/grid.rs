//! The points of a `fill`: "every point `from + k·step` below `to`"
//! (specs/mir.md, "Plans").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, points};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;

use crate::apart::measured;
use crate::big::Big;
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::ratio::ratio_of;
use crate::ratio::{as_int, down, fraction, real_value, signed};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

verus! {

/// A number below 0 over one above it, rounded down, is below 0.
proof fn lemma_below(n: int, d: int)
    requires
        n < 0,
        d > 0,
    ensures
        formal::down(n, d) < 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    vstd::arithmetic::div_mod::lemma_mod_bound(n, d);
    let q = n / d;
    assert(q < 0) by (nonlinear_arith)
        requires
            d * q + n % d == n,
            n % d >= 0,
            n < 0,
            d > 0,
    ;
}

} // verus!

/// How many points there are.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(n) => n == points(value_of(*from), value_of(*to), value_of(*step)).len(),
            Err(why) => why == Ended::Lacks(Lacks::Range),
        },
)]
pub(crate) fn count(from: &Value, to: &Value, step: &Value) -> Result<u64, Ended> {
    let Some(away) = measured(from, to, step) else {
        return Ok(0);
    };
    let each = fraction(step);
    if away.top.is_below() || away.top.is_zero() || each.top.is_below() || each.top.is_zero() {
        return Ok(0);
    }
    proof_decl! {
        let ghost ((n, d), (m, e)) = (ratio_of(away), ratio_of(each));
    }
    proof! {
        assert(n * e > 0) by (nonlinear_arith) requires n > 0, e > 0;
        assert(d * m > 0) by (nonlinear_arith) requires d > 0, m > 0;
        lemma_below(-(n * e), d * m);
    }
    let Some(low) = down(
        &away.top.by(&each.under).turned(),
        &away.under.times(&each.top.size),
    ) else {
        return Err(Ended::Lacks(Lacks::Range));
    };
    if low == i64::MIN {
        return Err(Ended::Lacks(Lacks::Range));
    }
    #[expect(clippy::cast_sign_loss, reason = "it is above 0")]
    let n = -low as u64;
    Ok(n)
}

/// The point with this number.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        value_of(r) == nodes::point(value_of(*from), value_of(*step), k as int),
)]
pub(crate) fn point(from: &Value, step: &Value, k: u64) -> Value {
    let (x, y) = (fraction(from), fraction(step));
    let along = y.top.by(&Big::of(u128::from(k)));
    proof_decl! {
        let ghost ((n, d), (m, e)) = (ratio_of(x), ratio_of(y));
    }
    proof! {
        assert(m * (k as int) == (k as int) * m) by (nonlinear_arith);
        assert(d * e > 0) by (nonlinear_arith) requires d > 0, e > 0;
    }
    match (from, step) {
        (Value::Time(t), _) => match as_int(&signed(*t).plus(&along)) {
            Some(t) => Value::Time(t),
            None => Value::Missing,
        },
        (Value::Duration(t), _) => match as_int(&signed(*t).plus(&along)) {
            Some(t) => Value::Duration(t),
            None => Value::Missing,
        },
        (Value::Int(t), Value::Int(_)) => match as_int(&signed(*t).plus(&along)) {
            Some(t) => Value::Int(t),
            None => Value::Missing,
        },
        _ => real_value(
            &x.top.by(&y.under).plus(&along.by(&x.under)),
            &x.under.times(&y.under),
        ),
    }
}
