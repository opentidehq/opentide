//! `cast` (specs/mir.md, "Functions"): a value of another type.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Means, two_to};
use opentide_semantics::words::{Fraction, Half, Kind};

use crate::arithmetic::{duration, multiplied, time};
use crate::as_text::as_text;
use crate::big::Big;
#[cfg(verus_keep_ghost)]
use crate::compared::lemma_one_twice;
use crate::compared::{to_bool, to_ip};
use crate::keyed::{again, all_again, one};
use crate::moment;
use crate::numeral::number;
use crate::ratio::{Ratio, Signed, as_int, fraction, real_value, rounded, signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::read::characters;
#[cfg(verus_keep_ghost)]
use crate::sized::lemma_tens;
use crate::sized::{cut, tens};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

/// The number some digits write.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < s@.len() ==> '0' <= #[trigger] s@[i] <= '9',
    ensures
        r.is() == digits_value(s@),
)]
pub(crate) fn written(s: &Vec<char>) -> Big {
    let mut out = Big::of(0);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            forall|i: int| 0 <= i < s@.len() ==> '0' <= #[trigger] s@[i] <= '9',
            out.is() == digits_value(s@.take(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        proof! {
            let next = s@.take(i + 1);
            assert(next.drop_last() =~= s@.take(i as int));
            assert(next.last() == c);
        }
        out = out.times_digit(10, c as u32 - 48);
        i += 1;
    }
    proof! { assert(s@.take(i as int) =~= s@); }
    out
}

/// A double times a unit, "through its shortest decimal form, […] to the
/// nearest nanosecond"; `None` when that does not fit.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => n == formal::real_times(bits, unit as int),
            None => !fits(formal::real_times(bits, unit as int)),
        },
)]
fn times_unit(bits: u64, unit: i64) -> Option<i64> {
    let (digits, point) = opentide_real::shortest(bits);
    let digits = characters(digits.as_str());
    let size = Signed {
        minus: bits >= 0x8000_0000_0000_0000,
        size: written(&digits),
    };
    let top = size.times(&signed(unit));
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        reason = "800 at most"
    )]
    let point = point - digits.len() as i32;
    proof! {
        crate::rules::lemma_cuts();
        let (n, by) = (digits_value(digits@) as int, unit as int);
        assert((-n) * by == -(n * by)) by (nonlinear_arith);
    }
    #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
    if point >= 0 {
        as_int(&top.by(&tens(point as u32)))
    } else {
        proof! { lemma_tens(0, (-point) as nat); }
        rounded(&top, &tens(-point as u32), Half::Even)
    }
}

/// A value as a whole number.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::cast(value_of(*of), Kind::Int, unit_of(unit), how),
)]
fn to_int(of: &Value, unit: Option<i64>, how: Fraction) -> Value {
    match one(of) {
        Value::Time(n) | Value::Duration(n) => match unit {
            Some(unit) if unit > 0 => cut(&in_units(*n, unit), how),
            _ => Value::Missing,
        },
        Value::Bool(b) => cut(&fraction(&Value::Int(if *b { 1 } else { 0 })), how),
        of => match number(of) {
            Some(read) => cut(&fraction(&read), how),
            None => Value::Missing,
        },
    }
}

/// So many nanoseconds over a unit.
#[verus_spec(r =>
    requires
        unit > 0,
    ensures
        ratio_of(r) == (n as int, unit as int),
        r.under.is() > 0,
)]
fn in_units(n: i64, unit: i64) -> Ratio {
    Ratio {
        top: signed(n),
        under: signed(unit).size,
    }
}

/// A value as a `real`.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::cast(value_of(*of), Kind::Real, unit_of(unit), Fraction::Cut),
)]
fn to_real(of: &Value, unit: Option<i64>) -> Value {
    match one(of) {
        Value::Time(n) | Value::Duration(n) => match unit {
            Some(unit) if unit > 0 => {
                let of = in_units(*n, unit);
                real_value(&of.top, &of.under)
            }
            _ => Value::Missing,
        },
        Value::Bool(b) => real_of(&Value::Int(if *b { 1 } else { 0 })),
        of => match number(of) {
            Some(read) => real_of(&read),
            None => Value::Missing,
        },
    }
}

/// A number as the double nearest to it.
#[verus_spec(r =>
    requires
        of is Int || of is Real,
    ensures
        value_of(r) == match formal::as_real(value_of(*of)) {
            Some(bits) => Means::Real(bits),
            None => Means::Missing,
        },
)]
fn real_of(of: &Value) -> Value {
    if let Value::Real(bits) = of {
        return Value::Real(*bits);
    }
    let of = fraction(of);
    real_value(&of.top, &of.under)
}

/// How many nanoseconds a value is that is no time and no duration, or the
/// time or duration a text writes.
#[verus_spec(r =>
    requires
        to is Time || to is Duration,
        opentide_semantics::value::one(value_of(*of)) == value_of(*of),
        !(of is Time || of is Duration),
    ensures
        ({
            let made = formal::cast(value_of(*of), to, unit_of(unit), Fraction::Cut);
            match r {
                Some(n) => made == if to is Time { Means::Time(n as int) } else { Means::Duration(n as int) },
                None => made is Missing,
            }
        }),
)]
fn nanoseconds(of: &Value, to: Kind, unit: Option<i64>) -> Option<i64> {
    if let Some(unit) = unit {
        match number(of) {
            Some(Value::Int(n)) => return multiplied(n, unit),
            Some(Value::Real(bits)) => return times_unit(bits, unit),
            _ => {}
        }
    }
    match of {
        Value::Str(s) => {
            if matches!(to, Kind::Time) {
                moment::time(s)
            } else {
                moment::duration(s)
            }
        }
        _ => None,
    }
}

verus! {

/// How much one is, to the definition.
pub open spec fn unit_of(unit: Option<i64>) -> Option<int> {
    match unit {
        Some(n) => Some(n as int),
        None => None,
    }
}

} // verus!

/// A value of another type; `missing` when it does not convert.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::cast(value_of(*of), to, unit_of(unit), how),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
pub fn cast(of: &Value, to: Kind, unit: Option<i64>, how: Fraction) -> Value {
    proof! { lemma_one_twice(value_of(*of)); }
    let of = one(of);
    match to {
        Kind::List => match of {
            Value::Missing => Value::Missing,
            Value::List(all) => Value::List(all_again(all)),
            _ => {
                let mut alone: Vec<Value> = Vec::with_capacity(1);
                alone.push(again(of));
                proof! { assert(values_of(alone) =~= seq![value_of(*of)]); }
                Value::List(alone)
            }
        },
        Kind::Str => match as_text(of) {
            Some(text) => Value::Str(text),
            None => Value::Missing,
        },
        Kind::Map => match of {
            Value::Map(_) => again(of),
            _ => Value::Missing,
        },
        Kind::Bool => to_bool(of),
        Kind::Ip => to_ip(of),
        Kind::Int => to_int(of, unit, how),
        Kind::Real => to_real(of, unit),
        Kind::Time => match of {
            Value::Time(n) => Value::Time(*n),
            Value::Duration(_) => Value::Missing,
            _ => time(nanoseconds(of, to, unit)),
        },
        Kind::Duration => match of {
            Value::Duration(n) => Value::Duration(*n),
            Value::Time(_) => Value::Missing,
            _ => duration(nanoseconds(of, to, unit)),
        },
    }
}
