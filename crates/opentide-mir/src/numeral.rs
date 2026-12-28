//! The number a value is, or that its text writes (specs/mir.md, "Values").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number as formal_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::as_number as formal_as_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    digits_value, fits, is_exponent, is_number, leading, read_number as formal_read, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;

use crate::keyed::one;
use crate::read::{characters, digits, finite, whole};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

/// Where a text goes on after a sign, if one stands at a place.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        at <= r <= s@.len(),
        s@.skip(r as int) == unsigned(s@.skip(at as int)),
)]
fn after_sign(s: &[char], at: usize) -> usize {
    if at < s.len() && (s[at] == '+' || s[at] == '-') {
        proof! { assert(s@.skip(at as int).skip(1) =~= s@.skip(at + 1)); }
        at + 1
    } else {
        at
    }
}

/// Whether nothing stands from a place on, or an exponent and nothing else.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        r == is_exponent(s@.skip(at as int)),
)]
fn ends_well(s: &[char], at: usize) -> bool {
    if at == s.len() {
        return true;
    }
    if s[at] != 'e' && s[at] != 'E' {
        return false;
    }
    proof! { assert(s@.skip(at as int).skip(1) =~= s@.skip(at + 1)); }
    let from = after_sign(s, at + 1);
    let end = digits(s, from);
    end > from && end == s.len()
}

/// Whether a text is a number: "an optional sign, digits with an optional
/// point, and an optional exponent, and nothing else".
#[verus_spec(r =>
    ensures
        r == is_number(s@),
)]
pub fn writes_number(s: &[char]) -> bool {
    proof! { assert(s@.skip(0) =~= s@); }
    let from = after_sign(s, 0);
    let end = digits(s, from);
    proof! { assert(s@.skip(from as int).skip(end - from) =~= s@.skip(end as int)); }
    if end < s.len() && s[end] == '.' {
        let last = digits(s, end + 1);
        proof! {
            assert(s@.skip(end as int).skip(1) =~= s@.skip(end + 1));
            assert(s@.skip(end + 1).skip(last - (end + 1)) =~= s@.skip(last as int));
        }
        (end > from || last > end + 1) && ends_well(s, last)
    } else {
        end > from && ends_well(s, end)
    }
}

/// A whole number with its sign, when it fits an `int`.
#[verus_spec(r =>
    ensures
        match r {
            Some(m) => m == if minus { -(n as int) } else { n as int },
            None => !fits(if minus { -(n as int) } else { n as int }),
        },
)]
fn with_sign(minus: bool, n: u64) -> Option<i64> {
    let n = i128::from(n);
    i64::try_from(if minus { -n } else { n }).ok()
}

/// The number a text writes; `None` when it writes none, or one beyond the
/// greatest double.
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => formal_read(text@) == Some(value_of(v)),
            None => formal_read(text@) is None,
        },
)]
pub fn read_number(text: &str) -> Option<Value> {
    let all = characters(text);
    let s = all.as_slice();
    if !writes_number(s) {
        return None;
    }
    proof! { assert(s@.skip(0) =~= s@); }
    let from = after_sign(s, 0);
    let end = digits(s, from);
    if end == s.len() {
        proof! { assert(s@.subrange(from as int, end as int) =~= s@.skip(from as int)); }
        if let Some(n) = whole(s, from, end) {
            if let Some(n) = with_sign(s[0] == '-', n) {
                return Some(Value::Int(n));
            }
        }
    }
    let bits = opentide_real::read(text);
    if finite(bits) {
        Some(Value::Real(bits))
    } else {
        None
    }
}

/// A value read as a number; `None` when it is none.
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => formal_number(value_of(*of)) == Some(value_of(v)),
            None => formal_number(value_of(*of)) is None,
        },
)]
pub(crate) fn number(of: &Value) -> Option<Value> {
    match one(of) {
        Value::Int(n) => Some(Value::Int(*n)),
        Value::Real(bits) => Some(Value::Real(*bits)),
        Value::Str(s) => read_number(s),
        _ => None,
    }
}

/// The same, a boolean being 1 or 0.
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => formal_as_number(value_of(*of)) == Some(value_of(v)),
            None => formal_as_number(value_of(*of)) is None,
        },
)]
pub(crate) fn as_number(of: &Value) -> Option<Value> {
    match one(of) {
        Value::Bool(b) => Some(Value::Int(if *b { 1 } else { 0 })),
        _ => number(of),
    }
}
