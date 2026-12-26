//! Numbers that a text writes: the length of time of `duration()`.
//!
//! What is proved: each text is read as [`meaning`](super::super::super::meaning)
//! reads it, and the term is worth that number.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StrSliceExecFns as _;

use opentide_core::ByteSpan;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
use crate::placed::term;
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, worth};

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::numbers::{duration_millis, unit_millis};

verus! {

/// Whether a character is one of `0` to `9`.
spec fn is_digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

/// The digits at a place are the leading ones of what is left.
proof fn lemma_leading_step(s: Seq<char>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        leading(s.skip(i)) == if is_digit(s[i]) {
            1 + leading(s.skip(i + 1))
        } else {
            0
        },
{
    assert(s.skip(i).skip(1) =~= s.skip(i + 1));
}

/// One more digit is ten times as much, and the digit.
proof fn lemma_one_more_digit(s: Seq<char>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        digits_value(s.take(i + 1)) == 10 * digits_value(s.take(i)) + (s[i] as nat - 48) as nat,
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

/// How many digits stand at the start of a text, and the number they write
/// where it fits.
fn leading_digits(of: &str) -> (r: (usize, Option<i64>))
    ensures
        r.0 == leading(of@),
        r.0 <= of@.len(),
        r.1 matches Some(n) ==> n == digits_value(of@.take(r.0 as int)) && n >= 0,
        r.1 is None ==> digits_value(of@.take(r.0 as int)) > i64::MAX,
{
    let n = of.unicode_len();
    let mut i: usize = 0;
    let mut total: Option<i64> = Some(0);
    proof {
        assert(of@.skip(0) =~= of@);
        assert(of@.take(0) =~= Seq::empty());
    }
    while i < n
        invariant
            n == of@.len(),
            i <= n,
            leading(of@) == i + leading(of@.skip(i as int)),
            total matches Some(t) ==> t == digits_value(of@.take(i as int)) && t >= 0,
            total is None ==> digits_value(of@.take(i as int)) > i64::MAX,
        ensures
            i <= n,
            leading(of@) == i,
            total matches Some(t) ==> t == digits_value(of@.take(i as int)) && t >= 0,
            total is None ==> digits_value(of@.take(i as int)) > i64::MAX,
        decreases n - i,
    {
        let c = of.get_char(i);
        proof {
            lemma_leading_step(of@, i as int);
        }
        if c < '0' || c > '9' {
            break;
        }
        proof {
            lemma_one_more_digit(of@, i as int);
        }
        let digit = (c as u32 - '0' as u32) as i64;
        total =
        match total {
            Some(t) => match t.checked_mul(10) {
                Some(shifted) => shifted.checked_add(digit),
                None => None,
            },
            None => None,
        };
        i += 1;
        proof {
            if i == n {
                assert(of@.skip(i as int) =~= Seq::empty());
            }
        }
    }
    (i, total)
}

/// How many milliseconds a unit of a relative time counts.
fn each_of(unit: &str) -> (r: Option<i64>)
    ensures
        r matches Some(n) ==> unit_millis(unit@) == Some(n as int) && n > 0,
        r is None ==> unit_millis(unit@) is None,
{
    let day: i64 = 86_400_000;
    if unit == "ms" || unit == "millis" || unit == "millisecond" || unit == "milliseconds" {
        Some(1)
    } else if unit == "s" || unit == "sec" || unit == "secs" || unit == "second" || unit
        == "seconds" {
        Some(1_000)
    } else if unit == "m" || unit == "min" || unit == "minute" || unit == "minutes" {
        Some(60_000)
    } else if unit == "h" || unit == "hr" || unit == "hrs" || unit == "hour" || unit == "hours" {
        Some(3_600_000)
    } else if unit == "d" || unit == "day" || unit == "days" {
        Some(day)
    } else if unit == "w" || unit == "week" || unit == "weeks" {
        Some(7 * day)
    } else if unit == "mon" || unit == "month" || unit == "months" {
        Some(30 * day)
    } else if unit == "q" || unit == "qtr" || unit == "qtrs" || unit == "quarter" || unit
        == "quarters" {
        Some(90 * day)
    } else if unit == "y" || unit == "yr" || unit == "yrs" || unit == "year" || unit == "years" {
        Some(365 * day)
    } else {
        None
    }
}

/// The milliseconds of a relative time as `duration()` takes one: a number, a
/// space or none, and a unit. None for anything else, and where the number of
/// milliseconds does not fit an integer.
fn millis_of(of: &str) -> (r: Option<i64>)
    ensures
        r matches Some(n) ==> duration_millis(of@) == Some(n as int),
        r is None ==> (duration_millis(of@) matches Some(n) ==> n > i64::MAX),
{
    let (digits, count) = leading_digits(of);
    let n = of.unicode_len();
    let start = if digits < n && of.get_char(digits) == ' ' {
        digits + 1
    } else {
        digits
    };
    let unit = of.substring_char(start, n);
    proof {
        let rest = of@.skip(digits as int);
        if rest.len() > 0 && rest[0] == ' ' {
            assert(unit@ =~= rest.skip(1));
        } else {
            assert(unit@ =~= rest);
        }
    }
    let Some(each) = each_of(unit) else {
        return None;
    };
    if digits == 0 {
        return None;
    }
    let Some(count) = count else {
        proof {
            let v = digits_value(of@.take(digits as int)) as int;
            assert(v * each >= v) by (nonlinear_arith)
                requires
                    v >= 0,
                    each >= 1,
            ;
        }
        return None;
    };
    count.checked_mul(each)
}

/// `duration(of)`, the number of milliseconds (functions-duration); none for
/// what is no relative time, which the call is then a box for.
pub(in crate::cql) fn duration(s: &Session<'_>, of: &str, at: ByteSpan) -> (r: Option<Term>)
    ensures
        r matches Some(x) ==> duration_millis(of@) matches Some(n) && n <= i64::MAX && forall|
            w: World,
            here: Scope,
        | #[trigger]
            worth(w, x, here, Value::Int(n)),
        r is None ==> (duration_millis(of@) matches Some(n) ==> n > i64::MAX),
{
    let millis = millis_of(of)?;
    let made = Term::constant(Constant::Int(millis));
    let ghost constant = made;
    let r = term(s, made, at);
    proof {
        assert forall|w: World, here: Scope| #[trigger]
            worth(w, r, here, Value::Int(millis as int)) by {
            lemma_constant_worth(w, Constant::Int(millis), constant, here);
        }
    }
    Some(r)
}

} // verus!
