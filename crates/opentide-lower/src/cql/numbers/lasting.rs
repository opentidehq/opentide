//! `duration()`: how many milliseconds a span of time that the query writes is.
//!
//! What is proved: what is read of a text is what `duration_millis` says of it, but for a
//! span of more milliseconds than 64 bits hold.
use opentide_cql::reading::Call;
use opentide_mir::spelled::{characters, digits, part, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fits, leading};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::args_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{duration_millis, unit_millis};
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::written_of;
use super::super::steps::given;

/// The names of the units, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// How many milliseconds a unit is.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> unit_millis(word@) == Some(n as int) && n > 0,
        r is None ==> unit_millis(word@) is None,
)]
fn unit(word: &str) -> Option<i64> {
    proof! {
        letters!["ms" "millis" "millisecond" "milliseconds" "s" "sec" "secs" "second" "seconds"
            "m" "min" "minute" "minutes" "h" "hr" "hrs" "hour" "hours" "d" "day" "days" "w"
            "week" "weeks" "mon" "month" "months" "q" "qtr" "qtrs" "quarter" "quarters" "y" "yr"
            "yrs" "year" "years"];
    }
    if word == "ms" || word == "millis" || word == "millisecond" || word == "milliseconds" {
        Some(1)
    } else if word == "s"
        || word == "sec"
        || word == "secs"
        || word == "second"
        || word == "seconds"
    {
        Some(1_000)
    } else if word == "m" || word == "min" || word == "minute" || word == "minutes" {
        Some(60_000)
    } else if word == "h" || word == "hr" || word == "hrs" || word == "hour" || word == "hours" {
        Some(3_600_000)
    } else if word == "d" || word == "day" || word == "days" {
        Some(86_400_000)
    } else if word == "w" || word == "week" || word == "weeks" {
        Some(604_800_000)
    } else if word == "mon" || word == "month" || word == "months" {
        Some(2_592_000_000)
    } else if word == "q"
        || word == "qtr"
        || word == "qtrs"
        || word == "quarter"
        || word == "quarters"
    {
        Some(7_776_000_000)
    } else if word == "y" || word == "yr" || word == "yrs" || word == "year" || word == "years" {
        Some(31_536_000_000)
    } else {
        None
    }
}

/// The milliseconds of a span of time as the query writes it: a number and a unit.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> duration_millis(of@) == Some(n as int),
        r is None ==> (duration_millis(of@) matches Some(n) ==> !fits(n)),
)]
pub(in crate::cql) fn milliseconds(of: &str) -> Option<i64> {
    let all = characters(of);
    let end = digits(all.as_slice(), 0);
    proof! { assert(all@.skip(0) =~= all@); }
    if end == 0 {
        return None;
    }
    let from = if end < all.len() && all[end] == ' ' {
        end + 1
    } else {
        end
    };
    let word = part(all.as_slice(), from, all.len());
    proof! {
        assert(leading(of@) == end);
        let rest = of@.skip(end as int);
        assert(all@.subrange(from as int, all@.len() as int) =~= (if rest.len() > 0 && rest[0] == ' ' { rest.skip(1) } else { rest }));
    }
    let each = unit(word.as_str())?;
    let many = whole(all.as_slice(), 0, end);
    proof! {
        let n = digits_value(of@.take(end as int)) as int;
        assert(all@.subrange(0, end as int) =~= of@.take(end as int));
        assert(duration_millis(of@) == Some(n * each));
        assert(n * each >= n) by (nonlinear_arith) requires n >= 0, each >= 1;
    }
    let many = many?;
    if many > i64::MAX as u64 {
        return None;
    }
    #[expect(clippy::cast_possible_wrap, reason = "it is one that 63 bits hold")]
    let many = many as i64;
    many.checked_mul(each)
}

/// The milliseconds that a call of `duration()` writes.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> (written_of(args_of(*call), "duration"@) matches Some(s) && duration_millis(s) == Some(n as int)),
        r is None ==> (written_of(args_of(*call), "duration"@) matches Some(s) ==> (duration_millis(s) matches Some(n) ==> !fits(n))),
)]
pub(in crate::cql) fn lasting(call: &Call) -> Option<i64> {
    let of = given(call, "duration")?.literal()?;
    milliseconds(of.as_str())
}
