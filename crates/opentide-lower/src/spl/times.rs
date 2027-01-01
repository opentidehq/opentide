//! What the code of [`super::time`] reads of a time modifier, and that it is what
//! [`terms::moment`](super::meaning::terms::moment) gives.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Civil, ascii_lower, civil, day_number, digits_value, fits, fold, last_digits, leading,
    month_days, second,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Held, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::{ahead, shown_at, within_a_day};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::{is_ascii_digit, is_white_space, to_ascii_lowercase};

use super::Lowering;
#[cfg(verus_keep_ghost)]
pub(super) use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::meaning::open_name;
#[cfg(verus_keep_ghost)]
use super::meaning::terms::{self, nanos};
#[cfg(verus_keep_ghost)]
use super::meaning::{On, zone_of};
#[cfg(verus_keep_ghost)]
use super::time::{Step, Unit};
#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::clock::{lemma_last_digits, lemma_length, ten_to};
#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed, Constant, Duration, Term, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    argument_says, box_says, call_json, constant_says, dressed, each, lemma_dressed_term,
    lemma_under, open_json, plainly, put_in, says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, answer, argument_gives, gives, lemma_box_gives, lemma_constant_worth, lemma_known,
    lemma_moved_gives, lemma_plain_gives, mover, moves, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{
    Piece, Said, all_written, digits_end, format_time, is_time, parse_time, pieces, said, unsaid,
    written,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, Open};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, bin, down, operand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Depends, OnFail, OnFailure, Repeats, Word as _};

/// The letters of the names that a proof compares.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names that reading a call of a function tells apart.
#[cfg(verus_keep_ghost)]
macro_rules! call_names {
    () => {
        letters!["call" "args" "lists" "field" "const" "width" "origin" "open" "from"
            "bin" "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture"
            "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo"
            "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest"
            "coalesce" "format" "zone" "format_time" "date_diff" "date_part" "on_fail" "parse_time"]
    };
}

verus! {

// ---- Units and amounts
/// The unit of the meaning that a unit of the code is.
pub(super) open spec fn step_of(by: Unit) -> terms::Unit {
    match by {
        Unit::Seconds(each) => terms::Unit::Fixed(each * nanos()),
        Unit::Days(days) => terms::Unit::Days(days as int),
        Unit::Month => terms::Unit::Months(1),
        Unit::Year => terms::Unit::Months(12),
    }
}

/// The lengths that the code's units have.
pub(super) open spec fn a_unit(by: Unit) -> bool {
    match by {
        Unit::Seconds(each) => each == 1 || each == 60 || each == 3600,
        Unit::Days(days) => days == 1 || days == 7,
        _ => true,
    }
}

/// A text with its capitals `A` to `Z` small.
pub(super) open spec fn small(s: Text) -> Text {
    s.map_values(|c: char| to_ascii_lowercase(c))
}

/// A unit is read in any case of `A` to `Z`, so a text with its capitals small names the same.
pub(super) proof fn lemma_fold_small(s: Text)
    ensures
        terms::unit(small(s)) == terms::unit(s),
        fold(Case::Ascii, small(s)) == small(s),
{
    assert(fold(Case::Ascii, s) =~= small(s));
    assert(fold(Case::Ascii, small(s)) =~= small(s));
}

/// A to Z in either case.
pub(super) open spec fn letter(c: char) -> bool {
    'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z'
}

/// Small ASCII letters only.
spec fn small_letters(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> 'a' <= #[trigger] s[i] && s[i] <= 'z'
}

/// A unit's name is of letters.
#[verifier::spinoff_prover]
proof fn lemma_unit_letters(s: Text)
    requires
        terms::unit(s) is Some,
    ensures
        forall|i: int| 0 <= i < s.len() ==> letter(#[trigger] s[i]),
{
    let f = fold(Case::Ascii, s);
    letters![
        "s" "sec" "secs" "second" "seconds" "m" "min" "mins" "minute" "minutes" "h" "hr" "hrs"
        "hour" "hours" "d" "day" "days" "w" "week" "weeks" "mon" "month" "months" "y" "yr"
        "yrs" "year" "years"];
    assert(small_letters("s"@));
    assert(small_letters("sec"@));
    assert(small_letters("secs"@));
    assert(small_letters("second"@));
    assert(small_letters("seconds"@));
    assert(small_letters("m"@));
    assert(small_letters("min"@));
    assert(small_letters("mins"@));
    assert(small_letters("minute"@));
    assert(small_letters("minutes"@));
    assert(small_letters("h"@));
    assert(small_letters("hr"@));
    assert(small_letters("hrs"@));
    assert(small_letters("hour"@));
    assert(small_letters("hours"@));
    assert(small_letters("d"@));
    assert(small_letters("day"@));
    assert(small_letters("days"@));
    assert(small_letters("w"@));
    assert(small_letters("week"@));
    assert(small_letters("weeks"@));
    assert(small_letters("mon"@));
    assert(small_letters("month"@));
    assert(small_letters("months"@));
    assert(small_letters("y"@));
    assert(small_letters("yr"@));
    assert(small_letters("yrs"@));
    assert(small_letters("year"@));
    assert(small_letters("years"@));
    assert(small_letters(f));
    assert forall|i: int| 0 <= i < s.len() implies letter(#[trigger] s[i]) by {
        assert(f[i] == ascii_lower(s[i]));
        assert('a' <= f[i] && f[i] <= 'z');
    }
}

/// What begins with a point, and what is nothing, names no unit.
pub(super) proof fn lemma_unit_starts(s: Text)
    ensures
        s.len() == 0 || s[0] == '.' ==> terms::unit(s) is None,
{
    if terms::unit(s) is Some {
        lemma_unit_letters(s);
        if s.len() == 0 {
            letters![
                "s" "sec" "secs" "second" "seconds" "m" "min" "mins" "minute" "minutes" "h" "hr"
                "hrs" "hour" "hours" "d" "day" "days" "w" "week" "weeks" "mon" "month" "months"
                "y" "yr" "yrs" "year" "years"];
            assert(fold(Case::Ascii, s).len() == 0);
        }
    }
}

/// A text that is not of digits alone has something behind those it starts with.
pub(super) proof fn lemma_not_digits(s: Text)
    requires
        s.len() == 0 || !(forall|i: int| 0 <= i < s.len() ==> is_ascii_digit(#[trigger] s[i])),
    ensures
        s.len() == 0 || leading(s) < s.len(),
{
    lemma_leading(s);
}

/// More of a unit than 64 bits count are more nanoseconds than they count.
pub(super) proof fn lemma_too_many(s: Text, many: int)
    requires
        many > i64::MAX,
    ensures
        terms::unit(s) matches Some(terms::Unit::Fixed(size)) ==> many * size > i64::MAX,
{
    if let Some(terms::Unit::Fixed(size)) = terms::unit(s) {
        assert(size >= 1);
        assert(many * size >= many) by (nonlinear_arith)
            requires
                many > 0,
                size >= 1,
        ;
    }
}

/// Seconds that are too many are too many nanoseconds.
pub(super) proof fn lemma_wide(many: int, each: int)
    requires
        many > 0,
        each > 0,
    ensures
        many * each > 0,
        many * (each * nanos()) == many * each * nanos(),
{
    assert(many * each > 0) by (nonlinear_arith)
        requires
            many > 0,
            each > 0,
    ;
    assert(many * (each * nanos()) == many * each * nanos()) by (nonlinear_arith);
}

/// How many an amount says: the digits at its start, one where there is none.
pub(super) open spec fn counted(s: Text) -> int {
    if leading(s) == 0 {
        1
    } else {
        digits_value(s.take(leading(s) as int)) as int
    }
}

/// Digits up to a place where they end are the digits at the start.
pub(super) proof fn lemma_leading_is(s: Text, many: int)
    requires
        0 <= many <= s.len(),
        forall|i: int| 0 <= i < many ==> is_ascii_digit(#[trigger] s[i]),
        many < s.len() ==> !is_ascii_digit(s[many]),
    ensures
        leading(s) == many,
    decreases s.len(),
{
    if many > 0 {
        assert(is_ascii_digit(s[0]));
        let rest = s.skip(1);
        assert forall|i: int| 0 <= i < many - 1 implies is_ascii_digit(#[trigger] rest[i]) by {
            assert(rest[i] == s[i + 1]);
        }
        lemma_leading_is(rest, many - 1);
    }
}

/// The digits at the start of a text are digits, and no digit follows them.
pub(super) proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> is_ascii_digit(#[trigger] s[i]),
        leading(s) < s.len() ==> !is_ascii_digit(s[leading(s) as int]),
    decreases s.len(),
{
    if s.len() > 0 && is_ascii_digit(s[0]) {
        let rest = s.skip(1);
        lemma_leading(rest);
        assert forall|i: int| 0 <= i < leading(s) implies is_ascii_digit(#[trigger] s[i]) by {
            if i > 0 {
                assert(rest[i - 1] == s[i]);
            }
        }
    }
}

/// More digits write no smaller number.
pub(super) proof fn lemma_more_digits(s: Text, few: int, many: int)
    requires
        0 <= few <= many <= s.len(),
    ensures
        digits_value(s.take(few)) <= digits_value(s.take(many)),
    decreases many - few,
{
    if few < many {
        lemma_more_digits(s, few, many - 1);
        assert(s.take(many).drop_last() =~= s.take(many - 1));
    }
}

/// One digit more.
pub(super) proof fn lemma_one_digit(s: Text, at: int)
    requires
        0 <= at < s.len(),
        is_ascii_digit(s[at]),
    ensures
        digits_value(s.take(at + 1)) == 10 * digits_value(s.take(at)) + (s[at] as int - 48),
{
    assert(s.take(at + 1).drop_last() =~= s.take(at));
}

/// Where the digits up to a place write more than 64 bits hold, so do all of them.
pub(super) proof fn lemma_past(s: Text, at: int)
    requires
        0 <= at < s.len(),
        forall|i: int| 0 <= i <= at ==> is_ascii_digit(#[trigger] s[i]),
    ensures
        leading(s) > at,
        digits_value(s.take(at + 1)) <= digits_value(s.take(leading(s) as int)),
{
    lemma_leading(s);
    if leading(s) <= at {
        assert(is_ascii_digit(s[leading(s) as int]));
    }
    lemma_more_digits(s, at + 1, leading(s) as int);
}

// ---- Offsets and snaps, one after the other
/// The signs that begin a part of a modifier.
pub(super) open spec fn is_mark(c: char) -> bool {
    c == '+' || c == '-' || c == '@'
}

/// How many characters stand before the next sign.
pub(super) open spec fn unmarked(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && !is_mark(s[0]) {
        1 + unmarked(s.skip(1))
    } else {
        0
    }
}

pub(super) proof fn lemma_unmarked_is(s: Text, many: int)
    requires
        0 <= many <= s.len(),
        forall|i: int| 0 <= i < many ==> !is_mark(#[trigger] s[i]),
        many < s.len() ==> is_mark(s[many]),
    ensures
        unmarked(s) == many,
    decreases s.len(),
{
    if many > 0 {
        assert(!is_mark(s[0]));
        let rest = s.skip(1);
        assert forall|i: int| 0 <= i < many - 1 implies !is_mark(#[trigger] rest[i]) by {
            assert(rest[i] == s[i + 1]);
        }
        lemma_unmarked_is(rest, many - 1);
    }
}

/// The letters at the start of a text, and that no other follows them.
proof fn lemma_run(s: Text)
    ensures
        terms::run(s) <= s.len(),
        forall|i: int| 0 <= i < terms::run(s) ==> letter(#[trigger] s[i]),
        terms::run(s) < s.len() ==> !letter(s[terms::run(s) as int]),
    decreases s.len(),
{
    if s.len() > 0 && letter(s[0]) {
        let rest = s.skip(1);
        lemma_run(rest);
        assert forall|i: int| 0 <= i < terms::run(s) implies letter(#[trigger] s[i]) by {
            if i > 0 {
                assert(rest[i - 1] == s[i]);
            }
        }
        if terms::run(s) < s.len() {
            assert(rest[terms::run(rest) as int] == s[terms::run(s) as int]);
        }
    }
}

/// Letters up to a place where they end are the letters at the start.
proof fn lemma_run_is(s: Text, many: int)
    requires
        0 <= many <= s.len(),
        forall|i: int| 0 <= i < many ==> letter(#[trigger] s[i]),
        many < s.len() ==> !letter(s[many]),
    ensures
        terms::run(s) == many,
{
    lemma_run(s);
    if terms::run(s) < many {
        assert(letter(s[terms::run(s) as int]));
    }
    if terms::run(s) > many {
        assert(letter(s[many]));
    }
}

/// The characters up to the next sign, and that one follows them.
pub(super) proof fn lemma_unmarked(s: Text)
    ensures
        unmarked(s) <= s.len(),
        forall|i: int| 0 <= i < unmarked(s) ==> !is_mark(#[trigger] s[i]),
        unmarked(s) < s.len() ==> is_mark(s[unmarked(s) as int]),
    decreases s.len(),
{
    if s.len() > 0 && !is_mark(s[0]) {
        let rest = s.skip(1);
        lemma_unmarked(rest);
        assert forall|i: int| 0 <= i < unmarked(s) implies !is_mark(#[trigger] s[i]) by {
            if i > 0 {
                assert(rest[i - 1] == s[i]);
            }
        }
        if unmarked(s) < s.len() {
            assert(rest[unmarked(rest) as int] == s[unmarked(s) as int]);
        }
    }
}

/// An offset's length is one that a module holds, and a day of it is 24 hours: the
/// user's clocks do not change on the way.
pub(super) open spec fn offset_held(on: On, at: int, by: terms::Unit, signed: int) -> bool {
    let many = if signed < 0 {
        -signed
    } else {
        signed
    };
    match by {
        terms::Unit::Fixed(size) => many * size <= i64::MAX,
        terms::Unit::Days(size) => many * size * 86400 * nanos() <= i64::MAX && terms::steady(
            on,
            at,
            at + signed * size * 86400 * nanos(),
        ),
        terms::Unit::Months(_) => true,
    }
}

/// The amount of an offset as Splunk reads it: of seconds, in 32 bits.
pub(super) open spec fn read_amount(by: terms::Unit, many: int) -> Option<int> {
    if by == terms::Unit::Fixed(nanos()) {
        terms::wrapped(many as nat)
    } else {
        Some(many)
    }
}

/// How far a snap goes back at most, in seconds: to a day less than two, as the clocks may
/// change in it, and to a month or a year less than 367 days.
pub(super) open spec fn snap_most(by: terms::Unit) -> int {
    match by {
        terms::Unit::Fixed(size) => size / nanos(),
        terms::Unit::Days(_) => 172800int,
        terms::Unit::Months(_) => 31708800int,
    }
}

/// A snap to a day, a month or a year reads the calendar, on clocks that are within a
/// day of UTC, and it goes back ("snaps always go back", page "Time modifiers"), to the start
/// of the day, the month or the year it is in.
pub(super) open spec fn snap_held(on: On, at: int, name: Text) -> bool {
    let by = terms::unit(name);
    ||| by is Some && by->0 is Fixed
    ||| {
        &&& within_a_day(terms::ahead_at(on, at))
        &&& (by is Some && terms::snapped(zone_of(on), at, name) matches Some(to)) ==> at
            - snap_most(by->0) * nanos() <= terms::snapped(zone_of(on), at, name)->0 <= at
    }
}

/// What the offsets and snaps of a modifier are assumed to stay within, from an
/// instant: each instant on the way is one that 64 bits of nanoseconds hold, each
/// offset is [`offset_held`] and each snap [`snap_held`].
pub(super) open spec fn held(on: On, s: Text, at: int) -> bool
    decreases s.len(),
{
    &&& fits(at)
    &&& if s.len() == 0 {
        true
    } else if s[0] == '+' || s[0] == '-' {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let length = terms::run(body.skip(digits)) as int;
        let name = body.skip(digits).take(length);
        let rest = body.skip(digits + length);
        &&& many <= i64::MAX
        &&& terms::unit(name) matches Some(by) ==> (read_amount(by, many) matches Some(amount) ==> {
            let signed = if s[0] == '-' {
                -amount
            } else {
                amount
            };
            &&& offset_held(on, at, by, signed)
            &&& terms::moved(on, at, by, signed) matches Some(next) ==> (rest.len() < s.len()
                ==> held(on, rest, next))
        })
    } else if s[0] == '@' {
        let body = s.skip(1);
        let length = terms::run(body) as int;
        let rest = body.skip(length);
        &&& snap_held(on, at, body.take(length))
        &&& terms::snapped(zone_of(on), at, body.take(length)) matches Some(next) ==> (rest.len()
            < s.len() ==> held(on, rest, next))
    } else {
        true
    }
}

/// The first part of a modifier that the meaning reads, as the code cuts it: up to the
/// next sign.
pub(super) open spec fn first_part(s: Text) -> Text {
    s.subrange(1, 1 + unmarked(s.skip(1)) as int)
}

/// What follows it.
pub(super) open spec fn after_part(s: Text) -> Text {
    s.skip(1 + unmarked(s.skip(1)) as int)
}

/// An amount with the sign of an offset.
proof fn lemma_sign(minus: bool, amount: int)
    ensures
        ({
            let sign: int = if minus {
                -1
            } else {
                1
            };
            sign * amount
        }) == if minus {
            -amount
        } else {
            amount
        },
{
    assert(-1 * amount == -amount) by (nonlinear_arith);
    assert(1 * amount == amount) by (nonlinear_arith);
}

/// Where the meaning reads an offset at the start, the code's part has its number and
/// its unit, and both go on with the same text.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_offset_part(on: On, s: Text, at: int)
    requires
        s.len() > 0,
        s[0] == '+' || s[0] == '-',
        terms::relative(on, s, at) is Some,
        held(on, s, at),
    ensures
        ({
            let part = first_part(s);
            &&& 0 <= counted(part) <= i64::MAX
            &&& terms::unit(part.skip(leading(part) as int)) matches Some(by) && read_amount(
                by,
                counted(part),
            ) matches Some(amount) && {
                let signed = if s[0] == '-' {
                    -amount
                } else {
                    amount
                };
                &&& offset_held(on, at, by, signed)
                &&& terms::moved(on, at, by, signed) matches Some(next) && {
                    &&& terms::relative(on, after_part(s), next) == terms::relative(on, s, at)
                    &&& held(on, after_part(s), next)
                }
            }
        }),
{
    let body = s.skip(1);
    let digits = leading(body) as int;
    lemma_leading(body);
    let tail = body.skip(digits);
    let length = terms::run(tail) as int;
    lemma_run(tail);
    let name = tail.take(length);
    let rest = body.skip(digits + length);
    let many: int = if digits == 0 {
        1
    } else {
        digits_value(body.take(digits)) as int
    };
    let by = terms::unit(name)->0;
    assert(terms::unit(name) is Some);
    let amount = read_amount(by, many)->0;
    assert(read_amount(by, many) is Some);
    let signed = if s[0] == '-' {
        -amount
    } else {
        amount
    };
    lemma_sign(s[0] == '-', amount);
    let next = terms::moved(on, at, by, signed)->0;
    assert(terms::moved(on, at, by, signed) is Some);
    assert(rest.len() < s.len());
    assert(terms::relative(on, s, at) == terms::relative(on, rest, next));
    assert(rest.len() > 0 ==> is_mark(rest[0]));
    let end = digits + length;
    assert forall|i: int| 0 <= i < end implies !is_mark(#[trigger] body[i]) by {
        if i < digits {
            assert(is_ascii_digit(body[i]));
        } else {
            assert(tail[i - digits] == body[i]);
        }
    }
    if end < body.len() {
        assert(rest[0] == body[end]);
    }
    lemma_unmarked_is(body, end);
    let part = first_part(s);
    assert(part =~= body.take(end));
    assert forall|i: int| 0 <= i < digits implies is_ascii_digit(#[trigger] part[i]) by {
        assert(part[i] == body[i]);
    }
    if digits < part.len() {
        assert(part[digits] == tail[0]);
    }
    lemma_leading_is(part, digits);
    assert(part.take(digits) =~= body.take(digits));
    assert(part.skip(digits) =~= name);
    assert(after_part(s) =~= rest);
}

/// The same of a snap.
pub(super) proof fn lemma_snap_part(on: On, s: Text, at: int)
    requires
        s.len() > 0,
        s[0] == '@',
        terms::relative(on, s, at) is Some,
        held(on, s, at),
    ensures
        ({
            let part = first_part(s);
            &&& snap_held(on, at, part)
            &&& terms::snapped(zone_of(on), at, part) matches Some(next) && {
                &&& terms::relative(on, after_part(s), next) == terms::relative(on, s, at)
                &&& held(on, after_part(s), next)
            }
        }),
{
    let body = s.skip(1);
    let length = terms::run(body) as int;
    lemma_run(body);
    let name = body.take(length);
    let rest = body.skip(length);
    let next = terms::snapped(zone_of(on), at, name)->0;
    assert(terms::snapped(zone_of(on), at, name) is Some);
    assert(rest.len() < s.len());
    assert(terms::relative(on, s, at) == terms::relative(on, rest, next));
    assert(rest.len() > 0 ==> is_mark(rest[0]));
    assert forall|i: int| 0 <= i < length implies !is_mark(#[trigger] body[i]) by {}
    if length < body.len() {
        assert(rest[0] == body[length]);
    }
    lemma_unmarked_is(body, length);
    assert(first_part(s) =~= name);
    assert(after_part(s) =~= rest);
}

// ---- A modifier that the meaning reads, at whatever instant
/// Whether a part that the code read is one that it gives a term for.
pub(super) open spec fn takes(step: Step) -> bool {
    match step {
        Step::Snap(by) => by matches Unit::Days(days) ==> days == 1,
        Step::Move { minus, many, by } => (by is Seconds || by is Days) && read_amount(
            step_of(by),
            many as int,
        ) is Some,
    }
}

/// Offsets and snaps that are all read: no month in an offset, no snap to a week.
pub(super) open spec fn parses(s: Text) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else if s[0] == '+' || s[0] == '-' {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let length = terms::run(body.skip(digits)) as int;
        let rest = body.skip(digits + length);
        &&& terms::unit(body.skip(digits).take(length)) matches Some(by) && !(by is Months)
            && read_amount(by, many) is Some
        &&& rest.len() < s.len() && parses(rest)
    } else if s[0] == '@' {
        let body = s.skip(1);
        let length = terms::run(body) as int;
        let rest = body.skip(length);
        &&& terms::unit(body.take(length)) matches Some(by) && (by matches terms::Unit::Days(days)
            ==> days == 1)
        &&& rest.len() < s.len() && parses(rest)
    } else {
        false
    }
}

/// Such a text gives an instant from every instant.
pub(super) proof fn lemma_parses(on: On, s: Text, at: int)
    requires
        parses(s),
    ensures
        terms::relative(on, s, at) is Some,
    decreases s.len(),
{
    if s.len() > 0 {
        let body = s.skip(1);
        if s[0] == '+' || s[0] == '-' {
            let digits = leading(body) as int;
            let length = terms::run(body.skip(digits)) as int;
            let many: int = if digits == 0 {
                1
            } else {
                digits_value(body.take(digits)) as int
            };
            let by = terms::unit(body.skip(digits).take(length))->0;
            let amount = read_amount(by, many)->0;
            let signed = if s[0] == '-' {
                -amount
            } else {
                amount
            };
            lemma_sign(s[0] == '-', amount);
            let next = terms::moved(on, at, by, signed)->0;
            lemma_parses(on, body.skip(digits + length), next);
        } else {
            let length = terms::run(body) as int;
            let next = terms::snapped(zone_of(on), at, body.take(length))->0;
            lemma_parses(on, body.skip(length), next);
        }
    }
}

/// How the meaning cuts a part that the code read: at the same place, with the same amount and
/// the same name.
pub(super) proof fn lemma_step_shape(s: Text, step: Step)
    requires
        s.len() > 0,
        says_step(step, s[0], first_part(s)),
    ensures
        after_part(s).len() < s.len(),
        ({
            let body = s.skip(1);
            let part = first_part(s);
            match step {
                Step::Snap(by) => {
                    let length = terms::run(body) as int;
                    &&& body.take(length) == part
                    &&& body.skip(length) == after_part(s)
                },
                Step::Move { minus, many, by } => {
                    let digits = leading(body) as int;
                    let length = terms::run(body.skip(digits)) as int;
                    &&& digits == leading(part)
                    &&& body.take(digits) == part.take(digits)
                    &&& body.skip(digits).take(length) == part.skip(digits)
                    &&& body.skip(digits + length) == after_part(s)
                },
            }
        }),
{
    let body = s.skip(1);
    let end = unmarked(body) as int;
    lemma_unmarked(body);
    let part = first_part(s);
    assert(part =~= body.take(end));
    assert(after_part(s) =~= body.skip(end));
    match step {
        Step::Snap(by) => {
            lemma_unit_letters(part);
            assert forall|i: int| 0 <= i < end implies letter(#[trigger] body[i]) by {
                assert(part[i] == body[i]);
            }
            lemma_run_is(body, end);
        },
        Step::Move { minus, many, by } => {
            let digits = leading(part) as int;
            lemma_leading(part);
            let name = part.skip(digits);
            lemma_unit_letters(name);
            assert forall|i: int| 0 <= i < digits implies is_ascii_digit(#[trigger] body[i]) by {
                assert(part[i] == body[i]);
            }
            if digits < end {
                assert(part[digits] == body[digits]);
            }
            lemma_leading_is(body, digits);
            let tail = body.skip(digits);
            assert forall|i: int| 0 <= i < end - digits implies letter(#[trigger] tail[i]) by {
                assert(name[i] == tail[i]);
            }
            if end < body.len() {
                assert(tail[end - digits] == body[end]);
            }
            lemma_run_is(tail, end - digits);
            assert(tail.take(end - digits) =~= name);
            assert(part.take(digits) =~= body.take(digits));
            assert(body.skip(digits + (end - digits)) =~= after_part(s));
        },
    }
}

/// A part that the code takes, before such a text, makes such a text.
pub(super) proof fn lemma_step_parses(s: Text, step: Step)
    requires
        s.len() > 0,
        says_step(step, s[0], first_part(s)),
        takes(step),
        parses(after_part(s)),
    ensures
        parses(s),
{
    lemma_step_shape(s, step);
}

/// So many seconds are one of a unit that is a fixed length.
pub(super) open spec fn seconds_of(by: Unit) -> int {
    match by {
        Unit::Seconds(each) => each as int,
        Unit::Days(days) => days * 86400,
        _ => 0,
    }
}

/// Where a part takes an instant: a snap back, as far as its unit goes, and an offset by its
/// length.
pub(super) open spec fn goes(step: Step, at: int, next: int) -> bool {
    match step {
        Step::Snap(by) => at - snap_most(step_of(by)) * nanos() <= next <= at,
        Step::Move { minus, many, by } => read_amount(step_of(by), many as int) matches Some(amount)
            && {
            &&& amount * seconds_of(by) * nanos() <= i64::MAX
            &&& next == if minus {
                at - amount * seconds_of(by) * nanos()
            } else {
                at + amount * seconds_of(by) * nanos()
            }
        },
    }
}

/// A snap goes back to an instant.
#[verifier::spinoff_prover]
proof fn lemma_snap_goes(on: On, s: Text, by: Unit, at: int) -> (next: int)
    requires
        s.len() > 0,
        says_step(Step::Snap(by), s[0], first_part(s)),
        takes(Step::Snap(by)),
        held(on, s, at),
    ensures
        held(on, after_part(s), next),
        terms::relative(on, after_part(s), next) == terms::relative(on, s, at),
        goes(Step::Snap(by), at, next),
{
    let step = Step::Snap(by);
    lemma_step_shape(s, step);
    let part = first_part(s);
    let next = terms::snapped(zone_of(on), at, part)->0;
    assert(terms::snapped(zone_of(on), at, part) is Some);
    if let Unit::Seconds(each) = by {
        let size = each * nanos();
        assert(next == at - at % size);
        assert(0 <= at % size < size) by (nonlinear_arith)
            requires
                size > 0,
        ;
        assert(size / nanos() == each);
    }
    next
}

/// An offset goes to an instant.
#[verifier::spinoff_prover]
proof fn lemma_move_goes(on: On, s: Text, minus: bool, many: i64, by: Unit, at: int) -> (next: int)
    requires
        s.len() > 0,
        says_step((Step::Move { minus, many, by }), s[0], first_part(s)),
        takes((Step::Move { minus, many, by })),
        held(on, s, at),
    ensures
        held(on, after_part(s), next),
        terms::relative(on, after_part(s), next) == terms::relative(on, s, at),
        goes((Step::Move { minus, many, by }), at, next),
{
    let step = (Step::Move { minus, many, by });
    lemma_step_shape(s, step);
    let amount = read_amount(step_of(by), many as int)->0;
    let signed = if minus {
        -amount
    } else {
        amount
    };
    lemma_sign(minus, amount);
    let next = terms::moved(on, at, step_of(by), signed)->0;
    assert(amount >= 0);
    assert(offset_held(on, at, step_of(by), signed));
    match by {
        Unit::Seconds(each) => {
            let size = each * nanos();
            assert(amount * size == amount * each * nanos()) by (nonlinear_arith)
                requires
                    size == each * nanos(),
            ;
            assert(-amount * size == -(amount * size)) by (nonlinear_arith);
        },
        Unit::Days(days) => {
            assert(amount * days * 86400 * nanos() == amount * (days * 86400) * nanos())
                by (nonlinear_arith);
            assert(-amount * days * 86400 * nanos() == -(amount * days * 86400 * nanos()))
                by (nonlinear_arith);
        },
        _ => {},
    }
    next
}

/// A part that the code takes goes from an instant to another, from where the rest of the
/// modifier gives what the whole gives.
pub(super) proof fn lemma_step_goes(on: On, s: Text, step: Step, at: int) -> (next: int)
    requires
        s.len() > 0,
        says_step(step, s[0], first_part(s)),
        takes(step),
        held(on, s, at),
    ensures
        held(on, after_part(s), next),
        terms::relative(on, after_part(s), next) == terms::relative(on, s, at),
        goes(step, at, next),
{
    match step {
        Step::Snap(by) => lemma_snap_goes(on, s, by, at),
        Step::Move { minus, many, by } => lemma_move_goes(on, s, minus, many, by, at),
    }
}

// ---- One part of a modifier
/// What a part of a modifier that the code read says of its sign and the text after it.
pub(super) open spec fn says_step(step: Step, sign: char, part: Text) -> bool {
    match step {
        Step::Snap(by) => sign == '@' && terms::unit(part) == Some(step_of(by)) && a_unit(by),
        Step::Move { minus, many, by } => {
            &&& minus == (sign == '-')
            &&& sign == '+' || sign == '-'
            &&& many == counted(part)
            &&& terms::unit(part.skip(leading(part) as int)) == Some(step_of(by))
            &&& a_unit(by)
        },
    }
}

/// Where the code reads none.
pub(super) open spec fn no_step(sign: char, part: Text) -> bool {
    if sign == '@' {
        terms::unit(part) is None
    } else if sign == '+' || sign == '-' {
        counted(part) > i64::MAX || terms::unit(part.skip(leading(part) as int)) is None
    } else {
        true
    }
}

/// What the theorem of [`Lowering::relative`](super::Lowering) asks: the time of a
/// search, a term for the instant it starts from, and a modifier that the meaning reads
/// from there, with what it assumes on the way.
pub(super) open spec fn asked(
    of: Lowering,
    on: On,
    w: World,
    sc: Scope,
    from: Term,
    modifier: Text,
    start: int,
) -> bool {
    &&& of.timely(on, w)
    &&& worth(w, from, sc, Held::Time(start))
    &&& modifier.len() > 0
    &&& terms::relative(on, modifier, start) is Some
    &&& held(on, modifier, start)
}

/// A term is the instant from which the rest of a modifier gives the wanted one.
pub(super) open spec fn stands(
    on: On,
    w: World,
    sc: Scope,
    term: Term,
    rest: Text,
    cur: int,
    goal: int,
) -> bool {
    &&& worth(w, term, sc, Held::Time(cur))
    &&& held(on, rest, cur)
    &&& terms::relative(on, rest, cur) == Some(goal)
}

/// It is one, of some instant.
pub(super) open spec fn on_way(
    on: On,
    w: World,
    sc: Scope,
    term: Term,
    rest: Text,
    goal: int,
) -> bool {
    exists|cur: int| #[trigger] stands(on, w, sc, term, rest, cur, goal)
}

/// Whether the text begins with a part that the code read.
pub(super) open spec fn begins(rest: Text, part: Step) -> bool {
    rest.len() > 0 && says_step(part, rest[0], first_part(rest))
}

/// Whether, for whoever asks what a modifier is from a term, this term is on the way
/// there with the rest of the text.
#[verifier::opaque]
pub(super) open spec fn along(
    of: Lowering,
    from: Term,
    modifier: Text,
    term: Term,
    rest: Text,
) -> bool {
    forall|on: On, w: World, sc: Scope, start: int| #[trigger]
        asked(of, on, w, sc, from, modifier, start) ==> on_way(
            on,
            w,
            sc,
            term,
            rest,
            terms::relative(on, modifier, start)->0,
        )
}

/// What [`one_step`](super::Lowering) makes of a term that is on the way is so too.
#[verifier::opaque]
pub(super) open spec fn carries(of: Lowering, from: Term, part: Step, to: Term) -> bool {
    forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
        #![trigger of.timely(on, w), on_way(on, w, sc, from, rest, goal)]
        of.timely(on, w) && on_way(on, w, sc, from, rest, goal) && begins(rest, part) ==> on_way(
            on,
            w,
            sc,
            to,
            after_part(rest),
            goal,
        )
}

/// Where it makes none, nobody who the theorem speaks of has asked for that part.
#[verifier::opaque]
pub(super) open spec fn gives_up(of: Lowering, from: Term, part: Step) -> bool {
    forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
        #![trigger of.timely(on, w), on_way(on, w, sc, from, rest, goal)]
        !(of.timely(on, w) && on_way(on, w, sc, from, rest, goal) && begins(rest, part))
}

/// At the start the term is the instant the modifier moves from, and the text is whole.
pub(super) proof fn lemma_along_start(of: Lowering, from: Term, modifier: Text)
    ensures
        along(of, from, modifier, from, modifier),
{
    reveal(along);
    assert forall|on: On, w: World, sc: Scope, start: int| #[trigger]
        asked(of, on, w, sc, from, modifier, start) implies on_way(
        on,
        w,
        sc,
        from,
        modifier,
        terms::relative(on, modifier, start)->0,
    ) by {
        assert(stands(on, w, sc, from, modifier, start, terms::relative(on, modifier, start)->0));
    }
}

/// Where the code reads no part, nobody has asked.
pub(super) proof fn lemma_along_unread(
    of: Lowering,
    from: Term,
    modifier: Text,
    term: Term,
    rest: Text,
)
    requires
        along(of, from, modifier, term, rest),
        rest.len() > 0,
        no_step(rest[0], first_part(rest)),
    ensures
        forall|on: On, w: World, sc: Scope, start: int|
            !#[trigger] asked(of, on, w, sc, from, modifier, start),
{
    reveal(along);
    assert forall|on: On, w: World, sc: Scope, start: int|
        !#[trigger] asked(of, on, w, sc, from, modifier, start) by {
        if asked(of, on, w, sc, from, modifier, start) {
            lemma_step_read(on, w, sc, term, rest, terms::relative(on, modifier, start)->0);
        }
    }
}

/// Where a part gives no term, nobody has asked either.
pub(super) proof fn lemma_along_given_up(
    of: Lowering,
    now: Lowering,
    from: Term,
    modifier: Text,
    term: Term,
    rest: Text,
    part: Step,
)
    requires
        along(of, from, modifier, term, rest),
        rest.len() > 0,
        says_step(part, rest[0], first_part(rest)),
        now.stays(of),
        gives_up(now, term, part),
    ensures
        forall|on: On, w: World, sc: Scope, start: int|
            !#[trigger] asked(of, on, w, sc, from, modifier, start),
{
    reveal(along);
    reveal(gives_up);
    assert forall|on: On, w: World, sc: Scope, start: int|
        !#[trigger] asked(of, on, w, sc, from, modifier, start) by {
        if asked(of, on, w, sc, from, modifier, start) {
            now.lemma_stays_timely(of, on, w);
            assert(now.timely(on, w));
        }
    }
}

/// A part that gives a term takes the way one part further.
pub(super) proof fn lemma_along_step(
    of: Lowering,
    now: Lowering,
    from: Term,
    modifier: Text,
    term: Term,
    rest: Text,
    part: Step,
    made: Term,
)
    requires
        along(of, from, modifier, term, rest),
        rest.len() > 0,
        says_step(part, rest[0], first_part(rest)),
        now.stays(of),
        carries(now, term, part, made),
    ensures
        along(of, from, modifier, made, after_part(rest)),
{
    reveal(along);
    reveal(carries);
    assert forall|on: On, w: World, sc: Scope, start: int| #[trigger]
        asked(of, on, w, sc, from, modifier, start) implies on_way(
        on,
        w,
        sc,
        made,
        after_part(rest),
        terms::relative(on, modifier, start)->0,
    ) by {
        now.lemma_stays_timely(of, on, w);
        assert(now.timely(on, w));
    }
}

/// Where the text is used up, the term is the instant asked for.
pub(super) proof fn lemma_along_end(of: Lowering, from: Term, modifier: Text, term: Term)
    requires
        along(of, from, modifier, term, Seq::empty()),
    ensures
        forall|on: On, w: World, sc: Scope, start: int| #[trigger]
            asked(of, on, w, sc, from, modifier, start) ==> worth(
                w,
                term,
                sc,
                Held::Time(terms::relative(on, modifier, start)->0),
            ),
{
    reveal(along);
}

/// The code reads every part that the meaning reads and the assumptions hold of.
pub(super) proof fn lemma_step_read(on: On, w: World, sc: Scope, term: Term, s: Text, goal: int)
    requires
        on_way(on, w, sc, term, s, goal),
        s.len() > 0,
    ensures
        s[0] == '+' || s[0] == '-' || s[0] == '@',
        !no_step(s[0], first_part(s)),
        forall|by: Unit|
            #![trigger step_of(by)]
            s[0] == '@' && terms::unit(first_part(s)) == Some(step_of(by)) && a_unit(by) ==> by
                != Unit::Days(7),
        forall|by: Unit|
            #![trigger step_of(by)]
            (s[0] == '+' || s[0] == '-') && terms::unit(
                first_part(s).skip(leading(first_part(s)) as int),
            ) == Some(step_of(by)) && a_unit(by) ==> {
                &&& by != Unit::Month && by != Unit::Year
                &&& read_amount(step_of(by), counted(first_part(s))) matches Some(amount) && {
                    &&& amount >= 0
                    &&& by matches Unit::Seconds(each) ==> amount * each * nanos() <= i64::MAX
                    &&& by matches Unit::Days(each) ==> amount * each * 86400 * nanos() <= i64::MAX
                }
            },
{
    let cur = choose|cur: int| #[trigger] stands(on, w, sc, term, s, cur, goal);
    if s[0] == '+' || s[0] == '-' {
        lemma_offset_part(on, s, cur);
        let part = first_part(s);
        let unit = terms::unit(part.skip(leading(part) as int))->0;
        let many = read_amount(unit, counted(part))->0;
        match unit {
            terms::Unit::Fixed(size) => {
                assert(many * size >= many) by (nonlinear_arith)
                    requires
                        many >= 0,
                        size >= 1,
                ;
                assert forall|by: Unit| a_unit(by) && unit == #[trigger] step_of(by) implies (
                by matches Unit::Seconds(each) ==> many * each * nanos() <= i64::MAX) by {
                    if let Unit::Seconds(each) = by {
                        assert(many * each * nanos() == many * (each * nanos()))
                            by (nonlinear_arith);
                    }
                }
            },
            terms::Unit::Days(size) => {
                lemma_days(part.skip(leading(part) as int));
                assert(size == 1 || size == 7);
            },
            terms::Unit::Months(_) => {},
        }
    } else if s[0] == '@' {
        lemma_snap_part(on, s, cur);
    }
}

/// A unit of days is one day, or seven.
proof fn lemma_days(s: Text)
    ensures
        terms::unit(s) matches Some(terms::Unit::Days(days)) ==> days == 1 || days == 7,
{
}

/// A snap to a fixed length.
pub(super) proof fn lemma_bin_step(
    on: On,
    w: World,
    sc: Scope,
    of: Term,
    call: formal::Json,
    r: Term,
    s: Text,
    width: Duration,
    goal: int,
)
    requires
        on_way(on, w, sc, of, s, goal),
        s.len() > 0,
        s[0] == '@',
        width.0 > 0,
        terms::unit(first_part(s)) == Some(terms::Unit::Fixed(width.0 as int)),
        call == call_json("bin"@, each(seq![of])),
        put_in(call, "width"@, width.formal(), r.formal()),
    ensures
        on_way(on, w, sc, r, after_part(s), goal),
{
    let cur = choose|cur: int| #[trigger] stands(on, w, sc, of, s, cur, goal);
    lemma_snap_part(on, s, cur);
    let size = width.0 as int;
    let next = cur - cur % size;
    assert(terms::snapped(zone_of(on), cur, first_part(s)) == Some(next));
    assert(held(on, after_part(s), next));
    lemma_bin_worth(w, sc, of, call, r, cur, width, next);
    assert(stands(on, w, sc, r, after_part(s), next, goal));
}

/// The bin of a time by a duration, from the epoch.
proof fn lemma_cut(at: int, size: int, next: int)
    requires
        size > 0,
        next == (at / size) * size,
        fits(next),
    ensures
        bin(Held::Time(at), Held::Duration(size), Held::Time(0)) == Held::Time(next),
{
    assert(one(Held::Time(at)) == Held::Time(at));
    assert(one(Held::Time(0)) == Held::Time(0));
    assert(one(Held::Duration(size)) == Held::Duration(size));
    assert(at - 0 == at);
    assert(down(at, size) == at / size);
}

/// `bin` of a time and a duration cuts from the epoch.
proof fn lemma_bin_gives(
    e: Env,
    at: int,
    size: int,
    next: int,
    inner: spec_fn(int, Held) -> Fate<Held>,
)
    requires
        size > 0,
        next == (at / size) * size,
        fits(next),
    ensures
        call(
            e,
            means::Function::Bin { width: means::Choice::Set(Held::Duration(size)), origin: None },
            seq![Held::Time(at)],
            false,
            inner,
        ) == Fate::<Held>::Ok(Held::Time(next)),
{
    hide(opentide_semantics::number::bin);
    lemma_cut(at, size, next);
    reveal(call);
    reveal(opentide_semantics::function::function);
    let values = seq![Held::Time(at)];
    let own = values.map_values(|v: Held| one(v));
    assert(own =~= values);
    assert(own[0] == values[0]);
}

/// `bin` of a time with a width cuts from the epoch.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_bin_worth(
    w: World,
    sc: Scope,
    of: Term,
    call_of: formal::Json,
    r: Term,
    at: int,
    width: Duration,
    next: int,
)
    requires
        call_of == call_json("bin"@, each(seq![of])),
        put_in(call_of, "width"@, width.formal(), r.formal()),
        width.0 > 0,
        worth(w, of, sc, Held::Time(at)),
        next == at - at % (width.0 as int),
        fits(next),
    ensures
        worth(w, r, sc, Held::Time(next)),
{
    let size = width.0 as int;
    assert(next == (at / size) * size) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(at, size);
        assert(size * (at / size) == (at / size) * size) by (nonlinear_arith);
    }
    let args = each(seq![of]);
    lemma_calls("bin"@, args);
    call_names!();
    lemma_option(call_of, "bin"@, args, "width"@, width.formal(), r.formal());
    assert(get(r.formal(), "origin"@) is None);
    let v = Held::Time(next);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "bin"@, args, x);
        lemma_length(size);
        reveal(form::function_form);
        reveal(form::bin_form);
        reveal(form::amount);
        reveal(form::number_or_duration);
        reveal(form::a_duration);
        let f = means::Function::Bin {
            width: means::Choice::Set(Held::Duration(size)),
            origin: None,
        };
        assert(x->Call_0 == f);
        let values = seq![Held::Time(at)];
        lemma_arguments_give(w, seq![of], x->Call_1, sc, values);
        assert forall|here: Scope| #[trigger] alike(here, sc) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Fate::<Held>::Ok(v) by {
            lemma_bin_gives(w.env, at, size, next, inner_of(w, f, here));
        }
        lemma_call_gives(w, f, x->Call_1, sc, values, v);
    }
}

/// The same of nothing, which is in no span.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_bin_none(
    w: World,
    sc: Scope,
    of: Term,
    call_of: formal::Json,
    r: Term,
    width: Duration,
)
    requires
        call_of == call_json("bin"@, each(seq![of])),
        put_in(call_of, "width"@, width.formal(), r.formal()),
        width.0 > 0,
        worth(w, of, sc, Held::Missing),
    ensures
        worth(w, r, sc, Held::Missing),
{
    let size = width.0 as int;
    let args = each(seq![of]);
    lemma_calls("bin"@, args);
    call_names!();
    lemma_option(call_of, "bin"@, args, "width"@, width.formal(), r.formal());
    assert(get(r.formal(), "origin"@) is None);
    let v = Held::Missing;
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "bin"@, args, x);
        lemma_length(size);
        reveal(form::function_form);
        reveal(form::bin_form);
        reveal(form::amount);
        reveal(form::number_or_duration);
        reveal(form::a_duration);
        let f = means::Function::Bin {
            width: means::Choice::Set(Held::Duration(size)),
            origin: None,
        };
        assert(x->Call_0 == f);
        let values = seq![Held::Missing];
        lemma_arguments_give(w, seq![of], x->Call_1, sc, values);
        assert forall|here: Scope| #[trigger] alike(here, sc) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Fate::<Held>::Ok(v) by {
            reveal(call);
            reveal(opentide_semantics::function::function);
            let own = values.map_values(|v: Held| one(v));
            assert(own =~= values);
            assert(own[0] == values[0]);
        }
        lemma_call_gives(w, f, x->Call_1, sc, values, v);
    }
}

/// A snap to the start of a day, a month or a year.
pub(super) proof fn lemma_day_step(
    of: Lowering,
    on: On,
    w: World,
    sc: Scope,
    from: Term,
    r: Term,
    s: Text,
    format: Text,
    unit: terms::Unit,
    goal: int,
)
    requires
        on_way(on, w, sc, from, s, goal),
        s.len() > 0,
        s[0] == '@',
        terms::unit(first_part(s)) == Some(unit),
        unit == terms::Unit::Days(1) && format == "%Y-%m-%d"@ || unit == terms::Unit::Months(1)
            && format == "%Y-%m-01"@ || unit == terms::Unit::Months(12) && format == "%Y-01-01"@,
        forall|t: int|
            #![trigger worth(w, from, sc, Held::Time(t))]
            worth(w, from, sc, Held::Time(t)) && fits(t) && within_a_day(terms::ahead_at(on, t))
                && fits(start_in(zone_of(on), format, t)) ==> worth(
                w,
                r,
                sc,
                Held::Time(start_in(zone_of(on), format, t)),
            ),
    ensures
        on_way(on, w, sc, r, after_part(s), goal),
{
    let cur = choose|cur: int| #[trigger] stands(on, w, sc, from, s, cur, goal);
    lemma_snap_part(on, s, cur);
    let next = start_in(zone_of(on), format, cur);
    lemma_start_is_snap(zone_of(on), format, unit, cur, first_part(s));
    assert(held(on, after_part(s), next));
    assert(worth(w, r, sc, Held::Time(next)));
    assert(stands(on, w, sc, r, after_part(s), next, goal));
}

/// Offsets: so many of a fixed length, or so many days on clocks that do not change.
pub(super) proof fn lemma_move_step(
    on: On,
    w: World,
    sc: Scope,
    from: Term,
    span: Term,
    r: Term,
    s: Text,
    written: Constant,
    minus: bool,
    many: i64,
    by: Unit,
    length: Duration,
    amount: int,
    goal: int,
)
    requires
        read_amount(step_of(by), many as int) == Some(amount),
        on_way(on, w, sc, from, s, goal),
        s.len() > 0,
        says_step(Step::Move { minus, many, by }, s[0], first_part(s)),
        written == Constant::Duration(length),
        forall|x: means::Term| #[trigger]
            says_term(span.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                written.says(),
                v,
            )),
        by matches Unit::Seconds(each) ==> {
            &&& i64::MIN <= amount * each * 1_000_000_000 <= i64::MAX ==> length.0 == amount * each
                * 1_000_000_000
        },
        by matches Unit::Days(each) ==> {
            &&& i64::MIN <= amount * each * 86400 * 1_000_000_000 <= i64::MAX ==> length.0 == amount
                * each * 86400 * 1_000_000_000
        },
        by is Seconds || by is Days,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![from, span]),
                xs,
            ) && says_function(
                call_json(
                    if minus {
                        "subtract"@
                    } else {
                        "add"@
                    },
                    each(seq![from, span]),
                ),
                f,
            )),
    ensures
        on_way(on, w, sc, r, after_part(s), goal),
{
    let cur = choose|cur: int| #[trigger] stands(on, w, sc, from, s, cur, goal);
    lemma_offset_part(on, s, cur);
    let part = first_part(s);
    let signed = if s[0] == '-' {
        -amount
    } else {
        amount
    };
    let unit = step_of(by);
    let next = terms::moved(on, cur, unit, signed)->0;
    let size = match unit {
        terms::Unit::Fixed(size) => size,
        terms::Unit::Days(days) => days * 86400 * nanos(),
        terms::Unit::Months(_) => 0,
    };
    let long = amount * size;
    assert(0 <= long <= i64::MAX && length.0 == long && next == cur + signed * size) by {
        match by {
            Unit::Seconds(each) => {
                assert(amount * size == amount * each * 1_000_000_000) by (nonlinear_arith)
                    requires
                        size == each * 1_000_000_000,
                ;
                assert(long >= 0) by (nonlinear_arith)
                    requires
                        long == amount * size,
                        amount >= 0,
                        size >= 0,
                ;
            },
            Unit::Days(each) => {
                assert(amount * size == amount * each * 86400 * 1_000_000_000) by (nonlinear_arith)
                    requires
                        size == each * 86400 * 1_000_000_000,
                ;
                assert(amount * each * 86400 * nanos() == amount * size);
                assert(long >= 0) by (nonlinear_arith)
                    requires
                        long == amount * size,
                        amount >= 0,
                        size >= 0,
                ;
                assert(signed * each * 86400 * nanos() == signed * size) by (nonlinear_arith)
                    requires
                        size == each * 86400 * nanos(),
                ;
            },
            _ => {},
        }
    }
    assert(signed * size == if minus {
        -long
    } else {
        long
    }) by (nonlinear_arith)
        requires
            signed == if minus {
                -amount
            } else {
                amount
            },
            long == amount * size,
    ;
    assert(held(on, after_part(s), next));
    lemma_constant_worth(w, written, span, sc);
    lemma_sum_worth(w, sc, from, span, r, cur, long, minus, next);
    assert(stands(on, w, sc, r, after_part(s), next, goal));
}

/// The time a length before or after another, where 64 bits hold it.
#[verifier::spinoff_prover]
proof fn lemma_time_moves(minus: bool, at: int, long: int, next: int)
    requires
        next == if minus {
            at - long
        } else {
            at + long
        },
        fits(next),
    ensures
        moves(!minus, Held::Time(at), Held::Duration(long)) == Held::Time(next),
{
    assert(1int * long == long && (-1int) * long == -long) by (nonlinear_arith);
    assert(operand(Held::Time(at)) == Some(Held::Time(at)));
    assert(operand(Held::Duration(long)) == Some(Held::Duration(long)));
}

/// `add` and `subtract` of a time and a length.
proof fn lemma_sum_worth(
    w: World,
    sc: Scope,
    of: Term,
    span: Term,
    r: Term,
    at: int,
    long: int,
    minus: bool,
    next: int,
)
    requires
        worth(w, of, sc, Held::Time(at)),
        worth(w, span, sc, Held::Duration(long)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of, span]),
                xs,
            ) && says_function(
                call_json(
                    if minus {
                        "subtract"@
                    } else {
                        "add"@
                    },
                    each(seq![of, span]),
                ),
                f,
            )),
        next == if minus {
            at - long
        } else {
            at + long
        },
        fits(next),
    ensures
        worth(w, r, sc, Held::Time(next)),
{
    let v = Held::Time(next);
    let args = seq![of, span];
    let name = if minus {
        "subtract"@
    } else {
        "add"@
    };
    letters!["add" "subtract" "type_of"];
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        let f = x->Call_0;
        lemma_known(name, each(args), f);
        assert(f == mover(!minus));
        let xs = x->Call_1;
        let values = seq![Held::Time(at), Held::Duration(long)];
        lemma_arguments_give(w, args, xs, sc, values);
        lemma_moved_gives(w, !minus, xs, sc, values[0], values[1]);
        assert(operand(values[0]) == Some(values[0]));
        assert(operand(values[1]) == Some(values[1]));
        lemma_time_moves(minus, at, long, next);
    }
}

// ---- What one part makes of the way
/// A part that the module can hold: a snap to a day, not to a week, or a length that
/// 64 bits of nanoseconds hold.
pub(super) open spec fn holds_part(part: Step) -> bool {
    match part {
        Step::Snap(by) => takes(part),
        Step::Move { minus, many, by } => read_amount(step_of(by), many as int) matches Some(amount)
            && match by {
            Unit::Seconds(each) => amount * each * nanos() <= i64::MAX,
            Unit::Days(each) => amount * each * 86400 * nanos() <= i64::MAX,
            _ => false,
        },
    }
}

/// The unit of a part.
pub(super) open spec fn unit_of(part: Step) -> Unit {
    match part {
        Step::Snap(by) => by,
        Step::Move { by, .. } => by,
    }
}

/// Nobody has asked for a part that the module cannot hold.
pub(super) proof fn lemma_gives_up(of: Lowering, from: Term, part: Step)
    requires
        a_unit(unit_of(part)) && (part matches Step::Move { many, .. } ==> many >= 0)
            ==> !holds_part(part),
    ensures
        gives_up(of, from, part),
{
    reveal(gives_up);
    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
        #![trigger of.timely(on, w), on_way(on, w, sc, from, rest, goal)]
        !(of.timely(on, w) && on_way(on, w, sc, from, rest, goal) && begins(rest, part)) by {
        if on_way(on, w, sc, from, rest, goal) && begins(rest, part) {
            lemma_step_read(on, w, sc, from, rest, goal);
            assert(step_of(unit_of(part)) == step_of(unit_of(part)));
        }
    }
}

/// `bin` carries the way on over a snap to seconds, minutes or hours.
pub(super) proof fn lemma_bin_carries(
    of: Lowering,
    from: Term,
    call: formal::Json,
    r: Term,
    each_of: i64,
    width: Duration,
)
    requires
        a_unit(Unit::Seconds(each_of)) ==> width.0 == each_of * 1_000_000_000,
        call == call_json("bin"@, each(seq![from])),
        put_in(call, "width"@, width.formal(), r.formal()),
    ensures
        carries(of, from, Step::Snap(Unit::Seconds(each_of)), r),
{
    reveal(carries);
    let part = Step::Snap(Unit::Seconds(each_of));
    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
        #![trigger of.timely(on, w), on_way(on, w, sc, from, rest, goal)]
        of.timely(on, w) && on_way(on, w, sc, from, rest, goal) && begins(
            rest,
            part,
        ) implies on_way(on, w, sc, r, after_part(rest), goal) by {
        lemma_bin_step(on, w, sc, from, call, r, rest, width, goal);
    }
}

/// The start of a day, a month or a year carries the way on over its snap.
pub(super) proof fn lemma_day_carries(of: Lowering, from: Term, r: Term, by: Unit, format: Text)
    requires
        by == Unit::Days(1) && format == "%Y-%m-%d"@ || by == Unit::Month && format == "%Y-%m-01"@
            || by == Unit::Year && format == "%Y-01-01"@,
        forall|on: On, w: World, sc: Scope, t: int|
            #![trigger of.timely(on, w), worth(w, from, sc, Held::Time(t))]
            of.timely(on, w) && worth(w, from, sc, Held::Time(t)) && fits(t) && within_a_day(
                terms::ahead_at(on, t),
            ) && fits(start_in(zone_of(on), format, t)) ==> worth(
                w,
                r,
                sc,
                Held::Time(start_in(zone_of(on), format, t)),
            ),
    ensures
        carries(of, from, Step::Snap(by), r),
{
    reveal(carries);
    let part = Step::Snap(by);
    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
        #![trigger of.timely(on, w), on_way(on, w, sc, from, rest, goal)]
        of.timely(on, w) && on_way(on, w, sc, from, rest, goal) && begins(
            rest,
            part,
        ) implies on_way(on, w, sc, r, after_part(rest), goal) by {
        lemma_day_step(of, on, w, sc, from, r, rest, format, step_of(by), goal);
    }
}

/// `add` and `subtract` carry the way on over an offset.
pub(super) proof fn lemma_move_carries(
    of: Lowering,
    from: Term,
    span: Term,
    r: Term,
    written: Constant,
    minus: bool,
    many: i64,
    by: Unit,
    length: Duration,
    amount: int,
)
    requires
        read_amount(step_of(by), many as int) == Some(amount),
        written == Constant::Duration(length),
        forall|x: means::Term| #[trigger]
            says_term(span.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                written.says(),
                v,
            )),
        by matches Unit::Seconds(each) ==> {
            &&& i64::MIN <= amount * each * 1_000_000_000 <= i64::MAX ==> length.0 == amount * each
                * 1_000_000_000
        },
        by matches Unit::Days(each) ==> {
            &&& i64::MIN <= amount * each * 86400 * 1_000_000_000 <= i64::MAX ==> length.0 == amount
                * each * 86400 * 1_000_000_000
        },
        by is Seconds || by is Days,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![from, span]),
                xs,
            ) && says_function(
                call_json(
                    if minus {
                        "subtract"@
                    } else {
                        "add"@
                    },
                    each(seq![from, span]),
                ),
                f,
            )),
    ensures
        carries(of, from, Step::Move { minus, many, by }, r),
{
    reveal(carries);
    let part = Step::Move { minus, many, by };
    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
        #![trigger of.timely(on, w), on_way(on, w, sc, from, rest, goal)]
        of.timely(on, w) && on_way(on, w, sc, from, rest, goal) && begins(
            rest,
            part,
        ) implies on_way(on, w, sc, r, after_part(rest), goal) by {
        lemma_step_read(on, w, sc, from, rest, goal);
        lemma_move_step(
            on,
            w,
            sc,
            from,
            span,
            r,
            rest,
            written,
            minus,
            many,
            by,
            length,
            amount,
            goal,
        );
    }
}

// ---- Days of the calendar
/// The three formats are different texts.
proof fn lemma_formats()
    ensures
        "%Y-%m-%d"@ != "%Y-%m-01"@,
        "%Y-%m-%d"@ != "%Y-01-01"@,
        "%Y-%m-01"@ != "%Y-01-01"@,
{
    reveal_strlit("%Y-%m-%d");
    reveal_strlit("%Y-%m-01");
    reveal_strlit("%Y-01-01");
    assert("%Y-%m-01"@[6] != "%Y-%m-%d"@[6]);
    assert("%Y-01-01"@[4] != "%Y-%m-%d"@[4]);
    assert("%Y-01-01"@[4] != "%Y-%m-01"@[4]);
}

/// The day that a snap by a format gives, of the date and time the clocks show.
pub(super) open spec fn snap_day(format: Text, c: Civil) -> int {
    if format == "%Y-%m-%d"@ {
        day_number(c.year, c.month, c.day)
    } else if format == "%Y-%m-01"@ {
        day_number(c.year, c.month, 1)
    } else {
        day_number(c.year, 1, 1)
    }
}

/// The instant at which that day starts where the user is.
pub(super) open spec fn start_in(zone: Text, format: Text, at: int) -> int {
    terms::midnight(zone, snap_day(format, civil(zone, at)))
}

/// It is what the meaning's snap gives.
#[verifier::spinoff_prover]
proof fn lemma_start_is_snap(zone: Text, format: Text, unit: terms::Unit, at: int, name: Text)
    requires
        terms::unit(name) == Some(unit),
        unit == terms::Unit::Days(1) && format == "%Y-%m-%d"@ || unit == terms::Unit::Months(1)
            && format == "%Y-%m-01"@ || unit == terms::Unit::Months(12) && format == "%Y-01-01"@,
        fits(at),
        within_a_day(ahead(zone, at / nanos())),
    ensures
        terms::snapped(zone, at, name) == Some(start_in(zone, format, at)),
{
    lemma_formats();
    lemma_clocks(zone, at);
}

/// What the clocks and the calendar show at a time that 64 bits hold, on clocks within a
/// day of UTC: a date of four digits of a year.
proof fn lemma_clocks(zone: Text, at: int)
    requires
        fits(at),
        within_a_day(ahead(zone, at / second())),
    ensures
        ({
            let c = civil(zone, at);
            &&& 0 <= c.year < 10000
            &&& 1 <= c.month <= 12
            &&& 1 <= c.day <= month_days(c.year, c.month)
        }),
{
    let wall = at / second() + ahead(zone, at / second());
    crate::clock::lemma_date(wall / 86400);
}

/// The text of a date by one of the three formats is read back as the start of its day.
pub(super) proof fn lemma_dates(zone: Text, format: Text, at: int)
    requires
        format == "%Y-%m-%d"@ || format == "%Y-%m-01"@ || format == "%Y-01-01"@,
        fits(at),
        within_a_day(ahead(zone, at / second())),
    ensures
        parse_time("%Y-%m-%d"@, zone, format_time(format, zone, at)) == Some(
            start_in(zone, format, at),
        ),
{
    let c = civil(zone, at);
    lemma_clocks(zone, at);
    let month = if format == "%Y-01-01"@ {
        1
    } else {
        c.month
    };
    let day = if format == "%Y-%m-%d"@ {
        c.day
    } else {
        1
    };
    lemma_formats();
    lemma_date_text(zone, format, at);
    lemma_date_read(zone, c.year, month, day);
    assert(snap_day(format, c) == day_number(c.year, month, day));
    assert(second() == nanos());
}

/// A date of four digits of a year, two of a month and two of a day.
spec fn dashed(year: int, month: int, day: int) -> Text {
    last_digits(year, 4) + seq!['-'] + last_digits(month, 2) + seq!['-'] + last_digits(day, 2)
}

/// The parts of the three formats.
spec fn parts_of(format: Text) -> Seq<Piece> {
    let (month, day) = (Piece::Month { short: false }, Piece::Day { short: false });
    let dash = Piece::Plain('-');
    let (zero, one) = (Piece::Plain('0'), Piece::Plain('1'));
    if format == "%Y-%m-%d"@ {
        seq![Piece::Year, dash, month, dash, day]
    } else if format == "%Y-%m-01"@ {
        seq![Piece::Year, dash, month, dash, zero, one]
    } else {
        seq![Piece::Year, dash, zero, one, dash, zero, one]
    }
}

/// Another character stands for itself.
proof fn lemma_plain_piece(c: char, rest: Text, after: Seq<Piece>)
    requires
        c != '%',
        pieces(rest) == Some(after),
    ensures
        pieces(seq![c] + rest) == Some(seq![Piece::Plain(c)] + after),
{
    reveal_with_fuel(opentide_semantics::dated::pieces, 1);
    assert((seq![c] + rest).skip(1) =~= rest);
}

/// A year, a month or a day after a `%`.
proof fn lemma_letter_piece(c: char, made: Piece, rest: Text, after: Seq<Piece>)
    requires
        c == 'Y' && made == Piece::Year || c == 'm' && made == (Piece::Month { short: false }) || c
            == 'd' && made == (Piece::Day { short: false }),
        pieces(rest) == Some(after),
    ensures
        pieces(seq!['%', c] + rest) == Some(seq![made] + after),
{
    reveal_with_fuel(opentide_semantics::dated::pieces, 1);
    let format = seq!['%', c] + rest;
    assert(format.skip(1) =~= seq![c] + rest);
    assert(format.skip(2) =~= rest);
}

proof fn lemma_no_piece()
    ensures
        pieces(Seq::empty()) == Some(Seq::<Piece>::empty()),
{
    reveal_with_fuel(opentide_semantics::dated::pieces, 1);
}

/// `-%d` at the end, and `-01`.
proof fn lemma_day_end()
    ensures
        pieces(seq!['-', '%', 'd']) == Some(seq![Piece::Plain('-'), Piece::Day { short: false }]),
        pieces(seq!['-', '0', '1']) == Some(
            seq![Piece::Plain('-'), Piece::Plain('0'), Piece::Plain('1')],
        ),
{
    let none = Seq::<char>::empty();
    let nothing = Seq::<Piece>::empty();
    let day = Piece::Day { short: false };
    lemma_no_piece();
    lemma_letter_piece('d', day, none, nothing);
    assert(seq!['%', 'd'] + none =~= seq!['%', 'd']);
    assert(seq![day] + nothing =~= seq![day]);
    lemma_plain_piece('-', seq!['%', 'd'], seq![day]);
    assert(seq!['-'] + seq!['%', 'd'] =~= seq!['-', '%', 'd']);
    assert(seq![Piece::Plain('-')] + seq![day] =~= seq![Piece::Plain('-'), day]);
    lemma_plain_piece('1', none, nothing);
    assert(seq!['1'] + none =~= seq!['1']);
    assert(seq![Piece::Plain('1')] + nothing =~= seq![Piece::Plain('1')]);
    lemma_plain_piece('0', seq!['1'], seq![Piece::Plain('1')]);
    assert(seq!['0'] + seq!['1'] =~= seq!['0', '1']);
    assert(seq![Piece::Plain('0')] + seq![Piece::Plain('1')] =~= seq![
        Piece::Plain('0'),
        Piece::Plain('1'),
    ]);
    lemma_plain_piece('-', seq!['0', '1'], seq![Piece::Plain('0'), Piece::Plain('1')]);
    assert(seq!['-'] + seq!['0', '1'] =~= seq!['-', '0', '1']);
    assert(seq![Piece::Plain('-')] + seq![Piece::Plain('0'), Piece::Plain('1')] =~= seq![
        Piece::Plain('-'),
        Piece::Plain('0'),
        Piece::Plain('1'),
    ]);
}

/// A year before the rest.
proof fn lemma_from_year(rest: Text, after: Seq<Piece>)
    requires
        pieces(rest) == Some(after),
    ensures
        pieces(seq!['%', 'Y'] + rest) == Some(seq![Piece::Year] + after),
{
    lemma_letter_piece('Y', Piece::Year, rest, after);
}

proof fn lemma_day_pieces()
    ensures
        pieces("%Y-%m-%d"@) == Some(parts_of("%Y-%m-%d"@)),
{
    reveal_strlit("%Y-%m-%d");
    let month = Piece::Month { short: false };
    let tail = seq!['-', '%', 'd'];
    let end = seq![Piece::Plain('-'), Piece::Day { short: false }];
    lemma_day_end();
    lemma_letter_piece('m', month, tail, end);
    let from_month = seq!['%', 'm'] + tail;
    lemma_plain_piece('-', from_month, seq![month] + end);
    let dashed = seq!['-'] + from_month;
    lemma_from_year(dashed, seq![Piece::Plain('-')] + (seq![month] + end));
    assert(seq!['%', 'Y'] + dashed =~= "%Y-%m-%d"@);
    assert(seq![Piece::Year] + (seq![Piece::Plain('-')] + (seq![month] + end)) =~= parts_of(
        "%Y-%m-%d"@,
    ));
}

proof fn lemma_month_pieces()
    ensures
        pieces("%Y-%m-01"@) == Some(parts_of("%Y-%m-01"@)),
{
    reveal_strlit("%Y-%m-%d");
    reveal_strlit("%Y-%m-01");
    assert("%Y-%m-01"@[6] != "%Y-%m-%d"@[6]);
    let month = Piece::Month { short: false };
    let tail = seq!['-', '0', '1'];
    let end = seq![Piece::Plain('-'), Piece::Plain('0'), Piece::Plain('1')];
    lemma_day_end();
    lemma_letter_piece('m', month, tail, end);
    let from_month = seq!['%', 'm'] + tail;
    lemma_plain_piece('-', from_month, seq![month] + end);
    let dashed = seq!['-'] + from_month;
    lemma_from_year(dashed, seq![Piece::Plain('-')] + (seq![month] + end));
    assert(seq!['%', 'Y'] + dashed =~= "%Y-%m-01"@);
    assert(seq![Piece::Year] + (seq![Piece::Plain('-')] + (seq![month] + end)) =~= parts_of(
        "%Y-%m-01"@,
    ));
}

proof fn lemma_year_pieces()
    ensures
        pieces("%Y-01-01"@) == Some(parts_of("%Y-01-01"@)),
{
    reveal_strlit("%Y-01-01");
    lemma_formats();
    let tail = seq!['-', '0', '1'];
    let end = seq![Piece::Plain('-'), Piece::Plain('0'), Piece::Plain('1')];
    lemma_day_end();
    let (zero, one) = (Piece::Plain('0'), Piece::Plain('1'));
    lemma_plain_piece('1', tail, end);
    lemma_plain_piece('0', seq!['1'] + tail, seq![one] + end);
    lemma_plain_piece('-', seq!['0'] + (seq!['1'] + tail), seq![zero] + (seq![one] + end));
    let dashed = seq!['-'] + (seq!['0'] + (seq!['1'] + tail));
    let after = seq![Piece::Plain('-')] + (seq![zero] + (seq![one] + end));
    lemma_from_year(dashed, after);
    assert(seq!['%', 'Y'] + dashed =~= "%Y-01-01"@);
    assert(seq![Piece::Year] + after =~= parts_of("%Y-01-01"@));
}

/// The year and the month that the formats begin with.
proof fn lemma_written_front(ps: Seq<Piece>, c: Civil, ahead: int, month: Text)
    requires
        ps.len() >= 4,
        ps[0] == Piece::Year,
        ps[1] == Piece::Plain('-'),
        ps[3] == Piece::Plain('-'),
        written(ps[2], c, ahead) == month,
    ensures
        all_written(ps, 4, c, ahead) == last_digits(c.year, 4) + seq!['-'] + month + seq!['-'],
{
    let year = last_digits(c.year, 4);
    let dash = seq!['-'];
    assert(all_written(ps, 0, c, ahead) =~= Seq::empty());
    assert(all_written(ps, 1, c, ahead) =~= year) by {
        assert(written(ps[0], c, ahead) == year);
    }
    assert(all_written(ps, 2, c, ahead) =~= year + dash) by {
        assert(written(ps[1], c, ahead) == dash);
    }
    assert(all_written(ps, 3, c, ahead) =~= year + dash + month);
    assert(all_written(ps, 4, c, ahead) =~= year + dash + month + dash) by {
        assert(written(ps[3], c, ahead) == dash);
    }
}

/// `01` as two digits of one.
proof fn lemma_one_written(ps: Seq<Piece>, n: nat, c: Civil, ahead: int)
    requires
        n + 1 < ps.len(),
        ps[n as int] == Piece::Plain('0'),
        ps[n + 1int] == Piece::Plain('1'),
    ensures
        all_written(ps, n + 2, c, ahead) == all_written(ps, n, c, ahead) + last_digits(1, 2),
{
    assert(last_digits(1, 2) =~= seq!['0', '1']) by {
        reveal_with_fuel(last_digits, 3);
    }
    assert(written(ps[n as int], c, ahead) == seq!['0']);
    assert(written(ps[n + 1int], c, ahead) == seq!['1']);
    assert(all_written(ps, n + 1, c, ahead) =~= all_written(ps, n, c, ahead) + seq!['0']);
    assert(all_written(ps, n + 2, c, ahead) =~= all_written(ps, n + 1, c, ahead) + seq!['1']);
    assert(all_written(ps, n + 2, c, ahead) =~= all_written(ps, n, c, ahead) + last_digits(1, 2));
}

/// What the parts of the three formats write.
proof fn lemma_day_written(c: Civil, ahead: int)
    ensures
        ({
            let ps = seq![
                Piece::Year,
                Piece::Plain('-'),
                Piece::Month { short: false },
                Piece::Plain('-'),
                Piece::Day { short: false },
            ];
            all_written(ps, 5, c, ahead) == dashed(c.year, c.month, c.day)
        }),
{
    let ps = seq![
        Piece::Year,
        Piece::Plain('-'),
        Piece::Month { short: false },
        Piece::Plain('-'),
        Piece::Day { short: false },
    ];
    lemma_written_front(ps, c, ahead, last_digits(c.month, 2));
    assert(written(ps[4], c, ahead) == last_digits(c.day, 2));
    assert(all_written(ps, 5, c, ahead) =~= dashed(c.year, c.month, c.day));
}

proof fn lemma_month_written(c: Civil, ahead: int)
    ensures
        ({
            let ps = seq![
                Piece::Year,
                Piece::Plain('-'),
                Piece::Month { short: false },
                Piece::Plain('-'),
                Piece::Plain('0'),
                Piece::Plain('1'),
            ];
            all_written(ps, 6, c, ahead) == dashed(c.year, c.month, 1)
        }),
{
    let ps = seq![
        Piece::Year,
        Piece::Plain('-'),
        Piece::Month { short: false },
        Piece::Plain('-'),
        Piece::Plain('0'),
        Piece::Plain('1'),
    ];
    lemma_written_front(ps, c, ahead, last_digits(c.month, 2));
    lemma_one_written(ps, 4, c, ahead);
    assert(all_written(ps, 6, c, ahead) =~= dashed(c.year, c.month, 1));
}

proof fn lemma_year_written(c: Civil, ahead: int)
    ensures
        ({
            let ps = seq![
                Piece::Year,
                Piece::Plain('-'),
                Piece::Plain('0'),
                Piece::Plain('1'),
                Piece::Plain('-'),
                Piece::Plain('0'),
                Piece::Plain('1'),
            ];
            all_written(ps, 7, c, ahead) == dashed(c.year, 1, 1)
        }),
{
    let ps = seq![
        Piece::Year,
        Piece::Plain('-'),
        Piece::Plain('0'),
        Piece::Plain('1'),
        Piece::Plain('-'),
        Piece::Plain('0'),
        Piece::Plain('1'),
    ];
    let year = last_digits(c.year, 4);
    let dash = seq!['-'];
    assert(all_written(ps, 0, c, ahead) =~= Seq::empty());
    assert(all_written(ps, 1, c, ahead) =~= year) by {
        assert(written(ps[0], c, ahead) == year);
    }
    assert(all_written(ps, 2, c, ahead) =~= year + dash) by {
        assert(written(ps[1], c, ahead) == dash);
    }
    lemma_one_written(ps, 2, c, ahead);
    assert(all_written(ps, 5, c, ahead) =~= year + dash + last_digits(1, 2) + dash) by {
        assert(written(ps[4], c, ahead) == dash);
    }
    lemma_one_written(ps, 5, c, ahead);
    assert(all_written(ps, 7, c, ahead) =~= dashed(c.year, 1, 1));
}

/// What the three formats write.
proof fn lemma_date_text(zone: Text, format: Text, at: int)
    requires
        format == "%Y-%m-%d"@ || format == "%Y-%m-01"@ || format == "%Y-01-01"@,
    ensures
        format_time(format, zone, at) == ({
            let c = civil(zone, at);
            dashed(
                c.year,
                if format == "%Y-01-01"@ {
                    1
                } else {
                    c.month
                },
                if format == "%Y-%m-%d"@ {
                    c.day
                } else {
                    1
                },
            )
        }),
{
    lemma_formats();
    let c = civil(zone, at);
    let much = ahead(zone, at / second());
    if format == "%Y-%m-%d"@ {
        lemma_day_pieces();
        lemma_day_written(c, much);
    } else if format == "%Y-%m-01"@ {
        lemma_month_pieces();
        lemma_month_written(c, much);
    } else {
        lemma_year_pieces();
        lemma_year_written(c, much);
    }
    reveal(opentide_semantics::dated::format_time);
}

/// Such a date is read as the start of that day where the user is.
proof fn lemma_date_read(zone: Text, year: int, month: int, day: int)
    requires
        0 <= year < 10000,
        1 <= month <= 12,
        1 <= day <= month_days(year, month),
    ensures
        parse_time("%Y-%m-%d"@, zone, dashed(year, month, day)) == Some(
            shown_at(zone, day_number(year, month, day) * 86400) * second(),
        ),
{
    let s = dashed(year, month, day);
    assert(ten_to(4) == 10000 && ten_to(2) == 100) by {
        reveal_with_fuel(ten_to, 5);
    }
    lemma_last_digits(year, 4);
    lemma_last_digits(month, 2);
    lemma_last_digits(day, 2);
    let (y, m, d) = (last_digits(year, 4), last_digits(month, 2), last_digits(day, 2));
    assert(s.len() == 10);
    assert(s.subrange(0, 4) =~= y);
    assert(s.subrange(5, 7) =~= m);
    assert(s.subrange(8, 10) =~= d);
    assert(s[4] == '-' && s[7] == '-');
    assert forall|i: int| 0 <= i < 10 && i != 4 && i != 7 implies '0' <= #[trigger] s[i] && s[i]
        <= '9' by {
        if i < 4 {
            assert(s[i] == y[i]);
        } else if i < 7 {
            assert(s[i] == m[i - 5]);
        } else {
            assert(s[i] == d[i - 8]);
        }
    }
    assert(digits_end(s, 0, 4) == 4) by {
        reveal_with_fuel(digits_end, 5);
    }
    assert(digits_end(s, 5, 2) == 7 && digits_end(s, 8, 2) == 10) by {
        reveal_with_fuel(digits_end, 3);
    }
    lemma_day_pieces();
    let ps = parts_of("%Y-%m-%d"@);
    let one = Said { year: Some(year), ..unsaid() };
    let two = Said { month: Some(month), ..one };
    let all = Said { day: Some(day), ..two };
    assert(said(ps, 0, s, 0, unsaid()) == Some(all)) by {
        reveal_with_fuel(opentide_semantics::dated::said, 6);
    }
    reveal(opentide_semantics::dated::parse_time);
    assert(is_time(all));
}

// ---- The zone
/// What the module reads as the user's zone is the meaning's.
proof fn lemma_zone(of: Lowering, on: On, w: World, j: formal::Json, zone: means::Choice<Text>)
    requires
        of.timely(on, w),
        of.writes_zone(j),
        form::name_option(j) == Some(zone),
    ensures
        taken(w.env, zone) == zone_of(on),
{
    match on.zone {
        Some(known) => {
            lemma_known_zone(of, j);
            assert(!has_key(j, "open"@));
        },
        None => {
            let why = lemma_open_zone(of, j);
            letters!["open" "id" "reason" "spl" "zone" "spl:" "spl:zone" ":"];
            lemma_open_name(why, zone);
            assert(why.name() =~= open_name("zone"@));
            let value = (on.env.opened)(open_name("zone"@)).value;
            let text = value->Str_0;
            assert(text.word() == (w.env.opened)(why.name()).value);
        },
    }
}

/// The JSON of a known zone is its text.
proof fn lemma_known_zone(of: Lowering, j: formal::Json)
    requires
        of.writes_zone(j),
        of.whole().zone is Some,
    ensures
        j == formal::Json::Str(of.whole().zone->0),
{
    of.lemma_writes(j);
}

/// And that of an unknown one the open value the profile names.
proof fn lemma_open_zone(of: Lowering, j: formal::Json) -> (why: Unknown)
    requires
        of.writes_zone(j),
        of.whole().zone is None,
        of.speaks_spl(),
    ensures
        j == open_json(why, formal::Json::Str("any"@)),
        why.name() == "spl"@ + seq![':'] + "zone"@,
{
    of.lemma_writes(j);
    choose|why: Unknown|
        why.name() == "spl"@ + seq![':'] + "zone"@ && j == #[trigger] open_json(
            why,
            formal::Json::Str("any"@),
        )
}

/// What an open value of any text is read as.
proof fn lemma_open_name(why: Unknown, zone: means::Choice<Text>)
    requires
        form::name_option(open_json(why, formal::Json::Str("any"@))) == Some(zone),
    ensures
        zone == means::Choice::Open(Open::<Text> { id: why.name(), candidates: None }),
{
    let j = open_json(why, formal::Json::Str("any"@));
    let of = j->Object_0;
    letters!["open" "id" "reason"];
    lemma_under(of, "open"@, 0);
    lemma_under(of, "id"@, 1);
}

/// The text of a time; nothing of nothing.
pub(super) open spec fn dated(format: Text, zone: Text, of: Held) -> Held {
    match of {
        Held::Time(at) => Held::Str(format_time(format, zone, at)),
        _ => Held::Missing,
    }
}

/// `format_time` of a time or of nothing by a format, on the user's clocks.
pub(super) proof fn lemma_format_of(
    me: Lowering,
    on: On,
    w: World,
    sc: Scope,
    of: Term,
    call_of: formal::Json,
    dressed: formal::Json,
    zj: formal::Json,
    r: Term,
    format: Text,
    given: Held,
)
    requires
        me.timely(on, w),
        me.writes_zone(zj),
        call_of == call_json("format_time"@, each(seq![of])),
        put_in(call_of, "format"@, formal::Json::Str(format), dressed),
        put_in(dressed, "zone"@, zj, r.formal()),
        given is Time || given is Missing,
        worth(w, of, sc, given),
    ensures
        worth(w, r, sc, dated(format, zone_of(on), given)),
{
    let v = dated(format, zone_of(on), given);
    let args = each(seq![of]);
    lemma_calls("format_time"@, args);
    call_names!();
    lemma_option(call_of, "format_time"@, args, "format"@, formal::Json::Str(format), dressed);
    lemma_option(dressed, "format_time"@, args, "zone"@, zj, r.formal());
    assert(get(r.formal(), "format"@) == Some(formal::Json::Str(format)));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "format_time"@, args, x);
        reveal(form::function_form);
        reveal(form::format_time_form);
        let zone = form::name_option(zj)->0;
        let f = means::Function::FormatTime { format, zone };
        assert(x->Call_0 == f);
        lemma_zone(me, on, w, zj, zone);
        let values = seq![given];
        lemma_arguments_give(w, seq![of], x->Call_1, sc, values);
        assert forall|here: Scope| #[trigger] alike(here, sc) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Fate::<Held>::Ok(v) by {
            reveal(call);
            reveal(opentide_semantics::function::function);
            let own = values.map_values(|v: Held| one(v));
            assert(own =~= values);
            assert(own[0] == values[0]);
        }
        lemma_call_gives(w, f, x->Call_1, sc, values, v);
    }
}

/// `format_time` of a time by a format, on the user's clocks.
pub(super) proof fn lemma_format_worth(
    me: Lowering,
    on: On,
    w: World,
    sc: Scope,
    of: Term,
    call_of: formal::Json,
    dressed: formal::Json,
    zj: formal::Json,
    r: Term,
    format: Text,
    at: int,
)
    requires
        me.timely(on, w),
        me.writes_zone(zj),
        call_of == call_json("format_time"@, each(seq![of])),
        put_in(call_of, "format"@, formal::Json::Str(format), dressed),
        put_in(dressed, "zone"@, zj, r.formal()),
        worth(w, of, sc, Held::Time(at)),
    ensures
        worth(w, r, sc, Held::Str(format_time(format, zone_of(on), at))),
{
    lemma_format_of(me, on, w, sc, of, call_of, dressed, zj, r, format, Held::Time(at));
}

/// The same of nothing, which has no text.
pub(super) proof fn lemma_format_none(
    me: Lowering,
    on: On,
    w: World,
    sc: Scope,
    of: Term,
    call_of: formal::Json,
    dressed: formal::Json,
    zj: formal::Json,
    r: Term,
    format: Text,
)
    requires
        me.timely(on, w),
        me.writes_zone(zj),
        call_of == call_json("format_time"@, each(seq![of])),
        put_in(call_of, "format"@, formal::Json::Str(format), dressed),
        put_in(dressed, "zone"@, zj, r.formal()),
        worth(w, of, sc, Held::Missing),
    ensures
        worth(w, r, sc, Held::Missing),
{
    let v = Held::Missing;
    let args = each(seq![of]);
    lemma_calls("format_time"@, args);
    call_names!();
    lemma_option(call_of, "format_time"@, args, "format"@, formal::Json::Str(format), dressed);
    lemma_option(dressed, "format_time"@, args, "zone"@, zj, r.formal());
    assert(get(r.formal(), "format"@) == Some(formal::Json::Str(format)));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "format_time"@, args, x);
        reveal(form::function_form);
        reveal(form::format_time_form);
        let zone = form::name_option(zj)->0;
        let f = means::Function::FormatTime { format, zone };
        assert(x->Call_0 == f);
        let values = seq![Held::Missing];
        lemma_arguments_give(w, seq![of], x->Call_1, sc, values);
        assert forall|here: Scope| #[trigger] alike(here, sc) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Fate::<Held>::Ok(v) by {
            reveal(call);
            reveal(opentide_semantics::function::function);
            let own = values.map_values(|v: Held| one(v));
            assert(own =~= values);
            assert(own[0] == values[0]);
        }
        lemma_call_gives(w, f, x->Call_1, sc, values, v);
    }
}

/// `parse_time` of a text that writes a time.
pub(super) proof fn lemma_parse_worth(
    me: Lowering,
    on: On,
    w: World,
    sc: Scope,
    of: Term,
    call_of: formal::Json,
    dressed: formal::Json,
    zj: formal::Json,
    r: Term,
    text: Text,
    at: int,
)
    requires
        me.timely(on, w),
        me.writes_zone(zj),
        call_of == call_json("parse_time"@, each(seq![of])),
        put_in(call_of, "format"@, formal::Json::Str("%Y-%m-%d"@), dressed),
        put_in(dressed, "zone"@, zj, r.formal()),
        worth(w, of, sc, Held::Str(text)),
        parse_time("%Y-%m-%d"@, zone_of(on), text) == Some(at),
        fits(at),
    ensures
        worth(w, r, sc, Held::Time(at)),
{
    let v = Held::Time(at);
    let format = "%Y-%m-%d"@;
    let args = each(seq![of]);
    lemma_calls("parse_time"@, args);
    call_names!();
    lemma_option(call_of, "parse_time"@, args, "format"@, formal::Json::Str(format), dressed);
    lemma_option(dressed, "parse_time"@, args, "zone"@, zj, r.formal());
    assert(get(r.formal(), "format"@) == Some(formal::Json::Str(format)));
    assert(get(r.formal(), "on_fail"@) is None);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "parse_time"@, args, x);
        reveal(form::function_form);
        reveal(form::parse_time_form);
        let zone = form::name_option(zj)->0;
        let f = means::Function::ParseTime {
            format,
            zone,
            on_fail: means::Choice::Set(OnFail::Missing),
        };
        assert(x->Call_0 == f);
        lemma_zone(me, on, w, zj, zone);
        let values = seq![Held::Str(text)];
        lemma_arguments_give(w, seq![of], x->Call_1, sc, values);
        assert forall|here: Scope| #[trigger] alike(here, sc) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Fate::<Held>::Ok(v) by {
            reveal(call);
            reveal(opentide_semantics::function::function);
            let own = values.map_values(|v: Held| one(v));
            assert(own =~= values);
            assert(own[0] == values[0]);
        }
        lemma_call_gives(w, f, x->Call_1, sc, values, v);
    }
}

/// The same of nothing, which writes no time.
pub(super) proof fn lemma_parse_none(
    me: Lowering,
    on: On,
    w: World,
    sc: Scope,
    of: Term,
    call_of: formal::Json,
    dressed: formal::Json,
    zj: formal::Json,
    r: Term,
)
    requires
        me.timely(on, w),
        me.writes_zone(zj),
        call_of == call_json("parse_time"@, each(seq![of])),
        put_in(call_of, "format"@, formal::Json::Str("%Y-%m-%d"@), dressed),
        put_in(dressed, "zone"@, zj, r.formal()),
        worth(w, of, sc, Held::Missing),
    ensures
        worth(w, r, sc, Held::Missing),
{
    let v = Held::Missing;
    let format = "%Y-%m-%d"@;
    let args = each(seq![of]);
    lemma_calls("parse_time"@, args);
    call_names!();
    lemma_option(call_of, "parse_time"@, args, "format"@, formal::Json::Str(format), dressed);
    lemma_option(dressed, "parse_time"@, args, "zone"@, zj, r.formal());
    assert(get(r.formal(), "format"@) == Some(formal::Json::Str(format)));
    assert(get(r.formal(), "on_fail"@) is None);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "parse_time"@, args, x);
        reveal(form::function_form);
        reveal(form::parse_time_form);
        let zone = form::name_option(zj)->0;
        let f = means::Function::ParseTime {
            format,
            zone,
            on_fail: means::Choice::Set(OnFail::Missing),
        };
        assert(x->Call_0 == f);
        lemma_zone(me, on, w, zj, zone);
        let values = seq![Held::Missing];
        lemma_arguments_give(w, seq![of], x->Call_1, sc, values);
        assert forall|here: Scope| #[trigger] alike(here, sc) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Fate::<Held>::Ok(v) by {
            reveal(call);
            reveal(opentide_semantics::function::function);
            let own = values.map_values(|v: Held| one(v));
            assert(own =~= values);
            assert(own[0] == values[0]);
        }
        lemma_call_gives(w, f, x->Call_1, sc, values, v);
    }
}

// ---- A word of the window
/// White space behind a text is left out once, and none is left out where the text is as long.
pub(super) proof fn lemma_cut_once(s: Text)
    ensures
        terms::without_white_behind(terms::without_white_behind(s)) == terms::without_white_behind(
            s,
        ),
        terms::without_white_behind(s).len() < s.len() || terms::without_white_behind(s) == s,
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s.last()) {
        lemma_cut_once(s.drop_last());
    }
}

/// A value with white space behind it that ends in no offset: Splunk refuses it
/// (`earliest="1 "`), so it is written for no instant.
pub(super) open spec fn white_refused(raw: Text) -> bool {
    let s = terms::without_white_behind(raw);
    s != raw && !terms::ends_in_offset(s)
}

/// Whether a text is digits alone.
pub(super) open spec fn digits_alone(s: Text) -> bool {
    s.len() > 0 && leading(s) == s.len()
}

/// Whether a value is digits alone that write a second after the last one of Splunk's times.
pub(super) open spec fn past_digits(value: Text) -> bool {
    let s = terms::without_white_behind(value);
    digits_alone(s) && digits_value(s) > 2147483647
}

/// A text is digits alone where it has a first character and each is a digit.
pub(super) proof fn lemma_whole_digits(s: Text)
    ensures
        digits_alone(s) <==> (s.len() > 0 && forall|i: int|
            0 <= i < s.len() ==> is_ascii_digit(#[trigger] s[i])),
{
    lemma_leading(s);
    if s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> is_ascii_digit(#[trigger] s[i]) {
        lemma_leading_is(s, s.len() as int);
    }
}

/// White space behind a value that ends in an offset changes nothing: what the meaning of the
/// value is, is that of the value without it.
pub(super) proof fn lemma_cut_moment(on: On, raw: Text)
    ensures
        white_refused(raw) ==> terms::written_at(on, raw) is None,
        !white_refused(raw) ==> terms::written_at(on, raw) == terms::written_at(
            on,
            terms::without_white_behind(raw),
        ),
        !white_refused(raw) ==> reachable(on, raw) == reachable(
            on,
            terms::without_white_behind(raw),
        ),
        past_digits(raw) == past_digits(terms::without_white_behind(raw)),
{
    lemma_cut_once(raw);
}

/// A run starts at a time that Splunk has: from 2^30 seconds after the epoch, in January 2004,
/// to its last one, in January 2038.
pub(super) open spec fn run_held(on: On) -> bool {
    1073741824 * nanos() <= on.now <= 2147483647 * nanos()
}

/// What the value of a word of the window is assumed to stay within, by what it is. An offset
/// does not come to the epoch itself, which is Splunk's to say.
pub(super) open spec fn reachable(on: On, value: Text) -> bool {
    let s = terms::without_white_behind(value);
    &&& run_held(on)
    &&& terms::written_at(on, value) == Some(0int) ==> digits_alone(s)
    &&& if s == "now"@ || s == "now()"@ || digits_alone(s) {
        true
    } else if terms::seconds_off(s) is Some {
        digits_value(s.skip(1)) <= i64::MAX
    } else {
        held(on, s, on.now)
    }
}

/// What the theorem of [`Lowering::moment`](super::Lowering) asks: the time of a search
/// whose run starts at a whole second, and what it assumes of the value.
pub(super) open spec fn asked_time(of: Lowering, on: On, w: World, sc: Scope, value: Text) -> bool {
    &&& of.timely(on, w)
    &&& terms::whole_run(on)
    &&& reachable(on, value)
}

/// The shapes of a value that the code gives a time for are ones the meaning reads.
pub(super) proof fn lemma_read_value(s: Text)
    requires
        terms::without_white_behind(s) == s,
        ({
            ||| s == "now"@ || s == "now()"@
            ||| digits_alone(s)
            ||| s.len() > 1 && (s[0] == '+' || s[0] == '-') && digits_alone(s.skip(1)) && parses(
                s.push('s'),
            )
            ||| s.len() > 0 && is_mark(s[0]) && parses(s)
        }),
    ensures
        forall|on: On| #[trigger] terms::written_at(on, s) is Some,
{
    assert forall|on: On| #[trigger] terms::written_at(on, s) is Some by {
        if digits_alone(s) {
        } else if s.len() > 1 && (s[0] == '+' || s[0] == '-') && digits_alone(s.skip(1)) {
            lemma_with_unit(s);
            lemma_leading(s.skip(1));
            let many = s.len() - 1;
            reveal_strlit("now");
            reveal_strlit("now()");
            assert(s != "now"@ && s != "now()"@);
            if parses(s) {
                let body = s.skip(1);
                assert(body.skip(many) =~= Seq::empty());
                assert(body.skip(many).take(0) =~= Seq::empty());
                assert(terms::run(body.skip(many)) == 0);
                lemma_no_unit();
                assert(false);
            }
            let text = s.push('s');
            let body = text.skip(1);
            assert(parses(text));
            assert(text.len() > 0 && (text[0] == '+' || text[0] == '-'));
            assert(leading(body) as int == many);
            assert(digits_value(body.take(many)) == digits_value(s.skip(1)));
            assert(read_amount(
                terms::Unit::Fixed(nanos()),
                digits_value(s.skip(1)) as int,
            ) is Some);
            assert(terms::wrapped(digits_value(s.skip(1))) is Some);
            assert(terms::seconds_off(s) is Some);
        } else if s.len() > 0 && is_mark(s[0]) && parses(s) {
            lemma_parses(on, s, terms::to_second(on.now));
        }
    }
}

/// Behind a sign, the rest is digits alone where each character after it is a digit.
pub(super) proof fn lemma_signed_digits(s: Text)
    requires
        s.len() > 1,
    ensures
        digits_alone(s.skip(1)) <==> forall|i: int|
            1 <= i < s.len() ==> is_ascii_digit(#[trigger] s[i]),
{
    let tail = s.skip(1);
    lemma_whole_digits(tail);
    if digits_alone(tail) {
        assert forall|i: int| 1 <= i < s.len() implies is_ascii_digit(#[trigger] s[i]) by {
            assert(tail[i - 1] == s[i]);
        }
    }
}

/// A sign and digits with an `s` behind them: its parts, as a modifier has them.
proof fn lemma_with_unit(value: Text)
    requires
        value.len() > 1,
        value[0] == '+' || value[0] == '-',
        digits_alone(value.skip(1)),
    ensures
        ({
            let body = value.push('s').skip(1);
            let many = value.len() - 1;
            &&& value.push('s')[0] == value[0]
            &&& leading(body) == many
            &&& body.take(many) == value.skip(1)
            &&& terms::run(body.skip(many)) == 1
            &&& terms::unit(body.skip(many).take(1)) == Some(terms::Unit::Fixed(nanos()))
            &&& body.skip(many + 1) == Seq::<char>::empty()
        }),
{
    reveal_strlit("s");
    let many = value.len() - 1;
    let tail = value.skip(1);
    lemma_leading(tail);
    let body = value.push('s').skip(1);
    assert(body =~= tail.push('s'));
    assert forall|i: int| 0 <= i < many implies is_ascii_digit(#[trigger] body[i]) by {
        assert(body[i] == tail[i]);
    }
    assert(!is_ascii_digit(body[many]));
    lemma_leading_is(body, many);
    assert(body.take(many) =~= tail);
    let left = body.skip(many);
    assert(left =~= seq!['s']);
    assert(left.skip(1) =~= Seq::empty());
    assert(terms::run(left) == 1) by {
        assert(terms::run(left.skip(1)) == 0);
    }
    assert(left.take(1) =~= "s"@);
    assert(body.skip(many + 1) =~= Seq::empty());
    assert(fold(Case::Ascii, "s"@) =~= "s"@);
}

/// The run's time.
pub(super) proof fn lemma_now_worth(w: World, now: Term, sc: Scope)
    requires
        forall|x: means::Term| #[trigger] says_term(now.formal(), x) ==> x == means::Term::Now,
    ensures
        worth(w, now, sc, Held::Time(w.run.now)),
{
    assert forall|x: means::Term| #[trigger] says_term(now.formal(), x) implies gives(
        w,
        x,
        sc,
        Held::Time(w.run.now),
    ) by {
        reveal(gives);
        reveal(opentide_semantics::meaning::term);
    }
}

/// Neither `now` nor `now()` is a number.
pub(super) proof fn lemma_digits_word(s: Text)
    requires
        s.len() > 0,
        forall|i: int| 0 <= i < s.len() ==> is_ascii_digit(#[trigger] s[i]),
    ensures
        leading(s) == s.len(),
        s != "now"@,
        s != "now()"@,
{
    reveal_strlit("now");
    reveal_strlit("now()");
    lemma_leading_is(s, s.len() as int);
    assert(is_ascii_digit(s[0]));
}

/// A sign and digits alone are so many seconds, which is what they are with an `s`.
pub(super) proof fn lemma_seconds_same(on: On, value: Text)
    requires
        terms::whole_run(on),
        reachable(on, value),
        terms::without_white_behind(value) == value,
        value.len() > 1,
        value[0] == '+' || value[0] == '-',
        digits_alone(value.skip(1)),
    ensures
        held(on, value.push('s'), on.now),
        terms::relative(on, value.push('s'), on.now) == terms::written_at(on, value),
{
    reveal_strlit("now");
    reveal_strlit("now()");
    terms::lemma_whole_run(on);
    lemma_with_unit(value);
    lemma_leading(value);
    let many = value.len() - 1;
    let tail = value.skip(1);
    let text = value.push('s');
    assert(value[0] != 'n');
    assert(leading(value) == 0);
    let unit = terms::Unit::Fixed(nanos());
    if terms::seconds_off(value) is None {
        // The tail is digits up to its end, so no unit is there to be read.
        assert(tail.skip(many) =~= Seq::empty());
        assert(tail.skip(many).take(0) =~= Seq::empty());
        assert(tail.take(many) =~= tail);
        lemma_no_unit();
        assert(terms::relative(on, value, on.now) is None);
        assert(terms::wrapped(digits_value(tail)) is None);
        assert(terms::relative(on, text, on.now) is None);
        assert(held(on, text, on.now));
    } else {
        lemma_sign(value[0] == '-', terms::wrapped(digits_value(tail))->0);
        let seconds = terms::seconds_off(value)->0;
        let next = on.now + seconds * nanos();
        assert(terms::moved(on, on.now, unit, seconds) == Some(next));
        assert(terms::relative(on, Seq::empty(), next) == Some(next));
        assert(terms::relative(on, text, on.now) == Some(next));
        assert(held(on, Seq::empty(), next));
        assert(offset_held(on, on.now, unit, seconds));
        assert(held(on, text, on.now));
    }
}

/// The same, as the theorem of [`Lowering::relative`](super::Lowering) asks it.
pub(super) proof fn lemma_seconds_off(
    of: Lowering,
    on: On,
    w: World,
    sc: Scope,
    from: Term,
    value: Text,
)
    requires
        asked_time(of, on, w, sc, value),
        terms::without_white_behind(value) == value,
        terms::written_at(on, value) is Some,
        value.len() > 1,
        value[0] == '+' || value[0] == '-',
        digits_alone(value.skip(1)),
        worth(w, from, sc, Held::Time(w.run.now)),
    ensures
        asked(of, on, w, sc, from, value.push('s'), on.now),
        terms::relative(on, value.push('s'), on.now) == terms::written_at(on, value),
{
    lemma_seconds_same(on, value);
}

/// No unit has no name.
pub(super) proof fn lemma_no_unit()
    ensures
        terms::unit(Seq::empty()) is None,
{
    let none = Seq::<char>::empty();
    assert(fold(Case::Ascii, none) =~= none);
    letters![
        "s" "sec" "secs" "second" "seconds" "m" "min" "mins" "minute" "minutes" "h" "hr" "hrs"
        "hour" "hours" "d" "day" "days" "w" "week" "weeks" "mon" "month" "months" "y" "yr"
        "yrs" "year" "years"];
}

/// Another value that the meaning reads is offsets and a snap from now.
pub(super) proof fn lemma_from_now(
    of: Lowering,
    on: On,
    w: World,
    sc: Scope,
    from: Term,
    value: Text,
)
    requires
        asked_time(of, on, w, sc, value),
        terms::without_white_behind(value) == value,
        terms::written_at(on, value) is Some,
        value != "now"@,
        value != "now()"@,
        !(value.len() > 1 && (value[0] == '+' || value[0] == '-') && digits_alone(value.skip(1))),
        !digits_alone(value),
        worth(w, from, sc, Held::Time(w.run.now)),
    ensures
        asked(of, on, w, sc, from, value, on.now),
        terms::relative(on, value, on.now) == terms::written_at(on, value),
{
    terms::lemma_whole_run(on);
}

/// A term at its place in the query is worth what it was.
pub(super) proof fn lemma_dressed_worth(w: World, r: Term, of: Term, sc: Scope, v: Held)
    requires
        dressed(r.formal(), of.formal()),
        worth(w, of, sc, v),
    ensures
        worth(w, r, sc, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        v,
    ) by {
        lemma_dressed_term(r.formal(), of.formal(), x);
    }
}

// ---- The box of a value that is not read
/// Whether an argument is a text the query writes.
pub(super) open spec fn is_text(of: Argument, value: Text) -> bool {
    of matches Argument::Of(a) && plainly(a.formal()) && forall|x: means::Term| #[trigger]
        says_term(a.formal(), x) ==> x == means::Term::Const(Held::Str(value))
}

/// Whether a term is a text the query writes.
pub(super) open spec fn is_text_term(a: Term, value: Text) -> bool {
    plainly(a.formal()) && forall|x: means::Term| #[trigger]
        says_term(a.formal(), x) ==> x == means::Term::Const(Held::Str(value))
}

/// Whether an argument, named or not, is a text the query writes.
pub(super) open spec fn is_valued(of: Argument, value: Text) -> bool {
    match of {
        Argument::Of(a) => is_text_term(a, value),
        Argument::Named(_, a) => is_text_term(a, value),
        _ => false,
    }
}

/// Whether an argument is the start of the run.
pub(super) open spec fn is_start(of: Argument) -> bool {
    of matches Argument::Of(a) && plainly(a.formal()) && forall|x: means::Term| #[trigger]
        says_term(a.formal(), x) ==> x == means::Term::Now
}

/// What Splunk makes of a value of a word of the window, for a run that starts then.
pub(super) open spec fn asked_word(w: World, word: Text, value: Text) -> Held {
    answer(w.env, word, seq![Held::Str(value), Held::Time(w.run.now)])
}

/// The word that Splunk is asked a value by: that of the time of indexing without its sign.
pub(super) open spec fn asked_name(word: Text) -> Text {
    if terms::index_start(word) {
        "_index_earliest"@
    } else if terms::index_end(word) {
        "_index_latest"@
    } else {
        word
    }
}

/// What the lowering reads of a value, also of one that Splunk refuses: the time it is written
/// for, and for every other value, and for digits past Splunk's last second, what Splunk says.
pub(super) open spec fn end_read(on: On, name: Text, value: Text) -> Held {
    match terms::written_at(on, value) {
        Some(at) if !past_digits(value) => Held::Time(at),
        _ => answer(on.env, name, seq![Held::Str(value), Held::Time(on.now)]),
    }
}

/// Of a value that Splunk does not refuse, that is the end it sets.
pub(super) proof fn lemma_end_read(on: On, name: Text, value: Text)
    requires
        reachable(on, value),
        !terms::refused(on, value),
    ensures
        end_read(on, name, value) == terms::end_of(on, name, value),
{
    reveal_strlit("now");
    reveal_strlit("now()");
    let s = terms::without_white_behind(value);
    if past_digits(value) {
        lemma_whole_digits(s);
        assert(is_ascii_digit(s[0]));
        assert(s != "now"@ && s != "now()"@);
    }
}

/// What a box of the window is given: the values as texts, and the start of the run.
pub(super) open spec fn held_args(values: Seq<Text>, now: int) -> Seq<Held> {
    values.map_values(|t: Text| Held::Str(t)).push(Held::Time(now))
}

/// The box of some values and the start of the run has Splunk's answer for them.
pub(super) proof fn lemma_asked_args(w: World, r: Term, of: Boxed, sc: Scope, values: Seq<Text>)
    requires
        admits(w.module, w.env),
        of.args@.len() == values.len() + 1,
        forall|i: int| 0 <= i < values.len() ==> is_valued(of.args@[i], #[trigger] values[i]),
        is_start(of.args@[values.len() as int]),
        of.reads == Some(Depends::Args),
        of.same_answer == Some(Repeats::Always),
        of.on_failure == Some(OnFailure::Missing),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
    ensures
        worth(w, r, sc, answer(w.env, of.name@, held_args(values, w.run.now))),
{
    let args = held_args(values, w.run.now);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        answer(w.env, of.name@, args),
    ) by {
        let call = x->Opaque_0;
        assert(call.args.len() == of.args@.len());
        assert(args.len() == values.len() + 1);
        assert forall|i: int| 0 <= i < args.len() implies argument_gives(
            w,
            #[trigger] call.args[i],
            sc,
            args[i],
        ) by {
            assert(argument_says(of.args@[i], call.args[i]));
            if i < values.len() {
                assert(args[i] == Held::Str(values[i]));
                lemma_valued_gives(w, of.args@[i], call.args[i], sc, values[i]);
            } else {
                assert(args[i] == Held::Time(w.run.now));
                assert(of.args@[i] == of.args@[values.len() as int]);
                assert(is_start(of.args@[i]));
                lemma_start_gives(w, of.args@[i], call.args[i], sc);
            }
        }
        lemma_box_gives(w, call, sc, args);
    }
}

/// An argument that is a text the query writes has that text.
proof fn lemma_valued_gives(w: World, a: Argument, x: means::Argument, sc: Scope, v: Text)
    requires
        is_valued(a, v),
        argument_says(a, x),
    ensures
        argument_gives(w, x, sc, Held::Str(v)),
{
    match a {
        Argument::Of(t) => {
            assert(x is Term);
            if let means::Argument::Term(_, y) = x {
                assert(says_term(t.formal(), y));
                assert(is_text_term(t, v));
                assert(y == means::Term::Const(Held::Str(v)));
                lemma_plain_gives(w, y, sc, Held::Str(v));
            }
        },
        Argument::Named(_, t) => {
            if let means::Argument::Term(_, y) = x {
                assert(says_term(t.formal(), y));
                assert(is_text_term(t, v));
                assert(y == means::Term::Const(Held::Str(v)));
                lemma_plain_gives(w, y, sc, Held::Str(v));
            }
        },
        _ => {},
    }
}

/// An argument that is the start of the run has that time.
proof fn lemma_start_gives(w: World, a: Argument, x: means::Argument, sc: Scope)
    requires
        is_start(a),
        argument_says(a, x),
    ensures
        argument_gives(w, x, sc, Held::Time(w.run.now)),
{
    if let Argument::Of(t) = a {
        assert(x is Term);
        if let means::Argument::Term(_, y) = x {
            assert(says_term(t.formal(), y));
            assert(y == means::Term::Now);
            reveal(gives);
            reveal(opentide_semantics::meaning::term);
        }
    }
}

/// The box of a value and the start of the run has Splunk's answer for them.
pub(super) proof fn lemma_asked_word(
    w: World,
    r: Term,
    of: Boxed,
    sc: Scope,
    word: Text,
    value: Text,
)
    requires
        admits(w.module, w.env),
        of.name@ == word,
        of.args@.len() == 2,
        is_text(of.args@[0], value),
        is_start(of.args@[1]),
        of.reads == Some(Depends::Args),
        of.same_answer == Some(Repeats::Always),
        of.on_failure == Some(OnFailure::Missing),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
    ensures
        worth(w, r, sc, asked_word(w, word, value)),
{
    let args = seq![Held::Str(value), Held::Time(w.run.now)];
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        sc,
        asked_word(w, word, value),
    ) by {
        let call = x->Opaque_0;
        assert(argument_says(of.args@[0], call.args[0]));
        assert(argument_says(of.args@[1], call.args[1]));
        assert(argument_gives(w, call.args[0], sc, args[0])) by {
            lemma_plain_gives(w, means::Term::Const(args[0]), sc, args[0]);
        }
        assert(argument_gives(w, call.args[1], sc, args[1])) by {
            reveal(gives);
            reveal(opentide_semantics::meaning::term);
        }
        lemma_box_gives(w, call, sc, args);
    }
}

} // verus!
