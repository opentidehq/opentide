//! The functions whose lowering depends on their arguments: which one a name
//! is, and what each makes of arguments that are terms with types already. Those
//! of texts and JSON are in `texts`.
//!
//! The rules of the units of time were asked of Kusto on 2026-12-24
//! (`tests/cases/kql.json`).
//!
//! Verus: pending #5243

#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
use opentide_mir::Kind as Is;
use opentide_mir::duration as nanoseconds_of;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, both, each as each_of, taken as taken_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, date_diff, date_part as part_of_date, function, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, fraction, number as number_of, operand, whole,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{civil, day_number, fits, fold, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, DateCount, DatePart, DateUnit, Word};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_denominator, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
    lemma_mod_breakdown,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::chosen_values::{
    cases_worth, chosen_type, denied_may, empty_may, first_of, is_texts, lemma_not_may_be,
    null_may, said_args, said_at, said_cases, texts_unsettled,
};
use super::compared::settled;
use super::convert::{converted, is_plain_value, lowercased, numbered, text_of, whole_of};
#[cfg(verus_keep_ghost)]
use super::frame::is_converted;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{
    any_type, binned_from, binned_type, conversion_target, empty_row, first_present, is_parse_json,
    null_row, of_weeks, taken,
};
#[cfg(verus_keep_ghost)]
use super::meaning::times::{
    apart, boundaries, date_of, day, difference, moved, of_time, part as part_of_time, part_of,
    period_months, period_of, period_size, starts_a_bin,
};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    anything, asks, bind, by_row, converted as value_converted, of_all, year_one,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, loose, number_type, type_named, whole_type};
#[cfg(verus_keep_ghost)]
use super::own::constant_in;
#[cfg(verus_keep_ghost)]
use super::rows::{all_given, lemma_call_is_no_constant, no_constant};
use super::rows::{computed, given, made, test_by};
use super::scalar::Expressed;
#[cfg(verus_keep_ghost)]
use super::texts::mapped_text;
use super::texts::or_empty;
#[cfg(verus_keep_ghost)]
use super::texts::reads::{
    constant_int, constant_text, date_diff_of, date_part_of, each_reveal, lemma_comes_through,
    lemma_made_add, lemma_made_date_diff, lemma_made_date_part, lemma_made_multiply,
    lemma_of_nothing, lemma_of_values, lemma_single, lemma_two,
};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_called, lemma_calls, lemma_option, made_call};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_calendar;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Duration, Json, Predicate, Term, Why, under,
};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each as each_written, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
use crate::profile::{Given, Profile};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, may_be};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_each;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_choose_worth_any, lemma_constant_worth_any, lemma_plain_worth_any, lemma_wider_worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, called, chosen as chosen_of, drawn, in_order, just, nothing_own, of_each, told_truth,
    worth_any,
};

/// A function with a lowering of its own.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(super) enum Known {
    /// `tostring`, `tolong` and their like: the type it converts to.
    To(Type),
    /// `todecimal`.
    ToDecimal,
    /// `parse_json`.
    ParseJson,
    /// `isempty`, or negated `isnotempty`.
    IsEmpty(bool),
    /// `isnull`, or negated `isnotnull`.
    IsNull(bool),
    Now,
    Ago,
    IngestionTime,
    Case,
    Iff,
    Coalesce,
    Strcat,
    StrcatDelim,
    Round,
    Bin,
    ColumnIfExists,
    Not,
    RowNumber,
    Prev,
    Next,
    RowCumsum,
    Substring,
    ArraySlice,
    Split,
    ReplaceString,
    /// `replace_regex`: the text first.
    ReplaceRegex,
    /// `replace`: the text last.
    Replace,
    /// `trim` and its like: whether at the start, and whether at the end.
    Trim(bool, bool),
    Extract,
    ExtractAll,
    ExtractJson,
    FormatDatetime,
    DatetimeAdd,
    DatetimeDiff,
    DatetimePart,
    BagPack,
    PackArray,
    Range,
}

verus! {

/// Whether a name is one of this function's.
pub(super) open spec fn is_named(of: Known, name: Text) -> bool {
    match of {
        Known::To(to) => match to {
            Type::Str => name == "tostring"@,
            Type::Int => name == "toint"@,
            Type::Long => name == "tolong"@,
            Type::Real => name == "toreal"@ || name == "todouble"@,
            Type::Guid => name == "toguid"@,
            Type::Bool => name == "tobool"@ || name == "toboolean"@,
            Type::Time => name == "todatetime"@,
            Type::Span => name == "totimespan"@,
            _ => false,
        },
        Known::ToDecimal => name == "todecimal"@,
        Known::ParseJson => is_parse_json(name),
        Known::IsEmpty(false) => name == "isempty"@,
        Known::IsEmpty(true) => name == "isnotempty"@ || name == "notempty"@,
        Known::IsNull(false) => name == "isnull"@,
        Known::IsNull(true) => name == "isnotnull"@ || name == "notnull"@,
        Known::Not => name == "not"@,
        Known::Now => name == "now"@,
        Known::Ago => name == "ago"@,
        Known::IngestionTime => name == "ingestion_time"@,
        Known::Bin => name == "bin"@ || name == "floor"@,
        Known::FormatDatetime => name == "format_datetime"@,
        Known::DatetimeAdd => name == "datetime_add"@,
        Known::DatetimeDiff => name == "datetime_diff"@,
        Known::DatetimePart => name == "datetime_part"@ || name == "datepart"@,
        Known::Case => name == "case"@,
        Known::Iff => name == "iff"@ || name == "iif"@,
        Known::Coalesce => name == "coalesce"@,
        Known::ColumnIfExists => name == "column_ifexists"@ || name == "columnifexists"@,
        Known::Round => name == "round"@,
        Known::RowNumber => name == "row_number"@,
        Known::Prev => name == "prev"@,
        Known::Next => name == "next"@,
        Known::RowCumsum => name == "row_cumsum"@,
        Known::Strcat => name == "strcat"@,
        Known::StrcatDelim => name == "strcat_delim"@,
        Known::Substring => name == "substring"@,
        Known::Split => name == "split"@,
        Known::ReplaceString => name == "replace_string"@,
        Known::ReplaceRegex => name == "replace_regex"@,
        Known::Replace => name == "replace"@,
        Known::Trim(true, true) => name == "trim"@,
        Known::Trim(true, false) => name == "trim_start"@,
        Known::Trim(false, true) => name == "trim_end"@,
        Known::Trim(false, false) => false,
        Known::Extract => name == "extract"@,
        Known::ExtractAll => name == "extract_all"@ || name == "extractall"@,
        Known::ArraySlice => name == "array_slice"@,
        Known::ExtractJson => name == "extract_json"@ || name == "extractjson"@,
        Known::BagPack => name == "bag_pack"@ || name == "pack"@ || name == "pack_dictionary"@,
        Known::PackArray => name == "pack_array"@,
        Known::Range => name == "range"@,
    }
}

/// Which of the tables a function is in.
pub(super) open spec fn table_of(of: Known) -> nat {
    match of {
        Known::To(_) | Known::ToDecimal | Known::ParseJson => 0,
        Known::IsEmpty(_) | Known::IsNull(_) | Known::Not => 1,
        Known::Now
        | Known::Ago
        | Known::IngestionTime
        | Known::Bin
        | Known::FormatDatetime
        | Known::DatetimeAdd
        | Known::DatetimeDiff
        | Known::DatetimePart => 2,
        Known::Case | Known::Iff | Known::Coalesce | Known::ColumnIfExists | Known::Round => 3,
        Known::RowNumber | Known::Prev | Known::Next | Known::RowCumsum => 4,
        Known::Strcat
        | Known::StrcatDelim
        | Known::Substring
        | Known::Split
        | Known::ReplaceString
        | Known::ReplaceRegex
        | Known::Replace
        | Known::Trim(..)
        | Known::Extract
        | Known::ExtractAll => 5,
        Known::ArraySlice
        | Known::ExtractJson
        | Known::BagPack
        | Known::PackArray
        | Known::Range => 6,
    }
}

/// What a table says of a name: the function that has it, or that none of the
/// table has.
pub(super) open spec fn looked_up(of: Option<Known>, table: nat, name: Text) -> bool {
    match of {
        Some(known) => is_named(known, name) && table_of(known) == table,
        None => forall|known: Known| table_of(known) == table ==> !#[trigger] is_named(known, name),
    }
}

/// A text with the letters of ASCII in lower case.
pub(super) open spec fn lowered(of: Text) -> Text {
    fold(Case::Ascii, of)
}

/// The units that `datetime_diff` counts in here.
pub(super) open spec fn counted_in(unit: Text) -> bool {
    unit == "year"@ || unit == "month"@ || unit == "week"@ || unit == "day"@ || unit == "hour"@
        || unit == "minute"@ || unit == "second"@
}

/// The part of a date that a module has for one of Kusto's, with Kusto's name.
pub(super) open spec fn part_word(part: Text) -> Option<(Text, Text)> {
    if part == "year"@ {
        Some(("year"@, "year"@))
    } else if part == "month"@ {
        Some(("month"@, "month"@))
    } else if part == "day"@ {
        Some(("day"@, "day"@))
    } else if part == "hour"@ {
        Some(("hour"@, "hour"@))
    } else if part == "minute"@ {
        Some(("minute"@, "minute"@))
    } else if part == "second"@ {
        Some(("second"@, "second"@))
    } else if part == "dayofyear"@ {
        Some(("yearday"@, "dayofyear"@))
    } else {
        None
    }
}

/// Whether the bits of a double are one below zero: its sign is set and it is
/// neither zero nor no number.
pub(super) open spec fn real_below_zero(bits: u64) -> bool {
    bits >= 0x8000_0000_0000_0000u64 && (bits & 0x7fff_ffff_ffff_ffffu64) != 0 && (bits
        & 0x7fff_ffff_ffff_ffffu64) <= 0x7ff0_0000_0000_0000u64
}

/// Whether so many of a unit are a length that 64 bits of nanoseconds hold.
pub(super) open spec fn fits_length(unit: Text, many: int) -> bool {
    period_size(lowered(unit)) matches Some(size) ==> fits(many * size)
}

/// What `datetime_add` makes of a number and a time.
pub(super) open spec fn added(by: Comes, time: Comes, period: Text) -> Comes {
    bind(
        by,
        |k: Value|
            match whole(k) {
                Some(k) => of_time(time, |at: int| moved(period, k, at)),
                None => anything(),
            },
    )
}

/// A name of a unit is written in lower case.
pub(super) proof fn lemma_lowered(of: Text)
    ensures
        counted_in(of) || period_size(of) is Some || period_months(of) is Some || part_word(
            of,
        ) is Some ==> lowered(of) == of,
{
    reveal_strlit("nanosecond");
    reveal_strlit("microsecond");
    reveal_strlit("millisecond");
    reveal_strlit("second");
    reveal_strlit("minute");
    reveal_strlit("hour");
    reveal_strlit("day");
    reveal_strlit("week");
    reveal_strlit("month");
    reveal_strlit("quarter");
    reveal_strlit("year");
    reveal_strlit("dayofyear");
    assert(fold(Case::Ascii, "nanosecond"@) =~= "nanosecond"@);
    assert(fold(Case::Ascii, "microsecond"@) =~= "microsecond"@);
    assert(fold(Case::Ascii, "millisecond"@) =~= "millisecond"@);
    assert(fold(Case::Ascii, "second"@) =~= "second"@);
    assert(fold(Case::Ascii, "minute"@) =~= "minute"@);
    assert(fold(Case::Ascii, "hour"@) =~= "hour"@);
    assert(fold(Case::Ascii, "day"@) =~= "day"@);
    assert(fold(Case::Ascii, "week"@) =~= "week"@);
    assert(fold(Case::Ascii, "month"@) =~= "month"@);
    assert(fold(Case::Ascii, "quarter"@) =~= "quarter"@);
    assert(fold(Case::Ascii, "year"@) =~= "year"@);
    assert(fold(Case::Ascii, "dayofyear"@) =~= "dayofyear"@);
}

/// `add` of a time and a length that the query says is the time moved.
proof fn lemma_moved_by(
    w: World,
    x: Term,
    of: Term,
    by: Term,
    at: Scope,
    time: Comes,
    period: Text,
    n: int,
    size: int,
)
    requires
        made_call(x, means::Function::Add, seq![of, by]),
        worth_any(w, of, at, time),
        worth_any(w, by, at, just(Value::Duration(n * size))),
        period_size(period) == Some(size) || period_size(period) is None && period_months(
            period,
        ) is None,
    ensures
        worth_any(w, x, at, of_time(time, |t: int| moved(period, n, t))),
{
    let f = means::Function::Add;
    let d = Value::Duration(n * size);
    let parts = seq![time, just(d)];
    let more = of_time(time, |t: int| moved(period, n, t));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]));
        lemma_two(fates);
        assert(time(fates[0]));
        if let Ok(v) = fates[0] {
            lemma_add_time(w.env, v, n, size, period);
        }
        assert(more(out));
    }
    let args = seq![of, by];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, f, args, at, parts, more);
}

/// One outcome of `add` of a time and such a product is one of `datetime_add`'s.
proof fn lemma_added_out(
    env: Env,
    time: Comes,
    by: Comes,
    period: Text,
    size: int,
    out: Fate<Value>,
)
    requires
        of_each(seq![time, times(size, by)], called(env, means::Function::Add, false))(out),
        forall|f: Fate<Value>| #[trigger]
            by(f) ==> (f matches Ok(k) && (whole(k) matches Some(n) ==> fits(n * size))),
        period_size(period) == Some(size) || period_size(period) is None && period_months(
            period,
        ) is None,
    ensures
        added(by, time, period)(out),
{
    let f = means::Function::Add;
    let parts = seq![time, times(size, by)];
    let more = added(by, time, period);
    let module = called(env, f, false);
    let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
        drawn(parts, fates) && out == match in_order(fates) {
            Ok(values) => module(values),
            Err(stop) => Err(stop),
        };
    assert(parts[0](fates[0]) && parts[1](fates[1]));
    lemma_two(fates);
    assert(time(fates[0]));
    let product_said = times(size, by);
    assert(product_said(fates[1]));
    let k = choose|k: Fate<Value>| #[trigger]
        by(k) && match k {
            Ok(k) => match whole(k) {
                Some(n) => fates[1] == Ok::<Value, Stop>(Value::Duration(n * size)),
                None => fates[1] is Ok,
            },
            Err(stop) => fates[1] == Err::<Value, Stop>(stop),
        };
    assert(by(k));
    let kv = k->Ok_0;
    if let Some(n) = whole(kv) {
        let make = |t: int| moved(period, n, t);
        let after = of_time(time, make);
        if let Ok(v) = fates[0] {
            lemma_add_time(env, v, n, size, period);
            assert(after(out));
        } else {
            assert(after(out));
        }
    }
    assert(by(k));
}

/// `add` of a time and a length times a number is what `datetime_add` makes.
proof fn lemma_added(
    w: World,
    x: Term,
    of: Term,
    product: Term,
    at: Scope,
    time: Comes,
    by: Comes,
    period: Text,
    size: int,
)
    requires
        made_call(x, means::Function::Add, seq![of, product]),
        worth_any(w, of, at, time),
        worth_any(w, product, at, times(size, by)),
        forall|f: Fate<Value>| #[trigger]
            by(f) ==> (f matches Ok(k) && (whole(k) matches Some(n) ==> fits(n * size))),
        period_size(period) == Some(size) || period_size(period) is None && period_months(
            period,
        ) is None,
    ensures
        worth_any(w, x, at, added(by, time, period)),
{
    let f = means::Function::Add;
    let parts = seq![time, times(size, by)];
    let more = added(by, time, period);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        lemma_added_out(w.env, time, by, period, size, out);
    }
    let args = seq![of, product];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, f, args, at, parts, more);
}

/// What `add` makes of a value and a length is what moving that time gives.
proof fn lemma_add_time(e: Env, v: Value, n: int, size: int, period: Text)
    requires
        period_size(period) == Some(size) || period_size(period) is None && period_months(
            period,
        ) is None,
    ensures
        ({
            let out = called(e, means::Function::Add, false)(seq![v, Value::Duration(n * size)]);
            out matches Ok(got) && match one(v) {
                Value::Time(t) => moved(period, n, t) matches Some(m) ==> got == m,
                Value::Missing => got == Value::Missing,
                _ => true,
            }
        }),
{
    let f = means::Function::Add;
    let d = Value::Duration(n * size);
    let values = seq![v, d];
    assert(one(d) == d);
    match one(v) {
        Value::Time(t) => {
            lemma_of_values(e, f, values, nothing_own());
            assert(values.map_values(|v: Value| one(v))[0] == one(v));
            assert(values.map_values(|v: Value| one(v))[1] == d);
            reveal(function);
        },
        Value::Missing => {
            assert(values[0] == v);
            lemma_of_nothing(e, f, values, nothing_own(), 0);
        },
        _ => {
            reveal(call);
            reveal(function);
        },
    }
}

/// What a length times a number may be: so many of the length, or nothing.
spec fn times(size: int, by: Comes) -> Comes {
    |f: Fate<Value>|
        exists|k: Fate<Value>| #[trigger]
            by(k) && match k {
                Ok(k) => match whole(k) {
                    Some(n) => f == Ok::<Value, Stop>(Value::Duration(n * size)),
                    None => f is Ok,
                },
                Err(stop) => f == Err::<Value, Stop>(stop),
            }
}

proof fn lemma_times(
    w: World,
    product: Term,
    size_of: Term,
    number: Term,
    at: Scope,
    by: Comes,
    size: int,
)
    requires
        made_call(product, means::Function::Multiply, seq![size_of, number]),
        worth_any(w, size_of, at, just(Value::Duration(size))),
        worth_any(w, number, at, by),
        forall|f: Fate<Value>| #[trigger]
            by(f) ==> (f matches Ok(k) && (whole(k) matches Some(n) ==> fits(n * size))),
    ensures
        worth_any(w, product, at, times(size, by)),
{
    let f = means::Function::Multiply;
    let d = Value::Duration(size);
    let parts = seq![just(d), by];
    let more = times(size, by);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]));
        lemma_two(fates);
        assert(by(fates[1]));
        let k = fates[1]->Ok_0;
        let values = seq![d, k];
        if let Some(n) = whole(k) {
            lemma_length_times(size, k, n);
            assert(number_of(k) is Some);
            lemma_of_values(w.env, f, values, nothing_own());
            assert(values.map_values(|v: Value| one(v))[0] == d);
            assert(values.map_values(|v: Value| one(v))[1] == one(k));
            reveal(function);
            assert(module(values) == Ok::<Value, Stop>(Value::Duration(n * size)));
        } else {
            assert(module(values) is Ok) by {
                lemma_multiplies(w.env, values);
            }
        }
        assert(by(fates[1]));
    }
    let args = seq![size_of, number];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, product, f, args, at, parts, more);
}

/// `multiply` stops nothing.
proof fn lemma_multiplies(e: Env, values: Seq<Value>)
    requires
        values.len() == 2,
    ensures
        call(e, means::Function::Multiply, values, false, nothing_own()) is Ok,
{
    reveal(call);
    reveal(function);
}

/// So many of a length is that length times the number.
proof fn lemma_length_times(size: int, k: Value, n: int)
    requires
        whole(k) == Some(n),
        fits(n * size),
    ensures
        !(one(k) is Missing) && !(one(k) is List),
        arithmetic(Operation::Multiply, Value::Duration(size), one(k)) == Value::Duration(n * size),
{
    let v = number_of(k)->0;
    assert(v is Int || v is Real) by {
        lemma_number(k);
    }
    let (m, e) = fraction(v);
    assert(e > 0 && m % e == 0 && m / e == n);
    assert(m == n * e) by (nonlinear_arith)
        requires
            e > 0,
            m % e == 0,
            m / e == n,
    ;
    assert(size * m == (n * size) * e) by (nonlinear_arith)
        requires
            m == n * e,
    ;
    lemma_fundamental_div_mod_converse(size * m, e, n * size, 0);
    assert(number_of(one(k)) == number_of(k));
    assert(operand(one(k)) == Some(v));
}

/// A value read as a number is an `int` or a `real`.
proof fn lemma_number(k: Value)
    ensures
        number_of(k) matches Some(v) ==> v is Int || v is Real,
{
}

/// Whether `bin` is said of a value of this type and a width that the query writes: a time
/// or a span by a span above 0, and a number by a whole number above 0.
pub(super) open spec fn has_bins(ty: Type, width: Type, c: Option<Value>) -> bool {
    match c {
        Some(Value::Duration(k)) => k > 0 && width == Type::Span && (ty == Type::Time || ty
            == Type::Span),
        Some(Value::Int(k)) => k > 0 && whole_type(width) && number_type(ty),
        _ => false,
    }
}

/// What KQL has of one.
pub(super) open spec fn bins_of(q: Asked, ty: Type, a: Comes, b: Comes, width: Value) -> Comes {
    if ty == Type::Time {
        binned_from(q, "bin::datetime"@, a, b, width)
    } else {
        by_row(q, "function"@, "bin::other"@, seq![a, b])
    }
}

/// Whether a term is this time, wherever it stands.
spec fn is_time(x: Term, t: int) -> bool {
    forall|w: World, at: Scope| #[trigger] worth_any(w, x, at, just(Value::Time(t)))
}

/// Whether a term is a time that starts a bin of this width.
spec fn is_a_start(x: Term, width: Value) -> bool {
    exists|at: int| starts_a_bin(at, width) && #[trigger] is_time(x, at)
}

/// How a width above 0 is written.
proof fn lemma_a_width(width: Term)
    requires
        constant_in(width) matches Some(c) && match c {
            Value::Duration(k) => k > 0,
            Value::Int(k) => k > 0,
            _ => false,
        },
    ensures
        match get(width.formal(), "const"@) {
            Some(formal::Json::Int(n)) => n > 0,
            Some(formal::Json::Str(_)) => true,
            _ => false,
        },
{
    reveal(form::constant);
}

/// The start of a bin that is so far before the epoch is one counted from the year 1.
proof fn lemma_a_start(k: int, past: int)
    requires
        k > 0,
        past == 62_135_596_800_000_000_000int % k,
    ensures
        starts_a_bin(-past, Value::Duration(k)),
{
    let all = 62_135_596_800_000_000_000int;
    assert(year_one() == -all);
    lemma_fundamental_div_mod(all, k);
    assert(all - past == (all / k) * k + 0) by (nonlinear_arith)
        requires
            all == k * (all / k) + all % k,
            past == all % k,
    ;
    lemma_fundamental_div_mod_converse(all - past, k, all / k, 0);
}

/// What the row of a time's bins makes is what KQL has.
proof fn lemma_binned_time(
    rows: RowsSay,
    v: (Term, Type),
    width: (Term, Type),
    start: Term,
    all: Seq<Given>,
    r: Term,
)
    requires
        v.1 == Type::Time,
        constant_in(width.0) matches Some(k) && is_a_start(start, k),
        all.len() == 3,
        all[0] == (Given { term: v.0, test: None }),
        all[1] == (Given { term: width.0, test: None }),
        all[2] == (Given { term: start, test: None }),
        forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, all, args)
                ==> worth_any(w, r, at, by_row(q, "function"@, "bin::datetime"@, args)),
    ensures
        forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
            #![trigger asks(q, w, at), worth_any(w, v.0, at, a), worth_any(w, width.0, at, b)]
            q.rows == rows && asks(q, w, at) && worth_any(w, v.0, at, a) && worth_any(
                w,
                width.0,
                at,
                b,
            ) ==> worth_any(w, r, at, bins_of(q, v.1, a, b, constant_in(width.0)->0)),
{
    let k = constant_in(width.0)->0;
    let first = choose|at: int| starts_a_bin(at, k) && #[trigger] is_time(start, at);
    assert forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
        #![trigger asks(q, w, at), worth_any(w, v.0, at, a), worth_any(w, width.0, at, b)]
        q.rows == rows && asks(q, w, at) && worth_any(w, v.0, at, a) && worth_any(
            w,
            width.0,
            at,
            b,
        ) implies worth_any(w, r, at, bins_of(q, v.1, a, b, k)) by {
        let args = seq![a, b, just(Value::Time(first))];
        assert(worth_any(w, start, at, just(Value::Time(first))));
        assert(all_given(w, at, all, args));
        lemma_wider_worth_any(
            w,
            r,
            at,
            by_row(q, "function"@, "bin::datetime"@, args),
            bins_of(q, v.1, a, b, k),
        );
    }
}

/// The same of what is no time.
proof fn lemma_binned_other(
    rows: RowsSay,
    v: (Term, Type),
    width: (Term, Type),
    all: Seq<Given>,
    r: Term,
)
    requires
        v.1 != Type::Time,
        all.len() == 2,
        all[0] == (Given { term: v.0, test: None }),
        all[1] == (Given { term: width.0, test: None }),
        forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, all, args)
                ==> worth_any(w, r, at, by_row(q, "function"@, "bin::other"@, args)),
    ensures
        forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
            #![trigger asks(q, w, at), worth_any(w, v.0, at, a), worth_any(w, width.0, at, b)]
            q.rows == rows && asks(q, w, at) && worth_any(w, v.0, at, a) && worth_any(
                w,
                width.0,
                at,
                b,
            ) ==> worth_any(w, r, at, bins_of(q, v.1, a, b, constant_in(width.0)->0)),
{
    assert forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
        #![trigger asks(q, w, at), worth_any(w, v.0, at, a), worth_any(w, width.0, at, b)]
        q.rows == rows && asks(q, w, at) && worth_any(w, v.0, at, a) && worth_any(
            w,
            width.0,
            at,
            b,
        ) implies worth_any(w, r, at, bins_of(q, v.1, a, b, constant_in(width.0)->0)) by {
        assert(all_given(w, at, all, seq![a, b]));
    }
}

/// Whether each time that may come is one that 64 bits of nanoseconds hold.
pub(super) open spec fn times_fit(may: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger]
        may(f) ==> (f matches Ok(v) ==> (one(v) matches Value::Time(at) ==> fits(at)))
}

/// What a module's calendar in UTC says of a time, in the words of KQL's.
proof fn lemma_utc(at: int)
    requires
        fits(at),
    ensures
        ({
            let c = civil("UTC"@, at);
            &&& (c.year, c.month, c.day) == date_of(at)
            &&& 1 <= c.month <= 12
            &&& c.second == (at % day()) / second()
            &&& day_number(c.year, c.month, c.day) == at / day()
            &&& day_number(c.year, c.month, c.day) * 86400 + c.second == at / second()
        }),
{
    hide(opentide_semantics::text::date);
    hide(opentide_semantics::text::day_number);
    lemma_calendar(at);
    let c = civil("UTC"@, at);
    let days = day_number(c.year, c.month, c.day);
    lemma_of_a_day(at, days, c.second, c.nano);
}

/// The days, seconds and seconds of a day of a time that they make.
#[verifier::spinoff_prover]
proof fn lemma_of_a_day(at: int, days: int, seconds: int, nano: int)
    requires
        at == (days * 86400 + seconds) * second() + nano,
        0 <= seconds < 86400,
        0 <= nano < second(),
    ensures
        seconds == (at % day()) / second(),
        days == at / day(),
        days * 86400 + seconds == at / second(),
{
    let of_day = seconds * second() + nano;
    assert(second() == 1_000_000_000 && day() == 86400 * second());
    assert(at == second() * (days * 86400 + seconds) + nano) by (nonlinear_arith)
        requires
            at == (days * 86400 + seconds) * second() + nano,
    ;
    lemma_fundamental_div_mod_converse(at, second(), days * 86400 + seconds, nano);
    lemma_fundamental_div_mod_converse(at / second(), 86400, days, seconds);
    assert(at == day() * days + of_day && 0 <= of_day < day()) by (nonlinear_arith)
        requires
            at == (days * 86400 + seconds) * second() + nano,
            of_day == seconds * second() + nano,
            0 <= seconds < 86400,
            0 <= nano < second(),
            second() == 1_000_000_000,
            day() == 86400 * second(),
    ;
    lemma_fundamental_div_mod_converse(at, day(), days, of_day);
    lemma_fundamental_div_mod_converse(of_day, second(), seconds, nano);
}

/// The unit of a module for one that `datetime_diff` counts in, weeks apart.
spec fn unit_of(unit: Text) -> DateUnit {
    if unit == "year"@ {
        DateUnit::Year
    } else if unit == "month"@ {
        DateUnit::Month
    } else if unit == "day"@ {
        DateUnit::Day
    } else if unit == "hour"@ {
        DateUnit::Hour
    } else if unit == "minute"@ {
        DateUnit::Minute
    } else {
        DateUnit::Second
    }
}

/// The part of a module that a name says.
spec fn part_of_word(name: Text) -> DatePart {
    if name == "year"@ {
        DatePart::Year
    } else if name == "month"@ {
        DatePart::Month
    } else if name == "day"@ {
        DatePart::Day
    } else if name == "hour"@ {
        DatePart::Hour
    } else if name == "minute"@ {
        DatePart::Minute
    } else if name == "second"@ {
        DatePart::Second
    } else {
        DatePart::Yearday
    }
}

/// The word of the unit that a name says.
proof fn lemma_unit_word(unit: Text)
    requires
        counted_in(unit),
        unit != "week"@,
    ensures
        unit_of(unit).word() == Value::Str(unit),
{
    reveal_strlit("second");
    reveal_strlit("minute");
    reveal_strlit("hour");
    reveal_strlit("day");
    reveal_strlit("week");
    reveal_strlit("month");
    reveal_strlit("year");
}

/// And of a part.
proof fn lemma_part_word(part: Text, name: Text)
    requires
        part_word(part) matches Some(word) && word.0 == name,
    ensures
        part_of_word(name).word() == Value::Str(name),
        name == "year"@ || name == "month"@ || name == "day"@ || name == "hour"@ || name
            == "minute"@ || name == "second"@ || name == "yearday"@,
{
    reveal_strlit("year");
    reveal_strlit("month");
    reveal_strlit("day");
    reveal_strlit("hour");
    reveal_strlit("minute");
    reveal_strlit("second");
    reveal_strlit("dayofyear");
    reveal_strlit("yearday");
}

/// The names of the periods are each their own.
proof fn lemma_period_names()
    ensures
        "year"@ != "month"@ && "year"@ != "day"@ && "year"@ != "hour"@ && "year"@ != "minute"@
            && "year"@ != "second"@ && "month"@ != "day"@ && "month"@ != "hour"@ && "month"@
            != "minute"@ && "month"@ != "second"@,
        "day"@ != "hour"@ && "day"@ != "minute"@ && "day"@ != "second"@ && "hour"@ != "minute"@
            && "hour"@ != "second"@ && "minute"@ != "second"@,
        period_size("second"@) == Some(second()) && period_size("minute"@) == Some(60 * second())
            && period_size("hour"@) == Some(3600 * second()) && period_size("day"@) == Some(day()),
        period_size("year"@) is None && period_size("month"@) is None,
        period_months("year"@) == Some(12int) && period_months("month"@) == Some(1int),
        "week"@ != "year"@ && "week"@ != "month"@ && "week"@ != "day"@ && "week"@ != "hour"@
            && "week"@ != "minute"@ && "week"@ != "second"@,
{
    reveal_strlit("nanosecond");
    reveal_strlit("microsecond");
    reveal_strlit("millisecond");
    reveal_strlit("second");
    reveal_strlit("minute");
    reveal_strlit("hour");
    reveal_strlit("day");
    reveal_strlit("week");
    reveal_strlit("month");
    reveal_strlit("quarter");
    reveal_strlit("year");
}

/// Seconds counted in larger units are the nanoseconds counted in them.
proof fn lemma_sizes(at: int, size: int)
    requires
        size == 1 || size == 60 || size == 3600 || size == 86400,
    ensures
        at / (size * second()) == (at / second()) / size,
{
    let wall = at / second();
    let (q, r) = (wall / size, wall % size);
    let nano = at % second();
    assert(at == second() * wall + nano);
    assert(wall == size * q + r);
    let into = r * second() + nano;
    assert(at == (size * second()) * q + into && 0 <= into < size * second()) by (nonlinear_arith)
        requires
            at == second() * wall + nano,
            wall == size * q + r,
            into == r * second() + nano,
            0 <= r < size,
            0 <= nano < second(),
            second() == 1_000_000_000,
    ;
    lemma_fundamental_div_mod_converse(at, size * second(), q, into);
}

/// `date_diff` of two times counts what KQL does.
#[verifier::spinoff_prover]
proof fn lemma_boundaries(first: int, later: int, unit: Text)
    requires
        fits(first),
        fits(later),
        counted_in(unit),
        unit != "week"@,
    ensures
        period_of(unit, later) matches Some(x) && period_of(unit, first) matches Some(y)
            && date_diff(first, later, unit_of(unit), DateCount::Boundaries, "UTC"@) == x - y,
{
    hide(opentide_semantics::text::date);
    hide(opentide_semantics::text::day_number);
    hide(civil);
    lemma_period_names();
    lemma_utc(first);
    lemma_utc(later);
    if unit == "year"@ {
        assert(period_size(unit) is None && period_months(unit) == Some(12int));
        assert(forall|y: int, m: int| 1 <= m <= 12 ==> #[trigger] ((y * 12 + m - 1) / 12) == y);
    } else if unit == "month"@ {
        assert(period_size(unit) is None && period_months(unit) == Some(1int));
    } else {
        let size: int = if unit == "second"@ {
            1
        } else if unit == "minute"@ {
            60
        } else if unit == "hour"@ {
            3600
        } else {
            86400
        };
        assert(period_size(unit) == Some(size * second()));
        lemma_sizes(first, size);
        lemma_sizes(later, size);
    }
}

/// What `date_diff` gives of two values is what KQL has between them.
proof fn lemma_apart(period: Text, to: Value, from: Value, out: Fate<Value>)
    requires
        lowered(period) != "week"@,
        out matches Ok(got) && match one(to) {
            Value::Time(later) => match one(from) {
                Value::Time(first) => boundaries(period, later, first) == Some(got),
                Value::Missing => got == Value::Missing,
                _ => true,
            },
            Value::Missing => got == Value::Missing,
            _ => true,
        },
    ensures
        apart(period, to, from)(out),
{
    let b = just(from);
    assert(b(Ok::<Value, Stop>(from)));
}

proof fn lemma_difference(
    w: World,
    x: Term,
    from: Term,
    to: Term,
    at: Scope,
    a: Comes,
    b: Comes,
    period: Text,
    unit: DateUnit,
)
    requires
        counted_in(lowered(period)),
        lowered(period) != "week"@,
        unit == unit_of(lowered(period)),
        made_call(x, date_diff_of(unit), seq![from, to]),
        worth_any(w, to, at, a),
        worth_any(w, from, at, b),
        times_fit(a),
        times_fit(b),
    ensures
        worth_any(w, x, at, difference(a, b, period)),
{
    let f = date_diff_of(unit);
    let parts = seq![b, a];
    let more = difference(a, b, period);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]));
        lemma_two(fates);
        assert(super::meaning::values::pair(a, b, fates[1], fates[0]));
        if let (Ok(from_value), Ok(to_value)) = (fates[0], fates[1]) {
            let values = seq![from_value, to_value];
            lemma_date_diffs(w.env, values, lowered(period));
            lemma_apart(period, to_value, from_value, out);
        }
        assert(more(out));
    }
    let args = seq![from, to];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, f, args, at, parts, more);
}

/// `date_diff` of two values that are there.
#[verifier::spinoff_prover]
proof fn lemma_date_diff_times(e: Env, values: Seq<Value>, unit: DateUnit)
    requires
        values.len() == 2,
        !(one(values[0]) is Missing) && !(one(values[0]) is List),
        !(one(values[1]) is Missing) && !(one(values[1]) is List),
    ensures
        called(e, date_diff_of(unit), false)(values) == Ok::<Value, Stop>(
            match (one(values[0]), one(values[1])) {
                (Value::Time(a), Value::Time(b)) => Value::Int(
                    date_diff(a, b, unit, DateCount::Boundaries, "UTC"@),
                ),
                _ => Value::Missing,
            },
        ),
{
    hide(date_diff);
    let f = date_diff_of(unit);
    lemma_of_values(e, f, values, nothing_own());
    let of = values.map_values(|v: Value| one(v));
    assert(of[0] == one(values[0]) && of[1] == one(values[1]));
    reveal(function);
}

/// And of nothing, or of a list of several.
#[verifier::spinoff_prover]
proof fn lemma_date_diff_nothing(e: Env, values: Seq<Value>, unit: DateUnit)
    requires
        values.len() == 2,
        one(values[0]) is Missing || one(values[0]) is List || one(values[1]) is Missing || one(
            values[1],
        ) is List,
    ensures
        called(e, date_diff_of(unit), false)(values) == Ok::<Value, Stop>(Value::Missing),
{
    let f = date_diff_of(unit);
    if one(values[0]) is Missing {
        lemma_of_nothing(e, f, values, nothing_own(), 0);
    } else if one(values[1]) is Missing {
        lemma_of_nothing(e, f, values, nothing_own(), 1);
    } else {
        reveal(call);
        reveal(function);
        let of = values.map_values(|v: Value| one(v));
        assert(of[0] == one(values[0]) && of[1] == one(values[1]));
        assert(!some_missing(of));
    }
}

/// What it gives of two values.
proof fn lemma_date_diffs(e: Env, values: Seq<Value>, unit: Text)
    requires
        values.len() == 2,
        counted_in(unit),
        unit != "week"@,
        one(values[0]) matches Value::Time(at) ==> fits(at),
        one(values[1]) matches Value::Time(at) ==> fits(at),
    ensures
        ({
            let out = called(e, date_diff_of(unit_of(unit)), false)(values);
            out matches Ok(got) && match one(values[1]) {
                Value::Time(later) => match one(values[0]) {
                    Value::Time(first) => period_of(unit, later) matches Some(x) && period_of(
                        unit,
                        first,
                    ) matches Some(y) && got == Value::Int(x - y),
                    Value::Missing => got == Value::Missing,
                    _ => true,
                },
                Value::Missing => got == Value::Missing,
                _ => true,
            }
        }),
{
    hide(date_diff);
    hide(period_of);
    hide(counted_in);
    hide(unit_of);
    let u = unit_of(unit);
    if one(values[0]) is Missing || one(values[0]) is List || one(values[1]) is Missing || one(
        values[1],
    ) is List {
        lemma_date_diff_nothing(e, values, u);
    } else {
        lemma_date_diff_times(e, values, u);
        if let (Value::Time(first), Value::Time(later)) = (one(values[0]), one(values[1])) {
            lemma_boundaries(first, later, unit);
        }
    }
}

/// `date_part` of a time is KQL's part of it.
proof fn lemma_parts(at: int, name: Text, part: DatePart)
    requires
        fits(at),
        part_word(name) matches Some(word) && part == part_of_word(word.0),
    ensures
        part_of(name, at) == Some(part_of_date(at, part, "UTC"@)),
{
    reveal_strlit("year");
    reveal_strlit("quarter");
    reveal_strlit("month");
    reveal_strlit("day");
    reveal_strlit("dayofyear");
    reveal_strlit("yearday");
    reveal_strlit("hour");
    reveal_strlit("minute");
    reveal_strlit("second");
    lemma_utc(at);
}

proof fn lemma_part(
    w: World,
    x: Term,
    of: Term,
    at: Scope,
    time: Comes,
    name: Text,
    lower: Text,
    part: DatePart,
)
    requires
        lower == lowered(name),
        part_word(lower) matches Some(word) && part == part_of_word(word.0),
        made_call(x, date_part_of(part), seq![of]),
        worth_any(w, of, at, time),
        times_fit(time),
    ensures
        worth_any(w, x, at, part_of_time(time, name)),
{
    let f = date_part_of(part);
    let parts = seq![time];
    let more = part_of_time(time, name);
    lemma_lowered(name);
    lemma_lowered(lower);
    // A name in another letter case is no part of KQL's.
    assert(lower != name ==> forall|t: int| #[trigger] part_of(name, t) is None) by {
        reveal_strlit("year");
        reveal_strlit("quarter");
        reveal_strlit("month");
        reveal_strlit("day");
        reveal_strlit("dayofyear");
        reveal_strlit("hour");
        reveal_strlit("minute");
        reveal_strlit("second");
        reveal_strlit("millisecond");
        reveal_strlit("microsecond");
        reveal_strlit("nanosecond");
    }
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]));
        lemma_single(fates);
        assert(time(fates[0]));
        if let Ok(v) = fates[0] {
            let values = seq![v];
            if one(v) is Missing {
                lemma_of_nothing(w.env, f, values, nothing_own(), 0);
                assert(just(Value::Missing)(out));
            } else if let Value::Time(t) = one(v) {
                lemma_of_values(w.env, f, values, nothing_own());
                assert(values.map_values(|v: Value| one(v))[0] == one(v));
                reveal(function);
                let got = Value::Int(part_of_date(t, part, "UTC"@));
                assert(module(values) == Ok::<Value, Stop>(got));
                assert(just(got)(out));
                if lower == name {
                    lemma_parts(t, name, part);
                }
            }
        }
        assert(more(out));
    }
    let args = seq![of];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, f, args, at, parts, more);
}

/// The type a name's argument is taken as, by what its row takes: the last
/// that it names is that of every argument after it.
pub(super) open spec fn wanted(takes: Seq<Text>, number: int, ty: Type) -> Type {
    if takes.len() == 0 {
        ty
    } else {
        let want = if number < takes.len() {
            takes[number]
        } else {
            takes.last()
        };
        if want == "any"@ {
            ty
        } else {
            type_named(want)
        }
    }
}

/// The type an argument is passed as: a number that may be whole or not stays
/// what it is.
pub(super) open spec fn passed_type(takes: Seq<Text>, number: int, ty: Type) -> Type {
    let to = wanted(takes, number, ty);
    if to == Type::Real && number_type(ty) {
        ty
    } else {
        to
    }
}

/// What an argument converted to [`passed_type`] may be, one converted to the
/// row's type may be.
pub(super) proof fn lemma_passed(q: Asked, takes: Seq<Text>, number: int, ty: Type, v: Comes)
    ensures
        forall|f: Fate<Value>| #[trigger]
            value_converted(q, v, ty, passed_type(takes, number, ty))(f) ==> value_converted(
                q,
                v,
                ty,
                wanted(takes, number, ty),
            )(f),
{
}

// ------------------------------------------------------------------ coalesce
/// Whether `coalesce` keeps a value: one that is there, and where it skips
/// them, one that is no text of nothing.
pub(super) open spec fn is_kept(v: Value, empty: bool) -> bool {
    !(v is Missing) && !(empty && v == Value::Str(Seq::empty()))
}

/// The first value that `coalesce` keeps, or null where it keeps none.
pub(super) open spec fn kept_first(values: Seq<Value>, empty: bool) -> Value {
    let left = values.filter(|v: Value| is_kept(v, empty));
    if left.len() == 0 {
        Value::Missing
    } else {
        left[0]
    }
}

/// `coalesce` of values gives the first it keeps.
proof fn lemma_coalesced_value(e: Env, values: Seq<Value>, empty: bool)
    ensures
        call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(empty) },
            values,
            false,
            nothing_own(),
        ) == Ok::<Value, Stop>(kept_first(values, empty)),
{
    reveal(call);
    let p = |v: Value| is_kept(v, empty);
    let q = |v: Value|
        !(v is Missing) && !(taken_of(e, means::Choice::Set(empty)) && v == Value::Str(
            Seq::empty(),
        ));
    assert(p =~= q);
}

/// None kept of no values.
proof fn lemma_kept_of_none(empty: bool)
    ensures
        kept_first(Seq::<Value>::empty(), empty) == Value::Missing,
{
    reveal_with_fuel(Seq::filter, 1);
    assert(Seq::<Value>::empty().filter(|v: Value| is_kept(v, empty)).len() == 0);
}

/// The first that is kept of values is the first of them where it is kept, and
/// else the first that is kept of the others.
proof fn lemma_kept_step(values: Seq<Value>, empty: bool)
    requires
        values.len() > 0,
    ensures
        kept_first(values, empty) == (if is_kept(values[0], empty) {
            values[0]
        } else {
            kept_first(values.drop_first(), empty)
        }),
{
    let p = |v: Value| is_kept(v, empty);
    let head = seq![values[0]];
    let rest = values.drop_first();
    assert(values =~= head + rest);
    Seq::<Value>::filter_distributes_over_add(head, rest, p);
    reveal_with_fuel(Seq::filter, 2);
    assert(head.drop_last() =~= Seq::<Value>::empty());
    if is_kept(values[0], empty) {
        assert(head.filter(p) =~= head);
        assert(values.filter(p) =~= head + rest.filter(p));
        assert(values.filter(p)[0] == values[0]);
    } else {
        assert(head.filter(p) =~= Seq::<Value>::empty());
        assert(values.filter(p) =~= rest.filter(p));
    }
}

/// Of values that are all there, `coalesce` that skips texts of nothing and
/// then gives "" for none kept is what the meaning gives: the first that is
/// neither null nor "", and the last where all are "".
proof fn lemma_all_there(values: Seq<Value>)
    requires
        values.len() > 0,
        forall|i: int| 0 <= i < values.len() ==> !(#[trigger] values[i] is Missing),
    ensures
        (if kept_first(values, true) is Missing {
            Value::Str(Seq::empty())
        } else {
            kept_first(values, true)
        }) == first_present(values),
    decreases values.len(),
{
    lemma_kept_step(values, true);
    let rest = values.drop_first();
    if values.len() == 1 {
        assert(rest =~= Seq::<Value>::empty());
        lemma_kept_of_none(true);
    } else {
        assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i] is Missing) by {
            assert(rest[i] == values[i + 1]);
        }
        lemma_all_there(rest);
    }
}

/// Of values none of which is a text of nothing, `coalesce` gives what the
/// meaning does.
proof fn lemma_none_empty(values: Seq<Value>)
    requires
        values.len() < 2 || forall|i: int|
            0 <= i < values.len() ==> (#[trigger] values[i]) != Value::Str(Seq::empty()),
    ensures
        kept_first(values, false) == first_present(values),
    decreases values.len(),
{
    if values.len() == 0 {
        lemma_kept_of_none(false);
    } else {
        lemma_kept_step(values, false);
        let rest = values.drop_first();
        if values.len() == 1 {
            assert(rest =~= Seq::<Value>::empty());
            lemma_kept_of_none(false);
        } else {
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]) != Value::Str(
                Seq::empty(),
            ) by {
                assert(rest[i] == values[i + 1]);
            }
            assert(values[0] != Value::Str(Seq::empty()));
            lemma_none_empty(rest);
        }
    }
}

/// `coalesce` of a value and "" is the value, or "" for none.
proof fn lemma_or_blank(e: Env, i: Value)
    ensures
        call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![i, Value::Str(Seq::empty())],
            false,
            nothing_own(),
        ) == Ok::<Value, Stop>(
            if i is Missing {
                Value::Str(Seq::empty())
            } else {
                i
            },
        ),
{
    let blank = Value::Str(Seq::empty());
    let both = seq![i, blank];
    lemma_coalesced_value(e, both, false);
    lemma_kept_step(both, false);
    assert(both.drop_first() =~= seq![blank]);
    lemma_kept_step(seq![blank], false);
}

/// Whether none of the values that may come is null.
pub(super) open spec fn none_missing(may: Seq<Comes>) -> bool {
    forall|i: int, f: Fate<Value>|
        0 <= i < may.len() && #[trigger] may[i](f) ==> (f matches Ok(v) ==> !(v is Missing))
}

/// Whether none of the values that may come is a text of nothing.
pub(super) open spec fn none_empty(may: Seq<Comes>) -> bool {
    forall|i: int, f: Fate<Value>|
        0 <= i < may.len() && #[trigger] may[i](f) ==> (f matches Ok(v) ==> v != Value::Str(
            Seq::empty(),
        ))
}

/// Whether one of these types is that.
pub(super) open spec fn has_of(types: Seq<Type>, of: Type) -> bool {
    exists|i: int| 0 <= i < types.len() && #[trigger] types[i] == of
}

/// Whether a choice of values of these types is of one that a `dynamic` value
/// or a column of no known type may be.
pub(super) open spec fn is_mixed(types: Seq<Type>, ty: Type) -> bool {
    loose(ty) || has_of(types, Type::Dyn) || has_of(types, Type::Unknown)
}

/// What the meaning has each argument of a choice come to: as the choice's
/// type.
pub(super) open spec fn arguments_taken(
    q: Asked,
    may: Seq<Comes>,
    types: Seq<Type>,
    to: Type,
) -> Seq<Comes> {
    Seq::new(may.len(), |i: int| taken(q, may[i], types[i], to))
}

/// Whether what each argument may come to stays what it is as the choice's
/// type.
pub(super) open spec fn as_they_are(q: Asked, may: Seq<Comes>, types: Seq<Type>, to: Type) -> bool {
    forall|i: int, f: Fate<Value>|
        0 <= i < may.len() && #[trigger] may[i](f) ==> taken(q, may[i], types[i], to)(f)
}

/// Whether these terms come to these, each.
pub(super) open spec fn all_worth(w: World, terms: Seq<Term>, at: Scope, may: Seq<Comes>) -> bool {
    &&& terms.len() == may.len()
    &&& forall|i: int| 0 <= i < terms.len() ==> worth_any(w, #[trigger] terms[i], at, may[i])
}

/// What `coalesced` says of what the arguments may come to. Not said of a
/// choice that may hold a `dynamic` value or a column of no known type beside
/// another argument: its values are not then those of the arguments.
pub(super) open spec fn coalesce_shape(types: Seq<Type>, ty: Type, may: Seq<Comes>) -> bool {
    let mixed = is_mixed(types, ty);
    &&& !(mixed && types.len() >= 2)
    &&& (ty == Type::Str && !mixed) ==> none_missing(may)
    &&& !(ty == Type::Str && !mixed) && types.len() >= 2 ==> none_empty(may)
}

/// The function of a `coalesce` that skips texts of nothing or does not.
pub(super) open spec fn coalescing(empty: bool) -> means::Function {
    means::Function::Coalesce { empty: means::Choice::Set(empty) }
}

/// `true` is read as itself.
proof fn lemma_true_read()
    ensures
        form::option::<bool>(formal::Json::Bool(true)) == Some(means::Choice::Set(true)),
{
    let j = formal::Json::Bool(true);
    assert(true.word() == formal::value_of(j));
    assert(!opentide_semantics::canonical::has_key(j, "open"@));
    assert(form::word_of::<bool>(j) == Some(true));
}

/// The outcomes of the values of some arguments are among the meaning's.
proof fn lemma_drawn_taken(
    q: Asked,
    may: Seq<Comes>,
    types: Seq<Type>,
    ty: Type,
    fates: Seq<Fate<Value>>,
)
    requires
        drawn(may, fates),
        as_they_are(q, may, types, ty),
    ensures
        drawn(arguments_taken(q, may, types, ty), fates),
{
    let args = arguments_taken(q, may, types, ty);
    assert(args.len() == may.len());
    assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i])(fates[i]) by {
        assert(may[i](fates[i]));
    }
}

/// `coalesce` of terms comes to what the meaning's `coalesce` does, where no
/// argument is the text of nothing.
proof fn lemma_coalesce_plain(
    w: World,
    q: Asked,
    x: Term,
    args: Seq<Term>,
    at: Scope,
    may: Seq<Comes>,
    types: Seq<Type>,
    ty: Type,
)
    requires
        asks(q, w, at),
        all_worth(w, args, at, may),
        made_call(x, coalescing(false), args),
        as_they_are(q, may, types, ty),
        coalesce_shape(types, ty, may),
        !(ty == Type::Str && !is_mixed(types, ty)),
        may.len() == types.len(),
    ensures
        worth_any(
            w,
            x,
            at,
            of_all(arguments_taken(q, may, types, ty), |v: Seq<Value>| first_present(v)),
        ),
{
    let f = coalescing(false);
    let taken_args = arguments_taken(q, may, types, ty);
    let more = of_all(taken_args, |v: Seq<Value>| first_present(v));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called(w.env, f, false))(out) implies more(out) by {
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => called(w.env, f, false)(values),
                Err(stop) => Err(stop),
            };
        lemma_drawn_taken(q, may, types, ty, fates);
        lemma_each(fates.len(), |i: int| fates[i]);
        if let Ok(values) = in_order(fates) {
            assert(values.len() == fates.len());
            if values.len() >= 2 {
                assert forall|i: int| 0 <= i < values.len() implies (#[trigger] values[i])
                    != Value::Str(Seq::empty()) by {
                    assert(fates[i] == Ok::<Value, Stop>(values[i]));
                    assert(may[i](fates[i]));
                }
            }
            lemma_none_empty(values);
            lemma_coalesced_value(w.env, values, false);
        }
        assert(drawn(taken_args, fates));
    }
    lemma_comes_through(w, x, f, args, at, may, more);
}

/// `coalesce` of what skips texts of nothing and "" comes to what the meaning's
/// `coalesce` does of arguments that are all there.
proof fn lemma_coalesce_blank(
    w: World,
    q: Asked,
    x: Term,
    skipping: Term,
    nothing: Term,
    args: Seq<Term>,
    at: Scope,
    may: Seq<Comes>,
    types: Seq<Type>,
    ty: Type,
)
    requires
        asks(q, w, at),
        all_worth(w, args, at, may),
        made_call(skipping, coalescing(true), args),
        made_call(x, coalescing(false), seq![skipping, nothing]),
        forall|y: means::Term| #[trigger]
            says_term(nothing.formal(), y) ==> y == means::Term::Const(Value::Str(Seq::empty())),
        as_they_are(q, may, types, ty),
        none_missing(may),
        may.len() == types.len(),
        may.len() > 0,
    ensures
        worth_any(
            w,
            x,
            at,
            of_all(arguments_taken(q, may, types, ty), |v: Seq<Value>| first_present(v)),
        ),
{
    let first_f = coalescing(true);
    let next_f = coalescing(false);
    let blank = Value::Str(Seq::empty());
    let taken_args = arguments_taken(q, may, types, ty);
    let more = of_all(taken_args, |v: Seq<Value>| first_present(v));
    let skipped = of_each(may, called(w.env, first_f, false));
    lemma_comes_through(w, skipping, first_f, args, at, may, skipped);
    lemma_plain_worth_any(w, nothing, means::Term::Const(blank), at);
    assert(worth_any(w, nothing, at, just(blank)));
    let parts = seq![skipped, just(blank)];
    let given = seq![skipping, nothing];
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, next_f, false))(out) implies more(out) by {
        let fates2 = choose|fates2: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates2) && out == match in_order(fates2) {
                Ok(values) => called(w.env, next_f, false)(values),
                Err(stop) => Err(stop),
            };
        lemma_two(fates2);
        assert(parts[0](fates2[0]) && parts[1](fates2[1]));
        assert(fates2[1] == Ok::<Value, Stop>(blank));
        let fates1 = choose|fates1: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates1) && fates2[0] == match in_order(fates1) {
                Ok(values) => called(w.env, first_f, false)(values),
                Err(stop) => Err(stop),
            };
        lemma_drawn_taken(q, may, types, ty, fates1);
        lemma_each(fates1.len(), |i: int| fates1[i]);
        if let Ok(values) = in_order(fates1) {
            assert(values.len() == fates1.len());
            assert forall|i: int| 0 <= i < values.len() implies !(
            #[trigger] values[i] is Missing) by {
                assert(fates1[i] == Ok::<Value, Stop>(values[i]));
                assert(may[i](fates1[i]));
            }
            lemma_coalesced_value(w.env, values, true);
            lemma_all_there(values);
            lemma_or_blank(w.env, kept_first(values, true));
        }
        assert(drawn(taken_args, fates1));
    }
    assert forall|i: int| 0 <= i < given.len() implies worth_any(
        w,
        #[trigger] given[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, next_f, given, at, parts, more);
}

/// A value, but null for the empty text.
pub(in crate::kql) open spec fn no_empty(v: Value) -> Value {
    if v == Value::Str(Seq::empty()) {
        Value::Missing
    } else {
        v
    }
}

/// The same of what may come.
pub(in crate::kql) open spec fn without_empty(may: Comes) -> Comes {
    |f: Fate<Value>|
        exists|g: Fate<Value>| #[trigger]
            may(g) && f == match g {
                Ok(v) => Ok::<Value, Stop>(no_empty(v)),
                Err(stop) => Err(stop),
            }
}

/// Whether a term is another but for the empty text, of which it is null.
pub(in crate::kql) open spec fn passes_over(r: Term, of: Term) -> bool {
    forall|w: World, at: Scope, may: Comes| #[trigger]
        worth_any(w, of, at, may) ==> worth_any(w, r, at, without_empty(may))
}

/// `coalesce` of one value, that skips texts of nothing.
proof fn lemma_passes_over(w: World, r: Term, a: Term, at: Scope, may: Comes)
    requires
        made_call(r, coalescing(true), seq![a]),
        worth_any(w, a, at, may),
    ensures
        worth_any(w, r, at, without_empty(may)),
{
    let f = coalescing(true);
    let (all, more) = (seq![may], without_empty(may));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(all, called(w.env, f, false))(out) implies more(out) by {
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(all, fates) && out == match in_order(fates) {
                Ok(values) => called(w.env, f, false)(values),
                Err(stop) => Err(stop),
            };
        lemma_each(fates.len(), |i: int| fates[i]);
        assert(all[0](fates[0]));
        assert(may(fates[0]));
        if let Ok(values) = in_order(fates) {
            assert(fates[0] == Ok::<Value, Stop>(values[0]));
            lemma_coalesced_value(w.env, values, true);
            lemma_kept_step(values, true);
            assert(values.drop_first() =~= Seq::<Value>::empty());
            lemma_kept_of_none(true);
        } else {
            reveal_with_fuel(opentide_semantics::env::each, 2);
        }
    }
    assert forall|i: int| 0 <= i < 1 implies worth_any(w, #[trigger] seq![a][i], at, all[i]) by {}
    lemma_comes_through(w, r, f, seq![a], at, all, more);
}

/// `coalesce` of a value and another is the value, or the other where it is null.
proof fn lemma_or_else(w: World, r: Term, a: Term, b: Term, at: Scope, v: Value, u: Value)
    requires
        made_call(r, coalescing(false), seq![a, b]),
        worth_any(w, a, at, just(v)),
        worth_any(w, b, at, just(u)),
    ensures
        worth_any(
            w,
            r,
            at,
            just(
                if v is Missing {
                    u
                } else {
                    v
                },
            ),
        ),
{
    let f = coalescing(false);
    let all = seq![just(v), just(u)];
    let more = just(
        if v is Missing {
            u
        } else {
            v
        },
    );
    assert forall|out: Fate<Value>| #[trigger]
        of_each(all, called(w.env, f, false))(out) implies more(out) by {
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(all, fates) && out == match in_order(fates) {
                Ok(values) => called(w.env, f, false)(values),
                Err(stop) => Err(stop),
            };
        assert(all[0](fates[0]) && all[1](fates[1]));
        lemma_two(fates);
        let both = seq![v, u];
        lemma_coalesced_value(w.env, both, false);
        lemma_kept_step(both, false);
        assert(both.drop_first() =~= seq![u]);
        lemma_kept_step(seq![u], false);
        assert(seq![u].drop_first() =~= Seq::<Value>::empty());
        lemma_kept_of_none(false);
    }
    let both = seq![a, b];
    assert forall|i: int| 0 <= i < 2 implies worth_any(w, #[trigger] both[i], at, all[i]) by {}
    lemma_comes_through(w, r, f, both, at, all, more);
}

/// A call of `coalesce`.
proof fn lemma_made_coalesce(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("coalesce"@, each_written(args)),
    ensures
        made_call(r, coalescing(false), args),
{
    each_reveal!();
    lemma_calls("coalesce"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == coalescing(false) && crate::made::terms_say(
        each_written(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "coalesce"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
}

/// A call of `coalesce` that skips texts of nothing.
proof fn lemma_made_coalesce_empty(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("coalesce"@, each_written(args)),
        put_in(first.formal(), "empty"@, formal::Json::Bool(true), r.formal()),
    ensures
        made_call(r, coalescing(true), args),
{
    each_reveal!();
    lemma_true_read();
    lemma_calls("coalesce"@, each_written(args));
    lemma_option(
        first.formal(),
        "coalesce"@,
        each_written(args),
        "empty"@,
        formal::Json::Bool(true),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == coalescing(true) && crate::made::terms_say(
        each_written(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "coalesce"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
}

} // verus!

/// The function that a name is, `None` for one that has no lowering of its own.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> is_named(of, name@),
        r is None ==> forall|of: Known| !#[trigger] is_named(of, name@),
)]
pub(super) fn known(name: &str) -> Option<Known> {
    if let Some(known) = converting_function(name) {
        Some(known)
    } else if let Some(known) = testing_function(name) {
        Some(known)
    } else if let Some(known) = time_function(name) {
        Some(known)
    } else if let Some(known) = choosing_function(name) {
        Some(known)
    } else if let Some(known) = window_function(name) {
        Some(known)
    } else if let Some(known) = text_function(name) {
        Some(known)
    } else {
        list_function(name)
    }
}

/// A function that converts a value.
#[verus_spec(r =>
    ensures
        looked_up(r, 0, name@),
        r matches Some(Known::To(to)) ==> conversion_target(name@) == Some(to),
        r matches Some(Known::ToDecimal) ==> conversion_target(name@) == Some(Type::Real),
)]
fn converting_function(name: &str) -> Option<Known> {
    proof! {
        reveal_strlit("tostring");
        reveal_strlit("toint");
        reveal_strlit("tolong");
        reveal_strlit("toreal");
        reveal_strlit("todouble");
        reveal_strlit("todecimal");
        reveal_strlit("toguid");
        reveal_strlit("tobool");
        reveal_strlit("toboolean");
        reveal_strlit("todatetime");
        reveal_strlit("totimespan");
        reveal_strlit("totime");
    }
    if name == "tostring" {
        Some(Known::To(Type::Str))
    } else if name == "toint" {
        Some(Known::To(Type::Int))
    } else if name == "tolong" {
        Some(Known::To(Type::Long))
    } else if name == "toreal" || name == "todouble" {
        Some(Known::To(Type::Real))
    } else if name == "todecimal" {
        Some(Known::ToDecimal)
    } else if name == "toguid" {
        Some(Known::To(Type::Guid))
    } else if name == "tobool" || name == "toboolean" {
        Some(Known::To(Type::Bool))
    } else if name == "todatetime" {
        Some(Known::To(Type::Time))
    } else if name == "totimespan" {
        Some(Known::To(Type::Span))
    } else if name == "parse_json" || name == "todynamic" || name == "parsejson" {
        Some(Known::ParseJson)
    } else {
        None
    }
}

/// A function that asks about a value.
#[verus_spec(r =>
    ensures
        looked_up(r, 1, name@),
)]
fn testing_function(name: &str) -> Option<Known> {
    if name == "isempty" {
        Some(Known::IsEmpty(false))
    } else if name == "isnotempty" || name == "notempty" {
        Some(Known::IsEmpty(true))
    } else if name == "isnull" {
        Some(Known::IsNull(false))
    } else if name == "isnotnull" || name == "notnull" {
        Some(Known::IsNull(true))
    } else if name == "not" {
        Some(Known::Not)
    } else {
        None
    }
}

/// A function of a time.
#[verus_spec(r =>
    ensures
        looked_up(r, 2, name@),
)]
fn time_function(name: &str) -> Option<Known> {
    if name == "now" {
        Some(Known::Now)
    } else if name == "ago" {
        Some(Known::Ago)
    } else if name == "ingestion_time" {
        Some(Known::IngestionTime)
    } else if name == "bin" || name == "floor" {
        Some(Known::Bin)
    } else if name == "format_datetime" {
        Some(Known::FormatDatetime)
    } else if name == "datetime_add" {
        Some(Known::DatetimeAdd)
    } else if name == "datetime_diff" {
        Some(Known::DatetimeDiff)
    } else if name == "datetime_part" || name == "datepart" {
        Some(Known::DatetimePart)
    } else {
        None
    }
}

/// A function that picks one of its values, or rounds one.
#[verus_spec(r =>
    ensures
        looked_up(r, 3, name@),
)]
fn choosing_function(name: &str) -> Option<Known> {
    if name == "case" {
        Some(Known::Case)
    } else if name == "iff" || name == "iif" {
        Some(Known::Iff)
    } else if name == "coalesce" {
        Some(Known::Coalesce)
    } else if name == "column_ifexists" || name == "columnifexists" {
        Some(Known::ColumnIfExists)
    } else if name == "round" {
        Some(Known::Round)
    } else {
        None
    }
}

/// A function that reads the rows before and after.
#[verus_spec(r =>
    ensures
        looked_up(r, 4, name@),
)]
fn window_function(name: &str) -> Option<Known> {
    if name == "row_number" {
        Some(Known::RowNumber)
    } else if name == "prev" {
        Some(Known::Prev)
    } else if name == "next" {
        Some(Known::Next)
    } else if name == "row_cumsum" {
        Some(Known::RowCumsum)
    } else {
        None
    }
}

/// A function of texts.
#[verus_spec(r =>
    ensures
        looked_up(r, 5, name@),
)]
fn text_function(name: &str) -> Option<Known> {
    if name == "strcat" {
        Some(Known::Strcat)
    } else if name == "strcat_delim" {
        Some(Known::StrcatDelim)
    } else if name == "substring" {
        Some(Known::Substring)
    } else if name == "split" {
        Some(Known::Split)
    } else if name == "replace_string" {
        Some(Known::ReplaceString)
    } else if name == "replace_regex" {
        Some(Known::ReplaceRegex)
    } else if name == "replace" {
        Some(Known::Replace)
    } else if name == "trim" {
        Some(Known::Trim(true, true))
    } else if name == "trim_start" {
        Some(Known::Trim(true, false))
    } else if name == "trim_end" {
        Some(Known::Trim(false, true))
    } else if name == "extract" {
        Some(Known::Extract)
    } else if name == "extract_all" || name == "extractall" {
        Some(Known::ExtractAll)
    } else {
        None
    }
}

/// A function of lists and bags.
#[verus_spec(r =>
    ensures
        looked_up(r, 6, name@),
)]
fn list_function(name: &str) -> Option<Known> {
    if name == "array_slice" {
        Some(Known::ArraySlice)
    } else if name == "extract_json" || name == "extractjson" {
        Some(Known::ExtractJson)
    } else if name == "bag_pack" || name == "pack" || name == "pack_dictionary" {
        Some(Known::BagPack)
    } else if name == "pack_array" {
        Some(Known::PackArray)
    } else if name == "range" {
        Some(Known::Range)
    } else {
        None
    }
}

/// `tostring(x)`, `tolong(x)` and their like.
pub(super) fn to_type(profile: &Profile, to: Type, decimal: bool, term: Term, from: Type) -> Term {
    // A whole number does not say whether it fits an `int`.
    if matches!(from, Type::Long) && matches!(to, Type::Int) {
        return made(profile, "conversion", "long::int", vec![given(term)]);
    }
    // A `decimal` of a whole number is written as one: `5`, not `5.0`.
    if decimal && from.is_whole() {
        return term;
    }
    // `toreal` reads `nan`, and `todecimal` gives null of it.
    if decimal && (matches!(from, Type::Str) || from.is_loose()) {
        let text = term.again();
        let number = converted(profile, term, from, to);
        let args = vec![given(text), given(number)];
        return made(profile, "conversion", "text::decimal", args);
    }
    converted(profile, term, from, to)
}

/// `isempty(x)`, negated for `isnotempty(x)`.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), worth_any(w, term, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, term, at, may)
                ==> may_be(w, r, at, empty_may(q, may, ty, negated)),
)]
pub(super) fn is_empty(profile: &Profile, term: Term, ty: Type, negated: bool) -> Predicate {
    // A `guid` has no text that is empty: it is null or it is not.
    let row = match ty {
        Type::Str => "isempty::string",
        Type::Dyn | Type::Unknown => "isempty::dynamic",
        _ => "isempty::other",
    };
    proof! { assert(row@ == empty_row(ty)); }
    asked_of(profile, row, term, negated)
}

/// `isnull(x)`, negated for `isnotnull(x)`.
// unproved(pending #5243): of a string that is neither a column nor a constant, nothing is
// said: `compared::settled` still reads it, and has no contract.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        ty != Type::Str || get(term.formal(), "const"@) is Some ==> forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), worth_any(w, term, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, term, at, may)
                ==> may_be(w, r, at, null_may(q, may, ty, negated)),
)]
pub(super) fn is_null(profile: &Profile, term: Term, ty: Type, negated: bool) -> Predicate {
    let row = match ty {
        Type::Str if is_plain_value(&term) => return never_null(profile, negated),
        Type::Str => return settled(profile, (term, ty), Vec::new(), negated),
        Type::Unknown => "isnull::unknown",
        Type::Dyn => "isnull::dynamic",
        _ => "isnull::other",
    };
    proof! { assert(row@ == null_row(ty)); }
    asked_of(profile, row, term, negated)
}

/// `isnull(s)` of a string, which never is null, whatever it is.
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), null_may(q, may, Type::Str, negated)]
            q.rows == profile.says().rows && asks(q, w, at) ==> may_be(w, r, at, null_may(q, may, Type::Str, negated)),
)]
pub(super) fn never_null(profile: &Profile, negated: bool) -> Predicate {
    let nothing: Vec<Given> = Vec::new();
    proof_decl! { let ghost all = nothing@; }
    let test = test_by(profile, "conversion", "isnull::string", nothing);
    proof! {
        assert(all =~= Seq::empty());
        assert forall|q: Asked, w: World, at: Scope| q.rows == profile.says().rows && #[trigger] asks(q, w, at)
            implies may_be(w, test, at, told_truth(by_row(q, "conversion"@, "isnull::string"@, Seq::empty()))) by {
            assert(all_given(w, at, all, Seq::<Comes>::empty()));
        }
    }
    denied_if(test, negated)
}

/// A test that a row says of one value, negated where asked.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), worth_any(w, term, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, term, at, may)
                ==> may_be(w, r, at, denied_may(told_truth(by_row(q, "conversion"@, row@, seq![may])), negated)),
)]
fn asked_of(profile: &Profile, row: &str, term: Term, negated: bool) -> Predicate {
    proof_decl! { let ghost was = term; }
    let one = vec![given(term)];
    proof_decl! { let ghost all = one@; }
    let test = test_by(profile, "conversion", row, one);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), worth_any(w, was, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, was, at, may)
                implies may_be(w, test, at, told_truth(by_row(q, "conversion"@, row@, seq![may]))) by {
            assert(all_given(w, at, all, seq![may]));
        }
    }
    denied_if(test, negated)
}

/// A test, or that it is not so.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, may: May|
            #[trigger] may_be(w, test, at, may) ==> may_be(w, r, at, denied_may(may, negated)),
)]
fn denied_if(test: Predicate, negated: bool) -> Predicate {
    if !negated {
        return test;
    }
    proof_decl! { let ghost was = test; }
    let r = Predicate::not(test);
    proof! {
        assert forall|w: World, at: Scope, may: May| #[trigger] may_be(w, was, at, may) implies may_be(w, r, at, denied_may(may, true)) by {
            lemma_not_may_be(w, r, was, at, may);
        }
    }
    r
}

/// The first value whose test is true, all of one type.
// unproved(pending #5243): its type is the left fold of `Type::or` over the values
// (`any_type`), where the meaning's `case_type` folds from the right: a `case` of a text, a
// number and a `dynamic`, which Kusto refuses, is a text here and unknown there. So
// `chosen_values::fits_case` asks that they agree.
#[verus_spec(r =>
    requires
        types@.len() == cases@.len() + 1,
        forall|i: int| 0 <= i < cases@.len() ==> plainly((#[trigger] cases@[i]).1.formal()),
        plainly(other.formal()),
    ensures
        plainly(r.0.formal()),
        no_constant(r.0.formal()),
        r.1 == chosen_type(types@),
        forall|q: Asked, w: World, at: Scope, whens: Seq<May>, vals: Seq<Comes>|
            #![trigger asks(q, w, at), cases_worth(w, at, cases@, other, whens, vals)]
            q.rows == profile.says().rows && asks(q, w, at) && cases_worth(w, at, cases@, other, whens, vals)
                && (is_texts(types@) ==> texts_unsettled(cases@, other, types@)) ==> worth_any(
                w,
                r.0,
                at,
                chosen_of(said_cases(q, whens, vals, types@), Some(said_at(q, vals, types@, whens.len() as int))),
            ),
)]
pub(super) fn chosen(
    profile: &Profile,
    cases: Vec<(Predicate, Term)>,
    other: Term,
    types: &[Type],
) -> (Term, Type) {
    proof_decl! { let ghost (all, last, rows) = (cases@, other, profile.says().rows); }
    // Beside a string, a dynamic value is its text.
    if has_type(types, Type::Str) && has_type(types, Type::Dyn) {
        let mut texts: Vec<(Predicate, Term)> = Vec::with_capacity(cases.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == all,
                types@.len() == all.len() + 1,
                rows == profile.says().rows,
                forall|i: int| 0 <= i < all.len() ==> plainly((#[trigger] all[i]).1.formal()),
                texts@.len() == iter.index(),
                forall|i: int| 0 <= i < texts@.len() ==> (#[trigger] texts@[i]).0 == all[i].0
                    && is_text_of(rows, all[i].1, types@[i], texts@[i].1),
        ))]
        for (when, then) in cases {
            proof! { assert((when, then) == all[iter.index() as int]); }
            let number = texts.len();
            texts.push((when, text_of_dynamic(profile, then, types, number)));
        }
        let number = texts.len();
        let other = text_of_dynamic(profile, other, types, number);
        proof_decl! { let ghost (made, end) = (texts@, other); }
        let r = Term::choose(texts, Some(other));
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whens: Seq<May>, vals: Seq<Comes>|
                #![trigger asks(q, w, at), cases_worth(w, at, all, last, whens, vals)]
                q.rows == rows && asks(q, w, at) && cases_worth(w, at, all, last, whens, vals)
                    && texts_unsettled(all, last, types@) implies worth_any(
                w,
                r,
                at,
                chosen_of(said_cases(q, whens, vals, types@), Some(said_at(q, vals, types@, whens.len() as int))),
            ) by {
                lemma_texts_chosen(q, w, at, r, all, last, made, end, types@, whens, vals);
            }
        }
        (r, Type::Str)
    } else {
        let ty = match Type::one_of(types) {
            Some(ty) => ty,
            None => Type::Dyn,
        };
        let r = Term::choose(cases, Some(other));
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whens: Seq<May>, vals: Seq<Comes>|
                #![trigger asks(q, w, at), cases_worth(w, at, all, last, whens, vals)]
                q.rows == rows && asks(q, w, at) && cases_worth(w, at, all, last, whens, vals) implies worth_any(
                w,
                r,
                at,
                chosen_of(said_cases(q, whens, vals, types@), Some(said_at(q, vals, types@, whens.len() as int))),
            ) by {
                lemma_choose_worth_any(
                    w,
                    r,
                    all,
                    Some(last),
                    at,
                    said_cases(q, whens, vals, types@),
                    Some(said_at(q, vals, types@, whens.len() as int)),
                );
            }
        }
        (r, ty)
    }
}

verus! {

/// Whether a term is what a value of this type is beside a text: a `dynamic` as its text.
spec fn is_text_of(rows: RowsSay, of: Term, ty: Type, r: Term) -> bool {
    if ty == Type::Dyn {
        is_converted(rows, of, Type::Dyn, Type::Str, r)
    } else {
        r == of
    }
}

/// A choice of texts comes to what its cases choose.
proof fn lemma_texts_chosen(
    q: Asked,
    w: World,
    at: Scope,
    r: Term,
    cases: Seq<(Predicate, Term)>,
    other: Term,
    made: Seq<(Predicate, Term)>,
    end: Term,
    types: Seq<Type>,
    whens: Seq<May>,
    vals: Seq<Comes>,
)
    requires
        asks(q, w, at),
        is_texts(types),
        types.len() == cases.len() + 1,
        cases_worth(w, at, cases, other, whens, vals),
        texts_unsettled(cases, other, types),
        made.len() == cases.len(),
        forall|i: int|
            0 <= i < made.len() ==> (#[trigger] made[i]).0 == cases[i].0 && is_text_of(
                q.rows,
                cases[i].1,
                types[i],
                made[i].1,
            ),
        is_text_of(q.rows, other, types[cases.len() as int], end),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o)
                && crate::made::cases_say(made, ps) && (o matches Some(y) && says_term(
                end.formal(),
                *y,
            ))),
    ensures
        worth_any(
            w,
            r,
            at,
            chosen_of(
                said_cases(q, whens, vals, types),
                Some(said_at(q, vals, types, whens.len() as int)),
            ),
        ),
{
    let said = said_cases(q, whens, vals, types);
    let last = said_at(q, vals, types, whens.len() as int);
    assert forall|i: int| 0 <= i < made.len() implies may_be(
        w,
        (#[trigger] made[i]).0,
        at,
        said[i].0,
    ) && worth_any(w, made[i].1, at, said[i].1) by {
        assert(may_be(w, cases[i].0, at, whens[i]));
        assert(worth_any(w, cases[i].1, at, vals[i]));
    }
    assert(worth_any(w, end, at, last));
    lemma_choose_worth_any(w, r, made, Some(end), at, said, Some(last));
}

} // verus!

/// Whether a type is among these.
#[verus_spec(r =>
    ensures
        r == has_of(types@, of),
)]
fn has_type(types: &[Type], of: Type) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= types@.len(),
            forall|k: int| 0 <= k < i ==> types@[k] != of,
        decreases types@.len() - i,
    ))]
    while i < types.len() {
        if types[i].is(of) {
            return true;
        }
        i += 1;
    }
    false
}

/// The value with a number as its text, where it is dynamic.
#[verus_spec(r =>
    requires
        number < types@.len(),
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        is_text_of(profile.says().rows, of, types@[number as int], r),
)]
fn text_of_dynamic(profile: &Profile, of: Term, types: &[Type], number: usize) -> Term {
    if number < types.len() && matches!(types[number], Type::Dyn) {
        converted(profile, of, Type::Dyn, Type::Str)
    } else {
        of
    }
}

/// A value, or another where it is null.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, u: Value|
            #![trigger worth_any(w, of, at, just(v)), worth_any(w, rest, at, just(u))]
            worth_any(w, of, at, just(v)) && worth_any(w, rest, at, just(u)) ==> worth_any(w, r, at, just(if v is Missing { u } else { v })),
)]
pub(super) fn or_else(of: Term, rest: Term) -> Term {
    proof_decl! { let ghost (a, b) = (of, rest); }
    let args = vec![of, rest];
    proof_decl! { let ghost given = args@; }
    let r = Term::call("coalesce", args);
    proof! {
        assert(given =~= seq![a, b]);
        lemma_made_coalesce(r, given);
        assert forall|w: World, at: Scope, v: Value, u: Value|
            #![trigger worth_any(w, a, at, just(v)), worth_any(w, b, at, just(u))]
            worth_any(w, a, at, just(v)) && worth_any(w, b, at, just(u)) implies worth_any(w, r, at, just(if v is Missing { u } else { v })) by {
            lemma_or_else(w, r, a, b, at, v, u);
        }
    }
    r
}

/// A value, or none where it is the empty text, which `min` passes over.
#[verus_spec(r =>
    ensures
        passes_over(r, of),
)]
pub(super) fn unless_empty(of: Term) -> Term {
    proof_decl! { let ghost a = of; }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let named = Term::call("coalesce", args);
    proof_decl! { let ghost first = named; }
    let r = named.with("empty", true);
    proof! {
        assert(given =~= seq![a]);
        lemma_made_coalesce_empty(first, r, given);
        assert forall|w: World, at: Scope, may: Comes| #[trigger] worth_any(w, a, at, may)
            implies worth_any(w, r, at, without_empty(may)) by {
            lemma_passes_over(w, r, a, at, may);
        }
    }
    r
}

/// `coalesce(a, b)`: an empty text is skipped too, of a string and of a dynamic
/// value alike, and is what is left if all are.
///
/// A choice of two or more values of which one may be of several types is written as
/// `coalesce` of all but the last, that skips texts of nothing, and the last. Where the type
/// is a text, such a value is first its text, as the meaning has it (`taken`): `tostring` of
/// null is "", and a text is never null.
#[verus_spec(r =>
    requires
        terms@.len() == types@.len(),
        forall|i: int| 0 <= i < terms@.len() ==> plainly((#[trigger] terms@[i]).formal()),
    ensures
        types@.len() == 0 ==> r is None,
        types@.len() > 0 ==> r is Some,
        r matches Some((x, ty)) ==> {
            &&& ty == any_type(types@)
            &&& plainly(x.formal())
            &&& no_constant(x.formal())
            &&& is_mixed(types@, ty) && types@.len() >= 2 ==> forall|q: Asked, w: World, at: Scope, may: Seq<Comes>|
                #![trigger asks(q, w, at), all_worth(w, terms@, at, may)]
                q.rows == profile.says().rows && asks(q, w, at) && all_worth(w, terms@, at, may)
                    && (ty == Type::Str ==> loose_unsettled(terms@, types@)) ==> worth_any(
                    w,
                    x,
                    at,
                    first_of(said_args(q, may, types@, ty)),
                )
            &&& forall|q: Asked, w: World, at: Scope, may: Seq<Comes>|
                #![trigger asks(q, w, at), all_worth(w, terms@, at, may)]
                asks(q, w, at) && all_worth(w, terms@, at, may) && as_they_are(
                    q,
                    may,
                    types@,
                    ty,
                ) && coalesce_shape(types@, ty, may) ==> worth_any(
                    w,
                    x,
                    at,
                    of_all(arguments_taken(q, may, types@, ty), |v: Seq<Value>| first_present(v)),
                )
        },
)]
pub(super) fn coalesced(
    profile: &Profile,
    terms: Vec<Term>,
    types: &[Type],
) -> Option<(Term, Type)> {
    let ty = Type::one_of(types)?;
    proof_decl! { let ghost all = terms@; }
    let dynamic = has_type(types, Type::Dyn);
    let unknown = has_type(types, Type::Unknown);
    let mixed = ty.is_loose() || dynamic || unknown;
    proof! { assert(mixed == is_mixed(types@, ty)); }
    if matches!(ty, Type::Str) && !mixed {
        let named = Term::call("coalesce", terms);
        proof_decl! { let ghost call_of_all = named; }
        let first = named.with("empty", true);
        proof_decl! { let ghost skipping = first; }
        let blank = Term::text("");
        proof_decl! { let ghost nothing = blank; }
        let both = vec![first, blank];
        proof_decl! { let ghost given = both@; }
        let x = Term::call("coalesce", both);
        proof! {
            assert(given =~= seq![skipping, nothing]);
            lemma_made_coalesce_empty(call_of_all, skipping, all);
            lemma_made_coalesce(x, given);
            lemma_call_is_no_constant(x, "coalesce"@, each_written(given));
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|q: Asked, w: World, at: Scope, may: Seq<Comes>|
                #![trigger asks(q, w, at), all_worth(w, all, at, may)]
                asks(q, w, at) && all_worth(w, all, at, may) && as_they_are(q, may, types@, ty)
                    && coalesce_shape(types@, ty, may) implies worth_any(
                w,
                x,
                at,
                of_all(arguments_taken(q, may, types@, ty), |v: Seq<Value>| first_present(v)),
            ) by {
                lemma_coalesce_blank(w, q, x, skipping, nothing, all, at, may, types@, ty);
            }
        }
        return Some((x, ty));
    }
    if !mixed || terms.len() < 2 {
        let x = Term::call("coalesce", terms);
        proof! {
            lemma_made_coalesce(x, all);
            lemma_call_is_no_constant(x, "coalesce"@, each_written(all));
            assert forall|q: Asked, w: World, at: Scope, may: Seq<Comes>|
                #![trigger asks(q, w, at), all_worth(w, all, at, may)]
                asks(q, w, at) && all_worth(w, all, at, may) && as_they_are(q, may, types@, ty)
                    && coalesce_shape(types@, ty, may) implies worth_any(
                w,
                x,
                at,
                of_all(arguments_taken(q, may, types@, ty), |v: Seq<Value>| first_present(v)),
            ) by {
                lemma_coalesce_plain(w, q, x, all, at, may, types@, ty);
            }
        }
        return Some((x, ty));
    }
    // Of a text, a `dynamic` value or a column of no known type is its text.
    let terms = if matches!(ty, Type::Str) {
        texts_of(profile, terms, types)
    } else {
        terms
    };
    // Where all are empty or null, a dynamic value gives its last as it is. Each
    // is written once: a `coalesce` in a `coalesce` would else double at each.
    proof_decl! { let ghost taken_as = terms@; }
    let mut first = terms;
    let last = first.pop()?;
    proof_decl! { let ghost (init, end) = (first@, last); }
    let named = Term::call("coalesce", first);
    proof_decl! { let ghost call_of_all = named; }
    let first = named.with("empty", true);
    proof_decl! { let ghost skipping = first; }
    let both = vec![first, last];
    proof_decl! { let ghost given = both@; }
    let x = Term::call("coalesce", both);
    proof! {
        assert(given =~= seq![skipping, end]);
        assert(taken_as =~= init.push(end));
        lemma_made_coalesce_empty(call_of_all, skipping, init);
        lemma_made_coalesce(x, given);
        lemma_call_is_no_constant(x, "coalesce"@, each_written(given));
        assert forall|q: Asked, w: World, at: Scope, may: Seq<Comes>|
            #![trigger asks(q, w, at), all_worth(w, all, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && all_worth(w, all, at, may)
                && (ty == Type::Str ==> loose_unsettled(all, types@)) implies worth_any(
            w,
            x,
            at,
            first_of(said_args(q, may, types@, ty)),
        ) by {
            let said = said_args(q, may, types@, ty);
            assert forall|i: int| 0 <= i < taken_as.len() implies worth_any(w, #[trigger] taken_as[i], at, said[i]) by {
                assert(worth_any(w, all[i], at, may[i]));
            }
            lemma_coalesce_last(w, x, skipping, init, end, at, said);
        }
    }
    Some((x, ty))
}

verus! {

/// Whether none of those that may be of several types is a constant.
pub(super) open spec fn loose_unsettled(terms: Seq<Term>, types: Seq<Type>) -> bool {
    forall|i: int|
        0 <= i < terms.len() && loose(types[i]) ==> constant_in(#[trigger] terms[i]) is None
}

/// Whether a term is a value as a text, where it may be of several types.
spec fn is_text_told(rows: RowsSay, of: Term, ty: Type, r: Term) -> bool {
    if loose(ty) {
        is_converted(rows, of, ty, Type::Str, r)
    } else {
        r == of
    }
}

/// The first that is neither null nor "" of some values, or the last: what `coalesce` of all
/// but the last keeps, or the last where it keeps none.
proof fn lemma_first_or_last(values: Seq<Value>, last: Value)
    ensures
        first_present(values.push(last)) == (if kept_first(values, true) is Missing {
            last
        } else {
            kept_first(values, true)
        }),
    decreases values.len(),
{
    let all = values.push(last);
    if values.len() == 0 {
        assert(values =~= Seq::<Value>::empty());
        lemma_kept_of_none(true);
    } else {
        lemma_kept_step(values, true);
        assert(all[0] == values[0]);
        assert(all.drop_first() =~= values.drop_first().push(last));
        lemma_first_or_last(values.drop_first(), last);
    }
}

/// `coalesce` of two values is the first where it is there, else the second.
proof fn lemma_one_or_other(a: Value, b: Value)
    ensures
        kept_first(seq![a, b], false) == (if a is Missing {
            b
        } else {
            a
        }),
{
    let both = seq![a, b];
    lemma_kept_step(both, false);
    assert(both.drop_first() =~= seq![b]);
    lemma_kept_step(seq![b], false);
    assert(seq![b].drop_first() =~= Seq::<Value>::empty());
    lemma_kept_of_none(false);
}

/// The outcomes of some parts in order, by those of all but the last.
proof fn lemma_in_order_push(fates: Seq<Fate<Value>>, last: Fate<Value>)
    ensures
        in_order(fates.push(last)) == (match both(in_order(fates), last) {
            Err(stop) => Err::<Seq<Value>, Stop>(stop),
            Ok((done, v)) => Ok(done.push(v)),
        }),
{
    let all = fates.push(last);
    let (f, g) = (|i: int| all[i], |i: int| fates[i]);
    lemma_same_each(fates.len(), f, g);
    assert(f(fates.len() as int) == last);
}

/// Of parts that are the same, the outcomes in order are.
proof fn lemma_same_each(n: nat, f: spec_fn(int) -> Fate<Value>, g: spec_fn(int) -> Fate<Value>)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        each_of(n, f) == each_of(n, g),
    decreases n,
{
    if n > 0 {
        lemma_same_each((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// `coalesce` of what skips texts of nothing and the last value comes to the first of all that
/// is neither null nor "", else to the last as it is.
proof fn lemma_coalesce_last(
    w: World,
    x: Term,
    skipping: Term,
    init: Seq<Term>,
    last: Term,
    at: Scope,
    may: Seq<Comes>,
)
    requires
        may.len() == init.len() + 1,
        forall|i: int|
            0 <= i < may.len() ==> worth_any(w, #[trigger] init.push(last)[i], at, may[i]),
        made_call(skipping, coalescing(true), init),
        made_call(x, coalescing(false), seq![skipping, last]),
    ensures
        worth_any(w, x, at, first_of(may)),
{
    let (first_f, next_f) = (coalescing(true), coalescing(false));
    let before = may.drop_last();
    let more = first_of(may);
    let skipped = of_each(before, called(w.env, first_f, false));
    assert forall|i: int| 0 <= i < init.len() implies worth_any(
        w,
        #[trigger] init[i],
        at,
        before[i],
    ) by {
        assert(init.push(last)[i] == init[i]);
    }
    lemma_comes_through(w, skipping, first_f, init, at, before, skipped);
    assert(init.push(last)[init.len() as int] == last);
    let parts = seq![skipped, may.last()];
    let given = seq![skipping, last];
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, next_f, false))(out) implies more(out) by {
        let fates2 = choose|fates2: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates2) && out == match in_order(fates2) {
                Ok(values) => called(w.env, next_f, false)(values),
                Err(stop) => Err(stop),
            };
        lemma_two(fates2);
        assert(parts[0](fates2[0]) && parts[1](fates2[1]));
        let fates1 = choose|fates1: Seq<Fate<Value>>| #[trigger]
            drawn(before, fates1) && fates2[0] == match in_order(fates1) {
                Ok(values) => called(w.env, first_f, false)(values),
                Err(stop) => Err(stop),
            };
        let fates = fates1.push(fates2[1]);
        assert(drawn(may, fates)) by {
            assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
                if i < before.len() {
                    assert(before[i](fates1[i]));
                }
            }
        }
        lemma_in_order_push(fates1, fates2[1]);
        if let Ok(values) = in_order(fates1) {
            lemma_coalesced_value(w.env, values, true);
            let kept = kept_first(values, true);
            if let Ok(end) = fates2[1] {
                lemma_coalesced_value(w.env, seq![kept, end], false);
                lemma_one_or_other(kept, end);
                lemma_first_or_last(values, end);
            }
        }
    }
    assert forall|i: int| 0 <= i < given.len() implies worth_any(
        w,
        #[trigger] given[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, next_f, given, at, parts, more);
}

} // verus!

/// The terms, those that a `dynamic` value or a column of no known type may be
/// as texts.
#[verus_spec(r =>
    requires
        terms@.len() == types@.len(),
        forall|i: int| 0 <= i < terms@.len() ==> plainly((#[trigger] terms@[i]).formal()),
    ensures
        r@.len() == terms@.len(),
        forall|i: int| 0 <= i < r@.len() ==> plainly((#[trigger] r@[i]).formal())
            && is_text_told(profile.says().rows, terms@[i], types@[i], r@[i]),
)]
fn texts_of(profile: &Profile, terms: Vec<Term>, types: &[Type]) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::with_capacity(terms.len());
    proof_decl! { let ghost all = terms@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            all.len() == types@.len(),
            forall|i: int| 0 <= i < all.len() ==> plainly((#[trigger] all[i]).formal()),
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> plainly((#[trigger] out@[i]).formal())
                && is_text_told(profile.says().rows, all[i], types@[i], out@[i]),
    ))]
    for term in terms {
        proof! { assert(term == all[iter.index() as int]); }
        let ty = types[out.len()];
        if matches!(ty, Type::Dyn | Type::Unknown) {
            out.push(converted(profile, term, ty, Type::Str));
        } else {
            out.push(term);
        }
    }
    out
}

/// The text of a value that nothing here writes as Kusto does, a box.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
)]
pub(super) fn untold_text(of: Term) -> Term {
    not_lowered("tostring", vec![of])
}

/// A box for a call whose arguments are read already.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
)]
pub(super) fn not_lowered(name: &str, args: Vec<Term>) -> Term {
    let mut of = Vec::with_capacity(args.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            true,
    ))]
    for arg in args {
        of.push(Argument::Of(arg));
    }
    Term::boxed(Boxed::new(name, Why::Unsupported, of))
}

/// `bin(x, w)` and `floor(x, w)`. What is said of it is of values and widths that
/// [`has_bins`] names. Of the others: a `dynamic` value is converted to the width's type
/// here and read by `bin::unknown` in the meaning, and a real width below zero is a box here
/// and a row there.
#[verus_spec(r =>
    requires
        plainly(value.0.formal()),
        plainly(width.0.formal()),
    ensures
        plainly(r.0.formal()),
        has_bins(value.1, width.1, constant_in(width.0)) ==> {
            &&& r.1 == binned_type(seq![value.1, width.1])
            &&& no_constant(r.0.formal())
            &&& forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
                #![trigger asks(q, w, at), worth_any(w, value.0, at, a), worth_any(w, width.0, at, b)]
                q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, value.0, at, a)
                    && worth_any(w, width.0, at, b) ==> worth_any(
                    w,
                    r.0,
                    at,
                    bins_of(q, value.1, a, b, constant_in(width.0)->0),
                )
        },
)]
pub(super) fn binned(
    profile: &Profile,
    name: &str,
    value: (Term, Type),
    width: (Term, Type),
) -> (Term, Type) {
    proof_decl! { let ghost (v, wide) = (value, width); }
    let (value, ty) = value;
    let (width, width_ty) = width;
    proof! {
        if has_bins(v.1, wide.1, constant_in(wide.0)) {
            lemma_a_width(wide.0);
        }
    }
    let (value, ty) = if matches!(ty, Type::Dyn) {
        (converted(profile, value, ty, width_ty), width_ty)
    } else {
        (value, ty)
    };
    // By a real width, the bin of a whole number is a real, and of two `int`s a long.
    let ty = if ty.is_whole() && matches!(width_ty, Type::Real) {
        Type::Real
    } else if ty.is_whole() && width_ty.is_whole() {
        Type::Long
    } else {
        ty
    };
    // A text is no width: Kusto refuses it. It takes a time, which no term
    // holds as one. Below zero Kusto rounds up, where a module gives null.
    if matches!(width_ty, Type::Str | Type::Bool | Type::Time)
        || is_no_width(&width)
        || is_below_zero(&width)
        || (matches!(ty, Type::Span) && is_length_below_zero(&width))
    {
        return (not_lowered(name, vec![value, width]), ty);
    }
    let unknown = matches!(ty, Type::Unknown) && matches!(width_ty, Type::Span);
    // A module's week starts at the epoch, a Thursday, and Kusto's counts
    // from the year 1.
    if unknown || matches!(ty, Type::Time) {
        let Some(origin) = first_bin(&width) else {
            return (not_lowered(name, vec![value, width]), ty);
        };
        let row = if unknown {
            "bin::unknown"
        } else {
            "bin::datetime"
        };
        proof_decl! { let ghost start = origin; }
        let args = vec![given(value), given(width), given(origin)];
        proof_decl! { let ghost all = args@; }
        let r = computed(profile, "function", row, args);
        proof! {
            if has_bins(v.1, wide.1, constant_in(wide.0)) {
                lemma_binned_time(profile.says().rows, v, wide, start, all, r);
            }
        }
        return (r, ty);
    }
    let args = vec![given(value), given(width)];
    proof_decl! { let ghost all = args@; }
    let r = computed(profile, "function", "bin::other", args);
    proof! {
        if has_bins(v.1, wide.1, constant_in(wide.0)) {
            lemma_binned_other(profile.says().rows, v, wide, all, r);
        }
    }
    (r, ty)
}

/// Whether a term is a constant number below zero. Of a whole number that 64
/// bits do not hold (a `Huge` constant) it says no, and nothing is said of it.
#[verus_spec(r =>
    ensures
        r ==> (match get(of.formal(), "const"@) {
            Some(formal::Json::Int(n)) => n < 0,
            Some(formal::Json::Real(bits)) => real_below_zero(bits),
            _ => false,
        }),
        (of.const_member() matches Some(v) && ((v.kind matches Is::Int(n) && n < 0)
            || (v.kind matches Is::Real(bits) && real_below_zero(bits)))) ==> r,
)]
fn is_below_zero(of: &Term) -> bool {
    match of.as_constant() {
        Some((value, _)) => match value.kind {
            Is::Int(n) => n < 0,
            Is::Real(bits) => is_real_below_zero(bits),
            _ => false,
        },
        None => false,
    }
}

/// Whether the bits of a real number are one below zero: a double with its sign
/// set that is neither zero nor no number. Without its sign a double's bits are
/// in the order of its size, and those above infinity's are no number.
#[verus_spec(r =>
    ensures
        r == real_below_zero(bits),
)]
fn is_real_below_zero(bits: u64) -> bool {
    let size = bits & 0x7fff_ffff_ffff_ffff;
    proof! {
        assert((bits != size) == (bits >= 0x8000_0000_0000_0000u64)) by (bit_vector)
            requires
                size == bits & 0x7fff_ffff_ffff_ffffu64,
        ;
    }
    bits != size && 0 < size && size <= 0x7ff0_0000_0000_0000
}

/// Whether a term is a constant list or null.
#[verus_spec(r =>
    ensures
        r == (match get(of.formal(), "const"@) {
            Some(formal::Json::List(_)) | Some(formal::Json::Null) => true,
            _ => false,
        }),
)]
fn is_no_width(of: &Term) -> bool {
    match of.as_constant() {
        Some((value, _)) => is_list_or_null(value),
        None => false,
    }
}

/// Whether a value is a list or a null.
#[verus_spec(r =>
    ensures
        r == (json(*of) is List || json(*of) is Null),
)]
fn is_list_or_null(of: &Json) -> bool {
    matches!(of.kind, Is::List(_) | Is::Null)
}

/// Whether a term is a constant length of time below zero.
#[verus_spec(r =>
    ensures
        r == (constant_in(*of) matches Some(Value::Duration(k)) && k < 0),
)]
fn is_length_below_zero(of: &Term) -> bool {
    matches!(length_of(of), Some(k) if k < 0)
}

/// The length of time that a term writes, where it is one.
#[verus_spec(r =>
    ensures
        match r {
            Some(k) => constant_in(*of) == Some(Value::Duration(k as int)),
            None => !(constant_in(*of) matches Some(Value::Duration(_))),
        },
)]
pub(super) fn length_of(of: &Term) -> Option<i64> {
    proof! {
        reveal(form::constant);
        reveal_strlit("duration");
        reveal_strlit("time");
        reveal_strlit("ip");
        reveal_strlit("real");
    }
    match of.as_constant() {
        Some((value, Some(kind))) => match &value.kind {
            Is::Str(text) if kind == "duration" => nanoseconds_of(text),
            _ => None,
        },
        _ => None,
    }
}

/// The start of one bin of a width that Kusto counts from the year 1, the one
/// nearest before the epoch.
#[verus_spec(r =>
    ensures
        r matches Some(x) ==> plainly(x.formal()),
        constant_in(*width) matches Some(k) ==> (k is Duration && k->Duration_0 > 0) ==> (
            r matches Some(x) && is_a_start(x, k)),
)]
fn first_bin(width: &Term) -> Option<Term> {
    proof_decl! { let ghost asked = constant_in(*width); }
    let width = length_of(width)?;
    if width == 0 || width == i64::MIN {
        return None;
    }
    let past = past_the_year_one(if width < 0 { -width } else { width });
    let at = Constant::Time(-past);
    proof_decl! { let ghost written = at; }
    let r = Term::constant(at);
    proof! {
        let (k, start) = (width as int, -past as int);
        assert forall|w: World, at: Scope| #[trigger] worth_any(w, r, at, just(Value::Time(start))) by {
            lemma_constant_worth_any(w, written, r, at);
        }
        assert(is_time(r, start));
        if k > 0 {
            lemma_a_start(k, past as int);
            assert(asked == Some(Value::Duration(k)));
            assert(starts_a_bin(start, asked->0) && is_time(r, start));
            assert(is_a_start(r, asked->0));
        }
    }
    Some(r)
}

/// How far the epoch is past the last start of a bin of a width.
#[verus_spec(r =>
    requires
        width > 0,
    ensures
        0 <= r < width,
        r == 62_135_596_800_000_000_000int % (width as int),
)]
#[expect(
    clippy::cast_sign_loss,
    clippy::cast_possible_truncation,
    reason = "it is above 0, and the rest is less than the width"
)]
const fn past_the_year_one(width: i64) -> i64 {
    /// From the start of the year 1 to the epoch: 719,162 days.
    const PAST: u128 = 62_135_596_800_000_000_000;
    (PAST % (width as u128)) as i64
}

/// `column_ifexists(name, other)` of a table that may have the column or not.
pub(super) fn either_column(
    profile: &Profile,
    name: &str,
    side: Option<&'static str>,
    other: Term,
) -> Term {
    let why = profile.unknown("column-exists");
    Term::open(&why, Term::field(name, side), other)
}

/// How many rows before or after: a module's offset is 1 at least.
pub(super) fn offset_of(number: Option<i64>) -> Option<u32> {
    let n = narrowed(number?)?;
    if n > 0 { Some(n) } else { None }
}

/// A number as one of 32 bits.
fn narrowed(number: i64) -> Option<u32> {
    u32::try_from(number).ok()
}

/// Adds a column that is computed over the rows in their order, and gives it.
/// `running` says that it reads the rows up to its own and no later one.
pub(super) fn window(
    windows: &mut Vec<(String, Aggregate, bool)>,
    agg: Agg,
    running: bool,
) -> Term {
    let column = numbered("window", windows.len() + 1);
    let value = Term::field(&column, None);
    let of = Aggregate::new(&column, agg);
    windows.push((column, of, running));
    value
}

/// The value of the row before or after.
pub(super) fn neighbour(before: bool, of: Term, offset: u32) -> Agg {
    if before {
        Agg::Lag(of, offset)
    } else {
        Agg::Lead(of, offset)
    }
}

/// `prev(x, n, y)`: y where there is no such row, which is not where the row
/// has no x. Whether there is one is asked of the row's number.
pub(super) fn beyond(
    windows: &mut Vec<(String, Aggregate, bool)>,
    before: bool,
    value: Term,
    offset: u32,
    other: Term,
) -> Term {
    let value = window(windows, neighbour(before, value, offset), false);
    let yes = Term::constant(Constant::Bool(true));
    let there = window(windows, neighbour(before, yes, offset), false);
    let found = Predicate::present(there);
    Term::choose(vec![(found, value)], Some(other))
}

/// The seconds of a unit of time.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> 0 < n <= 604_800 && period_size(unit@) == Some(n * second()),
)]
fn seconds(unit: &str) -> Option<i64> {
    proof! {
        reveal_strlit("nanosecond");
        reveal_strlit("microsecond");
        reveal_strlit("millisecond");
        reveal_strlit("second");
        reveal_strlit("minute");
        reveal_strlit("hour");
        reveal_strlit("day");
        reveal_strlit("week");
    }
    if unit == "second" {
        Some(1)
    } else if unit == "minute" {
        Some(60)
    } else if unit == "hour" {
        Some(3600)
    } else if unit == "day" {
        Some(86_400)
    } else if unit == "week" {
        Some(604_800)
    } else {
        None
    }
}

/// A length of so many seconds.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        i64::MIN <= seconds * 1_000_000_000 <= i64::MAX ==> forall|w: World, at: Scope| #[trigger]
            worth_any(w, r, at, just(Value::Duration(seconds * second()))),
)]
fn length(seconds: i64) -> Term {
    let of = Constant::Duration(Duration::seconds(seconds));
    proof_decl! { let ghost written = of; }
    let r = Term::constant(of);
    proof! {
        if i64::MIN <= seconds * 1_000_000_000 <= i64::MAX {
            assert forall|w: World, at: Scope| #[trigger]
                worth_any(w, r, at, just(Value::Duration(seconds * second()))) by {
                lemma_constant_worth_any(w, written, r, at);
            }
        }
    }
    r
}

/// `datetime_add(unit, n, t)`. A number that the query writes has to fit as a
/// length in nanoseconds, and one that it computes has to give a value. The
/// period is read in any letter case (Microsoft's page writes `Day`), and the
/// contract says what it comes to as `lowered(p)`.
#[verus_spec(r =>
    requires
        plainly(number.formal()),
    ensures
        r matches Some(x) ==> plainly(x.formal()) && (constant_text(*unit) matches Some(p) && {
            &&& constant_int(number) matches Some(n) ==> (fits_length(p, n) && forall|
                w: World,
                at: Scope,
                time: Comes,
            | #[trigger]
                worth_any(w, of, at, time) ==> worth_any(
                    w,
                    x,
                    at,
                    of_time(time, |t: int| moved(lowered(p), n, t)),
                ))
            &&& constant_int(number) is None ==> forall|w: World, at: Scope, time: Comes, by: Comes|
                #![trigger worth_any(w, of, at, time), worth_any(w, number, at, by)]
                worth_any(w, of, at, time) && worth_any(w, number, at, by) && (forall|
                    f: Fate<Value>,
                | #[trigger]
                    by(f) ==> (f matches Ok(k) && (whole(k) matches Some(n) ==> fits_length(p, n))))
                    ==> worth_any(w, x, at, added(by, time, lowered(p)))
        }),
)]
pub(super) fn date_added(unit: &Term, number: Term, of: Term) -> Option<Term> {
    proof_decl! { let ghost written = *unit; }
    let unit = lowercased(text_of(unit)?);
    let one = seconds(&unit)?;
    proof_decl! {
        let ghost lower = unit@;
        let ghost (from, k) = (of, number);
        let ghost mut factors_size = number;
        let ghost mut settled = false;
    }
    let by = match whole_of(&number) {
        Some(n) => {
            let many = one.checked_mul(n)?;
            // A length is held in nanoseconds: about 292 years of them.
            let _nanos = many.checked_mul(1_000_000_000)?;
            proof! {
                assert(n as int * (one as int * second()) == _nanos as int) by (nonlinear_arith)
                    requires
                        many as int == one as int * n as int,
                        _nanos as int == many as int * 1_000_000_000,
                        second() == 1_000_000_000,
                ;
                settled = constant_int(k) == Some(n as int) && fits(n as int * (one as int * second()));
            }
            length(many)
        }
        None => {
            let size = length(one);
            proof! { factors_size = size; settled = constant_int(k) is None; }
            let factors = vec![size, number];
            proof_decl! { let ghost given = factors@; }
            let by = Term::call("multiply", factors);
            proof! {
                assert(given =~= seq![factors_size, k]);
                lemma_made_multiply(by, given);
            }
            by
        }
    };
    proof_decl! { let ghost moved_by = by; }
    let both = vec![of, by];
    proof_decl! { let ghost given = both@; }
    let x = Term::call("add", both);
    proof! {
        let p = constant_text(written)->0;
        let size = one * second();
        let pl = lowered(p);
        assert(given =~= seq![from, moved_by]);
        lemma_made_add(x, given);
        assert(pl == lower);
        assert(period_size(pl) == Some(size));
        assert(settled);
        if constant_int(k) is Some {
            let n = constant_int(k)->0;
            assert(fits_length(p, n)) by {
            }
            assert forall|w: World, at: Scope, time: Comes|
                #[trigger] worth_any(w, from, at, time)
                    implies worth_any(w, x, at, of_time(time, |t: int| moved(pl, n, t))) by {
                assert(n * size == one * n * second()) by (nonlinear_arith)
                    requires
                        size == one * second(),
                ;
                assert(worth_any(w, moved_by, at, just(Value::Duration(n * size))));
                lemma_moved_by(w, x, from, moved_by, at, time, pl, n, size);
            }
        } else {
            assert forall|w: World, at: Scope, time: Comes, by: Comes|
                #![trigger worth_any(w, from, at, time), worth_any(w, k, at, by)]
                worth_any(w, from, at, time) && worth_any(w, k, at, by) && (forall|
                    f: Fate<Value>,
                | #[trigger]
                    by(f) ==> (f matches Ok(v) && (whole(v) matches Some(n) ==> fits_length(p, n))))
                    implies worth_any(w, x, at, added(by, time, pl)) by {
                let sized = factors_size;
                assert(worth_any(w, sized, at, just(Value::Duration(size))));
                assert forall|f: Fate<Value>| #[trigger] by(f) implies (f matches Ok(v) && (whole(v) matches Some(n) ==> fits(n * size))) by {}
                lemma_times(w, moved_by, sized, k, at, by, size);
                lemma_added(w, x, from, moved_by, at, time, by, pl, size);
            }
        }
    }
    Some(x)
}

/// Whether `datetime_diff` counts in a unit.
#[verus_spec(r =>
    ensures
        r == counted_in(unit@),
)]
pub(super) fn is_counted_in(unit: &str) -> bool {
    unit == "year"
        || unit == "month"
        || unit == "week"
        || unit == "day"
        || unit == "hour"
        || unit == "minute"
        || unit == "second"
}

/// Kusto's week starts on a Sunday, a module's on a Monday.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        !weeks ==> r == of,
)]
fn moved_to_monday(of: Term, weeks: bool) -> Term {
    if weeks {
        Term::call("add", vec![of, length(86_400)])
    } else {
        of
    }
}

/// `datetime_diff(unit, to, from)`. Weeks are not proved here: KQL counts them
/// as a real, and `date_diff` gives a whole number.
#[verus_spec(r =>
    requires
        plainly(to.formal()),
        plainly(from.formal()),
    ensures
        constant_text(*unit) matches Some(p) && counted_in(lowered(p)) ==> r is Some,
        r matches Some(x) ==> plainly(x.formal()) && no_constant(x.formal()) && (constant_text(*unit) matches Some(p) && (
        lowered(p) != "week"@ ==> forall|w: World, at: Scope, a: Comes, b: Comes|
            #![trigger worth_any(w, to, at, a), worth_any(w, from, at, b)]
            worth_any(w, to, at, a) && worth_any(w, from, at, b) && times_fit(a) && times_fit(b)
                ==> worth_any(
                w,
                x,
                at,
                difference(a, b, p),
            ))),
)]
pub(super) fn date_difference(unit: &Term, to: Term, from: Term) -> Option<Term> {
    proof_decl! { let ghost written = *unit; }
    let unit = lowercased(text_of(unit)?);
    if !is_counted_in(&unit) {
        return None;
    }
    proof! { reveal_strlit("week"); }
    let weeks = unit.as_str() == "week";
    proof_decl! { let ghost (a_term, b_term) = (to, from); }
    let from = moved_to_monday(from, weeks);
    let to = moved_to_monday(to, weeks);
    proof_decl! { let ghost (from_term, to_term) = (from, to); }
    let given = vec![from, to];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("date_diff", given);
    proof_decl! { let ghost m0 = first; }
    let next = first.with("unit", unit.as_str());
    proof_decl! { let ghost m1 = next; }
    let of = next.with("count", "boundaries");
    proof! {
        reveal_strlit("unit");
        reveal_strlit("count");
        reveal_strlit("row");
        reveal_strlit("const");
        lemma_call_is_no_constant(m0, "date_diff"@, each_written(args));
        let p = constant_text(written)->0;
        assert(args =~= seq![from_term, to_term]);
        if lowered(p) != "week"@ {
            lemma_made_date_diff(m0, m1, of, args, unit@);
            lemma_unit_word(unit@);
            assert(made_call(of, date_diff_of(unit_of(unit@)), args));
            assert forall|w: World, at: Scope, a: Comes, b: Comes|
                #![trigger worth_any(w, a_term, at, a), worth_any(w, b_term, at, b)]
                worth_any(w, a_term, at, a) && worth_any(w, b_term, at, b) && times_fit(a) && times_fit(b)
                    implies worth_any(w, of, at, difference(a, b, p)) by {
                lemma_difference(w, of, b_term, a_term, at, a, b, p, unit_of(unit@));
            }
        }
    }
    Some(of)
}

/// What `datetime_diff` gives in a unit: Kusto counts weeks as a real, and
/// every other unit as a long.
#[verus_spec(r =>
    ensures
        r == (if of_weeks(
            match constant_text(*unit) {
                Some(p) => Some(Value::Str(p)),
                None => None,
            },
        ) {
            Type::Real
        } else {
            Type::Long
        }),
)]
pub(super) fn difference_type(unit: &Term) -> Type {
    proof! { reveal_strlit("week"); }
    match text_of(unit) {
        Some(unit) => {
            let lower = lowercased(unit);
            if lower.as_str() == "week" {
                Type::Real
            } else {
                Type::Long
            }
        }
        None => Type::Long,
    }
}

/// The part of a date that a module names, for one of Kusto's.
#[verus_spec(r =>
    ensures
        r is Some == part_word(part@) is Some,
        r matches Some(name) ==> part_word(part@) matches Some(word) && name@ == word.0
            && word.1 == part@,
)]
fn part_named(part: &str) -> Option<&'static str> {
    if part == "year" {
        Some("year")
    } else if part == "month" {
        Some("month")
    } else if part == "day" {
        Some("day")
    } else if part == "hour" {
        Some("hour")
    } else if part == "minute" {
        Some("minute")
    } else if part == "second" {
        Some("second")
    } else if part == "dayofyear" {
        Some("yearday")
    } else {
        None
    }
}

/// Whether a module has a part of a date.
#[verus_spec(r =>
    ensures
        r == part_word(part@) is Some,
)]
pub(super) fn has_part(part: &str) -> bool {
    part_named(part).is_some()
}

/// `datetime_part(part, t)`. The part is read in any letter case, and the
/// contract says what it comes to as `lowered(p)`.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        constant_text(*part) matches Some(p) && part_word(lowered(p)) is Some ==> r is Some,
        r matches Some(x) ==> plainly(x.formal()) && no_constant(x.formal()) && (constant_text(*part) matches Some(p)
            && forall|w: World, at: Scope, time: Comes|
            times_fit(time) && #[trigger] worth_any(w, of, at, time) ==> worth_any(
                w,
                x,
                at,
                part_of_time(time, lowered(p)),
            )),
)]
pub(super) fn date_part(part: &Term, of: Term) -> Option<Term> {
    proof_decl! { let ghost written = *part; }
    let part = lowercased(text_of(part)?);
    proof_decl! { let ghost unit = part@; }
    let part = part_named(&part)?;
    proof_decl! { let ghost a = of; }
    let given = vec![of];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("date_part", given);
    proof_decl! { let ghost m0 = first; }
    let x = first.with("part", part);
    proof! {
        reveal_strlit("part");
        reveal_strlit("row");
        reveal_strlit("const");
        lemma_call_is_no_constant(m0, "date_part"@, each_written(args));
        let p = constant_text(written)->0;
        assert(args =~= seq![a]);
        lemma_made_date_part(m0, x, args, part@);
        lemma_part_word(unit, part@);
        assert(made_call(x, date_part_of(part_of_word(part@)), args));
        lemma_lowered(unit);
        assert forall|w: World, at: Scope, time: Comes|
            times_fit(time) && #[trigger] worth_any(w, a, at, time)
                implies worth_any(w, x, at, part_of_time(time, unit)) by {
            lemma_part(w, x, a, at, time, unit, unit, part_of_word(part@));
        }
    }
    Some(x)
}

/// Whether a function reads a text as JSON.
#[verus_spec(r =>
    ensures
        r == is_parse_json(name@),
)]
pub(super) fn reads_json(name: &str) -> bool {
    name == "parse_json" || name == "todynamic" || name == "parsejson"
}

/// The type that a row takes an argument of a type as. The last that it names is
/// that of every argument after it.
#[verus_spec(r =>
    ensures
        r == passed_type(takes@.map_values(|s: String| s@), number as int, ty),
)]
pub(super) fn passed_as(takes: &[String], number: usize, ty: Type) -> Type {
    proof! {
        assert(takes@.map_values(|s: String| s@).len() == takes@.len());
    }
    let to = if number < takes.len() {
        named_or(&takes[number], ty)
    } else if takes.is_empty() {
        ty
    } else {
        named_or(&takes[takes.len() - 1], ty)
    };
    // A number that may be whole or not stays what it is.
    if matches!(to, Type::Real) && ty.is_number() {
        ty
    } else {
        to
    }
}

/// The type of a name, and for `any` the one there is.
#[verus_spec(r =>
    ensures
        r == (if name@ == "any"@ { ty } else { type_named(name@) }),
)]
fn named_or(name: &str, ty: Type) -> Type {
    if name == "any" { ty } else { Type::named(name) }
}

/// The type of what a row gives, from the types of its arguments, of which the
/// first `tests` are tests.
#[verus_spec(r =>
    ensures
        gives is None ==> r == Type::Unknown,
        gives matches Some(name) ==> {
            &&& name@ == "all"@ && tests == 0 && types@.len() > 0 ==> r == any_type(types@)
            &&& name@ == "first"@ && types@.len() > 0 ==> r == types@[0]
            &&& name@ != "all"@ && name@ != "first"@ && name@ != "last"@ ==> r == type_named(name@)
        },
)]
pub(super) fn given_type(gives: Option<&str>, types: &[Type], tests: usize) -> Type {
    proof! {
        reveal_strlit("first");
        reveal_strlit("last");
        reveal_strlit("all");
        assert(types@.skip(0) =~= types@);
    }
    let Some(name) = gives else {
        return Type::Unknown;
    };
    if name == "first" {
        if types.is_empty() {
            Type::Dyn
        } else {
            types[0]
        }
    } else if name == "last" {
        if types.is_empty() {
            Type::Dyn
        } else {
            types[types.len() - 1]
        }
    } else if name == "all" {
        one_after(types, tests)
    } else {
        Type::named(name)
    }
}

/// The type of one of the values after the first `skipped`.
#[verus_spec(r =>
    ensures
        skipped >= types@.len() ==> r == Type::Dyn,
        skipped < types@.len() ==> r == any_type(types@.skip(skipped as int)),
)]
fn one_after(types: &[Type], skipped: usize) -> Type {
    if skipped >= types.len() {
        return Type::Dyn;
    }
    let mut ty = types[skipped];
    let mut i = skipped + 1;
    proof! { assert(types@.subrange(skipped as int, i as int) =~= seq![types@[skipped as int]]); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            skipped < i <= types@.len(),
            ty == any_type(types@.subrange(skipped as int, i as int)),
        decreases types@.len() - i,
    ))]
    while i < types.len() {
        ty = ty.or(types[i]);
        i += 1;
        proof! {
            assert(types@.subrange(skipped as int, i as int).drop_last() =~= types@.subrange(
                skipped as int,
                i - 1,
            ));
        }
    }
    proof! { assert(types@.subrange(skipped as int, i as int) =~= types@.skip(skipped as int)); }
    ty
}

/// What a row gave, as what the call is. A box of a text is "" where it gives
/// nothing.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        r matches Expressed::Test(test) ==> is_test && get(term.formal(), "bool"@)
            == Some(test.formal()),
        r matches Expressed::Value(x, ty) ==> ty == gives && plainly(x.formal()) && (no_constant(term.formal()) ==> no_constant(x.formal())) && (if get(
            term.formal(),
            "box"@,
        ) is Some && gives == Type::Str {
            forall|w: World, at: Scope, may: Comes| #[trigger]
                worth_any(w, term, at, may) ==> worth_any(
                    w,
                    x,
                    at,
                    mapped_text(may),
                )
        } else {
            x.formal() == term.formal()
        }),
)]
pub(super) fn given_back(term: Term, is_test: bool, gives: Type) -> Expressed {
    // A row that is a test gives a test back.
    let test = if is_test {
        under(term.draft(), "bool")
    } else {
        None
    };
    if let Some(test) = test {
        return Expressed::Test(Predicate::from_json(crate::form::copy(test)));
    }
    let boxed = under(term.draft(), "box").is_some();
    let term = if boxed && matches!(gives, Type::Str) {
        or_empty(term)
    } else {
        term
    };
    Expressed::Value(term, gives)
}

#[cfg(test)]
mod tests {
    use super::{is_empty, is_real_below_zero};
    use crate::form::Term;
    use crate::kql::profile;
    use crate::kql::types::Type;

    /// The module that `isempty` of a column of a type is.
    fn emptiness(ty: Type, negated: bool) -> String {
        let profile = profile().unwrap();
        let test = is_empty(profile, Term::field("g", None), ty, negated);
        format!("{:?}", test.draft())
    }

    #[test]
    fn a_guid_is_empty_as_any_value_that_is_no_text_is() {
        for negated in [false, true] {
            assert_eq!(
                emptiness(Type::Guid, negated),
                emptiness(Type::Long, negated)
            );
            assert_ne!(
                emptiness(Type::Guid, negated),
                emptiness(Type::Str, negated)
            );
        }
    }

    #[test]
    fn a_real_is_below_zero_as_a_double_is() {
        for of in [
            0.0,
            -0.0,
            1.5,
            -1.5,
            f64::MIN_POSITIVE,
            -f64::MIN_POSITIVE,
            5e-324,
            -5e-324,
            f64::MAX,
            f64::MIN,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            -f64::NAN,
        ] {
            assert_eq!(is_real_below_zero(of.to_bits()), of < 0.0, "{of}");
        }
        for bits in [0x7ff0_0000_0000_0001, 0xfff0_0000_0000_0001, u64::MAX] {
            assert!(!is_real_below_zero(bits), "{bits:x}");
        }
    }

    #[test]
    fn a_text_a_dynamic_value_and_another_type_are_empty_by_their_own_row() {
        let [text, dynamic, other, unknown] =
            [Type::Str, Type::Dyn, Type::Long, Type::Unknown].map(|ty| emptiness(ty, false));
        assert_ne!(text, dynamic);
        assert_ne!(text, other);
        assert_ne!(dynamic, other);
        assert_eq!(dynamic, unknown);
    }
}
