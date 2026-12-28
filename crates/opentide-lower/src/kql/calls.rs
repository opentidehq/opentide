//! The functions whose lowering depends on their arguments: which one a name
//! is, and what each makes of arguments that are terms with types already. Those
//! of texts and JSON are in `texts`.
//!
//! The rules of the units of time were asked of Kusto on 2026-12-24
//! (`tests/cases/kql.json`).
//!
//! Verus: pending #5243

use opentide_mir::Kind as Is;
use vstd::prelude::*;

use super::compared::settled;
use super::convert::{
    as_text, converted, is_plain_value, lowercased, negated_test, numbered, text_of, whole_of,
};
use super::literal;
use super::rows::{given, made};
use super::scalar::Expressed;
use super::types::Type;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Duration, Json, Predicate, Term, Why, under,
};
use crate::profile::Profile;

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

/// The function that a name is, `None` for one that has no lowering of its own.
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
fn converting_function(name: &str) -> Option<Known> {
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
    // `toreal` reads `nan`, and `todecimal` gives null of it.
    if decimal && (matches!(from, Type::Str) || from.is_loose()) {
        let text = term.again();
        let number = converted(profile, term, from, to);
        let args = vec![given(text), given(number)];
        return made(profile, "conversion", "text::decimal", args);
    }
    converted(profile, term, from, to)
}

/// `parse_json(tostring(x))` of a value that may be a text; `None` for another.
pub(super) fn reparsed(profile: &Profile, term: Term, ty: Type) -> Option<Term> {
    if ty.is_loose() {
        let args = vec![given(term)];
        Some(made(profile, "conversion", "dynamic::reparsed", args))
    } else {
        None
    }
}

/// `isempty(x)`, negated for `isnotempty(x)`.
pub(super) fn is_empty(profile: &Profile, term: Term, ty: Type, negated: bool) -> Predicate {
    let row = match ty {
        Type::Str | Type::Guid => "isempty::string",
        Type::Dyn | Type::Unknown => "isempty::dynamic",
        _ => "isempty::other",
    };
    let test = made(profile, "conversion", row, vec![given(term)]);
    negated_test(test, negated)
}

/// `isnull(x)`, negated for `isnotnull(x)`.
pub(super) fn is_null(profile: &Profile, term: Term, ty: Type, negated: bool) -> Predicate {
    let row = match ty {
        // A string never is null, whatever it is.
        Type::Str if is_plain_value(&term) => {
            let test = made(profile, "conversion", "isnull::string", Vec::new());
            return negated_test(test, negated);
        }
        Type::Str => return settled(profile, (term, ty), Vec::new(), negated),
        Type::Unknown => "isnull::unknown",
        Type::Dyn => "isnull::dynamic",
        _ => "isnull::other",
    };
    let test = made(profile, "conversion", row, vec![given(term)]);
    negated_test(test, negated)
}

/// The first value whose test is true, all of one type.
pub(super) fn chosen(
    profile: &Profile,
    cases: Vec<(Predicate, Term)>,
    other: Term,
    types: &[Type],
) -> (Term, Type) {
    // Beside a string, a dynamic value is its text.
    if has_type(types, Type::Str) && has_type(types, Type::Dyn) {
        let mut texts = Vec::with_capacity(cases.len());
        let mut n = 0;
        for (when, then) in cases {
            texts.push((when, text_of_dynamic(profile, then, types, n)));
            n += 1;
        }
        let other = text_of_dynamic(profile, other, types, n);
        (Term::choose(texts, Some(other)), Type::Str)
    } else {
        let ty = match Type::one_of(types) {
            Some(ty) => ty,
            None => Type::Dyn,
        };
        (Term::choose(cases, Some(other)), ty)
    }
}

/// Whether a type is among these.
fn has_type(types: &[Type], of: Type) -> bool {
    let mut i = 0;
    while i < types.len() {
        if types[i].is(of) {
            return true;
        }
        i += 1;
    }
    false
}

/// The value with a number as its text, where it is dynamic.
fn text_of_dynamic(profile: &Profile, of: Term, types: &[Type], number: usize) -> Term {
    if number < types.len() && matches!(types[number], Type::Dyn) {
        converted(profile, of, Type::Dyn, Type::Str)
    } else {
        of
    }
}

/// `coalesce(a, b)`: an empty text is skipped too, of a string and of a dynamic
/// value alike, and is what is left if all are.
pub(super) fn coalesced(terms: Vec<Term>, types: &[Type]) -> Option<(Term, Type)> {
    let ty = Type::one_of(types)?;
    if matches!(ty, Type::Str) {
        let first = Term::call("coalesce", terms).with("empty", true);
        return Some((Term::call("coalesce", vec![first, Term::text("")]), ty));
    }
    if !ty.is_loose() || terms.len() < 2 {
        return Some((Term::call("coalesce", terms), ty));
    }
    // Where all are empty or null, a dynamic value gives its last as it is.
    let last = terms[terms.len() - 1].again();
    let first = Term::call("coalesce", terms).with("empty", true);
    let of = if is_filled(&last) {
        first
    } else {
        Term::call("coalesce", vec![first, last])
    };
    Some((of, ty))
}

/// Whether a constant is a null or an empty text.
fn is_empty_or_null(of: &Json) -> bool {
    match &of.kind {
        Is::Null => true,
        Is::Str(text) => text.is_empty(),
        _ => false,
    }
}

/// Whether a term is a constant that is neither null nor an empty text.
fn is_filled(of: &Term) -> bool {
    match of.as_constant() {
        Some((value, _)) => !is_empty_or_null(value),
        None => false,
    }
}

/// `strcat_delim(by, a, b)`: the parts with the delimiter between each two.
pub(super) fn delimited(between: &Term, parts: Vec<Term>) -> Term {
    let mut all = Vec::new();
    for part in parts {
        if !all.is_empty() {
            all.push(between.again());
        }
        all.push(part);
    }
    Term::call("concat", all)
}

/// A box for a call whose arguments are read already.
fn not_lowered(name: &str, args: Vec<Term>) -> Term {
    let mut of = Vec::with_capacity(args.len());
    for arg in args {
        of.push(Argument::Of(arg));
    }
    Term::boxed(Boxed::new(name, Why::Unsupported, of))
}

/// `round(x, n)`.
pub(super) fn rounded(
    profile: &Profile,
    name: &str,
    value: (Term, Type),
    digits: Term,
) -> (Term, Type) {
    let (value, ty) = value;
    // The digits are a whole number that the query writes.
    if whole_of(&digits).is_none() {
        return (not_lowered(name, vec![value, digits]), Type::Real);
    }
    let value = if ty.is_number() {
        value
    } else {
        converted(profile, value, ty, Type::Real)
    };
    let args = vec![given(value), given(digits)];
    (made(profile, "function", name, args), Type::Real)
}

/// `bin(x, w)` and `floor(x, w)`.
pub(super) fn binned(
    profile: &Profile,
    name: &str,
    value: (Term, Type),
    width: (Term, Type),
) -> (Term, Type) {
    let (value, ty) = value;
    let (width, width_ty) = width;
    let (value, ty) = if matches!(ty, Type::Dyn) {
        (converted(profile, value, ty, width_ty), width_ty)
    } else {
        (value, ty)
    };
    // By a real width, the bin of a whole number is a real.
    let ty = if ty.is_whole() && matches!(width_ty, Type::Real) {
        Type::Real
    } else {
        ty
    };
    // A text is no width: Kusto refuses it. It takes a time, which no term
    // holds as one. Below zero Kusto rounds up, where a module gives null.
    if matches!(width_ty, Type::Str | Type::Bool | Type::Time)
        || is_no_width(&width)
        || is_below_zero(&width)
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
        let args = vec![given(value), given(width), given(origin)];
        return (made(profile, "function", row, args), ty);
    }
    let args = vec![given(value), given(width)];
    (made(profile, "function", "bin::other", args), ty)
}

/// Whether a term is a constant number below zero.
fn is_below_zero(of: &Term) -> bool {
    match of.as_constant() {
        Some((value, _)) => match value.kind {
            Is::Int(n) => n < 0,
            Is::Real(bits) => f64::from_bits(bits) < 0.0,
            _ => false,
        },
        None => false,
    }
}

/// Whether a constant is a list or a null.
fn is_no_width(of: &Term) -> bool {
    match of.as_constant() {
        Some((value, _)) => is_list_or_null(value),
        None => false,
    }
}

/// Whether a value is a list or a null.
fn is_list_or_null(of: &Json) -> bool {
    matches!(of.kind, Is::List(_) | Is::Null)
}

/// The start of one bin of a width that Kusto counts from the year 1, the one
/// nearest before the epoch.
fn first_bin(width: &Term) -> Option<Term> {
    let (value, Some(kind)) = width.as_constant()? else {
        return None;
    };
    if kind != "duration" {
        return None;
    }
    let width = literal::timespan_of(as_text(value)?)?;
    let at = i64::try_from(-past_the_year_one(width)?).ok()?;
    Some(Term::constant(Constant::Time(at)))
}

/// How far the epoch is past the last start of a bin of a width.
fn past_the_year_one(width: i64) -> Option<i128> {
    /// From the start of the year 1 to the epoch.
    const DAYS: i64 = 719_162;
    (i128::from(DAYS) * 86_400_000_000_000).checked_rem(i128::from(width))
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
fn seconds(unit: &str) -> Option<i64> {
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
fn length(seconds: i64) -> Term {
    Term::constant(Constant::Duration(Duration::seconds(seconds)))
}

/// `datetime_add(unit, n, t)`.
pub(super) fn date_added(unit: &Term, number: Term, of: Term) -> Option<Term> {
    let unit = lowercased(text_of(unit)?);
    let one = seconds(&unit)?;
    let by = match whole_of(&number) {
        Some(n) => length(one.checked_mul(n)?),
        None => Term::call("multiply", vec![length(one), number]),
    };
    Some(Term::call("add", vec![of, by]))
}

/// Whether `datetime_diff` counts in a unit.
fn is_counted_in(unit: &str) -> bool {
    unit == "year"
        || unit == "month"
        || unit == "week"
        || unit == "day"
        || unit == "hour"
        || unit == "minute"
        || unit == "second"
}

/// Kusto's week starts on a Sunday, a module's on a Monday.
fn moved_to_monday(of: Term, weeks: bool) -> Term {
    if weeks {
        Term::call("add", vec![of, length(86_400)])
    } else {
        of
    }
}

/// `datetime_diff(unit, to, from)`.
pub(super) fn date_difference(unit: &Term, to: Term, from: Term) -> Option<Term> {
    let unit = lowercased(text_of(unit)?);
    if !is_counted_in(&unit) {
        return None;
    }
    let weeks = unit.as_str() == "week";
    let from = moved_to_monday(from, weeks);
    let to = moved_to_monday(to, weeks);
    let of = Term::call("date_diff", vec![from, to])
        .with("unit", unit.as_str())
        .with("count", "boundaries");
    Some(of)
}

/// What `datetime_diff` gives in a unit: Kusto counts weeks as a real, and
/// every other unit as a long.
pub(super) fn difference_type(unit: &Term) -> Type {
    match text_of(unit) {
        Some(unit) if lowercased(unit).as_str() == "week" => Type::Real,
        _ => Type::Long,
    }
}

/// The part of a date that a module names, for one of Kusto's.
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

/// `datetime_part(part, t)`.
pub(super) fn date_part(part: &Term, of: Term) -> Option<Term> {
    let part = lowercased(text_of(part)?);
    let part = part_named(&part)?;
    Some(Term::call("date_part", vec![of]).with("part", part))
}

/// Whether a function reads a text as JSON.
pub(super) fn reads_json(name: &str) -> bool {
    name == "parse_json" || name == "todynamic" || name == "parsejson"
}

/// The type that a row takes an argument of a type as. The last that it names is
/// that of every argument after it.
pub(super) fn passed_as(takes: &[String], number: usize, ty: Type) -> Type {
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
fn named_or(name: &str, ty: Type) -> Type {
    if name == "any" { ty } else { Type::named(name) }
}

/// The type of what a row gives, from the types of its arguments, of which the
/// first `tests` are tests.
pub(super) fn given_type(gives: Option<&str>, types: &[Type], tests: usize) -> Type {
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
fn one_after(types: &[Type], skipped: usize) -> Type {
    if skipped >= types.len() {
        return Type::Dyn;
    }
    let mut ty = types[skipped];
    let mut i = skipped + 1;
    while i < types.len() {
        ty = ty.or(types[i]);
        i += 1;
    }
    ty
}

/// What a row gave, as what the call is.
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
        Term::call("coalesce", vec![term, Term::text("")])
    } else {
        term
    };
    Expressed::Value(term, gives)
}
