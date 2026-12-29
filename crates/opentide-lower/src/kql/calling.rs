//! The walk of a call: its arguments are read in their order, and the steps of
//! `calls` and `texts` make its term of them. Where an argument shapes the
//! answer and is not one of the forms that are lowered, the call is a box.
//!
//! Verus: pending #5243

use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::calls::{self, Known};
use super::convert::{self, text_of, whole_of};
#[cfg(verus_keep_ghost)]
use super::frame::{walks_call, walks_function};
use super::scalar::{Expressed, Row, unlabelled};
use super::texts;
use super::tree::{Argument, Body, Call, Expr, Function, Parameter, Says, Stands};
use super::types::{Table, Type};
use super::{Held, Ignored, Kql, rows};
use crate::form::{Agg, Boxed, Predicate, Term, Why};
use crate::profile::{Given, Lowers, Row as ProfileRow, asks};

/// The values that a call gives, named or not.
fn values_of(args: &[Argument]) -> Vec<&Expr> {
    let mut values = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match &args[i] {
            Argument::Of(value) => values.push(value),
            Argument::Named(_, Some(value), _) => values.push(value),
            Argument::Named(_, None, _) | Argument::Star(_) | Argument::Other(_) => {}
        }
        i += 1;
    }
    values
}

/// What `tostring` is given, where an expression is one call of it with one
/// value.
fn written_as_text(of: &Expr) -> Option<&Expr> {
    let Says::Call(call) = &of.says else {
        return None;
    };
    if call.name.as_str() != "tostring" || call.args.len() != 1 {
        return None;
    }
    if !matches!(call.stands, Stands::Nothing) {
        return None;
    }
    match &call.args[0] {
        Argument::Of(inner) => Some(inner),
        _ => None,
    }
}

/// The arguments that a row asks for as tests.
fn tests_of(row: Option<&ProfileRow>) -> Vec<usize> {
    match row {
        Some(row) => match &row.lowers {
            Lowers::Term(template) | Lowers::Test(template) => asks(template).tests,
            _ => Vec::new(),
        },
        None => Vec::new(),
    }
}

/// What a row says it gives.
fn gives_of(row: Option<&ProfileRow>) -> Option<&str> {
    let gives = row?.gives.as_ref()?;
    Some(gives.as_str())
}

/// Whether a number is among these.
fn has_number(all: &[usize], number: usize) -> bool {
    let mut i = 0;
    while i < all.len() {
        if all[i] == number {
            return true;
        }
        i += 1;
    }
    false
}

/// A value, or nothing.
fn value(of: Option<Term>, ty: Type) -> Option<Expressed> {
    Some(Expressed::Value(of?, ty))
}

/// A text, `""` where the term has none.
fn text(of: Option<Term>) -> Option<Expressed> {
    Some(Expressed::Value(texts::or_empty(of?), Type::Str))
}

/// What the arguments of a call are read as, for a row.
enum Passed {
    /// The call is its one argument.
    Itself(Term, Type),
    /// The arguments, with their types.
    Args(Vec<Given>, Vec<Type>),
}

#[verus_verify]
impl Kql<'_> {
    /// A call: of a `let`, of something in the profile's rows, or a box.
    // TEMPORARY(kql-whole): proved by K7
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_call(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 3nat,
    )]
    pub(super) fn call(&mut self, of: &Call, row: &mut Row<'_>) -> Expressed {
        let name = of.name.as_str();
        if of.stands.function().is_some() {
            return self.function(name, of.at, &of.args, &of.stands, row);
        }
        let args = values_of(&of.args);
        let aggregate = if row.aggregates.is_some() {
            self.aggregated(of, &args, row)
        } else {
            None
        };
        match aggregate {
            Some(made) => made,
            None => self.builtin(name, &args, row),
        }
    }

    /// A call of a function the query defines, as a value.
    // TEMPORARY(kql-whole): proved by K7
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            walks_function(*old(self), *row, *final(self), *row, args@, *stands, r),
        decreases *stands, 3nat,
    )]
    pub(super) fn function(
        &mut self,
        name: &str,
        at: ByteSpan,
        args: &[Argument],
        stands: &Stands,
        row: &Row<'_>,
    ) -> Expressed {
        let Some(function) = self.entered(args, None, stands, row) else {
            return self.undefined(name, at);
        };
        if !self.may_expand() {
            self.s.too_large(at);
            return self.undefined(unlabelled(name), at);
        }
        self.enter(name, at);
        let made = self.body_of(name, &function.body);
        self.s.leave();
        self.takes_value(&made);
        made
    }
}

impl Kql<'_> {
    /// A call of a function that the query does not define.
    fn builtin(&mut self, name: &str, args: &[&Expr], row: &mut Row<'_>) -> Expressed {
        let own = match calls::known(name) {
            Some(known) => self.known(known, name, args, row),
            None => None,
        };
        match own {
            Some(made) => made,
            None => self.by_row(name, args, row),
        }
    }

    /// A function with a lowering of its own; `None` where it does not take
    /// these arguments, and the profile's row of the name is asked.
    fn known(
        &mut self,
        known: Known,
        name: &str,
        args: &[&Expr],
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        match known {
            Known::To(to) => self.conversion(to, false, args, row),
            Known::ToDecimal => self.conversion(Type::Real, true, args, row),
            Known::ParseJson => self.reparsed(args, row),
            Known::IsEmpty(negated) => self.emptiness(negated, args, row),
            Known::IsNull(negated) => self.nullness(negated, args, row),
            Known::Not => self.not(args, row),
            Known::Now => self.now(args, row),
            Known::Ago => self.ago(args, row),
            Known::IngestionTime => Self::arrived(args, row),
            Known::Case => self.case(args, row),
            Known::Iff => self.iff(args, row),
            Known::Coalesce => self.coalesce(args, row),
            Known::ColumnIfExists => self.column_if_exists(args, row),
            Known::Round => self.round(name, args, row),
            Known::Bin => self.bin(name, args, row),
            Known::RowNumber | Known::Prev | Known::Next | Known::RowCumsum => {
                self.windowed(known, args, row)
            }
            Known::Strcat => Some(self.strcat(args, row)),
            Known::StrcatDelim => self.strcat_delim(args, row),
            Known::Substring => self.substring(name, args, row),
            Known::Split => self.split(args, row),
            Known::ReplaceString => self.replace_string(args, row),
            Known::ReplaceRegex => self.replace_regex(args, [0, 1, 2], row),
            Known::Replace => self.replace_regex(args, [2, 0, 1], row),
            Known::Trim(start, end) => self.trim(start, end, args, row),
            Known::Extract => self.extract(args, row),
            Known::ExtractAll => self.extract_all(args, row),
            Known::ExtractJson => self.extract_json(args, row),
            Known::ArraySlice => self.array_slice(args, row),
            Known::FormatDatetime => self.format_datetime(args, row),
            Known::DatetimeAdd => self.datetime_add(args, row),
            Known::DatetimeDiff => self.datetime_diff(args, row),
            Known::DatetimePart => self.datetime_part(args, row),
            Known::BagPack => self.bag_pack(args, row),
            Known::PackArray => self.pack_array(args, row),
            Known::Range => self.range(args, row),
        }
    }

    /// `tostring(x)` and its like.
    fn conversion(
        &mut self,
        to: Type,
        decimal: bool,
        args: &[&Expr],
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        if args.len() != 1 {
            return None;
        }
        let (term, ty) = self.term(args[0], row);
        let made = calls::to_type(self.s.profile, to, decimal, term, ty);
        Some(Expressed::Value(made, to))
    }

    /// `parse_json(tostring(x))`: written for a value that may be a text, the way
    /// through one changes nothing else.
    fn reparsed(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 1 {
            return None;
        }
        let inner = written_as_text(args[0])?;
        let (term, ty) = self.term(inner, row);
        value(calls::reparsed(self.s.profile, term, ty), Type::Dyn)
    }

    /// `isempty(x)` and `isnotempty(x)`.
    fn emptiness(&mut self, negated: bool, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 1 {
            return None;
        }
        let (term, ty) = self.term(args[0], row);
        let test = calls::is_empty(self.s.profile, term, ty, negated);
        Some(Expressed::Test(test))
    }

    /// `isnull(x)` and `isnotnull(x)`.
    fn nullness(&mut self, negated: bool, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 1 {
            return None;
        }
        let (term, ty) = self.term(args[0], row);
        let test = calls::is_null(self.s.profile, term, ty, negated);
        Some(Expressed::Test(test))
    }

    /// `not(x)` called as a function.
    fn not(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 1 {
            return None;
        }
        let test = self.test(args[0], row);
        Some(Expressed::Test(Predicate::not(test)))
    }

    /// `now()` and `now(offset)`.
    fn now(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.is_empty() {
            return Some(Expressed::Value(Term::now(), Type::Time));
        }
        if args.len() != 1 {
            return None;
        }
        let offset = self.typed(args[0], Type::Span, row);
        let made = Term::call("add", vec![Term::now(), offset]);
        Some(Expressed::Value(made, Type::Time))
    }

    /// `ago(offset)`.
    fn ago(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 1 {
            return None;
        }
        let offset = self.typed(args[0], Type::Span, row);
        let made = Term::call("subtract", vec![Term::now(), offset]);
        Some(Expressed::Value(made, Type::Time))
    }

    /// `ingestion_time()`.
    fn arrived(args: &[&Expr], row: &Row<'_>) -> Option<Expressed> {
        if !args.is_empty() {
            return None;
        }
        let made = Term::field("$arrived", row.side);
        Some(Expressed::Value(made, Type::Time))
    }

    /// `case(a, x, b, y, z)`.
    fn case(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() < 3 || args.len() % 2 != 1 {
            return None;
        }
        let mut cases = Vec::new();
        let mut types = Vec::new();
        let mut i = 0;
        while i + 1 < args.len() {
            let when = self.test(args[i], row);
            let (then, ty) = self.term(args[i + 1], row);
            cases.push((when, then));
            types.push(ty);
            i += 2;
        }
        let (last, ty) = self.term(args[args.len() - 1], row);
        types.push(ty);
        let (made, ty) = calls::chosen(self.s.profile, cases, last, &types);
        Some(Expressed::Value(made, ty))
    }

    /// `iff(a, x, y)`.
    fn iff(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 3 {
            return None;
        }
        let when = self.test(args[0], row);
        let (then, a) = self.term(args[1], row);
        let (other, b) = self.term(args[2], row);
        let (made, ty) = calls::chosen(self.s.profile, vec![(when, then)], other, &[a, b]);
        Some(Expressed::Value(made, ty))
    }

    /// The terms of expressions, with their types.
    fn terms(&mut self, of: &[&Expr], row: &mut Row<'_>) -> (Vec<Term>, Vec<Type>) {
        let mut terms = Vec::with_capacity(of.len());
        let mut types = Vec::with_capacity(of.len());
        let mut i = 0;
        while i < of.len() {
            let (term, ty) = self.term(of[i], row);
            terms.push(term);
            types.push(ty);
            i += 1;
        }
        (terms, types)
    }

    /// `coalesce(a, b)`.
    fn coalesce(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.is_empty() {
            return None;
        }
        let (terms, types) = self.terms(args, row);
        let (made, ty) = calls::coalesced(terms, &types)?;
        Some(Expressed::Value(made, ty))
    }

    /// `column_ifexists(name, other)`.
    fn column_if_exists(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let (name, _) = self.term(args[0], row);
        let name = text_of(&name)?.to_owned();
        if let Some(ty) = row.find(&name) {
            return Some(Expressed::Value(Term::field(&name, row.side), ty));
        }
        let (other, ty) = self.term(args[1], row);
        if !row.open {
            return Some(Expressed::Value(other, ty));
        }
        let made = calls::either_column(self.s.profile, &name, row.side, other);
        Some(Expressed::Value(made, ty))
    }

    /// `round(x, n)`. The value is read once: a call in a call would double with
    /// each level.
    fn round(&mut self, name: &str, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let value = self.term(args[0], row);
        let digits = self.term(args[1], row).0;
        let (made, ty) = calls::rounded(self.s.profile, name, value, digits);
        Some(Expressed::Value(made, ty))
    }

    /// `bin(x, w)` and `floor(x, w)`.
    fn bin(&mut self, name: &str, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let value = self.term(args[0], row);
        let width = self.term(args[1], row);
        let (made, ty) = calls::binned(self.s.profile, name, value, width);
        Some(Expressed::Value(made, ty))
    }

    /// The functions that read the rows before and after, where they may stand.
    fn windowed(&mut self, known: Known, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        row.windows.as_ref()?;
        match known {
            Known::RowNumber if args.is_empty() => {
                let windows = row.windows.as_mut()?;
                let made = calls::window(windows, Agg::RowNumber, false);
                Some(Expressed::Value(made, Type::Long))
            }
            Known::RowCumsum if args.len() == 1 => {
                let (term, ty) = self.term(args[0], row);
                let windows = row.windows.as_mut()?;
                let made = calls::window(windows, Agg::Sum(term), true);
                Some(Expressed::Value(made, ty))
            }
            Known::Prev if !args.is_empty() && args.len() < 4 => self.neighbour(true, args, row),
            Known::Next if !args.is_empty() && args.len() < 4 => self.neighbour(false, args, row),
            _ => None,
        }
    }

    /// `prev(x, n, y)` and `next(x, n, y)`.
    fn neighbour(&mut self, before: bool, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        let (term, ty) = self.term(args[0], row);
        let offset = if args.len() > 1 {
            let number = self.term(args[1], row).0;
            calls::offset_of(whole_of(&number))?
        } else {
            1
        };
        if args.len() > 2 {
            let (other, _) = self.term(args[2], row);
            let windows = row.windows.as_mut()?;
            let made = calls::beyond(windows, before, term, offset, other);
            return Some(Expressed::Value(made, ty));
        }
        let windows = row.windows.as_mut()?;
        let made = calls::window(windows, calls::neighbour(before, term, offset), false);
        let made = if matches!(ty, Type::Str) {
            texts::or_empty(made)
        } else {
            made
        };
        Some(Expressed::Value(made, ty))
    }

    /// The terms of expressions, each as a type.
    fn all_typed(&mut self, of: &[&Expr], to: Type, row: &mut Row<'_>) -> Vec<Term> {
        let mut terms = Vec::with_capacity(of.len());
        let mut i = 0;
        while i < of.len() {
            terms.push(self.typed(of[i], to, row));
            i += 1;
        }
        terms
    }

    /// `strcat(a, b)`.
    fn strcat(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Expressed {
        let parts = self.all_typed(args, Type::Str, row);
        Expressed::Value(Term::call("concat", parts), Type::Str)
    }

    /// `strcat_delim(by, a, b)`. With less than two texts to join, the delimiter
    /// would be left out.
    fn strcat_delim(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() < 3 {
            return None;
        }
        let between = self.typed(args[0], Type::Str, row);
        let mut parts = Vec::new();
        let mut i = 1;
        while i < args.len() {
            parts.push(self.typed(args[i], Type::Str, row));
            i += 1;
        }
        let made = calls::delimited(&between, parts);
        Some(Expressed::Value(made, Type::Str))
    }

    /// `substring(of, start, count)`.
    fn substring(&mut self, name: &str, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 && args.len() != 3 {
            return None;
        }
        let of = self.typed(args[0], Type::Str, row);
        let start = self.typed(args[1], Type::Long, row);
        let count = if args.len() == 3 {
            Some(self.typed(args[2], Type::Long, row))
        } else {
            None
        };
        text(texts::substring(self.s.profile, name, of, start, count))
    }

    /// `array_slice(of, from, to)`.
    fn array_slice(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 3 {
            return None;
        }
        let of = self.typed(args[0], Type::Dyn, row);
        let from = self.typed(args[1], Type::Long, row);
        let to = self.typed(args[2], Type::Long, row);
        value(texts::array_slice(of, from, &to), Type::Dyn)
    }

    /// `split(of, by, which)`.
    fn split(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 && args.len() != 3 {
            return None;
        }
        let of = self.typed(args[0], Type::Str, row);
        let by = self.typed(args[1], Type::Str, row);
        let parts = texts::split(of, by)?;
        if args.len() == 2 {
            return Some(Expressed::Value(parts, Type::Dyn));
        }
        let which = self.typed(args[2], Type::Long, row);
        value(texts::split_part(parts, which), Type::Dyn)
    }

    /// `replace_string(of, what, by)`.
    fn replace_string(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 3 {
            return None;
        }
        let of = self.typed(args[0], Type::Str, row);
        let what = self.typed(args[1], Type::Str, row);
        let new = self.typed(args[2], Type::Str, row);
        if texts::replaces_nothing(&what)? {
            let because = "it replaces an empty text, which is in none";
            self.ignore(args[2], &new, because);
            return text(Some(of));
        }
        text(Some(texts::replace_string(of, what, new)))
    }

    /// `replace_regex(of, what, new)`, and `replace(what, new, of)`: `places` has
    /// where each of the three stands.
    fn replace_regex(
        &mut self,
        args: &[&Expr],
        places: [usize; 3],
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        if args.len() != 3 {
            return None;
        }
        let of = self.typed(args[places[0]], Type::Str, row);
        let what = self.typed(args[places[1]], Type::Str, row);
        let new = self.typed(args[places[2]], Type::Str, row);
        text(texts::replace_regex(of, &what, &new))
    }

    /// `trim(what, of)` and its like.
    fn trim(
        &mut self,
        start: bool,
        end: bool,
        args: &[&Expr],
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let what = self.typed(args[0], Type::Str, row);
        let of = self.typed(args[1], Type::Str, row);
        text(texts::trim(&what, of, start, end))
    }

    /// `extract(pattern, group, from, typeof(…))`.
    fn extract(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() < 3 {
            return None;
        }
        let pattern = self.typed(args[0], Type::Str, row);
        let (group, _) = self.term(args[1], row);
        let of = self.typed(args[2], Type::Str, row);
        let pattern = text_of(&pattern)?;
        let group = whole_of(&group)?;
        let to = if args.len() == 3 {
            Type::Str
        } else if args.len() == 4 {
            Type::named(self.text(texts::typeof_argument(args[3])?))
        } else {
            return None;
        };
        if texts::past_groups(pattern, group) {
            let because = "the pattern has no such group, whatever the text is";
            self.ignore(args[2], &of, because);
            return Some(Expressed::Value(texts::nothing_of(to), to));
        }
        let term = texts::captured(pattern, group, of);
        Some(Expressed::Value(self.converted(term, Type::Str, to), to))
    }

    /// `extract_all(pattern, of)`.
    fn extract_all(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let pattern = self.typed(args[0], Type::Str, row);
        let of = self.typed(args[1], Type::Str, row);
        value(texts::extract_all(&pattern, of), Type::Dyn)
    }

    /// `extract_json(path, of)`.
    fn extract_json(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let path = self.typed(args[0], Type::Str, row);
        let of = self.typed(args[1], Type::Str, row);
        text(texts::extract_json(self.s.profile, &path, of))
    }

    /// `format_datetime(of, format)`.
    fn format_datetime(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let of = self.typed(args[0], Type::Time, row);
        let format = self.typed(args[1], Type::Str, row);
        text(texts::format_datetime(of, &format))
    }

    /// `datetime_add(unit, n, t)`.
    fn datetime_add(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 3 {
            return None;
        }
        let unit = self.typed(args[0], Type::Str, row);
        let number = self.typed(args[1], Type::Long, row);
        let of = self.typed(args[2], Type::Time, row);
        value(calls::date_added(&unit, number, of), Type::Time)
    }

    /// `datetime_diff(unit, to, from)`.
    // unproved(pending #5243)
    fn datetime_diff(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 3 {
            return None;
        }
        let unit = self.typed(args[0], Type::Str, row);
        let to = self.typed(args[1], Type::Time, row);
        let from = self.typed(args[2], Type::Time, row);
        let ty = calls::difference_type(&unit);
        value(calls::date_difference(&unit, to, from), ty)
    }

    /// `datetime_part(part, t)`.
    fn datetime_part(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 {
            return None;
        }
        let part = self.typed(args[0], Type::Str, row);
        let of = self.typed(args[1], Type::Time, row);
        value(calls::date_part(&part, of), Type::Long)
    }

    /// `bag_pack(k, v)`: a text of JSON, read.
    fn bag_pack(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() % 2 == 1 {
            return None;
        }
        let mut names: Vec<String> = Vec::new();
        let mut parts = vec![Term::text("{")];
        let mut i = 0;
        while i + 1 < args.len() {
            let key = self.typed(args[i], Type::Str, row);
            parts.push(texts::bag_key(&mut names, &key)?);
            let (value, ty) = self.term(args[i + 1], row);
            parts.push(texts::as_json(self.s.profile, value, ty));
            i += 2;
        }
        parts.push(Term::text("}"));
        Some(Expressed::Value(texts::from_parts(parts), Type::Dyn))
    }

    /// `pack_array(a, b)`: a text of JSON, read.
    fn pack_array(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.is_empty() {
            return None;
        }
        let mut parts = vec![Term::text("[")];
        let mut i = 0;
        while i < args.len() {
            if i > 0 {
                parts.push(Term::text(","));
            }
            let (value, ty) = self.term(args[i], row);
            parts.push(texts::as_json(self.s.profile, value, ty));
            i += 1;
        }
        parts.push(Term::text("]"));
        Some(Expressed::Value(texts::from_parts(parts), Type::Dyn))
    }

    /// The whole number that an expression is.
    fn whole(&mut self, of: &Expr, row: &mut Row<'_>) -> Option<i64> {
        whole_of(&self.term(of, row).0)
    }

    /// `range(from, to, step)`.
    fn range(&mut self, args: &[&Expr], row: &mut Row<'_>) -> Option<Expressed> {
        if args.len() != 2 && args.len() != 3 {
            return None;
        }
        let from = self.whole(args[0], row)?;
        let to = self.whole(args[1], row)?;
        let step = if args.len() == 3 {
            self.whole(args[2], row)?
        } else {
            1
        };
        value(texts::range(from, to, step), Type::Dyn)
    }

    /// The arguments of a call, each read as the row of the name asks.
    // unproved(pending #5243)
    fn passed(
        &mut self,
        name: &str,
        args: &[&Expr],
        takes: &[String],
        tests: &[usize],
        row: &mut Row<'_>,
    ) -> Passed {
        let mut passed = Vec::with_capacity(args.len());
        let mut types = Vec::with_capacity(args.len());
        let mut n = 0;
        while n < args.len() {
            if has_number(tests, n) {
                passed.push(rows::tested(self.test(args[n], row)));
                types.push(Type::Bool);
            } else {
                let (term, ty) = self.term(args[n], row);
                // Only a text is read as JSON: a `dynamic` value stays what it
                // is, a text in it too.
                if calls::reads_json(name) && matches!(ty, Type::Dyn) && args.len() == 1 {
                    return Passed::Itself(term, ty);
                }
                let to = calls::passed_as(takes, n, ty);
                passed.push(rows::given(self.converted(term, ty, to)));
                types.push(to);
            }
            n += 1;
        }
        Passed::Args(passed, types)
    }

    /// A call by the profile's row of the name, or a box.
    // unproved(pending #5243)
    fn by_row(&mut self, name: &str, args: &[&Expr], row: &mut Row<'_>) -> Expressed {
        let profile = self.s.profile;
        let found = rows::row_of(profile, "function", name, args.len());
        let takes: &[String] = match found {
            Some(of) => &of.takes,
            None => &[],
        };
        let tests = tests_of(found);
        let (passed, types) = match self.passed(name, args, takes, &tests, row) {
            Passed::Itself(term, ty) => return Expressed::Value(term, ty),
            Passed::Args(passed, types) => (passed, types),
        };
        let gives = calls::given_type(gives_of(found), &types, tests.len());
        let is_test = match found {
            Some(of) => matches!(of.lowers, Lowers::Test(_)),
            None => false,
        };
        let term = self.function_row(name, passed);
        calls::given_back(term, is_test, gives)
    }

    /// The term that the profile's row of a function makes of arguments. A name
    /// that neither the profile nor the catalogue has is not resolved.
    // unproved(pending #5243)
    fn function_row(&mut self, name: &str, given: Vec<Given>) -> Term {
        let found = rows::row_of(self.s.profile, "function", name, given.len());
        let why = if found.is_some() || self.in_catalogue(name) {
            Why::Unsupported
        } else {
            self.s.used(convert::joined_name("function", name));
            Why::Unresolved
        };
        rows::of_row(found, name, given, why)
    }

    /// Whether the catalogue of the language has a function.
    fn in_catalogue(&self, name: &str) -> bool {
        self.catalog.function(name).is_some()
    }

    /// What the body of a function gives as a value.
    fn body_of(&mut self, name: &str, body: &Body) -> Expressed {
        match body {
            Body::Value(body) => self.expr(body, &mut Row::nothing()),
            Body::Table(body) => {
                if let Some((term, ty)) = self.value_of(body, &mut Row::nothing()) {
                    return Expressed::Value(term, ty);
                }
                let table = self.tabular(body);
                if let Some(value) = self.scalar(table) {
                    return value;
                }
                let of = self.lost(body.at, "toscalar");
                of.at(self.s.place(body.at), self.s.via())
            }
            Body::Nothing => Expressed::Value(
                Term::boxed(Boxed::new(name, Why::Unsupported, vec![])),
                Type::Unknown,
            ),
        }
    }

    /// The function that a name stands for, with its parameters bound to the
    /// arguments of a call and its own `let`s declared; none for a call that does
    /// not fit. With `piped`, the table before `invoke` is its first argument.
    pub(super) fn entered<'f>(
        &mut self,
        args: &[Argument],
        piped: Option<Table>,
        stands: &'f Stands,
        row: &Row<'_>,
    ) -> Option<&'f Function> {
        let (one, function) = stands.function()?;
        let bound = self.bound_to(function, args, piped, row)?;
        let depth = self.s.expansions() + 1;
        self.give_all(bound.given);
        self.declare(&function.lets, depth);
        // Used only now: a call whose arguments do not fit reads no body.
        self.uses(one.at);
        let mut defaults = bound.defaults;
        self.ignored.append(&mut defaults);
        Some(function)
    }

    /// What each parameter of a function is given. It is all read before any is
    /// given: an argument may call the function too.
    fn bound_to<'a>(
        &mut self,
        function: &'a Function,
        args: &'a [Argument],
        mut piped: Option<Table>,
        row: &Row<'_>,
    ) -> Option<Bound<'a>> {
        let plain = without_names(args);
        let mut next = 0;
        let mut defaults = Vec::new();
        let mut given = Vec::new();
        let mut i = 0;
        while i < function.takes.len() {
            let parameter = &function.takes[i];
            i += 1;
            if let Some(table) = piped.take() {
                given.push((parameter.number, self.rows_argument(table), None));
                continue;
            }
            let value = argument_for(parameter, args, &plain, &mut next)?;
            if let Some(default) = unread_default(parameter, value) {
                defaults.push(default);
            }
            let held = if parameter.is_table {
                let table = self.table_of(value)?;
                self.rows_argument(table)
            } else {
                self.value_argument(value, parameter.ty, row)
            };
            let ignored = if parameter.is_read { None } else { Some(value) };
            given.push((parameter.number, held, ignored));
        }
        if has_stray_name(function, args) || next < plain.len() {
            // An argument that is no parameter's: the call does not fit.
            return None;
        }
        Some(Bound { given, defaults })
    }

    /// Gives each parameter what it takes, and says which arguments the function
    /// does not read.
    fn give_all(&mut self, given: Vec<(usize, Held, Option<&Expr>)>) {
        for (number, held, ignored) in given {
            let because = "the function does not read this argument";
            if let Some(of) = ignored {
                match &held {
                    Held::Value(term, _) => self.ignore(of, term, because),
                    Held::Rows(..) => self.s.leave_out(of.outer, because),
                }
            }
            self.give(number, held);
        }
    }

    /// A table that a parameter is given, as a plan of its own.
    fn rows_argument(&mut self, table: Table) -> Held {
        let argument = convert::numbered("argument", self.number());
        let argument = self.s.plan(&argument, table.plan, false);
        Held::Rows(argument, table.columns, table.open)
    }

    /// A value that a parameter is given, read in the rows of the call.
    fn value_argument(&mut self, of: &Expr, to: Option<Type>, row: &Row<'_>) -> Held {
        let mut from = Row {
            columns: row.columns,
            open: row.open,
            side: row.side,
            windows: None,
            aggregates: None,
            search: None,
        };
        let (term, got) = self.term(of, &mut from);
        let to = match to {
            Some(to) => to,
            None => got,
        };
        Held::Value(self.converted(term, got, to), to)
    }
}

/// The default of a parameter that a call gives another value.
fn unread_default(parameter: &Parameter, value: &Expr) -> Option<Ignored> {
    let default = parameter.default.as_ref()?;
    if default.outer == value.outer {
        return None;
    }
    Some(Ignored {
        at: default.at,
        outer: default.outer,
        because: "a call that gives this argument reads no default",
    })
}

/// What the parameters of a function are given by a call.
struct Bound<'a> {
    /// Each by its number, with the argument where the function does not read it.
    given: Vec<(usize, Held, Option<&'a Expr>)>,
    /// The defaults that the call does not read.
    defaults: Vec<Ignored>,
}

/// The arguments of a call that have no name, in their order.
fn without_names(args: &[Argument]) -> Vec<&Argument> {
    let mut plain = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if !matches!(args[i], Argument::Named(..)) {
            plain.push(&args[i]);
        }
        i += 1;
    }
    plain
}

/// The value that the first argument under a name gives.
fn named_argument<'a>(name: &str, args: &'a [Argument]) -> Option<&'a Expr> {
    let mut i = 0;
    while i < args.len() {
        match &args[i] {
            Argument::Named(of, Some(value), _) if of.as_str() == name => return Some(value),
            _ => {}
        }
        i += 1;
    }
    None
}

/// What a call gives a parameter: the argument under its name, else the next
/// without one, else its default. `next` counts those without a name that are
/// taken.
fn argument_for<'a>(
    parameter: &'a Parameter,
    args: &'a [Argument],
    plain: &[&'a Argument],
    next: &mut usize,
) -> Option<&'a Expr> {
    if let Some(value) = named_argument(&parameter.name, args) {
        return Some(value);
    }
    if *next >= plain.len() {
        return parameter.default.as_ref();
    }
    let argument = plain[*next];
    *next += 1;
    match argument {
        Argument::Of(value) => Some(value),
        _ => None,
    }
}

/// Whether a function has a parameter of a name.
fn has_parameter(function: &Function, name: &str) -> bool {
    let mut i = 0;
    while i < function.takes.len() {
        if function.takes[i].name.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether an argument has a name that no parameter has.
fn has_stray_name(function: &Function, args: &[Argument]) -> bool {
    let mut i = 0;
    while i < args.len() {
        match &args[i] {
            Argument::Named(name, ..) if !has_parameter(function, name) => return true,
            _ => {}
        }
        i += 1;
    }
    false
}
