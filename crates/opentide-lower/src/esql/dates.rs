//! The functions of dates and spans that have code: `DATE_DIFF`,
//! `DATE_EXTRACT`, `DATE_FORMAT`, `DAY_NAME`, `MONTH_NAME`, `DATE_PARSE`,
//! `DATE_TRUNC`, `BUCKET`, `TBUCKET`, `TO_DATEPERIOD` and `TO_TIMEDURATION`.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;

use super::compared::converted;
#[cfg(verus_keep_ghost)]
use super::dates_proof::{
    lemma_date_extract, lemma_format_call, lemma_named, lemma_part_call, lemma_span_made,
};
use super::expr::{Lower, Stands, constant, in_32_bits, lowercase, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{gives_call, keeps};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::once::{bound, held, held_one};
use super::value::{DAY, Length, Ty, Val, digits_of, java_format};
use crate::form::{Choice, Constant, Duration, Op, Predicate, Term, copy};
use crate::words::{Case, DatePart, Dialect, Span, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
use vstd::prelude::*;

/// How `DATE_DIFF` counts a unit.
enum Counted {
    /// Whole spans of so many nanoseconds in the difference.
    Shorter(i64),
    /// Whole units of the calendar passed, and whether there may be more than
    /// an `integer` holds.
    Passed(&'static str, bool),
    /// Three months each.
    Quarters,
}

impl Counted {
    /// Whether there may be more than an `integer` holds.
    // unproved(pending #5242)
    fn may_not_fit(&self) -> bool {
        matches!(self, Self::Shorter(_) | Self::Passed(_, true))
    }
}

#[verus_verify]
impl Lower<'_> {
    /// `DATE_DIFF` of a unit the query writes.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "date_diff"@, args@, stands),
    )]
    pub(super) fn date_diff(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 3 {
            return None;
        }
        let unit = lowercase(&self.string(&args[0])?);
        let from = converted(&self.value(&args[1], stands), Ty::Time);
        let to = converted(&self.value(&args[2], stands), Ty::Time);
        let counted = counted(&unit)?;
        // The range that a large count fits writes both times again.
        let (from, to, held) = if counted.may_not_fit() {
            let (values, held) = held(vec![from, to]);
            (values[0].term.again(), values[1].term.again(), held)
        } else {
            (from.term, to.term, Vec::new())
        };
        let (term, large) = match counted {
            Counted::Shorter(of) => (spans_between(of, from, to), true),
            Counted::Passed(unit, large) => (passed(unit, from, to), large),
            Counted::Quarters => {
                let months = passed("month", from, to);
                let of = Term::call("divide", vec![months, whole(3)]);
                (of.with("result", "truncate"), false)
            }
        };
        // It gives an `integer`, and nothing where that has no room.
        let term = if large {
            let fits = in_32_bits(&term);
            Term::choose(vec![(fits, term)], None)
        } else {
            term
        };
        Some(Val::one(bound(term, held), Ty::Int))
    }

    /// `DATE_EXTRACT` of a part the query writes.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "date_extract"@, args@, stands),
    )]
    pub(super) fn date_extract(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let written = self.string(&args[0])?;
        let part = date_part(&lowered(&written))?;
        let value = self.value(&args[1], stands);
        let read = converted(&value, Ty::Time);
        proof_decl! { let ghost date = read; }
        let parts = vec![read.term];
        proof_decl! { let ghost taken = parts@; }
        let first = Term::call("date_part", parts);
        proof_decl! { let ghost bare = first; }
        let term = first.with("part", part);
        proof! {
            lemma_part_call(bare, term, part, taken);
            assert(taken =~= seq![date.term]);
        }
        let r = Val::one(term, Ty::Long);
        proof! { lemma_date_extract(before, args@, stands, value, date, part, r); }
        Some(r)
    }

    /// `DATE_FORMAT`, with a format the query writes, or none.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "date_format"@, args@, stands),
    )]
    pub(super) fn date_format(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() == 1 {
            return self.formatted("%Y-%m-%dT%H:%M:%S.%3fZ", &args[0], stands);
        }
        if args.len() != 2 {
            return None;
        }
        let format = java_format(&self.string(&args[0])?)?;
        self.formatted(&format, &args[1], stands)
    }

    /// `DAY_NAME` and `MONTH_NAME`.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> (format@ == "%A"@ ==> gives_call(*old(self), v, "day_name"@, args@, stands)),
            r matches Some(v) ==> (format@ == "%B"@ ==> gives_call(*old(self), v, "month_name"@, args@, stands)),
    )]
    pub(super) fn named_part(
        &mut self,
        format: &str,
        args: &[Expr],
        stands: Stands,
    ) -> Option<Val> {
        if args.len() != 1 {
            return None;
        }
        proof! { assert(args@ =~= seq![args@[0]]); }
        self.formatted(format, &args[0], stands)
    }

    /// A format of no letters has no word in a module.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> (format@ == "%A"@ ==> gives_call(*old(self), v, "day_name"@, seq![*of], stands)),
            r matches Some(v) ==> (format@ == "%B"@ ==> gives_call(*old(self), v, "month_name"@, seq![*of], stands)),
    )]
    fn formatted(&mut self, format: &str, of: &Expr, stands: Stands) -> Option<Val> {
        if format.unicode_len() == 0 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let value = self.value(of, stands);
        let read = converted(&value, Ty::Time);
        proof_decl! { let ghost date = read; }
        let parts = vec![read.term];
        proof_decl! { let ghost taken = parts@; }
        let first = Term::call("format_time", parts);
        proof_decl! { let ghost bare = first; }
        let term = first.with("format", format);
        proof! {
            lemma_format_call(bare, term, format@, taken);
            assert(taken =~= seq![date.term]);
        }
        let r = Val::one(term, Ty::Text);
        proof! {
            let args = seq![*of];
            if format@ == "%A"@ {
                lemma_named(before, "day_name"@, format@, args, stands, value, date, r);
            }
            if format@ == "%B"@ {
                lemma_named(before, "month_name"@, format@, args, stands, value, date, r);
            }
        }
        Some(r)
    }

    /// `DATE_PARSE` by a format the query writes, with the year.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "date_parse"@, args@, stands),
    )]
    pub(super) fn date_parse(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let format = java_format(&self.string(&args[0])?)?;
        // Without a year it is 1970, and a module has no word for that.
        if !has_year(&format) {
            return None;
        }
        let (of, held) = held_one(&self.value(&args[1], stands));
        let of = of.term;
        // Java reads as many digits as the format has letters.
        let digits = Op::Regex(Choice::of(Case::Exact), Dialect::Re2, "", Span::Whole);
        let pattern = vec![Term::text(&digits_of(&format))];
        let digits = Predicate::test(of.again(), digits, pattern, Truth::False);
        let term = Term::call("parse_time", vec![of]).with("format", format.as_str());
        let term = bound(Term::choose(vec![(digits, term)], None), held);
        Some(Val::one(term, Ty::Time))
    }

    /// `DATE_TRUNC(span, date)`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "date_trunc"@, args@, stands),
    )]
    pub(super) fn date_trunc(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        self.truncated(&args[0], &args[1], stands)
    }

    /// `BUCKET(date, span)`, or of a number.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "bucket"@, args@, stands),
    )]
    pub(super) fn bucket(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        self.truncated(&args[1], &args[0], stands)
    }

    /// `TBUCKET(span)`, of the event's time.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "tbucket"@, args@, stands),
    )]
    pub(super) fn tbucket(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 1 {
            return None;
        }
        let of = self.env.column("@timestamp");
        let time = Val::one(Term::field(&of.stored, None), Ty::Time);
        self.binned(&args[0], time, stands)
    }

    /// `TO_DATEPERIOD` and `TO_TIMEDURATION` of a span the query writes.
    #[verus_spec(r =>
        ensures
            r matches Some(v) ==> forall|stands: Stands|
                    #[trigger] gives_call(*self, v, "to_dateperiod"@, args@, stands),
            r matches Some(v) ==> forall|stands: Stands|
                    #[trigger] gives_call(*self, v, "to_timeduration"@, args@, stands),
    )]
    pub(super) fn to_span(&self, args: &[Expr]) -> Option<Val> {
        if args.len() != 1 {
            return None;
        }
        let of = self.span(&args[0])?.fixed()?;
        let r = constant(Constant::Duration(Duration(of)), Ty::Span);
        proof! {
            assert(args@.len() == 1);
            assert forall|stands: Stands|
                #[trigger] gives_call(*self, r, "to_dateperiod"@, args@, stands) by {
                lemma_span_made(*self, "to_dateperiod"@, args@, of, r, stands);
            }
            assert forall|stands: Stands|
                #[trigger] gives_call(*self, r, "to_timeduration"@, args@, stands) by {
                lemma_span_made(*self, "to_timeduration"@, args@, of, r, stands);
            }
        }
        Some(r)
    }

    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn truncated(&mut self, span: &Expr, of: &Expr, stands: Stands) -> Option<Val> {
        let of = converted(&self.value(of, stands), Ty::Time);
        self.binned(span, of, stands)
    }

    /// The start of the span a value is in.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn binned(&mut self, span: &Expr, of: Val, stands: Stands) -> Option<Val> {
        let Some(length) = self.span(span) else {
            let width = self.value(span, stands);
            return binned_by_number(&width, of);
        };
        if let Length::Months(months) = length {
            return Some(Val::one(first_instant(months, of)?, Ty::Time));
        }
        let width = length.fixed()?;
        if width <= 0 {
            return None;
        }
        let term = Term::call("bin", vec![of.term]).with("width", Duration(width));
        let term = if matches!(length, Length::Days(7)) {
            // 1970-01-05 was a Monday.
            term.with("origin", Term::constant(Constant::Time(4 * DAY)))
        } else {
            term
        };
        Some(Val::one(term, Ty::Time))
    }
}

/// The bins of a number, of a width the query writes.
// unproved(pending #5242)
fn binned_by_number(width: &Val, of: Val) -> Option<Val> {
    if !is_above_zero(width.number()?) {
        return None;
    }
    let width = copy(width.term.as_constant()?.0);
    let term = Term::call("bin", vec![of.term]).with("width", width);
    let term = Term::call("cast", vec![term]).with("to", "real");
    Some(Val::one(term, Ty::Double))
}

/// Whether a number is more than zero.
// unproved(pending #5242)
fn is_above_zero(n: f64) -> bool {
    n > 0.0
}

/// The first instant of the month or the year a time is in; none for a span of
/// other months.
// unproved(pending #5242)
fn first_instant(months: i64, of: Val) -> Option<Term> {
    let format = if months == 1 {
        "%Y-%m-01T00:00:00Z"
    } else if months == 12 {
        "%Y-01-01T00:00:00Z"
    } else {
        return None;
    };
    let first = Term::call("format_time", vec![of.term]).with("format", format);
    Some(Term::call("cast", vec![first]).with("to", "time"))
}

/// Whether a format has the year.
fn has_year(format: &str) -> bool {
    format.contains("%Y")
}

/// How `DATE_DIFF` counts a unit, by each of its spellings in lower case.
// unproved(pending #5242)
fn counted(unit: &str) -> Option<Counted> {
    Some(
        if unit == "nanosecond" || unit == "nanoseconds" || unit == "ns" {
            Counted::Shorter(1)
        } else if unit == "microsecond" || unit == "microseconds" || unit == "mcs" {
            Counted::Shorter(1_000)
        } else if unit == "millisecond" || unit == "milliseconds" || unit == "ms" {
            Counted::Shorter(1_000_000)
        } else if unit == "second" || unit == "seconds" || unit == "ss" || unit == "s" {
            Counted::Passed("second", true)
        } else if unit == "minute" || unit == "minutes" || unit == "mi" || unit == "n" {
            Counted::Passed("minute", false)
        } else if unit == "hour" || unit == "hours" || unit == "hh" {
            Counted::Passed("hour", false)
        } else if unit == "day" || unit == "days" || unit == "dd" || unit == "d" {
            Counted::Passed("day", false)
        } else if unit == "week" || unit == "weeks" || unit == "wk" || unit == "ww" {
            Counted::Passed("week", false)
        } else if unit == "month" || unit == "months" || unit == "mm" || unit == "m" {
            Counted::Passed("month", false)
        } else if unit == "year" || unit == "years" || unit == "yyyy" || unit == "yy" {
            Counted::Passed("year", false)
        } else if unit == "quarter" || unit == "quarters" || unit == "qq" || unit == "q" {
            Counted::Quarters
        } else {
            return None;
        },
    )
}

/// The part of a date that `DATE_EXTRACT` names, as a module does.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(part) ==> forall|s: Seq<char>|
            fold(opentide_semantics::words::Case::Ascii, s) == written@ ==> #[trigger]
                meaning::known_part(s) == Some(part),
)]
fn date_part(written: &str) -> Option<DatePart> {
    proof! {
        reveal_strlit("year");
        reveal_strlit("month_of_year");
        reveal_strlit("day_of_month");
        reveal_strlit("hour_of_day");
        reveal_strlit("minute_of_hour");
        reveal_strlit("second_of_minute");
        reveal_strlit("day_of_week");
        reveal_strlit("day_of_year");
    }
    Some(if written == "year" {
        DatePart::Year
    } else if written == "month_of_year" {
        DatePart::Month
    } else if written == "day_of_month" {
        DatePart::Day
    } else if written == "hour_of_day" {
        DatePart::Hour
    } else if written == "minute_of_hour" {
        DatePart::Minute
    } else if written == "second_of_minute" {
        DatePart::Second
    } else if written == "day_of_week" {
        DatePart::Weekday
    } else if written == "day_of_year" {
        DatePart::Yearday
    } else {
        return None;
    })
}

/// A text with its ASCII letters in lower case.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@ == fold(opentide_semantics::words::Case::Ascii, written@),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a small letter is one byte, which is proved"
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_uppercase` has no specification"
)]
fn lowered(written: &str) -> String {
    let mut low = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == written@,
            low@ == written@.take(iter.index() as int).map_values(|c: char| ascii_lower(c)),
    ))]
    for c in written.chars() {
        proof! {
            let at = iter.index() as int;
            let lower = |c: char| ascii_lower(c);
            assert(written@.take(at + 1).map_values(lower)
                =~= written@.take(at).map_values(lower).push(ascii_lower(c)));
        }
        low.push(if matches!(c, 'A'..='Z') {
            (c as u32 + 32) as u8 as char
        } else {
            c
        });
    }
    proof! {
        assert(written@.take(written@.len() as int) =~= written@);
        assert(fold(opentide_semantics::words::Case::Ascii, written@) =~= written@.map_values(
            |c: char| ascii_lower(c),
        ));
    }
    low
}

/// Whole units passed between two times.
fn passed(unit: &str, from: Term, to: Term) -> Term {
    Term::call("date_diff", vec![from, to])
        .with("unit", unit)
        .with("count", "elapsed")
}

/// Whole spans of so many nanoseconds between two times.
// unproved(pending #5242)
fn spans_between(of: i64, from: Term, to: Term) -> Term {
    let between = Term::call("subtract", vec![to, from]);
    let one = Term::constant(Constant::Duration(Duration(of)));
    Term::call("divide", vec![between, one]).with("result", "truncate")
}
