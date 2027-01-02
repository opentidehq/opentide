//! The functions of dates and spans that have code: `DATE_DIFF`,
//! `DATE_EXTRACT`, `DATE_FORMAT`, `DAY_NAME`, `MONTH_NAME`, `DATE_PARSE`,
//! `DATE_TRUNC`, `BUCKET`, `TBUCKET`, `TO_DATEPERIOD` and `TO_TIMEDURATION`.
//!
//! Verus: proved in #5242

use opentide_esql::reading::Expr;

use super::compared::converted;
#[cfg(verus_keep_ghost)]
use super::dates_proof::{
    apart, countable_way, counted_right, counting, counts, cut_to, date_unit, elapsed,
    formats_date, lemma_apart_value, lemma_counted_right, lemma_counts, lemma_cut,
    lemma_cut_is_bin, lemma_date_diff, lemma_date_extract, lemma_date_format, lemma_date_parse,
    lemma_diff_call, lemma_diff_value, lemma_divide_call, lemma_format_call, lemma_from_1970,
    lemma_from_monday, lemma_named, lemma_parse_call, lemma_part_call, lemma_quarters,
    lemma_quotient_value, lemma_span_constant, lemma_span_made, lemma_subtract_call, lemma_tbucket,
    lemma_truncation, lemma_units, lemma_yyyy, may_overflow, quotient, truncating,
};
use super::expr::{Lower, Stands, constant, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{
    all_proved, column_in, const_of, fixed_span, gives_call, instant, keeps, proved,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::once::{bound, held, held_one};
use super::value::{DAY, Length, Ty, Val, java_format};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_calls;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{constant_says, each, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
use crate::words::{DatePart, Truth};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::DateUnit;
use vstd::prelude::*;

/// How `DATE_DIFF` counts a unit.
#[verus_verify]
pub(super) enum Counted {
    /// Whole spans of so many nanoseconds in the difference.
    Shorter(i64),
    /// Whole units of the calendar passed, and whether there may be more than
    /// an `integer` holds.
    Passed(&'static str, bool),
    /// Three months each.
    Quarters,
}

#[verus_verify]
impl Counted {
    /// Whether there may be more than an `integer` holds.
    #[verus_spec(r =>
        ensures
            r == may_overflow(*self),
    )]
    fn may_not_fit(&self) -> bool {
        matches!(self, Self::Shorter(_) | Self::Passed(_, true))
    }
}

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// `DATE_DIFF` of a unit the query writes.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "date_diff"@, args@, stands)),
    )]
    pub(super) fn date_diff(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 3 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let unit = lowered(&self.string(&args[0])?);
        let counted = counted(&unit)?;
        let first = self.value(&args[1], stands);
        proof_decl! { let ghost second_state = *self; }
        let second = self.value(&args[2], stands);
        let from = converted(&first, Ty::Time);
        let to = converted(&second, Ty::Time);
        proof_decl! {
            let ghost read_from = from;
            let ghost read_to = to;
        }
        proof_decl! { let ghost way = counted; }
        // The range that a large count fits writes both times again.
        proof_decl! { let ghost mut placed: Seq<Val> = Seq::empty(); }
        let (from, to, held) = if counted.may_not_fit() {
            let given = vec![from, to];
            proof! { assert(given@ =~= seq![read_from, read_to]); }
            let (values, held) = held(given);
            proof! { placed = values@; }
            (values[0].term.again(), values[1].term.again(), held)
        } else {
            (from.term, to.term, Vec::new())
        };
        proof_decl! {
            let ghost taken = (from, to);
            let ghost kept = held@;
        }
        let term = difference(counted, from, to);
        proof_decl! { let ghost made = term; }
        let r = Val::one(bound(term, held), Ty::Int);
        proof! {
            if all_proved(args@) { lemma_date_diff(
                before, second_state, args@, stands, first, second, read_from, read_to, way,
                placed, kept, taken.0, taken.1, made, r,
            ); }
        }
        Some(r)
    }

    /// `DATE_EXTRACT` of a part the query writes.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "date_extract"@, args@, stands)),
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
        proof! { if all_proved(args@) { lemma_date_extract(before, args@, stands, value, date, part, r); } }
        Some(r)
    }

    /// `DATE_FORMAT`, with a format the query writes, or none.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "date_format"@, args@, stands)),
    )]
    pub(super) fn date_format(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() == 1 {
            proof! {
                reveal_strlit("%Y-%m-%dT%H:%M:%S.%3fZ");
                assert(args@ =~= seq![args@[0]]);
            }
            proof! { assert(formats_date(args@, args@[0], "%Y-%m-%dT%H:%M:%S.%3fZ"@)); }
            return self.formatted("%Y-%m-%dT%H:%M:%S.%3fZ", &args[0], stands);
        }
        if args.len() != 2 {
            return None;
        }
        let written = self.string(&args[0])?;
        let format = java_format(&written)?;
        proof! {
            assert(args@ =~= seq![args@[0], args@[1]]);
            assert(formats_date(args@, args@[1], format@));
        }
        self.formatted(&format, &args[1], stands)
    }

    /// `DAY_NAME` and `MONTH_NAME`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> (format@ == "%A"@ ==> gives_call(*old(self), v, "day_name"@, args@, stands))),
            all_proved(args@) ==> (r matches Some(v) ==> (format@ == "%B"@ ==> gives_call(*old(self), v, "month_name"@, args@, stands))),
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
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*of) ==> (r matches Some(v) ==> (format@ == "%A"@ ==> gives_call(*old(self), v, "day_name"@, seq![*of], stands))),
            proved(*of) ==> (r matches Some(v) ==> (format@ == "%B"@ ==> gives_call(*old(self), v, "month_name"@, seq![*of], stands))),
            proved(*of) ==> (r matches Some(v) ==> forall|args: Seq<Expr>|
                    #[trigger] formats_date(args, *of, format@) && (args.len() == 1 || args.len() == 2)
                        && args[args.len() - 1] == *of ==> gives_call(
                    *old(self),
                    v,
                    "date_format"@,
                    args,
                    stands,
                )),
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
            if proved(*of) {
            if format@ == "%A"@ {
                lemma_named(before, "day_name"@, format@, args, stands, value, date, r);
            }
            if format@ == "%B"@ {
                lemma_named(before, "month_name"@, format@, args, stands, value, date, r);
            }
            assert forall|args: Seq<Expr>|
                #[trigger] formats_date(args, *of, format@) && (args.len() == 1
                    || args.len() == 2) && args[args.len() - 1] == *of implies gives_call(
                before,
                r,
                "date_format"@,
                args,
                stands,
            ) by {
                lemma_date_format(before, args, format@, stands, value, date, r);
            }
            }
        }
        Some(r)
    }

    /// `DATE_PARSE` by a format the query writes, with the year. The module's
    /// `parse_time` takes the digits that each letter has and no others, as Java
    /// does (`DATE_PARSE("yyyy-MM-dd", "2024-3-6")` is null), so the text is read
    /// once, by it alone.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "date_parse"@, args@, stands)),
    )]
    pub(super) fn date_parse(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let written = self.string(&args[0])?;
        let format = java_format(&written)?;
        // Without a year it is 1970, and a module has no word for that.
        if !says_year(&written) {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let value = self.value(&args[1], stands);
        let parts = vec![value.term];
        proof_decl! { let ghost taken = parts@; }
        let first = Term::call("parse_time", parts);
        proof_decl! { let ghost bare = first; }
        let term = first.with("format", format.as_str());
        proof! {
            lemma_parse_call(bare, term, format@, taken);
            assert(taken =~= seq![value.term]);
            assert(args@ =~= seq![args@[0], args@[1]]);
        }
        let r = Val::one(term, Ty::Time);
        proof! { if all_proved(args@) { lemma_date_parse(before, args@, format@, stands, value, r); } }
        Some(r)
    }

    /// `DATE_TRUNC(span, date)`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "date_trunc"@, args@, stands)),
    )]
    pub(super) fn date_trunc(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        proof! { assert(args@ =~= seq![args@[0], args@[1]]); }
        self.truncated(&args[0], &args[1], stands)
    }

    /// `BUCKET(date, span)`, or of a number.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "bucket"@, args@, stands)),
    )]
    pub(super) fn bucket(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        proof! { assert(args@ =~= seq![args@[0], args@[1]]); }
        self.truncated(&args[1], &args[0], stands)
    }

    /// `TBUCKET(span)`, of the event's time.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "tbucket"@, args@, stands)),
    )]
    pub(super) fn tbucket(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 1 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        proof! { reveal_strlit("@timestamp"); }
        let of = self.env.column("@timestamp");
        let field = Term::field(&of.stored, None);
        proof_decl! { let ghost time = field; }
        proof! {
            let name = of.stored@;
            assert forall|w: World, at: Scope|
                #![trigger worth(w, time, at, one(column(Value::Map(at.row), name)))]
                worth(w, time, at, one(column(Value::Map(at.row), name))) by {
                let v = one(column(Value::Map(at.row), name));
                assert forall|x: means::Term| #[trigger] says_term(time.formal(), x) implies gives(
                    w,
                    x,
                    at,
                    v,
                ) by {
                    lemma_plain_gives(w, x, at, v);
                }
            }
        }
        let r = self.binned(&args[0], Val::one(field, Ty::Time), stands)?;
        proof! { if all_proved(args@) { lemma_tbucket(before, args@, of.stored@, time, r, stands); } }
        Some(r)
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

    /// A date of the query cut to a span, as `DATE_TRUNC` and `BUCKET` do.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*span) && proved(*of) ==> (r matches Some(v) ==> gives_call(*old(self), v, "date_trunc"@, seq![*span, *of], stands)),
            proved(*span) && proved(*of) ==> (r matches Some(v) ==> gives_call(*old(self), v, "bucket"@, seq![*of, *span], stands)),
    )]
    fn truncated(&mut self, span: &Expr, of: &Expr, stands: Stands) -> Option<Val> {
        proof_decl! { let ghost before = *self; }
        let value = self.value(of, stands);
        let read = converted(&value, Ty::Time);
        proof_decl! { let ghost date = read; }
        let r = self.binned(span, read, stands)?;
        proof! {
            if proved(*span) && proved(*of) {
            lemma_truncation(
                before, "date_trunc"@, seq![*span, *of], *span, *of, value, date, r, stands,
            );
            lemma_truncation(
                before, "bucket"@, seq![*of, *span], *span, *of, value, date, r, stands,
            );
            }
        }
        Some(r)
    }

    /// The start of the span a value is in. For a span of days or of the clock
    /// it is the `bin` that `meaning` cuts a time with.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> (plainly(of.term.formal()) ==> plainly(v.term.formal())),
            r matches Some(v) ==> (fixed_span(*span) ==> {
                &&& v.ty == Ty::Time && v.one
                &&& const_of(v.term) is None && column_in(v.term) is None
                &&& meaning::truncates(meaning::span_of(*span)->0)
                &&& truncating(of.term, v.term, *span)
            }),
    )]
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
        proof_decl! { let ghost date = of.term; }
        let parts = vec![of.term];
        proof_decl! { let ghost taken = parts@; }
        let first = Term::call("bin", parts);
        proof_decl! { let ghost bare = first; }
        let length_of_time = Duration(width);
        let by = first.with("width", length_of_time);
        proof_decl! { let ghost wide = by; }
        let monday = matches!(length, Length::Days(7));
        proof_decl! { let ghost mut origin_term: Option<Term> = None; }
        let term = if monday {
            // 1970-01-05 was a Monday.
            let origin = Term::constant(Constant::Time(4 * DAY));
            proof! { origin_term = Some(origin); }
            by.with("origin", origin)
        } else {
            by
        };
        proof! {
            assert(taken =~= seq![date]);
            reveal_strlit("width");
            reveal_strlit("origin");
            reveal_strlit("row");
            reveal_strlit("const");
            reveal_strlit("field");
            reveal_strlit("call");
            reveal_strlit("args");
            lemma_calls("bin"@, each(taken));
            assert(plainly(date.formal()) ==> plainly(term.formal()));
            assert(const_of(term) is None && column_in(term) is None);
            if fixed_span(*span) {
                lemma_cut_is_bin(*span, length, width);
                if monday {
                    let origin = origin_term->0;
                    lemma_from_monday(bare, wide, term, date, length_of_time, origin, *span);
                } else {
                    lemma_from_1970(bare, term, date, length_of_time, *span);
                }
            }
        }
        Some(Val::one(term, Ty::Time))
    }
}

/// The bins of a number, of a width the query writes: `Bucket.java` of 9.5.6
/// builds `Mul(Floor(Div(field, width)), width)` of doubles, so the quotient is
/// rounded to a double before its floor is taken (`BUCKET(f, 0.1)` of 12.0 is
/// 12.0, where the exact quotient would give 11.9), the answer is a `double`
/// for whole numbers too, a negative width has a bin of its own, and a width of
/// 0 gives null. What they are is not stated: [`super::fits::agrees_truncation`]
/// leaves them out.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> (plainly(of.term.formal()) ==> plainly(v.term.formal())),
)]
fn binned_by_number(width: &Val, of: Val) -> Option<Val> {
    width.number()?;
    width.term.as_constant()?;
    let by = Term::call("cast", vec![width.term.again()]).with("to", "real");
    let by_again = by.again();
    // The rest writes the quotient again.
    let (of, held) = held_one(&of);
    let quotient = Term::call(
        "divide",
        vec![Term::call("cast", vec![of.term]).with("to", "real"), by],
    )
    .with("result", "real");
    // `floor` gives a whole number of 64 bits, or nothing: `BUCKET(1e20, 5.0)` is 1e20.
    let one = Term::constant(Constant::Int(1));
    let past = Term::call("modulo", vec![quotient.again(), one]).with("result", "floor");
    let whole = Term::call("subtract", vec![quotient, past]);
    let cut = Term::call("multiply", vec![whole, by_again]);
    Some(Val::one(bound(cut, held), Ty::Double))
}

/// The first instant of the month or the year a time is in; none for a span of
/// other months.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> (plainly(of.term.formal()) ==> plainly(t.formal())),
)]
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

/// Whether a format of the query says the year: four `y` in a row.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == meaning::says_year(of@),
)]
fn says_year(of: &str) -> bool {
    let f = characters(of);
    let mut i = 0;
    proof! { lemma_yyyy(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            f@ == of@,
            i <= f.len(),
            forall|j: int|
                0 <= j < i && j + 4 <= f@.len() ==> #[trigger] f@.subrange(j, j + 4) != "yyyy"@,
        decreases f.len() - i,
    ))]
    while f.len() - i >= 4 {
        proof! { lemma_yyyy(); }
        if f[i] == 'y' && f[i + 1] == 'y' && f[i + 2] == 'y' && f[i + 3] == 'y' {
            proof! {
                assert(f@.subrange(i as int, i + 4) =~= seq!['y', 'y', 'y', 'y']);
                assert(f@.subrange(i as int, i + 4) == "yyyy"@);
                assert(meaning::says_year(of@));
            }
            return true;
        }
        proof! {
            let s = f@.subrange(i as int, i + 4);
            assert(s.len() == 4);
            assert(s[0] == f@[i as int] && s[1] == f@[i + 1] && s[2] == f@[i + 2] && s[3] == f@[i + 3]);
            assert(s != seq!['y', 'y', 'y', 'y']);
            assert(s != "yyyy"@);
            assert(f@.subrange(i as int, i + 4) != "yyyy"@);
        }
        i += 1;
    }
    proof! {
        lemma_yyyy();
        assert forall|j: int|
            0 <= j && j + 4 <= f@.len() implies #[trigger] f@.subrange(j, j + 4) != "yyyy"@ by {
            if j >= i {
                assert(false);
            }
        }
    }
    false
}

/// How `DATE_DIFF` counts a unit, by each of its spellings in lower case.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(way) ==> counts(way, unit@),
)]
fn counted(unit: &str) -> Option<Counted> {
    proof! { lemma_units(); }
    let r = Some(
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
    );
    proof! { lemma_counts(r->0, unit@); }
    r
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

/// What the two times of a `DATE_DIFF` differ by, in a unit: an `integer`, and
/// nothing where that has no room.
#[verus_spec(r =>
    requires
        countable_way(counted),
    ensures
        plainly(from.formal()) && plainly(to.formal()) ==> plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        counted_right(counted, from, to, r),
)]
fn difference(counted: Counted, from: Term, to: Term) -> Term {
    proof_decl! {
        let ghost way = counted;
        let ghost taken = (from, to);
    }
    let (term, large) = match counted {
        Counted::Shorter(of) => (spans_between(of, from, to), true),
        Counted::Passed(unit, large) => (passed(unit, from, to), large),
        Counted::Quarters => (quarters(from, to), false),
    };
    proof_decl! { let ghost count = term; }
    proof! { assert(counting(way, taken.0, taken.1, count)); }
    // It gives an `integer`, and nothing where that has no room.
    let r = if large { of_an_integer(term) } else { term };
    proof! { lemma_counted_right(way, large, taken.0, taken.1, count, r); }
    r
}

/// The months passed between two times, three to a quarter.
#[verus_spec(r =>
    ensures
        plainly(from.formal()) && plainly(to.formal()) ==> plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        counting(Counted::Quarters, from, to, r),
)]
fn quarters(from: Term, to: Term) -> Term {
    proof_decl! { let ghost taken = (from, to); }
    proof! { lemma_units(); }
    let months = passed("month", from, to);
    proof_decl! { let ghost counted_months = months; }
    proof! {
        assert(counting(Counted::Passed("month", false), taken.0, taken.1, counted_months));
    }
    let three = whole(3);
    proof_decl! { let ghost under = three; }
    let parts = vec![months, three];
    proof_decl! { let ghost divided = parts@; }
    let of = Term::call("divide", parts);
    proof_decl! { let ghost bare = of; }
    let r = of.with("result", "truncate");
    proof! {
        assert(divided =~= seq![counted_months, under]);
        lemma_divide_call(bare, r, divided);
        lemma_quarters(taken.0, taken.1, counted_months, under, r);
    }
    r
}

/// A number that a term is where an `integer` holds it, and nothing where it
/// does not.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        cut_to(of, r),
)]
pub(super) fn of_an_integer(of: Term) -> Term {
    let least = whole(-0x8000_0000);
    let most = whole(0x7fff_ffff);
    proof_decl! {
        let ghost first = least;
        let ghost last = most;
        let ghost written = of;
    }
    let low = vec![least];
    proof! { assert(low@ =~= seq![first]); }
    let low = Predicate::test(of.again(), Op::Ge, low, Truth::False);
    let high = vec![most];
    proof! { assert(high@ =~= seq![last]); }
    let high = Predicate::test(of.again(), Op::Le, high, Truth::False);
    proof_decl! {
        let ghost above = low;
        let ghost below = high;
    }
    let sides = vec![low, high];
    proof! { assert(sides@ =~= seq![above, below]); }
    let within = Predicate::all(sides);
    proof_decl! { let ghost both = within; }
    let cases = vec![(within, of)];
    proof! { assert(cases@ =~= seq![(both, written)]); }
    let r = Term::choose(cases, None);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, written, at, v)]
            worth(w, written, at, v) && (v is Int || v is Missing) implies worth(
            w,
            r,
            at,
            meaning::narrow(Ty::Int, v),
        ) by {
            lemma_cut(w, at, r, written, above, below, both, first, last, v);
        }
    }
    r
}

/// Whole units passed between two times.
#[verus_spec(r =>
    ensures
        plainly(from.formal()) && plainly(to.formal()) ==> plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        date_unit(unit@) is Some ==> forall|w: World, at: Scope, x: Value, y: Value|
            #![trigger worth(w, from, at, x), worth(w, to, at, y)]
            worth(w, from, at, x) && worth(w, to, at, y) && instant(x) && instant(y) ==> worth(
                w,
                r,
                at,
                elapsed(date_unit(unit@)->0, x, y),
            ),
)]
fn passed(unit: &str, from: Term, to: Term) -> Term {
    proof_decl! {
        let ghost first = from;
        let ghost second = to;
    }
    let parts = vec![from, to];
    proof_decl! { let ghost taken = parts@; }
    let call = Term::call("date_diff", parts);
    proof_decl! { let ghost bare = call; }
    let named = call.with("unit", unit);
    proof_decl! { let ghost half = named; }
    let r = named.with("count", "elapsed");
    proof! {
        assert(taken =~= seq![first, second]);
        reveal_strlit("unit");
        reveal_strlit("count");
        reveal_strlit("const");
        reveal_strlit("field");
        reveal_strlit("call");
        reveal_strlit("args");
        lemma_calls("date_diff"@, each(taken));
        if date_unit(unit@) is Some {
            let of = date_unit(unit@)->0;
            lemma_diff_call(bare, half, r, unit@, of, taken);
            assert forall|w: World, at: Scope, x: Value, y: Value|
                #![trigger worth(w, first, at, x), worth(w, second, at, y)]
                worth(w, first, at, x) && worth(w, second, at, y) && instant(x) && instant(y)
                    implies worth(w, r, at, elapsed(of, x, y)) by {
                lemma_diff_value(w, r, of, first, second, at, x, y);
            }
        }
    }
    r
}

/// Whole spans of so many nanoseconds between two times.
#[verus_spec(r =>
    ensures
        plainly(from.formal()) && plainly(to.formal()) ==> plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        0 < of ==> forall|w: World, at: Scope, x: Value, y: Value|
            #![trigger worth(w, from, at, x), worth(w, to, at, y)]
            worth(w, from, at, x) && worth(w, to, at, y) && instant(x) && instant(y) ==> worth(
                w,
                r,
                at,
                quotient(apart(x, y), of as int),
            ),
)]
fn spans_between(of: i64, from: Term, to: Term) -> Term {
    proof_decl! {
        let ghost first = from;
        let ghost second = to;
    }
    let parts = vec![to, from];
    proof_decl! { let ghost taken = parts@; }
    let between = Term::call("subtract", parts);
    proof_decl! { let ghost gap = between; }
    let one = Term::constant(Constant::Duration(Duration(of)));
    proof_decl! { let ghost under = one; }
    let parts = vec![between, one];
    proof_decl! { let ghost divided = parts@; }
    let call = Term::call("divide", parts);
    proof_decl! { let ghost bare = call; }
    let r = call.with("result", "truncate");
    proof! {
        assert(taken =~= seq![second, first]);
        assert(divided =~= seq![gap, under]);
        lemma_subtract_call(gap, taken);
        lemma_divide_call(bare, r, divided);
        if 0 < of {
            assert forall|w: World, at: Scope, x: Value, y: Value|
                #![trigger worth(w, first, at, x), worth(w, second, at, y)]
                worth(w, first, at, x) && worth(w, second, at, y) && instant(x) && instant(y)
                    implies worth(w, r, at, quotient(apart(x, y), of as int)) by {
                lemma_apart_value(w, gap, first, second, at, x, y);
                lemma_span_constant(w, under, of, at);
                lemma_quotient_value(
                    w, r, gap, under, at, apart(x, y),
                    Value::Duration(of as int),
                );
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::says_year;

    #[test]
    fn a_format_says_the_year_by_four_y_in_a_row() {
        assert!(says_year("yyyy"));
        assert!(says_year("dd/MM/yyyy"));
        assert!(says_year("yyyy-MM"));
        assert!(says_year("yyyyy"));
        assert!(!says_year(""));
        assert!(!says_year("yyy"));
        assert!(!says_year("yyy-y"));
        assert!(!says_year("YYYY"));
        assert!(!says_year("yy yy"));
    }
}
