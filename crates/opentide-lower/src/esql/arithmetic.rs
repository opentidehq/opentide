//! Numbers: the signs, the operators, `LOG` and `ROUND`.
//!
//! Verus: pending #5242

use opentide_esql::reading::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading, read_number, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};

use super::expr::{Lower, Stands, constant, pure, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_chain_types, agrees_interval, agrees_minus, agrees_minus_types, agrees_range,
    agrees_read, agrees_written_types, calendar, chain_step, cols_of, column_in, const_of, covered,
    everywhere, filled_row, fits, gives_call, gives_chain, gives_constant, gives_expr,
    holds_values, int_of, keeps, lemma_leading, negates, negation_row, number_says, refused,
    representable, rows_hold, shaped, steady, text_of, typed, whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::once::{bound, held};
use super::value::{Length, Ty, Val, number};
use crate::form::{Constant, Duration, Op, Predicate, Term, copy};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use crate::told::filled::stays_worth;
#[cfg(verus_keep_ghost)]
use crate::told::value_in;
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// `-a`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|of: Expr| #[trigger] negates(of, *operand) ==> gives_expr(*old(self), r, of, stands),
    )]
    pub(super) fn negative(&mut self, operand: &Expr, stands: Stands) -> Val {
        let literal = match &operand.says {
            Says::Number(written) => number(&negated_number(written)),
            _ => None,
        };
        if let Some((of, ty)) = literal {
            let r = constant(of, ty);
            proof! { lemma_negative_number(*old(self), r, of, ty, *operand, stands); }
            return r;
        }
        let span = match self.fixed_span(operand) {
            Some(of) => 0_i64.checked_sub(of),
            None => None,
        };
        if let Some(of) = span {
            let r = constant(Constant::Duration(Duration(of)), Ty::Span);
            proof! { lemma_negative_span(*old(self), r, of, *operand, stands); }
            return r;
        }
        let of = self.value(operand, stands);
        if matches!(of.ty, Ty::Unknown) {
            self.narrow = true;
        }
        let (ty, one) = (of.ty, of.one);
        proof_decl! { let ghost asked = of; }
        let negated = self.filled("operator", "neg", "-", vec![of]);
        // The smallest `integer` has no number on the other side of 0.
        let term = if matches!(ty, Ty::Int) {
            within_32_bits(negated.term)
        } else {
            negated.term
        };
        let r = Val {
            term,
            ty,
            one,
        };
        proof! {
            reveal_strlit("neg");
            reveal_strlit("mod");
            lemma_negative_row(*old(self), *self, asked, negated, r, *operand, stands);
        }
        r
    }

    /// `a + b`, `a - b`, `a * b`, `a / b` and `a % b`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|of: Expr, n: int|
                    #[trigger] chain_step(of, n, operator, *right) && gives_chain(*old(self), left, of, n, stands)
                        ==> gives_chain(*old(self), r, of, n + 1, stands),
    )]
    pub(super) fn computed(
        &mut self,
        left: Val,
        operator: Sign,
        right: &Expr,
        stands: Stands,
    ) -> Val {
        // A month has no fixed length, and neither has a date plus one.
        let months = matches!(self.span(right), Some(Length::Months(_)));
        if months
            || matches!(
                left.ty,
                Ty::Other | Ty::Ip | Ty::Version | Ty::Vector | Ty::Summary
            )
        {
            let sign = if matches!(operator, Sign::Plus) {
                "+"
            } else {
                "-"
            };
            // A text that names a column would say that every row has one answer.
            let right = if months {
                Term::text(&self.of(right.outer))
            } else {
                self.value(right, stands).term
            };
            let of = pure(sign, vec![left.term, right]);
            return Val::one(Term::boxed(of), if months { Ty::Time } else { Ty::Unknown });
        }
        let right = self.value(right, stands);
        let ty = if matches!(right.ty, Ty::Span) && matches!(left.ty, Ty::Unknown) {
            Ty::Time
        } else {
            left.ty.with(right.ty)
        };
        if matches!(ty, Ty::Unknown) {
            self.narrow = true;
        }
        // A sum, a difference and a product of `integer`s may leave 32 bits.
        let room = !matches!(ty, Ty::Int) || has_room(&left, operator, &right);
        let term = match operator {
            Sign::Minus => Term::call("subtract", vec![left.term, right.term]),
            Sign::Times => Term::call("multiply", vec![left.term, right.term]),
            Sign::Modulo => {
                let of = self.filled("operator", "mod", "%", vec![left, right]);
                return Val::one(of.term, ty);
            }
            Sign::Over => match ty {
                Ty::Int => whole_quotient(left, right, i64::from(i32::MIN)),
                Ty::Long => whole_quotient(left, right, i64::MIN),
                Ty::Double => divided(&left, &right, "real"),
                _ => {
                    // One answer for each pair of fields that decide it.
                    let of = undecided(&left, &right);
                    let whole = self.unknown("whole_numbers", Some(&of));
                    let (sides, held) = held(vec![left, right]);
                    let truncated = divided(&sides[0], &sides[1], "truncate");
                    let quotient = divided(&sides[0], &sides[1], "real");
                    bound(Term::open(&whole, truncated, quotient), held)
                }
            },
            Sign::Plus => Term::call("add", vec![left.term, right.term]),
        };
        let term = if room || matches!(operator, Sign::Over) {
            term
        } else {
            within_32_bits(term)
        };
        Val::one(term, ty)
    }

    /// `LOG` of the last argument, to the base of the first of two.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "log"@, args@, stands),
    )]
    pub(super) fn log(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() == 1 {
            let of = self.value(&args[0], stands).term;
            return Some(Val::one(Term::call("log", vec![of]), Ty::Double));
        }
        if args.len() != 2 {
            return None;
        }
        let base = self.value(&args[0], stands);
        let n = base.number()?;
        if !is_base(n) {
            return None;
        }
        let base = match base.int() {
            Some(n) => Constant::Int(n),
            None => Constant::Real(n),
        };
        let base = copy(Term::constant(base).as_constant()?.0);
        let of = self.value(&args[1], stands).term;
        let term = Term::call("log", vec![of]).with("base", base);
        Some(Val::one(term, Ty::Double))
    }

    /// `ROUND`, which the engine computes with numbers of the type it is given.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "round"@, args@, stands),
    )]
    pub(super) fn rounded(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.is_empty() || args.len() > 2 {
            return None;
        }
        let of = self.value(&args[0], stands);
        let digits = if args.len() > 1 {
            self.value(&args[1], stands).int()?
        } else {
            0
        };
        if digits >= 0
            && let Some(as_it_is) = self.already_whole(&of)
        {
            return Some(as_it_is);
        }
        let Ok(digits) = u32::try_from(digits) else {
            return None;
        };
        if digits > 15 {
            return None;
        }
        let term = if digits == 0 {
            to_nearest(of.term)
        } else {
            let scale = power_of_ten(digits);
            let widened = Term::call("cast", vec![of.term]).with("to", "real");
            let scaled = to_nearest(Term::call("multiply", vec![widened, whole(scale)]));
            Term::call("divide", vec![scaled, whole(scale)]).with("result", "real")
        };
        Some(Val::one(term, of.ty))
    }
}

verus! {

/// `-` before a number that the lowering reads is that number.
proof fn lemma_negative_number(
    l: Lower<'_>,
    r: Val,
    of: Constant,
    ty: Ty,
    operand: Expr,
    stands: Stands,
)
    requires
        operand.says matches Says::Number(s) && number_says(seq!['-'] + s@, of, ty),
        gives_constant(r, of, ty),
    ensures
        forall|e: Expr| #[trigger] negates(e, operand) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    let written = match operand.says {
        Says::Number(s) => s@,
        _ => Seq::empty(),
    };
    let negative = seq!['-'] + written;
    let v = value_in(of)->0;
    assert(negative.skip(1) =~= written);
    assert(unsigned(negative) == written);
    assert(meaning::written_number(written, true) == v);
    assert forall|e: Expr| #[trigger] negates(e, operand) implies gives_expr(l, r, e, stands) by {
        if typed(cols, e) {
            assert(agrees_minus_types(e));
            assert(typed(cols, operand));
            assert(agrees_written_types(operand));
            match of {
                Constant::Int(n) => {
                    assert(read_number(negative) == Some(Value::Int(n as int)));
                    assert(negative[0] == '-');
                    assert(leading(written) == written.len());
                    assert(written.len() > 0);
                    assert(n == -(digits_value(written) as int));
                    assert(meaning::number_literal_type(written) == ty);
                },
                _ => {
                    if leading(written) == written.len() {
                        lemma_leading(written);
                        assert forall|i: int| 0 <= i < negative.len() implies negative[i] == '-'
                            || '0' <= #[trigger] negative[i] <= '9' by {
                            if i > 0 {
                                assert(negative[i] == written[i - 1]);
                            }
                        }
                    }
                },
            }
            assert(r.ty == meaning::type_of(cols, operand));
            assert(meaning::type_of(cols, e) == meaning::type_of(cols, operand));
            assert(meaning::single(cols, e));
            assert(meaning::text_literal(e) is None);
            assert(text_of(r) is None);
            assert(whole_literal(e) == int_of(r));
            assert(shaped(cols, r, e));
        }
        assert forall|q: Asked, w: World, at: Scope|
            fits(l, q, w, at) implies #[trigger] stays_worth(w, r.term, at, meaning::value(q, e))
            && !(meaning::value(q, e) is List) by {
            assert(meaning::value(q, e) == v);
        }
    }
}

/// `-` before a span that the query writes is the span the other way round.
proof fn lemma_negative_span(l: Lower<'_>, r: Val, of: i64, operand: Expr, stands: Stands)
    requires
        operand.says is Interval || operand.says is Text,
        operand.says is Interval ==> exists|n: i64|
            of == -n && #[trigger] meaning::interval_value(operand) == Value::Duration(n as int),
        gives_constant(r, Constant::Duration(Duration(of)), Ty::Span),
    ensures
        forall|e: Expr| #[trigger] negates(e, operand) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] negates(e, operand) implies gives_expr(l, r, e, stands) by {
        reveal(meaning::negated);
        if typed(cols, e) {
            assert(operand.says is Interval);
            assert(meaning::type_of(cols, operand) is Span);
            assert(shaped(cols, r, e));
        }
        assert forall|q: Asked, w: World, at: Scope|
            fits(l, q, w, at) && covered(q, stands.choosing, e) implies #[trigger] stays_worth(
            w,
            r.term,
            at,
            meaning::value(q, e),
        ) && !(meaning::value(q, e) is List) by {
            assert(typed(q.cols, e));
            assert(operand.says is Interval);
            assert(meaning::value(q, operand) == meaning::interval_value(operand));
            assert(meaning::value(q, e) == Value::Duration(of as int));
        }
    }
}

/// What is known of `-x` beside its term is what is known of `x`.
proof fn lemma_negative_shape(
    cols: meaning::Columns,
    aggregated: bool,
    of: Val,
    negated: Val,
    r: Val,
    operand: Expr,
    e: Expr,
)
    requires
        negates(e, operand),
        aggregated || written_only(operand) || !typed(cols, operand) || shaped(cols, of, operand),
        const_of(negated.term) is None,
        column_in(negated.term) is None,
        r.term == negated.term,
        r.ty == of.ty,
        r.one == of.one,
        operand.says matches Says::Number(s) ==> refused(seq!['-'] + s@) && !(read_number(
            seq!['-'] + s@,
        ) matches Some(Value::Int(_))),
    ensures
        !aggregated && typed(cols, e) ==> shaped(cols, r, e),
{
    hide(agrees_chain_types);
    if !aggregated && typed(cols, e) {
        assert(agrees_read(e));
        assert(typed(cols, operand));
        assert(meaning::type_of(cols, e) == meaning::type_of(cols, operand));
        assert(meaning::single(cols, e));
        assert(meaning::text_literal(e) is None);
        assert(whole_literal(e) is None);
    }
}

/// The row of `-x` over a value gives what `meaning` says of `-` before it.
proof fn lemma_negated_value(q: Asked, x: Expr, v: Value)
    requires
        negation_row(q.env, q.own, q.now, v) == negation_row(q.env, q.own, q.now, one(v)),
        one(v) is Missing || one(v) is List ==> negation_row(q.env, q.own, q.now, v) is Missing,
        !(one(v) is Duration),
        !(one(v) is Missing || one(v) is List) ==> meaning::narrow(
            meaning::type_of(q.cols, x),
            negation_row(q.env, q.own, q.now, one(v)),
        ) == negation_row(q.env, q.own, q.now, one(v)),
    ensures
        meaning::negated(q, meaning::type_of(q.cols, x), v) == negation_row(q.env, q.own, q.now, v),
{
    reveal(meaning::negated);
    assert(meaning::of_row(q, "operator"@, "neg"@, seq![one(v)]) == negation_row(
        q.env,
        q.own,
        q.now,
        one(v),
    ));
}

/// `-` before a span that a module has no number for is no span either.
proof fn lemma_negated_span(q: Asked, x: Expr)
    requires
        x.says is Interval,
        meaning::span_of(x) is None,
    ensures
        meaning::value(q, x) is Missing,
{
    assert(meaning::interval_value(x) is Missing);
}

/// What the premises of `-x` say of `x` and of its value.
proof fn lemma_negated_premises(q: Asked, choosing: bool, stands: Stands, e: Expr, x: Expr)
    requires
        negates(e, x),
        covered(q, choosing, e),
        steady(q, stands, e),
    ensures
        covered(q, choosing, x),
        steady(q, stands, x),
        agrees_minus(q, e),
        agrees_range(q, e),
        agrees_interval(x),
{
    reveal_with_fuel(everywhere, 2);
    assert(covered(q, choosing, x));
}

/// `-` before anything else is the row of `-x` over its value.
proof fn lemma_negative_row(
    l: Lower<'_>,
    after: Lower<'_>,
    of: Val,
    negated: Val,
    r: Val,
    operand: Expr,
    stands: Stands,
)
    requires
        keeps(l, after),
        gives_expr(l, of, operand, stands),
        filled_row(after, negated, "operator"@, "neg"@, seq![of]),
        const_of(negated.term) is None,
        column_in(negated.term) is None,
        r.term == negated.term,
        r.ty == of.ty,
        r.one == of.one,
        operand.says matches Says::Number(s) ==> refused(seq!['-'] + s@) && !(read_number(
            seq!['-'] + s@,
        ) matches Some(Value::Int(_))),
        operand.says is Interval && agrees_interval(operand) && representable(
            meaning::span_of(operand),
        ) && !calendar(meaning::span_of(operand)) ==> meaning::span_of(operand) is None,
    ensures
        forall|e: Expr| #[trigger] negates(e, operand) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] negates(e, operand) implies gives_expr(l, r, e, stands) by {
        lemma_negative_shape(cols, l.aggs is Some, of, negated, r, operand, e);
        assert forall|q: Asked, w: World, at: Scope|
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
            &&& #[trigger] stays_worth(w, r.term, at, meaning::value(q, e))
            &&& r.one ==> !(meaning::value(q, e) is List)
        } by {
            lemma_negative_worth(l, after, of, negated, operand, e, stands, q, w, at);
        }
    }
}

/// The same of one question.
proof fn lemma_negative_worth(
    l: Lower<'_>,
    after: Lower<'_>,
    of: Val,
    negated: Val,
    operand: Expr,
    e: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        negates(e, operand),
        keeps(l, after),
        gives_expr(l, of, operand, stands),
        filled_row(after, negated, "operator"@, "neg"@, seq![of]),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
        operand.says matches Says::Number(s) ==> refused(seq!['-'] + s@) && !(read_number(
            seq!['-'] + s@,
        ) matches Some(Value::Int(_))),
        operand.says is Interval && agrees_interval(operand) && representable(
            meaning::span_of(operand),
        ) && !calendar(meaning::span_of(operand)) ==> meaning::span_of(operand) is None,
    ensures
        stays_worth(w, negated.term, at, meaning::value(q, e)),
        of.one ==> !(meaning::value(q, e) is List),
{
    lemma_negated_premises(q, stands.choosing, stands, e, operand);
    let v = meaning::value(q, operand);
    assert(stays_worth(w, of.term, at, v));
    assert(fits(after, q, w, at));
    assert(holds_values(w, at, seq![of], seq![v]));
    let row = meaning::of_row(q, "operator"@, "neg"@, seq![v]);
    assert(rows_hold());
    assert(row == negation_row(q.env, q.own, q.now, v));
    assert(stays_worth(w, negated.term, at, row));
    if operand.says is Interval {
        lemma_negated_span(q, operand);
    }
    assert(!(one(v) is Duration));
    lemma_negated_value(q, operand, v);
    if operand.says is Number {
        assert(meaning::value(q, e) is Missing);
    }
    assert(meaning::value(q, e) == meaning::negated(q, meaning::type_of(q.cols, operand), v));
}

} // verus!
/// A number with a `-` before it, as the query would write it.
#[verus_spec(r =>
    ensures
        r@ == seq!['-'] + written@,
)]
pub fn negated_number(written: &str) -> String {
    let mut of = String::new();
    of.push('-');
    of.push_str(written);
    proof! { assert(of@ =~= seq!['-'] + written@); }
    of
}

/// 2 to the 32nd. A whole number times it has 64 bits exactly where the number
/// has 32.
const SPREAD: i64 = 0x1_0000_0000;

/// A whole number as `integer` has it: null past 32 bits. A module computes with
/// 64, so the number is multiplied by [`SPREAD`] and divided by it again. That
/// writes it once, however large it is.
pub(super) fn within_32_bits(of: Term) -> Term {
    let spread = Term::call("multiply", vec![of, whole(SPREAD)]);
    Term::call("divide", vec![spread, whole(SPREAD)]).with("result", "truncate")
}

/// Whether two numbers that the query writes out have a sum, difference or
/// product of 32 bits.
fn has_room(left: &Val, operator: Sign, right: &Val) -> bool {
    let (Some(a), Some(b)) = (left.int(), right.int()) else {
        return false;
    };
    let result = match operator {
        Sign::Plus => a.checked_add(b),
        Sign::Minus => a.checked_sub(b),
        Sign::Times => a.checked_mul(b),
        Sign::Over | Sign::Modulo => None,
    };
    matches!(result, Some(n) if -0x8000_0000 <= n && n <= 0x7fff_ffff)
}

/// Two whole numbers divided, cut toward zero. The smallest number of their
/// type by -1 is itself, which neither `integer` nor the 64 bits of a module
/// would give.
fn whole_quotient(left: Val, right: Val, least: i64) -> Term {
    if matches!(left.int(), Some(n) if n != least) || matches!(right.int(), Some(n) if n != -1) {
        return divided(&left, &right, "truncate");
    }
    let (sides, held) = held(vec![left, right]);
    let wraps = Predicate::all(vec![
        is_one_number(&sides[0].term, least),
        is_one_number(&sides[1].term, -1),
    ]);
    let quotient = divided(&sides[0], &sides[1], "truncate");
    bound(
        Term::choose(vec![(wraps, whole(least))], Some(quotient)),
        held,
    )
}

/// Whether a value is this number. A list of several is none.
fn is_one_number(of: &Term, number: i64) -> Predicate {
    let numbers = vec![whole(number)];
    Predicate::test(of.again(), Op::Eq(None), numbers, Truth::False).with("elements", "single")
}

/// One side by the other.
fn divided(left: &Val, right: &Val, result: &str) -> Term {
    Term::call("divide", vec![left.term.again(), right.term.again()]).with("result", result)
}

/// The names of the sides of no known type, between `/`.
// unproved(pending #5242)
fn undecided(left: &Val, right: &Val) -> String {
    let mut of = String::new();
    let first = matches!(left.ty, Ty::Unknown);
    if first {
        of.push_str(left.column().unwrap_or("?"));
    }
    if matches!(right.ty, Ty::Unknown) {
        if first {
            of.push('/');
        }
        of.push_str(right.column().unwrap_or("?"));
    }
    of
}

/// Whether a number can be the base of a logarithm.
// unproved(pending #5242)
fn is_base(n: f64) -> bool {
    n > 0.0 && (n - 1.0).abs() > 0.0
}

/// Ten to the power of `digits`, which is 15 at most.
fn power_of_ten(digits: u32) -> i64 {
    10_i64.pow(digits)
}

/// The nearest whole number, halves away from zero.
fn to_nearest(of: Term) -> Term {
    Term::call("round", vec![of]).with("half", "away")
}
