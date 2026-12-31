//! Numbers: the signs, the operators, `LOG` and `ROUND`.
//!
//! Verus: pending #5242

use opentide_esql::reading::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, divide, fraction, int_value, operand, ratio, towards_zero,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading, read_number, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Quotient;

#[cfg(verus_keep_ghost)]
use super::arithmetic_proof::{
    bare_term, chain_of, eq_truth, is_plain, kept, lemma_boxed_bare, lemma_calendar_steps,
    lemma_chain_next_proved, lemma_chain_step_at, lemma_chain_unread, lemma_claim_open,
    lemma_claim_real, lemma_claim_whole, lemma_divide_real_call, lemma_divide_truncate_bare,
    lemma_divided_term, lemma_eq_truth, lemma_log_base_made_of, lemma_log_call, lemma_log_one,
    lemma_log_two, lemma_modulo_steps, lemma_no_unsigned, lemma_open_bound, lemma_over_steps,
    lemma_plain_call, lemma_plain_steps, lemma_plain_term, lemma_told_apart, lemma_whole_bound,
    lemma_wrap_choice, lowered_unsigned, open_claim, operation_of, plain_worth, quotient_claim,
    room_spec, steps, whole_one, whole_value, written_ints,
};
use super::call::{boxed_call, row_over, rows};
#[cfg(verus_keep_ghost)]
use super::call_proof::lemma_operator_row;
#[cfg(verus_keep_ghost)]
use super::compared_proof::{lemma_tests_say_here, tests_these};
#[cfg(verus_keep_ghost)]
use super::expr::open_name;
use super::expr::{Lower, Stands, constant, pure, whole};
#[cfg(verus_keep_ghost)]
use super::expr_proof::{
    chain_so_far, lemma_bare_plain, lemma_chain_end, lemma_chain_start, lemma_opaque,
    lemma_same_state,
};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_chain_types, agrees_interval, agrees_minus, agrees_minus_types, agrees_range,
    agrees_read, agrees_written_types, bare, calendar, chain_step, cols_of, column_in,
    const_agrees, const_of, covered, everywhere, filled_row, fits, gives_call, gives_chain,
    gives_constant, gives_expr, holds_values, int_of, keeps, lemma_leading, negates, negation_row,
    number_says, proved, refused, representable, rows_hold, shaped, steady, text_of, typed,
    whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::fits::{all_proved, of_32_bits};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::once::{bound, held, held_one};
use super::texts::element_is;
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_one_option;
use super::value::{Length, Ty, Val, number};
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_called, lemma_calls, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Op, Predicate, Term, copy};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, put_in, says, says_function, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::value_in;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{Elements, Truth};
use vstd::prelude::*;

verus! {

broadcast use super::fits::lemma_extends_refl, super::fits::lemma_extends_trans;

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// `-a`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|of: Expr| #[trigger] negates(of, *operand) && proved(of) ==> gives_expr(*old(self), r, of, stands)
                && bare(*old(self), r, of, stands),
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
        proof_decl! { let ghost first = of; }
        if matches!(of.ty, Ty::Unknown) {
            self.narrow = true;
        }
        let (ty, one) = (of.ty, of.one);
        let given = vec![of];
        proof_decl! { let ghost taken = given@; }
        let negated = operator_row("neg", given);
        proof_decl! {
            let ghost row = negated;
            let ghost after = *self;
        }
        // The smallest `integer` has no number on the other side of 0.
        let term = if matches!(ty, Ty::Int) {
            within_32_bits(negated.term)
        } else {
            negated.term
        };
        let r = Val { term, ty, one };
        proof! {
            lemma_negative_general(*old(self), after, first, row, r, taken, *operand, stands);
        }
        r
    }

    /// A chain of one level's operators, from the left.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            chain_of(*expr, *first, rest@),
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> gives_expr(*old(self), r, *expr, stands) && bare(*old(self), r, *expr, stands),
    )]
    pub(super) fn chained(
        &mut self,
        expr: &Expr,
        first: &Expr,
        rest: &[(Sign, Expr)],
        stands: Stands,
    ) -> Val {
        if rest.is_empty() {
            let r = self.opaque(expr);
            proof! {
                lemma_chain_unread(cols_of(old(self).env), *expr);
                lemma_opaque(*old(self), r, *expr, stands);
                lemma_bare_plain(*old(self), r, *expr, stands);
            }
            return r;
        }
        let mut left = self.value(first, stands);
        proof! {
            if proved(*expr) {
                lemma_chain_start(*old(self), left, *expr, stands);
                reveal(chain_so_far);
            }
        }
        let mut i = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= rest@.len(),
                    rest@.len() > 0,
                    chain_of(*expr, *first, rest@),
                    keeps(*old(self), *self),
                    proved(*expr) ==> chain_so_far(*old(self), left, *expr, i as int, stands),
                    proved(*expr) && i > 0 ==> bare_term(left.term),
                decreases rest@.len() - i,
            )
        )]
        while i < rest.len() {
            proof_decl! {
                let ghost before = *self;
                let ghost so_far = left;
            }
            left = self.computed(left, first, rest[i].0, &rest[i].1, stands);
            proof! {
                lemma_chain_step_at(*expr, *first, rest@, i as int);
                if proved(*expr) {
                    lemma_chain_next_proved(
                        *old(self), before, so_far, left, *expr, i as int, rest[i as int].0,
                        rest[i as int].1, *first, stands,
                    );
                }
            }
            i += 1;
        }
        proof! {
            if proved(*expr) {
                reveal(chain_so_far);
                lemma_chain_end(*old(self), left, *expr, stands);
                lemma_bare_plain(*old(self), left, *expr, stands);
            }
        }
        left
    }

    /// `a + b`, `a - b`, `a * b`, `a / b` and `a % b`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            steps(*old(self), left, *first, operator, *right, r, stands),
    )]
    pub(super) fn computed(
        &mut self,
        left: Val,
        first: &Expr,
        operator: Sign,
        right: &Expr,
        stands: Stands,
    ) -> Val {
        let length = self.span(right);
        let months = matches!(length, Some(Length::Months(_)));
        // A month has no fixed length, and neither has a date plus one.
        if months
            || matches!(
                left.ty,
                Ty::Other | Ty::Ip | Ty::Version | Ty::Vector | Ty::Summary
            )
        {
            proof_decl! { let ghost kept_left = left; }
            let r = self.calendar_sum(left, operator, right, months, stands);
            proof! {
                lemma_calendar_steps(
                    *old(self), kept_left, r, *first, operator, *right, stands, months, length,
                );
            }
            return r;
        }
        // Elasticsearch adds and subtracts an `unsigned_long` beside another alone,
        // so one side that says it is one tells of both.
        let unsigned =
            matches!(operator, Sign::Minus) && (is_unsigned(first) || is_unsigned(right));
        let rv = self.value(right, stands);
        if unsigned {
            let r = Val::one(unsigned_difference(left, rv), Ty::Long);
            proof! { lemma_no_unsigned(*old(self), left, r, *first, operator, *right, stands); }
            return r;
        }
        let ty = if matches!(rv.ty, Ty::Span) && matches!(left.ty, Ty::Unknown) {
            Ty::Time
        } else {
            left.ty.with(rv.ty)
        };
        if matches!(ty, Ty::Unknown) {
            self.narrow = true;
        }
        match operator {
            Sign::Plus | Sign::Minus | Sign::Times => {
                proof_decl! {
                    let ghost kept_left = left;
                    let ghost kept_right = rv;
                }
                let r = plain_step(left, operator, rv, ty);
                proof! {
                    lemma_plain_steps(
                        *old(self), kept_left, kept_right, r, *first, operator, *right, stands,
                    );
                }
                r
            }
            Sign::Modulo => {
                proof_decl! {
                    let ghost kept_left = left;
                    let ghost kept_right = rv;
                }
                let given = vec![left, rv];
                proof_decl! { let ghost taken = given@; }
                let of = operator_row("mod", given);
                proof_decl! {
                    let ghost after = *self;
                    let ghost row = of;
                }
                let r = Val::one(of.term, ty);
                proof! {
                    assert(filled_row(after, row, "operator"@, "mod"@, taken));
                    assert(taken =~= seq![kept_left, kept_right]);
                    lemma_modulo_steps(
                        *old(self), after, kept_left, kept_right, r, *first, operator, *right,
                        stands, taken,
                    );
                    reveal_strlit("operator");
                    reveal_strlit("mod");
                }
                r
            }
            Sign::Over => {
                proof_decl! {
                    let ghost kept_left = left;
                    let ghost kept_right = rv;
                }
                let r = self.quotient(left, rv, ty);
                proof! {
                    lemma_over_steps(*old(self), kept_left, kept_right, r, *first, operator, *right, stands);
                }
                r
            }
        }
    }

    /// A date plus a span of months, or what the lowering has no number for: asked of
    /// the engine as a call of its operator.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            bare_term(r.term),
    )]
    fn calendar_sum(
        &mut self,
        left: Val,
        operator: Sign,
        right: &Expr,
        months: bool,
        stands: Stands,
    ) -> Val {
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
        proof_decl! { let ghost boxed = of; }
        let term = Term::boxed(of);
        proof! { lemma_boxed_bare(boxed, term); }
        Val::one(term, if months { Ty::Time } else { Ty::Unknown })
    }

    /// A quotient of two sides of which one has no type that is known: the
    /// quotient of whole numbers or a real one, as the mapping decides it, one
    /// answer for each pair of fields that decide it.
    #[verus_spec(r =>
        ensures
            bare_term(r),
            open_claim(left, right, r),
    )]
    fn quotient_open(&self, left: Val, right: Val) -> Term {
        let of = undecided(&left, &right);
        let whole = self.unknown("whole_numbers", Some(&of));
        proof_decl! {
            let ghost first = left;
            let ghost second = right;
        }
        let (sides, held) = held(vec![left, right]);
        proof_decl! {
            let ghost kept_sides = sides@;
            let ghost kept_held = held@;
        }
        let truncated = truncated_quotient(&sides[0], &sides[1], i64::MIN);
        let quotient = divided(&sides[0], &sides[1], true);
        proof_decl! {
            let ghost truncated_term = truncated;
            let ghost quotient_term = quotient;
        }
        let open = Term::open(&whole, truncated, quotient);
        proof_decl! { let ghost open_term = open; }
        let r = bound(open, held);
        proof! {
            lemma_open_bound(
                first, second, kept_sides, kept_held, truncated_term, quotient_term, open_term,
                r, whole,
            );
            reveal_strlit("whole_numbers");
            assert(whole.name() == open_name("whole_numbers"@, Some(undecided_names(first, second))));
        }
        r
    }

    /// A quotient.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r.ty == ty,
            r.one,
            bare_term(r.term),
            quotient_claim(left, right, ty, r),
    )]
    fn quotient(&mut self, left: Val, right: Val, ty: Ty) -> Val {
        proof_decl! {
            let ghost first = left;
            let ghost second = right;
        }
        match ty {
            Ty::Int => {
                let r = Val::one(whole_quotient(left, right, -0x8000_0000_i64), ty);
                proof! { lemma_claim_whole(first, second, ty, r, -0x8000_0000int); }
                r
            }
            Ty::Long => {
                let r = Val::one(whole_quotient(left, right, i64::MIN), ty);
                proof! { lemma_claim_whole(first, second, ty, r, i64::MIN as int); }
                r
            }
            Ty::Double => {
                let r = Val::one(divided(&left, &right, true), ty);
                proof! { lemma_claim_real(first, second, ty, r); }
                r
            }
            _ => {
                if matches!(left.ty, Ty::Double) || matches!(right.ty, Ty::Double) {
                    let r = Val::one(divided(&left, &right, true), ty);
                    proof! { lemma_claim_real(first, second, ty, r); }
                    r
                } else if !matches!(left.ty, Ty::Unknown) && !matches!(right.ty, Ty::Unknown) {
                    let r = Val::one(whole_quotient(left, right, i64::MIN), ty);
                    proof! { lemma_claim_whole(first, second, ty, r, i64::MIN as int); }
                    r
                } else {
                    let r = Val::one(self.quotient_open(left, right), ty);
                    proof! { lemma_claim_open(first, second, ty, r); }
                    r
                }
            }
        }
    }

    /// `LOG` of the last argument, to the base of the first of two where the query
    /// writes it as a number above 0 but 1. A base that is no number written out
    /// is asked of the engine.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            all_proved(args@),
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "log"@, args@, stands),
    )]
    #[expect(clippy::manual_let_else, reason = "the form the proof reads")]
    pub(super) fn log(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() == 1 {
            let of = self.value(&args[0], stands);
            proof_decl! { let ghost taken = of; }
            let given = vec![of.term];
            proof_decl! { let ghost all = given@; }
            let term = Term::call("log", given);
            let r = Val::one(term, Ty::Double);
            proof! {
                assert(all =~= seq![taken.term]);
                lemma_log_call(term, all);
                lemma_log_one(*old(self), args@, taken, term, r, stands);
            }
            return Some(r);
        }
        if args.len() != 2 {
            return None;
        }
        let written = match &args[0].says {
            Says::Number(written) => written,
            _ => return None,
        };
        // The base is a value of the query like any: it has its place.
        let _ = self.value(&args[0], stands);
        let (base, _) = number(written)?;
        proof_decl! { let ghost constant = base; }
        let valid = match &base {
            Constant::Int(n) => *n > 0 && *n != 1,
            Constant::Real(x) => is_base(*x),
            _ => false,
        };
        if !valid {
            return None;
        }
        let holder = Term::constant(base);
        let json = copy(holder.as_constant()?.0);
        proof_decl! {
            let ghost second = *self;
            let ghost base_json = json;
        }
        let of = self.value(&args[1], stands);
        proof_decl! { let ghost taken = of; }
        let given = vec![of.term];
        proof_decl! { let ghost all = given@; }
        let call = Term::call("log", given);
        proof_decl! { let ghost first = call; }
        let term = call.with("base", json);
        let r = Val::one(term, Ty::Double);
        proof! {
            assert(all =~= seq![taken.term]);
            lemma_same_state(*old(self), second, taken, args@[1], stands);
            let b = value_in(constant)->0;
            assert(opentide_mir::json(base_json) == constant.says().0);
            lemma_log_base_made_of(first, term, all, opentide_mir::json(base_json), constant);
            lemma_log_two(*old(self), args@, written@, b, taken, term, r, stands);
        }
        Some(r)
    }

    /// `ROUND`, which the engine computes with numbers of the type it is given.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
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
            // With decimals written it is one value's function, null of several
            // (`RoundIntEvaluator.java`).
            if args.len() > 1 && !as_it_is.one {
                return Some(Val::one(to_nearest(as_it_is.term), as_it_is.ty));
            }
            return Some(as_it_is);
        }
        let Ok(digits) = u32::try_from(digits) else {
            return None;
        };
        if digits > 15 {
            return None;
        }
        let (of, held) = held_one(&of);
        // Past a `long` the engine rounds nothing: what is left is the number times the
        // power of ten and divided by it again, which can move its last digit.
        let itself = Term::call("add", vec![of.term.again(), whole(0)]);
        let nearest = if digits == 0 {
            let nearest = to_nearest(of.term.again());
            vec![Term::call("cast", vec![nearest]).with("to", "real"), itself]
        } else {
            let scale = power_of_ten(digits);
            let widened = Term::call("cast", vec![of.term.again()]).with("to", "real");
            let scaled = Term::call("multiply", vec![widened, whole(scale)]);
            let back =
                |of: Term| Term::call("divide", vec![of, whole(scale)]).with("result", "real");
            vec![back(to_nearest(scaled.again())), back(scaled), itself]
        };
        let nearest = Term::call("coalesce", nearest);
        let unknown = matches!(of.ty, Ty::Unknown);
        let lists = unknown && !of.one && args.len() == 1;
        let term = if lists {
            whole_or(of.term, nearest)
        } else if unknown {
            Term::choose(vec![(is_whole(of.term.again()), of.term)], Some(nearest))
        } else {
            nearest
        };
        Some(Val {
            term: bound(term, held),
            ty: of.ty,
            one: !lists,
        })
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
        forall|e: Expr| #[trigger]
            negates(e, operand) ==> gives_expr(l, r, e, stands) && bare(l, r, e, stands),
{
    reveal(bare);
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
    assert forall|e: Expr| #[trigger] negates(e, operand) implies gives_expr(l, r, e, stands)
        && bare(l, r, e, stands) by {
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
#[verifier::spinoff_prover]
proof fn lemma_negative_span(l: Lower<'_>, r: Val, of: i64, operand: Expr, stands: Stands)
    requires
        operand.says is Interval || operand.says is Text,
        operand.says is Interval ==> exists|n: i64|
            of == -n && #[trigger] meaning::interval_value(operand) == Value::Duration(n as int),
        gives_constant(r, Constant::Duration(Duration(of)), Ty::Span),
    ensures
        forall|e: Expr| #[trigger]
            negates(e, operand) ==> gives_expr(l, r, e, stands) && bare(l, r, e, stands),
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
    lemma_negative_span_bare(l, r, of, operand, stands);
}

/// The same of what a `-` before a span says as a condition.
#[verifier::spinoff_prover]
proof fn lemma_negative_span_bare(l: Lower<'_>, r: Val, of: i64, operand: Expr, stands: Stands)
    requires
        operand.says is Interval || operand.says is Text,
        operand.says is Interval ==> exists|n: i64|
            of == -n && #[trigger] meaning::interval_value(operand) == Value::Duration(n as int),
        gives_constant(r, Constant::Duration(Duration(of)), Ty::Span),
    ensures
        forall|e: Expr| #[trigger] negates(e, operand) ==> bare(l, r, e, stands),
{
    assert forall|e: Expr| #[trigger] negates(e, operand) implies bare(l, r, e, stands) by {
        reveal(bare);
        reveal(meaning::negated);
        assert(!super::expr_proof::is_condition(e));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            #![trigger fits(l, q, w, at), meaning::value(q, e)]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(
                q,
                stands,
                e,
            ) implies const_agrees(r.term.formal(), meaning::value(q, e)) by {
            assert(typed(q.cols, e));
            assert(operand.says is Interval);
            assert(meaning::value(q, operand) == meaning::interval_value(operand));
            assert(meaning::value(q, e) == Value::Duration(of as int));
            assert(value_in(Constant::Duration(Duration(of))) == Some(Value::Duration(of as int)));
        }
    }
}

/// What is known of `-x` beside its term is what is known of `x`.
proof fn lemma_negative_shape(
    cols: meaning::Columns,
    aggregated: bool,
    of: Val,
    r: Val,
    operand: Expr,
    e: Expr,
)
    requires
        negates(e, operand),
        aggregated || written_only(operand) || !typed(cols, operand) || shaped(cols, of, operand),
        const_of(r.term) is None,
        column_in(r.term) is None,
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
        !(negation_row(q.env, q.own, q.now, one(v)) is List),
    ensures
        meaning::negated(q, meaning::type_of(q.cols, x), v) == meaning::narrow(
            meaning::type_of(q.cols, x),
            negation_row(q.env, q.own, q.now, v),
        ),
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

/// What names a side of no known type: its column, or `?`.
pub(super) open spec fn side_name(of: Val) -> Text {
    match column_in(of.term) {
        Some(name) => name,
        None => "?"@,
    }
}

/// The names of the sides of no known type, between `/`.
pub(super) open spec fn undecided_names(left: Val, right: Val) -> Text {
    if left.ty is Unknown && right.ty is Unknown {
        side_name(left).push('/') + side_name(right)
    } else if left.ty is Unknown {
        side_name(left)
    } else if right.ty is Unknown {
        side_name(right)
    } else {
        Seq::empty()
    }
}

/// `r` is `of` kept to the 32 bits of an `integer`: of a whole number or nothing
/// it has that number where it has 32, and nothing else.
pub(super) open spec fn narrowed(r: Term, of: Term) -> bool {
    &&& plainly(r.formal())
    &&& const_of(r) is None && column_in(r) is None
    &&& get(r.formal(), "bool"@) is None
    &&& get(r.formal(), "field"@) is None
    &&& forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of, at, v)]
        stays_worth(w, of, at, v) && (v is Int || v is Missing) ==> stays_worth(
            w,
            r,
            at,
            meaning::narrow(Ty::Int, v),
        )
}

/// What `multiply` and `divide` give of two values that are neither missing
/// nor a list.
#[verifier::spinoff_prover]
proof fn lemma_applied(
    e: Env,
    f: means::Function,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Multiply || f is Divide,
        of.len() == 2,
    ensures
        f is Multiply ==> function(e, f, of, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Multiply, of[0], of[1]),
        ),
        f matches means::Function::Divide { result } ==> function(e, f, of, inner) == Ok::<
            Value,
            Stop,
        >(divide(of[0], of[1], taken(e, result))),
{
    reveal(function);
}

/// A number times 2 to the 32nd, divided by it and cut toward zero, is itself.
proof fn lemma_back(n: int)
    ensures
        towards_zero(n * SPREAD, SPREAD as int) == n,
{
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(n, SPREAD as int);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(-n, SPREAD as int);
    assert(SPREAD * n == n * SPREAD && SPREAD * (-n) == -(n * SPREAD)) by (nonlinear_arith);
}

/// What `multiply` and then `divide`, cut toward zero, give by 2 to the 32nd.
#[verifier::spinoff_prover]
proof fn lemma_spread(e: Env, v: Value, m: Value)
    requires
        v is Int || v is Missing,
        m == (if v is Int {
            int_value(v->Int_0 * SPREAD)
        } else {
            Value::Missing
        }),
    ensures
        comes_out(e, means::Function::Multiply, seq![v, Value::Int(SPREAD as int)], m),
        comes_out(
            e,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            seq![m, Value::Int(SPREAD as int)],
            meaning::narrow(Ty::Int, v),
        ),
{
    let s = Value::Int(SPREAD as int);
    let factors = seq![v, s];
    assert(factors.map_values(|x: Value| one(x)) =~= factors);
    assert(factors[0] == v && factors[1] == s);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Multiply, factors, false, inner) == Ok::<Value, Stop>(m) by {
        lemma_applied(e, means::Function::Multiply, factors, inner);
        reveal(call);
    }
    let sides = seq![m, s];
    let by = means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) };
    assert(sides.map_values(|x: Value| one(x)) =~= sides);
    assert(sides[0] == m && sides[1] == s);
    if v is Int {
        let n = v->Int_0;
        assert(one(v) == v && one(m) == m && one(s) == s);
        if -0x8000_0000 <= n <= 0x7fff_ffff {
            assert(m == Value::Int(n * SPREAD));
            lemma_back(n);
            assert((n * SPREAD) * 1 == n * SPREAD && 1 * SPREAD == SPREAD) by (nonlinear_arith);
            assert(fraction(m) == (n * SPREAD, 1int) && fraction(s) == (SPREAD as int, 1int));
            assert(ratio(m, s) == (n * SPREAD, SPREAD as int));
            assert(operand(m) == Some(m) && operand(s) == Some(s));
            assert(divide(m, s, Quotient::Truncate) == v);
        } else {
            assert(m is Missing);
        }
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, by, sides, false, inner) == Ok::<Value, Stop>(meaning::narrow(Ty::Int, v)) by {
        lemma_applied(e, by, sides, inner);
        reveal(call);
    }
}

proof fn lemma_within(of: Term, scale: Term, again: Term, product: Term, first: Term, r: Term)
    requires
        forall|w: World, at: Scope| #[trigger] worth(w, scale, at, Value::Int(SPREAD as int)),
        forall|w: World, at: Scope| #[trigger] worth(w, again, at, Value::Int(SPREAD as int)),
        product.formal() == call_json("multiply"@, each(seq![of, scale])),
        forall|x: means::Term| #[trigger]
            says_term(product.formal(), x) ==> (x matches means::Term::Call(f, xs, false)
                && terms_say(each(seq![of, scale]), xs) && says_function(
                call_json("multiply"@, each(seq![of, scale])),
                f,
            )),
        first.formal() == call_json("divide"@, each(seq![product, again])),
        plainly(first.formal()),
        put_in(first.formal(), "result"@, formal::Json::Str("truncate"@), r.formal()),
    ensures
        narrowed(r, of),
{
    reveal_strlit("result");
    reveal_strlit("row");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    let factors = seq![of, scale];
    let sides = seq![product, again];
    let by = means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) };
    reveal_strlit("bool");
    lemma_calls("divide"@, each(sides));
    assert(get(r.formal(), "bool"@) is None);
    assert(made_call(product, means::Function::Multiply, factors)) by {
        assert forall|x: means::Term| #[trigger] says_term(product.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == means::Function::Multiply && terms_say(
            each(factors),
            xs,
        )) by {
            lemma_times(each(factors), x->Call_0);
        }
    }
    lemma_one_option(
        first.formal(),
        "divide"@,
        each(sides),
        "result"@,
        formal::Json::Str("truncate"@),
        r.formal(),
    );
    assert(get(r.formal(), "field"@) is None);
    assert(made_call(r, by, sides)) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == by && terms_say(each(sides), xs)) by {
            let deep = lemma_called(r.formal(), "divide"@, each(sides), x);
            lemma_word(Quotient::Truncate, formal::Json::Str("truncate"@));
            reveal(opentide_semantics::form::function_form);
            reveal(opentide_semantics::form::divide_form);
        }
    }
    assert forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of, at, v)]
        stays_worth(w, of, at, v) && (v is Int || v is Missing) implies stays_worth(
        w,
        r,
        at,
        meaning::narrow(Ty::Int, v),
    ) by {
        let s = Value::Int(SPREAD as int);
        let m = if v is Int {
            int_value(v->Int_0 * SPREAD)
        } else {
            Value::Missing
        };
        lemma_spread(w.env, v, m);
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            r,
            here,
            meaning::narrow(Ty::Int, v),
        ) by {
            assert(worth(w, of, here, v));
            assert(worth(w, scale, here, s));
            assert(worth(w, again, here, s));
            lemma_call_worth(w, product, means::Function::Multiply, factors, here, seq![v, s], m);
            lemma_call_worth(w, r, by, sides, here, seq![m, s], meaning::narrow(Ty::Int, v));
        }
    }
}

/// A call of `multiply` without options is one.
proof fn lemma_times(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("multiply"@, args), f),
    ensures
        f == means::Function::Multiply,
{
    reveal_strlit("multiply");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal(says_function);
    reveal(opentide_semantics::form::function_form);
    reveal_with_fuel(opentide_semantics::canonical::member, 3);
    let j = call_json("multiply"@, args);
}

/// `-` before anything else is the row of `-x` over its value, kept to 32 bits
/// where the operand is an `integer`.
proof fn lemma_negative_general(
    l: Lower<'_>,
    after: Lower<'_>,
    of: Val,
    negated: Val,
    r: Val,
    given: Seq<Val>,
    operand: Expr,
    stands: Stands,
)
    requires
        keeps(l, after),
        proved(operand) ==> gives_expr(l, of, operand, stands),
        given =~= seq![of],
        filled_row(after, negated, "operator"@, "neg"@, given),
        get(negated.term.formal(), "bool"@) is None,
        of.ty is Int ==> narrowed(r.term, negated.term),
        !(of.ty is Int) ==> r.term == negated.term,
        r.ty == of.ty,
        r.one == of.one,
        operand.says matches Says::Number(s) ==> refused(seq!['-'] + s@) && !(read_number(
            seq!['-'] + s@,
        ) matches Some(Value::Int(_))),
        operand.says is Interval && agrees_interval(operand) && representable(
            meaning::span_of(operand),
        ) && !calendar(meaning::span_of(operand)) ==> meaning::span_of(operand) is None,
    ensures
        forall|e: Expr| #[trigger]
            negates(e, operand) && proved(e) ==> gives_expr(l, r, e, stands) && bare(
                l,
                r,
                e,
                stands,
            ),
{
    assert forall|e: Expr| #[trigger] negates(e, operand) && proved(e) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) && bare(l, r, e, stands) by {
        reveal_with_fuel(everywhere, 2);
        assert(proved(operand));
        assert(filled_row(after, negated, "operator"@, "neg"@, seq![of]));
        lemma_negative_row(l, after, of, negated, r, operand, stands);
        assert(get(r.term.formal(), "bool"@) is None);
        assert(const_of(r.term) is None);
        lemma_bare_plain(l, r, e, stands);
    }
}

/// `-` before anything else is the row of `-x` over its value.
#[verifier::spinoff_prover]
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
        of.ty is Int ==> narrowed(r.term, negated.term),
        !(of.ty is Int) ==> r.term == negated.term,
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
        assert(plainly(r.term.formal()));
        lemma_negative_shape(cols, l.aggs is Some, of, r, operand, e);
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            #![trigger fits(l, q, w, at), meaning::value(q, e)]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, e))
            &&& r.one ==> !(meaning::value(q, e) is List)
        } by {
            lemma_negative_worth(l, after, of, negated, r, operand, e, stands, q, w, at);
        }
    }
}

/// The same of one question.
proof fn lemma_negative_worth(
    l: Lower<'_>,
    after: Lower<'_>,
    of: Val,
    negated: Val,
    r: Val,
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
        !written_only(operand),
        of.ty is Int ==> narrowed(r.term, negated.term),
        !(of.ty is Int) ==> r.term == negated.term,
        operand.says matches Says::Number(s) ==> refused(seq!['-'] + s@) && !(read_number(
            seq!['-'] + s@,
        ) matches Some(Value::Int(_))),
        operand.says is Interval && agrees_interval(operand) && representable(
            meaning::span_of(operand),
        ) && !calendar(meaning::span_of(operand)) ==> meaning::span_of(operand) is None,
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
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
    assert(typed(q.cols, operand));
    assert(shaped(cols_of(l.env), of, operand));
    assert(of.ty == meaning::type_of(q.cols, operand));
    assert(agrees_range(q, e));
    if of.ty is Int {
        assert(row is Int || row is Missing);
    }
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

/// The row of an operator that the profile has, over these arguments.
///
/// Each of these rows is a call that has one hole for each argument, takes no type and
/// gives no list, so nothing is held or converted around it as `filled` does. Where the
/// expression is too large to be written, the engine is asked for the operator.
#[verus_spec(r =>
    requires
        name@ == "neg"@ && args@.len() == 1 || name@ == "mod"@ && args@.len() == 2,
    ensures
        forall|l: Lower<'_>| #[trigger] filled_row(l, r, "operator"@, name@, args@),
        get(r.term.formal(), "bool"@) is None,
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
)]
fn operator_row(name: &str, args: Vec<Val>) -> Val {
    proof! {
        reveal_strlit("neg");
        reveal_strlit("mod");
        reveal_strlit("operator");
    }
    let called = if name == "neg" { "-" } else { "%" };
    proof_decl! { let ghost given = args@; }
    let filled = match rows().row("operator", name) {
        Some(row) => row_over(row, &args),
        None => None,
    };
    proof_decl! { let ghost asked = filled is None; }
    let term = match filled {
        Some(of) => of,
        None => boxed_call(called, args),
    };
    let r = Val {
        term,
        ty: Ty::Unknown,
        one: false,
    };
    proof! {
        assert forall|l: Lower<'_>| #[trigger] filled_row(l, r, "operator"@, name@, given) by {
            lemma_operator_row(l, r, name@, called@, given, asked);
        }
    }
    r
}

/// 2 to the 32nd. A whole number times it has 64 bits exactly where the number
/// has 32.
#[verus_verify]
const SPREAD: i64 = 0x1_0000_0000;

/// A whole number as `integer` has it: null past 32 bits. A module computes with
/// 64, so the number is multiplied by [`SPREAD`] and divided by it again. That
/// writes it once, however large it is.
#[verus_spec(r =>
    ensures
        narrowed(r, of),
)]
pub(super) fn within_32_bits(of: Term) -> Term {
    let scale = whole(SPREAD);
    let again = whole(SPREAD);
    proof_decl! {
        let ghost written = of;
        let ghost scaled = scale;
        let ghost under = again;
    }
    let factors = vec![of, scale];
    proof! { assert(factors@ =~= seq![written, scaled]); }
    let spread = Term::call("multiply", factors);
    proof_decl! { let ghost product = spread; }
    let sides = vec![spread, again];
    proof! { assert(sides@ =~= seq![product, under]); }
    let divided = Term::call("divide", sides);
    proof_decl! { let ghost first = divided; }
    let r = divided.with("result", "truncate");
    proof! {
        lemma_within(written, scaled, under, product, first, r);
    }
    r
}

/// Whether two numbers that the query writes out have a sum, difference or
/// product of 32 bits.
#[verus_spec(r =>
    ensures
        r ==> room_spec(*left, operator, *right),
)]
#[expect(clippy::collapsible_match, reason = "the form the proof reads")]
fn has_room(left: &Val, operator: Sign, right: &Val) -> bool {
    match (left.int(), right.int()) {
        (Some(a), Some(b)) => {
            if is_32_bits(a) && is_32_bits(b) {
                proof! {
                    assert(-0x4000_0000_0000_0000int <= a * b <= 0x4000_0000_0000_0000int) by (nonlinear_arith)
                        requires
                            -0x8000_0000int <= a <= 0x7fff_ffffint,
                            -0x8000_0000int <= b <= 0x7fff_ffffint,
                    ;
                }
                match operator {
                    Sign::Plus => is_32_bits(a + b),
                    Sign::Minus => is_32_bits(a - b),
                    Sign::Times => is_32_bits(a * b),
                    Sign::Over | Sign::Modulo => false,
                }
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Whether a whole number is one of an `integer`.
#[verus_spec(r =>
    ensures
        r == of_32_bits(n as int),
)]
#[expect(clippy::manual_range_contains, reason = "the form the proof reads")]
fn is_32_bits(n: i64) -> bool {
    n >= -0x8000_0000 && n <= 0x7fff_ffff
}

/// A sum, a difference or a product of two values, kept to the 32 bits of an
/// `integer` where that is its type and the numbers do not say that it has them.
#[verus_spec(r =>
    requires
        is_plain(operator),
    ensures
        r.ty == ty,
        r.one,
        bare_term(r.term),
        exists|room: bool| #[trigger] plain_worth(left, right, r, operator, room),
)]
fn plain_step(left: Val, operator: Sign, right: Val, ty: Ty) -> Val {
    let room = has_room(&left, operator, &right);
    let narrows = matches!(ty, Ty::Int) && !room;
    proof_decl! {
        let ghost lt = left.term;
        let ghost rt = right.term;
        let ghost kept_room = room;
    }
    let args = vec![left.term, right.term];
    proof_decl! { let ghost given = args@; }
    let call = match operator {
        Sign::Minus => Term::call("subtract", args),
        Sign::Times => Term::call("multiply", args),
        _ => Term::call("add", args),
    };
    proof! {
        assert(given =~= seq![lt, rt]);
        lemma_plain_call(call, given, operator);
    }
    let term = if narrows { within_32_bits(call) } else { call };
    proof! {
        lemma_plain_term(call, term, lt, rt, operator, narrows);
        reveal(plain_worth);
        assert(plain_worth(left, right, Val { term, ty, one: true }, operator, kept_room));
    }
    Val::one(term, ty)
}

/// Whether an expression says that it is an `unsigned_long`. A column does not,
/// and reads as a `long`.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_spec(r =>
    ensures
        r == lowered_unsigned(*of),
)]
fn is_unsigned(of: &Expr) -> bool {
    match &of.says {
        Says::Call(call) => {
            proof! { reveal_strlit("to_unsigned_long"); reveal_strlit("to_ulong"); reveal_strlit("to_ul"); }
            call.name.as_str() == "to_unsigned_long"
                || call.name.as_str() == "to_ulong"
                || call.name.as_str() == "to_ul"
        }
        Says::Cast(_, to) => {
            proof! { reveal_strlit("unsigned_long"); }
            to.as_str() == "unsigned_long"
        }
        Says::Chain(first, _) => is_unsigned(first),
        _ => false,
    }
}

/// Two whole numbers divided, cut toward zero. The smallest number of their
/// type by -1 is itself, which neither `integer` nor the 64 bits of a module
/// would give.
#[verus_spec(r =>
    ensures
        bare_term(r),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
            stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) && plainly(
                left.term.formal(),
            ) && plainly(right.term.formal()) && whole_one(a) && whole_one(b) && written_ints(
                left,
                right,
                a,
                b,
            ) ==> stays_worth(
                w,
                r,
                at,
                whole_value(least as int, a, b),
            ),
)]
fn whole_quotient(left: Val, right: Val, least: i64) -> Term {
    if told_apart(&left, &right, least) {
        let r = divided(&left, &right, false);
        proof! {
            assert forall|w: World, at: Scope, a: Value, b: Value|
                stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b)
                    && written_ints(left, right, a, b) implies #[trigger] stays_worth(
                w,
                r,
                at,
                whole_value(least as int, a, b),
            ) by {
                lemma_told_apart(left, right, least as int, a, b);
            }
        }
        return r;
    }
    proof_decl! {
        let ghost first = left;
        let ghost second = right;
    }
    let (sides, held) = held(vec![left, right]);
    proof_decl! {
        let ghost kept_sides = sides@;
        let ghost kept_held = held@;
    }
    let body = truncated_quotient(&sides[0], &sides[1], least);
    proof_decl! { let ghost body_term = body; }
    let r = bound(body, held);
    proof! {
        lemma_whole_bound(first, second, kept_sides, kept_held, body_term, r, least as int);
    }
    r
}

/// Whether a number that the query writes says that one side is not the
/// smallest number or the other not -1.
#[verus_spec(r =>
    ensures
        r ==> (int_of(*left) matches Some(n) && n != least as int) || (int_of(*right) matches Some(
            n,
        ) && n != -1int),
)]
fn told_apart(left: &Val, right: &Val, least: i64) -> bool {
    let first = match left.int() {
        Some(n) => n != least,
        None => false,
    };
    let second = match right.int() {
        Some(n) => n != -1,
        None => false,
    };
    first || second
}

/// The same of two sides that a module writes as they are: the smallest number of
/// the type by -1 is itself, and any other pair is divided.
#[verus_spec(r =>
    ensures
        bare_term(r),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, left.term, here, a), worth(w, right.term, here, b)]
            worth(w, left.term, here, a) && worth(w, right.term, here, b) && whole_one(a)
                && whole_one(b) ==> worth(w, r, here, whole_value(least as int, a, b)),
)]
fn truncated_quotient(left: &Val, right: &Val, least: i64) -> Term {
    let quotient = divided(left, right, false);
    proof_decl! { let ghost other = quotient; }
    let first = is_one_number(&left.term, least);
    let second = is_one_number(&right.term, -1);
    proof_decl! {
        let ghost one_of = first;
        let ghost two_of = second;
    }
    let parts = vec![first, second];
    proof_decl! { let ghost both = parts@; }
    let wraps = Predicate::all(parts);
    proof_decl! { let ghost asked = wraps; }
    let found = whole(least);
    proof_decl! { let ghost least_term = found; }
    let cases = vec![(wraps, found)];
    proof_decl! { let ghost all_cases = cases@; }
    let r = Term::choose(cases, Some(quotient));
    proof! {
        assert(all_cases =~= seq![(asked, least_term)]);
        assert(both =~= seq![one_of, two_of]);
        lemma_wrap_choice(*left, *right, least, other, asked, least_term, both, r);
    }
    r
}

/// Whether a value is this number. A list of several is none.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value|
            #![trigger worth(w, *of, here, v)]
            worth(w, *of, here, v) && whole_one(v) ==> forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> comes_to(
                    w,
                    p,
                    here,
                    only(eq_truth(v, number as int)),
                ),
)]
fn is_one_number(of: &Term, number: i64) -> Predicate {
    let numbers = vec![whole(number)];
    proof_decl! { let ghost written = numbers@; }
    let first = Predicate::test(of.again(), Op::Eq(None), numbers, Truth::Unknown);
    proof_decl! { let ghost made = first; }
    let r = first.elements(Elements::Single);
    proof! {
        assert(tests_these(r, made, *of, Op::Eq(None), written, true));
        assert forall|w: World, here: Scope, v: Value|
            worth(w, *of, here, v) && whole_one(v) implies forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> comes_to(w, p, here, only(eq_truth(v, number as int))) by {
            assert(worth(w, written[0], here, Value::Int(number as int)));
            let vs = seq![Value::Int(number as int)];
            assert(forall|i: int| 0 <= i < written.len() ==> worth(w, #[trigger] written[i], here, vs[i]));
            lemma_tests_say_here(
                w, r, made, *of, Op::Eq(None), means::Op::Eq, written, true, here, v, vs,
            );
            lemma_eq_truth(w, v, number as int);
        }
    }
    r
}

/// One side by the other, as a real or cut toward zero.
#[verus_spec(r =>
    ensures
        bare_term(r),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_worth(w, left.term, at, a), stays_worth(w, right.term, at, b)]
            stays_worth(w, left.term, at, a) && stays_worth(w, right.term, at, b) ==> stays_worth(
                w,
                r,
                at,
                divide(
                    one(a),
                    one(b),
                    if fractional {
                        Quotient::Real
                    } else {
                        Quotient::Truncate
                    },
                ),
            ),
        forall|w: World, here: Scope, a: Value, b: Value|
            #![trigger worth(w, left.term, here, a), worth(w, right.term, here, b)]
            worth(w, left.term, here, a) && worth(w, right.term, here, b) ==> worth(
                w,
                r,
                here,
                divide(
                    one(a),
                    one(b),
                    if fractional {
                        Quotient::Real
                    } else {
                        Quotient::Truncate
                    },
                ),
            ),
)]
fn divided(left: &Val, right: &Val, fractional: bool) -> Term {
    let l = left.term.again();
    let r = right.term.again();
    proof_decl! {
        let ghost lt = l;
        let ghost rt = r;
    }
    let args = vec![l, r];
    proof_decl! { let ghost given = args@; }
    let call = Term::call("divide", args);
    proof! { assert(given =~= seq![lt, rt]); }
    if fractional {
        let term = call.with("result", "real");
        proof! {
            lemma_divide_real_call(call, term, given);
            lemma_divided_term(call, term, *left, *right, lt, rt, Quotient::Real);
        }
        term
    } else {
        let term = call.with("result", "truncate");
        proof! {
            lemma_divide_truncate_bare(call, term, given);
            lemma_divided_term(call, term, *left, *right, lt, rt, Quotient::Truncate);
        }
        term
    }
}

/// The names of the sides of no known type, between `/`.
#[verus_spec(r =>
    ensures
        r@ == undecided_names(*left, *right),
)]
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
    proof! { assert(of@ =~= undecided_names(*left, *right)); }
    of
}

/// Whether a number can be the base of a logarithm.
// unproved(library): `f64::abs`, which vstd does not specify.
#[verus_verify(external_body)]
fn is_base(n: f64) -> bool {
    n > 0.0 && (n - 1.0).abs() > 0.0
}

/// Ten to the power of `digits`, which is 15 at most.
fn power_of_ten(digits: u32) -> i64 {
    10_i64.pow(digits)
}

/// `CEIL`, `FLOOR` and `ROUND` without decimals of what may be a list: a list of whole
/// numbers as it is (`EVALUATOR_IDENTITY` in `Round.java`), and else what is made of
/// one value.
// unproved(pending #5242)
#[cfg_attr(verus_keep_ghost, verifier::external)]
pub(super) fn whole_or(of: Term, made: Term) -> Term {
    let other = Term::call("list_filter", vec![of.again()])
        .with("as", "v")
        .with("where", Predicate::not(element_is("int")));
    let none = Term::call("size", vec![other]);
    let none = Predicate::test(none, Op::Eq(None), vec![whole(0)], Truth::False);
    Term::choose(vec![(none, of)], Some(made))
}

/// Whether a value is one whole number.
// unproved(pending #5242)
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn is_whole(of: Term) -> Predicate {
    let kind = Term::call("type_of", vec![of]);
    Predicate::test(kind, Op::Eq(None), vec![Term::text("int")], Truth::False)
}

/// One `unsigned_long` less another: null below zero
/// (`unsignedLongSubtractExact` in `NumericUtils.java`).
// unproved(pending #5242)
#[verus_verify(external_body)]
fn unsigned_difference(left: Val, right: Val) -> Term {
    let (sides, held) = held(vec![left, right]);
    let not_below = Predicate::test(
        sides[0].term.again(),
        Op::Ge,
        vec![sides[1].term.again()],
        Truth::False,
    );
    let less = Term::call(
        "subtract",
        vec![sides[0].term.again(), sides[1].term.again()],
    );
    bound(Term::choose(vec![(not_below, less)], None), held)
}

/// The nearest whole number, halves away from zero.
fn to_nearest(of: Term) -> Term {
    Term::call("round", vec![of]).with("half", "away")
}

#[cfg(test)]
mod tests {
    use super::is_base;

    #[test]
    fn a_base_is_above_zero_and_not_one() {
        assert!(is_base(2.0));
        assert!(is_base(0.5));
        assert!(is_base(f64::MAX));
        assert!(!is_base(1.0));
        assert!(!is_base(0.0));
        assert!(!is_base(-2.0));
        assert!(!is_base(f64::NAN));
    }
}
