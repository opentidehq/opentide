//! Numbers: the signs, the operators, `LOG` and `ROUND`.
//!
//! Verus: pending #5242

use opentide_esql::reading::{Expr, Says, Sign};

use super::expr::{Lower, Stands, constant, pure, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{chain_step, gives_call, gives_chain, gives_expr, keeps, negates};
use super::once::{bound, held};
use super::value::{Length, Ty, Val, number};
use crate::form::{Constant, Duration, Term, copy};
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// `-a`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|of: Expr| #[trigger] negates(of, *operand) ==> gives_expr(*old(self), r, of, stands),
    )]
    pub(super) fn negative(&mut self, operand: &Expr, stands: Stands) -> Val {
        if let Says::Number(written) = &operand.says
            && let Some((of, ty)) = number(&negated_number(written))
        {
            return constant(of, ty);
        }
        if let Some(of) = self.fixed_span(operand)
            && let Some(of) = of.checked_neg()
        {
            return constant(Constant::Duration(Duration(of)), Ty::Span);
        }
        let of = self.value(operand, stands);
        if matches!(of.ty, Ty::Int | Ty::Unknown) {
            self.narrow = true;
        }
        let (ty, one) = (of.ty, of.one);
        let negated = self.filled("operator", "neg", "-", vec![of]);
        Val {
            term: negated.term,
            ty,
            one,
        }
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
        if matches!(ty, Ty::Int | Ty::Unknown) && !(left.literal() && right.literal()) {
            self.narrow = true;
        }
        let term = match operator {
            Sign::Minus => Term::call("subtract", vec![left.term, right.term]),
            Sign::Times => Term::call("multiply", vec![left.term, right.term]),
            Sign::Modulo => {
                let of = self.filled("operator", "mod", "%", vec![left, right]);
                return Val::one(of.term, ty);
            }
            Sign::Over => match ty {
                Ty::Int | Ty::Long => divided(&left, &right, "truncate"),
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

/// A number with a `-` before it, as the query would write it.
// unproved(pending #5242)
pub fn negated_number(written: &str) -> String {
    let mut of = String::from("-");
    of.push_str(written);
    of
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
