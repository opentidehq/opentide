//! Numbers: the signs, `LOG` and `ROUND`.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;

use super::expr::{Lower, Stands, whole};
use super::value::{Ty, Val};
use crate::form::{Constant, Term, copy};

impl Lower<'_> {
    /// `LOG` of the last argument, to the base of the first of two.
    // unproved(pending #5242)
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
            let real = Term::call("cast", vec![of.term]).with("to", "real");
            let scaled = to_nearest(Term::call("multiply", vec![real, whole(scale)]));
            Term::call("divide", vec![scaled, whole(scale)]).with("result", "real")
        };
        Some(Val::one(term, of.ty))
    }
}

/// Whether a number can be the base of a logarithm.
// unproved(pending #5242)
fn is_base(n: f64) -> bool {
    n > 0.0 && (n - 1.0).abs() > 0.0
}

/// Ten to the power of `digits`, which is 15 at most.
// unproved(pending #5242)
fn power_of_ten(digits: u32) -> i64 {
    10_i64.pow(digits)
}

/// The nearest whole number, halves away from zero.
// unproved(pending #5242)
fn to_nearest(of: Term) -> Term {
    Term::call("round", vec![of]).with("half", "away")
}
