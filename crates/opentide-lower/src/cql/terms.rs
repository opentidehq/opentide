//! The builders that the functions of every part share: a call of two terms,
//! a quotient, a remainder, a comparison and a whole number, each at its place.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{Constant, Op, Predicate, Term};
use crate::words::Truth;

use super::Lowerer;

impl Lowerer<'_> {
    /// A call of two terms at one place.
    pub(super) fn two(&self, function: &str, a: Term, b: Term, at: ByteSpan) -> Term {
        self.at(Term::call(function, vec![a, b]), at)
    }

    /// `a / b`, rounded down.
    pub(super) fn quotient(&self, a: Term, b: Term, at: ByteSpan) -> Term {
        let of = Term::call("divide", vec![a, b]).with("result", "floor");
        self.at(of, at)
    }

    pub(super) fn remainder(&self, a: Term, b: i64, at: ByteSpan) -> Term {
        let b = self.whole(b, at);
        let of = Term::call("modulo", vec![a, b]).with("result", "floor");
        self.at(of, at)
    }

    /// A comparison of two values that are there.
    pub(super) fn holds(&self, a: Term, op: Op, b: Term, at: ByteSpan) -> Predicate {
        self.at(Predicate::test(a, op, vec![b], Truth::False), at)
    }

    pub(super) fn whole(&self, of: i64, at: ByteSpan) -> Term {
        self.at(Term::constant(Constant::Int(of)), at)
    }
}
