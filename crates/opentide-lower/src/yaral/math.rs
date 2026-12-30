//! Arithmetic and `if` as values.
//!
//! Verus: pending #5246

use opentide_yaral::reading::{Operator, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::gives_value;
use super::shape::{HIGH, height};
use super::{Ctx, Lowering};
use crate::form::{Constant, Term, Why};

verus! {

/// Whether [`Lowering::arithmetic`] and [`Lowering::conditional`] are proved of
/// a part. They are not yet: no part is covered.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool {
    false
}

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// `if(a, b)` and `if(a, b, c)` as a value.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            covered(*expr, depth as nat) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    pub(super) fn conditional(
        &mut self,
        expr: &Part,
        parts: &[Part],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        let [when, then, rest @ ..] = parts else {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        };
        if rest.len() > 1 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let when = self.truth(when, ctx, depth + 1);
        let then = self.value(then, ctx, depth + 1);
        let otherwise = match rest.first() {
            Some(other) => self.value(other, ctx, depth + 1),
            // The default is the zero value: 0 for a number.
            None => Term::constant(Constant::Int(0)).at(self.session.place(at), self.session.via()),
        };
        Term::choose(vec![(when, then)], Some(otherwise))
            .at(self.session.place(at), self.session.via())
    }

    /// A chain of arithmetic as a value.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            covered(*expr, depth as nat) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    pub(super) fn arithmetic(
        &mut self,
        expr: &Part,
        first: &Part,
        rest: &[(Operator, Part)],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        // Forty operands: the first and what follows each operator.
        if rest.len() >= 40 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let mut all = self.value(first, ctx, depth + 1);
        for (operator, part) in rest {
            let part = self.value(part, ctx, depth + 1);
            let name = match operator {
                Operator::Add => "add",
                Operator::Subtract => "subtract",
                Operator::Multiply => "multiply",
                Operator::Divide => "divide",
                Operator::Modulo => "modulo",
            };
            all = Term::call(name, vec![all, part]);
            all = match name {
                // A quotient is a float: `(2/1)` is how the page makes one.
                "divide" => all.with("result", "real"),
                "modulo" => all.with("result", "truncate"),
                _ => all,
            };
            all = all.at(self.session.place(at), self.session.via());
        }
        if height(all.draft()) > HIGH {
            return self.boxed_term(expr, "yaral.nesting", Why::Unsupported, ctx);
        }
        all
    }
}
