//! `IN`: of values, of tuples and of a query.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;
use opentide_esql::reading::Says;

use super::compared::equal;
use super::condition::{as_condition, negated_if};
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::keeps;
use crate::form::{Argument, Boxed, Predicate, Term, Why};
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// `IN`, with its values, a query or tuples.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn one_of(&mut self, expr: &Expr, under_not: bool, stands: Stands) -> Predicate {
        match &expr.says {
            Says::InTuples(left, negated) => {
                let mut args = Vec::new();
                let mut i = 0;
                while i < left.len() {
                    args.push(Argument::Of(self.value(&left[i], stands).term));
                    i += 1;
                }
                let of = Boxed::new("IN", Why::Unsupported, args);
                let place = self.s.place(expr.at);
                let of = Predicate::truth(Term::boxed(of).at(place, self.s.via()));
                negated_if(*negated, of)
            }
            Says::InQuery(left, negated, sub) => {
                let left = self.value(left, stands);
                let of = self.in_subquery(left, sub);
                negated_if(*negated, of)
            }
            Says::In(left, negated, parts) => {
                // One of one text is `==`.
                if let Some((read, lower, says)) = self.one_text_in_case(left, parts, stands) {
                    return self.equal_in_case(read, lower, &says, *negated, under_not, stands);
                }
                let left = self.value(left, stands);
                let values = self.values(parts, stands);
                let of = equal(left, values);
                if *negated { of.negated() } else { of }
            }
            _ => {
                let of = self.value(expr, stands);
                as_condition(of)
            }
        }
    }

    /// What a call of `TO_LOWER` or `TO_UPPER` reads, where an `IN` of it has
    /// one value, a text.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn one_text_in_case<'e>(
        &self,
        of: &'e Expr,
        values: &[Expr],
        stands: Stands,
    ) -> Option<(&'e Expr, bool, String)> {
        if values.len() != 1 || stands.several {
            return None;
        }
        let (read, lower) = self.cased(of)?;
        Some((read, lower, self.string(&values[0])?))
    }
}
