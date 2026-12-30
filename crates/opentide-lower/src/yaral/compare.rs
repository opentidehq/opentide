//! Comparisons.
//!
//! Verus: pending #5246

#[cfg(verus_keep_ghost)]
use super::expr::gives_truth;
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, written_as};
use std::slice;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

use opentide_yaral::reading::{Call, Kind, Part, Sign};

use super::expr::{is_literal, regex_literal};
use super::fields;
use super::funcs::string_of;
use super::kinds::Typed;
pub(super) use super::words::grouped_fields;
use super::{Ctx, Lowering};
use crate::form::{Op, Predicate};
use crate::words::{As, Truth};

/// What a comparison's operator is, with its sense.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Compare {
    // unproved(pending #5246)
    pub(super) const fn read(sign: Sign) -> Self {
        match sign {
            Sign::Eq => Self::Eq,
            Sign::Ne => Self::Ne,
            Sign::Lt => Self::Lt,
            Sign::Le => Self::Le,
            Sign::Gt => Self::Gt,
            Sign::Ge => Self::Ge,
        }
    }

    /// The same comparison with its sides the other way round.
    pub(super) const fn swapped(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            other => other,
        }
    }
}

impl Lowering<'_, '_> {
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    pub(super) fn comparison(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.comparison_of(expr, ctx, depth)
    }

    // unproved(pending #5246)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            super::funcs::covered_truth(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    pub(super) fn call_truth(&mut self, expr: &Part, of: &Call, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.call_truth_of(expr, of, ctx, depth)
    }

    // unproved(pending #5246)
    pub(super) fn comparison_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let Kind::Compare(left, sign, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let (mut left, mut right): (&Part, &Part) = (left, right);
        let mut op = Compare::read(*sign);
        let nocase = *nocase;
        if let Some(pattern) = regex_literal(right).or_else(|| regex_literal(left)) {
            let other = if regex_literal(right).is_some() {
                left
            } else {
                right
            };
            if !matches!(op, Compare::Eq | Compare::Ne) {
                return self.boxed_truth(expr, ctx);
            }
            let other = self.value(other, ctx, depth + 1);
            // `!=` is `not =`: it holds where the value is missing.
            return if op == Compare::Ne {
                self.pattern(other, slice::from_ref(pattern), nocase, at, Truth::True)
                    .negated()
            } else {
                self.pattern(other, slice::from_ref(pattern), nocase, at, Truth::False)
            };
        }
        if let Some(found) = self.grouped(left, right, op, nocase, ctx, at) {
            return found;
        }
        if is_literal(left) && !is_literal(right) {
            std::mem::swap(&mut left, &mut right);
            op = op.swapped();
        }
        let textual = string_of(right).is_some();
        let bounds_a_window = matches!(left.is, Kind::Bound(_));
        let enums = [left, right].map(|side| matches!(self.typed(side), Typed::Enum(_)));
        if enums.contains(&true) && !matches!(op, Compare::Eq | Compare::Ne) {
            // They compare by the numbers of the values, which the catalogue
            // does not have.
            return self.boxed_as(expr, "yaral.enum_order", ctx);
        }
        let case = self.case_between(nocase, left, right);
        let left = self.value(left, ctx, depth + 1);
        let right = self.value(right, ctx, depth + 1);
        let negated = op == Compare::Ne;
        let test = match op {
            Compare::Eq | Compare::Ne => Op::Eq(case),
            Compare::Lt => Op::Lt,
            Compare::Le => Op::Le,
            Compare::Gt => Op::Gt,
            Compare::Ge => Op::Ge,
        };
        // What is still missing here is a zero value without a name, which is
        // no other value.
        let missing = if negated { Truth::True } else { Truth::False };
        let mut made = Predicate::test(left, test, vec![right], missing);
        if enums == [true, true] {
            made = made.both_missing(if negated { Truth::False } else { Truth::True });
        }
        // The page compares the bounds of a window with a timestamp's text.
        if bounds_a_window && textual {
            made = made.converted(As::Time);
        }
        if negated { made.negated() } else { made }
    }
}

/// The column of a reference a path reads.
#[verus_spec(r =>
    ensures
        exists|n: int|
            0 <= n <= path.steps@.len() && (forall|k: int|
                0 <= k < n ==> (#[trigger] path.steps@[k]) is Field) && (n < path.steps@.len()
                ==> !(path.steps@[n] is Field)) && r@ == written_as(
                #[trigger] all_said(path.steps@).take(n),
            ),
)]
pub(super) fn one_of_reference(path: &fields::Path) -> String {
    let mut plain = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            plain <= path.steps@.len(),
            forall|k: int| 0 <= k < plain ==> (#[trigger] path.steps@[k]) is Field,
        decreases path.steps@.len() - plain,
    ))]
    while plain < path.steps.len() && matches!(path.steps[plain], fields::Step::Field { .. }) {
        plain += 1;
    }
    let r = fields::written(slice_subrange(path.steps.as_slice(), 0, plain));
    proof! {
        assert(all_said(path.steps@.subrange(0, plain as int)) =~= all_said(path.steps@).take(
            plain as int,
        ));
    }
    r
}

verus! {

/// Whether [`Lowering::comparison`] is proved of a part. It is not yet: no part is covered.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool {
    false
}

} // verus!
