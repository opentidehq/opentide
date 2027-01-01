//! The comparisons of an expression.

use super::Val;
#[cfg(verus_keep_ghost)]
use super::sides::told_both;
use super::sides::{Ask, by_lists, compared_as, plainly_asked, weighed};
#[cfg(verus_keep_ghost)]
use super::{Meant, compare_holds, cut_free};
use crate::form::Predicate;
use crate::spl::Lowering;
use crate::spl::plain::Sign;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
use crate::words::Elements;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    /// Two values compared, at a place of the search.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                #[trigger] told_both(*left, *right, w, at, a, b) ==> true_when(
                    w,
                    r,
                    at,
                    compare_holds(sign, a, b),
                ),
    )]
    pub(super) fn compare(
        &mut self,
        place: ByteSpan,
        sign: Sign,
        left: &Val,
        right: &Val,
    ) -> Predicate {
        if plainly_asked(sign, left, right) {
            proof! { old(self).lemma_aside_self(); }
            return weighed(sign, left, right);
        }
        // Splunk goes by the type that the row's value has, which a module does not keep:
        // the sides are read as most rows have them.
        self.guess(place);
        let equality = matches!(sign, Sign::Eq | Sign::Ne);
        // A `+` of two fields is a number in most rows that an order is asked of, and a number
        // that is computed stands before or after no text: `n>a+s`.
        let computed = !equality && (left.adds_fields() || right.adds_fields());
        let ask = if left.only_text() || right.only_text() {
            Ask::Texts
        } else if left.only_number() || right.only_number() || computed {
            Ask::Numbers
        } else {
            Ask::Either
        };
        if equality && left.list && right.list {
            // Two lists are equal where they are the same, never where they share a value.
            return by_lists(sign, ask, left, right);
        }
        let how = if equality && !matches!(ask, Ask::Numbers) {
            Elements::Any
        } else {
            Elements::Single
        };
        compared_as(sign, ask, how, left, right)
    }
}
