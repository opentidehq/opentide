//! The operators of an expression: `+`, `.`, arithmetic, comparisons, `IN` and `LIKE`.

#[cfg(verus_keep_ghost)]
use super::sides::told_both;
use super::sides::{Ask, by_lists, compared_as, plainly_asked, weighed};
#[cfg(verus_keep_ghost)]
use super::{Meant, compare_holds, cut_free};
use super::{Val, is};
use crate::form::{Choice, Op, Predicate, Term};
use crate::spl::Lowering;
use crate::spl::plain::Sign;
use crate::spl::table::Kind;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
use crate::words::{As, Case, Elements, Truth, Wildcards};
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
        let ask = if left.only_text() || right.only_text() {
            Ask::Texts
        } else if left.only_number() || right.only_number() {
            Ask::Numbers
        } else {
            Ask::Either
        };
        let equality = matches!(sign, Sign::Eq | Sign::Ne);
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

    /// `x IN (a, b)`, which is `x=a OR x=b`: one test where its values are of one
    /// type.
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn one_of(&mut self, place: ByteSpan, tested: &Val, values: Vec<Val>) -> Predicate {
        let texts = values.iter().all(Val::wants_text);
        let numbers = values.iter().all(|v| v.integer().is_some());
        if texts && tested.kind != Kind::Time {
            let values = values.into_iter().map(|v| v.term).collect();
            return Predicate::test(tested.plain(), Op::Eq(None), values, Truth::False)
                .converted(As::Str);
        }
        if numbers {
            let values = values.into_iter().map(|v| v.term).collect();
            return Predicate::test(tested.plain(), Op::Eq(None), values, Truth::False)
                .converted(As::Number)
                .elements(Elements::Single);
        }
        let of = values
            .into_iter()
            .map(|v| self.compare(place, Sign::Eq, tested, &v))
            .collect();
        Predicate::some_of(of)
    }

    // unproved(pending #5244)
    #[verus_verify(external_body)]
    pub(super) fn like(&self, tested: &Val, pattern: &Val) -> Option<Predicate> {
        // A backslash escapes nothing here, as it would in the module.
        let written = pattern.literal()?.replace('\\', "\\\\");
        Some(is(
            tested.plain(),
            Op::Glob(Choice::of(Case::Exact), Wildcards::Sql),
            Term::text(&written),
        ))
    }
}
