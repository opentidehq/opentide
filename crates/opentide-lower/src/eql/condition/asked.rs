//! What only Elasticsearch says of an event.

#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is, lemma_settled};
use super::{Cond, Lower, sign_text};
#[cfg(verus_keep_ghost)]
use super::{lemma_placed_worth, lemma_truth_of, truth_of, written_as_values};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{boxed_run, of_values, text_of_sign, twice_box};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, asked, given, source_at};
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::told::{self, true_when, worth};
use crate::words::Truth;
use opentide_eql::reading::{Expr, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as MeansValue;
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// A box of the part that is asked: it is given what the query writes of it too, so
    /// that no other question shares its answer.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> true_when(w, r, at, asked(q, name@, self.asking)),
    )]
    pub(super) fn boxed_part(&self, name: &str) -> Predicate {
        let written = self.written(self.asking);
        let value = self.asked_of_event(name, Some(written));
        proof_decl! { let ghost bare = value; }
        // Its place says that what stands within the part is kept in it.
        let of = value.at(self.s.place(self.asking), self.s.via());
        proof_decl! { let ghost placed = of; }
        let truth = Predicate::truth(of);
        proof_decl! { let ghost truth_is = truth; }
        let r = Predicate::settle(truth);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies true_when(w, r, at, asked(q, name@, self.asking)) by {
                let args = given(q, written_as_values(Some(written)));
                let v = told::answer(q.env, name@, args);
                assert(written_as_values(Some(written)) =~= seq![MeansValue::Str(source_at(q.query, self.asking))]);
                assert(worth(w, bare, at, v));
                lemma_placed_worth(w, placed, bare, at, v);
                lemma_truth_of(w, truth_is, placed, at, v);
                lemma_settled(w, r, truth_is, at, asked(q, name@, self.asking));
            }
        }
        r
    }

    /// A comparison that a box says.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at)
                    ==> answers(w, r, at, Some(asked(q, text_of_sign(sign), old(self).asking))),
    )]
    pub(super) fn not_followed(&mut self, left: &Expr, right: &Expr, sign: Sign) -> Cond {
        self.start(false);
        // What they read is not in the box: this notes each column that the event has.
        self.value(left);
        self.value(right);
        let holds = self.boxed_part(sign_text(sign));
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies self.fits(q, w, at) by {}
        }
        self.answered(holds, false)
    }

    /// A part that no event is asked about, whatever it says.
    #[verus_spec(
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            final(self).reads == old(self).reads,
    )]
    pub(super) fn unasked(&mut self, of: &Expr) {
        self.s
            .leave_out(of.at, "a comparison with `null` is neither true nor false");
    }

    /// Whether a value that is never minus zero is that.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            final(self).reads == old(self).reads,
            forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false),
    )]
    pub(super) fn never(&mut self, of: &Expr) -> Predicate {
        self.s
            .leave_out(of.at, "a whole number and a field are never minus zero");
        let r = Predicate::literal(Truth::False);
        proof! {
            assert(truth_of(false) == Truth::False);
            assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false) by {
                lemma_is(w, r, at, false);
            }
        }
        r
    }
}

verus! {

/// Whether a condition was lowered and nothing else of the query was touched.
pub(super) open spec fn followed(old: Lower, new: Lower) -> bool {
    &&& new.goes_on(old)
    &&& new.asking == old.asking
    &&& new.merged == old.merged
}

/// Whether `r` is what the meaning says of two values compared, where neither is a
/// condition and only the left one may read a field.
pub(super) open spec fn compares(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr) -> bool {
    forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) ==> answers(
            w,
            r,
            at,
            of_values(q, whole, old.asking, left, sign, right),
        )
}

/// Whether nothing in it is left to Elasticsearch because of a `null`, nor because
/// another `==` may make a list of it.
pub(super) open spec fn followable(old: Lower, left: Expr, sign: Sign, right: Expr) -> bool {
    forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger old.fits(q, w, at), old.merged.is_of(whole)]
        old.fits(q, w, at) && old.merged.is_of(whole) ==> !boxed_run(q, left, sign, right)
            && !twice_box(q, whole, left, sign, right)
}

} // verus!
