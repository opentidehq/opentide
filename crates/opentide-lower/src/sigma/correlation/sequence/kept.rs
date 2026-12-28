//! Which of the occurrences a correlation gives: every one, or one for each group and time frame.
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use opentide_sigma::rule::Word;
use vstd::prelude::*;

use super::super::super::unknown;
use super::super::Whole;
#[cfg(verus_keep_ghost)]
use super::super::grid::{is_width, width_of};
#[cfg(verus_keep_ghost)]
use super::frame::is_term;
#[cfg(verus_keep_ghost)]
use super::node::{field, lemma_reads_open, texts_of};
use super::of_first;
#[cfg(verus_keep_ghost)]
use super::picked::{is_kept, lemma_kept_reads, of_occurrence};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, From, Keys, Limit, Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
use crate::words::{KeepTies, MissingKey};

impl Whole<'_> {
    /// Every occurrence, or one that the engine picks for each group and time frame, which is the
    /// product's to say (`occurrences`). A time frame that slides is the one that ends at the last
    /// event. Without an order all rows of a key are tied, so a `keep` with its ties has each.
    #[verus_spec(r =>
        ensures
            is_width(width_of(*self)) ==> forall|p: means::Plan| #[trigger]
                says_plan(r.formal(), p) ==> is_kept(p, all, texts_of(keys@), width_of(*self)),
    )]
    pub(super) fn kept(&self, all: Plan, keys: &[&Word]) -> Plan {
        proof_decl! { let ghost (names, every) = (texts_of(keys@), all); }
        let mut per: Vec<Term> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq().map_values(|w: &&Word| *w) == keys@,
                names == texts_of(keys@),
                per@.len() == iter.index(),
                forall|j: int|
                    0 <= j < per@.len() ==> is_term(
                        (#[trigger] per@[j]).formal(),
                        field(of_occurrence(names, j)),
                    ),
        ))]
        for key in keys {
            per.push(Term::field(&of_first(key), None));
        }
        let last = Term::field("last", None);
        proof! { assert(is_term(last.formal(), field("last"@))); }
        per.push(self.frame(last, "last"));
        let why = unknown("occurrences");
        let ties = Choice::open(&why, KeepTies::All, KeepTies::Pick);
        proof! { lemma_reads_open(why, "occurrences"@, KeepTies::All, KeepTies::Pick); }
        proof_decl! { let ghost (terms, ties_are) = (per@, ties.formal()); }
        let none = Order(Vec::new());
        proof! { assert(none.formal()->List_0 =~= Seq::empty()); }
        let one = all.keep(
            Limit::by(From::Engine, 1),
            Keys::by(per, MissingKey::Same),
            none,
        );
        proof_decl! { let ghost first = one.formal(); }
        let r = one.with("ties", ties);
        proof! {
            if is_width(width_of(*self)) {
                assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies is_kept(
                    p, every, names, width_of(*self)) by {
                    lemma_kept_reads(first, r.formal(), p, every, terms, ties_are, names,
                        width_of(*self));
                }
            }
        }
        r
    }
}
