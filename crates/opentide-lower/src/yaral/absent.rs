//! Events that `condition` lets be absent, and how they are joined.
//!
//! An absent event has no values, so a condition on it says nothing. What is
//! joined with the events that have to be there is thus tested against what it
//! shares with the others that are there, and against no absent one.
//!
//! Where two that may be absent share nothing but what an event that has to be
//! there has too, the joins may come in any order. Two that are also tested
//! against each other may each fit the rest and not one another. Then a row has
//! the one or the other, whichever comes first, so they are joined once in each
//! order, and each order keeps the rows that no other gives.
//!
//! Proved here: which of them are tested against each other, how they are grouped, what has no
//! translation, the chains of the groups ([`Lowering::chains_around`]), which conditions the join of
//! a chain tests, and which rows each chain keeps, of which exactly one rotation keeps each pattern
//! of presence. A test of a condition is said by what [`Lowering::truth`] gives for its part, where
//! that is proved of it ([`all_covered`]); that of an interval by what `held` gives. What the rows
//! of all chains together hold is not proved. Those that are not tested against each other are
//! joined by `yaral::apart`, which is proved. What is known of the others by hand and by cases is
//! in the row of `yaral::absent_all` of `docs/internal/proofs.md`.
//!
//! Verus: proved in #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use super::apart::parted;
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::expr::{covered_truth, gives_truth, lemma_still};
#[cfg(verus_keep_ghost)]
use super::fits::{grows, has_own, proved_in, read_term};
#[cfg(verus_keep_ghost)]
use super::joins::is_full;
#[cfg(verus_keep_ghost)]
use super::joins::lets_twice;
#[cfg(verus_keep_ghost)]
use super::joins::{all_lack, entity_at, events_at, may_time};
#[cfg(verus_keep_ghost)]
use super::joins::{kept_well, well_kept};
#[cfg(verus_keep_ghost)]
use super::page::keeps_case;
use super::query::{Conjunct, Events};
use super::{Ctx, Lowering, Placeholder};
#[cfg(verus_keep_ghost)]
use crate::form::Chosen as _;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads, compares, dressed, each, each_says, lemma_dressed, lemma_dressed_term,
    lemma_plain_options, lemma_test, plainly, put_in, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_any_tells, lemma_not_present_tells, lemma_present_tells, tells,
    there as there_is, true_when, worth,
};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Elements, Quantor};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;

/// The most events that are joined in each order: of so many, every set is a
/// part of a circle, which the orders that start at each of them go around.
#[verus_verify]
const TOGETHER: usize = 3;

/// The most copies of a join that the orders of all of them make.
#[verus_verify]
const COPIES: usize = 6;

/// Inputs in the order of their joins, each with the conditions of its join.
pub(super) type Chain = Vec<(usize, Vec<Predicate>)>;

#[verus_verify]
impl Conjunct<'_> {
    /// The sets of inputs that may all be absent, of each of which the condition
    /// needs one.
    #[verus_spec(r =>
        ensures
            sets_kept(self.needs@) && btree_set_inv(optional) ==> {
                &&& forall|k: int| 0 <= k < r@.len() ==> open_need(
                    self.needs@,
                    optional@,
                    *#[trigger] r@[k],
                )
                &&& forall|n: int| 0 <= n < self.needs@.len()
                    && (#[trigger] self.needs@[n])@.subset_of(optional@) ==> listed(
                    r@,
                    self.needs@[n],
                )
                &&& r@.map_values(|set: &BTreeSet<usize>| *set) == open_of(self.needs@, optional@)
            },
    )]
    pub(super) fn open<'c>(&'c self, optional: &'c BTreeSet<usize>) -> Vec<&'c BTreeSet<usize>> {
        let mut out: Vec<&'c BTreeSet<usize>> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.needs@.len(),
                sets_kept(self.needs@) && btree_set_inv(optional) ==> {
                    &&& forall|k: int| 0 <= k < out@.len() ==> open_need(
                        self.needs@,
                        optional@,
                        *#[trigger] out@[k],
                    )
                    &&& forall|n: int| 0 <= n < i
                        && (#[trigger] self.needs@[n])@.subset_of(optional@) ==> listed(
                        out@,
                        self.needs@[n],
                    )
                    &&& out@.map_values(|set: &BTreeSet<usize>| *set) == open_of(
                        self.needs@.take(i as int),
                        optional@,
                    )
                },
            decreases self.needs@.len() - i,
        ))]
        while i < self.needs.len() {
            proof_decl! { let ghost had = out@; }
            proof! {
                if sets_kept(self.needs@) {
                    assert(btree_set_inv(&self.needs@[i as int]));
                }
            }
            if within(&self.needs[i], optional) {
                out.push(&self.needs[i]);
            }
            proof! {
                if sets_kept(self.needs@) && btree_set_inv(optional) {
                    let taken = self.needs@.take(i as int);
                    assert(self.needs@.take(i + 1) =~= taken.push(self.needs@[i as int]));
                    lemma_open_push(taken, self.needs@[i as int], optional@);
                    assert(out@.map_values(|set: &BTreeSet<usize>| *set) =~= open_of(
                        self.needs@.take(i + 1),
                        optional@,
                    ));
                    assert forall|k: int| 0 <= k < out@.len() implies open_need(
                        self.needs@,
                        optional@,
                        *#[trigger] out@[k],
                    ) by {
                        if k < had.len() {
                            assert(out@[k] == had[k]);
                        } else {
                            assert(*out@[k] == self.needs@[i as int]);
                        }
                    }
                    assert forall|n: int| 0 <= n < i + 1
                        && (#[trigger] self.needs@[n])@.subset_of(optional@) implies listed(
                        out@,
                        self.needs@[n],
                    ) by {
                        if n < i {
                            assert(listed(had, self.needs@[n]));
                            let k = choose|k: int| 0 <= k < had.len() && *#[trigger] had[k] == self.needs@[n];
                            assert(out@[k] == had[k]);
                        } else {
                            assert(*out@[had.len() as int] == self.needs@[n]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof! { assert(self.needs@.take(i as int) =~= self.needs@); }
        out
    }
}

verus! {

/// The sets of which every member may be absent, in their order.
pub(super) open spec fn open_of(needs: Seq<BTreeSet<usize>>, optional: Set<usize>) -> Seq<
    BTreeSet<usize>,
> {
    needs.filter(|set: BTreeSet<usize>| set@.subset_of(optional))
}

proof fn lemma_open_push(needs: Seq<BTreeSet<usize>>, one: BTreeSet<usize>, optional: Set<usize>)
    ensures
        open_of(needs.push(one), optional) == if one@.subset_of(optional) {
            open_of(needs, optional).push(one)
        } else {
            open_of(needs, optional)
        },
{
    reveal(Seq::filter);
    assert(needs.push(one).drop_last() =~= needs);
}

/// Whether a set is one of some, of which every member may be absent.
pub(super) open spec fn open_need(
    needs: Seq<BTreeSet<usize>>,
    optional: Set<usize>,
    set: BTreeSet<usize>,
) -> bool {
    exists|n: int| 0 <= n < needs.len() && #[trigger] needs[n] == set && set@.subset_of(optional)
}

/// Whether a list has a set.
pub(super) open spec fn listed(of: Seq<&BTreeSet<usize>>, set: BTreeSet<usize>) -> bool {
    exists|k: int| 0 <= k < of.len() && *#[trigger] of[k] == set
}

} // verus!

/// The members of a set.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::while_let_on_iterator,
        reason = "the invariant reads the iterator"
    )
)]
#[verus_spec(r =>
    ensures
        btree_set_inv(set) ==> forall|x: usize| #[trigger] r@.contains(x) <==> set@.contains(x),
)]
fn members(set: &BTreeSet<usize>) -> Vec<usize> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    let mut out: Vec<usize> = Vec::new();
    let mut all = set.iter();
    proof_decl! { let ghost listed = all.remaining(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            btree_set_inv(set) ==> listed.unref().to_set() == set@,
            btree_set_inv(set) ==> all.obeys_prophetic_iter_laws()
                && all.remaining().len() <= listed.len()
                && all.remaining() == listed.skip(listed.len() - all.remaining().len())
                && out@ == listed.unref().take(listed.len() - all.remaining().len()),
        ensures
            btree_set_inv(set) ==> all.remaining().len() == 0,
    ))]
    while let Some(input) = all.next() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        out.push(*input);
        proof! {
            if btree_set_inv(set) {
                let k = listed.len() - all.remaining().len() - 1;
                assert(listed.unref()[k] == *input);
                assert(out@ =~= listed.unref().take(k + 1));
            }
        }
    }
    proof! {
        if btree_set_inv(set) {
            assert(out@ =~= listed.unref());
            assert forall|x: usize| #[trigger] out@.contains(x) <==> set@.contains(x) by {
                assert(listed.unref().to_set().contains(x) <==> listed.unref().contains(x));
            }
        }
    }
    out
}

/// Whether a list has an input.
#[verus_spec(r =>
    ensures
        r == list@.contains(x),
)]
fn has(list: &[usize], x: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= list@.len(),
            forall|k: int| 0 <= k < i ==> list@[k] != x,
        decreases list@.len() - i,
    ))]
    while i < list.len() {
        if list[i] == x {
            proof! { assert(list@[i as int] == x); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether every member of a set is among some inputs.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        btree_set_inv(set) ==> r == forall|x: usize| #[trigger] set@.contains(x) ==> there@.contains(x),
)]
fn all_among(set: &BTreeSet<usize>, there: &[usize]) -> bool {
    let all = members(set);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> there@.contains(#[trigger] all@[k]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if !has(there, all[i]) {
            proof! {
                assert(all@.contains(all@[i as int]));
                if btree_set_inv(set) {
                    assert(set@.contains(all@[i as int]));
                }
            }
            return false;
        }
        i += 1;
    }
    proof! {
        if btree_set_inv(set) {
            assert forall|x: usize| #[trigger] set@.contains(x) implies there@.contains(x) by {
                assert(all@.contains(x));
                let k = choose|k: int| 0 <= k < all@.len() && all@[k] == x;
                assert(there@.contains(all@[k]));
            }
        }
    }
    true
}

/// Whether some member of a set is among some inputs.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        btree_set_inv(set) ==> r == meets_there(set@, there@),
)]
fn any_among(set: &BTreeSet<usize>, there: &[usize]) -> bool {
    let all = members(set);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> !there@.contains(#[trigger] all@[k]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if has(there, all[i]) {
            proof! {
                assert(all@.contains(all@[i as int]));
                if btree_set_inv(set) {
                    assert(set@.contains(all@[i as int]) && there@.contains(all@[i as int]));
                }
            }
            return true;
        }
        i += 1;
    }
    proof! {
        if btree_set_inv(set) {
            assert forall|x: usize| #[trigger] set@.contains(x) implies !there@.contains(x) by {
                assert(all@.contains(x));
                let k = choose|k: int| 0 <= k < all@.len() && all@[k] == x;
                assert(!there@.contains(all@[k]));
            }
        }
    }
    false
}

/// Whether one of some sets has an input.
#[verus_spec(r =>
    ensures
        (forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k])) ==> r == exists|
            k: int,
        | 0 <= k < open@.len() && (#[trigger] open@[k])@.contains(input),
)]
fn one_has(open: &[&BTreeSet<usize>], input: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= open@.len(),
            (forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k]))
                ==> forall|k: int| 0 <= k < i ==> !(#[trigger] open@[k])@.contains(input),
        decreases open@.len() - i,
    ))]
    while i < open.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        if open[i].contains(&input) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether each of some sets has an input among some.
#[verus_spec(r =>
    ensures
        (forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k])) ==> r == forall|
            k: int,
        | 0 <= k < open@.len() ==> meets_there((#[trigger] open@[k])@, there@),
)]
fn each_meets(open: &[&BTreeSet<usize>], there: &[usize]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= open@.len(),
            (forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k]))
                ==> forall|k: int| 0 <= k < i ==> meets_there((#[trigger] open@[k])@, there@),
        decreases open@.len() - i,
    ))]
    while i < open.len() {
        if !any_among(open[i], there) {
            return false;
        }
        i += 1;
    }
    true
}

/// The members of a set that are among some inputs.
#[verus_spec(r =>
    ensures
        btree_set_inv(&r),
        btree_set_inv(set) ==> r@ == set@.intersect(there@.to_set()),
)]
fn cut_down(set: &BTreeSet<usize>, there: &[usize]) -> BTreeSet<usize> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    let all = members(set);
    let mut out: BTreeSet<usize> = BTreeSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            btree_set_inv(&out),
            forall|x: usize| #[trigger] out@.contains(x) <==> there@.contains(x) && exists|k: int|
                0 <= k < i && all@[k] == x,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        proof_decl! { let ghost had = out@; }
        let one = all[i];
        if has(there, one) {
            out.insert(one);
        }
        proof! {
            assert forall|x: usize| #[trigger] out@.contains(x) <==> there@.contains(x) && exists|k: int|
                0 <= k < i + 1 && all@[k] == x by {
                if out@.contains(x) && !had.contains(x) {
                    assert(all@[i as int] == x);
                }
                if there@.contains(x) && exists|k: int| 0 <= k < i + 1 && all@[k] == x {
                    let k = choose|k: int| 0 <= k < i + 1 && all@[k] == x;
                    if k < i {
                        assert(had.contains(x));
                    }
                }
            }
        }
        i += 1;
    }
    proof! {
        if btree_set_inv(set) {
            assert forall|x: usize| #[trigger] out@.contains(x) <==> set@.contains(x)
                && there@.to_set().contains(x) by {
                if set@.contains(x) {
                    assert(all@.contains(x));
                }
                if exists|k: int| 0 <= k < all@.len() && all@[k] == x {
                    assert(all@.contains(x));
                }
            }
            assert(out@ =~= set@.intersect(there@.to_set()));
        }
    }
    out
}

/// The sets of `open` without `input`, each cut down to `there`.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        (forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k])) ==> others_are(
            open@,
            input,
            there@,
            r@,
        ),
)]
fn others_of(open: &[&BTreeSet<usize>], input: usize, there: &[usize]) -> Vec<BTreeSet<usize>> {
    let mut out: Vec<BTreeSet<usize>> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= open@.len(),
            (forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k])) ==> {
                &&& sets_kept(out@)
                &&& forall|j: int| 0 <= j < out@.len()
                    ==> cut_from(open@, input, there@, (#[trigger] out@[j])@)
                &&& forall|k: int| 0 <= k < i && !(#[trigger] open@[k])@.contains(input)
                    ==> has_set(out@, open@[k]@.intersect(there@.to_set()))
            },
        decreases open@.len() - i,
    ))]
    while i < open.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        proof_decl! { let ghost had = out@; }
        if !open[i].contains(&input) {
            let cut = cut_down(open[i], there);
            out.push(cut);
        }
        proof! {
            if forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k]) {
                assert(btree_set_inv(open@[i as int]));
                assert forall|j: int| 0 <= j < out@.len() implies btree_set_inv(&#[trigger] out@[j]) by {
                    if j < had.len() {
                        assert(out@[j] == had[j]);
                    }
                }
                assert forall|j: int| 0 <= j < out@.len() implies cut_from(open@, input, there@, (#[trigger] out@[j])@) by {
                    if j < had.len() {
                        assert(out@[j] == had[j]);
                    } else {
                        assert(!open@[i as int]@.contains(input));
                        assert(out@[j]@ == open@[i as int]@.intersect(there@.to_set()));
                    }
                }
                assert forall|k: int| 0 <= k < i + 1 && !(#[trigger] open@[k])@.contains(input)
                    implies has_set(out@, open@[k]@.intersect(there@.to_set())) by {
                    if k < i {
                        assert(has_set(had, open@[k]@.intersect(there@.to_set())));
                        let j = choose|j: int| 0 <= j < had.len()
                            && (#[trigger] had[j])@ == open@[k]@.intersect(there@.to_set());
                        assert(out@[j] == had[j]);
                    } else {
                        assert(out@[had.len() as int]@ == open@[k]@.intersect(there@.to_set()));
                    }
                }
            }
        }
        i += 1;
    }
    out
}

/// The inputs of `near` that have a placeholder.
#[verus_spec(r =>
    ensures
        btree_set_inv(&r),
        btree_map_inv(&found.by) ==> r@ == near@.to_set().intersect(found.by@.dom()),
)]
fn have_of(found: &Placeholder, near: &[usize]) -> BTreeSet<usize> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    let mut out: BTreeSet<usize> = BTreeSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= near@.len(),
            btree_set_inv(&out),
            btree_map_inv(&found.by) ==> forall|x: usize| #[trigger] out@.contains(x)
                <==> found.by@.contains_key(x) && exists|k: int| 0 <= k < i && near@[k] == x,
        decreases near@.len() - i,
    ))]
    while i < near.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        proof_decl! { let ghost had = out@; }
        let one = near[i];
        if found.by.contains_key(&one) {
            out.insert(one);
        }
        proof! {
            if btree_map_inv(&found.by) {
                assert forall|x: usize| #[trigger] out@.contains(x) <==> found.by@.contains_key(x)
                    && exists|k: int| 0 <= k < i + 1 && near@[k] == x by {
                    if out@.contains(x) && !had.contains(x) {
                        assert(near@[i as int] == x);
                    }
                    if found.by@.contains_key(x) && exists|k: int| 0 <= k < i + 1 && near@[k] == x {
                        let k = choose|k: int| 0 <= k < i + 1 && near@[k] == x;
                        if k < i {
                            assert(had.contains(x));
                        }
                    }
                }
            }
        }
        i += 1;
    }
    proof! {
        if btree_map_inv(&found.by) {
            assert forall|x: usize| #[trigger] out@.contains(x) <==> near@.to_set().contains(x)
                && found.by@.dom().contains(x) by {
                if exists|k: int| 0 <= k < near@.len() && near@[k] == x {
                    assert(near@.contains(x));
                }
            }
            assert(out@ =~= near@.to_set().intersect(found.by@.dom()));
        }
    }
    out
}

/// Whether each of some inputs has a placeholder by one condition.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        btree_map_inv(&found.by) && btree_set_inv(have) ==> r == forall|x: usize| #[trigger]
            have@.contains(x) ==> found.by@.contains_key(x) && found.by@[x] == by,
)]
fn all_by(found: &Placeholder, have: &BTreeSet<usize>, by: usize) -> bool {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    let all = members(have);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            btree_map_inv(&found.by) ==> forall|k: int| 0 <= k < i
                ==> found.by@.contains_key(#[trigger] all@[k]) && found.by@[all@[k]] == by,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let same = match found.by.get(&all[i]) {
            Some(found) => *found == by,
            None => false,
        };
        if !same {
            proof! {
                assert(all@.contains(all@[i as int]));
                if btree_set_inv(have) {
                    assert(have@.contains(all@[i as int]));
                }
            }
            return false;
        }
        i += 1;
    }
    proof! {
        if btree_map_inv(&found.by) && btree_set_inv(have) {
            assert forall|x: usize| #[trigger] have@.contains(x) implies found.by@.contains_key(x)
                && found.by@[x] == by by {
                assert(all@.contains(x));
                let k = choose|k: int| 0 <= k < all@.len() && all@[k] == x;
                assert(found.by@.contains_key(all@[k]));
            }
        }
    }
    true
}

/// The inputs of some groups, one after another.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        r@ == flat(groups@.map_values(|g: Vec<usize>| g@)),
)]
fn joined_up(groups: &[Vec<usize>]) -> Vec<usize> {
    proof_decl! { let ghost views = groups@.map_values(|g: Vec<usize>| g@); }
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    proof! { assert(views.take(0) =~= Seq::<Seq<usize>>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= groups@.len(),
            out@ == flat(views.take(i as int)),
        decreases groups@.len() - i,
    ))]
    while i < groups.len() {
        let group = groups[i].as_slice();
        let mut members = front(group, group.len());
        out.append(&mut members);
        proof! {
            assert(group@.take(group@.len() as int) =~= group@);
            assert(views.take(i + 1).drop_last() =~= views.take(i as int));
            assert(views.take(i + 1).last() == group@);
            assert(out@ =~= flat(views.take(i + 1)));
        }
        i += 1;
    }
    proof! { assert(views.take(i as int) =~= views); }
    out
}

/// The first `n` of some inputs.
#[verus_spec(r =>
    requires
        n <= list@.len(),
    ensures
        r@ == list@.take(n as int),
)]
fn front(list: &[usize], n: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n <= list@.len(),
            out@ == list@.take(i as int),
        decreases n - i,
    ))]
    while i < n {
        out.push(list[i]);
        proof! { assert(out@ =~= list@.take(i + 1)); }
        i += 1;
    }
    out
}

/// Some inputs from the one at `start` around to the one before it.
#[verus_spec(r =>
    requires
        start <= list@.len(),
    ensures
        r@ == rotated(list@, start as int),
)]
fn turned(list: &[usize], start: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i = start;
    proof! { assert(list@.subrange(start as int, start as int) =~= Seq::<usize>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= list@.len(),
            out@ == list@.subrange(start as int, i as int),
        decreases list@.len() - i,
    ))]
    while i < list.len() {
        out.push(list[i]);
        proof! { assert(out@ =~= list@.subrange(start as int, i + 1)); }
        i += 1;
    }
    let mut before = front(list, start);
    out.append(&mut before);
    proof! { assert(out@ =~= rotated(list@, start as int)); }
    out
}

/// The inputs of `order` that are not among some.
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[verus_spec(r =>
    ensures
        r@ == order@.filter(|x: usize| !apart@.contains(x)),
)]
fn without(order: &[usize], apart: &[usize]) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost free = |x: usize| !apart@.contains(x); }
    proof! {
        assert(order@.take(0) =~= Seq::<usize>::empty());
        reveal(Seq::filter);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= order@.len(),
            out@ == order@.take(i as int).filter(free),
        decreases order@.len() - i,
    ))]
    while i < order.len() {
        let input = order[i];
        if !has(apart, input) {
            out.push(input);
        }
        proof! {
            reveal(Seq::filter);
            assert(order@.take(i + 1).drop_last() =~= order@.take(i as int));
            assert(order@.take(i + 1).last() == input);
        }
        i += 1;
    }
    proof! { assert(order@.take(i as int) =~= order@); }
    out
}

verus! {

/// The inputs of a chain, in its order.
pub(super) open spec fn inputs_of(chain: Seq<(usize, Vec<Predicate>)>) -> Seq<usize> {
    chain.map_values(|join: (usize, Vec<Predicate>)| join.0)
}

} // verus!

/// Whether every member of one set is of the other.
// The iterator of a set says that it ends only of a set as the library keeps one.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::while_let_on_iterator,
        reason = "the invariant reads the iterator"
    )
)]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_spec(r =>
    ensures
        btree_set_inv(a) && btree_set_inv(b) ==> r == a@.subset_of(b@),
)]
pub(super) fn within(a: &BTreeSet<usize>, b: &BTreeSet<usize>) -> bool {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    let mut all = a.iter();
    proof_decl! { let ghost listed = all.remaining(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            btree_set_inv(a) ==> listed.unref().to_set() == a@,
            btree_set_inv(a) ==> all.obeys_prophetic_iter_laws()
                && all.remaining().len() <= listed.len()
                && all.remaining() == listed.skip(listed.len() - all.remaining().len()),
            btree_set_inv(a) && btree_set_inv(b) ==> forall|k: int| 0 <= k < listed.len() - all.remaining().len()
                ==> b@.contains(*(#[trigger] listed[k])),
        ensures
            btree_set_inv(a) ==> all.remaining().len() == 0,
    ))]
    while let Some(input) = all.next() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        if !b.contains(input) {
            proof! {
                if btree_set_inv(a) && btree_set_inv(b) {
                    let k = listed.len() - all.remaining().len() - 1;
                    assert(listed.unref()[k] == *input);
                    assert(listed.unref().contains(*input));
                }
            }
            return false;
        }
    }
    proof! {
        if btree_set_inv(a) && btree_set_inv(b) {
            assert forall|x: usize| a@.contains(x) implies b@.contains(x) by {
                let k = choose|k: int| 0 <= k < listed.unref().len() && listed.unref()[k] == x;
                assert(*listed[k] == x);
            }
        }
    }
    true
}

/// Whether two sets differ.
#[verus_spec(r =>
    ensures
        btree_set_inv(a) && btree_set_inv(b) ==> r == (a@ != b@),
)]
fn differ(a: &BTreeSet<usize>, b: &BTreeSet<usize>) -> bool {
    let r = !within(a, b) || !within(b, a);
    proof! {
        if a@.subset_of(b@) && b@.subset_of(a@) {
            assert(a@ =~= b@);
        }
    }
    r
}

verus! {

/// Whether each of some sets is a set as the library keeps one.
pub(super) open spec fn sets_kept(sets: Seq<BTreeSet<usize>>) -> bool {
    forall|k: int| 0 <= k < sets.len() ==> btree_set_inv(&#[trigger] sets[k])
}

/// Whether what the lowering keeps of placeholders, and what the events keep of needs, is right.
pub(super) open spec fn kept(l: Lowering, events: Events) -> bool {
    well_kept(l) && forall|c: int|
        0 <= c < events.wheres@.len() ==> sets_kept((#[trigger] events.wheres@[c]).needs@)
}

/// Whether two inputs have a placeholder by conditions of their own.
pub(super) open spec fn shares_by(found: Placeholder, one: usize, other: usize) -> bool {
    found.by@.contains_key(one) && found.by@.contains_key(other) && found.by@[one]
        != found.by@[other]
}

/// Whether two inputs have some placeholder so.
pub(super) open spec fn shared_by(l: Lowering, one: usize, other: usize) -> bool {
    exists|n: int|
        0 <= n < l.placeholders.entries().len() && shares_by(
            (#[trigger] l.placeholders.entries()[n]).1,
            one,
            other,
        )
}

/// Whether an equality has one of two inputs on each side.
pub(super) open spec fn paired(events: Events, one: usize, other: usize) -> bool {
    exists|k: int|
        0 <= k < events.pairs@.len() && {
            let pair = #[trigger] events.pairs@[k];
            (pair.left == one && pair.right == other) || (pair.left == other && pair.right == one)
        }
}

/// Whether a condition needs one input in one of its sets and the other in another.
pub(super) open spec fn needs_both(needs: Seq<BTreeSet<usize>>, one: usize, other: usize) -> bool {
    exists|a: int, b: int|
        0 <= a < needs.len() && 0 <= b < needs.len() && (#[trigger] needs[a])@.contains(one) && (
        #[trigger] needs[b])@ != needs[a]@ && needs[b]@.contains(other)
}

/// Whether a condition says something of two inputs: a placeholder that both have by conditions
/// of their own, a key of their join, or a condition that needs one and the other.
pub(super) open spec fn meets_said(l: Lowering, events: Events, one: usize, other: usize) -> bool {
    shared_by(l, one, other) || paired(events, one, other) || exists|c: int|
        0 <= c < events.wheres@.len() && needs_both(
            (#[trigger] events.wheres@[c]).needs@,
            one,
            other,
        )
}

/// The same of a condition of two inputs that may be absent: by sets of which all may be.
pub(super) open spec fn apart_needs(
    optional: Set<usize>,
    needs: Seq<BTreeSet<usize>>,
    one: usize,
    other: usize,
) -> bool {
    exists|a: int, b: int|
        0 <= a < needs.len() && 0 <= b < needs.len() && (#[trigger] needs[a])@.subset_of(optional)
            && (#[trigger] needs[b])@.subset_of(optional) && needs[a]@.contains(one)
            && needs[b]@.contains(other) && needs[b]@ != needs[a]@
}

/// Whether two inputs that may be absent are tested against each other by a condition, and not
/// only against those that have to be there: by a placeholder that only such inputs have, or by
/// a condition that needs each of them.
pub(super) open spec fn asked_of(l: Lowering, events: Events, one: usize, other: usize) -> bool {
    (exists|n: int|
        0 <= n < l.placeholders.entries().len() && shares_by(
            (#[trigger] l.placeholders.entries()[n]).1,
            one,
            other,
        ) && all_lack(l, l.placeholders.entries()[n].1)) || exists|c: int|
        0 <= c < events.wheres@.len() && apart_needs(
            l.optional@,
            (#[trigger] events.wheres@[c]).needs@,
            one,
            other,
        )
}

/// Whether two inputs are tested against each other: so, or as an entity and an event.
pub(super) open spec fn tested(l: Lowering, events: Events, one: usize, other: usize) -> bool {
    asked_of(l, events, one, other) || (entity_at(l, one as int) && events_at(l, other as int)) || (
    entity_at(l, other as int) && events_at(l, one as int))
}

/// The most that `linked` may answer of two: `tested`, where the event may be any input with a
/// time.
pub(super) open spec fn may_tested(l: Lowering, events: Events, one: usize, other: usize) -> bool {
    asked_of(l, events, one, other) || (entity_at(l, one as int) && may_time(l, other as int)) || (
    entity_at(l, other as int) && may_time(l, one as int))
}

/// Whether an input is joined with one that has to be there: by a placeholder, by an equality, or
/// by a condition that needs such a one and may do without the input.
pub(super) open spec fn tied_of(l: Lowering, events: Events, input: usize) -> bool {
    (exists|other: usize|
        other < l.inputs@.len() && !l.optional@.contains(other) && #[trigger] shared_by(
            l,
            input,
            other,
        )) || (exists|k: int|
        0 <= k < events.pairs@.len() && {
            let pair = #[trigger] events.pairs@[k];
            (pair.left == input && !l.optional@.contains(pair.right)) || (pair.right == input
                && !l.optional@.contains(pair.left))
        }) || exists|c: int|
        0 <= c < events.wheres@.len() && needs_there(
            l.optional@,
            (#[trigger] events.wheres@[c]).needs@,
            input,
        )
}

/// Whether a condition needs an input that has to be there beside one that may be absent.
pub(super) open spec fn needs_there(
    optional: Set<usize>,
    needs: Seq<BTreeSet<usize>>,
    input: usize,
) -> bool {
    (exists|a: int|
        0 <= a < needs.len() && !(#[trigger] needs[a])@.contains(input) && !needs[a]@.subset_of(
            optional,
        )) && exists|b: int|
        0 <= b < needs.len() && (#[trigger] needs[b])@.subset_of(optional) && needs[b]@.contains(
            input,
        )
}

/// Groups one after another.
pub(super) open spec fn flat(groups: Seq<Seq<usize>>) -> Seq<usize>
    decreases groups.len(),
{
    if groups.len() == 0 {
        Seq::empty()
    } else {
        flat(groups.drop_last()) + groups.last()
    }
}

/// Whether no input of the one is tested against an input of the other.
pub(super) open spec fn far(l: Lowering, events: Events, a: Seq<usize>, b: Seq<usize>) -> bool {
    forall|i: int, j: int|
        0 <= i < a.len() && 0 <= j < b.len() ==> !tested(
            l,
            events,
            #[trigger] a[i],
            #[trigger] b[j],
        )
}

/// Whether an input of a group is tested against one before it.
pub(super) open spec fn linked_back(
    l: Lowering,
    events: Events,
    group: Seq<usize>,
    j: int,
) -> bool {
    exists|i: int| 0 <= i < j && may_tested(l, events, #[trigger] group[i], group[j])
}

/// Whether each input of a group but the first is so.
pub(super) open spec fn connected(l: Lowering, events: Events, group: Seq<usize>) -> bool {
    forall|j: int| 0 < j < group.len() ==> #[trigger] linked_back(l, events, group, j)
}

/// Whether groups are the inputs of `order` that may be absent, each once, with those that are
/// tested against each other, also by way of others, together.
pub(super) open spec fn are_groups(
    l: Lowering,
    events: Events,
    order: Seq<usize>,
    groups: Seq<Seq<usize>>,
) -> bool {
    &&& flat(groups).to_multiset() == parted(l, order, true).to_multiset()
    &&& forall|g: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g]).len() > 0 && connected(
            l,
            events,
            groups[g],
        )
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> far(l, events, #[trigger] groups[g], #[trigger] groups[h])
}

/// Whether a placeholder is one that others can make without the absent events.
pub(super) open spec fn some_apart(l: Lowering) -> bool {
    exists|n: int|
        0 <= n < l.placeholders.entries().len() && (#[trigger] l.placeholders.entries()[n]).1.apart
}

/// Whether an input of a group has no tie to one that has to be there, and is tested against
/// another of the group.
pub(super) open spec fn unheard(l: Lowering, events: Events, group: Seq<usize>) -> bool {
    exists|a: int, b: int|
        0 <= a < group.len() && 0 <= b < group.len() && group[b] != group[a] && !tied_of(
            l,
            events,
            group[a],
        ) && asked_of(l, events, #[trigger] group[a], #[trigger] group[b])
}

/// The joins that the orders of all the groups make: one for each of the inputs of each.
pub(super) open spec fn product(groups: Seq<Seq<usize>>) -> int
    decreases groups.len(),
{
    if groups.len() == 0 {
        1
    } else {
        product(groups.drop_last()) * groups.last().len()
    }
}

/// What of some groups has no translation: an input that no page says which events it is, then a
/// group of more than three inputs or more than six copies of the joins.
pub(super) open spec fn verdict(l: Lowering, events: Events, groups: Seq<Seq<usize>>) -> Option<
    &'static str,
> {
    if exists|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).len() > 1 && unheard(l, events, groups[g]) {
        Some("an absent event joined only with one that may be absent")
    } else if (exists|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).len() > 3) || product(
        groups,
    ) > 6 {
        Some("many absent events joined with each other")
    } else {
        None
    }
}

pub(super) open spec fn capped(n: int) -> int {
    if n <= usize::MAX {
        n
    } else {
        usize::MAX as int
    }
}

proof fn lemma_capped_times(n: int, len: int)
    requires
        len > 0,
    ensures
        capped(n * len) == capped(capped(n) * len),
        len == 1 ==> capped(n * len) == capped(n),
{
    if n > usize::MAX {
        assert(n * len >= n) by (nonlinear_arith)
            requires
                len > 0,
                n > 0,
        ;
        assert(usize::MAX * len >= usize::MAX) by (nonlinear_arith)
            requires
                len > 0,
        ;
    }
}

proof fn lemma_far_join(l: Lowering, events: Events, a: Seq<usize>, b: Seq<usize>, c: Seq<usize>)
    requires
        far(l, events, a, b),
        far(l, events, a, c),
    ensures
        far(l, events, a, b + c),
{
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < (b + c).len() implies !tested(
        l,
        events,
        #[trigger] a[i],
        #[trigger] (b + c)[j],
    ) by {
        if j < b.len() {
            assert((b + c)[j] == b[j]);
        } else {
            assert((b + c)[j] == c[j - b.len()]);
        }
    }
}

proof fn lemma_far_part(l: Lowering, events: Events, a: Seq<usize>, b: Seq<usize>, part: Seq<usize>)
    requires
        far(l, events, a, b),
        forall|j: int| 0 <= j < part.len() ==> b.contains(#[trigger] part[j]),
    ensures
        far(l, events, a, part),
{
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < part.len() implies !tested(
        l,
        events,
        #[trigger] a[i],
        #[trigger] part[j],
    ) by {
        assert(b.contains(part[j]));
        let k = choose|k: int| 0 <= k < b.len() && b[k] == part[j];
        assert(!tested(l, events, a[i], b[k]));
    }
}

} // verus!

verus! {

/// Whether a term is one that [`Lowering::there`] gives for an input: what is missing in a row
/// without it. Of an event or a detection it reads the id.
pub(super) open spec fn is_there_term(l: Lowering, input: usize, ctx: Ctx, t: Term) -> bool {
    plainly(t.formal()) && (input < l.inputs@.len() && has_own(l.inputs@[input as int].source)
        ==> reads(t, read_term(l, input as int, "$id"@, ctx)))
}

/// Whether each of some terms is one that [`Lowering::there`] gives for the input beside it.
pub(super) open spec fn there_terms(l: Lowering, ctx: Ctx, used: Seq<(usize, Term)>) -> bool {
    forall|k: int|
        0 <= k < used.len() ==> is_there_term(l, (#[trigger] used[k]).0, ctx, used[k].1)
}

/// Whether each of some terms has the value of the input beside it.
pub(super) open spec fn all_worth(
    w: World,
    used: Seq<(usize, Term)>,
    s: Scope,
    v: spec_fn(usize) -> Value,
) -> bool {
    forall|k: int| 0 <= k < used.len() ==> worth(w, (#[trigger] used[k]).1, s, v(used[k].0))
}

/// Whether a predicate asks whether a term has a value.
pub(super) open spec fn asks_present(a: Predicate, t: Term) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(a.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
            t.formal(),
            x,
        ) && empty == means::Choice::Set(false))
}

/// Whether a predicate asks whether a term has none.
pub(super) open spec fn asks_absent(a: Predicate, t: Term) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(a.formal(), p) ==> (p matches means::Predicate::Not(q) && (*q matches means::Predicate::Present(x, empty)
            && says_term(t.formal(), x) && empty == means::Choice::Set(false)))
}

/// Whether no input of a set has a value.
pub(super) open spec fn wholly_absent(set: Set<usize>, v: spec_fn(usize) -> Value) -> bool {
    forall|one: usize| #[trigger] set.contains(one) ==> !there_is(v(one))
}

/// Whether all inputs of one of some sets are without a value.
pub(super) open spec fn some_absent(
    sets: Seq<BTreeSet<usize>>,
    v: spec_fn(usize) -> Value,
) -> bool {
    exists|k: int| 0 <= k < sets.len() && #[trigger] wholly_absent(sets[k]@, v)
}

/// Whether one of some sets has an input.
pub(super) open spec fn in_some(sets: Seq<BTreeSet<usize>>, one: usize) -> bool {
    exists|i: int| 0 <= i < sets.len() && (#[trigger] sets[i])@.contains(one)
}

/// What [`Lowering::unless_absent`] makes of a test: the test where there are no sets; else, on a
/// row where each input's term is worth `v`, it is true if all inputs of one of the sets are
/// absent, and else as true as the test.
pub(super) open spec fn is_unless(
    l: Lowering,
    sets: Seq<BTreeSet<usize>>,
    right: usize,
    test: Predicate,
    r: Predicate,
) -> bool {
    &&& sets.len() == 0 ==> r == test
    &&& sets.len() > 0 && sets_kept(sets) ==> exists|used: Seq<(usize, Term)>|
        #![trigger there_terms(l, Ctx::Where { right }, used)]
        {
            &&& there_terms(l, Ctx::Where { right }, used)
            &&& forall|k: int| 0 <= k < used.len() ==> in_some(sets, (#[trigger] used[k]).0)
            &&& forall|w: World, s: Scope, v: spec_fn(usize) -> Value, b: bool|
                #![trigger all_worth(w, used, s, v), true_when(w, test, s, b)]
                all_worth(w, used, s, v) && true_when(w, test, s, b) ==> true_when(
                    w,
                    r,
                    s,
                    b || some_absent(sets, v),
                )
        }
}

/// Whether, if the input at `j` is there, the one before it is.
pub(super) open spec fn follows(
    inputs: Seq<usize>,
    p: spec_fn(usize) -> bool,
    j: int,
) -> bool {
    p(inputs[j]) ==> p(inputs[j - 1])
}

/// Which rows the chain `n` of several keeps, of rows with an event of the inputs that `p` says:
/// of the first chain, those where each input there has the one before it in the chain there; of
/// another, those where its first is there and its last is not.
pub(super) open spec fn rotation_keeps(
    n: int,
    inputs: Seq<usize>,
    p: spec_fn(usize) -> bool,
) -> bool {
    if n == 0 {
        forall|j: int| 0 < j < inputs.len() ==> #[trigger] follows(inputs, p, j)
    } else {
        inputs.len() >= 2 ==> p(inputs[0]) && !p(inputs[inputs.len() - 1])
    }
}

/// The inputs of a group from the one at `n` around to the one before it.
pub(super) open spec fn rotated(group: Seq<usize>, n: int) -> Seq<usize> {
    group.subrange(n, group.len() as int) + group.subrange(0, n)
}

/// The first chain of at most three keeps a row where the second is there only with the first,
/// and the third only with the second.
proof fn lemma_first_chain(inputs: Seq<usize>, p: spec_fn(usize) -> bool)
    requires
        inputs.len() <= 3,
    ensures
        rotation_keeps(0, inputs, p) == ((inputs.len() > 1 ==> follows(inputs, p, 1)) && (
        inputs.len() > 2 ==> follows(inputs, p, 2))),
{
}

/// The same pattern of three, or of two where `c` is `None`, and the chain that keeps it.
spec fn chain_for(a: bool, b: bool, c: Option<bool>) -> int {
    match c {
        None => if b && !a {
            1
        } else {
            0
        },
        Some(c) => if b && !a {
            1
        } else if c && !b {
            2
        } else {
            0
        },
    }
}

/// Which chain of two keeps a row.
proof fn lemma_one_of_two(group: Seq<usize>, p: spec_fn(usize) -> bool, m: int)
    requires
        group.len() == 2,
        0 <= m < 2,
    ensures
        rotation_keeps(m, rotated(group, m), p) == (m == chain_for(p(group[0]), p(group[1]), None)),
{
    if m == 0 {
        let s = seq![group[0], group[1]];
        assert(rotated(group, 0) =~= s);
        lemma_first_chain(s, p);
    } else {
        assert(rotated(group, 1) =~= seq![group[1], group[0]]);
    }
}

/// Which chain of three keeps a row.
proof fn lemma_one_of_three(group: Seq<usize>, p: spec_fn(usize) -> bool, m: int)
    requires
        group.len() == 3,
        0 <= m < 3,
    ensures
        rotation_keeps(m, rotated(group, m), p) == (m == chain_for(
            p(group[0]),
            p(group[1]),
            Some(p(group[2])),
        )),
{
    if m == 0 {
        let s = seq![group[0], group[1], group[2]];
        assert(rotated(group, 0) =~= s);
        lemma_first_chain(s, p);
    } else if m == 1 {
        assert(rotated(group, 1) =~= seq![group[1], group[2], group[0]]);
    } else {
        assert(rotated(group, 2) =~= seq![group[2], group[0], group[1]]);
    }
}

/// Of the rotations of a group of at most [`TOGETHER`], which [`Lowering::chains_around`] makes,
/// exactly one keeps each pattern of presence.
proof fn lemma_one_rotation(group: Seq<usize>, p: spec_fn(usize) -> bool)
    requires
        0 < group.len() <= 3,
    ensures
        exists|n: int|
            {
                &&& 0 <= n < group.len()
                &&& #[trigger] rotation_keeps(n, rotated(group, n), p)
                &&& forall|m: int|
                    0 <= m < group.len() && #[trigger] rotation_keeps(m, rotated(group, m), p)
                        ==> m == n
            },
{
    let k = group.len();
    if k == 1 {
        assert(rotated(group, 0) =~= group);
        lemma_first_chain(group, p);
        assert(rotation_keeps(0, rotated(group, 0), p));
    } else if k == 2 {
        let n = chain_for(p(group[0]), p(group[1]), None);
        lemma_one_of_two(group, p, n);
        assert forall|m: int| 0 <= m < k && #[trigger] rotation_keeps(m, rotated(group, m), p) implies m == n by {
            lemma_one_of_two(group, p, m);
        }
    } else {
        let n = chain_for(p(group[0]), p(group[1]), Some(p(group[2])));
        lemma_one_of_three(group, p, n);
        assert forall|m: int| 0 <= m < k && #[trigger] rotation_keeps(m, rotated(group, m), p) implies m == n by {
            lemma_one_of_three(group, p, m);
        }
    }
}

/// Whether the sets of one input each that the events keep are as the library keeps them.
pub(super) open spec fn reads_kept(events: Events) -> bool {
    forall|c: int|
        0 <= c < events.wheres@.len() ==> btree_set_inv(&(#[trigger] events.wheres@[c]).reads)
}

/// Whether each condition on several inputs is one that [`Lowering::truth`] is proved of.
pub(super) open spec fn all_covered(events: Events) -> bool {
    forall|c: int|
        0 <= c < events.wheres@.len() ==> covered_truth(
            *(#[trigger] events.wheres@[c]).part,
            0,
        )
}

/// Of the first `n` numbers, those that `f` says.
pub(super) open spec fn picks(n: int, f: spec_fn(int) -> bool) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if f(n - 1) {
        picks(n - 1, f).push(n - 1)
    } else {
        picks(n - 1, f)
    }
}

/// Whether one of the inputs of a set is among some.
pub(super) open spec fn meets_there(set: Set<usize>, there: Seq<usize>) -> bool {
    exists|x: usize| set.contains(x) && #[trigger] there.contains(x)
}

/// Whether a condition can first be tested at the join that adds `input` to `there`. One that
/// needs no set of absent events: it reads `input`, and all it reads is there. Another: such a
/// set has `input`, and each such set has an input there.
pub(super) open spec fn is_last_for(
    optional: Set<usize>,
    conjunct: Conjunct<'_>,
    input: usize,
    there: Seq<usize>,
) -> bool {
    let needs = conjunct.needs@;
    if forall|k: int| 0 <= k < needs.len() ==> !(#[trigger] needs[k])@.subset_of(optional) {
        conjunct.reads@.contains(input) && forall|x: usize| #[trigger]
            conjunct.reads@.contains(x) ==> there.contains(x)
    } else {
        &&& exists|k: int|
            0 <= k < needs.len() && (#[trigger] needs[k])@.subset_of(optional) && needs[k]@.contains(
                input,
            )
        &&& forall|k: int|
            0 <= k < needs.len() && (#[trigger] needs[k])@.subset_of(optional) ==> meets_there(
                needs[k]@,
                there,
            )
    }
}

/// Whether a set is what is there of a set of absent events without `input` that a condition
/// needs.
pub(super) open spec fn cut_of(
    needs: Seq<BTreeSet<usize>>,
    optional: Set<usize>,
    input: usize,
    there: Seq<usize>,
    set: Set<usize>,
) -> bool {
    exists|k: int|
        0 <= k < needs.len() && (#[trigger] needs[k])@.subset_of(optional) && !needs[k]@.contains(
            input,
        ) && set == needs[k]@.intersect(there.to_set())
}

/// Whether some sets are those, each of them and no other.
pub(super) open spec fn cut_sets(
    needs: Seq<BTreeSet<usize>>,
    optional: Set<usize>,
    input: usize,
    there: Seq<usize>,
    sets: Seq<BTreeSet<usize>>,
) -> bool {
    &&& sets_kept(sets)
    &&& forall|i: int|
        0 <= i < sets.len() ==> cut_of(needs, optional, input, there, (#[trigger] sets[i])@)
    &&& forall|k: int|
        0 <= k < needs.len() && (#[trigger] needs[k])@.subset_of(optional) && !needs[k]@.contains(
            input,
        ) ==> exists|i: int|
            0 <= i < sets.len() && (#[trigger] sets[i])@ == needs[k]@.intersect(there.to_set())
}

/// Whether a test is the one of the condition `c` at the join that adds `input`: the truth of its
/// part over the sides of that join, or true where all of one of the other sets are absent. `was`
/// is the lowering before all the tests and `is` the one after them.
pub(super) open spec fn is_join_test(
    was: Lowering,
    is: Lowering,
    events: Events,
    c: int,
    input: usize,
    there: Seq<usize>,
    test: Predicate,
) -> bool {
    exists|
        sets: Seq<BTreeSet<usize>>,
        base: Predicate,
        before: Lowering,
        mid: Lowering,
    |
        {
            &&& cut_sets(events.wheres@[c].needs@, was.optional@, input, there, sets)
            &&& #[trigger] is_unless(mid, sets, input, base, test)
            &&& #[trigger] gives_truth(
                before,
                mid,
                base,
                *events.wheres@[c].part,
                Ctx::Where { right: input },
                0,
            )
            &&& grows(was, before)
            &&& grows(mid, is)
        }
}

/// What [`Lowering::wheres`] gives: one test for each condition that can first be tested at this
/// join, in the order of the conditions.
pub(super) open spec fn wheres_said(
    was: Lowering,
    is: Lowering,
    events: Events,
    input: usize,
    there: Seq<usize>,
    out: Seq<Predicate>,
) -> bool {
    let of = picks(
        events.wheres@.len() as int,
        |c: int| is_last_for(was.optional@, events.wheres@[c], input, there),
    );
    &&& grows(was, is)
    &&& out.len() == of.len()
    &&& forall|j: int|
        0 <= j < out.len() ==> is_join_test(
            was,
            is,
            events,
            of[j],
            input,
            there,
            #[trigger] out[j],
        )
}

proof fn lemma_join_test_grows(
    was: Lowering,
    is: Lowering,
    then: Lowering,
    events: Events,
    c: int,
    input: usize,
    there: Seq<usize>,
    test: Predicate,
)
    requires
        is_join_test(was, is, events, c, input, there, test),
        grows(is, then),
    ensures
        is_join_test(was, then, events, c, input, there, test),
{
    let (sets, base, before, mid) = choose|
        sets: Seq<BTreeSet<usize>>,
        base: Predicate,
        before: Lowering,
        mid: Lowering,
    |
        {
            &&& cut_sets(events.wheres@[c].needs@, was.optional@, input, there, sets)
            &&& #[trigger] is_unless(mid, sets, input, base, test)
            &&& #[trigger] gives_truth(
                before,
                mid,
                base,
                *events.wheres@[c].part,
                Ctx::Where { right: input },
                0,
            )
            &&& grows(was, before)
            &&& grows(mid, is)
        };
    lemma_grows_on(mid, is, then);
}

/// The open sets of a condition say what can first be tested at a join.
proof fn lemma_open_sets(
    needs: Seq<BTreeSet<usize>>,
    optional: Set<usize>,
    open: Seq<&BTreeSet<usize>>,
    input: usize,
    there: Seq<usize>,
)
    requires
        forall|k: int| 0 <= k < open.len() ==> open_need(needs, optional, *#[trigger] open[k]),
        forall|n: int|
            0 <= n < needs.len() && (#[trigger] needs[n])@.subset_of(optional) ==> listed(
                open,
                needs[n],
            ),
    ensures
        (exists|k: int| 0 <= k < open.len() && (#[trigger] open[k])@.contains(input)) <==> (exists|
            n: int,
        |
            0 <= n < needs.len() && (#[trigger] needs[n])@.subset_of(optional)
                && needs[n]@.contains(input)),
        (forall|k: int| 0 <= k < open.len() ==> meets_there((#[trigger] open[k])@, there)) <==> (
        forall|n: int|
            0 <= n < needs.len() && (#[trigger] needs[n])@.subset_of(optional) ==> meets_there(
                needs[n]@,
                there,
            )),
{
    assert forall|k: int| 0 <= k < open.len() implies exists|n: int|
        0 <= n < needs.len() && (#[trigger] needs[n])@.subset_of(optional) && needs[n]
            == *#[trigger] open[k] by {
        assert(open_need(needs, optional, *open[k]));
    }
    assert forall|n: int| 0 <= n < needs.len() && (#[trigger] needs[n])@.subset_of(optional)
        implies exists|k: int| 0 <= k < open.len() && *#[trigger] open[k] == needs[n] by {
        assert(listed(open, needs[n]));
    }
}

/// The open sets without `input`, cut down to what is there, are the cut sets of the condition.
proof fn lemma_cut_sets(
    needs: Seq<BTreeSet<usize>>,
    optional: Set<usize>,
    open: Seq<&BTreeSet<usize>>,
    input: usize,
    there: Seq<usize>,
    sets: Seq<BTreeSet<usize>>,
)
    requires
        forall|k: int| 0 <= k < open.len() ==> open_need(needs, optional, *#[trigger] open[k]),
        forall|n: int|
            0 <= n < needs.len() && (#[trigger] needs[n])@.subset_of(optional) ==> listed(
                open,
                needs[n],
            ),
        others_are(open, input, there, sets),
    ensures
        cut_sets(needs, optional, input, there, sets),
{
    // Each of the two facts of `open` gives a term that the other is about.
    hide(open_need);
    hide(listed);
    assert forall|i: int| 0 <= i < sets.len() implies cut_of(
        needs,
        optional,
        input,
        there,
        (#[trigger] sets[i])@,
    ) by {
        assert(cut_from(open, input, there, sets[i]@));
        let k = choose|k: int|
            0 <= k < open.len() && !(#[trigger] open[k])@.contains(input) && sets[i]@
                == open[k]@.intersect(there.to_set());
        reveal(open_need);
        assert(open_need(needs, optional, *open[k]));
    }
    assert forall|n: int|
        0 <= n < needs.len() && (#[trigger] needs[n])@.subset_of(optional) && !needs[n]@.contains(
            input,
        ) implies exists|i: int|
        0 <= i < sets.len() && (#[trigger] sets[i])@ == needs[n]@.intersect(there.to_set()) by {
        reveal(listed);
        assert(listed(open, needs[n]));
        let k = choose|k: int| 0 <= k < open.len() && *#[trigger] open[k] == needs[n];
        assert(!open[k]@.contains(input));
        assert(has_set(sets, open[k]@.intersect(there.to_set())));
    }
}

/// Whether a set is one of `open` without `input`, cut down to `there`.
pub(super) open spec fn cut_from(
    open: Seq<&BTreeSet<usize>>,
    input: usize,
    there: Seq<usize>,
    set: Set<usize>,
) -> bool {
    exists|k: int|
        0 <= k < open.len() && !(#[trigger] open[k])@.contains(input) && set == open[k]@.intersect(
            there.to_set(),
        )
}

/// Whether one of some sets is this one.
pub(super) open spec fn has_set(sets: Seq<BTreeSet<usize>>, set: Set<usize>) -> bool {
    exists|i: int| 0 <= i < sets.len() && (#[trigger] sets[i])@ == set
}

/// Whether some sets are the sets of `open` without `input`, each cut down to `there`.
pub(super) open spec fn others_are(
    open: Seq<&BTreeSet<usize>>,
    input: usize,
    there: Seq<usize>,
    sets: Seq<BTreeSet<usize>>,
) -> bool {
    &&& sets_kept(sets)
    &&& forall|i: int| 0 <= i < sets.len() ==> cut_from(open, input, there, (#[trigger] sets[i])@)
    &&& forall|k: int|
        0 <= k < open.len() && !(#[trigger] open[k])@.contains(input) ==> has_set(
            sets,
            open[k]@.intersect(there.to_set()),
        )
}

/// Whether a placeholder is asked of the join that adds `input` to `near`: `input` has it, only
/// events that may be absent do, and one of `near` has it by another condition.
pub(super) open spec fn open_for(
    l: Lowering,
    found: Placeholder,
    input: usize,
    near: Seq<usize>,
) -> bool {
    found.by@.contains_key(input) && all_lack(l, found) && exists|i: int|
        0 <= i < near.len() && shares_by(found, #[trigger] near[i], input)
}

/// Whether a term is what a side of a join holds of a placeholder, where a search keeps the
/// letters of its keys.
pub(super) open spec fn ph_side(l: Lowering, name: Text, side: Text, t: Term) -> bool {
    l.profile.says().language == "yaral"@ ==> forall|w: World, s: Scope, v: Value|
        #![trigger worth(w, t, s, v)]
        keeps_case(l, w) && gives(w, means::Term::Field("$ph."@ + name, Some(side)), s, v)
            ==> worth(w, t, s, v)
}

/// Whether a predicate is true where two terms are equal or both missing.
pub(super) open spec fn is_same_test(test: Predicate, left: Term, right: Term) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(test.formal(), p) ==> (p matches means::Predicate::Test(t) && {
            &&& says_term(left.formal(), t.test)
            &&& t.values.len() == 1
            &&& says_term(right.formal(), t.values[0])
            &&& t.op is Eq
            &&& t.matches == means::Choice::Set(Quantor::Any)
            &&& t.elements == means::Choice::Set(Elements::Any)
            &&& t.negated == means::Choice::Set(false)
            &&& t.convert is None
            &&& t.missing == means::Choice::Set(Truth::False)
            &&& t.both_missing == means::Choice::Set(Truth::True)
        })
}

proof fn lemma_same_test(
    bare: Predicate,
    put: Predicate,
    test: Predicate,
    left: Term,
    right: Term,
)
    requires
        compares(bare.formal(), left.formal(), Op::Eq(None), each(seq![right]), Truth::False.chosen()),
        put_in(bare.formal(), "both_missing"@, Truth::True.chosen(), put.formal()),
        dressed(test.formal(), put.formal()),
    ensures
        is_same_test(test, left, right),
{
    reveal_strlit("both_missing");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    Truth::True.lemma_reads();
    Truth::False.lemma_reads();
    lemma_plain_options(
        bare.formal(),
        left.formal(),
        Op::Eq(None),
        each(seq![right]),
        Truth::False.chosen(),
    );
    assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies (p matches means::Predicate::Test(t) && {
            &&& says_term(left.formal(), t.test)
            &&& t.values.len() == 1
            &&& says_term(right.formal(), t.values[0])
            &&& t.op is Eq
            &&& t.matches == means::Choice::Set(Quantor::Any)
            &&& t.elements == means::Choice::Set(Elements::Any)
            &&& t.negated == means::Choice::Set(false)
            &&& t.convert is None
            &&& t.missing == means::Choice::Set(Truth::False)
            &&& t.both_missing == means::Choice::Set(Truth::True)
        }) by {
        lemma_test(
            bare.formal(),
            test.formal(),
            left.formal(),
            Op::Eq(None),
            each(seq![right]),
            Truth::False.chosen(),
            p,
        );
        let j = test.formal();
        assert(get(j, "test"@) == get(bare.formal(), "test"@));
        assert(get(j, "match"@) is None);
        assert(get(j, "as"@) is None);
        assert(get(j, "elements"@) is None);
        assert(get(j, "negated"@) is None);
        assert(get(j, "both_missing"@) == Some(Truth::True.chosen()));
        let t = p->Test_0;
        assert(t.missing == means::Choice::Set(Truth::False));
        assert(t.both_missing == means::Choice::Set(Truth::True));
        assert(t.op is Eq);
        let all = each(seq![right])->List_0;
        assert(all.len() == 1 && all[0] == right.formal());
        assert(t.values.len() == 1);
        assert(says_term(all[0], t.values[0]));
    }
}

/// The test of a placeholder that [`Lowering::wheres_near`] gives: of entry `k`, that the two
/// sides of the join are equal or both missing, or true where those of `near` that have it are
/// all absent.
pub(super) open spec fn is_same_join(
    l: Lowering,
    k: int,
    input: usize,
    near: Seq<usize>,
    test: Predicate,
) -> bool {
    let name = l.placeholders.entries()[k].0@;
    let found = l.placeholders.entries()[k].1;
    exists|have: BTreeSet<usize>, left: Term, right: Term, base: Predicate|
        {
            &&& have@ == near.to_set().intersect(found.by@.dom())
            &&& ph_side(l, name, "left"@, left)
            &&& ph_side(l, name, "right"@, right)
            &&& #[trigger] is_same_test(base, left, right)
            &&& #[trigger] is_unless(l, seq![have], input, base, test)
        }
}

/// The test of an interval: what [`Lowering::held`] gives, or true where `other` is absent.
#[verifier::prophetic]
pub(super) open spec fn held_said(
    l: Lowering,
    events: Events,
    input: usize,
    other: usize,
    pair: (usize, usize),
    test: Predicate,
) -> bool {
    exists|alone: BTreeSet<usize>, base: Predicate|
        {
            &&& alone@ == Set::<usize>::empty().insert(other)
            &&& #[trigger] is_unless(l, seq![alone], input, base, test)
            &&& #[trigger] call_ensures(Lowering::held, (&l, &events, pair.0, pair.1, input), base)
        }
}

/// The tests of `input` against one of its group: that of an interval where the two are an entity
/// and an event with a time (`timed`), then that their events are two where `two`.
#[verifier::prophetic]
pub(super) open spec fn one_said(
    l: Lowering,
    events: Events,
    input: usize,
    other: usize,
    timed: Option<(usize, usize)>,
    two: bool,
    out: Seq<Predicate>,
) -> bool {
    &&& call_ensures(Lowering::timed_pair, (&l, input, other), timed)
    &&& call_ensures(Lowering::may_be_one, (&l, input, other), two)
    &&& out.len() == (if timed is Some {
        1int
    } else {
        0int
    }) + (if two {
        1int
    } else {
        0int
    })
    &&& (timed matches Some(pair) ==> held_said(l, events, input, other, pair, out[0]))
    &&& two ==> lets_twice(l, out[out.len() - 1])
}

/// The tests of `input` against each of `near`, in order.
#[verifier::prophetic]
pub(super) open spec fn near_rest(
    l: Lowering,
    events: Events,
    input: usize,
    near: Seq<usize>,
    out: Seq<Predicate>,
) -> bool
    decreases near.len(),
{
    if near.len() == 0 {
        out.len() == 0
    } else {
        exists|cut: int, timed: Option<(usize, usize)>, two: bool|
            {
                &&& 0 <= cut <= out.len()
                &&& near_rest(l, events, input, near.drop_last(), #[trigger] out.take(cut))
                &&& #[trigger] one_said(l, events, input, near.last(), timed, two, out.skip(cut))
            }
    }
}

proof fn lemma_near_rest(
    l: Lowering,
    events: Events,
    input: usize,
    near: Seq<usize>,
    out: Seq<Predicate>,
    cut: int,
    timed: Option<(usize, usize)>,
    two: bool,
)
    requires
        near.len() > 0,
        0 <= cut <= out.len(),
        near_rest(l, events, input, near.drop_last(), out.take(cut)),
        one_said(l, events, input, near.last(), timed, two, out.skip(cut)),
    ensures
        near_rest(l, events, input, near, out),
{
}

/// What [`Lowering::wheres_near`] gives: one test for each placeholder that only events that may
/// be absent have, that `input` has and some of `near` under another condition, then those of
/// each of `near`.
#[verifier::prophetic]
pub(super) open spec fn near_said(
    l: Lowering,
    events: Events,
    input: usize,
    near: Seq<usize>,
    out: Seq<Predicate>,
) -> bool {
    let of = picks(
        l.placeholders.entries().len() as int,
        |k: int| open_for(l, l.placeholders.entries()[k].1, input, near),
    );
    &&& out.len() >= of.len()
    &&& forall|j: int|
        0 <= j < of.len() ==> is_same_join(l, of[j], input, near, #[trigger] out[j])
    &&& near_rest(l, events, input, near, out.skip(of.len() as int))
}

proof fn lemma_open_for(
    l: Lowering,
    found: Placeholder,
    input: usize,
    near: Seq<usize>,
    have: Set<usize>,
)
    requires
        have == near.to_set().intersect(found.by@.dom()),
    ensures
        open_for(l, found, input, near) == (found.by@.contains_key(input) && all_lack(l, found)
            && !(forall|x: usize| #[trigger]
            have.contains(x) ==> found.by@.contains_key(x) && found.by@[x] == found.by@[input])),
{
    if open_for(l, found, input, near) {
        let i = choose|i: int| 0 <= i < near.len() && shares_by(found, #[trigger] near[i], input);
        assert(near.to_set().contains(near[i]));
        assert(have.contains(near[i]));
    }
    if found.by@.contains_key(input) && all_lack(l, found) && !(forall|x: usize| #[trigger]
        have.contains(x) ==> found.by@.contains_key(x) && found.by@[x] == found.by@[input]) {
        let x = choose|x: usize|
            #[trigger] have.contains(x) && !(found.by@.contains_key(x) && found.by@[x]
                == found.by@[input]);
        assert(near.contains(x));
        let i = choose|i: int| 0 <= i < near.len() && near[i] == x;
        assert(shares_by(found, near[i], input));
    }
}

/// The inputs of `order` that no group of `tied` has.
pub(super) open spec fn alone_in(order: Seq<usize>, tied: Seq<Seq<usize>>) -> Seq<usize> {
    order.filter(|x: usize| !flat(tied).contains(x))
}

/// How many chains the group `g` has: the first one, each other one for each of its inputs.
pub(super) open spec fn orders_of(groups: Seq<Seq<usize>>, g: int) -> int {
    if g == 0 {
        1
    } else {
        groups[g].len() as int
    }
}

/// The inputs of a chain that are tested against the one at `k` as its group.
pub(super) open spec fn near_of(orders: int, around: Seq<usize>, k: int) -> Seq<usize> {
    if orders == 1 {
        Seq::empty()
    } else {
        around.take(k)
    }
}

/// The tests of one join: those of [`Lowering::wheres`] for what is there then, and then those of
/// [`Lowering::wheres_near`].
#[verifier::prophetic]
pub(super) open spec fn join_said(
    was: Lowering,
    events: Events,
    input: usize,
    there: Seq<usize>,
    near: Seq<usize>,
    tests: Seq<Predicate>,
) -> bool {
    exists|
        first: Seq<Predicate>,
        second: Seq<Predicate>,
        before: Lowering,
        mid: Lowering,
    |
        {
            &&& tests == first + second
            &&& grows(was, before)
            &&& #[trigger] wheres_said(before, mid, events, input, there, first)
            &&& #[trigger] near_said(mid, events, input, near, second)
        }
}

/// The chain `c` of the group `g`: its group's inputs from the one at `c` around, each with the
/// tests of its join after all the groups before and the chain so far.
#[verifier::prophetic]
pub(super) open spec fn chain_said(
    was: Lowering,
    events: Events,
    groups: Seq<Seq<usize>>,
    g: int,
    c: int,
    chain: Seq<(usize, Vec<Predicate>)>,
) -> bool {
    let around = rotated(groups[g], c);
    &&& inputs_of(chain) == around
    &&& forall|k: int|
        0 <= k < chain.len() ==> join_said(
            was,
            events,
            around[k],
            flat(groups.take(g)) + around.take(k + 1),
            near_of(orders_of(groups, g), around, k),
            (#[trigger] chain[k]).1@,
        )
}

/// The chains of the group `g`, one for each order.
#[verifier::prophetic]
pub(super) open spec fn group_said(
    was: Lowering,
    events: Events,
    groups: Seq<Seq<usize>>,
    g: int,
    chains: Seq<Chain>,
) -> bool {
    &&& chains.len() == orders_of(groups, g)
    &&& forall|c: int|
        0 <= c < chains.len() ==> chain_said(was, events, groups, g, c, (#[trigger] chains[c])@)
}

/// What [`Lowering::chains_around`] gives: the chains of the inputs tied to none, then those of
/// each group of `tied`.
#[verifier::prophetic]
pub(super) open spec fn chains_said(
    was: Lowering,
    events: Events,
    order: Seq<usize>,
    tied: Seq<Seq<usize>>,
    out: Seq<Vec<Chain>>,
) -> bool {
    let groups = seq![alone_in(order, tied)] + tied;
    &&& out.len() == groups.len()
    &&& forall|g: int|
        0 <= g < out.len() ==> group_said(was, events, groups, g, (#[trigger] out[g])@)
}

proof fn lemma_none_apart(order: Seq<usize>, apart: Seq<usize>)
    requires
        apart.len() == 0,
    ensures
        order.filter(|x: usize| !apart.contains(x)) == order,
    decreases order.len(),
{
    reveal(Seq::filter);
    if order.len() > 0 {
        lemma_none_apart(order.drop_last(), apart);
        assert(order.drop_last().push(order.last()) =~= order);
    } else {
        assert(order.filter(|x: usize| !apart.contains(x)) =~= order);
    }
}

/// Where the inputs apart are those of `order` that may be absent, the others are those that have
/// to be there, and the two are all of them.
proof fn lemma_parted_once(l: Lowering, order: Seq<usize>, apart: Seq<usize>)
    requires
        apart.to_multiset() == parted(l, order, true).to_multiset(),
    ensures
        order.filter(|x: usize| !apart.contains(x)) == parted(l, order, false),
        (order.filter(|x: usize| !apart.contains(x)) + apart).to_multiset() == order.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let free = |x: usize| !apart.contains(x);
    let there = |i: usize| l.optional@.contains(i) == false;
    assert forall|x: usize| order.contains(x) implies (#[trigger] free(x)) == there(x) by {
        assert(apart.contains(x) <==> apart.to_multiset().count(x) > 0);
        assert(parted(l, order, true).contains(x) <==> parted(l, order, true).to_multiset().count(
            x,
        ) > 0);
        lemma_in_filter(order, |i: usize| l.optional@.contains(i) == true, x);
    }
    lemma_same_filter(order, free, there);
    lemma_both_parts_of(l, order);
    vstd::seq_lib::lemma_multiset_commutative(parted(l, order, false), apart);
    vstd::seq_lib::lemma_multiset_commutative(parted(l, order, false), parted(l, order, true));
}

proof fn lemma_in_filter(s: Seq<usize>, p: spec_fn(usize) -> bool, x: usize)
    ensures
        s.filter(p).contains(x) <==> s.contains(x) && p(x),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        lemma_in_filter(rest, p, x);
        assert(rest.push(s.last()) =~= s);
        if p(s.last()) {
            assert(s.filter(p) == rest.filter(p).push(s.last()));
        } else {
            assert(s.filter(p) == rest.filter(p));
        }
    }
}

proof fn lemma_same_filter(s: Seq<usize>, p: spec_fn(usize) -> bool, q: spec_fn(usize) -> bool)
    requires
        forall|x: usize| s.contains(x) ==> #[trigger] p(x) == q(x),
    ensures
        s.filter(p) == s.filter(q),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall|x: usize| rest.contains(x) implies #[trigger] p(x) == q(x) by {
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == x;
            assert(s[k] == x);
        }
        lemma_same_filter(rest, p, q);
        assert(s[s.len() - 1] == s.last());
        assert(p(s.last()) == q(s.last()));
    }
}

proof fn lemma_both_parts_of(l: Lowering, order: Seq<usize>)
    ensures
        parted(l, order, false).to_multiset().add(parted(l, order, true).to_multiset())
            == order.to_multiset(),
    decreases order.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    reveal(Seq::filter);
    if order.len() == 0 {
        assert(parted(l, order, false).to_multiset().len() == 0);
        assert(parted(l, order, true).to_multiset().len() == 0);
        assert(order.to_multiset().len() == 0);
        assert(parted(l, order, false).to_multiset().add(parted(l, order, true).to_multiset())
            =~= order.to_multiset());
    } else {
        let rest = order.drop_last();
        let last = order.last();
        lemma_both_parts_of(l, rest);
        assert(rest.push(last) =~= order);
        if l.optional@.contains(last) {
            assert(parted(l, order, true) == parted(l, rest, true).push(last));
            assert(parted(l, order, false) == parted(l, rest, false));
        } else {
            assert(parted(l, order, false) == parted(l, rest, false).push(last));
            assert(parted(l, order, true) == parted(l, rest, true));
        }
        assert(parted(l, order, false).to_multiset().add(parted(l, order, true).to_multiset())
            =~= order.to_multiset());
    }
}

/// `not` of `present` holds of a row where its term has no value.
proof fn lemma_absent_tells(w: World, a: Predicate, t: Term, s: Scope, v: Value)
    requires
        asks_absent(a, t),
        worth(w, t, s, v),
    ensures
        true_when(w, a, s, !there_is(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(a.formal(), p) implies tells(
        w,
        p,
        s,
        !there_is(v),
    ) by {
        let q = p->Not_0;
        let x = (*q)->Present_0;
        assert(gives(w, x, s, v));
        lemma_not_present_tells(w, x, s, v);
    }
}

/// `present` holds of a row where its term has a value.
proof fn lemma_there_tells(w: World, a: Predicate, t: Term, s: Scope, v: Value)
    requires
        asks_present(a, t),
        worth(w, t, s, v),
    ensures
        true_when(w, a, s, there_is(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(a.formal(), p) implies tells(
        w,
        p,
        s,
        there_is(v),
    ) by {
        let x = p->Present_0;
        assert(gives(w, x, s, v));
        lemma_present_tells(w, x, s, v);
    }
}

/// `all` of some parts that hold as said holds where each does.
proof fn lemma_all_true(w: World, r: Predicate, of: Seq<Predicate>, s: Scope, hold: Seq<bool>)
    requires
        of.len() == hold.len(),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of, ps)),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], s, hold[i]),
    ensures
        true_when(w, r, s, forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        forall|i: int| 0 <= i < hold.len() ==> hold[i],
    ) by {
        let ps = p->All_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], s, hold[i]) by {
            assert(true_when(w, of[i], s, hold[i]));
        }
        lemma_all_tells(w, ps, s, hold);
    }
}

/// The same of `any`.
proof fn lemma_any_true(w: World, r: Predicate, of: Seq<Predicate>, s: Scope, hold: Seq<bool>)
    requires
        of.len() == hold.len(),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(of, ps)),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], s, hold[i]),
    ensures
        true_when(w, r, s, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        exists|i: int| 0 <= i < hold.len() && hold[i],
    ) by {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], s, hold[i]) by {
            assert(true_when(w, of[i], s, hold[i]));
        }
        lemma_any_tells(w, ps, s, hold);
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether a condition says something of both inputs: a variable that both
    /// have by conditions of their own, a key of their join, or a condition that
    /// needs one and the other.
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> r == meets_said(*self, *events, one, other),
    )]
    pub(super) fn meets(&self, events: &Events, one: usize, other: usize) -> bool {
        if !self.shared(one, other).is_empty() {
            return true;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= events.pairs@.len(),
                forall|j: int| 0 <= j < k ==> {
                    let pair = #[trigger] events.pairs@[j];
                    !((pair.left == one && pair.right == other) || (pair.left == other && pair.right
                        == one))
                },
            decreases events.pairs@.len() - k,
        ))]
        while k < events.pairs.len() {
            let pair = &events.pairs[k];
            if (pair.left == one && pair.right == other)
                || (pair.left == other && pair.right == one)
            {
                return true;
            }
            k += 1;
        }
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= events.wheres@.len(),
                kept(*self, *events) ==> !shared_by(*self, one, other),
                !paired(*events, one, other),
                kept(*self, *events) ==> forall|j: int| 0 <= j < c ==> !needs_both(
                    (#[trigger] events.wheres@[j]).needs@,
                    one,
                    other,
                ),
            decreases events.wheres@.len() - c,
        ))]
        while c < events.wheres.len() {
            if needs_each(&events.wheres[c].needs, one, other) {
                return true;
            }
            c += 1;
        }
        false
    }
}

/// Whether a set has `one` and another set has `other`.
#[verus_spec(r =>
    ensures
        sets_kept(needs@) ==> r == needs_both(needs@, one, other),
)]
fn needs_each(needs: &[BTreeSet<usize>], one: usize, other: usize) -> bool {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    let mut a = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= needs@.len(),
            sets_kept(needs@) ==> forall|i: int, j: int|
                0 <= i < a && 0 <= j < needs@.len() && (#[trigger] needs@[i])@.contains(one) && (
                #[trigger] needs@[j])@ != needs@[i]@ ==> !needs@[j]@.contains(other),
        decreases needs@.len() - a,
    ))]
    while a < needs.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        if needs[a].contains(&one) {
            let mut b = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    a < needs@.len(),
                    b <= needs@.len(),
                    sets_kept(needs@) ==> needs@[a as int]@.contains(one),
                    sets_kept(needs@) ==> forall|j: int|
                        0 <= j < b && (#[trigger] needs@[j])@ != needs@[a as int]@
                            ==> !needs@[j]@.contains(other),
                decreases needs@.len() - b,
            ))]
            while b < needs.len() {
                proof! {
                    broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                }
                if differ(&needs[b], &needs[a]) && needs[b].contains(&other) {
                    return true;
                }
                b += 1;
            }
        }
        a += 1;
    }
    false
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether every input that has a variable may be absent.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r == all_lack(*self, *found),
    )]
    pub(super) fn is_open(&self, found: &Placeholder) -> bool {
        self.all_may_lack(found)
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The variables that two inputs have by conditions of their own.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus reads no let chains")
    )]
    #[verus_spec(r =>
        ensures
            well_kept(*self) ==> {
                &&& forall|k: int| 0 <= k < r@.len() ==> exists|n: int|
                    0 <= n < self.placeholders.entries().len() && *(#[trigger] r@[k]) == (
                    #[trigger] self.placeholders.entries()[n]).1 && shares_by(
                        self.placeholders.entries()[n].1,
                        one,
                        other,
                    )
                &&& forall|n: int| 0 <= n < self.placeholders.entries().len() && shares_by(
                    (#[trigger] self.placeholders.entries()[n]).1,
                    one,
                    other,
                ) ==> exists|k: int|
                    0 <= k < r@.len() && *(#[trigger] r@[k]) == self.placeholders.entries()[n].1
                &&& (r@.len() == 0) == !shared_by(*self, one, other)
            },
    )]
    fn shared(&self, one: usize, other: usize) -> Vec<&Placeholder> {
        let all = self.placeholders.all();
        let mut out: Vec<&Placeholder> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                all@ == self.placeholders.entries(),
                well_kept(*self) ==> {
                    &&& forall|k: int| 0 <= k < out@.len() ==> exists|n: int|
                        0 <= n < all@.len() && *(#[trigger] out@[k]) == (#[trigger] all@[n]).1
                            && shares_by(all@[n].1, one, other)
                    &&& forall|n: int| 0 <= n < i && shares_by((#[trigger] all@[n]).1, one, other)
                        ==> exists|k: int| 0 <= k < out@.len() && *(#[trigger] out@[k]) == all@[n].1
                },
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                if well_kept(*self) {
                    assert(kept_well(self.placeholders.entries()[i as int].1));
                }
            }
            let found = &all[i].1;
            proof_decl! { let ghost had = out@; }
            let by = (found.by.get(&one), found.by.get(&other));
            if let (Some(a), Some(b)) = by {
                if *a != *b {
                    out.push(found);
                }
            }
            proof! {
                if well_kept(*self) {
                    assert forall|k: int| 0 <= k < out@.len() implies exists|n: int|
                        0 <= n < all@.len() && *(#[trigger] out@[k]) == (#[trigger] all@[n]).1
                            && shares_by(all@[n].1, one, other) by {
                        if k < had.len() {
                            assert(out@[k] == had[k]);
                        } else {
                            assert(*out@[k] == all@[i as int].1);
                        }
                    }
                    assert forall|n: int| 0 <= n < i + 1 && shares_by(
                        (#[trigger] all@[n]).1,
                        one,
                        other,
                    ) implies exists|k: int| 0 <= k < out@.len() && *(#[trigger] out@[k]) == all@[n].1 by {
                        if n < i {
                            let k = choose|k: int| 0 <= k < had.len() && *(#[trigger] had[k]) == all@[n].1;
                            assert(out@[k] == had[k]);
                        } else {
                            assert(*out@[had.len() as int] == all@[n].1);
                        }
                    }
                }
            }
            i += 1;
        }
        proof! {
            if well_kept(*self) {
                if out@.len() > 0 {
                    assert(shared_by(*self, one, other)) by {
                        let n = choose|n: int|
                            0 <= n < all@.len() && *out@[0] == (#[trigger] all@[n]).1 && shares_by(
                                all@[n].1,
                                one,
                                other,
                            );
                        assert(shares_by(self.placeholders.entries()[n].1, one, other));
                    }
                }
                if shared_by(*self, one, other) {
                    let n = choose|n: int|
                        0 <= n < all@.len() && shares_by(
                            (#[trigger] self.placeholders.entries()[n]).1,
                            one,
                            other,
                        );
                    assert(shares_by(all@[n].1, one, other));
                }
            }
        }
        out
    }

    /// Whether two inputs that may be absent are tested against each other, and
    /// not only against those that have to be there: by a condition, or as an
    /// entity and an event with a time.
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> (tested(*self, *events, one, other) ==> r) && (r ==> may_tested(
                *self,
                *events,
                one,
                other,
            )),
    )]
    fn linked(&self, events: &Events, one: usize, other: usize) -> bool {
        self.timed_pair(one, other).is_some() || self.asked(events, one, other)
    }

    /// Whether a condition that needs two inputs that may be absent is tested of
    /// them, and of none that has to be there in place of one.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> r == asked_of(*self, *events, one, other),
    )]
    fn asked(&self, events: &Events, one: usize, other: usize) -> bool {
        let shared = self.shared(one, other);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= shared@.len(),
                well_kept(*self) ==> forall|k: int|
                    0 <= k < i ==> !all_lack(*self, *(#[trigger] shared@[k])),
            decreases shared@.len() - i,
        ))]
        while i < shared.len() {
            if self.is_open(shared[i]) {
                proof! {
                    if kept(*self, *events) {
                        let n = choose|n: int|
                            0 <= n < self.placeholders.entries().len() && *shared@[i as int] == (
                            #[trigger] self.placeholders.entries()[n]).1 && shares_by(
                                self.placeholders.entries()[n].1,
                                one,
                                other,
                            );
                        assert(all_lack(*self, self.placeholders.entries()[n].1));
                    }
                }
                return true;
            }
            i += 1;
        }
        proof! {
            if well_kept(*self) {
                assert forall|n: int|
                    0 <= n < self.placeholders.entries().len() && shares_by(
                        (#[trigger] self.placeholders.entries()[n]).1,
                        one,
                        other,
                    ) implies !all_lack(*self, self.placeholders.entries()[n].1) by {
                    let k = choose|k: int|
                        0 <= k < shared@.len() && *(#[trigger] shared@[k])
                            == self.placeholders.entries()[n].1;
                    assert(!all_lack(*self, *shared@[k]));
                }
            }
        }
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= events.wheres@.len(),
                kept(*self, *events) ==> forall|n: int|
                    0 <= n < self.placeholders.entries().len() && shares_by(
                        (#[trigger] self.placeholders.entries()[n]).1,
                        one,
                        other,
                    ) ==> !all_lack(*self, self.placeholders.entries()[n].1),
                kept(*self, *events) ==> forall|j: int| 0 <= j < c ==> !apart_needs(
                    self.optional@,
                    (#[trigger] events.wheres@[j]).needs@,
                    one,
                    other,
                ),
            decreases events.wheres@.len() - c,
        ))]
        while c < events.wheres.len() {
            if self.needs_apart(&events.wheres[c], one, other) {
                return true;
            }
            c += 1;
        }
        false
    }

    /// Whether a condition needs `one` in a set of which all may be absent, and `other` in
    /// another.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) && sets_kept(conjunct.needs@) ==> r == apart_needs(
                self.optional@,
                conjunct.needs@,
                one,
                other,
            ),
    )]
    fn needs_apart(&self, conjunct: &Conjunct<'_>, one: usize, other: usize) -> bool {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let open = conjunct.open(&self.optional);
        proof_decl! {
            let ghost right = btree_set_inv(&self.optional) && sets_kept(conjunct.needs@);
        }
        proof! {
            if right {
                assert forall|k: int| 0 <= k < open@.len() implies btree_set_inv(#[trigger] open@[k]) by {
                    assert(open_need(conjunct.needs@, self.optional@, *open@[k]));
                    let n = choose|n: int| 0 <= n < conjunct.needs@.len() && #[trigger] conjunct.needs@[n] == *open@[k];
                    assert(btree_set_inv(&conjunct.needs@[n]));
                }
            }
        }
        let mut a = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a <= open@.len(),
                right ==> forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k]),
                right ==> forall|i: int, j: int|
                    0 <= i < a && 0 <= j < open@.len() && (#[trigger] open@[i])@.contains(one) && (
                    #[trigger] open@[j])@ != open@[i]@ ==> !open@[j]@.contains(other),
            decreases open@.len() - a,
        ))]
        while a < open.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            if open[a].contains(&one) {
                let mut b = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        a < open@.len(),
                        b <= open@.len(),
                        right ==> forall|k: int| 0 <= k < open@.len() ==> btree_set_inv(#[trigger] open@[k]),
                        right ==> open@[a as int]@.contains(one),
                        right ==> forall|j: int|
                            0 <= j < b && (#[trigger] open@[j])@ != open@[a as int]@
                                ==> !open@[j]@.contains(other),
                    decreases open@.len() - b,
                ))]
                while b < open.len() {
                    proof! {
                        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                    }
                    if differ(open[b], open[a]) && open[b].contains(&other) {
                        proof! {
                            if right {
                                assert(open_need(conjunct.needs@, self.optional@, *open@[a as int]));
                                assert(open_need(conjunct.needs@, self.optional@, *open@[b as int]));
                                let n = choose|n: int| 0 <= n < conjunct.needs@.len() && #[trigger] conjunct.needs@[n] == *open@[a as int];
                                let m = choose|m: int| 0 <= m < conjunct.needs@.len() && #[trigger] conjunct.needs@[m] == *open@[b as int];
                                assert(conjunct.needs@[n]@.contains(one));
                                assert(conjunct.needs@[m]@.contains(other));
                            }
                        }
                        return true;
                    }
                    b += 1;
                }
            }
            a += 1;
        }
        proof! {
            if right && apart_needs(self.optional@, conjunct.needs@, one, other) {
                let (n, m) = choose|n: int, m: int|
                    0 <= n < conjunct.needs@.len() && 0 <= m < conjunct.needs@.len() && (
                    #[trigger] conjunct.needs@[n])@.subset_of(self.optional@) && (
                    #[trigger] conjunct.needs@[m])@.subset_of(self.optional@)
                        && conjunct.needs@[n]@.contains(one) && conjunct.needs@[m]@.contains(other)
                        && conjunct.needs@[m]@ != conjunct.needs@[n]@;
                assert(listed(open@, conjunct.needs@[n]) && listed(open@, conjunct.needs@[m]));
                let i = choose|k: int| 0 <= k < open@.len() && *#[trigger] open@[k] == conjunct.needs@[n];
                let j = choose|k: int| 0 <= k < open@.len() && *#[trigger] open@[k] == conjunct.needs@[m];
                assert(open@[i]@.contains(one) && open@[j]@ != open@[i]@);
            }
        }
        false
    }

    /// Whether an input that may be absent is joined with one that has to be
    /// there.
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> r == tied_of(*self, *events, input),
    )]
    fn tied(&self, events: &Events, input: usize) -> bool {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let mut other = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                other <= self.inputs@.len(),
                kept(*self, *events) ==> forall|o: usize|
                    o < other && !self.optional@.contains(o) ==> !#[trigger] shared_by(*self, input, o),
            decreases self.inputs@.len() - other,
        ))]
        while other < self.inputs.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            if !self.optional.contains(&other) && !self.shared(input, other).is_empty() {
                return true;
            }
            other += 1;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= events.pairs@.len(),
                kept(*self, *events) ==> forall|j: int| 0 <= j < k ==> {
                    let pair = #[trigger] events.pairs@[j];
                    !((pair.left == input && !self.optional@.contains(pair.right)) || (pair.right
                        == input && !self.optional@.contains(pair.left)))
                },
            decreases events.pairs@.len() - k,
        ))]
        while k < events.pairs.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            let pair = &events.pairs[k];
            if (pair.left == input && !self.optional.contains(&pair.right))
                || (pair.right == input && !self.optional.contains(&pair.left))
            {
                return true;
            }
            k += 1;
        }
        proof_decl! {
            let ghost none_shared = forall|o: usize|
                o < self.inputs@.len() && !self.optional@.contains(o) ==> !#[trigger] shared_by(*self, input, o);
            let ghost none_paired = forall|j: int| 0 <= j < events.pairs@.len() ==> {
                let pair = #[trigger] events.pairs@[j];
                !((pair.left == input && !self.optional@.contains(pair.right)) || (pair.right
                    == input && !self.optional@.contains(pair.left)))
            };
        }
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= events.wheres@.len(),
                kept(*self, *events) ==> none_shared && none_paired,
                kept(*self, *events) ==> forall|j: int| 0 <= j < c ==> !needs_there(
                    self.optional@,
                    (#[trigger] events.wheres@[j]).needs@,
                    input,
                ),
            decreases events.wheres@.len() - c,
        ))]
        while c < events.wheres.len() {
            if self.needs_one_there(&events.wheres[c], input) {
                return true;
            }
            c += 1;
        }
        false
    }

    /// Whether a condition needs an input that has to be there beside `input`, which it needs in
    /// a set of which all may be absent.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) && sets_kept(conjunct.needs@) ==> r == needs_there(
                self.optional@,
                conjunct.needs@,
                input,
            ),
    )]
    fn needs_one_there(&self, conjunct: &Conjunct<'_>, input: usize) -> bool {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        proof_decl! {
            let ghost right = btree_set_inv(&self.optional) && sets_kept(conjunct.needs@);
        }
        let mut there = false;
        let mut a = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a <= conjunct.needs@.len(),
                right == (btree_set_inv(&self.optional) && sets_kept(conjunct.needs@)),
                right ==> there == exists|i: int| 0 <= i < a && !(#[trigger] conjunct.needs@[i])@.contains(input)
                    && !conjunct.needs@[i]@.subset_of(self.optional@),
            decreases conjunct.needs@.len() - a,
        ))]
        while a < conjunct.needs.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                if right {
                    assert(btree_set_inv(&conjunct.needs@[a as int]));
                }
            }
            let set = &conjunct.needs[a];
            there = there || (!set.contains(&input) && !within(set, &self.optional));
            a += 1;
        }
        if !there {
            return false;
        }
        let open = conjunct.open(&self.optional);
        let mut b = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                b <= open@.len(),
                right ==> forall|j: int| 0 <= j < b ==> !(#[trigger] open@[j])@.contains(input),
            decreases open@.len() - b,
        ))]
        while b < open.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                if right {
                    assert(open_need(conjunct.needs@, self.optional@, *open@[b as int]));
                    let n = choose|n: int| 0 <= n < conjunct.needs@.len() && #[trigger] conjunct.needs@[n] == *open@[b as int];
                    assert(btree_set_inv(&conjunct.needs@[n]));
                }
            }
            if open[b].contains(&input) {
                proof! {
                    if right {
                        assert(open_need(conjunct.needs@, self.optional@, *open@[b as int]));
                        let n = choose|n: int| 0 <= n < conjunct.needs@.len() && #[trigger] conjunct.needs@[n] == *open@[b as int];
                        assert(conjunct.needs@[n]@.contains(input));
                    }
                }
                return true;
            }
            b += 1;
        }
        proof! {
            if right {
                assert forall|n: int| 0 <= n < conjunct.needs@.len() && (#[trigger] conjunct.needs@[n])@.subset_of(self.optional@)
                    implies !conjunct.needs@[n]@.contains(input) by {
                    assert(listed(open@, conjunct.needs@[n]));
                    let k = choose|k: int| 0 <= k < open@.len() && *#[trigger] open@[k] == conjunct.needs@[n];
                    assert(!open@[k]@.contains(input));
                }
            }
        }
        false
    }

    /// Those of `left` that are tested against `one`, and the others.
    #[verus_spec(r =>
        ensures
            r.0@.len() + r.1@.len() == left@.len(),
            r.0@.to_multiset().add(r.1@.to_multiset()) == left@.to_multiset(),
            forall|j: int| 0 <= j < r.0@.len() ==> left@.contains(#[trigger] r.0@[j]),
            forall|j: int| 0 <= j < r.1@.len() ==> left@.contains(#[trigger] r.1@[j]),
            kept(*self, *events) ==> forall|j: int| 0 <= j < r.0@.len() ==> may_tested(*self, *events, one, #[trigger] r.0@[j]),
            kept(*self, *events) ==> forall|j: int| 0 <= j < r.1@.len() ==> !tested(*self, *events, one, #[trigger] r.1@[j]),
    )]
    fn partition(&self, events: &Events, one: usize, left: &[usize]) -> (Vec<usize>, Vec<usize>) {
        let mut new: Vec<usize> = Vec::new();
        let mut rest: Vec<usize> = Vec::new();
        let mut i = 0;
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert(left@.take(0) =~= Seq::<usize>::empty());
            assert(new@.to_multiset().len() == 0 && rest@.to_multiset().len() == 0);
            assert(left@.take(0).to_multiset().len() == 0);
            assert(new@.to_multiset().add(rest@.to_multiset()) =~= left@.take(0).to_multiset());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= left@.len(),
                new@.len() + rest@.len() == i,
                new@.to_multiset().add(rest@.to_multiset()) == left@.take(i as int).to_multiset(),
                forall|j: int| 0 <= j < new@.len() ==> left@.contains(#[trigger] new@[j]),
                forall|j: int| 0 <= j < rest@.len() ==> left@.contains(#[trigger] rest@[j]),
                kept(*self, *events) ==> forall|j: int| 0 <= j < new@.len() ==> may_tested(*self, *events, one, #[trigger] new@[j]),
                kept(*self, *events) ==> forall|j: int| 0 <= j < rest@.len() ==> !tested(*self, *events, one, #[trigger] rest@[j]),
            decreases left@.len() - i,
        ))]
        while i < left.len() {
            let other = left[i];
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(left@.take(i + 1) =~= left@.take(i as int).push(other));
                assert(left@[i as int] == other);
            }
            if self.linked(events, one, other) {
                new.push(other);
            } else {
                rest.push(other);
            }
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(new@.to_multiset().add(rest@.to_multiset()) =~= left@.take(i + 1).to_multiset());
            }
            i += 1;
        }
        proof! { assert(left@.take(i as int) =~= left@); }
        (new, rest)
    }

    /// The first of `left` with those that are tested against it, also by way of others, and
    /// the inputs left.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            left@.len() > 0,
        ensures
            r.0@.len() > 0,
            r.0@.len() + r.1@.len() == left@.len(),
            r.0@.to_multiset().add(r.1@.to_multiset()) == left@.to_multiset(),
            forall|j: int| 0 <= j < r.0@.len() ==> left@.contains(#[trigger] r.0@[j]),
            forall|j: int| 0 <= j < r.1@.len() ==> left@.contains(#[trigger] r.1@[j]),
            kept(*self, *events) ==> connected(*self, *events, r.0@) && far(*self, *events, r.0@, r.1@),
    )]
    fn group_of(&self, events: &Events, left: Vec<usize>) -> (Vec<usize>, Vec<usize>) {
        proof_decl! {
            let ghost start = left@;
            let ghost right = kept(*self, *events);
        }
        let mut left = left;
        let first = left.remove(0);
        let mut group = vec![first];
        let mut n = 0;
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert(start =~= seq![first] + left@);
            assert(group@ =~= seq![first]);
            vstd::seq_lib::lemma_multiset_commutative(seq![first], left@);
            assert forall|j: int| 0 <= j < left@.len() implies start.contains(#[trigger] left@[j]) by {
                assert(start[j + 1] == left@[j]);
            }
            assert(start[0] == group@[0]);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                right == kept(*self, *events),
                n <= group@.len(),
                group@.len() > 0,
                group@.len() + left@.len() == start.len(),
                group@.to_multiset().add(left@.to_multiset()) == start.to_multiset(),
                forall|j: int| 0 <= j < group@.len() ==> start.contains(#[trigger] group@[j]),
                forall|j: int| 0 <= j < left@.len() ==> start.contains(#[trigger] left@[j]),
                right ==> connected(*self, *events, group@),
                right ==> far(*self, *events, group@.take(n as int), left@),
            decreases start.len() - n,
        ))]
        while n < group.len() {
            let one = group[n];
            let (mut new, rest) = self.partition(events, one, left.as_slice());
            proof_decl! { let ghost (had, added) = (group@, new@); }
            group.append(&mut new);
            proof! {
                assert(group@ =~= had + added);
                vstd::seq_lib::lemma_multiset_commutative(had, added);
                assert(group@.to_multiset().add(rest@.to_multiset()) =~= start.to_multiset());
                assert forall|j: int| 0 <= j < group@.len() implies start.contains(#[trigger] group@[j]) by {
                    if j < had.len() {
                        assert(group@[j] == had[j]);
                    } else {
                        assert(group@[j] == added[j - had.len()]);
                        assert(left@.contains(added[j - had.len()]));
                    }
                }
                assert forall|j: int| 0 <= j < rest@.len() implies start.contains(#[trigger] rest@[j]) by {
                    assert(left@.contains(rest@[j]));
                }
                if right {
                    assert forall|j: int| 0 < j < group@.len() implies #[trigger] linked_back(*self, *events, group@, j) by {
                        if j < had.len() {
                            assert(linked_back(*self, *events, had, j));
                            let k = choose|k: int| 0 <= k < j && may_tested(*self, *events, #[trigger] had[k], had[j]);
                            assert(group@[k] == had[k] && group@[j] == had[j]);
                        } else {
                            assert(group@[j] == added[j - had.len()]);
                            assert(may_tested(*self, *events, group@[n as int], group@[j]));
                        }
                    }
                    let next = group@.take(n + 1);
                    lemma_far_part(*self, *events, had.take(n as int), left@, rest@);
                    assert forall|a: int, b: int| 0 <= a < next.len() && 0 <= b < rest@.len() implies !tested(
                        *self, *events, #[trigger] next[a], #[trigger] rest@[b]) by {
                        if a < n {
                            assert(had.take(n as int)[a] == next[a]);
                        } else {
                            assert(next[a] == one);
                        }
                    }
                }
            }
            left = rest;
            n += 1;
        }
        proof! { assert(group@.take(n as int) =~= group@); }
        (group, left)
    }

    /// The inputs that may be absent, in the order of `order`: those that are
    /// tested against each other, also by way of others, together.
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> are_groups(
                *self,
                *events,
                order@,
                r@.map_values(|g: Vec<usize>| g@),
            ),
    )]
    fn together(&self, events: &Events, order: &[usize]) -> Vec<Vec<usize>> {
        let mut left = self.part_of(order, true);
        let mut groups: Vec<Vec<usize>> = Vec::new();
        proof_decl! {
            let ghost all = left@.to_multiset();
            let ghost right = kept(*self, *events);
            let ghost done: Seq<Seq<usize>> = Seq::empty();
        }
        proof! {
            assert(flat(done).to_multiset().add(left@.to_multiset()) =~= all) by {
                assert(flat(done) =~= Seq::<usize>::empty());
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(flat(done).to_multiset().len() == 0);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                right == kept(*self, *events),
                done == groups@.map_values(|g: Vec<usize>| g@),
                right ==> flat(done).to_multiset().add(left@.to_multiset()) == all,
                right ==> forall|g: int| 0 <= g < done.len() ==> (#[trigger] done[g]).len() > 0
                    && connected(*self, *events, done[g]) && far(*self, *events, done[g], left@),
                right ==> forall|g: int, h: int| 0 <= g < h < done.len()
                    ==> far(*self, *events, #[trigger] done[g], #[trigger] done[h]),
            decreases left@.len(),
        ))]
        while !left.is_empty() {
            proof_decl! { let ghost start = left@; }
            let (group, rest) = self.group_of(events, left);
            left = rest;
            proof! {
                if right {
                    assert forall|g: int| 0 <= g < done.len() implies far(*self, *events, #[trigger] done[g], group@)
                        && far(*self, *events, done[g], left@) by {
                        lemma_far_part(*self, *events, done[g], start, group@);
                        lemma_far_part(*self, *events, done[g], start, left@);
                    }
                    assert(flat(done).to_multiset().add(group@.to_multiset()).add(left@.to_multiset())
                        =~= flat(done).to_multiset().add(group@.to_multiset().add(left@.to_multiset())));
                }
            }
            proof_decl! { let ghost before = done; }
            proof! {
                done = done.push(group@);
            }
            proof_decl! { let ghost made = group@; }
            groups.push(group);
            proof! {
                assert(done =~= groups@.map_values(|g: Vec<usize>| g@));
                assert(done.drop_last() =~= before);
                assert(flat(done) == flat(before) + made);
                vstd::seq_lib::lemma_multiset_commutative(flat(before), made);
            }
        }
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            if right {
                assert(left@.to_multiset().len() == 0);
                assert(flat(done).to_multiset() =~= all);
            }
        }
        groups
    }

    /// What of the events that may be absent has no translation: a variable that others can
    /// make without them, then of the groups of `together` one with an event joined only with
    /// one that may be absent, or one with too many copies.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            some_apart(*self) ==> r == Some(
                "a variable of absent events that others can make without them",
            ),
            kept(*self, *events) && !some_apart(*self) && is_full(*self) ==> r is None,
            kept(*self, *events) && !some_apart(*self) && !is_full(*self) ==> exists|
                groups: Seq<Seq<usize>>,
            | #[trigger]
                are_groups(*self, *events, order@, groups) && r == verdict(*self, *events, groups),
    )]
    pub(super) fn unjoined(&self, events: &Events, order: &[usize]) -> Option<&'static str> {
        let all = self.placeholders.all();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                all@ == self.placeholders.entries(),
                forall|n: int| 0 <= n < i ==> !(#[trigger] all@[n]).1.apart,
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            if all[i].1.apart {
                proof! { assert(self.placeholders.entries()[i as int].1.apart); }
                return Some("a variable of absent events that others can make without them");
            }
            i += 1;
        }
        proof! { assert(!some_apart(*self)); }
        if self.all_optional() {
            return None;
        }
        let groups = self.together(events, order);
        proof_decl! { let ghost views = groups@.map_values(|g: Vec<usize>| g@); }
        // Where the other is absent, no page says which events this one is. For an
        // entity or a variable the condition page asks for an event that has to
        // be there.
        let mut g = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                g <= groups@.len(),
                kept(*self, *events) ==> forall|h: int| 0 <= h < g ==> !#[trigger] unheard(
                    *self,
                    *events,
                    views[h],
                ),
            decreases groups@.len() - g,
        ))]
        while g < groups.len() {
            proof! {
                // A group of one has no other to be tested against.
                if groups@[g as int]@.len() <= 1 {
                    assert(!unheard(*self, *events, groups@[g as int]@));
                }
            }
            if groups[g].len() > 1 && self.unheard_in(events, groups[g].as_slice()) {
                proof! {
                    if kept(*self, *events) {
                        assert(views[g as int] == groups@[g as int]@);
                        assert(unheard(*self, *events, views[g as int]));
                    }
                }
                return Some("an absent event joined only with one that may be absent");
            }
            proof! { assert(views[g as int] == groups@[g as int]@); }
            g += 1;
        }
        let mut copies: usize = 1;
        let mut large = false;
        let mut g = 0;
        proof! { assert(views.take(0) =~= Seq::<Seq<usize>>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                g <= groups@.len(),
                large == exists|h: int| 0 <= h < g && (#[trigger] views[h]).len() > 3,
                kept(*self, *events) ==> forall|h: int| 0 <= h < views.len() ==> (
                #[trigger] views[h]).len() > 0,
                kept(*self, *events) ==> copies == capped(product(views.take(g as int))),
            decreases groups@.len() - g,
        ))]
        while g < groups.len() {
            let len = groups[g].len();
            proof! {
                assert(views[g as int] == groups@[g as int]@);
                assert(views.take(g + 1).drop_last() =~= views.take(g as int));
                assert(views.take(g + 1).last() == views[g as int]);
                if kept(*self, *events) {
                    lemma_capped_times(product(views.take(g as int)), len as int);
                }
            }
            if len > 1 {
                copies = match copies.checked_mul(len) {
                    Some(made) => made,
                    None => usize::MAX,
                };
            }
            large = large || len > TOGETHER;
            g += 1;
        }
        proof! { assert(views.take(g as int) =~= views); }
        let crowded = large || copies > COPIES;
        proof! {
            if kept(*self, *events) {
                assert(are_groups(*self, *events, order@, views));
            }
        }
        if crowded {
            Some("many absent events joined with each other")
        } else {
            None
        }
    }

    /// Whether an input of a group has no tie to one that has to be there, and is tested against
    /// another of the group.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> r == unheard(*self, *events, group@) || group@.len() <= 1,
            r ==> group@.len() > 0,
    )]
    fn unheard_in(&self, events: &Events, group: &[usize]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= group@.len(),
                kept(*self, *events) ==> forall|a: int, b: int|
                    0 <= a < i && 0 <= b < group@.len() && group@[b] != group@[a]
                        && !tied_of(*self, *events, group@[a]) ==> !asked_of(
                        *self,
                        *events,
                        #[trigger] group@[a],
                        #[trigger] group@[b],
                    ),
            decreases group@.len() - i,
        ))]
        while i < group.len() {
            let input = group[i];
            if !self.tied(events, input) {
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= group@.len(),
                        kept(*self, *events) ==> forall|b: int|
                            0 <= b < k && #[trigger] group@[b] != input ==> !asked_of(
                                *self,
                                *events,
                                input,
                                group@[b],
                            ),
                    decreases group@.len() - k,
                ))]
                while k < group.len() {
                    if group[k] != input && self.asked(events, input, group[k]) {
                        return true;
                    }
                    k += 1;
                }
            }
            i += 1;
        }
        false
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The joins of events that may be absent, of which some are tested against each other. Where
    /// there are several chains, each is made of the rows so far, and all their rows
    /// together are what the next has: see [`Self::keeps`].
    ///
    /// The first group is the inputs that are tied to none, in the order given, with one chain.
    /// Each later group of [`Self::together`] has one chain for each of its rotations
    /// ([`chains_said`]); together the groups have each input of `order` once.
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one loop with its proof")
    )]
    #[verus_spec(r =>
        ensures
            kept(*old(self), *events) && reads_kept(*events) && proved_in(*old(self))
                && all_covered(*events) ==> {
                &&& grows(*old(self), *final(self))
                &&& exists|tied: Seq<Seq<usize>>|
                    #![trigger chains_said(*old(self), *events, order@, tied, r@)]
                    {
                        &&& is_full(*old(self)) ==> tied.len() == 0
                        &&& !is_full(*old(self)) ==> are_groups(*old(self), *events, order@, tied)
                        &&& (alone_in(order@, tied) + flat(tied)).to_multiset() == order@.to_multiset()
                        &&& chains_said(*old(self), *events, order@, tied, r@)
                    }
            },
    )]
    pub(super) fn chains_around(&mut self, events: &Events, order: &[usize]) -> Vec<Vec<Chain>> {
        proof_decl! {
            let ghost was = *self;
            let ghost right = kept(*self, *events) && reads_kept(*events) && proved_in(*self)
                && all_covered(*events);
        }
        proof! { lemma_still(was); }
        let mut groups = if self.all_optional() {
            Vec::new()
        } else {
            self.together(events, order)
        };
        proof_decl! {
            let ghost tied = groups@.map_values(|g: Vec<usize>| g@);
        }
        let apart = joined_up(groups.as_slice());
        let first = without(order, apart.as_slice());
        proof! {
            if right {
                if is_full(was) {
                    assert(tied =~= Seq::<Seq<usize>>::empty());
                    assert(flat(tied) =~= Seq::<usize>::empty());
                    lemma_none_apart(order@, apart@);
                    assert(first@ == order@);
                    assert(order@ + Seq::<usize>::empty() =~= order@);
                } else {
                    assert(are_groups(was, *events, order@, tied));
                    lemma_parted_once(was, order@, apart@);
                }
                assert((alone_in(order@, tied) + flat(tied)).to_multiset() == order@.to_multiset());
            }
        }
        proof_decl! { let ghost all = seq![first@] + tied; }
        groups.insert(0, first);
        proof! {
            assert(groups@.map_values(|g: Vec<usize>| g@) =~= all);
        }
        let mut taken: Vec<usize> = Vec::new();
        let mut out: Vec<Vec<Chain>> = Vec::new();
        let mut n = 0;
        proof! { assert(all.take(0) =~= Seq::<Seq<usize>>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= groups@.len(),
                groups@.map_values(|g: Vec<usize>| g@) == all,
                right ==> grows(was, *self),
                taken@ == flat(all.take(n as int)),
                out@.len() == n,
                right ==> forall|g: int| 0 <= g < n ==> group_said(was, *events, all, g, (#[trigger] out@[g])@),
            decreases groups@.len() - n,
        ))]
        while n < groups.len() {
            let group = &groups[n];
            proof! { assert(all[n as int] == group@); }
            // The first of the groups has one order.
            let orders = if n == 0 { 1 } else { group.len() };
            let mut chains: Vec<Chain> = Vec::new();
            let mut start = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n < groups@.len(),
                    all[n as int] == group@,
                    orders == orders_of(all, n as int),
                    start <= orders,
                    right ==> grows(was, *self),
                    taken@ == flat(all.take(n as int)),
                    chains@.len() == start,
                    right ==> forall|c: int| 0 <= c < start
                        ==> chain_said(was, *events, all, n as int, c, (#[trigger] chains@[c])@),
                decreases orders - start,
            ))]
            while start < orders {
                let around = turned(group.as_slice(), start);
                let mut chain = Chain::new();
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n < groups@.len(),
                        all[n as int] == group@,
                        orders == orders_of(all, n as int),
                        start < orders,
                        around@ == rotated(group@, start as int),
                        i <= around@.len(),
                        right ==> grows(was, *self),
                        taken@ == flat(all.take(n as int)),
                        chain@.len() == i,
                        forall|k: int| 0 <= k < i ==> (#[trigger] chain@[k]).0 == around@[k],
                        right ==> forall|k: int| 0 <= k < i ==> join_said(was, *events, around@[k],
                            flat(all.take(n as int)) + around@.take(k + 1),
                            near_of(orders as int, around@, k), (#[trigger] chain@[k]).1@),
                    decreases around@.len() - i,
                ))]
                while i < around.len() {
                    let input = around[i];
                    let near = if orders == 1 {
                        Vec::new()
                    } else {
                        front(around.as_slice(), i)
                    };
                    let mut there = taken.clone();
                    let mut upto = front(around.as_slice(), i + 1);
                    there.append(&mut upto);
                    proof! {
                        assert(there@ =~= flat(all.take(n as int)) + around@.take(i + 1));
                        assert(near@ =~= near_of(orders as int, around@, i as int));
                    }
                    proof_decl! { let ghost before = *self; }
                    let mut wheres = self.wheres(events, input, there.as_slice());
                    proof_decl! { let ghost (mid, first_tests) = (*self, wheres@); }
                    let mut near_tests = self.wheres_near(events, input, near.as_slice());
                    proof_decl! { let ghost second_tests = near_tests@; }
                    wheres.append(&mut near_tests);
                    chain.push((input, wheres));
                    proof! {
                        if right {
                            assert(wheres_said(before, mid, *events, input, there@, first_tests));
                            lemma_grows_on(was, before, mid);
                            assert(near_said(mid, *events, input, near@, second_tests));
                            assert(chain@[i as int].1@ =~= first_tests + second_tests);
                            assert(join_said(was, *events, input, there@, near@, chain@[i as int].1@));
                        }
                    }
                    i += 1;
                }
                proof! {
                    assert(inputs_of(chain@) =~= around@);
                }
                chains.push(chain);
                start += 1;
            }
            proof_decl! { let ghost had = taken@; }
            let mut members = front(group.as_slice(), group.len());
            taken.append(&mut members);
            proof! {
                assert(group@.take(group@.len() as int) =~= group@);
                assert(all.take(n + 1).drop_last() =~= all.take(n as int));
                assert(all.take(n + 1).last() == group@);
                assert(taken@ =~= flat(all.take(n + 1)));
            }
            out.push(chains);
            n += 1;
        }
        proof! {
            if right {
                assert(out@.len() == all.len());
                assert(alone_in(order@, tied) == all[0]);
                assert(chains_said(was, *events, order@, tied, out@));
            }
        }
        out
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The conditions on several inputs that the join of `input` with those that
    /// are `there` can test: with the last that has to be there, or with each
    /// that may be absent ([`is_last_for`]).
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::too_many_lines,
            clippy::len_zero,
            reason = "one loop with its proof; `len` has the spec that `is_empty` lacks"
        )
    )]
    #[verus_spec(r =>
        ensures
            kept(*old(self), *events) && reads_kept(*events) && proved_in(*old(self))
                && all_covered(*events) ==> wheres_said(
                *old(self),
                *final(self),
                *events,
                input,
                there@,
                r@,
            ),
    )]
    fn wheres(&mut self, events: &Events, input: usize, there: &[usize]) -> Vec<Predicate> {
        let mut wheres = Vec::new();
        let mut c = 0;
        proof_decl! {
            let ghost was = *self;
            let ghost right = kept(*self, *events) && reads_kept(*events) && proved_in(*self)
                && all_covered(*events);
            let ghost last = |n: int| is_last_for(was.optional@, events.wheres@[n], input, there@);
        }
        proof! { lemma_still(was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= events.wheres@.len(),
                right ==> grows(was, *self),
                right ==> wheres@.len() == picks(c as int, last).len(),
                right ==> forall|j: int| 0 <= j < wheres@.len() ==> is_join_test(
                    was, *self, *events, picks(c as int, last)[j], input, there@, #[trigger] wheres@[j]),
            decreases events.wheres@.len() - c,
        ))]
        while c < events.wheres.len() {
            let conjunct = &events.wheres[c];
            proof_decl! {
                let ghost needs = conjunct.needs@;
                let ghost optional = self.optional@;
                let ghost had = *self;
            }
            proof! {
                lemma_still(had);
                if right {
                    assert(sets_kept(needs));
                    assert(btree_set_inv(&events.wheres@[c as int].reads));
                }
            }
            let open = conjunct.open(&self.optional);
            proof! {
                if right {
                    assert forall|k: int| 0 <= k < open@.len() implies btree_set_inv(#[trigger] open@[k]) by {
                        assert(open_need(needs, optional, *open@[k]));
                        let n = choose|n: int| 0 <= n < needs.len() && #[trigger] needs[n] == *open@[k];
                        assert(btree_set_inv(&needs[n]));
                    }
                    if open@.len() == 0 {
                        assert forall|k: int| 0 <= k < needs.len() implies !(#[trigger] needs[k])@.subset_of(optional) by {
                            if needs[k]@.subset_of(optional) {
                                assert(listed(open@, needs[k]));
                            }
                        }
                    } else {
                        assert(open_need(needs, optional, *open@[0]));
                    }
                }
            }
            let found = if open.len() == 0 {
                conjunct.reads.contains(&input) && all_among(&conjunct.reads, there)
            } else {
                one_has(open.as_slice(), input) && each_meets(open.as_slice(), there)
            };
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                if right {
                    if open@.len() > 0 {
                        assert(!(forall|k: int| 0 <= k < needs.len() ==> !(#[trigger] needs[k])@.subset_of(optional))) by {
                            let n = choose|n: int| 0 <= n < needs.len() && #[trigger] needs[n] == *open@[0]
                                && open@[0]@.subset_of(optional);
                            assert(needs[n]@.subset_of(optional));
                        }
                        assert(found == last(c as int)) by {
                            lemma_open_sets(needs, optional, open@, input, there@);
                        }
                    }
                }
            }
            proof_decl! { let ghost before = picks(c as int, last); }
            if found {
                let others = others_of(open.as_slice(), input, there);
                proof! {
                    if right {
                        lemma_cut_sets(needs, optional, open@, input, there@, others@);
                    }
                }
                let test = self.truth(conjunct.part, Ctx::Where { right: input }, 0);
                proof_decl! { let ghost mid = *self; let ghost base = test; }
                let joined = self.unless_absent(others.as_slice(), input, test);
                wheres.push(joined);
                proof! {
                    if right {
                        assert(covered_truth(*events.wheres@[c as int].part, 0));
                        assert(proved_in(had));
                        assert(grows(had, mid));
                        lemma_grows_on(was, had, mid);
                        assert(cut_sets(events.wheres@[c as int].needs@, was.optional@, input, there@, others@));
                        lemma_still(mid);
                        assert(is_join_test(was, mid, *events, c as int, input, there@, joined));
                        assert forall|j: int| 0 <= j < wheres@.len() implies is_join_test(
                            was, mid, *events, picks(c + 1, last)[j], input, there@, #[trigger] wheres@[j]) by {
                            if j < before.len() {
                                assert(picks(c + 1, last)[j] == before[j]);
                                lemma_join_test_grows(was, had, mid, *events, before[j], input, there@, wheres@[j]);
                            }
                        }
                    }
                }
            }
            c += 1;
        }
        wheres
    }

    /// The tests of `input` against those of its group that are joined before
    /// it: a variable that none has that must be there, and the time in which an
    /// entity holds ([`near_said`]).
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one loop with its proof")
    )]
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            well_kept(*old(self)) ==> near_said(*old(self), *events, input, near@, r@),
    )]
    fn wheres_near(&mut self, events: &Events, input: usize, near: &[usize]) -> Vec<Predicate> {
        let at = if input < self.inputs.len() {
            self.inputs[input].at
        } else {
            ByteSpan { start: 0, end: 0 }
        };
        let at = self.session.place(at);
        let mut wheres = Vec::new();
        let all = self.placeholders.all();
        let mut n = 0;
        proof_decl! {
            let ghost l = *self;
            let ghost open_here = |k: int| open_for(l, l.placeholders.entries()[k].1, input, near@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= all@.len(),
                *self == l,
                all@ == l.placeholders.entries(),
                well_kept(l) ==> wheres@.len() == picks(n as int, open_here).len(),
                well_kept(l) ==> forall|j: int| 0 <= j < wheres@.len() ==> is_same_join(
                    l, picks(n as int, open_here)[j], input, near@, #[trigger] wheres@[j]),
            decreases all@.len() - n,
        ))]
        while n < all.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                if well_kept(l) {
                    assert(kept_well(l.placeholders.entries()[n as int].1));
                }
            }
            let name = all[n].0.as_str();
            let found = &all[n].1;
            let by = found.by.get(&input);
            let have = have_of(found, near);
            proof_decl! { let ghost before = picks(n as int, open_here); }
            let open = match by {
                Some(by) => self.is_open(found) && !all_by(found, &have, *by),
                None => false,
            };
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                if well_kept(l) {
                    lemma_open_for(l, l.placeholders.entries()[n as int].1, input, near@, have@);
                    assert(open == open_here(n as int));
                }
            }
            if open {
                let column = super::variables::column_named(name);
                let left = self.join_side(column.as_str(), name, "left", at);
                let right = self.join_side(column.as_str(), name, "right", at);
                proof_decl! { let ghost (first, second, sharing) = (left, right, have); }
                let values = vec![right];
                proof! { assert(values@ =~= seq![second]); }
                let compared = Predicate::test(left, Op::Eq(None), values, Truth::False);
                proof_decl! { let ghost bare = compared; }
                let both = compared.both_missing(Truth::True);
                proof_decl! { let ghost put = both; }
                let same = both.at(at, &[]);
                proof_decl! { let ghost base = same; }
                let sets = [have];
                let joined = self.unless_absent(&sets, input, same);
                wheres.push(joined);
                proof! {
                    if well_kept(l) {
                        lemma_same_test(bare, put, base, first, second);
                        assert(sets@ =~= seq![sharing]);
                        assert(column@ == "$ph."@ + name@);
                        assert(is_same_join(l, n as int, input, near@, joined));
                        assert forall|j: int| 0 <= j < wheres@.len() implies is_same_join(
                            l, picks(n + 1, open_here)[j], input, near@, #[trigger] wheres@[j]) by {
                            if j < before.len() {
                                assert(picks(n + 1, open_here)[j] == before[j]);
                            }
                        }
                    }
                }
            }
            n += 1;
        }
        proof_decl! { let ghost shared = wheres@; }
        let mut i = 0;
        proof! {
            assert(near@.take(0) =~= Seq::<usize>::empty());
            assert(wheres@.skip(shared.len() as int) =~= Seq::<Predicate>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= near@.len(),
                *self == l,
                wheres@.len() >= shared.len(),
                wheres@.take(shared.len() as int) == shared,
                near_rest(l, *events, input, near@.take(i as int), wheres@.skip(shared.len() as int)),
            decreases near@.len() - i,
        ))]
        while i < near.len() {
            let other = near[i];
            proof_decl! { let ghost had = wheres@; let ghost mut tail: Seq<Predicate> = Seq::empty(); }
            let timed = self.timed_pair(input, other);
            if let Some((entity, event)) = timed {
                let holds = self.held(events, entity, event, input);
                let mut one: BTreeSet<usize> = BTreeSet::new();
                proof! {
                    broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                }
                one.insert(other);
                proof_decl! { let ghost (alone, base) = (one, holds); }
                let sets = [one];
                let joined = self.unless_absent(&sets, input, holds);
                wheres.push(joined);
                proof! {
                    assert(sets@ =~= seq![alone]);
                    assert(alone@ =~= Set::<usize>::empty().insert(other));
                    tail = tail.push(joined);
                    assert(held_said(l, *events, input, other, timed->0, joined));
                }
            }
            let two = self.may_be_one(input, other);
            if two {
                let differ = self.not_one(other, input);
                wheres.push(differ);
                proof! { tail = tail.push(differ); }
            }
            proof! {
                assert(wheres@ =~= had + tail);
                assert(wheres@.take(shared.len() as int) =~= had.take(shared.len() as int));
                let rest = wheres@.skip(shared.len() as int);
                let old_rest = had.skip(shared.len() as int);
                assert(rest =~= old_rest + tail);
                assert(rest.take(old_rest.len() as int) =~= old_rest);
                assert(rest.skip(old_rest.len() as int) =~= tail);
                assert(near@.take(i + 1).drop_last() =~= near@.take(i as int));
                assert(near@.take(i + 1).last() == other);
                assert(one_said(l, *events, input, other, timed, two, tail));
                lemma_near_rest(l, *events, input, near@.take(i + 1), rest, old_rest.len() as int, timed, two);
            }
            i += 1;
        }
        proof! {
            assert(near@.take(i as int) =~= near@);
            if well_kept(l) {
                let of = picks(l.placeholders.entries().len() as int, open_here);
                assert(of =~= picks(
                    l.placeholders.entries().len() as int,
                    |k: int| open_for(l, l.placeholders.entries()[k].1, input, near@),
                ));
                assert(shared.len() == of.len());
                assert forall|j: int| 0 <= j < of.len() implies is_same_join(
                    l, of[j], input, near@, #[trigger] wheres@[j]) by {
                    assert(wheres@.take(shared.len() as int)[j] == shared[j]);
                }
                assert(near_rest(l, *events, input, near@, wheres@.skip(of.len() as int)));
                assert(near_said(l, *events, input, near@, wheres@));
            }
        }
        wheres
    }

    /// One side of the test of a placeholder.
    #[verus_spec(r =>
        requires
            column@ == "$ph."@ + name@,
        ensures
            ph_side(*self, name@, side@, r),
    )]
    fn join_side(&self, column: &str, name: &str, side: &'static str, at: ByteSpan) -> Term {
        let field = Term::field(column, Some(side));
        proof_decl! { let ghost bare = field; }
        let key = field.at(at, &[]);
        proof_decl! { let ghost placed = key; }
        let r = self.search_key(key, self.typed_placeholder(name), at);
        proof! {
            if self.profile.says().language == "yaral"@ {
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, r, s, v)]
                    keeps_case(*self, w) && gives(
                        w,
                        means::Term::Field("$ph."@ + name@, Some(side@)),
                        s,
                        v,
                    ) implies worth(w, r, s, v) by {
                    assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies gives(w, x, s, v) by {
                        lemma_dressed_term(placed.formal(), bare.formal(), x);
                    }
                    assert(worth(w, placed, s, v));
                }
            }
        }
        r
    }

    /// `test`, or true where all of one of the sets are absent on the left of the
    /// join that adds `right`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::too_many_lines,
            clippy::len_zero,
            reason = "one loop with its proof; `len` has the spec that `is_empty` lacks"
        )
    )]
    #[verus_spec(r =>
        ensures
            is_unless(*self, sets@, right, test, r),
    )]
    fn unless_absent(&self, sets: &[BTreeSet<usize>], right: usize, test: Predicate) -> Predicate {
        if sets.len() == 0 {
            return test;
        }
        let at = if right < self.inputs.len() {
            self.inputs[right].at
        } else {
            ByteSpan { start: 0, end: 0 }
        };
        let at = self.session.place(at);
        let mut any: Vec<Predicate> = Vec::new();
        let ctx = Ctx::Where { right };
        proof_decl! {
            let ghost mut used: Seq<(usize, Term)> = Seq::empty();
            let ghost mut terms: Seq<Seq<(usize, Term)>> = Seq::empty();
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sets@.len(),
                ctx == (Ctx::Where { right }),
                any@.len() == i,
                terms.len() == i,
                there_terms(*self, ctx, used),
                sets_kept(sets@) ==> forall|k: int| 0 <= k < used.len()
                    ==> in_some(sets@, (#[trigger] used[k]).0),
                forall|n: int, k: int| 0 <= n < i && 0 <= k < terms[n].len()
                    ==> used.contains(#[trigger] terms[n][k]),
                sets_kept(sets@) ==> forall|n: int, one: usize| 0 <= n < i ==> (
                    #[trigger] sets@[n]@.contains(one) <==> exists|k: int| 0 <= k < terms[n].len()
                        && (#[trigger] terms[n][k]).0 == one),
                forall|n: int, w: World, s: Scope, v: spec_fn(usize) -> Value|
                    #![trigger all_worth(w, terms[n], s, v), any@[n]]
                    0 <= n < i && all_worth(w, terms[n], s, v) ==> true_when(w, any@[n], s,
                        forall|k: int| 0 <= k < terms[n].len() ==> !there_is(v(#[trigger] terms[n][k].0))),
            decreases sets@.len() - i,
        ))]
        while i < sets.len() {
            let mut absent: Vec<Predicate> = Vec::new();
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            let inputs = members(&sets[i]);
            proof_decl! { let ghost mut own: Seq<(usize, Term)> = Seq::empty(); }
            proof_decl! { let ghost before = used; }
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= inputs@.len(),
                    ctx == (Ctx::Where { right }),
                    absent@.len() == k,
                    own.len() == k,
                    used == before + own,
                    there_terms(*self, ctx, used),
                    forall|j: int| 0 <= j < k ==> (#[trigger] own[j]).0 == inputs@[j],
                    forall|j: int| 0 <= j < k ==> asks_absent(#[trigger] absent@[j], own[j].1),
                decreases inputs@.len() - k,
            ))]
            while k < inputs.len() {
                let one = inputs[k];
                let test = self.absent_of(one, ctx, at);
                proof_decl! {
                    let ghost term = choose|t: Term| #![trigger is_there_term(*self, one, ctx, t)]
                        is_there_term(*self, one, ctx, t) && asks_absent(test, t);
                }
                absent.push(test);
                proof! {
                    let had = used;
                    own = own.push((one, term));
                    used = used.push((one, term));
                    assert(used =~= before + own);
                    assert forall|j: int| 0 <= j < used.len() implies is_there_term(
                        *self, (#[trigger] used[j]).0, ctx, used[j].1) by {
                        if j < had.len() {
                            assert(used[j] == had[j]);
                        }
                    }
                }
                k += 1;
            }
            let all = Predicate::all(absent);
            let all_at = all.at(at, &[]);
            any.push(all_at);
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                let had = terms;
                terms = terms.push(own);
                if sets_kept(sets@) {
                    assert(btree_set_inv(&sets@[i as int]));
                    assert forall|j: int| 0 <= j < used.len() implies in_some(sets@, (#[trigger] used[j]).0) by {
                        if j < before.len() {
                            assert(used[j] == before[j]);
                        } else {
                            assert(used[j] == own[j - before.len()]);
                            assert(inputs@.contains(inputs@[j - before.len()]));
                            assert(sets@[i as int]@.contains(used[j].0));
                        }
                    }
                }
                assert forall|n: int, j: int| 0 <= n < i + 1 && 0 <= j < terms[n].len()
                    implies used.contains(#[trigger] terms[n][j]) by {
                    if n < i {
                        assert(terms[n] == had[n]);
                        assert(before.contains(had[n][j]));
                        let m = choose|m: int| 0 <= m < before.len() && before[m] == had[n][j];
                        assert(used[m] == before[m]);
                    } else {
                        assert(used[before.len() + j] == own[j]);
                    }
                }
                if sets_kept(sets@) {
                    assert(btree_set_inv(&sets@[i as int]));
                    assert forall|n: int, one: usize| 0 <= n < i + 1 implies (
                        #[trigger] sets@[n]@.contains(one) <==> exists|j: int| 0 <= j < terms[n].len()
                            && (#[trigger] terms[n][j]).0 == one) by {
                        if n < i {
                            assert(terms[n] == had[n]);
                        } else {
                            if sets@[n]@.contains(one) {
                                assert(inputs@.contains(one));
                                let j = choose|j: int| 0 <= j < inputs@.len() && inputs@[j] == one;
                                assert(terms[n][j].0 == one);
                            }
                            if exists|j: int| 0 <= j < terms[n].len() && (#[trigger] terms[n][j]).0 == one {
                                let j = choose|j: int| 0 <= j < terms[n].len() && (#[trigger] terms[n][j]).0 == one;
                                assert(inputs@[j] == one);
                                assert(inputs@.contains(one));
                            }
                        }
                    }
                }
                assert forall|n: int, w: World, s: Scope, v: spec_fn(usize) -> Value|
                    #![trigger all_worth(w, terms[n], s, v), any@[n]]
                    0 <= n < i + 1 && all_worth(w, terms[n], s, v) implies true_when(w, any@[n], s,
                        forall|j: int| 0 <= j < terms[n].len() ==> !there_is(v(#[trigger] terms[n][j].0))) by {
                    if n < i {
                        assert(terms[n] == had[n]);
                    } else {
                        let hold = Seq::new(own.len(), |j: int| !there_is(v(own[j].0)));
                        let parts = absent@;
                        assert forall|j: int| 0 <= j < parts.len() implies true_when(w, #[trigger] parts[j], s, hold[j]) by {
                            assert(worth(w, own[j].1, s, v(own[j].0)));
                            lemma_absent_tells(w, parts[j], own[j].1, s, v(own[j].0));
                        }
                        lemma_all_true(w, all, parts, s, hold);
                        assert((forall|j: int| 0 <= j < hold.len() ==> hold[j]) <==> (forall|j: int|
                            0 <= j < terms[n].len() ==> !there_is(v(#[trigger] terms[n][j].0)))) by {
                            if forall|j: int| 0 <= j < hold.len() ==> hold[j] {
                                assert forall|j: int| 0 <= j < terms[n].len() implies !there_is(
                                    v(#[trigger] terms[n][j].0)) by {
                                    assert(hold[j]);
                                }
                            }
                            if forall|j: int| 0 <= j < terms[n].len() ==> !there_is(v(#[trigger] terms[n][j].0)) {
                                assert forall|j: int| 0 <= j < hold.len() implies hold[j] by {
                                    assert(!there_is(v(terms[n][j].0)));
                                }
                            }
                        }
                        assert forall|p: means::Predicate| #[trigger] says(all_at.formal(), p)
                            implies says(all.formal(), p) by {
                            lemma_dressed(all_at.formal(), all.formal(), p);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost absences = any@; let ghost given = test; }
        any.push(test);
        let some = Predicate::some_of(any);
        let r = some.at(at, &[]);
        proof! {
            if sets_kept(sets@) {
                assert forall|w: World, s: Scope, v: spec_fn(usize) -> Value, b: bool|
                    #![trigger all_worth(w, used, s, v), true_when(w, given, s, b)]
                    all_worth(w, used, s, v) && true_when(w, given, s, b) implies true_when(
                        w, r, s, b || some_absent(sets@, v)) by {
                    let parts = absences.push(given);
                    let hold = Seq::new(sets@.len(), |n: int| forall|k: int| 0 <= k < terms[n].len()
                        ==> !there_is(v(#[trigger] terms[n][k].0))).push(b);
                    assert forall|n: int| 0 <= n < parts.len() implies true_when(w, #[trigger] parts[n], s, hold[n]) by {
                        if n < sets@.len() {
                            assert(all_worth(w, terms[n], s, v)) by {
                                assert forall|k: int| 0 <= k < terms[n].len() implies worth(
                                    w, (#[trigger] terms[n][k]).1, s, v(terms[n][k].0)) by {
                                    assert(used.contains(terms[n][k]));
                                    let m = choose|m: int| 0 <= m < used.len() && used[m] == terms[n][k];
                                    assert(worth(w, used[m].1, s, v(used[m].0)));
                                }
                            }
                            assert(parts[n] == absences[n]);
                        }
                    }
                    lemma_any_true(w, some, parts, s, hold);
                    assert forall|n: int| 0 <= n < sets@.len() implies #[trigger] hold[n]
                        == wholly_absent(sets@[n]@, v) by {
                        if hold[n] {
                            assert forall|one: usize| #[trigger] sets@[n]@.contains(one) implies !there_is(v(one)) by {
                                let k = choose|k: int| 0 <= k < terms[n].len() && (#[trigger] terms[n][k]).0 == one;
                                assert(!there_is(v(terms[n][k].0)));
                            }
                        }
                        if wholly_absent(sets@[n]@, v) {
                            assert forall|k: int| 0 <= k < terms[n].len() implies !there_is(
                                v(#[trigger] terms[n][k].0)) by {
                                let one = terms[n][k].0;
                                assert(sets@[n]@.contains(one));
                            }
                        }
                    }
                    assert((exists|n: int| 0 <= n < hold.len() && #[trigger] hold[n]) <==> b || some_absent(sets@, v)) by {
                        if b {
                            assert(hold[sets@.len() as int]);
                        }
                        if some_absent(sets@, v) {
                            let n = choose|n: int| 0 <= n < sets@.len() && #[trigger] wholly_absent(sets@[n]@, v);
                            assert(hold[n]);
                        }
                        if exists|n: int| 0 <= n < hold.len() && #[trigger] hold[n] {
                            let n = choose|n: int| 0 <= n < hold.len() && #[trigger] hold[n];
                            if n < sets@.len() {
                                assert(wholly_absent(sets@[n]@, v));
                            }
                        }
                    }
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p)
                        implies says(some.formal(), p) by {
                        lemma_dressed(r.formal(), some.formal(), p);
                    }
                }
                assert(there_terms(*self, Ctx::Where { right }, used));
            }
        }
        r
    }

    /// That an input has an event in the row.
    #[verus_spec(r =>
        ensures
            exists|t: Term|
                #![trigger is_there_term(*self, input, ctx, t)]
                is_there_term(*self, input, ctx, t) && asks_present(r, t),
    )]
    fn present_of(&self, input: usize, ctx: Ctx, at: ByteSpan) -> Predicate {
        let term = self.there(input, ctx);
        proof_decl! { let ghost kept = term; }
        let asked = Predicate::present(term);
        let r = asked.at(at, &[]);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(asked.formal(), p) by {
                lemma_dressed(r.formal(), asked.formal(), p);
            }
            assert(is_there_term(*self, input, ctx, kept));
        }
        r
    }

    /// That it has none.
    #[verus_spec(r =>
        ensures
            exists|t: Term|
                #![trigger is_there_term(*self, input, ctx, t)]
                is_there_term(*self, input, ctx, t) && asks_absent(r, t),
    )]
    fn absent_of(&self, input: usize, ctx: Ctx, at: ByteSpan) -> Predicate {
        let term = self.there(input, ctx);
        proof_decl! { let ghost kept = term; }
        let asked = Predicate::present(term);
        proof_decl! { let ghost bare = asked; }
        let not = Predicate::not(asked);
        let r = not.at(at, &[]);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(not.formal(), p) by {
                lemma_dressed(r.formal(), not.formal(), p);
            }
            assert(is_there_term(*self, input, ctx, kept));
        }
        r
    }

    /// The rows that a chain keeps, of several that go around one circle: those
    /// where the events that are there start with the first of the chain. The
    /// first chain also has the rows with none and with all of them
    /// ([`rotation_keeps`]; [`lemma_one_rotation`]).
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one loop with its proof")
    )]
    #[verus_spec(r =>
        ensures
            exists|used: Seq<(usize, Term)>|
                #![trigger there_terms(*self, Ctx::Above, used)]
                {
                    &&& there_terms(*self, Ctx::Above, used)
                    &&& forall|k: int| 0 <= k < used.len()
                        ==> inputs_of(chain@).contains((#[trigger] used[k]).0)
                    &&& forall|w: World, s: Scope, v: spec_fn(usize) -> Value|
                        #![trigger all_worth(w, used, s, v)]
                        all_worth(w, used, s, v) ==> true_when(
                            w,
                            r,
                            s,
                            rotation_keeps(n as int, inputs_of(chain@), |x: usize| there_is(v(x))),
                        )
                },
    )]
    pub(super) fn keeps(&self, n: usize, chain: &Chain, at: ByteSpan) -> Predicate {
        let mut inputs: Vec<usize> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= chain@.len(),
                inputs@ == inputs_of(chain@).take(i as int),
            decreases chain@.len() - i,
        ))]
        while i < chain.len() {
            inputs.push(chain[i].0);
            proof! { assert(inputs@ =~= inputs_of(chain@).take(i + 1)); }
            i += 1;
        }
        proof! { assert(inputs@ =~= inputs_of(chain@)); }
        let mut keeps: Vec<Predicate> = Vec::new();
        proof_decl! {
            let ghost mut used: Seq<(usize, Term)> = Seq::empty();
            let ghost mut parts: Seq<(Term, Term)> = Seq::empty();
        }
        if n == 0 {
            let mut j = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == 0,
                    1 <= j,
                    j <= inputs@.len() || j == 1,
                    keeps@.len() == j - 1,
                    parts.len() == j - 1,
                    there_terms(*self, Ctx::Above, used),
                    forall|k: int| 0 <= k < used.len() ==> inputs@.contains((#[trigger] used[k]).0),
                    forall|m: int| 0 <= m < parts.len() ==> used.contains((inputs@[m + 1], (#[trigger] parts[m]).0))
                        && used.contains((inputs@[m], parts[m].1)),
                    forall|m: int, w: World, s: Scope, v: spec_fn(usize) -> Value|
                        #![trigger worth(w, parts[m].0, s, v(inputs@[m + 1])), keeps@[m]]
                        0 <= m < parts.len() && worth(w, parts[m].0, s, v(inputs@[m + 1]))
                            && worth(w, parts[m].1, s, v(inputs@[m])) ==> true_when(w, keeps@[m], s,
                            there_is(v(inputs@[m + 1])) ==> there_is(v(inputs@[m]))),
                decreases inputs@.len() - j,
            ))]
            while j < inputs.len() {
                let before = inputs[j - 1];
                let one = inputs[j];
                let no = self.absent_of(one, Ctx::Above, at);
                let yes = self.present_of(before, Ctx::Above, at);
                proof_decl! {
                    let ghost no_term = choose|t: Term| #![trigger is_there_term(*self, one, Ctx::Above, t)]
                        is_there_term(*self, one, Ctx::Above, t) && asks_absent(no, t);
                    let ghost yes_term = choose|t: Term| #![trigger is_there_term(*self, before, Ctx::Above, t)]
                        is_there_term(*self, before, Ctx::Above, t) && asks_present(yes, t);
                }
                proof_decl! { let ghost (first, second) = (no, yes); }
                let either = Predicate::some_of(vec![no, yes]);
                let test = either.at(at, &[]);
                keeps.push(test);
                proof! {
                    let had = used;
                    let old_parts = parts;
                    used = used.push((one, no_term)).push((before, yes_term));
                    parts = parts.push((no_term, yes_term));
                    assert(inputs@.contains(one) && inputs@.contains(before));
                    assert forall|k: int| 0 <= k < used.len() implies is_there_term(
                        *self, (#[trigger] used[k]).0, Ctx::Above, used[k].1) && inputs@.contains(used[k].0) by {
                        if k < had.len() {
                            assert(used[k] == had[k]);
                        }
                    }
                    assert(used[had.len() as int] == (one, no_term));
                    assert(used[had.len() + 1int] == (before, yes_term));
                    assert forall|m: int| 0 <= m < parts.len() implies used.contains((inputs@[m + 1], (#[trigger] parts[m]).0))
                        && used.contains((inputs@[m], parts[m].1)) by {
                        if m < old_parts.len() {
                            assert(parts[m] == old_parts[m]);
                            let a = choose|a: int| 0 <= a < had.len() && had[a] == (inputs@[m + 1], old_parts[m].0);
                            let b = choose|b: int| 0 <= b < had.len() && had[b] == (inputs@[m], old_parts[m].1);
                            assert(used[a] == had[a] && used[b] == had[b]);
                        }
                    }
                    assert forall|m: int, w: World, s: Scope, v: spec_fn(usize) -> Value|
                        #![trigger worth(w, parts[m].0, s, v(inputs@[m + 1])), keeps@[m]]
                        0 <= m < parts.len() && worth(w, parts[m].0, s, v(inputs@[m + 1]))
                            && worth(w, parts[m].1, s, v(inputs@[m])) implies true_when(w, keeps@[m], s,
                            there_is(v(inputs@[m + 1])) ==> there_is(v(inputs@[m]))) by {
                        if m < old_parts.len() {
                            assert(parts[m] == old_parts[m]);
                        } else {
                            let both = seq![first, second];
                            let hold = seq![!there_is(v(one)), there_is(v(before))];
                            lemma_absent_tells(w, first, no_term, s, v(one));
                            lemma_there_tells(w, second, yes_term, s, v(before));
                            assert forall|k: int| 0 <= k < both.len() implies true_when(w, #[trigger] both[k], s, hold[k]) by {}
                            lemma_any_true(w, either, both, s, hold);
                            assert((exists|k: int| 0 <= k < hold.len() && hold[k]) <==> (there_is(v(one)) ==> there_is(v(before)))) by {
                                if !there_is(v(one)) {
                                    assert(hold[0]);
                                }
                                if there_is(v(before)) {
                                    assert(hold[1]);
                                }
                            }
                            assert forall|p: means::Predicate| #[trigger] says(test.formal(), p)
                                implies says(either.formal(), p) by {
                                lemma_dressed(test.formal(), either.formal(), p);
                            }
                        }
                    }
                }
                j += 1;
            }
            proof! {
                assert(parts.len() + 1 == inputs@.len() || (inputs@.len() == 0 && parts.len() == 0));
            }
        } else if inputs.len() >= 2 {
            let first = inputs[0];
            let last = inputs[inputs.len() - 1];
            let yes = self.present_of(first, Ctx::Above, at);
            let no = self.absent_of(last, Ctx::Above, at);
            proof_decl! {
                let ghost yes_term = choose|t: Term| #![trigger is_there_term(*self, first, Ctx::Above, t)]
                    is_there_term(*self, first, Ctx::Above, t) && asks_present(yes, t);
                let ghost no_term = choose|t: Term| #![trigger is_there_term(*self, last, Ctx::Above, t)]
                    is_there_term(*self, last, Ctx::Above, t) && asks_absent(no, t);
            }
            keeps.push(yes);
            keeps.push(no);
            proof! {
                used = seq![(inputs@[0], yes_term), (inputs@[inputs@.len() - 1], no_term)];
                assert(inputs@.contains(inputs@[0]) && inputs@.contains(inputs@[inputs@.len() - 1]));
            }
        }
        proof_decl! { let ghost made = keeps@; }
        proof! {
            assert(n == 0 ==> parts.len() + 1 == inputs@.len() || (inputs@.len() == 0 && parts.len()
                == 0));
            assert(n == 0 ==> made.len() == parts.len());
        }
        let all = Predicate::all(keeps);
        let r = all.at(at, &[]);
        proof! {
            assert forall|w: World, s: Scope, v: spec_fn(usize) -> Value|
                #![trigger all_worth(w, used, s, v)]
                all_worth(w, used, s, v) implies true_when(
                    w, r, s, rotation_keeps(n as int, inputs@, |x: usize| there_is(v(x)))) by {
                let p = |x: usize| there_is(v(x));
                let want = rotation_keeps(n as int, inputs@, p);
                let len = inputs@.len();
                if n == 0 {
                    let hold = Seq::new(parts.len(), |m: int| there_is(v(inputs@[m + 1])) ==> there_is(v(inputs@[m])));
                    assert forall|m: int| 0 <= m < made.len() implies true_when(w, #[trigger] made[m], s, hold[m]) by {
                        let a = choose|a: int| 0 <= a < used.len() && used[a] == (inputs@[m + 1], parts[m].0);
                        let b = choose|b: int| 0 <= b < used.len() && used[b] == (inputs@[m], parts[m].1);
                        assert(worth(w, used[a].1, s, v(used[a].0)));
                        assert(worth(w, used[b].1, s, v(used[b].0)));
                    }
                    lemma_all_true(w, all, made, s, hold);
                    assert(parts.len() + 1 == len || (len == 0 && parts.len() == 0));
                    assert((forall|m: int| 0 <= m < hold.len() ==> hold[m]) <==> want) by {
                        if want {
                            assert forall|m: int| 0 <= m < hold.len() implies hold[m] by {
                                assert(follows(inputs@, p, m + 1));
                            }
                        }
                        if forall|m: int| 0 <= m < hold.len() ==> hold[m] {
                            assert forall|j: int| 0 < j < inputs@.len() implies #[trigger] follows(inputs@, p, j) by {
                                assert(hold[j - 1]);
                            }
                        }
                    }
                } else if len >= 2 {
                    let hold = seq![p(inputs@[0]), !p(inputs@[len - 1])];
                    assert(worth(w, used[0].1, s, v(used[0].0)));
                    assert(worth(w, used[1].1, s, v(used[1].0)));
                    lemma_there_tells(w, made[0], used[0].1, s, v(used[0].0));
                    lemma_absent_tells(w, made[1], used[1].1, s, v(used[1].0));
                    assert forall|k: int| 0 <= k < made.len() implies true_when(w, #[trigger] made[k], s, hold[k]) by {}
                    lemma_all_true(w, all, made, s, hold);
                    assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) <==> want) by {
                        if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
                            assert(hold[0] && hold[1]);
                        }
                    }
                } else {
                    lemma_all_true(w, all, made, s, Seq::empty());
                }
                assert(p =~= (|x: usize| there_is(v(x))));
                assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies says(all.formal(), q) by {
                    lemma_dressed(r.formal(), all.formal(), q);
                }
            }
            assert(there_terms(*self, Ctx::Above, used));
        }
        r
    }
}
