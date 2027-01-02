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
//! Proved here: which of them are tested against each other, how they are grouped, and what has no
//! translation. Not proved: the joins of such groups (`chains_around`, `wheres`, `wheres_near`,
//! `unless_absent`, `keeps`). Those that are not tested against each other are joined by
//! `yaral::apart`, which is proved. What is known of the others by hand and by cases is in the
//! row of `yaral::absent_all` of `docs/internal/proofs.md`.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use super::apart::parted;
#[cfg(verus_keep_ghost)]
use super::joins::is_full;
#[cfg(verus_keep_ghost)]
use super::joins::{all_lack, entity_at, events_at, may_time};
#[cfg(verus_keep_ghost)]
use super::joins::{kept_well, well_kept};
use super::query::{Conjunct, Events};
use super::{Ctx, Lowering, Placeholder};
use crate::form::{Op, Predicate, Term};
use crate::words::Truth;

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
        out
    }
}

verus! {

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
fn within(a: &BTreeSet<usize>, b: &BTreeSet<usize>) -> bool {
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
    forall|k: int| #![trigger sets[k]] 0 <= k < sets.len() ==> btree_set_inv(&sets[k])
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
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    pub(super) fn chains_around(&mut self, events: &Events, order: &[usize]) -> Vec<Vec<Chain>> {
        let mut groups = if self.all_optional() {
            Vec::new()
        } else {
            self.together(events, order)
        };
        let apart: BTreeSet<usize> = groups.iter().flatten().copied().collect();
        let first = order.iter().filter(|input| !apart.contains(input));
        groups.insert(0, first.copied().collect());
        let mut taken: Vec<usize> = Vec::new();
        let mut out = Vec::new();
        for (n, group) in groups.into_iter().enumerate() {
            // The first of the groups has one order.
            let orders = if n == 0 { 1 } else { group.len() };
            let mut chains = Vec::new();
            for start in 0..orders {
                let mut around = group.clone();
                around.rotate_left(start);
                let mut chain = Chain::new();
                for (n, input) in around.iter().enumerate() {
                    let near = around.get(..n).unwrap_or_default();
                    let near = if orders == 1 { &[] } else { near };
                    let mut there = taken.clone();
                    there.extend(around.get(..=n).unwrap_or_default());
                    let mut wheres = self.wheres(events, *input, &there);
                    wheres.extend(self.wheres_near(events, *input, near));
                    chain.push((*input, wheres));
                }
                chains.push(chain);
            }
            taken.extend(group);
            out.push(chains);
        }
        out
    }
}

impl Lowering<'_, '_> {
    /// The conditions on several inputs that the join of `input` with those that
    /// are `there` can test: with the last that has to be there, or with each
    /// that may be absent.
    // unproved(pending #5246): iterator adapters that collect `BTreeSet`s
    fn wheres(&mut self, events: &Events, input: usize, there: &[usize]) -> Vec<Predicate> {
        let mut wheres = Vec::new();
        for conjunct in &events.wheres {
            let is_there = |one: &usize| there.contains(one);
            let open = conjunct.open(&self.optional);
            let last = if open.is_empty() {
                conjunct.reads.contains(&input) && conjunct.reads.iter().all(is_there)
            } else {
                open.iter().any(|set| set.contains(&input))
                    && open.iter().all(|set| set.iter().any(is_there))
            };
            if !last {
                continue;
            }
            let others: Vec<BTreeSet<usize>> = open
                .into_iter()
                .filter(|set| !set.contains(&input))
                .map(|set| set.iter().filter(|one| is_there(one)).copied().collect())
                .collect();
            let test = self.truth(conjunct.part, Ctx::Where { right: input }, 0);
            wheres.push(self.unless_absent(&others, input, test));
        }
        wheres
    }

    /// The tests of `input` against those of its group that are joined before
    /// it: a variable that none has that must be there, and the time in which an
    /// entity holds.
    // unproved(pending #5246): it walks `Named` and `BTreeMap` in place
    fn wheres_near(&mut self, events: &Events, input: usize, near: &[usize]) -> Vec<Predicate> {
        let at = self.inputs.get(input).map_or(ByteSpan::new(0, 0), |i| i.at);
        let at = self.session.place(at);
        let mut wheres = Vec::new();
        for (name, found) in self.placeholders.iter() {
            let by = found.by.get(&input);
            let have: BTreeSet<usize> = near
                .iter()
                .filter(|one| found.by.contains_key(one))
                .copied()
                .collect();
            if by.is_none()
                || !self.is_open(found)
                || have.iter().all(|one| found.by.get(one) == by)
            {
                continue;
            }
            let [left, right] = ["left", "right"].map(|side| {
                let key = Term::field(&format!("$ph.{name}"), Some(side)).at(at, &[]);
                self.search_key(key, self.typed_placeholder(name), at)
            });
            let same = Predicate::test(left, Op::Eq(None), vec![right], Truth::False)
                .both_missing(Truth::True)
                .at(at, &[]);
            wheres.push(self.unless_absent(&[have], input, same));
        }
        for other in near {
            if let Some((entity, event)) = self.timed_pair(input, *other) {
                let holds = self.held(events, entity, event, input);
                wheres.push(self.unless_absent(&[BTreeSet::from([*other])], input, holds));
            }
            if self.may_be_one(input, *other) {
                wheres.push(self.not_one(*other, input));
            }
        }
        wheres
    }

    /// `test`, or true where all of one of the sets are absent on the left of the
    /// join that adds `right`.
    // unproved(pending #5246): what a row of the join says where a set is absent is not written
    fn unless_absent(&self, sets: &[BTreeSet<usize>], right: usize, test: Predicate) -> Predicate {
        if sets.is_empty() {
            return test;
        }
        let at = self.inputs.get(right).map_or(ByteSpan::new(0, 0), |i| i.at);
        let at = self.session.place(at);
        let mut any: Vec<Predicate> = Vec::new();
        for set in sets {
            let absent = set.iter().map(|one| {
                Predicate::not(Predicate::present(self.there(*one, Ctx::Where { right })))
                    .at(at, &[])
            });
            any.push(Predicate::all(absent.collect()).at(at, &[]));
        }
        any.push(test);
        Predicate::some_of(any).at(at, &[])
    }

    /// The rows that a chain keeps, of several that go around one circle: those
    /// where the events that are there start with the first of the chain. The
    /// first chain also has the rows with none and with all of them.
    // unproved(pending #5246): what the rows of all chains together keep is not written
    pub(super) fn keeps(&self, n: usize, chain: &Chain, at: ByteSpan) -> Predicate {
        let there = |input: usize| Predicate::present(self.there(input, Ctx::Above)).at(at, &[]);
        let absent = |input: usize| {
            Predicate::not(Predicate::present(self.there(input, Ctx::Above))).at(at, &[])
        };
        let inputs: Vec<usize> = chain.iter().map(|(input, _)| *input).collect();
        let keeps: Vec<Predicate> = match (n, inputs.as_slice()) {
            (0, _) => inputs
                .windows(2)
                .filter_map(|two| match two {
                    [before, one] => {
                        Some(Predicate::some_of(vec![absent(*one), there(*before)]).at(at, &[]))
                    }
                    _ => None,
                })
                .collect(),
            (_, [first, .., last]) => vec![there(*first), absent(*last)],
            _ => Vec::new(),
        };
        Predicate::all(keeps).at(at, &[])
    }
}
