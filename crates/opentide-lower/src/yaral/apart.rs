//! The joins of events that may be absent and are not tested against each other.
//!
//! What is proved ([`Lowering::chains_apart`]): where no two events that may be absent are tested
//! against each other ([`none_linked`]), and no condition is on several events but keys, the
//! joins are one chain of the events that have to be there, in their order, and behind it a join
//! for each that may be absent, in theirs ([`are_chains`]). `Lowering::joined` makes of those the
//! left joins that `yaral::absent_all` is of (`joins::joined_apart_as`).
//!
//! Two that are tested against each other are joined in several orders, of which `yaral::absent`
//! has the code and nothing is proved.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

use super::Lowering;
use super::absent::Chain;
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_still;
#[cfg(verus_keep_ghost)]
use super::fits::grows;
#[cfg(verus_keep_ghost)]
use super::having::keeps_matched;
#[cfg(verus_keep_ghost)]
use super::joins::{
    Apart, all_need, entity_with, events_sized, inputs_of, is_full, is_lone, is_order,
    joined_apart_as, none_alone, pivot_of, stand_apart, taken_at,
};
#[cfg(verus_keep_ghost)]
use super::plans::{ends_there, only_filters, zeros_put};
use super::query::Events;
#[cfg(verus_keep_ghost)]
use super::query::Window;
#[cfg(verus_keep_ghost)]
use super::whole::{Whole, says_values};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Query;

verus! {

/// Whether no entity that may be absent stands beside an event with a time that may be too.
pub(super) open spec fn none_linked(l: Lowering) -> bool {
    forall|a: usize, b: usize| #[trigger]
        l.optional@.contains(a) && #[trigger] l.optional@.contains(b) ==> !entity_with(l, a, b)
}

/// The inputs of some that have to be there, or those that may be absent.
pub(super) open spec fn parted(l: Lowering, order: Seq<usize>, absent: bool) -> Seq<usize> {
    order.filter(|i: usize| l.optional@.contains(i) == absent)
}

/// Whether some joins are one chain of inputs and behind it one join for each of others, all
/// without a condition of their own.
pub(super) open spec fn are_chains(
    of: Seq<Vec<Chain>>,
    there: Seq<usize>,
    absent: Seq<usize>,
) -> bool {
    &&& of.len() == absent.len() + 1
    &&& of[0]@.len() == 1
    &&& is_bare(of[0]@[0]@, there)
    &&& forall|g: int|
        1 <= g < of.len() ==> (#[trigger] of[g])@.len() == 1 && is_bare(
            of[g]@[0]@,
            seq![absent[g - 1]],
        )
}

/// Whether a chain has these inputs, with no condition.
pub(super) open spec fn is_bare(
    chain: Seq<(usize, Vec<crate::form::Predicate>)>,
    inputs: Seq<usize>,
) -> bool {
    chain.len() == inputs.len() && forall|k: int|
        0 <= k < chain.len() ==> (#[trigger] chain[k]).0 == inputs[k] && chain[k].1@.len() == 0
}

/// Such joins are those that `Lowering::joined` asks for.
pub(super) proof fn lemma_stand_apart(l: Lowering, order: Seq<usize>, of: Seq<Vec<Chain>>)
    requires
        are_chains(of, parted(l, order, false), parted(l, order, true)),
        forall|k: int| 0 <= k < order.len() ==> order[k] < l.inputs@.len(),
        exists|i: usize| #[trigger] order.contains(i) && l.optional@.contains(i),
        exists|i: usize| #[trigger] order.contains(i) && !l.optional@.contains(i),
    ensures
        stand_apart(l, of),
{
    let (there, absent) = (parted(l, order, false), parted(l, order, true));
    let (f, g) = (
        |i: usize| l.optional@.contains(i) == false,
        |i: usize| l.optional@.contains(i) == true,
    );
    let a = choose|i: usize| #[trigger] order.contains(i) && l.optional@.contains(i);
    let b = choose|i: usize| #[trigger] order.contains(i) && !l.optional@.contains(i);
    opentide_semantics::algebra::seqs::lemma_filter_has(order, g, a);
    opentide_semantics::algebra::seqs::lemma_filter_has(order, f, b);
    assert(absent.contains(a) && there.contains(b));
    let chain = of[0]@[0]@;
    assert forall|i: int| 0 <= i < chain.len() implies (#[trigger] chain[i]).0 < l.inputs@.len()
        && !l.optional@.contains(chain[i].0) by {
        assert(there.contains(there[i]));
        opentide_semantics::algebra::seqs::lemma_filter_has(order, f, there[i]);
        let k = choose|k: int| 0 <= k < order.len() && order[k] == there[i];
        assert(order[k] < l.inputs@.len());
    }
    assert forall|n: int| 1 <= n < of.len() implies is_lone(l, #[trigger] of[n]) by {
        let one = absent[n - 1];
        assert(absent.contains(one));
        opentide_semantics::algebra::seqs::lemma_filter_has(order, g, one);
        let k = choose|k: int| 0 <= k < order.len() && order[k] == one;
        assert(order[k] < l.inputs@.len());
        assert(of[n]@[0]@[0].0 == one);
    }
}

/// Whether the joins of a query are plain but for events that may be absent: a rule of several
/// inputs, one of which has to be there and one may be absent, of which no two that may be are
/// tested against each other, with no condition on several of them but keys, no window before or
/// after an event, and nothing behind its `condition`.
pub(super) open spec fn joins_apart(
    l: Lowering,
    events: Events,
    query: Query,
    window: Option<Window>,
) -> bool {
    &&& !l.search
    &&& ends_there(query)
    &&& none_alone(l)
    &&& none_linked(l)
    &&& !is_full(l)
    &&& l.inputs@.len() > 1
    &&& exists|i: usize| #[trigger] l.optional@.contains(i) && i < l.inputs@.len()
    &&& exists|i: usize| !(#[trigger] l.optional@.contains(i)) && i < l.inputs@.len()
    &&& events_sized(l, events)
    &&& events.wheres@.len() == 0
    &&& window matches Some(w) ==> pivot_of(w.kind) is None
}

/// What the joined rows of such a query are made of.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct UpApart<'p> {
    /// The lines of `events`, with the filters of the zero values.
    pub last: Events<'p>,
    /// The inputs in the order of the joins, the joins, and what was made of them.
    pub order: Seq<usize>,
    pub joins: Seq<Vec<Chain>>,
    pub apart: Apart,
    pub j: formal::Json,
    /// The rows that have an event for each thing of `match`.
    pub having: formal::Json,
}

/// Whether the rows below the `group` or the columns of a query are the left joins of the inputs
/// that may be absent over the joins of the others, by the lines of `events` and the filters of
/// the zero values; of a query that groups, those that have an event for each thing of `match`.
pub(super) open spec fn is_up_apart(
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: Events,
    query: Query,
    window: Option<Window>,
    grouped: bool,
) -> bool {
    &&& only_filters(events, up.last)
    &&& zeros_put(l, query, events, up.last)
    &&& of.l == (Lowering { counts: of.l.counts, ..l })
    &&& of.tail.len() == 0
    &&& is_order(up.order, l.inputs@.len() as int)
    &&& are_chains(up.joins, parted(l, up.order, false), parted(l, up.order, true))
    &&& stand_apart(l, up.joins)
    &&& joined_apart_as(l, up.last, window, up.joins, up.j, up.apart)
    &&& if grouped {
        keeps_matched(up.having, up.j, of.l, query) && (of.from == up.having || says_values(
            of.l,
            query,
        ))
    } else {
        of.from == up.j
    }
}

/// Whether that is so of a query whose joins are so.
pub(super) open spec fn stands_up(
    of: Whole,
    l: Lowering,
    events: Events,
    query: Query,
    window: Option<Window>,
    grouped: bool,
) -> bool {
    joins_apart(l, events, query, window) ==> exists|up: UpApart| #[trigger]
        is_up_apart(of, up, l, events, query, window, grouped)
}

/// The joins that such a query has are those that `Lowering::joined` asks for.
pub(super) proof fn lemma_up_stands(
    l: Lowering,
    events: Events,
    query: Query,
    window: Option<Window>,
    order: Seq<usize>,
    of: Seq<Vec<Chain>>,
)
    requires
        joins_apart(l, events, query, window),
        is_order(order, l.inputs@.len() as int),
        are_chains(of, parted(l, order, false), parted(l, order, true)),
    ensures
        stand_apart(l, of),
{
    let a = choose|i: usize| #[trigger] l.optional@.contains(i) && i < l.inputs@.len();
    let b = choose|i: usize| !(#[trigger] l.optional@.contains(i)) && i < l.inputs@.len();
    assert(order.contains(a) && order.contains(b));
    lemma_stand_apart(l, order, of);
}

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// The joins of [`Self::chains`] where an event may be absent: the chain of those that have to
    /// be there, and behind it one for each that may be absent, or several where some of them are
    /// tested against each other.
    #[verus_spec(r =>
        ensures
            none_alone(*old(self)) && !is_full(*old(self)) && none_linked(*old(self)) && events.wheres@.len() == 0 ==>
                *final(self) == *old(self) && are_chains(r@, parted(*old(self), order@, false), parted(*old(self), order@, true)),
    )]
    pub(super) fn chains_apart(&mut self, events: &Events, order: &[usize]) -> Vec<Vec<Chain>> {
        let absent = self.part_of(order, true);
        if !events.wheres.is_empty() || self.all_optional() || self.some_linked(absent.as_slice()) {
            return self.chains_around(events, order);
        }
        let there = self.part_of(order, false);
        let mut out: Vec<Vec<Chain>> = vec![vec![bare(there.as_slice())]];
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= absent@.len(),
                out@.len() == i + 1,
                out@[0]@.len() == 1,
                is_bare(out@[0]@[0]@, there@),
                forall|g: int| 1 <= g < out@.len() ==> (#[trigger] out@[g])@.len() == 1
                    && is_bare(out@[g]@[0]@, seq![absent@[g - 1]]),
            decreases absent@.len() - i,
        ))]
        while i < absent.len() {
            let one = [absent[i]];
            let chain = bare(&one);
            proof! { assert(one@ =~= seq![absent@[i as int]]); }
            out.push(vec![chain]);
            i += 1;
        }
        out
    }

    /// The inputs of some that may be absent, or the others, in their order.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r@ == parted(*self, order@, absent),
    )]
    pub(super) fn part_of(&self, order: &[usize], absent: bool) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::new();
        let mut i = 0;
        proof! { assert(order@.take(0) =~= Seq::empty()); reveal(Seq::filter); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= order@.len(),
                btree_set_inv(&self.optional) ==> out@ == parted(*self, order@.take(i as int), absent),
            decreases order@.len() - i,
        ))]
        while i < order.len() {
            let needed = self.is_needed(Some(order[i]));
            proof! {
                reveal(Seq::filter);
                let (now, next) = (order@.take(i as int), order@.take(i + 1));
                assert(next.drop_last() =~= now);
                assert(next.last() == order@[i as int]);
            }
            if needed != absent {
                out.push(order[i]);
            }
            i += 1;
        }
        proof! { assert(order@.take(i as int) =~= order@); }
        out
    }

    /// Whether two of some inputs that may be absent are tested against each other, and not only
    /// against those that have to be there: as an entity and an event with a time, or by a
    /// variable that no event has that has to be there.
    #[verus_spec(r =>
        ensures
            none_alone(*self) && none_linked(*self) && (forall|i: int| 0 <= i < absent@.len()
                ==> self.optional@.contains(#[trigger] absent@[i])) ==> !r,
    )]
    fn some_linked(&self, absent: &[usize]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= absent@.len(),
            decreases absent@.len() - i,
        ))]
        while i < absent.len() {
            let mut k = i + 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < absent@.len(),
                    k <= absent@.len(),
                decreases absent@.len() - k,
            ))]
            while k < absent.len() {
                if self.timed_pair(absent[i], absent[k]).is_some()
                    || self.shares_open(absent[i], absent[k])
                {
                    proof! {
                        let (a, b) = (absent@[i as int], absent@[k as int]);
                        if none_alone(*self) && none_linked(*self) && self.optional@.contains(a) && self.optional@.contains(b) {
                            assert(!entity_with(*self, a, b));
                        }
                    }
                    return true;
                }
                k += 1;
            }
            i += 1;
        }
        false
    }

    /// Whether two inputs have a variable by conditions of their own that no event has that has
    /// to be there.
    #[verus_spec(r =>
        ensures
            none_alone(*self) ==> !r,
    )]
    fn shares_open(&self, one: usize, other: usize) -> bool {
        let all = self.placeholders.all();
        let taken = [other];
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                all@ == self.placeholders.entries(),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let found = &all[i].1;
            proof! {
                if none_alone(*self) {
                    assert(super::joins::kept_well(self.placeholders.entries()[i as int].1));
                    super::joins::lemma_shared_held(*self, i as int, one, taken@);
                }
            }
            if Self::is_shared(found, one, &taken) && self.all_may_lack(found) {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// A chain of some inputs with no condition.
#[verus_spec(r =>
    ensures
        is_bare(r@, inputs@),
)]
fn bare(inputs: &[usize]) -> Chain {
    let mut chain = Chain::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            is_bare(chain@, inputs@.take(i as int)),
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        chain.push((inputs[i], Vec::new()));
        i += 1;
    }
    proof! { assert(inputs@.take(i as int) =~= inputs@); }
    chain
}
