//! The conditions of the joins of a query whose events all have to be there.
//!
//! What is proved ([`is_chain`]): where no event may be absent, [`Lowering::chains`] gives one
//! chain, with the inputs in the order that it is given; each condition on several inputs is a
//! test of the join that adds the last of those it reads ([`falls`]), in the order of the lines,
//! and of no other join ([`lemma_falls_once`]); and each test holds where its condition does.
//! That is what `linked::wheres_told` asks of a chain ([`lemma_wheres_told`]). Where some may be
//! absent, the chains are those of `yaral::apart`.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

use super::absent::Chain;
#[cfg(verus_keep_ghost)]
use super::apart::{are_chains, none_linked, parted};
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
use super::expr::has_input;
#[cfg(verus_keep_ghost)]
use super::expr::{covered_truth, lemma_same_test_ready, lemma_still, test_ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, lemma_fits_fewer, proved_in};
#[cfg(verus_keep_ghost)]
use super::joins::{is_full, none_alone};
#[cfg(verus_keep_ghost)]
use super::linked::{Chained, Said, wheres_told};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::holds;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Bound, Picks};
#[cfg(verus_keep_ghost)]
use super::paired::joint;
use super::query::{Conjunct, Events};
use super::{Ctx, Lowering};
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::told::met::between;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// Whether the sets of inputs of a condition are kept as a set is, and it needs one of some.
pub(super) open spec fn well_put(c: Conjunct) -> bool {
    btree_set_inv(&c.reads) && forall|k: int|
        0 <= k < c.needs@.len() ==> !(#[trigger] c.needs@[k])@.is_empty()
}

/// Whether those of each condition are.
pub(super) open spec fn all_put(events: Events) -> bool {
    forall|j: int| 0 <= j < events.wheres@.len() ==> well_put(#[trigger] events.wheres@[j])
}

/// Whether a condition is a test of the join that adds an input, the last of `there`: it reads
/// that input, and none that is not there.
pub(super) open spec fn falls(c: Conjunct, input: usize, there: Seq<usize>) -> bool {
    c.reads@.contains(input) && forall|one: usize| #[trigger]
        c.reads@.contains(one) ==> there.contains(one)
}

/// The first `n` conditions that are, by their number.
pub(super) open spec fn lines_at(
    wheres: Seq<Conjunct>,
    input: usize,
    there: Seq<usize>,
    n: nat,
) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let less = lines_at(wheres, input, there, (n - 1) as nat);
        if falls(wheres[n - 1], input, there) {
            less.push(n - 1)
        } else {
            less
        }
    }
}

/// The conditions of the join that adds the `k`-th input.
pub(super) open spec fn lines_of(events: Events, order: Seq<usize>, k: int) -> Seq<int> {
    lines_at(events.wheres@, order[k], order.take(k + 1), events.wheres@.len())
}

/// The part that a test is of.
pub(super) open spec fn part_at(
    events: Events,
    js: Seq<int>,
    g: int,
) -> opentide_yaral::reading::Part {
    *events.wheres@[js[g]].part
}

/// Whether each condition is of a kind that is proved.
pub(super) open spec fn all_covered(l: Lowering, events: Events) -> bool {
    proved_in(l) && forall|j: int|
        0 <= j < events.wheres@.len() ==> covered_truth(*(#[trigger] events.wheres@[j]).part, 0)
}

/// Whether the tests of a join are those of some conditions, one each.
pub(super) open spec fn tests_of(
    was: Lowering,
    is: Lowering,
    events: Events,
    input: usize,
    js: Seq<int>,
    tests: Seq<Predicate>,
) -> bool {
    forall|q: Asked, w: World, s: Scope, g: int|
        #![trigger fits(is, Ctx::Where { right: input }, q, w, s), tests[g]]
        0 <= g < tests.len() && fits(is, Ctx::Where { right: input }, q, w, s) && test_ready(
            was,
            Ctx::Where { right: input },
            q,
            part_at(events, js, g),
            0,
        ) ==> true_when(w, tests[g], s, holds(q, part_at(events, js, g), 0))
}

/// Whether a chain has each input once, in an order, with the conditions of its join.
pub(super) open spec fn is_chain(
    was: Lowering,
    is: Lowering,
    events: Events,
    order: Seq<usize>,
    chain: Chained,
) -> bool {
    &&& chain.len() == order.len()
    &&& forall|k: int|
        0 <= k < order.len() ==> (#[trigger] chain[k]).0 == order[k] && chain[k].1@.len()
            == lines_of(events, order, k).len()
    &&& all_covered(was, events) ==> grows(was, is) && forall|k: int|
        0 <= k < order.len() ==> tests_of(
            was,
            is,
            events,
            order[k],
            lines_of(events, order, k),
            (#[trigger] chain[k]).1@,
        )
}

/// The conditions of a join are just those that fall there, in their order.
pub(super) proof fn lemma_lines_at(wheres: Seq<Conjunct>, input: usize, there: Seq<usize>, n: nat)
    requires
        n <= wheres.len(),
    ensures
        forall|g: int|
            0 <= g < lines_at(wheres, input, there, n).len() ==> 0 <= #[trigger] lines_at(
                wheres,
                input,
                there,
                n,
            )[g] < n && falls(wheres[lines_at(wheres, input, there, n)[g]], input, there),
        forall|g: int, h: int|
            0 <= g < h < lines_at(wheres, input, there, n).len() ==> #[trigger] lines_at(
                wheres,
                input,
                there,
                n,
            )[g] < #[trigger] lines_at(wheres, input, there, n)[h],
        forall|j: int|
            0 <= j < n && falls(#[trigger] wheres[j], input, there) ==> lines_at(
                wheres,
                input,
                there,
                n,
            ).contains(j),
    decreases n,
{
    if n > 0 {
        let less = lines_at(wheres, input, there, (n - 1) as nat);
        let all = lines_at(wheres, input, there, n);
        lemma_lines_at(wheres, input, there, (n - 1) as nat);
        assert forall|j: int|
            0 <= j < n && falls(#[trigger] wheres[j], input, there) implies all.contains(j) by {
            if j < n - 1 {
                assert(less.contains(j));
                let g = choose|g: int| 0 <= g < less.len() && less[g] == j;
                assert(all[g] == j);
            } else {
                assert(all[less.len() as int] == j);
            }
        }
    }
}

/// A condition on inputs that are all joined is a test of one join and no other: that of the last
/// input that it reads. One that reads several is not of the first input, which no join adds.
pub(super) proof fn lemma_falls_once(c: Conjunct, order: Seq<usize>, n: int) -> (k: int)
    requires
        order.no_duplicates(),
        0 <= n <= order.len(),
        exists|one: usize| #[trigger] c.reads@.contains(one),
        forall|one: usize| #[trigger] c.reads@.contains(one) ==> order.take(n).contains(one),
    ensures
        0 <= k < n,
        falls(c, order[k], order.take(k + 1)),
        forall|m: int|
            0 <= m < order.len() && m != k ==> !falls(c, #[trigger] order[m], order.take(m + 1)),
        (exists|a: usize, b: usize|
            a != b && #[trigger] c.reads@.contains(a) && #[trigger] c.reads@.contains(b)) ==> k > 0,
    decreases n,
{
    let one = choose|one: usize| #[trigger] c.reads@.contains(one);
    assert(order.take(n).contains(one));
    let last = order[n - 1];
    if c.reads@.contains(last) {
        let k = n - 1;
        assert forall|m: int| 0 <= m < order.len() && m != k implies !falls(
            c,
            #[trigger] order[m],
            order.take(m + 1),
        ) by {
            if m < k {
                if order.take(m + 1).contains(last) {
                    let i = choose|i: int|
                        0 <= i < m + 1 && #[trigger] order.take(m + 1)[i] == last;
                    assert(order[i] == order[k]);
                }
            } else if c.reads@.contains(order[m]) {
                assert(order.take(n).contains(order[m]));
                let i = choose|i: int| 0 <= i < n && #[trigger] order.take(n)[i] == order[m];
                assert(order[i] == order[m]);
            }
        }
        if exists|a: usize, b: usize|
            a != b && #[trigger] c.reads@.contains(a) && #[trigger] c.reads@.contains(b) {
            let (a, b) = choose|a: usize, b: usize|
                a != b && #[trigger] c.reads@.contains(a) && #[trigger] c.reads@.contains(b);
            assert(order.take(n).contains(a) && order.take(n).contains(b));
        }
        k
    } else {
        assert forall|one: usize| #[trigger] c.reads@.contains(one) implies order.take(
            n - 1,
        ).contains(one) by {
            assert(order.take(n).contains(one));
            let i = choose|i: int| 0 <= i < n && #[trigger] order.take(n)[i] == one;
            assert(order.take(n - 1)[i] == one);
        }
        lemma_falls_once(c, order, n - 1)
    }
}

/// What the joins ask of the conditions of a chain (`linked::wheres_told`), where each pair of
/// rows that a join meets fits what the conditions ask of the events and copies behind it. That
/// is asked only of a join that has a condition, and only of the columns whose event is one of
/// the pair's (`fits::stands_here`): `ask` is told the events up to this join, so a condition
/// whose parts are readable there reads no column that a later join adds.
pub(super) proof fn lemma_wheres_told(
    was: Lowering,
    is: Lowering,
    events: Events,
    order: Seq<usize>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    ask: spec_fn(Picks) -> Asked,
)
    requires
        is_chain(was, is, events, order, chain),
        all_covered(was, events),
        x.wheres == (|i: int, g: int, p: Picks|
            holds(ask(p), part_at(events, lines_of(events, order, i), g), 0)),
        forall|i: int, t: Tuple, p: Picks, u: Tuple, b: Bound|
            #![trigger joint(vars, own, i)(t, p), own(i, u, b)]
            0 < i < chain.len() && chain[i].1@.len() > 0 && joint(vars, own, i)(t, p) && own(
                i,
                u,
                b,
            ) ==> fits(
                is,
                Ctx::Where { right: order[i] },
                ask(p.insert(vars[i], b)),
                w,
                between(s, t.row, u.row),
            ) && forall|g: int|
                0 <= g < chain[i].1@.len() ==> test_ready(
                    was,
                    Ctx::Where { right: order[i] },
                    ask(p.insert(vars[i], b)),
                    #[trigger] part_at(events, lines_of(events, order, i), g),
                    0,
                ),
    ensures
        wheres_told(chain, vars, w, s, own, x),
{
    assert forall|i: int, g: int, t: Tuple, p: Picks, u: Tuple, b: Bound|
        #![trigger joint(vars, own, i)(t, p), own(i, u, b), chain[i].1@[g]]
        0 < i < chain.len() && 0 <= g < chain[i].1@.len() && joint(vars, own, i)(t, p) && own(
            i,
            u,
            b,
        ) implies true_when(
        w,
        chain[i].1@[g],
        between(s, t.row, u.row),
        (x.wheres)(i, g, p.insert(vars[i], b)),
    ) by {
        let q = ask(p.insert(vars[i], b));
        let js = lines_of(events, order, i);
        assert(tests_of(was, is, events, order[i], js, chain[i].1@));
        assert(fits(is, Ctx::Where { right: order[i] }, q, w, between(s, t.row, u.row)));
        assert(test_ready(was, Ctx::Where { right: order[i] }, q, part_at(events, js, g), 0));
    }
}

} // verus!

/// Whether a condition needs one of no input, so that it says nothing.
#[verus_spec(r =>
    ensures
        well_put(*of) ==> !r,
)]
fn needs_none(of: &Conjunct<'_>) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= of.needs@.len(),
        decreases of.needs@.len() - k,
    ))]
    while k < of.needs.len() {
        if of.needs[k].is_empty() {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether the join that adds an input, the last of `there`, is the first that has all that a
/// condition reads.
#[verus_spec(r =>
    ensures
        well_put(*of) ==> r == falls(*of, input, there@),
)]
fn falls_here(of: &Conjunct<'_>, input: usize, there: &[usize]) -> bool {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    if !of.reads.contains(&input) || needs_none(of) {
        return false;
    }
    // The inputs that it reads of those that are there, each once.
    let mut seen: Vec<usize> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= there@.len(),
            seen@.no_duplicates(),
            well_put(*of) ==> forall|one: usize| #[trigger] seen@.contains(one)
                ==> of.reads@.contains(one) && there@.contains(one),
            well_put(*of) ==> forall|m: int| 0 <= m < k && of.reads@.contains(#[trigger] there@[m])
                ==> seen@.contains(there@[m]),
        decreases there@.len() - k,
    ))]
    while k < there.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let one = there[k];
        proof_decl! { let ghost before = seen@; }
        if of.reads.contains(&one) && !has_input(seen.as_slice(), one) {
            seen.push(one);
            proof! {
                assert(seen@[before.len() as int] == one);
                assert forall|x: usize| #[trigger] seen@.contains(x) implies before.contains(x) || x == one by {}
                assert forall|x: usize| #[trigger] before.contains(x) implies seen@.contains(x) by {
                    let m = choose|m: int| 0 <= m < before.len() && before[m] == x;
                    assert(seen@[m] == x);
                }
            }
        }
        k += 1;
    }
    proof! {
        if well_put(*of) {
            let (some, all) = (seen@.to_set(), of.reads@);
            seen@.unique_seq_to_set();
            assert(some.subset_of(all));
            if falls(*of, input, there@) {
                assert forall|x: usize| all.contains(x) implies some.contains(x) by {
                    assert(there@.contains(x));
                    let m = choose|m: int| 0 <= m < there@.len() && there@[m] == x;
                    assert(seen@.contains(there@[m]));
                }
                assert(some =~= all);
            } else {
                let x = choose|x: usize| #[trigger] all.contains(x) && !there@.contains(x);
                assert(!some.contains(x));
                some.lemma_subset_not_in_lt(all, x);
            }
        }
    }
    seen.len() == of.reads.len()
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The joins, one after another, each a chain of inputs with the conditions of its join.
    #[verus_spec(r =>
        ensures
            !old(self).optional@.is_empty() && none_alone(*old(self)) && !is_full(*old(self)) && none_linked(*old(self))
                && events.wheres@.len() == 0 ==> *final(self) == *old(self)
                && are_chains(r@, parted(*old(self), order@, false), parted(*old(self), order@, true)),
            old(self).optional@.is_empty() && all_put(*events) ==> r@.len() == 1 && r@[0]@.len() == 1
                && is_chain(*old(self), *final(self), *events, order@, r@[0]@[0]@),
    )]
    pub(super) fn chains(&mut self, events: &Events, order: &[usize]) -> Vec<Vec<Chain>> {
        if !self.optional.is_empty() {
            return self.chains_apart(events, order);
        }
        let mut chain = Chain::new();
        proof_decl! {
            let ghost was = *self;
            let ghost put = all_put(*events);
            let ghost all = put && all_covered(was, *events);
        }
        proof! { lemma_still(was); }
        let mut there: Vec<usize> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                put == all_put(*events),
                all == (put && all_covered(was, *events)),
                there@.len() <= order@.len(),
                there@ == order@.take(there@.len() as int),
                chain@.len() == there@.len(),
                put ==> forall|k: int| 0 <= k < chain@.len() ==> (#[trigger] chain@[k]).0 == order@[k]
                    && chain@[k].1@.len() == lines_of(*events, order@, k).len(),
                all ==> grows(was, *self),
                all ==> forall|k: int| 0 <= k < chain@.len() ==> tests_of(
                    was, *self, *events, order@[k], lines_of(*events, order@, k), (#[trigger] chain@[k]).1@),
            decreases order@.len() - there@.len(),
        ))]
        while there.len() < order.len() {
            proof_decl! { let ghost (n, before, so_far) = (there@.len() as int, *self, chain@); }
            let input = order[there.len()];
            there.push(input);
            proof! { assert(there@ =~= order@.take(n + 1)); }
            let tests = self.wheres_of(events, input, there.as_slice());
            chain.push((input, tests));
            proof! {
                if all {
                    lemma_grows_on(was, before, *self);
                    assert forall|k: int| 0 <= k < chain@.len() implies tests_of(
                        was, *self, *events, order@[k], lines_of(*events, order@, k), (#[trigger] chain@[k]).1@) by {
                        if k < n {
                            assert(chain@[k] == so_far[k]);
                            lemma_tests_later(was, was, before, *self, *events, order@[k], lines_of(*events, order@, k), so_far[k].1@);
                        } else {
                            lemma_tests_later(was, before, *self, *self, *events, input, lines_of(*events, order@, k), chain@[k].1@);
                        }
                    }
                }
            }
        }
        proof! { assert(order@.take(order@.len() as int) =~= order@); }
        vec![vec![chain]]
    }

    /// The conditions on several inputs that the join of `input`, the last of `there`, tests,
    /// where every event has to be there.
    #[verus_spec(r =>
        ensures
            all_put(*events) ==> r@.len() == lines_at(events.wheres@, input, there@, events.wheres@.len()).len(),
            all_put(*events) && all_covered(*old(self), *events) ==> grows(*old(self), *final(self)) && tests_of(
                *old(self), *final(self), *events, input, lines_at(events.wheres@, input, there@, events.wheres@.len()), r@),
    )]
    fn wheres_of(&mut self, events: &Events, input: usize, there: &[usize]) -> Vec<Predicate> {
        let mut tests: Vec<Predicate> = Vec::new();
        let mut j = 0;
        proof_decl! {
            let ghost was = *self;
            let ghost put = all_put(*events);
            let ghost all = put && all_covered(was, *events);
        }
        proof! { lemma_still(was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                put == all_put(*events),
                all == (put && all_covered(was, *events)),
                j <= events.wheres@.len(),
                put ==> tests@.len() == lines_at(events.wheres@, input, there@, j as nat).len(),
                all ==> grows(was, *self) && tests_of(
                    was, *self, *events, input, lines_at(events.wheres@, input, there@, j as nat), tests@),
            decreases events.wheres@.len() - j,
        ))]
        while j < events.wheres.len() {
            let one = &events.wheres[j];
            proof! { assert(put ==> well_put(events.wheres@[j as int])); }
            if falls_here(one, input, there) {
                proof_decl! {
                    let ghost (before, so_far) = (*self, tests@);
                    let ghost js = lines_at(events.wheres@, input, there@, j as nat);
                    let ghost more = lines_at(events.wheres@, input, there@, j as nat + 1);
                }
                let test = self.truth(one.part, Ctx::Where { right: input }, 0);
                tests.push(test);
                proof! {
                    if all {
                        let ctx = Ctx::Where { right: input };
                        assert(covered_truth(*events.wheres@[j as int].part, 0));
                        lemma_grows_on(was, before, *self);
                        lemma_tests_later(was, was, before, *self, *events, input, js, so_far);
                        assert forall|q: Asked, w: World, s: Scope, g: int|
                            #![trigger fits(*self, ctx, q, w, s), tests@[g]]
                            0 <= g < tests@.len() && fits(*self, ctx, q, w, s) && test_ready(
                                was, ctx, q, part_at(*events, more, g), 0) implies true_when(
                            w, tests@[g], s, holds(q, part_at(*events, more, g), 0)) by {
                            if g < so_far.len() {
                                assert(more[g] == js[g]);
                                assert(tests@[g] == so_far[g]);
                            } else {
                                assert(more[g] == j);
                                lemma_same_test_ready(was, before, ctx, q, *one.part, 0);
                                assert(true_when(w, test, s, holds(q, *one.part, 0)));
                            }
                        }
                    }
                }
            }
            j += 1;
        }
        tests
    }
}

verus! {

/// Tests of some conditions are still theirs when more is read, and when they were made of a
/// state after another.
proof fn lemma_tests_later(
    was: Lowering,
    from: Lowering,
    to: Lowering,
    is: Lowering,
    events: Events,
    input: usize,
    js: Seq<int>,
    tests: Seq<Predicate>,
)
    requires
        tests_of(from, to, events, input, js, tests),
        grows(was, from),
        grows(to, is),
    ensures
        tests_of(was, is, events, input, js, tests),
{
    let ctx = Ctx::Where { right: input };
    assert forall|q: Asked, w: World, s: Scope, g: int|
        #![trigger fits(is, ctx, q, w, s), tests[g]]
        0 <= g < tests.len() && fits(is, ctx, q, w, s) && test_ready(
            was,
            ctx,
            q,
            part_at(events, js, g),
            0,
        ) implies true_when(w, tests[g], s, holds(q, part_at(events, js, g), 0)) by {
        lemma_fits_fewer(to, is, ctx, q, w, s);
        lemma_same_test_ready(was, from, ctx, q, part_at(events, js, g), 0);
    }
}

} // verus!
