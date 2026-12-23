//! An order of things in which each comes after those it refers to; or that
//! there is none, for some refer to themselves in a circle.

use vstd::prelude::*;

verus! {

/// What each refers to is one of them.
pub open spec fn in_reach(refs: Seq<Vec<usize>>) -> bool {
    forall|i: int, k: int|
        0 <= i < refs.len() && 0 <= k < refs[i]@.len() ==> (#[trigger] refs[i]@[k]) < refs.len()
}

/// Whether each has a height above those it refers to.
pub open spec fn rises(refs: Seq<Vec<usize>>, height: spec_fn(int) -> nat) -> bool {
    forall|i: int, k: int|
        0 <= i < refs.len() && 0 <= k < refs[i]@.len() ==> height((#[trigger] refs[i]@[k]) as int)
            < height(i)
}

/// Whether everything something refers to is among some.
pub open spec fn after(refs: Seq<Vec<usize>>, i: int, order: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < refs[i]@.len() ==> order.contains(#[trigger] refs[i]@[k])
}

/// Whether some are in such an order, none twice.
pub open spec fn is_order(refs: Seq<Vec<usize>>, order: Seq<usize>) -> bool {
    &&& order.no_duplicates()
    &&& forall|p: int| 0 <= p < order.len() ==> (#[trigger] order[p]) < refs.len()
    &&& forall|p: int|
        0 <= p < order.len() ==> after(refs, (#[trigger] order[p]) as int, order.take(p))
}

/// Whether one that is not among some refers to another that is not.
spec fn stuck(refs: Seq<Vec<usize>>, i: int, order: Seq<usize>) -> bool {
    order.contains(i as usize) || !after(refs, i, order)
}

/// Where all that are left refer to one that is left, no height rises.
proof fn lemma_circle(refs: Seq<Vec<usize>>, order: Seq<usize>, height: spec_fn(int) -> nat, i: int)
    requires
        in_reach(refs),
        refs.len() <= usize::MAX,
        rises(refs, height),
        forall|j: int| 0 <= j < refs.len() ==> #[trigger] stuck(refs, j, order),
        0 <= i < refs.len(),
        !order.contains(i as usize),
    ensures
        false,
    decreases height(i),
{
    assert(stuck(refs, i, order));
    let k = choose|k: int| 0 <= k < refs[i]@.len() && !order.contains(#[trigger] refs[i]@[k]);
    lemma_circle(refs, order, height, refs[i]@[k] as int);
}

/// As many as there are different ones are all of them, and no more.
proof fn lemma_no_more(order: Seq<usize>, many: nat)
    requires
        order.no_duplicates(),
        forall|p: int| 0 <= p < order.len() ==> (#[trigger] order[p]) < many,
    ensures
        order.len() <= many,
    decreases many,
{
    if many > 0 {
        let last = (many - 1) as nat;
        if exists|p: int| 0 <= p < order.len() && #[trigger] order[p] == last {
            let p = choose|p: int| 0 <= p < order.len() && #[trigger] order[p] == last;
            let rest = order.remove(p);
            assert forall|q: int| 0 <= q < rest.len() implies (#[trigger] rest[q]) < last by {
                assert(rest[q] == order[if q < p {
                    q
                } else {
                    q + 1
                }]);
            }
            assert(rest.no_duplicates());
            lemma_no_more(rest, last);
        } else {
            lemma_no_more(order, last);
        }
    } else if order.len() > 0 {
        assert(order[0] < many);
    }
}

} // verus!

/// Whether everything something refers to is there already.
#[verus_spec(r =>
    with Ghost(order): Ghost<Seq<usize>>
    requires
        in_reach(refs@),
        i < refs@.len(),
        there@.len() == refs@.len(),
        forall|j: int| 0 <= j < refs@.len() ==> #[trigger] there@[j] == order.contains(j as usize),
    ensures
        r == after(refs@, i as int, order),
)]
fn is_ready(refs: &Vec<Vec<usize>>, i: usize, there: &Vec<bool>) -> bool {
    let own = &refs[i];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= own@.len(),
            i < refs@.len(),
            own@ == refs@[i as int]@,
            in_reach(refs@),
            there@.len() == refs@.len(),
            forall|j: int| 0 <= j < refs@.len() ==> #[trigger] there@[j] == order.contains(j as usize),
            forall|q: int| 0 <= q < k ==> order.contains(#[trigger] own@[q]),
        decreases own@.len() - k,
    ))]
    while k < own.len() {
        proof! { assert(refs@[i as int]@[k as int] < refs@.len()); }
        if !there[own[k]] {
            proof! { assert(there@[own@[k as int] as int] == order.contains(own@[k as int])); }
            return false;
        }
        proof! { assert(there@[own@[k as int] as int] == order.contains(own@[k as int])); }
        k += 1;
    }
    true
}

/// All of them, each after those it refers to; or `None` when there is no such
/// order.
#[verus_spec(r =>
    requires
        in_reach(refs@),
    ensures
        match r {
            Some(order) => is_order(refs@, order@) && order@.len() == refs@.len()
                && forall|i: int| 0 <= i < refs@.len() ==> order@.contains(#[trigger] (i as usize)),
            None => forall|height: spec_fn(int) -> nat| !#[trigger] rises(refs@, height),
        },
)]
pub(crate) fn order(refs: &Vec<Vec<usize>>) -> Option<Vec<usize>> {
    let many = refs.len();
    let mut order: Vec<usize> = Vec::new();
    let mut there: Vec<bool> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            there@.len() <= many,
            forall|j: int| 0 <= j < there@.len() ==> !#[trigger] there@[j],
        decreases many - there@.len(),
    ))]
    while there.len() < many {
        there.push(false);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            many == refs@.len(),
            in_reach(refs@),
            is_order(refs@, order@),
            there@.len() == many,
            forall|j: int| 0 <= j < many ==> #[trigger] there@[j] == order@.contains(j as usize),
            order@.len() <= many,
        decreases many - order@.len(),
    ))]
    loop {
        let before = order.len();
        let mut left = false;
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= many == refs@.len(),
                in_reach(refs@),
                is_order(refs@, order@),
                there@.len() == many,
                forall|j: int| 0 <= j < many ==> #[trigger] there@[j] == order@.contains(j as usize),
                before <= order@.len() <= many,
                !left ==> forall|j: int| 0 <= j < i ==> order@.contains(#[trigger] (j as usize)),
                left ==> exists|j: int| 0 <= j < many && !order@.contains(#[trigger] (j as usize))
                    || order@.len() > before,
                order@.len() == before ==> forall|j: int| 0 <= j < i ==> #[trigger] stuck(refs@, j, order@),
            decreases many - i,
        ))]
        while i < many {
            if !there[i] {
                proof_with! { Ghost(order@) }
                let ready = is_ready(refs, i, &there);
                if ready {
                    proof_decl! { let ghost was = order@; }
                    order.push(i);
                    there.set(i, true);
                    proof! {
                        assert(order@.take(was.len() as int) =~= was);
                        assert(order@.no_duplicates());
                        assert forall|p: int| 0 <= p < order@.len() implies after(refs@, (#[trigger] order@[p]) as int, order@.take(p)) by {
                            if p < was.len() {
                                assert(order@.take(p) =~= was.take(p));
                                assert(order@[p] == was[p]);
                            }
                        }
                        assert(order@[was.len() as int] == i);
                        assert forall|j: int| 0 <= j < many implies #[trigger] there@[j] == order@.contains(j as usize) by {
                            if was.contains(j as usize) {
                                let p = choose|p: int| 0 <= p < was.len() && was[p] == j as usize;
                                assert(order@[p] == j as usize);
                            }
                        }
                        assert forall|j: int| 0 <= j < i && was.contains(j as usize) implies order@.contains(#[trigger] (j as usize)) by {
                            assert(there@[j]);
                        }
                        lemma_no_more(order@, many as nat);
                    }
                } else {
                    left = true;
                    proof! { assert(!order@.contains(i as usize)); }
                }
            }
            i += 1;
        }
        if !left {
            proof! { lemma_all(order@, many as nat); }
            return Some(order);
        }
        if order.len() == before {
            proof! {
                let i = choose|j: int| 0 <= j < many && !order@.contains(#[trigger] (j as usize));
                assert forall|height: spec_fn(int) -> nat| !#[trigger] rises(refs@, height) by {
                    if rises(refs@, height) {
                        lemma_circle(refs@, order@, height, i);
                    }
                }
            }
            return None;
        }
    }
}

verus! {

/// Some that hold each of so many are no fewer.
proof fn lemma_all(order: Seq<usize>, many: nat)
    requires
        many <= usize::MAX,
        order.len() <= many,
        forall|i: int| 0 <= i < many ==> order.contains(#[trigger] (i as usize)),
    ensures
        order.len() == many,
{
    let all = Seq::new(many, |i: int| i as usize);
    let place = Seq::new(
        many,
        |i: int| (choose|p: int| 0 <= p < order.len() && order[p] == i as usize) as usize,
    );
    assert forall|i: int| 0 <= i < many implies (#[trigger] place[i]) < order.len()
        && order[place[i] as int] == i as usize by {
        assert(order.contains(i as usize));
    }
    assert(place.no_duplicates());
    lemma_no_more(place, order.len());
}

} // verus!
