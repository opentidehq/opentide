//! Rows that are the same rows in another order are the same multiset of rows.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::is_order;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::seq_lib::group_to_multiset_ensures;

verus! {

/// The items at the places of an order of all of them.
pub(in crate::eql) open(in crate::eql) spec fn taken_by<A>(a: Seq<A>, p: Seq<int>) -> Seq<A> {
    Seq::new(p.len(), |i: int| a[p[i]])
}

/// The order of the places without one of them: those after it count one less.
spec fn without_place(p: Seq<int>, j: int) -> Seq<int> {
    Seq::new(
        (p.len() - 1) as nat,
        |i: int|
            if p[i] < j {
                p[i]
            } else {
                p[i] - 1
            },
    )
}

/// An order of the places of a sequence, without its last number and the place that one named,
/// is an order of the places of what is left of the sequence.
proof fn lemma_order_without(p: Seq<int>, n: nat)
    requires
        n > 0,
        is_order(p, n),
    ensures
        is_order(without_place(p, p[n - 1]), (n - 1) as nat),
{
    let j = p[n - 1];
    let q = without_place(p, j);
    assert forall|i: int| 0 <= i < n - 1 implies 0 <= #[trigger] q[i] < n - 1 by {
        assert(p[i] != j);
    }
    assert forall|i: int, k: int| 0 <= i < k < n - 1 implies #[trigger] q[i] != #[trigger] q[k] by {
        assert(p[i] != p[k]);
    }
}

/// The rows an order takes are the same multiset.
pub(in crate::eql) proof fn lemma_taken_multiset<A>(a: Seq<A>, p: Seq<int>)
    requires
        is_order(p, a.len()),
    ensures
        taken_by(a, p).to_multiset() =~= a.to_multiset(),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    let n = a.len();
    if n == 0 {
        assert(taken_by(a, p) =~= a);
    } else {
        let j = p[n - 1];
        let b = taken_by(a, p);
        let rest = a.remove(j);
        let q = without_place(p, j);
        lemma_order_without(p, n);
        assert(rest.len() == n - 1);
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] b.drop_last()[i] == taken_by(
            rest,
            q,
        )[i] by {
            assert(p[i] != j);
            assert(b[i] == a[p[i]]);
        }
        assert(b.drop_last() =~= taken_by(rest, q));
        lemma_taken_multiset(rest, q);
        assert(b == b.drop_last().push(a[j]));
        assert(b.to_multiset() =~= b.drop_last().to_multiset().insert(a[j]));
        assert(rest.to_multiset() =~= a.to_multiset().remove(a[j]));
        assert(a.contains(a[j]));
        assert(b.to_multiset() =~= a.to_multiset());
    }
}

} // verus!
