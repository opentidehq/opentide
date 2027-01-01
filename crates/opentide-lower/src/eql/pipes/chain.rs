//! The chain of nodes that the steps of the pipes write leaves what one order of all the
//! rows leaves of them (`segment` is the algebra, `model` the places each step keeps).
//!
//! Only ghost code: a normal build has none of it.
use super::Step;
use super::model::applied;
use super::segment::{
    apply_one, arranges, bounds, lemma_bounds, lemma_node, lemma_replaced, node_gives, replaced,
    sorted_by,
};
use opentide_semantics::env::is_order;
use vstd::prelude::*;

verus! {

/// The numbers below `n`, in order.
pub(in crate::eql) open(in crate::eql) spec fn places(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// What the steps leave of a line is what the last one leaves of what the ones before it do.
proof fn lemma_applied_last(steps: Seq<Step>, front: bool, line: Seq<int>)
    requires
        steps.len() > 0,
    ensures
        applied(steps, front, line) == apply_one(
            steps.last(),
            front,
            applied(steps.drop_last(), front, line),
        ),
{
}

/// Rows that hold the numbers of a part hold those of whatever holds them.
proof fn lemma_arranges_chain(t: Seq<int>, s: Seq<int>, u: Seq<int>)
    requires
        arranges(t, s),
        arranges(s, u),
    ensures
        arranges(t, u),
{
    assert forall|x: int| t.contains(x) <==> u.contains(x) by {
        assert(t.contains(x) <==> s.contains(x));
        assert(s.contains(x) <==> u.contains(x));
    }
}

/// The nodes of a chain give what the steps leave of one line, which is in one order of all
/// the rows: the numbers of the rows that stay after `k` steps are an arrangement of what the
/// steps leave of a line that is sorted.
pub(in crate::eql) proof fn lemma_chain(
    steps: Seq<Step>,
    front: bool,
    n: nat,
    curs: Seq<Seq<int>>,
    ok: spec_fn(int, int) -> bool,
    k: nat,
)
    requires
        1 <= k <= steps.len(),
        curs.len() == steps.len() + 1,
        curs[0] == places(n),
        forall|j: int|
            0 <= j < steps.len() ==> #[trigger] node_gives(
                steps[j],
                front,
                curs[j],
                curs[j + 1],
                ok,
            ),
        forall|j: int| 0 <= j < steps.len() ==> !(#[trigger] steps[j] is Box),
        forall|j: int|
            0 <= j < steps.len() ==> (#[trigger] steps[j] matches Step::After { latest, .. }
                ==> latest == front),
    ensures
        exists|l: Seq<int>|
            #![trigger is_order(l, n)]
            #![trigger sorted_by(l, ok)]
            is_order(l, n) && sorted_by(l, ok) && arranges(
                curs[k as int],
                applied(steps.take(k as int), front, l),
            ),
    decreases k,
{
    let kk = (k - 1) as int;
    lemma_node(steps[kk], front, curs[kk], curs[kk + 1], ok);
    let t = choose|t: Seq<int>|
        arranges(t, curs[kk]) && #[trigger] sorted_by(t, ok) && arranges(
            curs[kk + 1],
            apply_one(steps[kk], front, t),
        );
    let taken = steps.take(k as int);
    assert(taken.drop_last() =~= steps.take(kk));
    assert(taken.last() == steps[kk]);
    if k == 1 {
        // The first step has the rows of the input: its arrangement is the line.
        assert(is_order(t, n)) by {
            assert(arranges(t, places(n)));
            assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] t[i] < n by {
                assert(t.contains(t[i]));
                assert(places(n).contains(t[i]));
            }
        }
        lemma_applied_last(taken, front, t);
        assert(applied(steps.take(0), front, t) =~= t);
    } else {
        lemma_chain(steps, front, n, curs, ok, (k - 1) as nat);
        let l = choose|l: Seq<int>|
            #![trigger is_order(l, n)]
            #![trigger sorted_by(l, ok)]
            is_order(l, n) && sorted_by(l, ok) && arranges(
                curs[kk],
                applied(steps.take(kk), front, l),
            );
        lemma_bounds(steps.take(kk), front, l);
        let (a, b) = bounds(steps.take(kk), front, l.len() as int);
        let part = l.subrange(a, b);
        assert(applied(steps.take(kk), front, l) =~= part);
        lemma_arranges_chain(t, curs[kk], part);
        lemma_replaced(l, a, b, t, ok);
        let m = replaced(l, a, b, t);
        assert(l.no_duplicates());
        assert(is_order(m, n)) by {
            assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] m[i] < n by {
                assert(l.contains(m[i]));
            }
            assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] m[i]
                != #[trigger] m[j] by {
                assert(m.no_duplicates());
            }
        }
        lemma_bounds(steps.take(kk), front, m);
        assert(m.subrange(a, b) =~= t);
        lemma_applied_last(taken, front, m);
        assert(arranges(curs[kk + 1], applied(taken, front, m)));
    }
}

} // verus!
