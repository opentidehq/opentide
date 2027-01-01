//! Rows and what they are rows of, one for one and as often.
//!
//! What is proved: rows that stand along some things one by one do so still where a test that
//! says the same of both leaves some of them, and where such lists are laid one behind the
//! other; and two lists have the same things as often where each of their parts has.
//!
//! Ghost only.

use vstd::prelude::*;

verus! {

/// Whether each of some is that of the other at its place.
pub(super) open spec fn along<A, B>(xs: Seq<A>, ys: Seq<B>, is: spec_fn(A, B) -> bool) -> bool {
    &&& xs.len() == ys.len()
    &&& forall|i: int| 0 <= i < xs.len() ==> is(#[trigger] xs[i], ys[i])
}

/// Whether some rows are those of some things, one for each, as often and in any order.
pub(super) open spec fn matched<A, B>(xs: Seq<A>, ms: Seq<B>, is: spec_fn(A, B) -> bool) -> bool {
    exists|ys: Seq<B>| #[trigger] along(xs, ys, is) && ys.to_multiset() == ms.to_multiset()
}

/// What a test leaves of both, where it says the same of each two.
pub(super) proof fn lemma_along_filter<A, B>(
    xs: Seq<A>,
    ys: Seq<B>,
    is: spec_fn(A, B) -> bool,
    f: spec_fn(A) -> bool,
    g: spec_fn(B) -> bool,
)
    requires
        along(xs, ys, is),
        forall|i: int| 0 <= i < xs.len() ==> f(#[trigger] xs[i]) == g(ys[i]),
    ensures
        along(xs.filter(f), ys.filter(g), is),
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        let (a, b) = (xs.drop_last(), ys.drop_last());
        assert forall|i: int| 0 <= i < a.len() implies is(#[trigger] a[i], b[i]) && f(a[i]) == g(
            b[i],
        ) by {
            assert(a[i] == xs[i]);
        }
        lemma_along_filter(a, b, is, f, g);
        let n = xs.len() - 1;
        assert(is(xs[n], ys[n]) && f(xs[n]) == g(ys[n]));
        let (p, q) = (a.filter(f), b.filter(g));
        if f(xs[n]) {
            assert forall|i: int| 0 <= i < p.push(xs[n]).len() implies is(
                #[trigger] p.push(xs[n])[i],
                q.push(ys[n])[i],
            ) by {
                if i < p.len() {
                    assert(p.push(xs[n])[i] == p[i]);
                }
            }
        }
    }
}

/// Lists one behind the other.
pub(super) proof fn lemma_along_flatten<A, B>(
    xs: Seq<Seq<A>>,
    ys: Seq<Seq<B>>,
    is: spec_fn(A, B) -> bool,
)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> along(#[trigger] xs[i], ys[i], is),
    ensures
        along(xs.flatten(), ys.flatten(), is),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let (a, b) = (xs.drop_last(), ys.drop_last());
        assert forall|i: int| 0 <= i < a.len() implies along(#[trigger] a[i], b[i], is) by {
            assert(a[i] == xs[i]);
        }
        lemma_along_flatten(a, b, is);
        let n = xs.len() - 1;
        assert(a.push(xs[n]) =~= xs);
        assert(b.push(ys[n]) =~= ys);
        a.lemma_flatten_push(xs[n]);
        b.lemma_flatten_push(ys[n]);
        assert(along(xs[n], ys[n], is));
        let (p, q) = (a.flatten(), b.flatten());
        assert forall|i: int| 0 <= i < (p + xs[n]).len() implies is(
            #[trigger] (p + xs[n])[i],
            (q + ys[n])[i],
        ) by {
            if i < p.len() {
                assert(is(p[i], q[i]));
            } else {
                assert(is(xs[n][i - p.len()], ys[n][i - p.len()]));
            }
        }
    } else {
        assert(xs =~= Seq::empty());
        assert(ys =~= Seq::empty());
    }
}

/// Two lists of parts have the same as often where the parts at each place have.
pub(super) proof fn lemma_flatten_permuted<A>(xs: Seq<Seq<A>>, ys: Seq<Seq<A>>)
    requires
        xs.len() == ys.len(),
        forall|i: int|
            0 <= i < xs.len() ==> (#[trigger] xs[i]).to_multiset() == ys[i].to_multiset(),
    ensures
        xs.flatten().to_multiset() == ys.flatten().to_multiset(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let (a, b) = (xs.drop_last(), ys.drop_last());
        assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]).to_multiset()
            == b[i].to_multiset() by {
            assert(a[i] == xs[i]);
        }
        lemma_flatten_permuted(a, b);
        let n = xs.len() - 1;
        assert(a.push(xs[n]) =~= xs);
        assert(b.push(ys[n]) =~= ys);
        a.lemma_flatten_push(xs[n]);
        b.lemma_flatten_push(ys[n]);
        vstd::seq_lib::lemma_multiset_commutative(a.flatten(), xs[n]);
        vstd::seq_lib::lemma_multiset_commutative(b.flatten(), ys[n]);
        assert(xs[n].to_multiset() == ys[n].to_multiset());
    } else {
        assert(xs =~= ys);
    }
}

} // verus!
