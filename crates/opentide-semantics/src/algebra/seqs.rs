//! What `filter`, `take`, `flatten` and `map_values` give of any `Seq<A>`: a
//! filter that every item passes or none does, a filter of a part more, of a
//! list mapped or flattened, of the same items in another order; the first
//! `n`, and how many pass.
//!
//! These are the facts about lists that every translation proof about rows
//! has proved again for its own row type. A proof cites them here by path
//! (`seqs::lemma_filter_all(..)`), never by glob import.
//!
//! | Fact | Lemma |
//! | --- | --- |
//! | a filter every item passes keeps all, one nothing passes keeps none | `lemma_filter_all`, `lemma_filter_none` |
//! | a filter of a part more | `lemma_filter_push` |
//! | what a filter holds: membership, and that something passes | `lemma_filter_has`, `lemma_filter_some` |
//! | a filter of a list mapped, of a list of lists | `lemma_filter_map`, `lemma_filter_flatten` |
//! | the same items in another order, kept | `lemma_filter_permuted` |
//! | the numbers below `n` kept from or below `k` | `lemma_numbers_from` |
//! | `each_row` of rows that are one item or none | `lemma_each_row_kept` |
//! | the first `n`, of the first `n`, past the end | `first`, `lemma_first` |
//! | how many pass | `count`, `lemma_count` |
//! | equal tests keep alike, keep twice, keep in either order, what is kept was there | `kept_agree`, `kept_twice`, `kept_either`, `kept_from`, `kept_pairs` (from `crate::sources`) |

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::seq_lib::to_multiset_build;

#[cfg(verus_keep_ghost)]
pub use crate::sources::{kept_agree, kept_either, kept_from, kept_pairs, kept_twice};

#[cfg(verus_keep_ghost)]
use crate::env::{Fate, Stop, each_row};

verus! {

/// A filter that every item passes keeps them all.
pub proof fn lemma_filter_all<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]),
    ensures
        s.filter(f) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies f(#[trigger] t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_filter_all(t, f);
        assert(s.last() == s[s.len() - 1]);
        assert(t.push(s.last()) =~= s);
    }
}

/// A filter that no item passes keeps none.
pub proof fn lemma_filter_none<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> !f(#[trigger] s[i]),
    ensures
        s.filter(f) == Seq::<A>::empty(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies !f(#[trigger] t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_filter_none(t, f);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// A part more is kept when it passes, and is left out when it does not.
pub proof fn lemma_filter_push<A>(s: Seq<A>, x: A, f: spec_fn(A) -> bool)
    ensures
        s.push(x).filter(f) == if f(x) {
            s.filter(f).push(x)
        } else {
            s.filter(f)
        },
{
    s.lemma_filter_push(x, f);
}

/// What a filter holds is what was there and passes.
pub proof fn lemma_filter_has<A>(s: Seq<A>, f: spec_fn(A) -> bool, x: A)
    ensures
        s.filter(f).contains(x) <==> s.contains(x) && f(x),
{
    broadcast use vstd::seq_lib::group_filter_ensures;

    if s.filter(f).contains(x) {
        let k = choose|k: int| 0 <= k < s.filter(f).len() && s.filter(f)[k] == x;
        kept_from(s, f, k);
        assert(f(s.filter(f)[k]));
    }
    if s.contains(x) && f(x) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        assert(f(s[i]));
    }
}

/// Something is kept when something passes.
pub proof fn lemma_filter_some<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    ensures
        s.filter(f).len() > 0 <==> exists|i: int| 0 <= i < s.len() && f(#[trigger] s[i]),
{
    broadcast use vstd::seq_lib::group_filter_ensures;

    if s.filter(f).len() > 0 {
        assert(s.filter(f).contains(s.filter(f)[0]));
        lemma_filter_has(s, f, s.filter(f)[0]);
        let i = choose|i: int| 0 <= i < s.len() && s[i] == s.filter(f)[0];
        assert(f(s[i]));
    }
    if exists|i: int| 0 <= i < s.len() && f(#[trigger] s[i]) {
        let i = choose|i: int| 0 <= i < s.len() && f(#[trigger] s[i]);
        assert(s.filter(f).contains(s[i]));
        let k = choose|k: int| 0 <= k < s.filter(f).len() && s.filter(f)[k] == s[i];
    }
}

/// A list mapped, and then kept, is what is kept of the list, and then mapped.
pub proof fn lemma_filter_map<A, B>(s: Seq<A>, m: spec_fn(A) -> B, f: spec_fn(B) -> bool)
    ensures
        s.map_values(m).filter(f) == s.filter(|x: A| f(m(x))).map_values(m),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_filter_map(t, m, f);
        assert(s.map_values(m).drop_last() =~= t.map_values(m));
        assert(s.map_values(m).last() == m(s.last()));
        let kept = t.filter(|x: A| f(m(x)));
        if f(m(s.last())) {
            assert(kept.push(s.last()).map_values(m) =~= kept.map_values(m).push(m(s.last())));
        }
    }
}

/// A list of lists, kept, is the list of what is kept of each, flattened.
pub proof fn lemma_filter_flatten<A>(ss: Seq<Seq<A>>, f: spec_fn(A) -> bool)
    ensures
        ss.flatten().filter(f) == ss.map_values(|s: Seq<A>| s.filter(f)).flatten(),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let t = ss.drop_last();
        lemma_filter_flatten(t, f);
        assert(t.push(ss.last()) =~= ss);
        let g = |s: Seq<A>| s.filter(f);
        assert(ss.map_values(g) =~= t.map_values(g).push(g(ss.last())));
        t.map_values(g).lemma_flatten_push(g(ss.last()));
        t.lemma_flatten_push(ss.last());
        Seq::filter_distributes_over_add(t.flatten(), ss.last(), f);
    }
}

/// What is kept of a list counts each item as the list does, if it passes.
proof fn lemma_filter_count<A>(s: Seq<A>, f: spec_fn(A) -> bool, x: A)
    ensures
        s.filter(f).to_multiset().count(x) == if f(x) {
            s.to_multiset().count(x)
        } else {
            0nat
        },
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_filter_count(t, f, x);
        assert(t.push(s.last()) =~= s);
        to_multiset_build(t, s.last());
        let kept = t.filter(f);
        if f(s.last()) {
            assert(s.filter(f) == kept.push(s.last()));
            to_multiset_build(kept, s.last());
        } else {
            assert(s.filter(f) == kept);
        }
    } else {
        assert(s =~= Seq::<A>::empty());
        assert(s.filter(f) =~= Seq::<A>::empty());
        s.to_multiset_ensures();
        s.filter(f).to_multiset_ensures();
    }
}

/// The same items in another order are kept as the same items.
pub proof fn lemma_filter_permuted<A>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> bool)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.filter(f).to_multiset() == b.filter(f).to_multiset(),
{
    assert forall|x: A| #[trigger]
        a.filter(f).to_multiset().count(x) == b.filter(f).to_multiset().count(x) by {
        lemma_filter_count(a, f, x);
        lemma_filter_count(b, f, x);
    }
    assert(a.filter(f).to_multiset() =~= b.filter(f).to_multiset());
}

/// The numbers from `k` on, and those below `k`, of the numbers below `n`.
pub proof fn lemma_numbers_from(n: nat, k: int)
    requires
        0 <= k <= n,
    ensures
        Seq::new(n, |i: int| i).filter(|i: int| k <= i) == Seq::new((n - k) as nat, |i: int| i + k),
        Seq::new(n, |i: int| i).filter(|i: int| i < k) == Seq::new(k as nat, |i: int| i),
    decreases n,
{
    reveal(Seq::filter);
    let all = Seq::new(n, |i: int| i);
    if n > 0 {
        let less = Seq::new((n - 1) as nat, |i: int| i);
        assert(all.drop_last() =~= less);
        assert(all.last() == n - 1);
        if k < n {
            lemma_numbers_from((n - 1) as nat, k);
            assert(Seq::new((n - k) as nat, |i: int| i + k).drop_last() =~= Seq::new(
                (n - 1 - k) as nat,
                |i: int| i + k,
            ));
            assert(all.filter(|i: int| i < k) =~= less.filter(|i: int| i < k));
            assert(all.filter(|i: int| k <= i) =~= Seq::new((n - k) as nat, |i: int| i + k));
        } else {
            assert forall|j: int| 0 <= j < all.len() implies !(k <= #[trigger] all[j]) by {}
            assert forall|j: int| 0 <= j < all.len() implies (#[trigger] all[j]) < k by {}
            lemma_filter_none(all, |i: int| k <= i);
            lemma_filter_all(all, |i: int| i < k);
            assert(Seq::new(k as nat, |i: int| i) =~= all);
            assert(Seq::new((n - k) as nat, |i: int| i + k) =~= Seq::<int>::empty());
        }
    }
}

/// What `each_row` gives of rows that are the item that passes, or none, is the first
/// `n` kept.
pub proof fn lemma_each_row_kept<T>(
    of: Seq<T>,
    f: spec_fn(int) -> Fate<Seq<T>>,
    keep: spec_fn(T) -> bool,
    n: nat,
)
    requires
        n <= of.len(),
        forall|k: int|
            0 <= k < of.len() ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(
                if keep(of[k]) {
                    seq![of[k]]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int).filter(keep)),
    decreases n,
{
    reveal(Seq::filter);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_row_kept(of, f, keep, m);
        let front = of.take(m as int);
        assert(f(m as int) == Ok::<Seq<T>, Stop>(
            if keep(of[m as int]) {
                seq![of[m as int]]
            } else {
                Seq::empty()
            },
        ));
        assert(of.take(n as int) =~= front.push(of[m as int]));
        lemma_filter_push(front, of[m as int], keep);
        if keep(of[m as int]) {
            assert(front.filter(keep) + seq![of[m as int]] =~= front.filter(keep).push(
                of[m as int],
            ));
        } else {
            assert(front.filter(keep) + Seq::<T>::empty() =~= front.filter(keep));
        }
    } else {
        assert(of.take(0) =~= Seq::<T>::empty());
    }
}

/// At most `n` of them, from the start.
pub open spec fn first<A>(s: Seq<A>, n: nat) -> Seq<A> {
    if n < s.len() {
        s.take(n as int)
    } else {
        s
    }
}

/// The first of the first is the first of the fewer, and past the end is all.
pub proof fn lemma_first<A>(s: Seq<A>, a: nat, b: nat)
    ensures
        first(first(s, a), b) == first(
            s,
            if a < b {
                a
            } else {
                b
            },
        ),
        s.len() <= a ==> first(s, a) == s,
{
    let c = if a < b {
        a
    } else {
        b
    };
    if a < s.len() {
        if b < a {
            assert(s.take(a as int).take(b as int) =~= s.take(b as int));
        } else {
            assert(first(first(s, a), b) =~= first(s, c));
        }
    }
}

/// How many pass.
pub open spec fn count<A>(s: Seq<A>, f: spec_fn(A) -> bool) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), f) + if f(s.last()) {
            1nat
        } else {
            0nat
        }
    }
}

/// How many pass is how many are kept.
pub proof fn lemma_count<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    ensures
        count(s, f) == s.filter(f).len(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_count(s.drop_last(), f);
    }
}

} // verus!
