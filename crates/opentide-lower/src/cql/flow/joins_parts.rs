//! Words about sequences that [`joins_pairs`](super::joins_pairs) needs: what a filter
//! keeps as places, what several parts give one after another, and the order that any
//! rows can stand in.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::joins::places;
#[cfg(verus_keep_ghost)]
use super::{By, all_alike, an_order, in_turn};
#[cfg(verus_keep_ghost)]
use crate::told::orders::run_on;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::lemma_sorted_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, turned};
use vstd::prelude::*;

verus! {

/// The places that are taken are below the number, each once, and every taken one is
/// there.
pub(in crate::cql) proof fn lemma_places(n: nat, has: spec_fn(int) -> bool)
    ensures
        forall|m: int|
            0 <= m < places(n, has).len() ==> 0 <= #[trigger] places(n, has)[m] < n && has(
                places(n, has)[m],
            ),
        places(n, has).no_duplicates(),
        forall|i: int| 0 <= i < n && #[trigger] has(i) ==> places(n, has).contains(i),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_places(k, has);
        let less = places(k, has);
        let all = places(n, has);
        if has(n - 1) {
            assert(all == less.push(n - 1));
            assert forall|i: int| 0 <= i < n && #[trigger] has(i) implies all.contains(i) by {
                if i < n - 1 {
                    let m = choose|m: int| 0 <= m < less.len() && less[m] == i;
                    assert(all[m] == i);
                } else {
                    assert(all[less.len() as int] == i);
                }
            }
        } else {
            assert(all == less);
        }
    }
}

/// A filter keeps the elements at the places that pass.
pub(in crate::cql) proof fn lemma_filter_places<A>(
    of: Seq<A>,
    passes: spec_fn(A) -> bool,
    has: spec_fn(int) -> bool,
)
    requires
        forall|i: int| 0 <= i < of.len() ==> #[trigger] has(i) == passes(of[i]),
    ensures
        of.filter(passes) == places(of.len(), has).map_values(|i: int| of[i]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() == 0 {
        assert(of.filter(passes) =~= places(of.len(), has).map_values(|i: int| of[i]));
    } else {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] has(i) == passes(less[i]) by {
            assert(less[i] == of[i]);
        }
        lemma_filter_places(less, passes, has);
        lemma_places(less.len(), has);
        let at = places(less.len(), has);
        assert(at.map_values(|i: int| less[i]) =~= at.map_values(|i: int| of[i]));
        assert(has(of.len() - 1) == passes(of.last()));
        if passes(of.last()) {
            assert(at.push(of.len() - 1).map_values(|i: int| of[i]) =~= at.map_values(
                |i: int| of[i],
            ).push(of.last()));
        }
        assert(of.filter(passes) =~= places(of.len(), has).map_values(|i: int| of[i]));
    }
}

/// Parts one after another are the same, taken from either end.
pub(in crate::cql) proof fn lemma_flatten_runs<A>(of: Seq<Seq<A>>)
    ensures
        of.flatten() == run_on(of),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= run_on(of));
    } else {
        let less = of.drop_last();
        lemma_flatten_runs(less);
        less.lemma_flatten_push(of.last());
        assert(less.push(of.last()) =~= of);
    }
}

/// Events that are alike part by part are alike one after another.
pub(in crate::cql) proof fn lemma_runs_alike(
    made: Seq<Events>,
    parts: Seq<Table>,
    ev: spec_fn(Tuple) -> Event,
)
    requires
        made.len() == parts.len(),
        forall|i: int|
            0 <= i < made.len() ==> all_alike(#[trigger] made[i], parts[i].map_values(ev)),
    ensures
        all_alike(run_on(made), run_on(parts).map_values(ev)),
    decreases made.len(),
{
    if made.len() > 0 {
        let (m, p) = (made.drop_last(), parts.drop_last());
        assert forall|i: int| 0 <= i < m.len() implies all_alike(
            #[trigger] m[i],
            p[i].map_values(ev),
        ) by {
            assert(m[i] == made[i] && p[i] == parts[i]);
        }
        lemma_runs_alike(m, p, ev);
        assert(all_alike(made[made.len() - 1], parts[made.len() - 1].map_values(ev)));
        assert(run_on(parts).map_values(ev) =~= run_on(p).map_values(ev) + parts.last().map_values(
            ev,
        ));
    }
}

/// What holds of each element of each part holds of each element of them all.
pub(in crate::cql) proof fn lemma_runs_hold<A>(of: Seq<Seq<A>>, holds: spec_fn(A) -> bool)
    requires
        forall|i: int, k: int|
            0 <= i < of.len() && 0 <= k < of[i].len() ==> holds(#[trigger] of[i][k]),
    ensures
        forall|m: int| 0 <= m < run_on(of).len() ==> holds(#[trigger] run_on(of)[m]),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int, k: int| 0 <= i < less.len() && 0 <= k < less[i].len() implies holds(
            #[trigger] less[i][k],
        ) by {
            assert(less[i] == of[i]);
        }
        lemma_runs_hold(less, holds);
        assert forall|m: int| 0 <= m < run_on(of).len() implies holds(#[trigger] run_on(of)[m]) by {
            if m < run_on(less).len() {
                assert(run_on(of)[m] == run_on(less)[m]);
            } else {
                let k = m - run_on(less).len();
                assert(run_on(of)[m] == of[of.len() - 1][k]);
            }
        }
    }
}

/// Two parts at each place are, as often, all the first ones and all the second ones.
pub(in crate::cql) proof fn lemma_runs_zipped<A>(a: Seq<Seq<A>>, b: Seq<Seq<A>>, c: Seq<Seq<A>>)
    requires
        a.len() == b.len(),
        a.len() == c.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] c[i] == a[i] + b[i],
    ensures
        run_on(c).to_multiset() == (run_on(a) + run_on(b)).to_multiset(),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if a.len() == 0 {
        assert(run_on(c) =~= run_on(a) + run_on(b));
    } else {
        let (x, y, z) = (a.drop_last(), b.drop_last(), c.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] z[i] == x[i] + y[i] by {
            assert(z[i] == c[i] && x[i] == a[i] && y[i] == b[i]);
        }
        lemma_runs_zipped(x, y, z);
        assert(c[a.len() - 1] == a[a.len() - 1] + b[a.len() - 1]);
        vstd::seq_lib::lemma_multiset_commutative(run_on(z), a.last() + b.last());
        vstd::seq_lib::lemma_multiset_commutative(a.last(), b.last());
        vstd::seq_lib::lemma_multiset_commutative(run_on(x), run_on(y));
        vstd::seq_lib::lemma_multiset_commutative(run_on(x), a.last());
        vstd::seq_lib::lemma_multiset_commutative(run_on(y), b.last());
        vstd::seq_lib::lemma_multiset_commutative(run_on(a), run_on(b));
        assert(run_on(c).to_multiset() =~= (run_on(a) + run_on(b)).to_multiset());
    }
}

/// A filter is the elements that pass, each as a part of one.
pub(in crate::cql) proof fn lemma_filter_runs<A>(
    of: Seq<A>,
    passes: spec_fn(A) -> bool,
    parts: Seq<Seq<A>>,
)
    requires
        parts.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> #[trigger] parts[i] == if passes(of[i]) {
                seq![of[i]]
            } else {
                Seq::<A>::empty()
            },
    ensures
        of.filter(passes) == run_on(parts),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() == 0 {
        assert(of.filter(passes) =~= run_on(parts));
    } else {
        let (less, fewer) = (of.drop_last(), parts.drop_last());
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] fewer[i] == if passes(
            less[i],
        ) {
            seq![less[i]]
        } else {
            Seq::<A>::empty()
        } by {
            assert(fewer[i] == parts[i] && less[i] == of[i]);
        }
        lemma_filter_runs(less, passes, fewer);
        assert(parts[of.len() - 1] == parts.last());
        assert(of.filter(passes) =~= run_on(parts));
    }
}

/// Any rows can stand in some order that puts none behind one that has to follow it.
pub(in crate::cql) proof fn lemma_has_turn(g: Ground, by: By, rows: Table)
    requires
        an_order(by),
    ensures
        exists|order: Seq<int>| #[trigger] in_turn(g, by, rows, order),
{
    let n = rows.len();
    let cmp = |i: int, j: int|
        if by(g, rows[i].row, rows[j].row) {
            if by(g, rows[j].row, rows[i].row) {
                Order::Tied
            } else {
                Order::Before
            }
        } else {
            Order::After
        };
    let items = Seq::new(n, |i: int| i);
    let of = |i: int| i;
    assert forall|a: int, b: int| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        assert(by(g, rows[a].row, rows[b].row) || by(g, rows[b].row, rows[a].row));
    }
    assert forall|a: int, b: int, c: int|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        assert(by(g, rows[a].row, rows[b].row) && by(g, rows[b].row, rows[c].row));
    }
    lemma_sorted_order(items, cmp, of);
    let order = sorted(items, cmp);
    assert(is_order(order, n)) by {
        assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] order[i] < n by {
            assert(items.contains(order[i]));
        }
        assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] order[i]
            != #[trigger] order[j] by {
            assert(of(order[i]) != of(order[j]));
        }
    }
    assert(in_turn(g, by, rows, order)) by {
        assert forall|i: int, j: int| 0 <= i < j < order.len() implies by(
            g,
            rows[#[trigger] order[i]].row,
            rows[#[trigger] order[j]].row,
        ) by {
            assert(!(cmp(order[i], order[j]) is After));
        }
    }
}

} // verus!
