//! What the nodes of the pipes give, as the rows of the input in some order: each table that a
//! node gives is the rows of the input that a sequence of their places names, and each node is
//! what `segment::node_gives` says of those places.
//!
//! Only ghost code: a normal build has none of it.
use super::Step;
use super::chain::places;
use super::kept::{is_kept_toward, toward_values, toward_ways};
use super::link::{lemma_may_stand_flip, may_stand};
use super::model::{greater, lesser};
use super::segment::{arranges, flipped, node_gives, sorted_by};
use crate::eql::Context;
use crate::told::first_in;
use crate::told::rows::is_sorted;
use opentide_semantics::env::{Table, is_order};
use vstd::prelude::*;

verus! {

/// The rows of a table at some places.
pub(in crate::eql) open(in crate::eql) spec fn rows_at(before: Table, places: Seq<int>) -> Table {
    places.map_values(|i: int| before[i])
}

/// Places that stand for rows of a table, each once.
pub(in crate::eql) open(in crate::eql) spec fn are_places(places: Seq<int>, n: nat) -> bool {
    &&& places.no_duplicates()
    &&& forall|i: int| 0 <= i < places.len() ==> 0 <= #[trigger] places[i] < n
}

/// An order holds each number below its length.
pub(in crate::eql) proof fn lemma_order_total(p: Seq<int>, n: nat)
    requires
        is_order(p, n),
    ensures
        forall|j: int| #[trigger] p.contains(j) <==> 0 <= j < n,
{
    assert forall|i: int, j: int| 0 <= i < p.len() && 0 <= j < p.len() && i != j implies p[i]
        != p[j] by {
        if i < j {
            assert(p[i] != p[j]);
        } else {
            assert(p[j] != p[i]);
        }
    }
    p.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(p.to_set().subset_of(all)) by {
        assert forall|x: int| #[trigger] p.to_set().contains(x) implies all.contains(x) by {
            let i = choose|i: int| 0 <= i < p.len() && p[i] == x;
            assert(0 <= p[i] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(p.to_set(), all);
    assert forall|j: int| #[trigger] p.contains(j) <==> 0 <= j < n by {
        assert(p.contains(j) <==> p.to_set().contains(j));
        assert(all.contains(j) <==> 0 <= j < n);
    }
}

/// The places of the rows that an order names are an arrangement of those places, and sorted by
/// what the rows may stand before where the rows are.
pub(in crate::eql) proof fn lemma_found_places(
    before: Table,
    cur: Seq<int>,
    rin: Table,
    found: Seq<int>,
    context: Context<'_>,
    latest: bool,
)
    requires
        are_places(cur, before.len()),
        rin == rows_at(before, cur),
        is_order(found, rin.len()),
        is_sorted(rin, found, toward_ways(context, latest), toward_values(context)),
    ensures
        ({
            let t = Seq::new(found.len(), |i: int| cur[found[i]]);
            &&& are_places(t, before.len())
            &&& arranges(t, cur)
            &&& sorted_by(t, may_stand(before, context, latest))
        }),
{
    lemma_order_total(found, rin.len());
    let t = Seq::new(found.len(), |i: int| cur[found[i]]);
    assert forall|i: int, k: int| 0 <= i < k < t.len() implies #[trigger] t[i]
        != #[trigger] t[k] by {
        assert(found[i] != found[k]);
    }
    assert forall|x: int| t.contains(x) <==> cur.contains(x) by {
        if t.contains(x) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
            assert(cur[found[i]] == x);
        }
        if cur.contains(x) {
            let p = choose|p: int| 0 <= p < cur.len() && cur[p] == x;
            assert(found.contains(p));
            let i = choose|i: int| 0 <= i < found.len() && found[i] == p;
            assert(t[i] == x);
        }
    }
    lemma_found_sorted(before, cur, rin, found, context, latest);
}

/// The second half of `lemma_found_places`: the places are sorted.
proof fn lemma_found_sorted(
    before: Table,
    cur: Seq<int>,
    rin: Table,
    found: Seq<int>,
    context: Context<'_>,
    latest: bool,
)
    requires
        rin == rows_at(before, cur),
        is_order(found, rin.len()),
        is_sorted(rin, found, toward_ways(context, latest), toward_values(context)),
    ensures
        sorted_by(
            Seq::new(found.len(), |i: int| cur[found[i]]),
            may_stand(before, context, latest),
        ),
{
    let t = Seq::new(found.len(), |i: int| cur[found[i]]);
    let ok = may_stand(before, context, latest);
    assert forall|p: int, q: int| 0 <= p < q < t.len() implies #[trigger] ok(t[p], t[q]) by {
        assert(rin[found[p]] == before[cur[found[p]]]);
        assert(rin[found[q]] == before[cur[found[q]]]);
    }
}

/// A `keep` that is `is_kept_toward` of the rows at some places gives the rows at some places that
/// are what the step `Keep` says of them.
pub(in crate::eql) proof fn lemma_keep_rows(
    before: Table,
    cur: Seq<int>,
    rin: Table,
    rout: Table,
    context: Context<'_>,
    latest: bool,
    front: bool,
    count: u32,
)
    requires
        are_places(cur, before.len()),
        rin == rows_at(before, cur),
        is_kept_toward(rin, rout, context, latest, count as nat),
    ensures
        exists|next: Seq<int>|
            #![trigger rows_at(before, next)]
            are_places(next, before.len()) && rout == rows_at(before, next) && node_gives(
                Step::Keep { count, latest },
                front,
                cur,
                next,
                may_stand(before, context, front),
            ),
{
    let found = choose|found: Seq<int>|
        is_order(found, rin.len()) && is_sorted(
            rin,
            found,
            toward_ways(context, latest),
            toward_values(context),
        ) && rout == first_in(rin, found, count as nat);
    lemma_found_places(before, cur, rin, found, context, latest);
    let t = Seq::new(found.len(), |i: int| cur[found[i]]);
    let m = cur.len() as int;
    let c = lesser(greater(count as int, 0), m);
    let next = t.take(c);
    assert(rout =~= rows_at(before, next)) by {
        assert forall|i: int| 0 <= i < next.len() implies rout[i] == before[next[i]] by {
            assert(rin[found[i]] == before[cur[found[i]]]);
        }
    }
    assert(are_places(next, before.len()));
    assert(next == t.take(lesser(greater(count as int, 0), cur.len() as int)));
    if latest != front {
        lemma_may_stand_flip(before, context, front);
        assert(may_stand(before, context, latest) == flipped(may_stand(before, context, front)));
    }
    assert(arranges(t, cur) && sorted_by(
        t,
        if latest == front {
            may_stand(before, context, front)
        } else {
            flipped(may_stand(before, context, front))
        },
    ));
}

/// The places a node that skips places skips: the first `skip`, or all there are.
pub(in crate::eql) open(in crate::eql) spec fn skipped(skip: u32, len: nat) -> int {
    lesser(greater(skip as int, 0), len as int)
}

/// Whether a table is what a node that skips places gives of the rows of its input: each row
/// of the input but the first `skip` of one order of them that is sorted, in an order of its own.
pub(in crate::eql) open(in crate::eql) spec fn is_after_toward(
    rin: Table,
    out: Table,
    context: Context<'_>,
    latest: bool,
    skip: u32,
) -> bool {
    let s = skipped(skip, rin.len());
    exists|found: Seq<int>, which: Seq<int>|
        #![trigger is_order(found, rin.len()), is_order(which, (rin.len() - s) as nat)]
        is_order(found, rin.len()) && is_sorted(
            rin,
            found,
            toward_ways(context, latest),
            toward_values(context),
        ) && is_order(which, (rin.len() - s) as nat) && out == Seq::new(
            (rin.len() - s) as nat,
            |i: int| rin[found[s + which[i]]],
        )
}

/// What a step needs of the rows it is given and the rows it gives.
pub(in crate::eql) open(in crate::eql) spec fn node_rows(
    s: Step,
    context: Context<'_>,
    rin: Table,
    rout: Table,
) -> bool {
    match s {
        Step::Keep { count, latest } => is_kept_toward(rin, rout, context, latest, count as nat),
        Step::After { skip, latest } => is_after_toward(rin, rout, context, latest, skip),
        Step::Box => false,
    }
}

/// A node that skips places gives the rows at some places that are what the step `After` says.
pub(in crate::eql) proof fn lemma_after_rows(
    before: Table,
    cur: Seq<int>,
    rin: Table,
    rout: Table,
    context: Context<'_>,
    latest: bool,
    front: bool,
    skip: u32,
)
    requires
        latest == front,
        are_places(cur, before.len()),
        rin == rows_at(before, cur),
        is_after_toward(rin, rout, context, latest, skip),
    ensures
        exists|next: Seq<int>|
            #![trigger rows_at(before, next)]
            are_places(next, before.len()) && rout == rows_at(before, next) && node_gives(
                Step::After { skip, latest },
                front,
                cur,
                next,
                may_stand(before, context, front),
            ),
{
    let s = skipped(skip, rin.len());
    let (found, which) = choose|found: Seq<int>, which: Seq<int>|
        #![trigger is_order(found, rin.len()), is_order(which, (rin.len() - s) as nat)]
        is_order(found, rin.len()) && is_sorted(
            rin,
            found,
            toward_ways(context, latest),
            toward_values(context),
        ) && is_order(which, (rin.len() - s) as nat) && rout == Seq::new(
            (rin.len() - s) as nat,
            |i: int| rin[found[s + which[i]]],
        );
    lemma_found_places(before, cur, rin, found, context, latest);
    lemma_order_total(which, (rin.len() - s) as nat);
    let t = Seq::new(found.len(), |i: int| cur[found[i]]);
    let rest = t.skip(s);
    let next = Seq::new(which.len(), |i: int| rest[which[i]]);
    assert(rest.no_duplicates());
    assert forall|i: int, k: int| 0 <= i < k < next.len() implies #[trigger] next[i]
        != #[trigger] next[k] by {
        assert(which[i] != which[k]);
    }
    assert forall|x: int| next.contains(x) <==> rest.contains(x) by {
        if next.contains(x) {
            let i = choose|i: int| 0 <= i < next.len() && next[i] == x;
            assert(rest[which[i]] == x);
        }
        if rest.contains(x) {
            let p = choose|p: int| 0 <= p < rest.len() && rest[p] == x;
            assert(which.contains(p));
            let i = choose|i: int| 0 <= i < which.len() && which[i] == p;
            assert(next[i] == x);
        }
    }
    assert(rout =~= rows_at(before, next)) by {
        assert forall|i: int| 0 <= i < next.len() implies rout[i] == before[next[i]] by {
            assert(rin[found[s + which[i]]] == before[cur[found[s + which[i]]]]);
            assert(rest[which[i]] == t[s + which[i]]);
        }
    }
    assert(are_places(next, before.len())) by {
        assert forall|i: int| 0 <= i < next.len() implies 0 <= #[trigger] next[i]
            < before.len() by {
            assert(rest[which[i]] == t[s + which[i]]);
        }
    }
    assert(arranges(next, t.skip(lesser(greater(skip as int, 0), cur.len() as int))));
}

/// The tables of a chain of nodes are the rows of the input at some places, and the nodes are what
/// the steps say of those places.
pub(in crate::eql) proof fn lemma_nodes(
    before: Table,
    steps: Seq<Step>,
    front: bool,
    context: Context<'_>,
    rs: Seq<Table>,
    k: nat,
)
    requires
        k <= steps.len(),
        rs.len() == steps.len() + 1,
        rs[0] == before,
        forall|j: int|
            0 <= j < steps.len() ==> #[trigger] node_rows(steps[j], context, rs[j], rs[j + 1]),
        forall|j: int|
            0 <= j < steps.len() ==> (#[trigger] steps[j] matches Step::After { latest, .. }
                ==> latest == front),
    ensures
        exists|curs: Seq<Seq<int>>|
            #![trigger curs.len()]
            curs.len() == k + 1 && curs[0] == places(before.len()) && (forall|j: int|
                0 <= j <= k ==> are_places(#[trigger] curs[j], before.len()) && rs[j] == rows_at(
                    before,
                    curs[j],
                )) && (forall|j: int|
                0 <= j < k ==> #[trigger] node_gives(
                    steps[j],
                    front,
                    curs[j],
                    curs[j + 1],
                    may_stand(before, context, front),
                )),
    decreases k,
{
    if k == 0 {
        let curs = seq![places(before.len())];
        let start = places(before.len());
        assert(rows_at(before, start) =~= before);
        assert(start.no_duplicates());
        assert(are_places(start, before.len()));
        assert(curs.len() == k + 1);
        assert(curs[0] == start);
        assert forall|j: int| 0 <= j <= k implies are_places(#[trigger] curs[j], before.len())
            && rs[j] == rows_at(before, curs[j]) by {
            assert(j == 0);
        }
        assert forall|j: int| 0 <= j < k implies #[trigger] node_gives(
            steps[j],
            front,
            curs[j],
            curs[j + 1],
            may_stand(before, context, front),
        ) by {}
    } else {
        lemma_nodes(before, steps, front, context, rs, (k - 1) as nat);
        let curs = choose|curs: Seq<Seq<int>>|
            curs.len() == k && curs[0] == places(before.len()) && (forall|j: int|
                0 <= j <= k - 1 ==> are_places(#[trigger] curs[j], before.len()) && rs[j]
                    == rows_at(before, curs[j])) && (forall|j: int|
                0 <= j < k - 1 ==> #[trigger] node_gives(
                    steps[j],
                    front,
                    curs[j],
                    curs[j + 1],
                    may_stand(before, context, front),
                ));
        let j = (k - 1) as int;
        let cur = curs[j];
        assert(node_rows(steps[j], context, rs[j], rs[j + 1]));
        match steps[j] {
            Step::Keep { count, latest } => {
                lemma_keep_rows(before, cur, rs[j], rs[j + 1], context, latest, front, count);
            },
            Step::After { skip, latest } => {
                lemma_after_rows(before, cur, rs[j], rs[j + 1], context, latest, front, skip);
            },
            Step::Box => {},
        }
        let next = choose|next: Seq<int>|
            are_places(next, before.len()) && rs[j + 1] == rows_at(before, next) && node_gives(
                steps[j],
                front,
                cur,
                next,
                may_stand(before, context, front),
            );
        let more = curs.push(next);
        assert(more.len() == k + 1);
        assert forall|i: int| 0 <= i <= k implies are_places(#[trigger] more[i], before.len())
            && rs[i] == rows_at(before, more[i]) by {
            if i < k {
                assert(more[i] == curs[i]);
            }
        }
        assert forall|i: int| 0 <= i < k implies #[trigger] node_gives(
            steps[i],
            front,
            more[i],
            more[i + 1],
            may_stand(before, context, front),
        ) by {
            if i < k - 1 {
                assert(more[i] == curs[i]);
                assert(more[i + 1] == curs[i + 1]);
            }
        }
    }
}

} // verus!
