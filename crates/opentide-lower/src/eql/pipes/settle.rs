//! The rows of the nodes of the first pipes, the computed ones, are what the meaning keeps of the
//! rows before them, as a multiset, for one order of those rows.
//!
//! Only ghost code: a normal build has none of it.
use super::chain::{lemma_chain, places};
use super::link::{lemma_in_order, may_stand};
use super::model::{
    applied, from_latest, lemma_decided, lemma_kept_is_cut, lemma_states, lemma_states_prefix,
    line_of, states,
};
use super::multi::{lemma_taken_multiset, taken_by};
use super::rows::{are_places, lemma_nodes, node_rows, rows_at};
use super::segment::{arranges, node_gives, sorted_by};
use super::{Rows, Step, step_spec};
use crate::eql::Context;
use crate::eql::meaning::column_of;
use crate::eql::meaning::pipes::{Clock, in_order, kept, lemma_run_after, run};
use crate::eql::nodes::{tie_column, time_column};
use opentide_eql::reading::Pipe;
use opentide_semantics::env::{Table, is_order};
use vstd::prelude::*;

verus! {

/// The first pipe's end, which every later step that skips places counts from.
proof fn lemma_front(of: Rows, pipes: Seq<Pipe>, k: nat)
    requires
        !(of is Unsure),
        !(of is Sequences),
        k <= run(of.found(), pipes),
        pipes.len() >= 1,
    ensures
        forall|j: int|
            0 <= j < k ==> (#[trigger] states(of, pipes, k).0[j] matches Step::After { latest, .. }
                ==> latest == from_latest(of, pipes)),
        k >= 1 ==> (states(of, pipes, k).1.first matches Some((end, _)) && end == from_latest(
            of,
            pipes,
        )),
    decreases k,
{
    if k > 0 {
        lemma_front(of, pipes, (k - 1) as nat);
        lemma_states(of, pipes, k);
        lemma_states(of, pipes, (k - 1) as nat);
        reveal_with_fuel(states, 2);
        let (steps0, state0) = states(of, pipes, (k - 1) as nat);
        let (one, next) = step_spec(state0, of, pipes[k - 1]);
        let (steps, state) = states(of, pipes, k);
        assert(steps =~= steps0.push(one));
        assert(!(one is Box));
        assert forall|j: int| 0 <= j < k implies (#[trigger] steps[j] matches Step::After {
            latest,
            ..
        } ==> latest == from_latest(of, pipes)) by {
            if j < k - 1 {
                assert(steps[j] == steps0[j]);
            }
        }
        if k == 1 {
            assert(state0.first is None && state0.kind is None);
            assert(pipes[0] == pipes[k - 1]);
        }
    }
}

/// What the steps leave of rows that are mapped is what they leave of the rows, mapped.
proof fn lemma_applied_map<A, B>(steps: Seq<Step>, front: bool, line: Seq<A>, f: spec_fn(A) -> B)
    ensures
        applied(steps, front, line.map_values(f)) =~= applied(steps, front, line).map_values(f),
    decreases steps.len(),
{
    if steps.len() > 0 {
        lemma_applied_map(steps.drop_last(), front, line, f);
        let before = applied(steps.drop_last(), front, line);
        let mapped = applied(steps.drop_last(), front, line.map_values(f));
        assert(mapped == before.map_values(f));
        match steps.last() {
            Step::Keep { count, latest } => {
                if latest == front {
                    assert(super::model::first_of(mapped, count as int) =~= super::model::first_of(
                        before,
                        count as int,
                    ).map_values(f));
                } else {
                    assert(super::model::last_of(mapped, count as int) =~= super::model::last_of(
                        before,
                        count as int,
                    ).map_values(f));
                }
            },
            Step::After { skip, latest } => {
                if latest == front {
                    assert(super::model::after_of(mapped, skip as int) =~= super::model::after_of(
                        before,
                        skip as int,
                    ).map_values(f));
                } else {
                    assert(super::model::first_of(mapped, mapped.len() - skip as int)
                        =~= super::model::first_of(before, before.len() - skip as int).map_values(
                        f,
                    ));
                }
            },
            Step::Box => {},
        }
    }
}

/// The place in `b` of a number of `a`, where `b` has it.
spec fn place_in(b: Seq<int>, x: int) -> int {
    choose|k: int| 0 <= k < b.len() && b[k] == x
}

/// Numbers that are an arrangement of others are those others at the places of an order.
proof fn lemma_arranges_perm(a: Seq<int>, b: Seq<int>)
    requires
        arranges(a, b),
    ensures
        exists|p: Seq<int>| is_order(p, b.len()) && a =~= taken_by(b, p),
{
    let p = Seq::new(a.len(), |i: int| place_in(b, a[i]));
    assert forall|i: int| 0 <= i < a.len() implies 0 <= #[trigger] p[i] < b.len() && b[p[i]]
        == a[i] by {
        assert(a.contains(a[i]));
        assert(b.contains(a[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < b.len() implies #[trigger] p[i]
        != #[trigger] p[j] by {
        assert(a[i] != a[j]);
    }
    assert(is_order(p, b.len()));
    assert(a =~= taken_by(b, p));
}

/// The rows after the computed pipes are the input's at some places, which are an arrangement of
/// what the steps leave of one line, sorted for the order the first pipe counts from.
proof fn lemma_line(of: Rows, pipes: Seq<Pipe>, context: Context<'_>, before: Table, rs: Seq<Table>)
    requires
        of is Events || of is Everything,
        pipes.len() >= 1,
        run(of.found(), pipes) >= 1,
        rs.len() == run(of.found(), pipes) + 1,
        rs[0] == before,
        forall|j: int|
            0 <= j < run(of.found(), pipes) ==> #[trigger] node_rows(
                states(of, pipes, run(of.found(), pipes)).0[j],
                context,
                rs[j],
                rs[j + 1],
            ),
    ensures
        exists|l: Seq<int>, c: Seq<int>|
            #![trigger rows_at(before, c), is_order(l, before.len())]
            is_order(l, before.len()) && sorted_by(
                l,
                may_stand(before, context, from_latest(of, pipes)),
            ) && rs[run(of.found(), pipes) as int] == rows_at(before, c) && arranges(
                c,
                applied(states(of, pipes, run(of.found(), pipes)).0, from_latest(of, pipes), l),
            ),
{
    let r = run(of.found(), pipes);
    let steps = states(of, pipes, r).0;
    let front = from_latest(of, pipes);
    lemma_states(of, pipes, r);
    lemma_front(of, pipes, r);
    lemma_nodes(before, steps, front, context, rs, r);
    let curs = choose|curs: Seq<Seq<int>>|
        curs.len() == r + 1 && curs[0] == places(before.len()) && (forall|j: int|
            0 <= j <= r ==> are_places(#[trigger] curs[j], before.len()) && rs[j] == rows_at(
                before,
                curs[j],
            )) && (forall|j: int|
            0 <= j < r ==> #[trigger] node_gives(
                steps[j],
                front,
                curs[j],
                curs[j + 1],
                may_stand(before, context, front),
            ));
    let ok = may_stand(before, context, front);
    lemma_chain(steps, front, before.len(), curs, ok, r);
    assert(steps.take(r as int) =~= steps);
    let l = choose|l: Seq<int>|
        is_order(l, before.len()) && sorted_by(l, ok) && arranges(
            curs[r as int],
            applied(steps.take(r as int), front, l),
        );
    assert(rs[r as int] == rows_at(before, curs[r as int]));
    let c = curs[r as int];
    assert(is_order(l, before.len()) && sorted_by(l, ok) && rs[r as int] == rows_at(before, c)
        && arranges(c, applied(steps, front, l)));
}

/// The order of the rows that the meaning says, for a line that the first pipe counts them from.
spec fn order_of(front: bool, l: Seq<int>) -> Seq<int> {
    if front {
        l.reverse()
    } else {
        l
    }
}

/// What the steps leave of a line, as places, are the meaning's kept rows, as a multiset.
proof fn lemma_multiset(of: Rows, pipes: Seq<Pipe>, before: Table, l: Seq<int>, c: Seq<int>)
    requires
        of is Events || of is Everything,
        pipes.len() >= 1,
        run(of.found(), pipes) >= 1,
        is_order(l, before.len()),
        arranges(
            c,
            applied(states(of, pipes, run(of.found(), pipes)).0, from_latest(of, pipes), l),
        ),
    ensures
        rows_at(before, c).to_multiset() =~= kept(
            of.found(),
            pipes.take(run(of.found(), pipes) as int),
            before,
            order_of(from_latest(of, pipes), l),
        ).to_multiset(),
{
    let r = run(of.found(), pipes);
    let steps = states(of, pipes, r).0;
    let front = from_latest(of, pipes);
    lemma_run_after(of.found(), None, false, pipes);
    let taken = pipes.take(r as int);
    assert(taken.len() == r);
    let order = order_of(front, l);
    let line = rows_at(before, l);
    lemma_kept_is_cut(of, taken, before, order);
    assert(line_of(of, taken, before, order) =~= line) by {
        assert(taken[0] == pipes[0]);
        assert(from_latest(of, taken) == front);
    }
    lemma_states_prefix(of, pipes, r, pipes.len());
    lemma_decided(of, pipes, line);
    lemma_applied_map(steps, front, l, |i: int| before[i]);
    let app = applied(steps, front, l);
    lemma_arranges_perm(c, app);
    let p = choose|p: Seq<int>| is_order(p, app.len()) && c =~= taken_by(app, p);
    lemma_taken_multiset(rows_at(before, app), p);
    assert(rows_at(before, c) =~= taken_by(rows_at(before, app), p));
}

/// The rows after the computed pipes are, as a multiset, what the meaning keeps of the rows
/// before them in one order of those rows, which is the order the meaning says rows are in.
pub(in crate::eql) proof fn lemma_settled(
    of: Rows,
    pipes: Seq<Pipe>,
    clock: Clock,
    context: Context<'_>,
    before: Table,
    rs: Seq<Table>,
)
    requires
        of is Events || of is Everything,
        pipes.len() >= 1,
        run(of.found(), pipes) >= 1,
        rs.len() == run(of.found(), pipes) + 1,
        rs[0] == before,
        time_column(context) == column_of(clock.time),
        tie_column(context) == match clock.tie {
            Some(tie) => Some(column_of(tie)),
            None => None::<opentide_semantics::value::Text>,
        },
        forall|j: int|
            0 <= j < run(of.found(), pipes) ==> #[trigger] node_rows(
                states(of, pipes, run(of.found(), pipes)).0[j],
                context,
                rs[j],
                rs[j + 1],
            ),
    ensures
        exists|order: Seq<int>|
            #![trigger in_order(clock, of.found(), before, order)]
            in_order(clock, of.found(), before, order) && rs[run(
                of.found(),
                pipes,
            ) as int].to_multiset() =~= kept(
                of.found(),
                pipes.take(run(of.found(), pipes) as int),
                before,
                order,
            ).to_multiset(),
{
    let r = run(of.found(), pipes);
    let front = from_latest(of, pipes);
    lemma_line(of, pipes, context, before, rs);
    let (l, c) = choose|l: Seq<int>, c: Seq<int>|
        is_order(l, before.len()) && sorted_by(l, may_stand(before, context, front)) && rs[r as int]
            == rows_at(before, c) && arranges(c, applied(states(of, pipes, r).0, front, l));
    lemma_in_order(before, context, clock, of.found(), l, front);
    lemma_multiset(of, pipes, before, l, c);
}

} // verus!
