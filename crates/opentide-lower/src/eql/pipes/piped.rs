//! The chain of the nodes of the pipes gives what `meaning::pipes::piped` says of the rows before
//! them: of the events of a query and of its sequences.
//!
//! Only ghost code: a normal build has none of it.
use super::given::{Does, between, chained, links};
use super::kept::is_kept_toward;
use super::link::sorts_for;
use super::model::{lemma_states_len, lemma_states_prefix, states};
use super::order::{by_toward, order_toward};
use super::rows::{is_after_toward, node_rows, skipped};
use super::settle::lemma_settled;
use super::{Rows, Step};
use crate::eql::Context;
use crate::eql::meaning::pipes::{
    Clock, asked_all, asked_rows, in_order, kept, lemma_run_after, piped, run, unplaced,
};
use crate::eql::nodes::{tie_column, time_column, time_field};
use crate::told::first_in;
use crate::told::rows::is_sorted;
use opentide_eql::reading::Pipe;
use opentide_semantics::env::{Env, Fate, Stop, Table, is_order};
use opentide_semantics::meaning::World;
use vstd::prelude::*;

verus! {

/// The fields that order a request's events.
pub(in crate::eql) open(in crate::eql) spec fn clock_of(context: Context<'_>) -> Clock {
    Clock {
        time: time_field(context),
        tie: match context.tiebreaker {
            Some(name) => Some(name@),
            None => None,
        },
    }
}

/// The request as the nodes of the pipes read it: of sequences, a row has one column that says
/// where it stands, `last`, and nothing that breaks ties.
pub(in crate::eql) open(in crate::eql) spec fn sorting(of: Rows, context: Context<'_>) -> Context<
    '_,
> {
    if of is Sequences {
        Context { timestamp: Some("last"), tiebreaker: None, ..context }
    } else {
        context
    }
}

/// It names the columns that the meaning orders rows by.
pub(in crate::eql) proof fn lemma_sorting(of: Rows, context: Context<'_>)
    ensures
        sorts_for(sorting(of, context), clock_of(context), of.found()),
{
    reveal_strlit("last");
    reveal_strlit("@timestamp");
    assert("last"@[0] == 'l');
    assert("@timestamp"@[0] == '@');
}

/// Of sequences the order of a `keep` is that of `last`, one way.
pub(in crate::eql) proof fn lemma_last(of: Rows, context: Context<'_>, latest: bool)
    ensures
        of is Sequences ==> order_toward(sorting(of, context), latest) == seq![
            by_toward("last"@, latest),
        ],
{
    lemma_sorting(of, context);
}

/// What the pipes do to the rows before them. Of events it is said of rows that have no column
/// `$place`, as no event has, unless every pipe is asked.
pub(in crate::eql) open(in crate::eql) spec fn piping(
    context: Context<'_>,
    of: Rows,
    pipes: Seq<Pipe>,
) -> Does {
    |w: World, before: Fate<Table>, after: Fate<Table>|
        match before {
            Err(stop) => after == Err::<Table, Stop>(stop),
            Ok(rows) => of is Sequences || of is Unsure || unplaced(rows) ==> piped(
                w.env,
                clock_of(context),
                of.found(),
                pipes,
                rows,
                after,
            ),
        }
}

/// A stop of the rows before the pipes is one of all of them.
proof fn lemma_stops(
    context: Context<'_>,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    k: nat,
    w: World,
    all: Seq<Fate<Table>>,
    stop: Stop,
    n: nat,
)
    requires
        between(context, pipes, steps, k, w, all),
        all[0] == Err::<Table, Stop>(stop),
        n <= k,
    ensures
        all[n as int] == Err::<Table, Stop>(stop),
    decreases n,
{
    if n > 0 {
        lemma_stops(context, pipes, steps, k, w, all, stop, (n - 1) as nat);
        let j = n - 1;
        assert(links(context, pipes[j], steps[j])(w, all[j], all[j + 1]));
    }
}

/// A node that keeps or skips rows gives rows of its input, so none with a new column.
proof fn lemma_unplaced(s: Step, context: Context<'_>, rin: Table, rout: Table)
    requires
        unplaced(rin),
        node_rows(s, context, rin, rout),
    ensures
        unplaced(rout),
{
    assert forall|i: int| 0 <= i < rout.len() implies exists|k: int|
        0 <= k < rin.len() && #[trigger] rout[i] == rin[k] by {
        match s {
            Step::Keep { count, latest } => {
                let found = choose|found: Seq<int>| #[trigger]
                    is_order(found, rin.len()) && rout == first_in(rin, found, count as nat);
                assert(0 <= found[i] < rin.len());
                assert(rout[i] == rin[found[i]]);
            },
            Step::After { skip, latest } => {
                let s = skipped(skip, rin.len());
                let (found, which) = choose|found: Seq<int>, which: Seq<int>|
                    #![trigger is_order(found, rin.len()), is_order(which, (rin.len() - s) as nat)]
                    is_order(found, rin.len()) && is_order(which, (rin.len() - s) as nat) && rout
                        == Seq::new((rin.len() - s) as nat, |i: int| rin[found[s + which[i]]]);
                assert(0 <= which[i] < rin.len() - s);
                assert(0 <= found[s + which[i]] < rin.len());
                assert(rout[i] == rin[found[s + which[i]]]);
            },
            Step::Box => {},
        }
    }
    assert forall|i: int, k: int| 0 <= i < rout.len() && 0 <= k < rout[i].row.len() implies (
    #[trigger] rout[i].row[k]).0 != "$place"@ by {
        let m = choose|m: int| 0 <= m < rin.len() && #[trigger] rout[i] == rin[m];
        assert(rin[m].row[k].0 != "$place"@);
    }
}

/// The nodes of the first pipes, which are computed, give rows, each node what its step says.
proof fn lemma_computed(
    context: Context<'_>,
    of: Rows,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    k: nat,
    w: World,
    all: Seq<Fate<Table>>,
    n: nat,
)
    requires
        between(context, pipes, steps, k, w, all),
        all[0] is Ok,
        of is Sequences || unplaced(all[0]->Ok_0),
        n <= k,
        forall|j: int| 0 <= j < n ==> !((#[trigger] steps[j]) is Box),
        of is Sequences ==> forall|j: int| 0 <= j < n ==> (#[trigger] steps[j]) is Keep,
    ensures
        forall|j: int| 0 <= j <= n ==> (#[trigger] all[j]) is Ok,
        of is Sequences || unplaced(all[n as int]->Ok_0),
        forall|j: int|
            0 <= j < n ==> #[trigger] node_rows(steps[j], context, all[j]->Ok_0, all[j + 1]->Ok_0),
    decreases n,
{
    if n > 0 {
        lemma_computed(context, of, pipes, steps, k, w, all, (n - 1) as nat);
        let j = n - 1;
        assert(links(context, pipes[j], steps[j])(w, all[j], all[j + 1]));
        assert(node_rows(steps[j], context, all[j]->Ok_0, all[j + 1]->Ok_0));
        if !(of is Sequences) {
            lemma_unplaced(steps[j], context, all[j]->Ok_0, all[j + 1]->Ok_0);
        }
    }
}

/// What is asked of some rows is asked of the same rows in another order.
proof fn lemma_asked_alike(
    env: Env,
    pipes: Seq<Pipe>,
    rows: Table,
    other: Table,
    after: Fate<Table>,
)
    requires
        rows.to_multiset() == other.to_multiset(),
        asked_all(env, pipes, rows, after),
    ensures
        asked_all(env, pipes, other, after),
{
    if pipes.len() > 0 {
        let mid = choose|mid: Fate<Table>|
            #![trigger asked_rows(env, pipes[0], rows, mid)]
            asked_rows(env, pipes[0], rows, mid) && match mid {
                Err(stop) => after == Err::<Table, _>(stop),
                Ok(rows) => asked_all(env, pipes.drop_first(), rows, after),
            };
        assert(asked_rows(env, pipes[0], other, mid));
    }
}

/// The nodes of the pipes from the `n`th on, which are all asked, give what the engine says of
/// each in turn.
proof fn lemma_asked_rest(
    context: Context<'_>,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    w: World,
    all: Seq<Fate<Table>>,
    n: nat,
)
    requires
        between(context, pipes, steps, pipes.len(), w, all),
        n <= pipes.len(),
        all[n as int] is Ok,
        forall|j: int| n <= j < pipes.len() ==> (#[trigger] steps[j]) is Box,
    ensures
        asked_all(w.env, pipes.skip(n as int), all[n as int]->Ok_0, all[pipes.len() as int]),
    decreases pipes.len() - n,
{
    let rest = pipes.skip(n as int);
    if n < pipes.len() {
        let i = n as int;
        assert(links(context, pipes[i], steps[i])(w, all[i], all[i + 1]));
        assert(rest[0] == pipes[i]);
        assert(rest.drop_first() =~= pipes.skip(i + 1));
        assert(asked_rows(w.env, rest[0], all[i]->Ok_0, all[i + 1]));
        match all[i + 1] {
            Err(stop) => {
                lemma_stopped_rest(context, pipes, steps, w, all, stop, n + 1, pipes.len());
            },
            Ok(rows) => {
                lemma_asked_rest(context, pipes, steps, w, all, n + 1);
            },
        }
    }
}

/// A stop between the pipes is one of all after it.
proof fn lemma_stopped_rest(
    context: Context<'_>,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    w: World,
    all: Seq<Fate<Table>>,
    stop: Stop,
    from: nat,
    n: nat,
)
    requires
        between(context, pipes, steps, pipes.len(), w, all),
        from <= n <= pipes.len(),
        all[from as int] == Err::<Table, Stop>(stop),
    ensures
        all[n as int] == Err::<Table, Stop>(stop),
    decreases n - from,
{
    if from < n {
        lemma_stopped_rest(context, pipes, steps, w, all, stop, from, (n - 1) as nat);
        let j = n - 1;
        assert(links(context, pipes[j], steps[j])(w, all[j], all[j + 1]));
    }
}

/// Of sequences every step that is computed is a `keep`.
pub(in crate::eql) proof fn lemma_sequences_keep(pipes: Seq<Pipe>, k: nat)
    ensures
        forall|j: int|
            0 <= j < k ==> !((#[trigger] states(Rows::Sequences, pipes, k).0[j]) is After),
        states(Rows::Sequences, pipes, k).0.len() == k,
    decreases k,
{
    if k > 0 {
        lemma_sequences_keep(pipes, (k - 1) as nat);
        let before = states(Rows::Sequences, pipes, (k - 1) as nat).0;
        let after = states(Rows::Sequences, pipes, k).0;
        assert forall|j: int| 0 <= j < k implies !((#[trigger] after[j]) is After) by {
            if j < k - 1 {
                assert(after[j] == before[j]);
            }
        }
    }
}

/// The nodes that `decide` says, one after another, do what the pipes mean.
pub(in crate::eql) proof fn lemma_piping(context: Context<'_>, of: Rows, pipes: Seq<Pipe>)
    requires
        forall|i: int|
            0 <= i < pipes.len() ==> ((#[trigger] states(of, pipes, pipes.len()).0[i]) is Box <==> i
                >= run(of.found(), pipes)),
    ensures
        forall|w: World, a: Fate<Table>, b: Fate<Table>| #[trigger]
            chained(sorting(of, context), pipes, states(of, pipes, pipes.len()).0, pipes.len())(
                w,
                a,
                b,
            ) ==> piping(context, of, pipes)(w, a, b),
{
    let steps = states(of, pipes, pipes.len()).0;
    let by = sorting(of, context);
    let n = pipes.len();
    assert forall|w: World, a: Fate<Table>, b: Fate<Table>| #[trigger]
        chained(by, pipes, steps, n)(w, a, b) implies piping(context, of, pipes)(w, a, b) by {
        let all = choose|all: Seq<Fate<Table>>| #[trigger]
            between(by, pipes, steps, n, w, all) && all[0] == a && all[n as int] == b;
        match a {
            Err(stop) => {
                lemma_stops(by, pipes, steps, n, w, all, stop, n);
            },
            Ok(before) => {
                if of is Sequences || of is Unsure || unplaced(before) {
                    lemma_piped(context, of, pipes, steps, w, all, before);
                }
            },
        }
    }
}

/// The same of one run in which the rows before the pipes are there.
proof fn lemma_piped(
    context: Context<'_>,
    of: Rows,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    w: World,
    all: Seq<Fate<Table>>,
    before: Table,
)
    requires
        steps == states(of, pipes, pipes.len()).0,
        between(sorting(of, context), pipes, steps, pipes.len(), w, all),
        all[0] == Ok::<Table, Stop>(before),
        of is Sequences || of is Unsure || unplaced(before),
        forall|i: int|
            0 <= i < pipes.len() ==> ((#[trigger] steps[i]) is Box <==> i >= run(
                of.found(),
                pipes,
            )),
    ensures
        piped(w.env, clock_of(context), of.found(), pipes, before, all[pipes.len() as int]),
{
    let by = sorting(of, context);
    let clock = clock_of(context);
    let found = of.found();
    let r = run(found, pipes);
    let n = pipes.len();
    lemma_run_after(found, None, false, pipes);
    if of is Sequences {
        lemma_sequences_keep(pipes, n);
    }
    if r > 0 {
        lemma_computed(by, of, pipes, steps, n, w, all, r);
    }
    lemma_asked_rest(by, pipes, steps, w, all, r);
    let end = all[n as int];
    if r == 0 {
        assert(pipes.skip(0) =~= pipes);
    } else {
        let rs = Seq::new(r + 1, |j: int| all[j]->Ok_0);
        lemma_states_prefix(of, pipes, r, n);
        lemma_states_len(of, pipes, n);
        assert forall|j: int| 0 <= j < r implies #[trigger] node_rows(
            states(of, pipes, r).0[j],
            by,
            rs[j],
            rs[j + 1],
        ) by {
            assert(steps.take(r as int) == states(of, pipes, r).0);
            assert(steps.take(r as int)[j] == steps[j]);
            assert(node_rows(steps[j], by, all[j]->Ok_0, all[j + 1]->Ok_0));
        }
        lemma_sorting(of, context);
        lemma_settled(of, pipes, clock, by, before, rs);
        let order = choose|order: Seq<int>|
            #![trigger in_order(clock, found, before, order)]
            in_order(clock, found, before, order) && rs[r as int].to_multiset() =~= kept(
                found,
                pipes.take(r as int),
                before,
                order,
            ).to_multiset();
        lemma_asked_alike(
            w.env,
            pipes.skip(r as int),
            rs[r as int],
            kept(found, pipes.take(r as int), before, order),
            end,
        );
    }
}

} // verus!
