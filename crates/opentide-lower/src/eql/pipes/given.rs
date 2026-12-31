//! What a plan gives wherever it is read, through the plans that a session puts aside under a
//! name, and what a chain of the nodes of the pipes gives of the rows before them.
//!
//! Only ghost code: a normal build has none of it.
use super::Step;
use super::after::{gives_after, skips_toward};
use super::asked::{asks_pipe, gives_by, texts_of};
use super::kept::{gives_toward, is_kept_toward, keeps_toward};
use super::rows::is_after_toward;
use crate::eql::Context;
use crate::eql::meaning::pipes::{asked_rows, unplaced};
use crate::eql::whole::joined::lemma_reads_ref;
use crate::made::{dressed, lemma_dressed_plan, says_plan};
use crate::session::refers;
use crate::told::rows::lemma_ref_tells;
use opentide_eql::reading::Pipe;
use opentide_semantics::env::{Crumb, Fate, Scope, Stop, Table};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

verus! {

/// The plans that a session has names for.
pub(in crate::eql) type Named = Seq<(Text, formal::Json)>;

/// What may be the table of a plan in a run. It is asked of the run without how many plans may
/// still be followed (`still`), which is nothing of the run's.
pub(in crate::eql) type May = spec_fn(World, Fate<Table>) -> bool;

/// What a step makes of a table in a run.
pub(in crate::eql) type Does = spec_fn(World, Fate<Table>, Fate<Table>) -> bool;

/// A run, as every plan of a module sees it.
pub(in crate::eql) open(in crate::eql) spec fn still(w: World) -> World {
    World { left: 0, ..w }
}

/// Whether a module of the lowering may be read there: it has the plans with a name, evaluates
/// none of them once for all that refer to it, and may follow one more than there are.
pub(in crate::eql) open(in crate::eql) spec fn is_read(w: World, at: Scope, named: Named) -> bool {
    &&& admits(w.module, w.env)
    &&& w.module.once == Set::<Text>::empty()
    &&& w.left > named.len()
    &&& at.of == Map::<Text, Record>::empty()
    &&& forall|i: int|
        0 <= i < named.len() ==> w.module.plans.contains_key((#[trigger] named[i]).0) && says_plan(
            named[i].1,
            w.module.plans[named[i].0],
        )
}

/// Whether a plan gives a table that may be, at one place.
pub(in crate::eql) open(in crate::eql) spec fn gives_so(
    w: World,
    p: means::Plan,
    at: Scope,
    may: May,
) -> bool {
    may(still(w), table(w, p, at))
}

/// Whether every plan that is written so does, wherever it is read.
pub(in crate::eql) open(in crate::eql) spec fn given(
    j: formal::Json,
    named: Named,
    may: May,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(w, at, named) ==> #[trigger] gives_so(w, p, at, may)
}

/// What may come of a step.
pub(in crate::eql) open(in crate::eql) spec fn then(may: May, does: Does) -> May {
    |w: World, out: Fate<Table>|
        exists|before: Fate<Table>| #[trigger] may(w, before) && does(w, before, out)
}

/// A plan with its place gives what it gave.
pub(in crate::eql) proof fn lemma_given_dressed(
    j: formal::Json,
    of: formal::Json,
    named: Named,
    may: May,
)
    requires
        dressed(j, of),
        given(of, named, may),
    ensures
        given(j, named, may),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(w, at, named) implies #[trigger] gives_so(w, p, at, may) by {
        lemma_dressed_plan(j, of, p);
    }
}

/// So does one that may have been put aside under a name.
pub(in crate::eql) proof fn lemma_given_eased(
    j: formal::Json,
    r: formal::Json,
    named: Named,
    more: Named,
    may: May,
)
    requires
        given(j, named, may),
        r == j && more == named || exists|name: Text|
            more == named.push((name, j)) && #[trigger] refers(r, name),
    ensures
        given(r, more, may),
{
    if !(r == j && more == named) {
        let name = choose|name: Text| more == named.push((name, j)) && #[trigger] refers(r, name);
        assert forall|p: means::Plan, w: World, at: Scope|
            says_plan(r, p) && is_read(w, at, more) implies #[trigger] gives_so(w, p, at, may) by {
            lemma_reads_ref(r, name, p);
            assert(more[named.len() as int] == (name, j));
            assert(!w.module.once.contains(name));
            lemma_ref_tells(w, p, at);
            let below = Scope { site: at.site.at(Crumb::Plan(name)), ..at };
            assert forall|i: int| 0 <= i < named.len() implies w.module.plans.contains_key(
                (#[trigger] named[i]).0,
            ) && says_plan(named[i].1, w.module.plans[named[i].0]) by {
                assert(more[i] == named[i]);
            }
            assert(is_read(w.deeper(), below, named));
            assert(gives_so(w.deeper(), w.module.plans[name], below, may));
            assert(still(w.deeper()) == still(w));
        }
    }
}

// ---- The nodes of the pipes
/// What the node of a step makes of the table before it.
pub(in crate::eql) open(in crate::eql) spec fn links(
    context: Context<'_>,
    pipe: Pipe,
    step: Step,
) -> Does {
    |w: World, before: Fate<Table>, after: Fate<Table>|
        match before {
            Err(stop) => after == Err::<Table, Stop>(stop),
            Ok(rows) => match step {
                Step::Keep { count, latest } => after matches Ok(out) && is_kept_toward(
                    rows,
                    out,
                    context,
                    latest,
                    count as nat,
                ),
                Step::After { skip, latest } => unplaced(rows) ==> (after matches Ok(out)
                    && is_after_toward(rows, out, context, latest, skip)),
                Step::Box => asked_rows(w.env, pipe, rows, after),
            },
        }
}

/// Whether a node is written for a step.
pub(in crate::eql) open(in crate::eql) spec fn writes(
    input: formal::Json,
    j: formal::Json,
    context: Context<'_>,
    pipe: Pipe,
    step: Step,
) -> bool {
    match step {
        Step::Keep { count, latest } => keeps_toward(input, j, context, latest, count),
        Step::After { skip, latest } => skips_toward(input, j, context, latest, skip),
        Step::Box => asks_pipe(input, j, pipe),
    }
}

/// The node of a step gives what comes of the step.
pub(in crate::eql) proof fn lemma_given_step(
    input: formal::Json,
    j: formal::Json,
    named: Named,
    may: May,
    context: Context<'_>,
    pipe: Pipe,
    step: Step,
)
    requires
        given(input, named, may),
        writes(input, j, context, pipe, step),
    ensures
        given(j, named, then(may, links(context, pipe, step))),
{
    let does = links(context, pipe, step);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        then(may, does),
    ) by {
        let (q, below) = match step {
            Step::Keep { count, latest } => {
                let q = *p->Keep_input;
                assert(gives_toward(w, q, p, at, context, latest, count));
                (q, at.part(0))
            },
            Step::After { skip, latest } => {
                let q = *(*(*p->Map_input)->Filter_input)->Window_input;
                assert(gives_after(w, q, p, at, context, latest, skip));
                (q, at.part(0).part(0).part(0))
            },
            Step::Box => {
                let q = p->Opaque_inputs[0];
                assert(gives_by(w, q, p, at, pipe.name@, texts_of(pipe)));
                (q, at.part(0))
            },
        };
        assert(says_plan(input, q));
        assert(is_read(w, below, named));
        assert(gives_so(w, q, below, may));
        assert(does(still(w), table(w, q, below), table(w, p, at)));
    }
}

/// Whether one table comes of another by the first `k` steps: the tables between them, each what
/// a step makes of the one before it.
pub(in crate::eql) open(in crate::eql) spec fn between(
    context: Context<'_>,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    k: nat,
    w: World,
    all: Seq<Fate<Table>>,
) -> bool {
    &&& all.len() == k + 1
    &&& forall|j: int|
        0 <= j < k ==> #[trigger] links(context, pipes[j], steps[j])(w, all[j], all[j + 1])
}

/// The first `k` steps, as one.
pub(in crate::eql) open(in crate::eql) spec fn chained(
    context: Context<'_>,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    k: nat,
) -> Does {
    |w: World, before: Fate<Table>, after: Fate<Table>|
        exists|all: Seq<Fate<Table>>| #[trigger]
            between(context, pipes, steps, k, w, all) && all[0] == before && all[k as int] == after
}

/// No step does nothing.
pub(in crate::eql) proof fn lemma_chained_none(
    j: formal::Json,
    named: Named,
    may: May,
    context: Context<'_>,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
)
    requires
        given(j, named, may),
    ensures
        given(j, named, then(may, chained(context, pipes, steps, 0))),
{
    let does = chained(context, pipes, steps, 0);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        then(may, does),
    ) by {
        assert(gives_so(w, p, at, may));
        let t = table(w, p, at);
        assert(between(context, pipes, steps, 0, still(w), seq![t]));
        assert(does(still(w), t, t));
    }
}

/// One more step after some is one step more.
pub(in crate::eql) proof fn lemma_chained_more(
    j: formal::Json,
    named: Named,
    may: May,
    context: Context<'_>,
    pipes: Seq<Pipe>,
    steps: Seq<Step>,
    k: nat,
)
    requires
        given(
            j,
            named,
            then(
                then(may, chained(context, pipes, steps, k)),
                links(context, pipes[k as int], steps[k as int]),
            ),
        ),
    ensures
        given(j, named, then(may, chained(context, pipes, steps, k + 1))),
{
    let some = chained(context, pipes, steps, k);
    let one = links(context, pipes[k as int], steps[k as int]);
    let more = chained(context, pipes, steps, k + 1);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        then(may, more),
    ) by {
        assert(gives_so(w, p, at, then(then(may, some), one)));
        let (v, end) = (still(w), table(w, p, at));
        let mid = choose|mid: Fate<Table>| #[trigger] then(may, some)(v, mid) && one(v, mid, end);
        let start = choose|start: Fate<Table>| #[trigger] may(v, start) && some(v, start, mid);
        let all = choose|all: Seq<Fate<Table>>| #[trigger]
            between(context, pipes, steps, k, v, all) && all[0] == start && all[k as int] == mid;
        let longer = all.push(end);
        assert forall|i: int| 0 <= i < k + 1 implies #[trigger] links(context, pipes[i], steps[i])(
            v,
            longer[i],
            longer[i + 1],
        ) by {
            if i < k {
                assert(links(context, pipes[i], steps[i])(v, all[i], all[i + 1]));
            }
        }
        assert(between(context, pipes, steps, k + 1, v, longer));
        assert(more(v, start, end));
    }
}

/// What gives something gives what follows from it.
pub(in crate::eql) proof fn lemma_given_wider(
    j: formal::Json,
    named: Named,
    may: May,
    some: Does,
    wider: Does,
)
    requires
        given(j, named, then(may, some)),
        forall|w: World, a: Fate<Table>, b: Fate<Table>| #[trigger]
            some(w, a, b) ==> wider(w, a, b),
    ensures
        given(j, named, then(may, wider)),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        then(may, wider),
    ) by {
        assert(gives_so(w, p, at, then(may, some)));
        let start = choose|start: Fate<Table>| #[trigger]
            may(still(w), start) && some(still(w), start, table(w, p, at));
        assert(wider(still(w), start, table(w, p, at)));
    }
}

} // verus!
