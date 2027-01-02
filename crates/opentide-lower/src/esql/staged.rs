//! The frame that every command of an ES|QL query is proved in: what it is for a plan
//! to give a table, wherever a run reads it, and what a command makes of the table
//! its input gives.
//!
//! `gives(j, h, cols, series, may)` says of a plan written as `j` that, in every run
//! that `h` describes, it gives a table, that every row of the table keeps what the
//! columns `cols` say of it, and that `may` holds of the table with its columns. A
//! command of the lowering takes such a plan and, for every `may`, makes one that
//! gives what [`stages`](super::stages) says the command gives of the rows `may`
//! allows: the commands are proved apart, and a query is one after the other.
//!
//! How this differs from Exabeam's `given`: the rows are those of
//! [`stages::Flow`](super::stages::Flow), whose columns are what the meaning of
//! expressions reads ([`meaning::Columns`]); a command's expressions are
//! `covered` (the lowering and the meaning agree on them), which each command
//! asks of the rows its input gives (`covers`) and not of every record there could
//! be.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Expr;
use opentide_semantics::env::{
    Crumb, Env, Event, Fate, Run, RunId, Scope, Site, Stop, Table, Tuple, each_row,
};
use opentide_semantics::equation::{filter_is, ref_is, saying};
use opentide_semantics::formed::admits;
use opentide_semantics::json::Json;
use opentide_semantics::keys::{all_rows, first_in, last_in, passing, those};
use opentide_semantics::meaning::{World, pred, table};
use opentide_semantics::module as means;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::expr::{Lower, Stands};
use super::fits::{
    cols_of, covered, finds_in, fits, operators_answer, rows_hold, said_of, singles_hold,
    steady_under, truth_of, written_only,
};
use super::meaning::{Asked, Columns, kept, null_decides};
use super::queried_told::{found_told, holds_both, lemma_finds_told};
use super::stages::{Flow, Told, asked, where_command};
use crate::form::{Predicate, Value as _};
use crate::made::{says, says_plan};
use crate::told::filled::stays_truth;
use crate::told::tells;

verus! {

/// How a plan is read: with the answers of one run's engine, and beside the plans that
/// the session has a name for.
pub ghost struct How {
    /// What every command is asked with.
    pub t: Told,
    /// The plans the session has names for.
    pub named: Seq<(Text, Json)>,
}

/// Whether a module has these plans under their names.
pub(super) open spec fn has_plans(m: means::Module, named: Seq<(Text, Json)>) -> bool {
    forall|i: int|
        0 <= i < named.len() ==> m.plans.contains_key((#[trigger] named[i]).0) && says_plan(
            named[i].1,
            m.plans[named[i].0],
        )
}

/// The events a query runs on: those of the run whose time is in its window.
pub(super) open spec fn events_seen(run: Run) -> Seq<Event> {
    run.events.filter(in_window(run))
}

/// Whether an event is in the window of a run, as a source reads it.
pub(super) open spec fn in_window(run: Run) -> spec_fn(Event) -> bool {
    |v: Event|
        {
            &&& run.start matches Some(t) ==> t < v.time || t == v.time && first_in(run.edges)
            &&& run.end matches Some(t) ==> v.time < t || t == v.time && last_in(run.edges)
        }
}

/// Whether a world is one that a plan of this query is read in: the module is one that
/// an engine runs, what [`Told`] has of the run is the run's, and the lowering's
/// premises about the profile hold ([`rows_hold`], which a test of the profile reads, and
/// [`operators_answer`]).
pub(super) open spec fn is_read(h: How, w: World) -> bool {
    &&& admits(w.module, w.env)
    &&& h.t.env == w.env
    &&& h.t.own == w.module.tokenizers
    &&& h.t.now == w.run.now
    &&& h.t.events == events_seen(w.run)
    &&& has_plans(w.module, h.named)
    &&& w.left >= h.named.len()
    &&& stands_still(h, w)
    &&& rows_hold()
    &&& operators_answer(w.env, w.module.tokenizers, w.run.now)
}

/// The table of a plan that a module reads at several places and evaluates once, by its name,
/// in a run of these events, where a proof speaks of it. It is left open, and no theorem says
/// which names have one: a reader takes it to be what the plans give, or `None`.
pub(super) uninterp spec fn once_table(
    env: Env,
    text: Text,
    events: Seq<Event>,
    name: Text,
) -> Option<Table>;

/// The same in the run that a query is asked of.
pub(super) open spec fn once_of(t: Told, name: Text) -> Option<Table> {
    once_table(t.env, t.text, t.events, name)
}

/// Where a plan that is evaluated once is evaluated, whatever refers to it.
pub(super) open spec fn once_place(run: RunId, name: Text) -> Scope {
    Scope::empty(Site { run, way: seq![Crumb::Plan(name)] })
}

/// The same world, where so many `ref`s may still be followed.
pub(super) open spec fn with_left(w: World, left: nat) -> World {
    World { left, ..w }
}

/// Whether each plan that [`once_of`] has a table for is evaluated once, and its table is that
/// one: wherever as many `ref`s may still be followed as there are plans before it,
/// which are all that it can refer to. Of a plan that it has no table for nothing is asked,
/// so where it has none this takes nothing.
pub(super) open spec fn stands_still(h: How, w: World) -> bool {
    forall|i: int|
        0 <= i < h.named.len() && once_of(h.t, (#[trigger] h.named[i]).0) is Some
            ==> w.module.once.contains(h.named[i].0) && is_table(h, w, i)
}

/// The same of the plan at one place.
pub(super) open spec fn is_table(h: How, w: World, i: int) -> bool {
    let name = h.named[i].0;
    forall|left: nat, run: RunId|
        left >= i ==> #[trigger] table(
            with_left(w, left),
            w.module.plans[name],
            once_place(run, name),
        ) == Ok::<Table, Stop>(once_of(h.t, name)->Some_0)
}

/// A world that a plan is read in beside more names is one beside fewer.
pub(super) proof fn lemma_read_less(h: How, more: How, w: World)
    requires
        is_read(more, w),
        more.t == h.t,
        h.named.is_prefix_of(more.named),
    ensures
        is_read(h, w),
{
    assert forall|i: int| 0 <= i < h.named.len() implies h.named[i] == more.named[i] by {}
    assert forall|i: int| 0 <= i < h.named.len() implies w.module.plans.contains_key(
        (#[trigger] h.named[i]).0,
    ) && says_plan(h.named[i].1, w.module.plans[h.named[i].0]) by {
        assert(more.named[i] == h.named[i]);
    }
    assert forall|i: int|
        0 <= i < h.named.len() && once_of(
            h.t,
            (#[trigger] h.named[i]).0,
        ) is Some implies w.module.once.contains(h.named[i].0) && is_table(h, w, i) by {
        assert(more.named[i] == h.named[i]);
        assert(is_table(more, w, i));
    }
}

/// So is the one behind a `ref` to the last of them.
pub(super) proof fn lemma_read_deeper(h: How, last: (Text, Json), w: World)
    requires
        is_read(How { t: h.t, named: h.named.push(last) }, w),
    ensures
        is_read(h, w.deeper()),
        w.left > 0,
{
    let more = How { t: h.t, named: h.named.push(last) };
    assert(h.named.is_prefix_of(more.named)) by {
        assert(more.named.subrange(0, h.named.len() as int) =~= h.named);
    }
    lemma_read_less(h, more, w);
    let v = w.deeper();
    assert forall|i: int|
        0 <= i < h.named.len() && once_of(
            h.t,
            (#[trigger] h.named[i]).0,
        ) is Some implies v.module.once.contains(h.named[i].0) && is_table(h, v, i) by {
        assert(is_table(h, w, i));
        assert forall|left: nat| with_left(v, left) == with_left(w, left) by {}
    }
}

/// What a plan with a name is read as: what it is named, where a `ref` evaluates it.
pub(super) proof fn lemma_named_read(w: World, p: means::Plan, name: Text, at: Scope) -> (below:
    Scope)
    requires
        p == (means::Plan::Ref { plan: name }),
        w.left > 0,
        w.module.plans.contains_key(name),
    ensures
        table(w, p, at) == table(w.deeper(), w.module.plans[name], below),
        w.module.once.contains(name) ==> below == once_place(at.site.run, name),
{
    ref_is(w, p, at);
    if w.module.once.contains(name) {
        once_place(at.site.run, name)
    } else {
        Scope { site: at.site.at(Crumb::Plan(name)), ..at }
    }
}

/// Whether every row has the columns that `cols` say never hold a list as the meaning of
/// an expression reads them.
pub(super) open spec fn singles(t: Told, cols: Columns, rows: Table) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> singles_hold(asked(t, cols, (#[trigger] rows[k]).row))
}

/// Whether `WHERE` keeps a row.
pub(super) open spec fn keeps_row(t: Told, cols: Columns, cond: Expr, row: Record) -> bool {
    kept(asked(t, cols, row), cond)
}

/// Whether a plan gives, in this world and at this place, a table of rows that keep their
/// columns and that `may` allows.
pub(super) open spec fn gives_so(
    p: means::Plan,
    h: How,
    w: World,
    at: Scope,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
) -> bool {
    table(w, p, at) matches Ok(rows) && singles(h.t, cols, rows) && may(Flow { cols, rows, series })
}

/// Whether a plan written as `j` gives so wherever it is read.
#[verifier::opaque]
pub(super) open spec fn gives(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) ==> #[trigger] gives_so(p, h, w, at, cols, series, may)
}

/// What comes of the tables that may come before, by a command.
pub(super) open spec fn then(
    may: spec_fn(Flow) -> bool,
    step: spec_fn(Flow, Flow) -> bool,
) -> spec_fn(Flow) -> bool {
    |after: Flow| exists|before: Flow| #[trigger] may(before) && step(before, after)
}

/// Where a condition stands in `WHERE`: it chooses rows.
pub(super) open spec fn choosing() -> Stands {
    Stands { choosing: true, several: false, under_not: false }
}

/// Whether a predicate says of a row that a `WHERE` keeps it: [`truth_of`], but for the runs in
/// which a null decides that [`meaning::null_decides`] names, of which the lowering asks the
/// engine ([`Lower::or_asked`]).
pub(super) open spec fn chooses(l: Lower<'_>, r: Predicate, of: Expr) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, of, choosing()))]
        fits(l, q, w, at) && covered(q, true, of) && steady_under(q, choosing(), of) && finds_in(
            w,
            of,
        ) && !written_only(of) && !null_decides(q, of, false, false) ==> stays_truth(
            w,
            r,
            at,
            said_of(q, of, choosing()),
        )
}

/// The plans that a lowering has do not matter to what a condition says.
pub(super) proof fn lemma_chooses_as(
    mid: Lower<'_>,
    l: Lower<'_>,
    after: Lower<'_>,
    r: Predicate,
    bare: Predicate,
    of: Expr,
)
    requires
        l.aggs is None && mid.aggs is None && after.aggs is None,
        mid.env == l.env && after.env == l.env,
        mid.text@ == l.text@ && after.text@ == l.text@,
        truth_of(mid, bare, of, choosing()),
        truth_of(after, bare, of, choosing()) ==> chooses(after, r, of),
    ensures
        chooses(l, r, of),
{
    hide(covered);
    hide(said_of);
    hide(steady_under);
    hide(finds_in);
    hide(stays_truth);
    assert forall|q: Asked, w: World, at: Scope| fits(after, q, w, at) == fits(mid, q, w, at) by {}
    assert(truth_of(after, bare, of, choosing()));
    assert forall|q: Asked, w: World, at: Scope| fits(after, q, w, at) == fits(l, q, w, at) by {}
}

/// Whether a condition is one that the lowering and the meaning agree on, on a row.
pub(super) open spec fn row_covered(t: Told, cols: Columns, cond: Expr, row: Record) -> bool {
    let q = asked(t, cols, row);
    covered(q, true, cond) && steady_under(q, choosing(), cond) && !null_decides(
        q,
        cond,
        false,
        false,
    )
}

/// The same of each of these rows, and the condition is no `*` nor a map.
pub(super) open spec fn rows_covered(t: Told, cols: Columns, cond: Expr, rows: Table) -> bool {
    &&& !written_only(cond)
    &&& forall|k: int| 0 <= k < rows.len() ==> #[trigger] row_covered(t, cols, cond, rows[k].row)
}

/// Whether a condition is covered for each row that a plan, written as `j`, gives
/// wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers(j: Json, h: How, cols: Columns, cond: Expr) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> rows_covered(
            h.t,
            cols,
            cond,
            rows,
        ))
}

/// What is covered beside fewer plans is covered beside more.
pub(super) proof fn lemma_covers_cond_more(j: Json, h: How, more: How, cols: Columns, cond: Expr)
    requires
        covers(j, h, cols, cond),
        more.t == h.t,
        h.named.is_prefix_of(more.named),
    ensures
        covers(j, more, cols, cond),
{
    reveal(covers);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(more, w) implies (table(w, p, at) matches Ok(rows)
        ==> rows_covered(more.t, cols, cond, rows)) by {
        lemma_read_less(h, more, w);
    }
}

/// The numbers of the rows that are so give those rows.
proof fn lemma_those_kept(
    rows: Table,
    holds: spec_fn(Record) -> bool,
    f: spec_fn(int) -> Fate<Seq<int>>,
    n: nat,
)
    requires
        n <= rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> #[trigger] f(k) == Ok::<Seq<int>, Stop>(
                if holds(rows[k].row) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) matches Ok(of) && those(rows, of) == rows.take(n as int).filter(
            |one: Tuple| holds(one.row),
        ),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(those(rows, Seq::empty()) =~= rows.take(0).filter(|one: Tuple| holds(one.row)));
    } else {
        let k = (n - 1) as nat;
        lemma_those_kept(rows, holds, f, k);
        assert(rows.take(n as int).drop_last() =~= rows.take(k as int));
        assert(rows.take(n as int).last() == rows[k as int]);
        assert(f(k as int) is Ok);
        let before = each_row(k, f)->Ok_0;
        let of = each_row(n, f)->Ok_0;
        assert(those(rows, of) =~= if holds(rows[k as int].row) {
            those(rows, before).push(rows[k as int])
        } else {
            those(rows, before)
        });
    }
}

/// "The rows whose predicate is true", where the predicate tells it of the rows that
/// the input gives, whatever it tells of others.
pub(super) proof fn lemma_filter_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    holds: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Filter { input, condition } && (table(
            w,
            *input,
            at.part(0),
        ) matches Ok(rows) ==> forall|k: int|
            0 <= k < rows.len() ==> #[trigger] tells(
                w,
                condition,
                at.part(9).on(k as nat, rows[k].row),
                holds(rows[k].row),
            )),
    ensures
        p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(rows.filter(|one: Tuple| holds(one.row))),
        },
{
    filter_is(w, p, at);
    if let means::Plan::Filter { input, condition } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (all, says) = (all_rows(rows), saying(w, condition));
            let f = |k: int|
                match says(at.part(9).on(all[k] as nat, rows[all[k]].row)) {
                    Ok(Truth::True) => Ok(seq![all[k]]),
                    Ok(_) => Ok(Seq::empty()),
                    Err(stop) => Err(stop),
                };
            assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<
                Seq<int>,
                Stop,
            >(
                if holds(rows[k].row) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ) by {
                let here = at.part(9).on(k as nat, rows[k].row);
                assert(tells(w, condition, here, holds(rows[k].row)));
                reveal(tells);
                assert(crate::told::alike(here, here));
            }
            lemma_those_kept(rows, holds, f, rows.len());
            assert(rows.take(rows.len() as int) =~= rows);
            assert(passing(says, rows, all, at.part(9)) == each_row(rows.len(), f));
            reveal(opentide_semantics::nodes::filter);
        }
    }
}

/// A `WHERE`: from the table its input gives to one with the rows that its condition is
/// true of, in their order, and the same columns.
pub(super) open spec fn where_step(t: Told, cond: Expr) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| where_command(t, cond, before, after)
}

/// A filter's predicate tells of a row that `WHERE` keeps it, where the condition is
/// covered on the row.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_tells(
    l: Lower<'_>,
    cond: Expr,
    meets: Predicate,
    h: How,
    w: World,
    c: means::Predicate,
    here: Scope,
)
    requires
        is_read(h, w),
        h.t.text == l.text@,
        l.aggs is None,
        chooses(l, meets, cond),
        found_told(h.t, cond),
        holds_both(h.named, cond),
        says(meets.formal(), c),
        !written_only(cond),
        row_covered(h.t, cols_of(l.env), cond, here.row),
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
    ensures
        tells(w, c, here, keeps_row(h.t, cols_of(l.env), cond, here.row)),
{
    let r = asked(h.t, cols_of(l.env), here.row);
    assert(fits(l, r, w, here));
    lemma_finds_told(h, w, cond);
    assert(crate::told::filled::stays_truth(w, meets, here, said_of(r, cond, choosing())));
    assert(crate::told::filled::elsewhere(here, here));
    assert(crate::told::exact::may_be(
        w,
        meets,
        here,
        crate::told::exact::only(said_of(r, cond, choosing())),
    ));
    assert(crate::told::exact::comes_to(
        w,
        c,
        here,
        crate::told::exact::only(said_of(r, cond, choosing())),
    ));
    reveal(tells);
    reveal(crate::told::exact::comes_to);
    assert forall|there: Scope| crate::told::alike(there, here) implies (pred(
        w,
        c,
        there,
    ) matches Ok(u) && (u is True <==> keeps_row(h.t, cols_of(l.env), cond, here.row))) by {
        assert(crate::told::exact::only(said_of(r, cond, choosing()))(pred(w, c, there)));
    }
}

/// The rows `WHERE` keeps, as what a table is filtered by.
pub(super) open spec fn keeps_tuple(t: Told, cols: Columns, cond: Expr) -> spec_fn(Tuple) -> bool {
    |one: Tuple| keeps_row(t, cols, cond, one.row)
}

/// Two ways to say what rows are kept, which agree on each row, keep the same.
proof fn lemma_filter_pointwise(rows: Table, f: spec_fn(Tuple) -> bool, g: spec_fn(Tuple) -> bool)
    requires
        forall|x: Tuple| #[trigger] f(x) == g(x),
    ensures
        rows.filter(f) == rows.filter(g),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_filter_pointwise(rows.drop_last(), f, g);
    }
}

/// What a filter gives, of the table its input gives, where its predicate [`chooses`] by
/// a condition that is covered on every row of that table.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_filter_table(
    l: Lower<'_>,
    cond: Expr,
    meets: Predicate,
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Table,
)
    requires
        is_read(h, w),
        h.t.text == l.text@,
        l.aggs is None,
        chooses(l, meets, cond),
        found_told(h.t, cond),
        holds_both(h.named, cond),
        p matches means::Plan::Filter { input, condition } && says(meets.formal(), condition)
            && table(w, *input, at.part(0)) == Ok::<Table, Stop>(rows),
        rows_covered(h.t, cols_of(l.env), cond, rows),
        singles(h.t, cols_of(l.env), rows),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(rows.filter(keeps_tuple(h.t, cols_of(l.env), cond))),
{
    let cols = cols_of(l.env);
    let t = h.t;
    let holds = |row: Record| keeps_row(t, cols, cond, row);
    let c = p->Filter_condition;
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] tells(
        w,
        c,
        at.part(9).on(k as nat, rows[k].row),
        holds(rows[k].row),
    ) by {
        let here = at.part(9).on(k as nat, rows[k].row);
        assert(here.row == rows[k].row);
        assert(row_covered(t, cols, cond, rows[k].row));
        assert(singles_hold(asked(t, cols, rows[k].row)));
        lemma_row_tells(l, cond, meets, h, w, c, here);
    }
    lemma_filter_rows(w, p, at, holds);
    let by_holds = |one: Tuple| holds(one.row);
    let by_tuple = keeps_tuple(t, cols, cond);
    assert forall|x: Tuple| #[trigger] by_holds(x) == by_tuple(x) by {}
    lemma_filter_pointwise(rows, by_holds, by_tuple);
}

/// The rows that a filter keeps keep their columns.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_kept_singles(
    t: Told,
    cols: Columns,
    rows: Table,
    f: spec_fn(Tuple) -> bool,
)
    requires
        singles(t, cols, rows),
    ensures
        singles(t, cols, rows.filter(f)),
{
    let kept_rows = rows.filter(f);
    assert forall|k: int| 0 <= k < kept_rows.len() implies singles_hold(
        asked(t, cols, (#[trigger] kept_rows[k]).row),
    ) by {
        lemma_filter_member(rows, f, k);
        let i = choose|i: int| 0 <= i < rows.len() && rows[i] == kept_rows[k];
        assert(singles_hold(asked(t, cols, rows[i].row)));
    }
}

/// A filter whose predicate [`chooses`] by a covered condition gives what `WHERE`
/// gives of what its input gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_filter(
    l: Lower<'_>,
    cond: Expr,
    input: Json,
    node: Json,
    meets: Predicate,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols_of(l.env), series, may),
        covers(input, h, cols_of(l.env), cond),
        h.t.text == l.text@,
        l.aggs is None,
        chooses(l, meets, cond),
        found_told(h.t, cond),
        holds_both(h.named, cond),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> (p matches means::Plan::Filter { input: q, condition: c }
                && says_plan(input, *q) && says(meets.formal(), c)),
    ensures
        gives(node, h, cols_of(l.env), series, then(may, where_step(h.t, cond))),
{
    reveal(gives);
    reveal(covers);
    let cols = cols_of(l.env);
    let t = h.t;
    let step = where_step(t, cond);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        then(may, step),
    ) by {
        let q = *p->Filter_input;
        assert(says_plan(input, q) && says(meets.formal(), p->Filter_condition));
        assert(gives_so(q, h, w, at.part(0), cols, series, may));
        assert(table(w, q, at.part(0)) matches Ok(rows) ==> rows_covered(t, cols, cond, rows));
        let rows = table(w, q, at.part(0))->Ok_0;
        lemma_filter_table(l, cond, meets, h, w, p, at, rows);
        let f = keeps_tuple(t, cols, cond);
        lemma_kept_singles(t, cols, rows, f);
        let before = Flow { cols, rows, series };
        let after = Flow { cols, rows: rows.filter(f), series };
        assert(may(before));
        let by_kept = |r: Tuple| kept(asked(t, cols, r.row), cond);
        assert forall|x: Tuple| #[trigger] f(x) == by_kept(x) by {}
        lemma_filter_pointwise(rows, f, by_kept);
        assert(step(before, after));
        assert(then(may, step)(after));
    }
}

/// An element of what a filter keeps is one of the rows.
proof fn lemma_filter_member(rows: Table, f: spec_fn(Tuple) -> bool, k: int)
    requires
        0 <= k < rows.filter(f).len(),
    ensures
        exists|i: int| 0 <= i < rows.len() && rows[i] == rows.filter(f)[k],
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        let kept_rest = rest.filter(f);
        if f(rows.last()) {
            if k < kept_rest.len() {
                lemma_filter_member(rest, f, k);
            } else {
                assert(rows.filter(f)[k] == rows.last());
            }
        } else {
            lemma_filter_member(rest, f, k);
        }
    }
}

} // verus!
