//! `FORK`.
//!
//! Verus: proved in #5242
//!
//! Each branch is a walk over its commands (`steps`) from the one table before the `FORK`,
//! which the plan before it is evaluated once for (`named_proof`). What the union of the
//! branches gives is proved against `stages::fork_union` in `forked_proof`. The claim
//! ([`is_forked`]) is of rows that no `SORT` before is to order, of no time series, and of
//! branches that end in no `SORT`. Where there is one, the rows keep its order behind the
//! `FORK` (`branched`), which tests against Elasticsearch hold and no proof does. The claim
//! is of runs that read the plan by its name (`staged::has_plans`): that the name is
//! new is not proved, and of one that stood for another plan the claim would say nothing.
//! `steps` reads this contract of a query with one `FORK`
//! (`steps::leads_forked`).

use opentide_core::ByteSpan;
use opentide_esql::reading::{Pipeline, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal as decimal_text, int_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::chained_proof::{lemma_gives_tidied, lemma_tidy_given, tidied};
#[cfg(verus_keep_ghost)]
use super::columns_proof::{standing, tidy};
use super::expr::{Column, Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, known_of, lemma_extends_refl, lemma_extends_trans};
#[cfg(verus_keep_ghost)]
use super::forked_proof::{
    Forked, branches_give, fork_columns, fork_step, leaves_fork, lemma_fork_alike_one,
    lemma_gives_fork, puts_together, sets_tag, tags,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::named_proof::{lemma_gives_once, only_table};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, in_turn, lemma_gives_weaker, turned};
#[cfg(verus_keep_ghost)]
use super::staged::{
    How, gives, gives_so, is_read, is_table, lemma_read_deeper, lemma_read_less, once_of,
    once_place, then, with_left,
};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, Told};
#[cfg(verus_keep_ghost)]
use super::steps::{
    Been, Start, all_ready, given_at, is_for, is_given, is_serial, leads_by, led_by, lemma_eased,
    lemma_more,
};
#[cfg(verus_keep_ghost)]
use super::united::{cols_each, plans_each};
#[cfg(verus_keep_ghost)]
use super::united_proof::{alike, of_one_shape};
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, stored};
use crate::eql::value::decimal;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, says_plan};
#[cfg(verus_keep_ghost)]
use crate::session::refers;

/// The name of a branch, by its number from 0: `fork1` and on.
#[verus_spec(r =>
    requires
        n < usize::MAX,
    ensures
        r@ == "fork"@ + int_text(n + 1),
)]
fn branch_name(n: usize) -> String {
    let mut name = String::new();
    name.push_str("fork");
    decimal((n + 1) as u64, &mut name);
    proof! { assert(name@ =~= "fork"@ + int_text(n + 1)); }
    name
}

#[verus_verify]
impl Lower<'_> {
    /// The rows of a branch, each with the name of its branch in `_fork`.
    #[verus_spec(r =>
        requires
            n < usize::MAX,
        ensures
            tags(r.formal(), made.formal(), n as int),
            *final(self) == (Lower { env: final(self).env, ..*old(self) }),
            final(self).env.series == old(self).env.series,
            meaning::stored(cols_of(old(self).env), "_fork"@) == doubled("_fork"@)
                ==> cols_of(final(self).env) == fork_columns(cols_of(old(self).env)),
    )]
    fn tagged(&mut self, made: Plan, n: usize) -> Plan {
        let tag = Term::text(&branch_name(n));
        let set = vec![(stored("_fork"), tag)];
        proof_decl! { let ghost one = set@[0]; }
        proof! { assert(set@ =~= seq![(one.0, one.1)]); }
        proof_decl! { let ghost input = made.formal(); }
        let r = made.map(set);
        proof! { assert(sets_tag(r.formal(), input, n as int, one.0, one.1)); }
        let column = Column::made("_fork", Ty::Text, true);
        self.env.columns.insert("_fork".to_owned(), column);
        r
    }
}

// The branches ------------------------------------------------------------------------------
#[cfg(verus_keep_ghost)]
verus! {

/// What the walk over one branch was.
pub(super) ghost struct Branch<'q> {
    /// The lowering before it.
    pub before: Lower<'q>,
    /// The lowering behind its last command.
    pub after: Lower<'q>,
    /// What it had of `SORT` and of the rows then.
    pub pipe: Pipe,
    /// How each of its commands was lowered.
    pub been: Seq<Been<'q>>,
    /// Its plan, before it has the name of the branch.
    pub made: Json,
}

/// What a `FORK` was lowered from: the plan before it, which each branch reads by this name.
pub(super) ghost struct Before<'q> {
    /// The lowering before the `FORK`.
    pub first: Lower<'q>,
    /// The name of the plan before it.
    pub name: Text,
    /// That plan.
    pub input: Json,
    /// The columns of the `SORT` before the `FORK`, in whose order each branch reads the rows.
    pub turns: Turns,
}

/// The table that the branches read: the one that the name stands for.
pub(super) open spec fn read_table(b: Before<'_>, t: Told) -> Flow {
    Flow {
        cols: cols_of(b.first.env),
        rows: once_of(t, b.name)->Some_0,
        series: b.first.env.series,
    }
}

/// The tables with the rows of `a` in some order, as a plan that reads them may have them.
pub(super) open spec fn reorders(a: Flow) -> spec_fn(Flow) -> bool {
    |f: Flow|
        exists|found: Seq<int>| #[trigger]
            is_order(found, a.rows.len()) && f == (Flow { rows: in_turn(a.rows, found), ..a })
}

/// What a branch asks of the engine: the table that it reads, and what each branch before it
/// asks. The claim is of rows that no `SORT` before the `FORK` orders.
pub(super) open spec fn branch_asks(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    t: Told,
) -> bool {
    let h = How { t, named: b.first.s.named() };
    &&& b.turns.len() == 0
    &&& t.text == b.first.text@
    &&& b.first.aggs is None
    &&& once_of(t, b.name) is Some
    &&& gives(b.input, h, cols_of(b.first.env), b.first.env.series, |f: Flow| true)
    &&& tidy(b.input, h, cols_of(b.first.env))
    &&& forall|j: int|
        0 <= j < runs.len() ==> all_ready(
            t,
            0,
            of[j].steps@,
            (#[trigger] runs[j]).been,
            of[j].steps@.len(),
        )
}

/// Where the walk over a branch starts, behind the branches `runs`.
pub(super) open spec fn branch_start(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
) -> Start {
    Start {
        is_for: |t: Told| branch_asks(b, of, runs, t),
        may: |t: Told, flags: Seq<bool>| reorders(read_table(b, t)),
        cols: |t: Told, flags: Seq<bool>, cols: meaning::Columns| cols == cols_of(b.first.env),
        series: b.first.env.series,
        most: None,
        from: 0,
    }
}

/// Whether the walk over branch `i` was so.
pub(super) open spec fn ran_branch(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    i: int,
) -> bool {
    let run = runs[i];
    leads_by(
        run.before,
        branch_start(b, of, runs.take(i)),
        of[i].steps@,
        run.been,
        of[i].steps@.len(),
        run.after,
        run.pipe,
        run.made,
    )
}

/// The branches as `FORK` puts them together, of a table before them.
pub(super) open spec fn forked_of(
    t: Told,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    before: Flow,
) -> Forked {
    Forked {
        plans: Seq::new(runs.len(), |i: int| runs[i].made),
        cols: Seq::new(runs.len(), |i: int| cols_of(runs[i].after.env)),
        steps: Seq::new(
            runs.len(),
            |i: int|
                |a: Flow, c: Flow|
                    turned(
                        Seq::empty(),
                        led_by(reorders(a), 0, t, of[i].steps@, runs[i].been, of[i].steps@.len()),
                    )(c),
        ),
    }
}

/// What a `FORK` gives: what `stages` says of what the commands of each branch give of the
/// table before it, in some order of its rows.
pub(super) open spec fn fork_rel(t: Told, of: Seq<Pipeline>, runs: Seq<Branch<'_>>) -> spec_fn(
    Flow,
    Flow,
) -> bool {
    |before: Flow, after: Flow| fork_step(forked_of(t, of, runs, before))(before, after)
}

/// What is asked for the claim: what each branch asks, no branch ending in a `SORT`, and
/// columns that the union can put together.
pub(super) open spec fn fork_ready(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    t: Told,
) -> bool {
    let cols = Seq::new(runs.len(), |i: int| cols_of(runs[i].after.env));
    &&& t.text == b.first.text@
    &&& !b.first.env.series
    &&& branch_asks(b, of, runs, t)
    &&& forall|i: int| 0 <= i < runs.len() ==> (#[trigger] runs[i]).pipe.turns().len() == 0
    &&& leaves_fork(cols)
    &&& of_one_shape(cols)
}

/// Where the branches before branch `i` are ready, its walk started from the lowering before
/// the `FORK`: its text, its names and the plans that it had. Where the order behind the
/// `FORK` is read, the walk knows of no cut at the end.
pub(super) open spec fn started_so(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    i: int,
    t: Told,
) -> bool {
    branch_asks(b, of, runs.take(i), t) ==> kept_so(b, runs[i].before) && (runs[i].before.last_cut
        == 0 || runs[i].before.last_cut == b.first.last_cut)
}

/// What the lowering keeps of itself across a `FORK`, where it is ready.
pub(super) open spec fn kept_behind(b: Before<'_>, now: Lower<'_>) -> bool {
    &&& now.text@ == b.first.text@
    &&& now.names == b.first.names
    &&& b.first.s.named().is_prefix_of(now.s.named())
    &&& now.last_cut == b.first.last_cut
    &&& now.aggs is None
    &&& !now.env.series
}

/// What the plan of a `FORK` gives where it is ready, of whatever the plan before it gives.
pub(super) open spec fn claims_union(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    now: Lower<'_>,
    r: Json,
) -> bool {
    forall|t: Told, may: spec_fn(Flow) -> bool|
        #![trigger fork_ready(b, of, runs, t), then(may, standing(fork_rel(t, of, runs)))]
        {
            let h = How { t, named: b.first.s.named() };
            let more = How { t, named: now.s.named() };
            fork_ready(b, of, runs, t) && gives(
                b.input,
                h,
                cols_of(b.first.env),
                b.first.env.series,
                may,
            ) ==> gives(
                r,
                more,
                cols_of(now.env),
                b.first.env.series,
                then(may, standing(fork_rel(t, of, runs))),
            ) && tidy(r, more, cols_of(now.env))
        }
}

/// What the lowering of a `FORK` says.
pub(super) open spec fn is_forked(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    now: Lower<'_>,
    r: Json,
) -> bool {
    &&& runs.len() == of.len()
    &&& forall|i: int| 0 <= i < runs.len() ==> #[trigger] ran_branch(b, of, runs, i)
    &&& forall|t: Told| #[trigger] fork_ready(b, of, runs, t) ==> kept_behind(b, now)
    &&& forall|i: int, t: Told| 0 <= i < runs.len() ==> #[trigger] started_so(b, of, runs, i, t)
    &&& claims_union(b, of, runs, now, r)
}

/// Where the claim of a `FORK` holds, no order is known of the rows behind it.
pub(super) open spec fn is_unordered(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    now: Lower<'_>,
    pipe: Pipe,
) -> bool {
    forall|t: Told| #[trigger]
        fork_ready(b, of, runs, t) ==> pipe.turns().len() == 0 && now.carried@.len() == 0
}

/// What holds of the lowering behind the branches `runs`, where they are ready: its text, its
/// names and the plans that it had.
pub(super) open spec fn kept_so(b: Before<'_>, now: Lower<'_>) -> bool {
    &&& now.aggs is None
    &&& now.text@ == b.first.text@
    &&& now.names == b.first.names
    &&& b.first.s.named().push((b.name, b.input)).is_prefix_of(now.s.named())
}

/// What starts the start of a list starts the list.
proof fn lemma_prefix_on(a: Seq<(Text, Json)>, b: Seq<(Text, Json)>, c: Seq<(Text, Json)>)
    requires
        a.is_prefix_of(b),
        b.is_prefix_of(c),
    ensures
        a.is_prefix_of(c),
{
    assert(c.subrange(0, a.len() as int) =~= a);
}

/// A branch starts where its walk may: each reads the table that the name stands for.
proof fn lemma_branch_given(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    l: Lower<'_>,
    pipe: Pipe,
    shared: Json,
)
    requires
        refers(shared, b.name),
        b.turns.len() == 0 ==> l.carried@.len() == 0 && pipe.turns().len() == 0,
        pipe.most is None,
        l.env.series == b.first.env.series,
        cols_of(l.env) == cols_of(b.first.env),
        forall|t: Told| #[trigger] branch_asks(b, of, runs, t) ==> kept_so(b, l),
    ensures
        is_given(l, pipe, shared, branch_start(b, of, runs)),
{
    let start = branch_start(b, of, runs);
    assert forall|t: Told| #[trigger] is_for(t, l, start) implies forall|flags: Seq<bool>|
     #[trigger]
        given_at(l, shared, start, t, flags) by {
        assert(branch_asks(b, of, runs, t));
        let (cols, series) = (cols_of(b.first.env), b.first.env.series);
        let h0 = How { t, named: b.first.s.named() };
        let h = How { t, named: l.s.named() };
        let any = |f: Flow| true;
        lemma_gives_tidied(b.input, h0, cols, series, any);
        let whole = tidied(any, cols);
        lemma_gives_once(b.input, shared, b.name, h0, h, cols, series, whole);
        let only = only_table(cols, once_of(t, b.name)->Some_0, series, whole);
        lemma_tidy_given(shared, h, cols, series, only);
        let may = turned(Seq::empty(), reorders(read_table(b, t)));
        assert forall|f: Flow|
            f.cols == cols && f.series == series && only(f) implies #[trigger] may(f) by {
            assert(f == read_table(b, t));
        }
        lemma_gives_weaker(shared, h, cols, series, only, may);
    }
}

/// In every run that reads the plans of a lowering behind the `FORK`, the table that the name
/// stands for is one that the plan before it may give.
pub(super) proof fn lemma_once_may(
    b: Before<'_>,
    t: Told,
    more: How,
    may: spec_fn(Flow) -> bool,
    w: World,
)
    requires
        more.t == t,
        b.first.s.named().push((b.name, b.input)).is_prefix_of(more.named),
        once_of(t, b.name) is Some,
        gives(
            b.input,
            How { t, named: b.first.s.named() },
            cols_of(b.first.env),
            b.first.env.series,
            may,
        ),
        is_read(more, w),
    ensures
        may(read_table(b, t)),
{
    reveal(gives);
    let h = How { t, named: b.first.s.named() };
    let named = h.named.push((b.name, b.input));
    let mid = How { t, named };
    let last = h.named.len() as int;
    lemma_read_less(mid, more, w);
    assert(named[last] == (b.name, b.input));
    assert(w.module.plans.contains_key(b.name) && says_plan(b.input, w.module.plans[b.name]));
    assert(is_table(mid, w, last));
    lemma_read_deeper(h, (b.name, b.input), w);
    let left = (w.left - 1) as nat;
    assert(w.deeper() == with_left(w, left));
    let at = once_place(w.run.id, b.name);
    let p = w.module.plans[b.name];
    assert(table(w.deeper(), p, at) == Ok::<
        opentide_semantics::env::Table,
        opentide_semantics::env::Stop,
    >(once_of(t, b.name)->Some_0));
    assert(gives_so(p, h, w.deeper(), at, cols_of(b.first.env), b.first.env.series, may));
}

/// What the union of the branches gives.
proof fn lemma_forked(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    made: Seq<Plan>,
    now: Lower<'_>,
    r: Json,
    t: Told,
    may: spec_fn(Flow) -> bool,
)
    requires
        runs.len() == of.len(),
        runs.len() > 0,
        forall|i: int| 0 <= i < runs.len() ==> #[trigger] ran_branch(b, of, runs, i),
        forall|i: int| 0 <= i < runs.len() ==> branch_kept(b, of, runs, i, now, t),
        made.len() == runs.len(),
        forall|i: int| 0 <= i < made.len() ==> tags((#[trigger] made[i]).formal(), runs[i].made, i),
        puts_together(r, made),
        of_one_shape(Seq::new(runs.len(), |i: int| cols_of(runs[i].after.env))) ==> alike(
            fork_columns(cols_of(runs[0].after.env)),
            cols_of(now.env),
        ),
        fork_ready(b, of, runs, t),
        b.first.s.named().push((b.name, b.input)).is_prefix_of(now.s.named()),
        gives(
            b.input,
            How { t, named: b.first.s.named() },
            cols_of(b.first.env),
            b.first.env.series,
            may,
        ),
    ensures
        gives(
            r,
            How { t, named: now.s.named() },
            cols_of(now.env),
            b.first.env.series,
            then(may, standing(fork_rel(t, of, runs))),
        ),
        tidy(r, How { t, named: now.s.named() }, cols_of(now.env)),
{
    let h = How { t, named: now.s.named() };
    let before = read_table(b, t);
    let one = |f: Flow| f == before;
    let series = b.first.env.series;
    let forked = forked_of(t, of, runs, before);
    let cols = cols_of(now.env);
    assert(forked.cols =~= Seq::new(runs.len(), |i: int| cols_of(runs[i].after.env)));
    assert forall|i: int| 0 <= i < forked.plans.len() implies gives(
        #[trigger] forked.plans[i],
        h,
        forked.cols[i],
        series,
        then(one, forked.steps[i]),
    ) && tidy(forked.plans[i], h, forked.cols[i]) by {
        let run = runs[i];
        let start = branch_start(b, of, runs.take(i));
        let steps = of[i].steps@;
        assert(ran_branch(b, of, runs, i));
        assert(branch_kept(b, of, runs, i, now, t));
        assert(run.pipe.turns().len() == 0);
        assert(run.pipe.turns() =~= Seq::empty());
        assert(is_for(t, run.before, start));
        assert(all_ready(t, 0, steps, run.been, steps.len()));
        let mid = How { t, named: run.after.s.named() };
        let inner = turned(
            Seq::empty(),
            led_by(reorders(before), 0, t, steps, run.been, steps.len()),
        );
        assert(!is_serial(series, 0, steps, steps.len() as int));
        assert(gives(run.made, mid, cols_of(run.after.env), series, inner));
        let after = then(one, forked.steps[i]);
        assert forall|f: Flow|
            f.cols == cols_of(run.after.env) && f.series == series && inner(
                f,
            ) implies #[trigger] after(f) by {
            assert(one(before) && (forked.steps[i])(before, f));
        }
        lemma_gives_weaker(run.made, mid, cols_of(run.after.env), series, inner, after);
        lemma_more(run.made, mid, h, cols_of(run.after.env), series, after);
    }
    assert(branches_give(forked, h, series, one));
    lemma_fork_alike_one(forked.cols[0], forked.cols[0]);
    lemma_gives_fork(r, made, forked, h, cols, series, one);
    let got = then(one, standing(fork_step(forked)));
    let want = then(may, standing(fork_rel(t, of, runs)));
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        want,
    ) by {
        lemma_once_may(b, t, h, may, w);
        assert(gives_so(p, h, w, at, cols, series, got));
        let f = Flow { cols, rows: table(w, p, at)->Ok_0, series };
        assert(got(f));
        let a = choose|a: Flow| #[trigger] one(a) && standing(fork_step(forked))(a, f);
        let meant = choose|meant: Flow| #[trigger]
            fork_step(forked)(before, meant) && super::columns_proof::stands_for(meant, f);
        assert(fork_rel(t, of, runs)(before, meant));
        assert(standing(fork_rel(t, of, runs))(before, f));
        assert(may(before));
    }
}

/// What branch `i` keeps, where all are ready.
pub(super) open spec fn branch_kept(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    i: int,
    now: Lower<'_>,
    t: Told,
) -> bool {
    let run = runs[i];
    branch_asks(b, of, runs, t) ==> {
        &&& run.before.text@ == b.first.text@
        &&& run.after.s.named().is_prefix_of(now.s.named())
    }
}

/// Where the branches up to one more are ready, so are those before it.
proof fn lemma_asks_fewer(b: Before<'_>, of: Seq<Pipeline>, runs: Seq<Branch<'_>>, t: Told, n: int)
    requires
        0 <= n <= runs.len(),
        branch_asks(b, of, runs, t),
    ensures
        branch_asks(b, of, runs.take(n), t),
{
    assert forall|j: int| 0 <= j < runs.take(n).len() implies all_ready(
        t,
        0,
        of[j].steps@,
        (#[trigger] runs.take(n)[j]).been,
        of[j].steps@.len(),
    ) by {
        assert(runs.take(n)[j] == runs[j]);
    }
}

/// The claim of a `FORK` stays so where its plan is placed and given a name.
pub(super) proof fn lemma_forked_eased(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    after: Lower<'_>,
    made: Json,
    now: Lower<'_>,
    placed: Json,
    r: Json,
)
    requires
        is_forked(b, of, runs, after, made),
        dressed(placed, made),
        now.env == after.env,
        now.aggs == after.aggs,
        now.text == after.text,
        now.last_cut == after.last_cut,
        now.names == after.names,
        r == placed && now.s.named() == after.s.named() || exists|name: Text| #[trigger]
            refers(r, name) && now.s.named() == after.s.named().push((name, placed)),
    ensures
        is_forked(b, of, runs, now, r),
{
    assert(after.s.named().is_prefix_of(now.s.named())) by {
        assert(now.s.named().subrange(0, after.s.named().len() as int) =~= after.s.named());
    }
    assert forall|t: Told| #[trigger] fork_ready(b, of, runs, t) implies kept_behind(b, now) by {
        assert(kept_behind(b, after));
        let n = b.first.s.named().len() as int;
        assert(now.s.named().subrange(0, n) =~= after.s.named().subrange(0, n));
    }
    assert forall|t: Told, may: spec_fn(Flow) -> bool|
        #![trigger fork_ready(b, of, runs, t), then(may, standing(fork_rel(t, of, runs)))]
        {
            let h = How { t, named: b.first.s.named() };
            let more = How { t, named: now.s.named() };
            fork_ready(b, of, runs, t) && gives(
                b.input,
                h,
                cols_of(b.first.env),
                b.first.env.series,
                may,
            ) ==> gives(
                r,
                more,
                cols_of(now.env),
                b.first.env.series,
                then(may, standing(fork_rel(t, of, runs))),
            ) && tidy(r, more, cols_of(now.env))
        } by {
        let h = How { t, named: b.first.s.named() };
        if fork_ready(b, of, runs, t) && gives(
            b.input,
            h,
            cols_of(b.first.env),
            b.first.env.series,
            may,
        ) {
            let whole = then(may, standing(fork_rel(t, of, runs)));
            let mid = How { t, named: after.s.named() };
            lemma_eased(
                made,
                placed,
                r,
                mid,
                How { t, named: now.s.named() },
                cols_of(after.env),
                b.first.env.series,
                whole,
            );
        }
    }
}

} // verus!

/// The same columns once more.
// unproved(library): the derived `Clone` of `Env` has no specification
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == *env,
)]
pub(super) fn env_again(env: &Env) -> Env {
    env.clone()
}

/// The name of the plan that the branches of a `FORK` read.
#[verus_spec]
fn fork_name(n: usize) -> String {
    let mut name = String::new();
    name.push_str("fork::");
    decimal(n as u64, &mut name);
    name
}

#[verus_verify]
impl Lower<'_> {
    /// `FORK`: the union of its branches, each of which reads the plan before it.
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(pipe).most is None,
            extends(*old(self), *final(self)),
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).aggs is None && final(self).last_cut == old(self).last_cut,
            of@.len() > 0 ==> exists|name: Text, runs: Seq<Branch<'_>>|
                #[trigger] is_forked(
                    Before { first: *old(self), name, input: plan.formal(), turns: old(pipe).turns() },
                    of@,
                    runs,
                    *final(self),
                    r.formal(),
                ) && is_unordered(
                    Before { first: *old(self), name, input: plan.formal(), turns: old(pipe).turns() },
                    of@,
                    runs,
                    *final(self),
                    *final(pipe),
                ),
    )]
    pub(super) fn fork(
        &mut self,
        plan: Plan,
        at: ByteSpan,
        of: &[Pipeline],
        rest: &[Step],
        pipe: &mut Pipe,
    ) -> Plan {
        proof_decl! {
            let ghost first = *self;
            let ghost input = plan.formal();
            let ghost turns = pipe.turns();
        }
        // Every branch has the rows in the order that they have before it.
        if pipe.order.is_empty() {
            self.carried.clear();
        }
        let carried = self.carried.clone();
        let order = pipe.order.clone();
        let last_cut = self.last_cut;
        let is_read = self.reads_branches(of, pipe.most, rest);
        pipe.order.clear();
        pipe.most = None;
        self.named = self.named.wrapping_add(1);
        let name = fork_name(self.named);
        let shared = self.s.plan(&name, plan, true);
        proof_decl! {
            let ghost b = Before { first, name: name@, input, turns };
            let ghost is_mine = true;
            let ghost mut runs: Seq<Branch<'_>> = Seq::empty();
        }
        let env = env_again(&self.env);
        let mut branches: Vec<(Plan, Env)> = Vec::new();
        let mut pipes: Vec<Pipe> = Vec::new();
        let mut n = 0;
        proof! {
            assert(self.s.named().subrange(0, self.s.named().len() as int) =~= self.s.named());
            assert(extends(first, *self)) by {
                let now = self.s.named();
                let m = first.s.named().len() as int;
                assert(now.subrange(0, m) =~= first.s.named());
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                is_mine,
                extends(first, *self),
                self.text@ == first.text@,
                first.aggs is None ==> self.aggs is None,
                b == (Before { first, name: name@, input, turns }),
                turns.len() == 0 ==> carried@.len() == 0 && order@.len() == 0,
                pipe.turns().len() == 0,
                pipe.most is None,
                last_cut == first.last_cut,
                pipes@.len() == n,
                forall|i: int| 0 <= i < n ==> (#[trigger] pipes@[i]) == runs[i].pipe,
                env == first.env,
                refers(shared.formal(), name@),
                runs.len() == n,
                branches@.len() == n,
                n == 0 ==> self.text@ == first.text@ && self.names == first.names && self.aggs == first.aggs && self.last_cut == first.last_cut
                    && self.s.named() == first.s.named().push((name@, input)),
                is_mine ==> forall|t: Told| #[trigger] branch_asks(b, of@, runs, t) ==> kept_so(b, *self),
                is_mine ==> forall|i: int| 0 <= i < n ==> #[trigger] ran_branch(b, of@, runs, i),
                forall|i: int, t: Told| 0 <= i < n ==> #[trigger] started_so(b, of@, runs, i, t),
                is_mine ==> forall|i: int, t: Told|
                    0 <= i < n ==> #[trigger] branch_kept(b, of@, runs, i, *self, t),
                forall|i: int| 0 <= i < n ==> {
                    &&& tags((#[trigger] branches@[i]).0.formal(), runs[i].made, i)
                    &&& meaning::stored(cols_of(runs[i].after.env), "_fork"@) == doubled("_fork"@)
                        ==> cols_of(branches@[i].1) == fork_columns(cols_of(runs[i].after.env))
                    &&& branches@[i].1.series == runs[i].after.env.series
                },
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            proof_decl! { let ghost head = *self; }
            self.env = env_again(&env);
            #[expect(
                clippy::assigning_clones,
                reason = "Verus has no specification of `clone_from`"
            )]
            {
                self.carried = carried.clone();
            }
            // Where its order is read behind the `FORK`, no `SORT` of a branch is left out
            // because a result shows all of its rows.
            self.last_cut = if is_read { 0 } else { last_cut };
            proof_decl! {
                let ghost before = *self;
                let ghost had = runs;
            }
            let again = shared.again();
            proof_decl! { let ghost read = again.formal(); }
            let mut own = Pipe {
                order: order.clone(),
                most: None,
            };
            proof_decl! { let ghost fresh = own; }
            proof! {
                if is_mine {
                    assert(own.turns().len() == order@.len());
                    assert forall|t: Told| #[trigger] branch_asks(b, of@, had, t) implies kept_so(b, before) by {
                        assert(kept_so(b, head));
                    }
                    lemma_branch_given(b, of@, had, before, fresh, again.formal());
                }
            }
            let given = Some(again);
            proof_decl! { let ghost passed = given; }
            let made = self.pipeline(&of[n], given, &mut own);
            proof! {
                if is_mine {
                    let start = branch_start(b, of@, had);
                    assert(passed is Some);
                    assert(passed->0.formal() == read);
                    assert(is_given(before, fresh, passed->0.formal(), start));
                }
            }
            proof_decl! {
                let ghost mid = *self;
                let ghost bare = made.formal();
            }
            let made = self.tagged(made, n);
            proof! {
                if is_mine {
                    let start = branch_start(b, of@, had);
                    let steps = of@[n as int].steps@;
                    assert(is_given(before, fresh, read, start) && start.from == 0);
                    let been = choose|been: Seq<Been<'_>>| #[trigger]
                        leads_by(before, start, steps, been, steps.len(), mid, own, bare);
                    let run = Branch { before, after: mid, pipe: own, been, made: bare };
                    runs = had.push(run);
                    assert(runs.take(n as int) =~= had);
                    assert forall|i: int, t: Told| 0 <= i <= n implies #[trigger] started_so(b, of@, runs, i, t) by {
                        if i < n {
                            assert(started_so(b, of@, had, i, t));
                            assert(runs.take(i) =~= had.take(i));
                            assert(runs[i] == had[i]);
                        } else if branch_asks(b, of@, had, t) {
                            assert(kept_so(b, before));
                        }
                    }
                    assert forall|i: int| 0 <= i <= n implies #[trigger] ran_branch(b, of@, runs, i) by {
                        assert(runs.take(i) =~= had.take(i));
                        if i < n {
                            assert(ran_branch(b, of@, had, i));
                            assert(runs[i] == had[i]);
                        } else {
                            assert(had.take(i) =~= had);
                        }
                    }
                    assert forall|t: Told| #[trigger] branch_asks(b, of@, runs, t) implies kept_so(b, *self)
                            && forall|i: int| 0 <= i <= n ==> #[trigger] runs[i].after.s.named().is_prefix_of(
                            self.s.named()) && runs[i].before.text@ == first.text@ by {
                        broadcast use {lemma_extends_refl, lemma_extends_trans};
                        lemma_asks_fewer(b, of@, runs, t, n as int);
                        assert(kept_so(b, before));
                        assert(is_for(t, before, start));
                        assert(runs[n as int] == run);
                        assert(all_ready(t, 0, steps, runs[n as int].been, steps.len()));
                        assert(mid.text@ == before.text@ && extends(before, mid) && mid.aggs is None);
                        assert(self.s == mid.s);
                        let base = b.first.s.named().push((b.name, b.input));
                        lemma_prefix_on(base, before.s.named(), self.s.named());
                        assert(kept_so(b, *self));
                        assert forall|i: int| 0 <= i <= n implies #[trigger] runs[i].after.s.named().is_prefix_of(
                            self.s.named()) && runs[i].before.text@ == first.text@ by {
                            if i < n {
                                assert(runs[i] == had[i]);
                                assert(branch_kept(b, of@, had, i, head, t));
                                lemma_prefix_on(runs[i].after.s.named(), before.s.named(), self.s.named());
                            }
                        }
                    }
                    assert forall|i: int, t: Told| 0 <= i <= n implies #[trigger] branch_kept(b, of@, runs, i, *self, t) by {
                        if branch_asks(b, of@, runs, t) {
                            assert(kept_so(b, *self));
                            assert(runs[i].after.s.named().is_prefix_of(self.s.named()));
                        }
                    }
                } else {
                    runs = had.push(Branch { before, after: mid, pipe: own, been: Seq::empty(), made: bare });
                }
            }
            proof_decl! { let ghost given = branches@; }
            proof_decl! { let ghost kept = *self; }
            proof! {
                broadcast use {lemma_extends_refl, lemma_extends_trans};
                assert(extends(before, kept));
                assert(extends(first, before));
            }
            branches.push((made, self.env_taken()));
            pipes.push(own);
            proof! {
                if is_mine {
                    assert forall|i: int, t: Told| 0 <= i <= n implies #[trigger] branch_kept(b, of@, runs, i, *self, t) by {
                        assert(branch_kept(b, of@, runs, i, kept, t));
                    }
                    assert forall|t: Told| #[trigger] branch_asks(b, of@, runs, t) implies kept_so(b, *self) by {
                        assert(kept_so(b, kept));
                    }
                }
                assert forall|i: int| 0 <= i < n + 1 implies {
                    &&& tags((#[trigger] branches@[i]).0.formal(), runs[i].made, i)
                    &&& meaning::stored(cols_of(runs[i].after.env), "_fork"@) == doubled("_fork"@)
                        ==> cols_of(branches@[i].1) == fork_columns(cols_of(runs[i].after.env))
                    &&& branches@[i].1.series == runs[i].after.env.series
                } by {
                    if i < n {
                        assert(branches@[i] == given[i]);
                        assert(runs[i] == had[i]);
                    }
                }
            }
            n += 1;
        }
        proof_decl! { let ghost exit = *self; }
        self.carried.clear();
        self.last_cut = last_cut;
        let branches = if is_read {
            self.in_order(branches, &pipes, "fork", at, pipe)
        } else {
            branches
        };
        proof_decl! {
            let ghost all = branches@;
            let ghost mid = *self;
        }
        let r = self.united(branches, true);
        proof! {
            if is_mine && of@.len() > 0 {
                let now = *self;
                let made = plans_each(all);
                let after = Seq::new(runs.len(), |i: int| cols_of(runs[i].after.env));
                assert(now.s == mid.s);
                assert forall|t: Told| #[trigger] fork_ready(b, of@, runs, t) implies kept_behind(b, now) by {
                    assert(branch_asks(b, of@, runs, t));
                    assert(kept_so(b, exit));
                    assert(kept_so(b, mid));
                    assert(first.s.named().is_prefix_of(now.s.named())) by {
                        let m = first.s.named().len() as int;
                        let more = first.s.named().push((name@, input));
                        assert(now.s.named().subrange(0, m) =~= more.subrange(0, m));
                        assert(more.subrange(0, m) =~= first.s.named());
                    }
                    assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i]).1.series by {
                        let run = runs[i];
                        let start = branch_start(b, of@, runs.take(i));
                        assert(ran_branch(b, of@, runs, i));
                        assert(branch_kept(b, of@, runs, i, exit, t));
                        lemma_asks_fewer(b, of@, runs, t, i);
                        assert(is_for(t, run.before, start));
                        assert(all_ready(t, 0, of@[i].steps@, run.been, of@[i].steps@.len()));
                        assert(!is_serial(false, 0, of@[i].steps@, of@[i].steps@.len() as int));
                        assert(!run.after.env.series);
                        assert(tags(all[i].0.formal(), runs[i].made, i));
                    }
                }
                assert forall|t: Told, may: spec_fn(Flow) -> bool|
                    #![trigger fork_ready(b, of@, runs, t), then(may, standing(fork_rel(t, of@, runs)))]
                    fork_ready(b, of@, runs, t) && gives(input, How { t, named: first.s.named() },
                        cols_of(first.env), first.env.series, may) implies gives(
                        r.formal(), How { t, named: now.s.named() }, cols_of(now.env), first.env.series,
                        then(may, standing(fork_rel(t, of@, runs))),
                    ) && tidy(r.formal(), How { t, named: now.s.named() }, cols_of(now.env)) by {
                    assert(branch_asks(b, of@, runs, t));
                    assert(kept_so(b, exit));
                    assert(kept_so(b, mid));
                    assert(leaves_fork(after));
                    {
                        let tagged = cols_each(all);
                        assert forall|i: int| 0 <= i < all.len() implies #[trigger] tagged[i]
                            == fork_columns(after[i]) by {
                            assert(tags(all[i].0.formal(), runs[i].made, i));
                            assert(meaning::stored(after[i], "_fork"@) == doubled("_fork"@));
                        }
                        assert forall|i: int| 0 <= i < all.len() implies alike(
                            #[trigger] tagged[i],
                            tagged[0],
                        ) by {
                            assert(alike(after[i], after[0]));
                            assert(tags(all[i].0.formal(), runs[i].made, i));
                            assert(tags(all[0].0.formal(), runs[0].made, 0));
                            lemma_fork_alike_one(after[i], after[0]);
                        }
                        assert(of_one_shape(tagged));
                        assert(alike(tagged[0], cols_of(now.env)));
                        assert(tags(all[0].0.formal(), runs[0].made, 0));
                    }
                    assert forall|i: int| 0 <= i < runs.len() implies branch_kept(b, of@, runs, i, now, t) by {
                        assert(branch_kept(b, of@, runs, i, exit, t));
                    }
                    assert forall|i: int| 0 <= i < made.len() implies tags((#[trigger] made[i]).formal(), runs[i].made, i) by {
                        assert(tags(all[i].0.formal(), runs[i].made, i));
                    }
                    assert(puts_together(r.formal(), made));
                    lemma_forked(b, of@, runs, made, now, r.formal(), t, may);
                }
                assert(runs.len() == of@.len());
                assert(forall|i: int| 0 <= i < runs.len() ==> #[trigger] ran_branch(b, of@, runs, i));
                assert(forall|t: Told| #[trigger] fork_ready(b, of@, runs, t) ==> kept_behind(b, now));
                assert(claims_union(b, of@, runs, now, r.formal()));
                assert(is_forked(b, of@, runs, now, r.formal()));
            }
        }
        r
    }
}
