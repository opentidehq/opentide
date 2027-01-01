//! A whole search: what its module gives is what Splunk would give.
//!
//! A pipeline is a walk over its stages: each one begins with the lowering and the table that the
//! one before left. Where something is said of every stage of the walk ([`told_walk`]), its last
//! table gives rows that the written meaning (`stages::pipeline`) allows, by one step for each
//! stage (`lemma_next`): `stages::run` of the first `n` stages is what may be, and
//! `staged::stage_said` carries it over the next.
//!
//! What is proved ([`search_said`]): for a run of Splunk's that is within what the stages are
//! proved for ([`ready`]), the plan `main` of the module gives the rows of a table that
//! `stages::whole_search` allows, in some order. The premises are of that run alone: of its
//! window, of its events, and of the rows that its stages may give.
//!
//! Splunk refuses some windows, and `whole_search` gives such a run no row. The first stage's plan
//! stops it, and each later stage's with it ([`refusal_said`], from [`super::stopped`]), where
//! `stopped::stops_on` names each stage.
//!
//! Left out, by name:
//! - a search that does not begin with `search`, and one with a stage that `staged::told_stage`
//!   does not name;
//! - that the module's tokenizers have the patterns that the lowering gives them
//!   (`words::spelled`), which is a premise.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::begun::{begun, first_ready, refuses, searches, starts, told_first};
#[cfg(verus_keep_ghost)]
use super::converted::writes_the_zone;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{
    apart, as_splunk, as_told, asks_of, cols_of, flow_in, flowing, flows, goes_on, lemma_a_flow,
    lemma_aside_goes_on, lemma_eased, lemma_flows_on, lemma_goes_on_after, lemma_goes_on_itself,
    lemma_goes_on_same, lemma_grown_flags, lemma_grown_goes_on, lemma_has_plans, names,
    order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{
    Flow, Searched, command, fails, lemma_one_more, lemma_pipeline_as_it_is, lemma_step_as_it_is,
    nothing, of_events, pipeline, run, whole_search,
};
#[cfg(verus_keep_ghost)]
use super::plain::Search;
use super::plain::{Does, Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::stopped::{
    carries, has_no_element, lemma_carries_eased, lemma_carries_on, lemma_carries_placed, lemma_first_stops,
    lemma_last_stops, refusals, stops, stops_on,
};
#[cfg(verus_keep_ghost)]
use super::staged::{
    given, in_reach, lemma_at, reached, runs_for, stage_said, stands, table_in_reach, told_stage,
};
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::words::spelled;
use super::{Lowering, Made, unioned, woven};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{module_says, says_plan};
use crate::profile::Profile;
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_less, lemma_table_of, table_of};
use opentide_core::ByteSpan;

verus! {

// ---- What is said
/// Whether something is said of a stage, for the lowering and the table that it begins with. The
/// first is a `search` that reads the index.
pub(in crate::spl) open spec fn told_at(
    was: Lowering,
    from: Table,
    of: Stage,
    first: bool,
) -> bool {
    if first {
        of.does matches Does::Search(Some(search)) && told_first(search)
    } else {
        &&& told_stage(cols_of(from), of)
        &&& runs_for(from.order, of)
        &&& stands(of, false)
        &&& writes_the_zone(was, of)
    }
}

/// Whether something is said of each stage of a walk.
pub(in crate::spl) open spec fn told_walk(of: Pipeline, walk: Seq<(Lowering, Table)>) -> bool {
    forall|i: int|
        0 <= i < walk.len() ==> told_at((#[trigger] walk[i]).0, walk[i].1, of.stages@[i], i == 0)
}

/// Whether a run is within what its first stage is proved for.
pub(in crate::spl) open spec fn first_within(g: Ground, whole: Whole, of: Stage) -> bool {
    of.does matches Does::Search(Some(search)) ==> first_ready(g, whole, search)
}

/// Whether the rows that each stage may give are within what the next is proved for.
pub(in crate::spl) open spec fn later_within(g: Ground, whole: Whole, of: Pipeline) -> bool {
    let s = asks_of(g, whole);
    forall|n: nat, f: Flow| #[trigger]
        run(s, of, n, f) && 0 < n < of.stages@.len() && rows_in(g, whole, f) ==> {
            &&& forall|i: int|
                0 <= i < f.rows.len() ==> in_reach(
                    s,
                    f.cols,
                    of.stages@[n as int],
                    #[trigger] f.rows[i],
                )
            &&& table_in_reach(s, f.cols, of.stages@[n as int], f.rows)
        }
}

/// Whether a run is within what the stages of a search are proved for: the window and the terms
/// of the first of its events, and each later stage of the rows that it may be given.
pub(in crate::spl) open spec fn ready(g: Ground, whole: Whole, of: Pipeline) -> bool {
    &&& first_within(g, whole, of.stages@[0])
    &&& later_within(g, whole, of)
}

/// Whether the runs of which the proof of a lowering says something are those.
pub(in crate::spl) open spec fn sees(me: Lowering, of: Pipeline) -> bool {
    forall|g: Ground| #[trigger] (me.whole().runs)(g) == ready(g, me.whole(), of)
}

/// The tables that the first `n` stages may give.
pub(in crate::spl) open spec fn after(whole: Whole, of: Pipeline, n: nat) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow| (whole.runs)(g) && rows_in(g, whole, f) && run(asks_of(g, whole), of, n, f)
}

/// What a lowering that has walked over some stages says of its table.
#[verifier::opaque]
pub(in crate::spl) open spec fn walked(
    was: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
    me: Lowering,
    table: Table,
) -> bool {
    starts(was) && sees(was, of) && told_walk(of, walk) && 0 < walk.len() ==> {
        &&& goes_on(me, was)
        &&& walk.len() == 1 ==> cols_of(table) == of_events() && table.order is By
        &&& cut_free(me, was) ==> flows(me, table, after(was.whole(), of, walk.len()))
        &&& cut_free(me, was) && was.speaks_spl() && stages_stop(of, walk.len()) ==> stops(
            me,
            table,
            refusals(was.whole(), first_of(of)),
        )
    }
}

/// The search that a pipeline begins with, where it begins with one.
pub(in crate::spl) open spec fn first_of(of: Pipeline) -> Search {
    match of.stages@[0].does {
        Does::Search(Some(search)) => search,
        _ => arbitrary(),
    }
}

/// Whether the first `n` stages are of kinds whose plan stops where the one before it does.
pub(in crate::spl) open spec fn stages_stop(of: Pipeline, n: nat) -> bool {
    forall|i: int| 0 < i < n ==> stops_on(#[trigger] of.stages@[i])
}

/// Whether each stage of a walk begins with what the ones before it left: a table of which
/// [`walked`] is so, as far as something is said of those.
pub(in crate::spl) open spec fn follows(
    was: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
) -> bool {
    forall|i: int|
        0 < i < walk.len() ==> walked(was, of, walk.take(i), (#[trigger] walk[i]).0, walk[i].1)
}

/// Whether something is said of each stage of a search, whatever the lowering's tables between
/// them are, as long as they say what the meaning allows there.
pub(in crate::spl) open spec fn told_whole(was: Lowering, of: Pipeline) -> bool {
    &&& of.stages@.len() > 0
    &&& forall|walk: Seq<(Lowering, Table)>|
        walk.len() == of.stages@.len() && #[trigger] follows(was, of, walk) ==> told_walk(of, walk)
}

/// Whether a lowering is one that has read nothing yet, of SPL's profile.
pub(in crate::spl) closed spec fn fresh(me: Lowering, of: Pipeline) -> bool {
    &&& starts(me)
    &&& sees(me, of)
    &&& me.speaks_spl()
    &&& me.session.named().len() == 0
    &&& me.cut_parts().len() == 0
    &&& me.guesses().len() == 0
}

/// The zone of a search, as the definition has it.
pub(in crate::spl) open spec fn zone_in(of: Option<String>) -> Option<Text> {
    match of {
        Some(zone) => Some(zone@),
        None => None,
    }
}

/// What does not change in a search, where the runs are those that it is proved for.
pub(in crate::spl) open spec fn whole_of(zone: Option<Text>, read: Text, of: Pipeline) -> Whole {
    let bare = Whole { zone, read, runs: |g: Ground| false };
    Whole { runs: |g: Ground| ready(g, bare, of), ..bare }
}

/// Whether something is said of each stage of a search, whatever lowering it begins with.
pub(in crate::spl) open spec fn told_any(of: Pipeline) -> bool {
    forall|was: Lowering| #[trigger] fresh(was, of) ==> told_whole(was, of)
}

/// Whether the rows of a module's plan are, in some order, those of a table that the meaning
/// allows of the whole search.
pub(in crate::spl) open spec fn rows_said(s: Searched, of: Pipeline, rows: Fate<Tuples>) -> bool {
    rows matches Ok(rows) && exists|found: Seq<int>, cols: Layout|
        is_order(found, rows.len()) && whole_search(s, of, #[trigger] flow_in(cols, rows, found))
}

/// What is said of a module: in every run of Splunk's that is within what the search is proved
/// for, its last plan gives the rows of the search, wherever it is asked.
pub(in crate::spl) open spec fn search_said(m: means::Module, whole: Whole, of: Pipeline) -> bool {
    &&& m.plans.contains_key("main"@)
    &&& spelled(m.tokenizers, m.tokenizers) ==> forall|w: World, at: Scope|
        w.module == m && w.left >= m.plans.dom().len() && admits(m, w.env) && as_splunk(ground(w))
            && ready(ground(w), whole, of) ==> rows_said(
            asks_of(ground(w), whole),
            of,
            #[trigger] gives_table(w, m.plans["main"@], at),
        )
}

/// What is said of a module for the runs whose window Splunk refuses: the last plan stops each,
/// as Splunk fails the search, wherever it is asked.
pub(in crate::spl) open spec fn refusal_said(m: means::Module, whole: Whole, of: Pipeline) -> bool {
    &&& m.plans.contains_key("main"@)
    &&& forall|w: World, at: Scope|
        w.module == m && w.left >= m.plans.dom().len() && admits(m, w.env) && refuses(
            ground(w),
            whole,
            first_of(of),
        ) ==> #[trigger] gives_table(w, m.plans["main"@], at) == Err::<Tuples, Stop>(Stop::Run)
}

// ---- The walk
/// Whether a run is within what a search is proved for goes by its zone and its text alone.
proof fn lemma_sees(me: Lowering, zone: Option<Text>, read: Text, of: Pipeline)
    requires
        me.whole() == whole_of(zone, read, of),
    ensures
        sees(me, of),
{
    let (bare, whole) = (Whole { zone, read, runs: |g: Ground| false }, me.whole());
    assert forall|g: Ground| #[trigger] (whole.runs)(g) == ready(g, whole, of) by {
        assert(asks_of(g, bare) == asks_of(g, whole));
        assert forall|f: Flow| #[trigger] rows_in(g, bare, f) == rows_in(g, whole, f) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies super::flows::is_row(
                g,
                bare,
                f.cols,
                #[trigger] f.rows[i],
            ) == super::flows::is_row(g, whole, f.cols, f.rows[i]) by {}
        }
    }
}

/// What a table says for the runs of which something is said.
proof fn lemma_known_runs(
    me: Lowering,
    table: Table,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, table, may),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(table) && rows_in(g, me.whole(), f) && (me.whole().runs)(
                g,
            ) ==> more(g, f),
    ensures
        flows(me, table, more),
{
    reveal(flows);
    let (of, cols) = (me.whole(), cols_of(table));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), table.order, values) && table_of(
            table.plan.formal(),
            names(me),
            as_told(of, cols, table.order, values, may),
        );
    let (a, b) = (
        as_told(of, cols, table.order, values, may),
        as_told(of, cols, table.order, values, more),
    );
    assert(table_of(table.plan.formal(), names(me), b)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(table.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && b(ground(w), rows)) by {
            let g = ground(w);
            super::flows::lemma_declared(me, w);
            let rows = gives_table(w, p, at)->Ok_0;
            assert(a(g, rows));
            assert(flowing(g, of, cols, table.order, values, may, rows));
            assert forall|found: Seq<int>|
                super::flows::may_run(g, table.order, values, rows, found) && may(
                    g,
                    flow_in(cols, rows, found),
                ) implies #[trigger] more(g, flow_in(cols, rows, found)) by {
                assert(rows_in(g, of, flow_in(cols, rows, found)));
            }
        }
    }
}

/// After the first stage.
proof fn lemma_first(was: Lowering, of: Pipeline, from: Table, me: Lowering, table: Table)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does matches Does::Search(Some(search)) ==> begun(was, me, table, search),
    ensures
        walked(was, of, seq![(was, from)], me, table),
{
    reveal(walked);
    let walk = seq![(was, from)];
    let whole = was.whole();
    if starts(was) && sees(was, of) && told_walk(of, walk) {
        assert(told_at(walk[0].0, walk[0].1, of.stages@[0], true));
        let stage = of.stages@[0];
        let search = match stage.does {
            Does::Search(Some(search)) => search,
            _ => arbitrary(),
        };
        assert forall|g: Ground| #[trigger] (whole.runs)(g) implies first_ready(
            g,
            whole,
            search,
        ) by {
            assert(ready(g, whole, of));
        }
        lemma_goes_on_same(me, was);
        if was.speaks_spl() {
            lemma_first_stops(me, whole, table, search);
        }
        let (may, more) = (searches(whole, search), after(whole, of, 1));
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(table) && rows_in(g, whole, f) && (whole.runs)(
                g,
            ) implies more(g, f) by {
            let s = asks_of(g, whole);
            assert(command(s, stage, true, nothing(), f));
            lemma_step_as_it_is(s, of, 0, nothing(), f);
            assert(run(s, of, 0, nothing())) by {
                let start = seq![nothing()];
                assert(super::meaning::stages::through(start, 0) && super::meaning::stages::chained(
                    s,
                    of,
                    start,
                ) && start.last() == nothing());
            }
            lemma_one_more(s, of, 0, nothing(), f);
        }
        lemma_known_runs(me, table, may, more);
    }
}

/// After one stage more.
#[verifier::spinoff_prover]
proof fn lemma_next(
    was: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
    mid: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
)
    requires
        walked(was, of, walk, mid, from),
        0 < walk.len() < of.stages@.len(),
        stage_said(mid, from, me, to, of.stages@[walk.len() as int], false) || !told_stage(
            cols_of(from),
            of.stages@[walk.len() as int],
        ),
        told_stage(cols_of(from), of.stages@[walk.len() as int]) && stops_on(
            of.stages@[walk.len() as int],
        ) && has_no_element(mid) && cut_free(me, mid) ==> carries(mid, from, me, to),
    ensures
        walked(was, of, walk.push((mid, from)), me, to),
{
    reveal(walked);
    let n = walk.len();
    let more = walk.push((mid, from));
    let whole = was.whole();
    let stage = of.stages@[n as int];
    if starts(was) && sees(was, of) && told_walk(of, more) {
        assert(told_walk(of, walk)) by {
            assert forall|i: int| 0 <= i < walk.len() implies told_at(
                (#[trigger] walk[i]).0,
                walk[i].1,
                of.stages@[i],
                i == 0,
            ) by {
                assert(more[i] == walk[i]);
            }
        }
        assert(told_at(more[n as int].0, more[n as int].1, stage, false));
        super::begun::lemma_starts_alone(was);
        lemma_goes_on_after(me, mid, was);
        lemma_goes_on_same(mid, was);
        lemma_goes_on_same(me, was);
        if cut_free(me, was) {
            let may = after(whole, of, n);
            assert(flows(mid, from, may));
            let cols = cols_of(from);
            assert(reached(whole, cols, stage, may)) by {
                assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies {
                    &&& table_in_reach(asks_of(g, whole), cols, stage, f.rows)
                    &&& forall|i: int|
                        0 <= i < f.rows.len() ==> in_reach(
                            asks_of(g, whole),
                            cols,
                            stage,
                            #[trigger] f.rows[i],
                        )
                } by {
                    assert(ready(g, whole, of));
                    assert(run(asks_of(g, whole), of, n, f));
                }
            }
            let next = given(whole, stage, false, may);
            assert(flows(me, to, next));
            let all = after(whole, of, n + 1);
            assert forall|g: Ground, f: Flow| #[trigger]
                next(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) && (whole.runs)(
                    g,
                ) implies all(g, f) by {
                let s = asks_of(g, whole);
                let before = choose|before: Flow| #[trigger]
                    may(g, before) && command(s, stage, false, before, f);
                lemma_step_as_it_is(s, of, n as int, before, f);
                lemma_one_more(s, of, n, before, f);
            }
            lemma_known_runs(me, to, next, all);
        }
    }
}

/// What a stage leaves, at its place and with a plan that may have got a name, is what it gave.
proof fn lemma_settled(
    was: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
    mid: Lowering,
    from: Table,
    left: Lowering,
    placed: Table,
    me: Lowering,
    to: Table,
)
    requires
        walked(was, of, walk, mid, from),
        left.stays_but_aside(mid),
        cut_free(left, mid),
        placed == (Table { plan: placed.plan, ..from }),
        placed.plan == from.plan || crate::made::dressed(placed.plan.formal(), from.plan.formal()),
        me == (Lowering { session: me.session, ..left }),
        to == (Table { plan: to.plan, ..placed }),
        to.plan == placed.plan && me.session.named() == left.session.named() || exists|name: Text|
            !crate::session::is_named(left.session.named(), name) && name != "main"@
                && me.session.named() == left.session.named().push((name, placed.plan.formal()))
                && #[trigger] crate::session::refers(to.plan.formal(), name),
        me.session.speaks() == left.session.speaks(),
        me.session.alone() == left.session.alone(),
        me.session.large() == left.session.large(),
        me.session.cuts() == left.session.cuts(),
    ensures
        walked(was, of, walk, me, to),
{
    reveal(walked);
    lemma_aside_goes_on(left, mid);
    lemma_eased(left, placed, me, to);
    lemma_carries_on(mid, left, from);
    lemma_carries_placed(left, from, placed);
    lemma_carries_eased(left, placed, me, to);
    if starts(was) && sees(was, of) && told_walk(of, walk) && 0 < walk.len() {
        lemma_goes_on_after(left, mid, was);
        lemma_goes_on_after(me, left, was);
        if cut_free(me, was) {
            let may = after(was.whole(), of, walk.len());
            lemma_flows_on(left, mid, from, may);
            if placed.plan != from.plan {
                lemma_at(left, from, placed, may);
            }
            assert(flows(left, placed, may));
        }
    }
}

/// A walk with one stage more follows itself.
proof fn lemma_follows(
    was: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
    mid: Lowering,
    from: Table,
)
    requires
        follows(was, of, walk),
        walked(was, of, walk, mid, from),
    ensures
        follows(was, of, walk.push((mid, from))),
{
    let more = walk.push((mid, from));
    assert forall|i: int| 0 < i < more.len() implies walked(
        was,
        of,
        more.take(i),
        (#[trigger] more[i]).0,
        more[i].1,
    ) by {
        if i < walk.len() {
            assert(more[i] == walk[i]);
            assert(more.take(i) =~= walk.take(i));
        } else {
            assert(more.take(i) =~= walk);
        }
    }
}

/// A walk may as well begin before the flags are put aside.
proof fn lemma_begins(
    was: Lowering,
    begin: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
    me: Lowering,
    table: Table,
)
    requires
        walked(begin, of, walk, me, table),
        begin == (Lowering { negated: false, loose: false, timed: begin.timed, ..was }),
        begin.timed@.len() == 0,
    ensures
        walked(was, of, walk, me, table),
{
    reveal(walked);
    if starts(was) && sees(was, of) && told_walk(of, walk) && 0 < walk.len() {
        super::begun::lemma_starts(was, begin);
        lemma_grown_flags(begin, was);
        lemma_grown_goes_on(begin, was);
        lemma_goes_on_after(me, begin, was);
    }
}

/// The flags that a pipeline puts aside change nothing of what it says.
proof fn lemma_around(
    was: Lowering,
    begin: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
    end: Lowering,
    me: Lowering,
    table: Table,
)
    requires
        walked(begin, of, walk, end, table),
        begin == (Lowering { negated: false, loose: false, timed: begin.timed, ..was }),
        begin.timed@.len() == 0,
        me == (Lowering { negated: was.negated, loose: was.loose, timed: was.timed, ..end }),
    ensures
        walked(was, of, walk, me, table),
{
    reveal(walked);
    if starts(was) && sees(was, of) && told_walk(of, walk) && 0 < walk.len() {
        super::begun::lemma_starts(was, begin);
        lemma_goes_on_same(end, begin);
        lemma_grown_flags(begin, was);
        lemma_grown_goes_on(begin, was);
        lemma_grown_flags(me, end);
        lemma_grown_goes_on(me, end);
        lemma_goes_on_after(end, begin, was);
        lemma_goes_on_after(me, end, was);
        if cut_free(me, was) {
            lemma_flows_on(me, end, table, after(was.whole(), of, walk.len()));
        }
        lemma_carries_on(end, me, table);
    }
}

// ---- The module
/// As many plans as have a name of their own are in the module.
proof fn lemma_enough(named: Seq<(Text, formal::Json)>, all: Set<Text>)
    requires
        all.finite(),
        forall|i: int, j: int|
            0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0,
        forall|i: int| 0 <= i < named.len() ==> all.contains((#[trigger] named[i]).0),
    ensures
        all.len() >= named.len(),
    decreases named.len(),
{
    if named.len() > 0 {
        let rest = named.drop_last();
        let name = named.last().0;
        assert forall|i: int| 0 <= i < rest.len() implies all.remove(name).contains(
            (#[trigger] rest[i]).0,
        ) by {
            assert(rest[i] == named[i]);
            assert(named[i].0 != named[named.len() - 1].0);
        }
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[j]).0 by {
            assert(rest[i] == named[i] && rest[j] == named[j]);
        }
        assert(all.contains(named[named.len() - 1].0));
        lemma_enough(rest, all.remove(name));
    }
}

/// The plans of a module that a lowering wrote, each under its name.
proof fn lemma_written(named: Seq<(Text, formal::Json)>, main: formal::Json, m: means::Module)
    requires
        apart(named),
        module_says(m, named.push(("main"@, main))),
    ensures
        m.plans.contains_key("main"@),
        says_plan(main, m.plans["main"@]),
        forall|i: int|
            0 <= i < named.len() ==> {
                let one = #[trigger] named[i];
                m.plans.contains_key(one.0) && says_plan(one.1, m.plans[one.0])
            },
{
    let all = named.push(("main"@, main));
    crate::made::lemma_under(all, "main"@, all.len() - 1);
    assert(m.plans.dom().contains("main"@));
    assert forall|i: int| 0 <= i < named.len() implies {
        let one = #[trigger] named[i];
        m.plans.contains_key(one.0) && says_plan(one.1, m.plans[one.0])
    } by {
        let one = named[i];
        assert(all[i] == one);
        assert forall|k: int| i < k < all.len() implies (#[trigger] all[k]).0 != one.0 by {
            if k < named.len() {
                assert(all[k] == named[k]);
            }
        }
        crate::made::lemma_under(all, one.0, i);
        assert(m.plans.dom().contains(one.0));
    }
}

/// The module of a search says the search.
#[verifier::spinoff_prover]
proof fn lemma_search_said(
    was: Lowering,
    of: Pipeline,
    walk: Seq<(Lowering, Table)>,
    me: Lowering,
    table: Table,
    m: means::Module,
)
    requires
        fresh(was, of),
        told_whole(was, of),
        walk.len() == of.stages@.len(),
        follows(was, of, walk),
        walked(was, of, walk, me, table),
        me.cut_parts().len() == 0,
        me.guesses().len() == 0,
        module_says(m, me.session.named().push(("main"@, table.plan.formal()))),
        m.tokenizers == me.session.cuts(),
    ensures
        search_said(m, was.whole(), of),
        stages_stop(of, of.stages@.len()) ==> refusal_said(m, was.whole(), of),
{
    reveal(walked);
    assert(told_walk(of, walk));
    let (whole, named) = (was.whole(), me.session.named());
    lemma_goes_on_same(me, was);
    assert(cut_free(me, was)) by {
        assert(me.cut_parts() =~= was.cut_parts());
        assert(me.guesses() =~= was.guesses());
    }
    assert(apart(was.session.named()));
    lemma_written(named, table.plan.formal(), m);
    if stages_stop(of, of.stages@.len()) {
        assert forall|w: World, at: Scope|
            w.module == m && w.left >= m.plans.dom().len() && admits(m, w.env) && refuses(
                ground(w),
                whole,
                first_of(of),
            ) implies #[trigger] gives_table(w, m.plans["main"@], at) == Err::<Tuples, Stop>(
            Stop::Run,
        ) by {
            lemma_enough(named, m.plans.dom());
            lemma_last_stops(me, table, refusals(whole, first_of(of)), w, m.plans["main"@]);
        }
    }
    let may = after(whole, of, of.stages@.len());
    assert(flows(me, table, may));
    if spelled(m.tokenizers, m.tokenizers) {
        assert forall|w: World, at: Scope|
            w.module == m && w.left >= m.plans.dom().len() && admits(m, w.env) && as_splunk(
                ground(w),
            ) && ready(ground(w), whole, of) implies rows_said(
            asks_of(ground(w), whole),
            of,
            #[trigger] gives_table(w, m.plans["main"@], at),
        ) by {
            let g = ground(w);
            lemma_enough(named, m.plans.dom());
            assert((whole.runs)(g));
            lemma_has_plans(me, w);
            lemma_rows_said(me, table, of, may, w, m.plans["main"@], at);
            let rows = gives_table(w, m.plans["main"@], at)->Ok_0;
            let found = choose|found: Seq<int>|
                is_order(found, rows.len()) && #[trigger] may(
                    g,
                    flow_in(cols_of(table), rows, found),
                );
            let f = flow_in(cols_of(table), rows, found);
            lemma_pipeline_as_it_is(asks_of(g, whole), of, f);
            assert(told_at(walk[0].0, walk[0].1, of.stages@[0], true));
            assert(!fails(asks_of(g, whole), of));
            assert(whole_search(asks_of(g, whole), of, f));
        }
    }
}

/// The plan of a table gives its rows in an order that is allowed.
proof fn lemma_rows_said(
    me: Lowering,
    table: Table,
    of: Pipeline,
    may: spec_fn(Ground, Flow) -> bool,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        flows(me, table, may),
        has_plans(w, names(me)),
        says_plan(table.plan.formal(), p),
    ensures
        gives_table(w, p, at) matches Ok(rows) && exists|found: Seq<int>|
            is_order(found, rows.len()) && #[trigger] may(
                ground(w),
                flow_in(cols_of(table), rows, found),
            ),
{
    reveal(flows);
    let (whole, cols) = (me.whole(), cols_of(table));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), table.order, values) && table_of(
            table.plan.formal(),
            names(me),
            as_told(whole, cols, table.order, values, may),
        );
    let told = as_told(whole, cols, table.order, values, may);
    lemma_table_of(w, table.plan.formal(), p, at, names(me), told);
    let rows = gives_table(w, p, at)->Ok_0;
    let found = lemma_a_flow(ground(w), whole, cols, table.order, values, may, rows);
    assert(may(ground(w), flow_in(cols, rows, found)));
}

/// The runs that a search is proved for, for its lowering to keep.
#[cfg(verus_keep_ghost)]
fn runs_of(zone: &Option<String>, read: &str, of: &Pipeline) -> (r: Ghost<super::held::Runs>)
    ensures
        r@ == whole_of(zone_in(*zone), read@, *of).runs,
{
    Ghost(whole_of(zone_in(*zone), read@, *of).runs)
}

} // verus!

// ---- The code
/// A part of the search as it is written, which the module is held to.
#[verus_verify]
pub(super) enum Seen {
    /// A stage.
    Stage(ByteSpan),
    /// A connective over these parts.
    Connective(ByteSpan, Connective, Vec<ByteSpan>),
}

/// What is known of a search beside its stages.
#[verus_verify]
pub(super) struct Query<'q> {
    /// Its text, as it is written.
    pub(super) source: &'q str,
    /// The same with its macros expanded.
    pub(super) read: &'q str,
    /// The time zone of the user it runs as, where it is known.
    pub(super) zone: Option<String>,
    /// What was read of the context.
    pub(super) used: Vec<String>,
    /// Its stages and connectives.
    pub(super) seen: Vec<Seen>,
}

/// The module of a search, by the profile of its language.
///
/// # Errors
///
/// When the text is too long to say places in.
#[verus_spec(r =>
    ensures
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 && it.large@.len() == 0
            && it.guessed@.len() == 0 && profile.says().language == "spl"@ && told_any(*of)
            ==> search_said(it.module@, whole_of(zone_in(query.zone), query.read@, *of), *of)
                && (stages_stop(*of, of.stages@.len()) ==> refusal_said(it.module@, whole_of(zone_in(query.zone), query.read@, *of), *of)),
)]
pub(super) fn lowered(
    profile: &'static Profile,
    query: Query<'_>,
    of: &Pipeline,
) -> Result<Lowered, Refused> {
    let lowering = started(profile, query, of);
    module_of(lowering, of)
}

/// The lowering of a search of which no stage is read.
#[verus_spec(r =>
    ensures
        r.whole() == whole_of(zone_in(query.zone), query.read@, *of),
        profile.says().language == "spl"@ ==> fresh(r, *of),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof alone asks for the stages")
)]
fn started<'q>(profile: &'static Profile, query: Query<'q>, of: &Pipeline) -> Lowering<'q> {
    let mut session = Session::new(profile, query.source);
    proof_decl! { let ghost begin = session; }
    let (seen, used) = (query.seen, query.used);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            session.keeps(begin),
    ))]
    for one in seen {
        match one {
            Seen::Stage(at) => session.stage(at),
            Seen::Connective(at, what, parts) => session.connective(at, what, &parts),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            session.keeps(begin),
    ))]
    for one in used {
        session.used(one);
    }
    let lowering = Lowering {
        #[cfg(verus_keep_ghost)]
        runs: runs_of(&query.zone, query.read, of),
        session,
        read: query.read,
        zone: query.zone,
        plans: 0,
        element: None,
        noted: Vec::new(),
        negated: false,
        loose: false,
        timed: Vec::new(),
        guessed: Vec::new(),
        emptied: false,
    };
    proof! {
        lowering.session.lemma_speaks();
        super::begun::lemma_begins_empty(lowering);
        lemma_sees(lowering, zone_in(query.zone), query.read@, *of);
    }
    lowering
}

/// The module of a search that is read.
///
/// # Errors
///
/// When the text is too long to say places in.
#[verus_spec(r =>
    ensures
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 && it.large@.len() == 0
            && it.guessed@.len() == 0 && fresh(lowering, *of) && told_whole(lowering, *of)
            ==> search_said(it.module@, lowering.whole(), *of)
                && (stages_stop(*of, of.stages@.len()) ==> refusal_said(it.module@, lowering.whole(), *of)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::question_mark, reason = "Verus has no `?`")
)]
pub(super) fn module_of(lowering: Lowering<'_>, of: &Pipeline) -> Result<Lowered, Refused> {
    let mut lowering = lowering;
    proof_decl! { let ghost was = lowering; }
    let table = lowering.pipeline(of);
    proof_decl! { let ghost (me, last) = (lowering, table); }
    let guessed = lowering.guessed;
    let lowered = match lowering.session.finish_boxing(table.plan) {
        Ok(lowered) => lowered,
        Err(why) => return Err(why),
    };
    let r = Lowered { guessed, ..lowered };
    proof! {
        if r.as_drafted && r.unread@.len() == 0 && r.large@.len() == 0 && r.guessed@.len() == 0
            && fresh(was, *of) && told_whole(was, *of) {
            let walk = choose|walk: Seq<(Lowering, Table)>|
                walk.len() == of.stages@.len() && follows(was, *of, walk) && #[trigger] walked(
                    was, *of, walk, me, last,
                );
            lemma_search_said(was, *of, walk, me, last, r.module@);
        }
    }
    Ok(r)
}

#[verus_verify]
impl Lowering<'_> {
    /// Every stage, one after the other.
    #[verus_spec(r =>
        ensures
            exists|walk: Seq<(Lowering, Table)>|
                walk.len() == of.stages@.len() && follows(*old(self), *of, walk) && #[trigger] walked(
                    *old(self),
                    *of,
                    walk,
                    *final(self),
                    r,
                ),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::mem_replace_with_default,
            reason = "Verus has no contract for `take`"
        )
    )]
    pub(super) fn pipeline(&mut self, of: &Pipeline) -> Table {
        proof_decl! { let ghost was = *self; }
        let negated = self.negated;
        let loose = self.loose;
        let timed = std::mem::replace(&mut self.timed, Vec::new());
        self.negated = false;
        self.loose = false;
        proof_decl! {
            let ghost begin = *self;
            let ghost mut walk: Seq<(Lowering, Table)> = Seq::empty();
        }
        let mut table = Table::nothing();
        let mut i = 0;
        proof! { reveal(walked); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.stages@.len(),
                walk.len() == i,
                i == 0 ==> *self == begin,
                walked(begin, *of, walk, *self, table),
                follows(begin, *of, walk),
            decreases of.stages@.len() - i,
        ))]
        while i < of.stages.len() {
            let stage = &of.stages[i];
            proof_decl! { let ghost (mid, from) = (*self, table); }
            let made = self.one_stage(of, i, stage, table);
            proof_decl! { let ghost (done, gave) = (*self, made.table); }
            proof! {
                if i == 0 {
                    lemma_first(begin, *of, from, done, gave);
                    assert(walk.push((mid, from)) =~= seq![(begin, from)]);
                } else {
                    lemma_next(begin, *of, walk, mid, from, done, gave);
                }
                lemma_follows(begin, *of, walk, mid, from);
                walk = walk.push((mid, from));
            }
            let Made {
                table: given,
                left_out,
            } = made;
            let plan = match left_out {
                Some(why) => {
                    self.session.leave_out(stage.at.span, why);
                    given.plan
                }
                None => given.plan.at(stage.at.span, &stage.at.via),
            };
            proof_decl! {
                let ghost left = *self;
                let ghost placed = Table { plan, ..gave };
            }
            table = Table {
                plan: self.session.eased(plan),
                columns: given.columns,
                closed: given.closed,
                clock: given.clock,
                arrival: given.arrival,
                order: given.order,
                listed: given.listed,
            };
            proof! {
                lemma_settled(begin, *of, walk, done, gave, left, placed, *self, table);
            }
            i += 1;
        }
        proof_decl! { let ghost end = *self; }
        self.negated = negated;
        self.loose = loose;
        self.timed = timed;
        proof! {
            lemma_around(was, begin, *of, walk, end, *self, table);
            assert forall|k: int| 0 < k < walk.len() implies walked(
                was,
                *of,
                walk.take(k),
                (#[trigger] walk[k]).0,
                walk[k].1,
            ) by {
                lemma_begins(was, begin, *of, walk.take(k), walk[k].0, walk[k].1);
            }
        }
        table
    }

    /// The stage at a place of a pipeline.
    #[verus_spec(r =>
        requires
            i < of.stages@.len(),
            *stage == of.stages@[i as int],
        ensures
            i == 0 ==> (stage.does matches Does::Search(Some(search)) ==> begun(
                *old(self),
                *final(self),
                r.table,
                search,
            )),
            i > 0 ==> stage_said(*old(self), table, *final(self), r.table, *stage, false)
                || !told_stage(cols_of(table), *stage),
            i > 0 && told_stage(cols_of(table), *stage) && stops_on(*stage) && has_no_element(*old(self))
                && cut_free(*final(self), *old(self))
                ==> carries(*old(self), table, *final(self), r.table),
    )]
    fn one_stage(&mut self, of: &Pipeline, i: usize, stage: &Stage, table: Table) -> Made {
        match &stage.does {
            Does::Search(Some(search)) if i == 0 => Made {
                table: self.events(search),
                left_out: None,
            },
            // Splunk runs both as one search over the events, with no end to the rows.
            Does::Append(Some(more)) => {
                if streams_both(of, i, stage) {
                    self.woven_rows(more, table)
                } else {
                    self.stage(stage, table, i == 0)
                }
            }
            _ => self.stage(stage, table, i == 0),
        }
    }

    /// The events of two searches as one.
    // unproved(pending #5244): the union of two streams of events is not yet put in the whole.
    #[verus_verify(external_body)]
    fn woven_rows(&mut self, more: &Pipeline, table: Table) -> Made {
        let inner = self.pipeline(more);
        unioned::union(vec![table, inner], true).into()
    }
}

/// Whether an `append` and the stages before it only stream events.
// unproved(pending #5244)
#[verus_verify(external_body)]
fn streams_both(of: &Pipeline, i: usize, stage: &Stage) -> bool {
    woven::streams_up_to(of, i) && woven::does_stream(stage)
}
