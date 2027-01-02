//! A whole search: what its module gives is what Splunk would give.
//!
//! Something is said of a search where something is said of each of its stages, for the columns
//! and the order that the stages before it leave ([`told_whole`]). Both are read from the search
//! alone ([`super::laid`]), so that no lowering and no table is in the condition. The lowering's
//! tables then have those columns (`walked`), and the last one gives rows that the written meaning
//! (`stages::pipeline`) allows, by one step for each stage (`lemma_next`): `stages::run` of the
//! first `n` stages is what may be, and `staged::stage_said` carries it over the next.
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
//! Of a search that begins with `makeresults`, something is said where nothing stands after the
//! command's name but a `count=` of at most 1000, for a run that starts at a whole second ([`super::started`]).
//! Of one that begins with `inputlookup`, it is said where [`super::filed`]'s `told_file` names
//! the stage, for a run whose file is within reach (`file_in_reach`).
//!
//! A macro that nobody gave, `transaction` and `timechart`, as a stage, are a box
//! ([`super::boxed`]): **of the box itself nothing
//! is said**. Any table may follow it, and what is said is of the stages before it, for a
//! run in which each box answers with rows of fields (`boxes_answer`). Only another box may stand
//! after it ([`follows_box`]), and a refused window is not said of a search with one.
//!
//! Left out, by name:
//! - a search that begins with neither `search`, `tstats`, an `inputlookup` that is told, a
//!   `makeresults` with nothing after its name but a `count=` nor a macro, and one with a stage that
//!   `staged::told_stage` does not name;
//! - one with a stage after a box that is none;
//! - a run whose window Splunk refuses, of a search that begins with `tstats`;
//! - one with a stage that goes by the order of its rows after a stage of whose order nothing is
//!   known (`laid::runs_at`), and a `reverse` or `tail` after a stage that leaves rows that may
//!   stand equal: `sort`, `stats`, a `dedup` with `sortby`, `mvexpand` or another `reverse`;
//! - one with a `chart` whose order of rows a later stage goes by (`charted::order_read`);
//! - what expands a macro and what the reader makes of the text, and the rows of a `list` whose
//!   order Splunk leaves open ([`lists_within`]), and a `streamstats` of rows of which two tie in the order of the table
//!   ([`untied_within`]).
//!
//! That the module's tokenizers have the patterns of a search (`words::spelled`) is part of what is
//! proved. `untold` counts searches that the theorem is of.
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
use super::beside_alike::rows_alike;
#[cfg(verus_keep_ghost)]
use super::beside_seen::{in_places, untied};
#[cfg(verus_keep_ghost)]
use super::boxed::{
    boxed_name, boxed_so, boxes_answer, boxes_told, is_boxed, lemma_boxes_elsewhere,
};
use super::charted::is_order_read;
#[cfg(verus_keep_ghost)]
use super::charted::order_read;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted_lists::lists_settled;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::filed::{file_in_reach, file_made, filed_so, told_file};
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
use super::laid::{
    cols_at, laid_to, lemma_grouped_layout, lemma_order_more, lemma_runs_for, lemma_stats_layout,
    order_at, order_kind, runs_at,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::file_cols;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Asked, all_asked, held_in};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{
    Flow, Searched, command, fails, lemma_one_more, lemma_pipeline_as_it_is, lemma_step_as_it_is,
    nothing, of_events, pipeline, run, whole_search,
};
#[cfg(verus_keep_ghost)]
use super::plain::{Counts, Inputlookup, Item, Search, Tstats};
use super::plain::{Does, Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{
    given, in_reach, lemma_at, reached, stage_said, stands, table_in_reach, told_stage,
};
#[cfg(verus_keep_ghost)]
use super::started::{made_may, made_so, told_made, whole_second, whole_seconds};
#[cfg(verus_keep_ghost)]
use super::stopped::{
    carries, has_no_element, lemma_carries_eased, lemma_carries_on, lemma_carries_placed,
    lemma_first_stops, lemma_last_stops, refusals, stops, stops_on,
};
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::tallied::{
    spanned_so, spanning, spans_ready, tallied_so, tallies, tally_ready, told_spans, told_tstats,
};
#[cfg(verus_keep_ghost)]
use super::words::{lemma_none_spelled, spelled, well_spelled};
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
/// Whether something is said of the stage at a place, by the columns and the order that the search
/// itself says it begins with ([`cols_at`], [`order_at`]). The first is a `search` that reads the
/// index, or a `tstats`.
pub(in crate::spl) open spec fn told_at(of: Pipeline, i: int) -> bool {
    let stage = of.stages@[i];
    if i == 0 {
        match stage.does {
            Does::Search(Some(search)) => told_first(search),
            Does::Tstats(tstats) => told_tstats(stage, tstats) || told_spans(stage, tstats),
            Does::Makeresults(_) => told_made(stage),
            Does::Macro(_) => true,
            Does::Unread => boxed_name(stage.name@),
            Does::Inputlookup(Some(asks)) => told_file(stage, asks),
            _ => false,
        }
    } else if follows_box(of, i) {
        is_boxed(stage)
    } else {
        &&& told_stage(cols_at(of, i as nat), stage)
        &&& runs_at(order_at(of, i as nat), stage)
        &&& stands(stage, false)
        &&& stage.name@ == "chart"@ ==> !order_read(of, i)
    }
}

/// Whether a stage before this one is a box. Any table may come of it, also one that no later stage
/// is proved for, so that no run would be within reach ([`later_within`]).
pub(in crate::spl) open spec fn follows_box(of: Pipeline, i: int) -> bool {
    exists|j: int| 0 <= j < i && is_boxed(#[trigger] of.stages@[j])
}

/// Whether something is said of each of the first `n` stages, and the columns are of each but the
/// last.
pub(in crate::spl) open spec fn told_to(of: Pipeline, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < n ==> #[trigger] told_at(of, i)
    &&& laid_to(of, (n - 1) as nat)
}

/// Whether something is said of a whole search. The search alone decides it: nothing of the
/// lowering, of its tables or of a run is asked.
pub(in crate::spl) open spec fn told_whole(of: Pipeline) -> bool {
    0 < of.stages@.len() && told_to(of, of.stages@.len())
}

/// Whether nothing was cut or guessed so far.
pub(in crate::spl) open spec fn clean(me: Lowering) -> bool {
    me.cut_parts().len() == 0 && me.guesses().len() == 0
}

/// Of two such the one cut and guessed nothing after the other.
proof fn lemma_clean(me: Lowering, was: Lowering)
    requires
        clean(me),
        clean(was),
    ensures
        cut_free(me, was),
{
    assert(me.cut_parts() =~= was.cut_parts());
    assert(me.guesses() =~= was.guesses());
}

/// Whether a run is within what its first stage is proved for.
pub(in crate::spl) open spec fn first_within(g: Ground, whole: Whole, of: Stage) -> bool {
    match of.does {
        Does::Search(Some(search)) => first_ready(g, whole, search),
        Does::Tstats(tstats) => if told_spans(of, tstats) {
            spans_ready(g, whole, of, tstats)
        } else {
            tally_ready(g, whole, of, tstats)
        },
        Does::Makeresults(_) => whole_second(g),
        Does::Inputlookup(Some(asks)) => file_in_reach(asks_of(g, whole), asks),
        _ => true,
    }
}

/// Whether the rows that each stage may give are within what the next is proved for, in the
/// columns that the search says ([`cols_at`]).
pub(in crate::spl) open spec fn later_within(g: Ground, whole: Whole, of: Pipeline) -> bool {
    let s = asks_of(g, whole);
    forall|n: nat, f: Flow| #[trigger]
        run(s, of, n, f) && 0 < n < of.stages@.len() && rows_in(g, whole, f) && f.cols == cols_at(
            of,
            n,
        ) ==> {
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

/// Whether two tables have the same values of each field that a `list` asks for, in one order.
pub(in crate::spl) open spec fn lists_same(
    s: Searched,
    asks: Seq<Asked>,
    a: Flow,
    b: Flow,
) -> bool {
    forall|j: int|
        0 <= j < asks.len() && (#[trigger] asks[j]).function is List ==> held_in(
            s,
            a.cols,
            a.rows,
            asks[j].of,
        ) == held_in(s, a.cols, b.rows, asks[j].of)
}

/// Whether the rows that a `list` may be given have the same values of its field in the same order,
/// whichever of the orders that Splunk allows they come in.
#[verifier::opaque]
pub(in crate::spl) open spec fn lists_within(g: Ground, whole: Whole, of: Pipeline) -> bool {
    let s = asks_of(g, whole);
    forall|n: nat, a: Flow, b: Flow|
        #![trigger run(s, of, n, a), run(s, of, n, b)]
        run(s, of, n, a) && run(s, of, n, b) && 0 < n < of.stages@.len() && rows_in(g, whole, a)
            && rows_in(g, whole, b) && a.cols == b.cols && a.rows.to_multiset()
            == b.rows.to_multiset() ==> lists_same(
            s,
            all_asked(items_of(of.stages@[n as int])),
            a,
            b,
        )
}

/// It is so of a search that asks for no `list`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_no_list(g: Ground, whole: Whole, of: Pipeline)
    requires
        forall|n: nat| 0 < n < of.stages@.len() ==> #[trigger] asks_no_list(of.stages@[n as int]),
    ensures
        lists_within(g, whole, of),
{
    hide(run);
    hide(rows_in);
    hide(held_in);
    hide(all_asked);
    hide(items_of);
    hide(asks_of);
    reveal(lists_within);
    let s = asks_of(g, whole);
    assert forall|n: nat, a: Flow, b: Flow|
        #![trigger run(s, of, n, a), run(s, of, n, b)]
        run(s, of, n, a) && run(s, of, n, b) && 0 < n < of.stages@.len() implies lists_same(
        s,
        all_asked(items_of(of.stages@[n as int])),
        a,
        b,
    ) by {
        assert(asks_no_list(of.stages@[n as int]));
    }
}

/// Whether a stage asks for no `list`.
pub(in crate::spl) open spec fn asks_no_list(of: Stage) -> bool {
    forall|j: int|
        0 <= j < all_asked(items_of(of)).len() ==> !((#[trigger] all_asked(
            items_of(of),
        )[j]).function is List)
}

/// It does not go by the runs that a proof is of.
#[verifier::spinoff_prover]
proof fn lemma_lists_elsewhere(g: Ground, one: Whole, other: Whole, of: Pipeline)
    requires
        asks_of(g, one) == asks_of(g, other),
        forall|f: Flow| #[trigger] rows_in(g, one, f) == rows_in(g, other, f),
        lists_within(g, one, of),
    ensures
        lists_within(g, other, of),
{
    hide(run);
    hide(rows_in);
    hide(lists_same);
    hide(asks_of);
    reveal(lists_within);
}

/// What a `stats` asks for; of another stage, nothing.
pub(in crate::spl) open spec fn items_of(of: Stage) -> Seq<Item> {
    match of.does {
        Does::Counts(counts) => counts.items@,
        _ => Seq::empty(),
    }
}

/// Whether the rows that a `streamstats` may be given come in one order: so it is where no two of
/// them tie in the order of the table.
#[verifier::opaque]
pub(in crate::spl) open spec fn untied_within(g: Ground, whole: Whole, of: Pipeline) -> bool {
    let s = asks_of(g, whole);
    forall|n: nat, a: Flow, b: Flow, o: Seq<int>|
        #![trigger run(s, of, n, a), run(s, of, n, b), is_order(o, a.rows.len())]
        run(s, of, n, a) && run(s, of, n, b) && 0 < n < of.stages@.len() && streams(
            of.stages@[n as int],
        ) && rows_in(g, whole, a) && rows_in(g, whole, b) && a.cols == b.cols && is_order(
            o,
            a.rows.len(),
        ) && rows_alike(b.rows, in_places(a.rows, o)) ==> forall|i: int|
            0 <= i < o.len() ==> #[trigger] o[i] == i
}

/// Whether a stage is a `streamstats`.
pub(in crate::spl) open spec fn streams(of: Stage) -> bool {
    of.does is Counts && of.name@ == "streamstats"@
}

/// It is so of a search without one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_no_stream(g: Ground, whole: Whole, of: Pipeline)
    requires
        forall|n: nat| 0 < n < of.stages@.len() ==> !streams(#[trigger] of.stages@[n as int]),
    ensures
        untied_within(g, whole, of),
{
    hide(run);
    hide(rows_in);
    hide(asks_of);
    hide(rows_alike);
    hide(streams);
    reveal(untied_within);
}

/// It does not go by the runs that a proof is of.
#[verifier::spinoff_prover]
proof fn lemma_untied_elsewhere(g: Ground, one: Whole, other: Whole, of: Pipeline)
    requires
        asks_of(g, one) == asks_of(g, other),
        forall|f: Flow| #[trigger] rows_in(g, one, f) == rows_in(g, other, f),
        untied_within(g, one, of),
    ensures
        untied_within(g, other, of),
{
    hide(run);
    hide(rows_in);
    hide(rows_alike);
    hide(streams);
    hide(asks_of);
    reveal(untied_within);
}

/// Whether a run is within what the stages of a search are proved for: the window and the terms
/// of the first of its events, and each later stage of the rows that it may be given.
pub(in crate::spl) open spec fn ready(g: Ground, whole: Whole, of: Pipeline) -> bool {
    &&& first_within(g, whole, of.stages@[0])
    &&& later_within(g, whole, of)
    &&& lists_within(g, whole, of)
    &&& untied_within(g, whole, of)
    &&& has_box(of) ==> boxes_answer(g, whole)
}

/// Whether a stage of a search is a box.
pub(in crate::spl) open spec fn has_box(of: Pipeline) -> bool {
    exists|i: int| 0 <= i < of.stages@.len() && is_boxed(#[trigger] of.stages@[i])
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

/// What a lowering that has walked over the first `n` stages says of its table, where it cut and
/// guessed nothing.
#[verifier::opaque]
pub(in crate::spl) open spec fn walked(
    was: Lowering,
    of: Pipeline,
    n: nat,
    me: Lowering,
    table: Table,
) -> bool {
    starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, n) && 0 < n
        && clean(me) ==> {
        &&& goes_on(me, was)
        &&& laid_to(of, n) ==> cols_of(table) == cols_at(of, n) && order_at(of, n) <= order_kind(
            table.order,
        )
        &&& flows(me, table, after(was.whole(), of, n))
        &&& stages_stop(of, n) ==> stops(me, table, refusals(was.whole(), first_of(of)))
    }
}

/// The search that a pipeline begins with, where it begins with one.
pub(in crate::spl) open spec fn first_of(of: Pipeline) -> Search {
    match of.stages@[0].does {
        Does::Search(Some(search)) => search,
        _ => arbitrary(),
    }
}

/// Whether the first stage is a `search`, and each of the first `n` after it is of a kind whose plan
/// stops where the one before it does. Of a `tstats` whose window is refused nothing is said.
pub(in crate::spl) open spec fn stages_stop(of: Pipeline, n: nat) -> bool {
    &&& of.stages@[0].does matches Does::Search(Some(_))
    &&& forall|i: int| 0 < i < n ==> stops_on(#[trigger] of.stages@[i])
}

/// Whether a lowering is one that has read nothing yet, of SPL's profile.
pub(in crate::spl) closed spec fn fresh(me: Lowering, of: Pipeline) -> bool {
    &&& starts(me)
    &&& sees(me, of)
    &&& me.speaks_spl()
    &&& me.session.named().len() == 0
    &&& well_spelled(me.session.cuts())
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

/// Whether the rows of a module's plan are, in some order, those of a table that the meaning
/// allows of the whole search.
pub(in crate::spl) open spec fn rows_said(s: Searched, of: Pipeline, rows: Fate<Tuples>) -> bool {
    rows matches Ok(rows) && exists|found: Seq<int>, cols: Layout|
        is_order(found, rows.len()) && whole_search(s, of, #[trigger] flow_in(cols, rows, found))
}

/// What is said of a module: in every run of Splunk's that is within what the search is proved
/// for, its last plan gives the rows of the search, wherever it is asked; and its tokenizers have
/// the patterns of a search.
pub(in crate::spl) open spec fn search_said(m: means::Module, whole: Whole, of: Pipeline) -> bool {
    &&& m.plans.contains_key("main"@)
    &&& spelled(m.tokenizers, m.tokenizers)
    &&& forall|w: World, at: Scope|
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
/// Whether a run is within what its first stage is proved for does not go by the runs that a proof
/// is of.
#[verifier::spinoff_prover]
proof fn lemma_first_elsewhere(g: Ground, one: Whole, other: Whole, of: Stage)
    requires
        asks_of(g, one) == asks_of(g, other),
    ensures
        first_within(g, one, of) == first_within(g, other, of),
{
    hide(asks_of);
    hide(super::begun::window_ready);
    hide(super::begun::terms_ready);
    hide(super::tallied::window_ready);
    hide(super::counted_table::few_texts);
    hide(super::counted_table::all_ready);
    hide(super::counted_tests::rows_reached);
    hide(super::meaning::stages::statistics::tstats_reads);
}

/// Whether a run is within what a search is proved for goes by its zone and its text alone.
proof fn lemma_sees(me: Lowering, zone: Option<Text>, read: Text, of: Pipeline)
    requires
        me.whole() == whole_of(zone, read, of),
    ensures
        sees(me, of),
{
    hide(first_within);
    let (bare, whole) = (Whole { zone, read, runs: |g: Ground| false }, me.whole());
    assert forall|g: Ground| #[trigger] (whole.runs)(g) == ready(g, whole, of) by {
        assert(asks_of(g, bare) == asks_of(g, whole));
        lemma_first_elsewhere(g, bare, whole, of.stages@[0]);
        lemma_boxes_elsewhere(g, bare, whole);
        assert forall|f: Flow| #[trigger] rows_in(g, bare, f) == rows_in(g, whole, f) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies super::flows::is_row(
                g,
                bare,
                f.cols,
                #[trigger] f.rows[i],
            ) == super::flows::is_row(g, whole, f.cols, f.rows[i]) by {}
        }
        if lists_within(g, bare, of) {
            lemma_lists_elsewhere(g, bare, whole, of);
        }
        if lists_within(g, whole, of) {
            lemma_lists_elsewhere(g, whole, bare, of);
        }
        if untied_within(g, bare, of) {
            lemma_untied_elsewhere(g, bare, whole, of);
        }
        if untied_within(g, whole, of) {
            lemma_untied_elsewhere(g, whole, bare, of);
        }
    }
}

/// What a table says for the runs of which something is said.
pub(in crate::spl) proof fn lemma_known_runs(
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

/// What the first stage gives of no table is what the first stage of a search may give.
#[verifier::spinoff_prover]
proof fn lemma_first_run(s: Searched, of: Pipeline, f: Flow)
    requires
        of.stages@.len() > 0,
        command(s, of.stages@[0], true, nothing(), f),
    ensures
        run(s, of, 1, f),
{
    hide(command);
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

/// What a `tstats` may give is what the first stage of a search may give.
#[verifier::spinoff_prover]
proof fn lemma_tally_flows(was: Lowering, of: Pipeline, me: Lowering, table: Table)
    requires
        of.stages@.len() > 0,
        me.whole() == was.whole(),
        flows(me, table, tallies(was.whole(), of.stages@[0])),
    ensures
        flows(me, table, after(was.whole(), of, 1)),
{
    hide(command);
    hide(run);
    hide(rows_in);
    hide(cols_of);
    hide(asks_of);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    let (may, more) = (tallies(whole, stage), after(whole, of, 1));
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols_of(table) && rows_in(g, whole, f) && (whole.runs)(
            g,
        ) implies more(g, f) by {
        assert(command(asks_of(g, whole), stage, true, nothing(), f));
        lemma_first_run(asks_of(g, whole), of, f);
    }
    lemma_known_runs(me, table, may, more);
}

/// The runs that a search is proved for are ones that its `tstats` is.
#[verifier::spinoff_prover]
proof fn lemma_runs_tallied(was: Lowering, of: Pipeline, tstats: Tstats)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does == Does::Tstats(tstats),
        sees(was, of),
        !told_spans(of.stages@[0], tstats),
    ensures
        forall|g: Ground| #[trigger]
            (was.whole().runs)(g) ==> tally_ready(g, was.whole(), of.stages@[0], tstats),
{
    hide(tally_ready);
    hide(later_within);
    assert forall|g: Ground| #[trigger] (was.whole().runs)(g) implies tally_ready(
        g,
        was.whole(),
        of.stages@[0],
        tstats,
    ) by {
        assert(ready(g, was.whole(), of));
    }
}

/// After a first stage that is a `tstats`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_first_tallied(
    was: Lowering,
    of: Pipeline,
    me: Lowering,
    table: Table,
    tstats: Tstats,
)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does == Does::Tstats(tstats),
        clean(me) ==> tallied_so(was, me, table, of.stages@[0], tstats),
        !told_spans(of.stages@[0], tstats),
    ensures
        walked(was, of, 1, me, table),
{
    hide(tally_ready);
    hide(ready);
    hide(sees);
    hide(after);
    hide(tallies);
    hide(cols_of);
    hide(all_asked);
    hide(super::laid::stats_layout);
    hide(super::counted_said::grouped_cols);
    reveal(walked);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, 1) && clean(
        me,
    ) {
        assert(told_at(of, 0));
        super::begun::lemma_starts_out(was);
        lemma_clean(me, was);
        lemma_runs_tallied(was, of, tstats);
        lemma_goes_on_same(me, was);
        super::tallied::lemma_no_clock_there(stage, tstats);
        lemma_grouped_layout(
            of_events(),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            cols_of(table),
        );
        assert(flows(me, table, tallies(whole, stage)));
        lemma_tally_flows(was, of, me, table);
    }
}

/// After a first stage that is a `tstats` with a span.
#[verifier::spinoff_prover]
proof fn lemma_first_spanned(
    was: Lowering,
    of: Pipeline,
    me: Lowering,
    table: Table,
    tstats: Tstats,
)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does == Does::Tstats(tstats),
        told_spans(of.stages@[0], tstats),
        clean(me) ==> spanned_so(was, me, table, of.stages@[0], tstats),
    ensures
        walked(was, of, 1, me, table),
{
    hide(after);
    hide(tallies);
    hide(cols_of);
    hide(all_asked);
    hide(super::laid::stats_layout);
    hide(super::counted_said::clocked_cols);
    reveal(walked);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, 1) && clean(
        me,
    ) {
        super::begun::lemma_starts_out(was);
        lemma_clean(me, was);
        assert forall|g: Ground| #[trigger] (whole.runs)(g) implies spans_ready(
            g,
            whole,
            stage,
            tstats,
        ) by {
            assert(ready(g, whole, of));
        }
        lemma_goes_on_same(me, was);
        lemma_stats_layout(
            of_events(),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
            cols_of(table),
        );
        assert(spanning(stage) is Some) by {
            super::tallied::lemma_which(stage, tstats);
        }
        assert(flows(me, table, tallies(whole, stage)));
        lemma_tally_flows(was, of, me, table);
    }
}

/// After a first stage that is a `makeresults`.
#[verifier::spinoff_prover]
proof fn lemma_first_made(was: Lowering, of: Pipeline, me: Lowering, table: Table)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does is Makeresults,
        clean(me) ==> made_so(was, me, table, of.stages@[0]),
    ensures
        walked(was, of, 1, me, table),
{
    hide(after);
    hide(made_may);
    hide(cols_of);
    reveal(walked);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, 1) && clean(
        me,
    ) {
        assert(told_at(of, 0));
        super::begun::lemma_starts_alone(was);
        assert(whole_seconds(whole)) by {
            assert forall|g: Ground| #[trigger] (whole.runs)(g) implies whole_second(g) by {
                assert(ready(g, whole, of));
            }
        }
        lemma_goes_on_same(me, was);
        assert(flows(me, table, made_may(whole, stage)));
        lemma_made_after(was, of, me, table);
    }
}

/// After a first stage that is a box.
#[verifier::spinoff_prover]
proof fn lemma_first_boxed(was: Lowering, of: Pipeline, me: Lowering, table: Table)
    requires
        of.stages@.len() > 0,
        is_boxed(of.stages@[0]),
        clean(me) ==> boxed_so(was, me, table, of.stages@[0]),
    ensures
        walked(was, of, 1, me, table),
{
    hide(after);
    hide(file_made);
    hide(cols_of);
    hide(boxes_answer);
    reveal(walked);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, 1) && clean(
        me,
    ) {
        super::begun::lemma_starts_alone(was);
        assert(has_box(of));
        assert(boxes_told(whole)) by {
            assert forall|g: Ground| #[trigger] (whole.runs)(g) implies boxes_answer(g, whole) by {
                assert(ready(g, whole, of));
            }
        }
        lemma_goes_on_same(me, was);
        assert(flows(me, table, file_made(whole, stage)));
        lemma_filed_after(was, of, me, table);
    }
}

/// After a first stage that is an `inputlookup`.
#[verifier::spinoff_prover]
proof fn lemma_first_filed(
    was: Lowering,
    of: Pipeline,
    me: Lowering,
    table: Table,
    asks: Inputlookup,
)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does == Does::Inputlookup(Some(asks)),
        clean(me) ==> filed_so(was, me, table, of.stages@[0], asks),
    ensures
        walked(was, of, 1, me, table),
{
    hide(after);
    hide(file_made);
    hide(file_in_reach);
    hide(cols_of);
    hide(file_cols);
    reveal(walked);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, 1) && clean(
        me,
    ) {
        assert(told_at(of, 0));
        super::begun::lemma_starts_alone(was);
        lemma_clean(me, was);
        assert forall|g: Ground| #[trigger] (whole.runs)(g) implies file_in_reach(
            asks_of(g, whole),
            asks,
        ) by {
            assert(ready(g, whole, of));
        }
        lemma_goes_on_same(me, was);
        assert(flows(me, table, file_made(whole, stage)));
        lemma_filed_after(was, of, me, table);
    }
}

/// What an `inputlookup` may give is what the first stage of a search may give.
#[verifier::spinoff_prover]
proof fn lemma_filed_after(was: Lowering, of: Pipeline, me: Lowering, table: Table)
    requires
        of.stages@.len() > 0,
        me.whole() == was.whole(),
        flows(me, table, file_made(was.whole(), of.stages@[0])),
    ensures
        flows(me, table, after(was.whole(), of, 1)),
{
    hide(command);
    hide(run);
    hide(rows_in);
    hide(cols_of);
    hide(asks_of);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    let (may, more) = (file_made(whole, stage), after(whole, of, 1));
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols_of(table) && rows_in(g, whole, f) && (whole.runs)(
            g,
        ) implies more(g, f) by {
        let before = choose|b: Flow|
            b == nothing() && #[trigger] command(asks_of(g, whole), stage, true, b, f);
        assert(command(asks_of(g, whole), stage, true, nothing(), f));
        lemma_first_run(asks_of(g, whole), of, f);
    }
    lemma_known_runs(me, table, may, more);
}

/// What a `makeresults` may give is what the first stage of a search may give.
#[verifier::spinoff_prover]
proof fn lemma_made_after(was: Lowering, of: Pipeline, me: Lowering, table: Table)
    requires
        of.stages@.len() > 0,
        me.whole() == was.whole(),
        flows(me, table, made_may(was.whole(), of.stages@[0])),
    ensures
        flows(me, table, after(was.whole(), of, 1)),
{
    hide(command);
    hide(run);
    hide(rows_in);
    hide(cols_of);
    hide(asks_of);
    let (whole, stage) = (was.whole(), of.stages@[0]);
    let (may, more) = (made_may(whole, stage), after(whole, of, 1));
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols_of(table) && rows_in(g, whole, f) && (whole.runs)(
            g,
        ) implies more(g, f) by {
        assert(command(asks_of(g, whole), stage, true, nothing(), f));
        lemma_first_run(asks_of(g, whole), of, f);
    }
    lemma_known_runs(me, table, may, more);
}

/// After the first stage.
proof fn lemma_first(was: Lowering, of: Pipeline, me: Lowering, table: Table)
    requires
        of.stages@.len() > 0,
        clean(me) ==> (of.stages@[0].does matches Does::Search(Some(search)) ==> begun(
            was,
            me,
            table,
            search,
        )),
        clean(me) ==> (of.stages@[0].does matches Does::Tstats(tstats) ==> tallied_so(
            was,
            me,
            table,
            of.stages@[0],
            tstats,
        )),
        clean(me) ==> (of.stages@[0].does matches Does::Tstats(tstats) ==> spanned_so(
            was,
            me,
            table,
            of.stages@[0],
            tstats,
        )),
        clean(me) ==> made_so(was, me, table, of.stages@[0]),
        clean(me) ==> (of.stages@[0].does matches Does::Inputlookup(Some(asks)) ==> filed_so(
            was,
            me,
            table,
            of.stages@[0],
            asks,
        )),
        clean(me) ==> (is_boxed(of.stages@[0]) ==> boxed_so(was, me, table, of.stages@[0])),
    ensures
        walked(was, of, 1, me, table),
{
    hide(tally_ready);
    hide(tallied_so);
    hide(made_so);
    hide(filed_so);
    hide(boxed_so);
    if is_boxed(of.stages@[0]) {
        lemma_first_boxed(was, of, me, table);
        return;
    }
    if let Does::Inputlookup(Some(asks)) = of.stages@[0].does {
        lemma_first_filed(was, of, me, table, asks);
        return;
    }
    if of.stages@[0].does is Makeresults {
        lemma_first_made(was, of, me, table);
        return;
    }
    if let Does::Tstats(tstats) = of.stages@[0].does {
        if told_spans(of.stages@[0], tstats) {
            lemma_first_spanned(was, of, me, table, tstats);
        } else {
            lemma_first_tallied(was, of, me, table, tstats);
        }
        return;
    }
    reveal(walked);
    let whole = was.whole();
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, 1) && clean(
        me,
    ) {
        assert(told_at(of, 0));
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
            lemma_first_run(s, of, f);
        }
        lemma_known_runs(me, table, may, more);
    }
}

/// Two tables that a stage may be given have the same values for its `list`.
#[verifier::spinoff_prover]
proof fn lemma_two_alike(g: Ground, whole: Whole, of: Pipeline, n: nat, a: Flow, b: Flow)
    requires
        ready(g, whole, of),
        0 < n < of.stages@.len(),
        run(asks_of(g, whole), of, n, a),
        run(asks_of(g, whole), of, n, b),
        rows_in(g, whole, a),
        rows_in(g, whole, b),
        a.cols == b.cols,
        a.rows.to_multiset() == b.rows.to_multiset(),
    ensures
        lists_same(asks_of(g, whole), all_asked(items_of(of.stages@[n as int])), a, b),
{
    hide(run);
    hide(rows_in);
    hide(lists_same);
    hide(first_within);
    hide(later_within);
    hide(asks_of);
    hide(all_asked);
    hide(items_of);
    reveal(lists_within);
}

/// So a `list` in it goes by rows of which that is said.
#[verifier::spinoff_prover]
proof fn lemma_lists_settled(whole: Whole, cols: Layout, of: Pipeline, n: nat, counts: Counts)
    requires
        forall|g: Ground| #[trigger] (whole.runs)(g) ==> ready(g, whole, of),
        0 < n < of.stages@.len(),
        of.stages@[n as int].does == Does::Counts(counts),
    ensures
        lists_settled(whole, cols, all_asked(counts.items@), after(whole, of, n)),
{
    hide(run);
    hide(rows_in);
    hide(held_in);
    hide(ready);
    hide(asks_of);
    hide(all_asked);
    let (may, asks) = (after(whole, of, n), all_asked(counts.items@));
    assert(items_of(of.stages@[n as int]) == counts.items@);
    assert forall|g: Ground, a: Flow, b: Flow, j: int|
        #![trigger may(g, a), may(g, b), asks[j]]
        may(g, a) && may(g, b) && a.cols == cols && b.cols == cols && a.rows.to_multiset()
            == b.rows.to_multiset() && 0 <= j < asks.len()
            && asks[j].function is List implies held_in(asks_of(g, whole), cols, a.rows, asks[j].of)
        == held_in(asks_of(g, whole), cols, b.rows, asks[j].of) by {
        lemma_two_alike(g, whole, of, n, a, b);
    }
}

/// So no two rows tie that a `streamstats` in it goes by.
#[verifier::spinoff_prover]
proof fn lemma_untied_there(whole: Whole, cols: Layout, of: Pipeline, n: nat)
    requires
        forall|g: Ground| #[trigger] (whole.runs)(g) ==> ready(g, whole, of),
        0 < n < of.stages@.len(),
        streams(of.stages@[n as int]),
    ensures
        untied(cols, after(whole, of, n)),
{
    hide(run);
    hide(rows_in);
    hide(rows_alike);
    hide(first_within);
    hide(later_within);
    hide(streams);
    hide(asks_of);
    let may = after(whole, of, n);
    assert forall|g: Ground, a: Flow, b: Flow, o: Seq<int>|
        #![trigger may(g, a), may(g, b), is_order(o, a.rows.len())]
        may(g, a) && may(g, b) && a.cols == cols && b.cols == cols && is_order(o, a.rows.len())
            && rows_alike(b.rows, in_places(a.rows, o)) implies forall|i: int|
        0 <= i < o.len() ==> #[trigger] o[i] == i by {
        reveal(untied_within);
        assert(ready(g, whole, of));
        assert(run(asks_of(g, whole), of, n, a) && run(asks_of(g, whole), of, n, b));
    }
}

/// One table that a stage is given is within what it is proved for.
#[verifier::spinoff_prover]
proof fn lemma_one_reached(g: Ground, whole: Whole, of: Pipeline, n: nat, f: Flow)
    requires
        ready(g, whole, of),
        0 < n < of.stages@.len(),
        after(whole, of, n)(g, f),
        f.cols == cols_at(of, n),
    ensures
        table_in_reach(asks_of(g, whole), f.cols, of.stages@[n as int], f.rows),
        forall|i: int|
            0 <= i < f.rows.len() ==> in_reach(
                asks_of(g, whole),
                f.cols,
                of.stages@[n as int],
                #[trigger] f.rows[i],
            ),
{
    hide(run);
    hide(rows_in);
    hide(in_reach);
    hide(table_in_reach);
    hide(cols_at);
    hide(first_within);
    hide(asks_of);
    assert(run(asks_of(g, whole), of, n, f));
}

/// What a stage is given is within what it is proved for.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_next_reached(whole: Whole, of: Pipeline, n: nat)
    requires
        0 < n < of.stages@.len(),
        stands(of.stages@[n as int], false),
        forall|g: Ground| #[trigger] (whole.runs)(g) ==> ready(g, whole, of),
    ensures
        reached(whole, cols_at(of, n), of.stages@[n as int], after(whole, of, n)),
{
    hide(run);
    hide(rows_in);
    hide(in_reach);
    hide(table_in_reach);
    hide(cols_at);
    hide(ready);
    hide(asks_of);
    hide(all_asked);
    hide(untied);
    hide(lists_settled);
    let (cols, stage, may) = (cols_at(of, n), of.stages@[n as int], after(whole, of, n));
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies {
        &&& table_in_reach(asks_of(g, whole), cols, stage, f.rows)
        &&& forall|i: int|
            0 <= i < f.rows.len() ==> in_reach(asks_of(g, whole), cols, stage, #[trigger] f.rows[i])
    } by {
        assert((whole.runs)(g));
        lemma_one_reached(g, whole, of, n, f);
    }
    if is_boxed(stage) {
        assert(has_box(of));
        assert(boxes_told(whole)) by {
            assert forall|g: Ground| #[trigger] (whole.runs)(g) implies boxes_answer(g, whole) by {
                reveal(ready);
                assert(ready(g, whole, of));
            }
        }
    }
    if let Does::Counts(counts) = stage.does {
        lemma_lists_settled(whole, cols, of, n, counts);
    }
    if streams(stage) {
        lemma_untied_there(whole, cols, of, n);
    }
}

/// Whether each `chart` of a pipeline may be lowered with no order: one of a subsearch (`inner`) is
/// lowered with it, of which nothing is said.
pub(in crate::spl) open spec fn chartless(of: Pipeline, inner: bool) -> bool {
    inner ==> forall|i: int|
        0 <= i < of.stages@.len() ==> #[trigger] of.stages@[i].name@ != "chart"@
}

/// After one stage more.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_next(
    was: Lowering,
    of: Pipeline,
    n: nat,
    mid: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
)
    requires
        walked(was, of, n, mid, from),
        0 < n < of.stages@.len(),
        clean(me) ==> clean(mid),
        clean(me) ==> stage_said(mid, from, me, to, of.stages@[n as int], false) || !told_stage(
            cols_of(from),
            of.stages@[n as int],
        ) || of.stages@[n as int].name@ == "chart"@ && order_read(of, n as int) && !is_boxed(
            of.stages@[n as int],
        ),
        told_stage(cols_of(from), of.stages@[n as int]) && stops_on(of.stages@[n as int]) && !(
        of.stages@[n as int].name@ == "chart"@ && order_read(of, n as int)) && has_no_element(mid)
            && clean(me) && cut_free(me, mid) ==> carries(mid, from, me, to),
    ensures
        walked(was, of, n + 1, me, to),
{
    hide(runs_at);
    hide(super::staged::runs_for);
    hide(super::staged::told_stage);
    hide(super::laid::order_next);
    hide(reached);
    hide(in_reach);
    hide(table_in_reach);
    hide(ready);
    hide(run);
    hide(order_read);
    reveal(walked);
    let whole = was.whole();
    let stage = of.stages@[n as int];
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, n + 1)
        && clean(me) {
        assert(told_to(of, n)) by {
            assert forall|i: int| 0 <= i < n implies #[trigger] told_at(of, i) by {}
        }
        assert(told_at(of, n as int));
        assert(!(stage.does is Append)) by {
            reveal(super::staged::told_stage);
        }
        assert(laid_to(of, n));
        // A stage after a box is a box, which is told of any table in any order.
        assert(follows_box(of, n as int) ==> is_boxed(stage));
        assert(runs_at(order_at(of, n), stage)) by {
            if follows_box(of, n as int) {
                reveal(runs_at);
            }
        }
        assert(told_stage(cols_of(from), stage)) by {
            if follows_box(of, n as int) {
                reveal(super::staged::told_stage);
            }
        }
        lemma_runs_for(order_at(of, n), from.order, stage);
        lemma_order_more(order_at(of, n), order_kind(from.order), stage);
        lemma_clean(mid, was);
        lemma_clean(me, was);
        lemma_clean(me, mid);
        lemma_goes_on_same(mid, was);
        super::begun::lemma_starts_alone(was);
        lemma_goes_on_after(me, mid, was);
        lemma_goes_on_same(mid, was);
        lemma_goes_on_same(me, was);
        {
            let may = after(whole, of, n);
            assert(flows(mid, from, may));
            let cols = cols_of(from);
            lemma_next_reached(whole, of, n);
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
    n: nat,
    mid: Lowering,
    from: Table,
    left: Lowering,
    placed: Table,
    me: Lowering,
    to: Table,
)
    requires
        walked(was, of, n, mid, from),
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
        walked(was, of, n, me, to),
{
    reveal(walked);
    lemma_aside_goes_on(left, mid);
    lemma_eased(left, placed, me, to);
    lemma_carries_on(mid, left, from);
    lemma_carries_placed(left, from, placed);
    lemma_carries_eased(left, placed, me, to);
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, n) && 0 < n
        && clean(me) {
        lemma_goes_on_after(left, mid, was);
        lemma_goes_on_after(me, left, was);
        {
            let may = after(was.whole(), of, n);
            lemma_flows_on(left, mid, from, may);
            if placed.plan != from.plan {
                lemma_at(left, from, placed, may);
            }
            assert(flows(left, placed, may));
        }
    }
}

/// The flags that a pipeline puts aside change nothing of what it says.
proof fn lemma_around(
    was: Lowering,
    begin: Lowering,
    of: Pipeline,
    n: nat,
    end: Lowering,
    me: Lowering,
    table: Table,
)
    requires
        walked(begin, of, n, end, table),
        begin == (Lowering { negated: false, loose: false, timed: begin.timed, ..was }),
        begin.timed@.len() == 0,
        me == (Lowering { negated: was.negated, loose: was.loose, timed: was.timed, ..end }),
    ensures
        walked(was, of, n, me, table),
{
    reveal(walked);
    if starts(was) && sees(was, of) && clean(was) && was.speaks_spl() && told_to(of, n) && 0 < n
        && clean(me) {
        super::begun::lemma_starts(was, begin);
        lemma_goes_on_same(end, begin);
        lemma_grown_flags(begin, was);
        lemma_grown_goes_on(begin, was);
        lemma_grown_flags(me, end);
        lemma_grown_goes_on(me, end);
        lemma_goes_on_after(end, begin, was);
        lemma_goes_on_after(me, end, was);
        {
            lemma_flows_on(me, end, table, after(was.whole(), of, n));
        }
        lemma_carries_on(end, me, table);
    }
}

// ---- The module
/// As many plans as have a name of their own are in the module.
proof fn lemma_enough(named: Seq<(Text, formal::Json)>, all: Set<Text>)
    requires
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

/// Splunk does not refuse the window of a run that the first stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_not_refused(g: Ground, whole: Whole, of: Pipeline)
    requires
        0 < of.stages@.len(),
        told_at(of, 0),
        first_within(g, whole, of.stages@[0]),
    ensures
        !fails(asks_of(g, whole), of),
{
    hide(super::begun::terms_ready);
    hide(super::meaning::terms::window_fails);
    hide(super::counted_table::few_texts);
    hide(super::counted_table::all_ready);
    hide(super::counted_tests::rows_reached);
    hide(super::meaning::stages::statistics::tstats_reads);
}

/// The module of a search says the search.
#[verifier::spinoff_prover]
proof fn lemma_search_said(
    was: Lowering,
    of: Pipeline,
    me: Lowering,
    table: Table,
    m: means::Module,
)
    requires
        fresh(was, of),
        told_whole(of),
        walked(was, of, of.stages@.len(), me, table),
        clean(me),
        module_says(m, me.session.named().push(("main"@, table.plan.formal()))),
        m.tokenizers == me.session.cuts(),
    ensures
        search_said(m, was.whole(), of),
        stages_stop(of, of.stages@.len()) ==> refusal_said(m, was.whole(), of),
{
    reveal(walked);
    let (whole, named) = (was.whole(), me.session.named());
    lemma_goes_on_same(me, was);
    lemma_clean(me, was);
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
    {
        assert(spelled(m.tokenizers, m.tokenizers)) by {
            reveal(well_spelled);
        }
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
            assert(told_at(of, 0));
            lemma_not_refused(g, whole, of);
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
            && it.guessed@.len() == 0 && profile.says().language == "spl"@ && told_whole(*of)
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
        lemma_none_spelled();
        assert(begin.cuts() == Map::<Text, Text>::empty());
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
            && it.guessed@.len() == 0 && fresh(lowering, *of) && told_whole(*of)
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
    let table = lowering.pipeline(of, false);
    proof_decl! { let ghost (me, last) = (lowering, table); }
    let guessed = lowering.guessed;
    let lowered = match lowering.session.finish_boxing(table.plan) {
        Ok(lowered) => lowered,
        Err(why) => return Err(why),
    };
    let r = Lowered { guessed, ..lowered };
    proof! {
        if r.as_drafted && r.unread@.len() == 0 && r.large@.len() == 0 && r.guessed@.len() == 0
            && fresh(was, *of) && told_whole(*of) {
            lemma_search_said(was, *of, me, last, r.module@);
        }
    }
    Ok(r)
}

#[verus_verify]
impl Lowering<'_> {
    /// Every stage, one after the other. `inner`: whether it is a subsearch's, whose rows are read
    /// in their order by what is around it.
    #[verus_spec(r =>
        ensures
            chartless(*of, inner) ==> walked(*old(self), *of, of.stages@.len(), *final(self), r),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::mem_replace_with_default,
            reason = "Verus has no contract for `take`"
        )
    )]
    pub(super) fn pipeline(&mut self, of: &Pipeline, inner: bool) -> Table {
        proof_decl! { let ghost was = *self; }
        let negated = self.negated;
        let loose = self.loose;
        let timed = std::mem::replace(&mut self.timed, Vec::new());
        self.negated = false;
        self.loose = false;
        proof_decl! {
            let ghost begin = *self;
        }
        let mut table = Table::nothing();
        let mut i = 0;
        proof! { reveal(walked); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.stages@.len(),
                i == 0 ==> *self == begin,
                chartless(*of, inner) ==> walked(begin, *of, i as nat, *self, table),
            decreases of.stages@.len() - i,
        ))]
        while i < of.stages.len() {
            let stage = &of.stages[i];
            proof_decl! { let ghost (mid, from) = (*self, table); }
            let lost = self.session.made_large() || !self.guessed.is_empty();
            let made = self.one_stage(of, i, stage, table, inner);
            // A stage of which nothing is proved could drop what an earlier one cut.
            if lost && !self.session.made_large() && self.guessed.is_empty() {
                self.guessed.push(stage.at.span);
            }
            proof_decl! { let ghost (done, gave) = (*self, made.table); }
            proof! {
                if !chartless(*of, inner) {
                } else if i == 0 {
                    lemma_first(begin, *of, done, gave);
                } else {
                    lemma_next(begin, *of, i as nat, mid, from, done, gave);
                }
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
                if chartless(*of, inner) {
                    lemma_settled(begin, *of, (i + 1) as nat, done, gave, left, placed, *self, table);
                }
            }
            i += 1;
        }
        proof_decl! { let ghost end = *self; }
        self.negated = negated;
        self.loose = loose;
        self.timed = timed;
        proof! {
            if chartless(*of, inner) {
                lemma_around(was, begin, *of, of.stages@.len(), end, *self, table);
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
            i == 0 ==> (stage.does matches Does::Tstats(tstats) ==> tallied_so(
                *old(self),
                *final(self),
                r.table,
                *stage,
                tstats,
            )),
            i == 0 ==> (stage.does matches Does::Tstats(tstats) ==> spanned_so(
                *old(self),
                *final(self),
                r.table,
                *stage,
                tstats,
            )),
            i == 0 ==> made_so(*old(self), *final(self), r.table, *stage),
            i == 0 ==> (is_boxed(*stage) ==> boxed_so(*old(self), *final(self), r.table, *stage)),
            i == 0 ==> (stage.does matches Does::Inputlookup(Some(asks)) ==> filed_so(*old(self), *final(self), r.table, *stage, asks)),
            i > 0 ==> stage_said(*old(self), table, *final(self), r.table, *stage, false)
                || !told_stage(cols_of(table), *stage)
                || stage.name@ == "chart"@ && (inner || order_read(*of, i as int)) && !is_boxed(*stage),
            i > 0 && told_stage(cols_of(table), *stage) && stops_on(*stage)
                && !(stage.name@ == "chart"@ && (inner || order_read(*of, i as int))) && has_no_element(*old(self))
                && cut_free(*final(self), *old(self))
                ==> carries(*old(self), table, *final(self), r.table),
    )]
    fn one_stage(
        &mut self,
        of: &Pipeline,
        i: usize,
        stage: &Stage,
        table: Table,
        inner: bool,
    ) -> Made {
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
                    self.stage(stage, table, i == 0, false)
                }
            }
            _ => {
                let read = stage.name.as_str() == "chart" && (inner || is_order_read(of, i));
                self.stage(stage, table, i == 0, read)
            }
        }
    }

    /// The events of two searches as one.
    // unproved(pending #5244): the union of two streams of events is not yet put in the whole.
    #[verus_verify(external_body)]
    fn woven_rows(&mut self, more: &Pipeline, table: Table) -> Made {
        let inner = self.pipeline(more, true);
        unioned::union(vec![table, inner], true).into()
    }
}

/// Whether an `append` and the stages before it only stream events.
// unproved(pending #5244)
#[verus_verify(external_body)]
fn streams_both(of: &Pipeline, i: usize, stage: &Stage) -> bool {
    woven::streams_up_to(of, i) && woven::does_stream(stage)
}
