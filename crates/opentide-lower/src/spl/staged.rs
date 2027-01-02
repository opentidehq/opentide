//! What a stage of a search promises, and the stages of which it is proved.
//!
//! The promise is [`stage_said`]. A stage is asked of the lowering `was` and a table `from`, and
//! leaves the lowering `me` and a table `to`. Where it is of a kind that is proved
//! ([`told_stage`], [`runs_for`], [`stands`]), the lowering goes on from what it was ([`goes_on`]), and where nothing was
//! cut or guessed on the way, for every `may` with
//! - `flows(was, from, may)`: what is said of the table before ([`flows`](super::flows)), and
//! - `reached(.., may)`: each row that the stage asks is within what the expressions are proved
//!   for,
//!
//! it gives `flows(me, to, given(.., may))`: the table after is one that the meaning's
//! [`command`] allows after a table that `may` allows. A stage that is not proved promises
//! nothing: `told_stage` is false of it.
//!
//! So a pipeline is a walk. With `may` the tables that `stages::run` allows of the first `n`
//! stages, `given` is, by `stages::lemma_step_as_it_is` and `stages::lemma_one_more`, no more
//! than what it allows of the first `n + 1`; `flows::lemma_wider_flow` puts that in. Between
//! stages [`lemma_at`] and `flows::lemma_eased` carry the table over its place in the search and a
//! plan that gets a name.
//!
//! To prove another command:
//! 1. say in [`told_stage`] which stages of it are proved, for the columns before it;
//!    A stage that goes by the order of the rows says in [`runs_for`] which it needs;
//! 2. say in [`in_reach`] what it needs of a row, if it asks an expression of it;
//! 3. give its lowering a contract that is [`stage_said`], and send it there from
//!    `Lowering::stage`, by what the stage does.
//!
//! [`lemma_where`] is the example.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::Lowering;
use super::assigned::{eval_in_reach, told_eval};
use super::beside_rows::told_besides;
use super::beside_seen::{is_beside_stage, seen_of, untied};
use super::beside_table::beside_in_reach;
use super::binned::{bin_in_reach, told_bin};
use super::boxed::{boxed_name, boxes_told, is_boxed};
#[cfg(verus_keep_ghost)]
use super::charted::{chart_in_reach, told_chart};
use super::columns::texts_of;
use super::converted::{dates_in_reach, told_convert, writes_the_zone};
use super::counted::{stats_in_reach, told_stats};
use super::counted_lists::lists_settled;
use super::counted_turns::turns_known;
use super::deduped::{dedup_in_reach, told_dedup};
use super::expression::reach::told_reach;
use super::expression::{cut_free, test_said, told_covered, told_truth};
use super::extracted::{rex_in_reach, told_rex};
use super::filed::{file_reached, told_file};
use super::filled::told_fill;
use super::filled_all::every_in_reach;
use super::flows::{
    asks_of, cols_of, flows, goes_on, is_among, is_row, lemma_aside_goes_on, lemma_asked,
    lemma_filtered_flow, lemma_flows_on, lemma_placed_flow, names,
};
use super::headed::{runs_known, told_cut};
use super::held::Whole;
use super::kept::told_columns;
use super::laid::laid;
use super::looked_said::{lookup_in_reach, told_lookup};
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{rename_items, same_rows, where_refused};
use super::meaning::stages::statistics::{all_asked, ranked};
use super::meaning::stages::{Flow, Searched, command, on_row, shown_only};
use super::mixed_told::{goes_together, sort_in_reach, told_any_sort};
use super::plain::{Columns, Does, Expr, Stage};
use super::ranked::told_top;
use super::ranked_share_said::shares_fit;
use super::regexed::told_regex;
use super::renamed::told_rename;
use super::revalued::{nomv_in_reach, split_in_reach, told_makemv, told_nomv};
use super::searched::{search_in_reach, told_search};
use super::spread_told::{spread_in_reach, told_spread};
use super::table::{Running, Table};
use super::turned::{tells_unread, turns};
use crate::form::{Predicate, Value as _};
use crate::made::{dressed, says, says_plan};
use crate::told::plans::{Ground, ground, has_plans};
use crate::told::true_when;

verus! {

// ---- The promise
/// Whether something is said of a stage, where the columns before it are `cols`.
pub(in crate::spl) open spec fn told_stage(cols: Layout, of: Stage) -> bool {
    match of.does {
        Does::Search(Some(search)) => told_search(search),
        Does::Where(Some(c)) => told_where(cols, c),
        Does::Eval(Some(parts)) => told_eval(cols, parts@),
        Does::Columns(Columns { minus, names: Some(names) }) => (of.name@ == "table"@ || of.name@
            == "fields"@) && told_columns(cols, of.name@ == "table"@, minus, texts_of(names@)),
        Does::Fill(Some(names)) => told_fill(cols, of, texts_of(names@)),
        Does::Rename(Some(pairs)) => told_rename(rename_items(pairs@)),
        Does::Regex(Some(what)) => told_regex(what),
        Does::Rex(Some(pattern)) => told_rex(cols, of, pattern@),
        Does::Head(cut) => (of.name@ == "head"@ || of.name@ == "tail"@) && told_cut(of, cut),
        Does::Dedup(dedup) => told_dedup(cols, of, dedup),
        Does::Sort(sort) => told_any_sort(cols, of, sort),
        Does::Makemv(makemv) => told_makemv(cols, of, makemv),
        Does::Nomv(field) => told_nomv(cols, of, field),
        Does::Convert(words) => told_convert(cols, of, words@),
        Does::Mvexpand(Some(name)) => told_spread(cols, of, name@),
        Does::Unread => tells_unread(of) || boxed_name(of.name@),
        Does::Counts(counts) => told_stats(cols, of, counts) || told_besides(cols, of, counts)
            || told_chart(cols, of, counts),
        Does::Bin(words) => told_bin(cols, of, words@),
        Does::Inputlookup(Some(asks)) => told_file(of, asks),
        Does::Lookup(Some(asks)) => told_lookup(cols, of, asks),
        Does::Top(words) => told_top(cols, of, words@),
        Does::Macro(_) => true,
        _ => false,
    }
}

/// Whether a stage is told of a table that runs in this order: one that goes by the order is where
/// the order is known.
pub(in crate::spl) open spec fn runs_for(order: Running, of: Stage) -> bool {
    match of.does {
        Does::Head(_) => runs_known(order) && (of.name@ == "head"@ || turns(order)),
        Does::Unread => shown_only(of.name@) || turns(order) || boxed_name(of.name@),
        Does::Dedup(dedup) => dedup.keys@.len() == 0 ==> runs_known(order),
        Does::Mvexpand(_) => runs_known(order),
        Does::Counts(counts) => turns_known(order, all_asked(counts.items@)) && (of.name@
            == "streamstats"@ ==> order is By),
        _ => true,
    }
}

/// Whether a row is one that the expressions of a stage are proved for.
pub(in crate::spl) open spec fn in_reach(
    s: Searched,
    cols: Layout,
    of: Stage,
    row: Record,
) -> bool {
    match of.does {
        Does::Search(Some(search)) => search_in_reach(s, cols, search, row),
        Does::Where(Some(c)) => told_reach(on_row(s, cols, row), c),
        Does::Eval(Some(parts)) => eval_in_reach(s, cols, parts@, row),
        Does::Rex(Some(pattern)) => rex_in_reach(s, cols, of, pattern@, row),
        Does::Dedup(dedup) => dedup_in_reach(s, cols, dedup, row),
        Does::Sort(sort) => sort_in_reach(s, cols, sort, row),
        Does::Makemv(makemv) => split_in_reach(s, cols, makemv, row),
        Does::Nomv(field) => nomv_in_reach(s, cols, field, row),
        Does::Convert(words) => dates_in_reach(s, cols, of, words@, row),
        Does::Bin(words) => bin_in_reach(s, cols, of, words@, row),
        Does::Lookup(Some(asks)) => lookup_in_reach(s, cols, asks, row),
        Does::Mvexpand(Some(name)) => spread_in_reach(name@, row),
        Does::Fill(Some(names)) => names@.len() == 0 ==> every_in_reach(cols, row),
        _ => true,
    }
}

/// Whether a table is one that a stage is proved for, beside what [`in_reach`] says of each row.
pub(in crate::spl) open spec fn table_in_reach(
    s: Searched,
    cols: Layout,
    of: Stage,
    rows: Seq<Record>,
) -> bool {
    &&& of.does matches Does::Counts(counts) ==> if of.name@ == "chart"@ {
        chart_in_reach(s, cols, counts, rows)
    } else if is_beside_stage(of) {
        beside_in_reach(s, cols, counts, seen_of(of), rows)
    } else {
        stats_in_reach(s, cols, counts, rows)
    }
    &&& of.does matches Does::Top(words) ==> (ranked(of, words@) matches Some(asks)
        ==> asks.has_percent ==> shares_fit(s, cols, asks, rows))
    &&& of.does matches Does::Sort(sort) ==> goes_together(s, cols, sort, rows)
}

/// The same of each table that is allowed, of each of its rows, and of the rows that the stage
/// brings; that no two rows of different values tie where a `list` goes by their order, and no two
/// rows at all where a `streamstats` does.
pub(in crate::spl) open spec fn reached(
    whole: Whole,
    cols: Layout,
    of: Stage,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    &&& forall|g: Ground, f: Flow, i: int|
        #![trigger may(g, f), f.rows[i]]
        may(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> in_reach(
            asks_of(g, whole),
            cols,
            of,
            f.rows[i],
        )
    &&& forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols ==> table_in_reach(asks_of(g, whole), cols, of, f.rows)
    &&& of.does matches Does::Counts(counts) ==> lists_settled(
        whole,
        cols,
        all_asked(counts.items@),
        may,
    )
    &&& of.does is Counts && of.name@ == "streamstats"@ ==> untied(cols, may)
    &&& of.does matches Does::Inputlookup(Some(asks)) ==> file_reached(whole, asks, may)
    &&& is_boxed(of) ==> boxes_told(whole)
}

/// What a stage may give after a table that is allowed.
pub(in crate::spl) open spec fn given(
    whole: Whole,
    of: Stage,
    first: bool,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|before: Flow| #[trigger]
            may(g, before) && command(asks_of(g, whole), of, first, before, after)
}

/// Whether a stage stands where it is proved: a `search` that reads the index is not, and an
/// `inputlookup` stands at the start.
pub(in crate::spl) open spec fn stands(of: Stage, first: bool) -> bool {
    if first {
        !(of.does is Search) && !is_boxed(of) && !(of.does is Counts && of.name@ == "chart"@)
    } else {
        !(of.does is Inputlookup)
    }
}

/// What a stage promises, as the head of this module says.
pub(in crate::spl) open spec fn stage_said(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Stage,
    first: bool,
) -> bool {
    told_stage(cols_of(from), of) && runs_for(from.order, of) && stands(of, first)
        && writes_the_zone(was, of) ==> {
        &&& goes_on(me, was)
        &&& cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() ==> laid(from, to, of)
        &&& cut_free(me, was) ==> forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(was.whole(), cols_of(from), of, may) ==> flows(
                me,
                to,
                given(was.whole(), of, first, may),
            )
    }
}

// ---- Between two stages
/// A table with its place in the search is the table.
pub(in crate::spl) proof fn lemma_at(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        dressed(to.plan.formal(), from.plan.formal()),
        to == (Table { plan: to.plan, ..from }),
    ensures
        flows(me, to, may),
{
    lemma_placed_flow(me, from, me, to, may);
}

// ---- where
/// Whether something is said of a `where`: Splunk takes its condition as one, and it is of the
/// kinds that are proved.
pub(in crate::spl) open spec fn told_where(cols: Layout, of: Expr) -> bool {
    told_covered(cols, of) && !where_refused(cols, of)
}

/// The rows for which a condition holds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_where(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Stage,
    first: bool,
    c: Expr,
    test: Predicate,
)
    requires
        me.stays_but_aside(was),
        of.does == Does::Where(Some(c)),
        cut_free(me, was) ==> test_said(was, from, c, test),
        to == (Table { plan: to.plan, ..from }),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && says(test.formal(), condition)),
    ensures
        stage_said(was, from, me, to, of, first),
{
    lemma_aside_goes_on(me, was);
    let (whole, cols) = (was.whole(), cols_of(from));
    if told_stage(cols, of) && cut_free(me, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(whole, cols, of, may) implies flows(
            me,
            to,
            given(whole, of, first, may),
        ) by {
            let holds = |g: Ground, row: Record|
                told_truth(on_row(asks_of(g, whole), cols, row), c);
            let more = given(whole, of, first, may);
            assert(was.elements() == Map::<Text, Text>::empty()) by {
                reveal(flows);
            }
            assert forall|w: World, here: Scope|
                has_plans(w, names(was)) && is_row(ground(w), whole, cols, here.row) && is_among(
                    may,
                    ground(w),
                    cols,
                    here.row,
                ) implies #[trigger] true_when(w, test, here, holds(ground(w), here.row)) by {
                let g = ground(w);
                let f = choose|f: Flow| #[trigger]
                    may(g, f) && f.cols == cols && f.rows.contains(here.row);
                let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == here.row;
                assert(in_reach(asks_of(g, whole), cols, of, f.rows[i]));
                lemma_asked(was, from, w, here);
            }
            assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies more(
                g,
                Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols },
            ) by {
                let after = Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols };
                let s = asks_of(g, whole);
                assert(command(s, of, first, f, after)) by {
                    lemma_where_command(s, of, c, first, f, after, |row: Record| holds(g, row));
                }
            }
            lemma_filtered_flow(was, from, to, test, holds, may, more);
            lemma_flows_on(me, was, to, more);
        }
    }
}

/// What a `where` gives.
proof fn lemma_where_command(
    s: Searched,
    of: Stage,
    c: Expr,
    first: bool,
    before: Flow,
    after: Flow,
    keep: spec_fn(Record) -> bool,
)
    requires
        of.does == Does::Where(Some(c)),
        forall|row: Record| #[trigger] keep(row) == told_truth(on_row(s, before.cols, row), c),
        after == (Flow { rows: before.rows.filter(keep), cols: before.cols }),
    ensures
        command(s, of, first, before, after),
{
    reveal(told_truth);
    let truly = |row: Record| super::meaning::values::truth(on_row(s, before.cols, row), c);
    super::cells::lemma_same_filter(before.rows, keep, truly);
    assert(same_rows(after.cols, after.rows, before.rows.filter(truly)));
}

} // verus!
