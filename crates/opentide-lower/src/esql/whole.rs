//! A whole query: its commands, and the `LIMIT` that ends every query.
//!
//! Verus: proved in #5242
//!
//! [`Lower::whole`] goes over the commands (`steps`) and puts the last cut behind them
//! ([`Lower::cut`]). Its contract is one theorem from the plain tree of a query to its rows
//! ([`answers`]): for a query of the commands that are proved, the plan gives the first rows
//! of what `stages` says of the commands one after the other, in an order that the last
//! `SORT` allows, and as many as the rule or the engine cuts at ([`last_cut`]).
//!
//! The cut is left out where there can be no more rows, so the theorem needs how many a
//! query has at most ([`most_by`]): [`lemma_most`] counts them through each command.
//!
//! The lowering's states before each command are only said to exist (`been`). The columns of
//! each are those that the commands before leave ([`answers`], `steps::cols_go`), so no choice
//! of them changes which commands are proved, where those before are ready
//! ([`lemma_sayable_pinned`]), and a `FROM` and a `WHERE` give their rows for every choice
//! ([`lemma_where_answers`]). What is asked of the columns before an `EVAL` that reads a column
//! of one before it, as `MV_SORT` does, is what is asked of the query's own columns, for every
//! choice ([`lemma_row_sort_asked`], [`lemma_from_sort_asked`]). The head of `steps` says
//! what is still only said to exist; of longer queries, that no choice makes a later premise
//! false is not proved.
//!
//! [`answers`] says of a command what the lowering makes of it (`steps::led`).
//! [`lemma_answers_meant`] says the same theorem of `stages` alone, and [`lemma_forked_meant`]
//! of a query with a `FORK`: the rows are those that [`query`](super::stages::query) gives, up
//! to what `meant_proof::came_so` gives up of each command.
//!
//! Of a query with one `FORK` the theorem is [`answers_forked`]: the walk before it, the
//! `FORK` of what that gives, and a walk behind it, with the same cut. What it shows is tried
//! by [`lemma_forked_where_answers`]: a `FROM` with a `FORK` of two `WHERE`s gives, whatever
//! the parts are, only rows of the source that one of the two keeps, each with the name of
//! its branch. It does not show that every such row is given, nor how often.
//!
//! What [`lower`](super::lower) does after is in `result`: the columns under the query's own
//! names, each `SET` asked of the engine around the commands, and the module.
//! [`lemma_query_meant`], and [`lemma_forked_query_meant`] of a query with a `FORK`, start from
//! nothing but what `lower` says of the module it made
//! ([`says_query`](super::result::says_query)), and end at the rows of its `main`. Of a query
//! with a `SET`, and of a module that is not as it was drafted, they say nothing.

use opentide_esql::reading::Query;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Does, Expr, Field, Pipeline, Says, Stats, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::Group;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
use vstd::prelude::*;

use super::Context;
#[cfg(verus_keep_ghost)]
use super::among_proof::tests_casing;
#[cfg(verus_keep_ghost)]
use super::asked_proof::{filled_columns, grok_parts, grok_step, readable};
#[cfg(verus_keep_ghost)]
use super::asked_proof::{other_step, sample_step, sets_columns};
#[cfg(verus_keep_ghost)]
use super::chained_proof::{lemma_some_order, stood};
#[cfg(verus_keep_ghost)]
use super::columns::carries;
#[cfg(verus_keep_ghost)]
use super::columns::says_all;
#[cfg(verus_keep_ghost)]
use super::columns::stages_clauses;
#[cfg(verus_keep_ghost)]
use super::columns_proof::named_turns;
#[cfg(verus_keep_ghost)]
use super::columns_proof::texts_in;
#[cfg(verus_keep_ghost)]
use super::columns_proof::{project_step, standing, tidy};
#[cfg(verus_keep_ghost)]
use super::columns_proof::{known_to, row_stands, seen, stands_for};
#[cfg(verus_keep_ghost)]
use super::dedup::dedup_step;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::chained;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{cols_at, named_by};
use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::written_only;
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_case_types, agrees_chain_types, agrees_list_types, agrees_truncation, all_proved,
    no_query, proved, typed,
};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, whole_literal};
#[cfg(verus_keep_ghost)]
use super::fits_call::agrees_call_types;
#[cfg(verus_keep_ghost)]
use super::forked::{
    Before, Branch, branch_asks, branch_start, fork_ready, fork_rel, forked_of, is_forked,
    kept_behind, kept_so, lemma_once_may, ran_branch, read_table, reorders, started_so,
};
#[cfg(verus_keep_ghost)]
use super::forked_proof::{fork_step, leaves_fork, outs_of};
#[cfg(verus_keep_ghost)]
use super::grok_proof::groks_step;
#[cfg(verus_keep_ghost)]
use super::limited_proof::limit_by_step;
#[cfg(verus_keep_ghost)]
use super::looked::{is_one_name, names_of};
#[cfg(verus_keep_ghost)]
use super::meaning::kept;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Columns, column_name};
#[cfg(verus_keep_ghost)]
use super::others::is_read_here;
#[cfg(verus_keep_ghost)]
use super::queried_told::{
    all_looked, found_told, lemma_all_looked_more, lemma_none_told, looks, looks_in,
};
#[cfg(verus_keep_ghost)]
use super::renamed_proof::now_names;
#[cfg(verus_keep_ghost)]
use super::renamed_proof::rename_step;
#[cfg(verus_keep_ghost)]
use super::renamed_proof::{all_there, renamed_from};
#[cfg(verus_keep_ghost)]
use super::result::{is_named_of, lemma_named_rows, names_own, own_named};
#[cfg(verus_keep_ghost)]
use super::several_proof::is_joined;
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted::is_limit_by;
#[cfg(verus_keep_ghost)]
use super::sorted::{is_limit, last_cut};
#[cfg(verus_keep_ghost)]
use super::sorted_proof::lemma_gives_weaker;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, at_most_rows, first_step, lemma_limit_number, turned};
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{allowed, in_turn, unsorted};
#[cfg(verus_keep_ghost)]
use super::sorts_proof::mixed_step;
#[cfg(verus_keep_ghost)]
use super::sources_proof::{from_columns, from_may, is_plain, metadata_of, reads_well};
#[cfg(verus_keep_ghost)]
use super::staged::once_of;
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then, where_step};
#[cfg(verus_keep_ghost)]
use super::staged::{covers, gives_so, is_read, row_covered, rows_covered};
#[cfg(verus_keep_ghost)]
use super::stages::asked;
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, Told, limited_by, picks, renamed_by};
#[cfg(verus_keep_ghost)]
use super::stages::{
    all_named, all_read, closed, given_columns, given_fields, grok_pattern, group_columns,
    key_columns, last_named, matched_by, piece_texts, title,
};
#[cfg(verus_keep_ghost)]
use super::stages::{
    all_united, cell, fork_union, forked, may_have, mixed, numbered, row_united, rows_of,
    set_column, table_united, tagged, taken_first,
};
#[cfg(verus_keep_ghost)]
use super::stats_named;
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::over_step;
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::told_of;
#[cfg(verus_keep_ghost)]
use super::stats_proof::stats_step;
#[cfg(verus_keep_ghost)]
use super::stats_weighed_proof::written_out;
#[cfg(verus_keep_ghost)]
use super::steps::{
    Been, Way, all_ready, as_known, begins, first_most, has_been, has_grown, is_begun, is_for,
    is_sayable, is_serial, is_steady, is_way, led, led_by, most_after, most_by, one_ready, pinned,
    starts, stirred,
};
#[cfg(verus_keep_ghost)]
use super::steps::{
    Parts, Start, fork_branches, fork_start, forked_from, leads_by, leads_forked, one_fork,
};
#[cfg(verus_keep_ghost)]
use super::steps::{by_of, cols_go, is_ready, source_of, source_series, source_start};
#[cfg(verus_keep_ghost)]
use super::steps::{holds_in, is_sortless, lemma_holds_in_more, start_flags};
#[cfg(verus_keep_ghost)]
use super::turned_proof::sort_step;
#[cfg(verus_keep_ghost)]
use super::unsorted_proof::events_mind_no_sort;
#[cfg(verus_keep_ghost)]
use super::value::{Ty, doubled};
#[cfg(verus_keep_ghost)]
use super::{
    evaluated_proof::{field_cols, field_static},
    flags_proof::{any_static, flags_fit},
    stats_over_proof::lemma_call_bounded,
};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Kind, Source};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

// How many rows a command gives -----------------------------------------------------------
/// No more of some rows are left than there are, each at a place of its own.
proof fn lemma_picked(before: Table, after: Table, places: Seq<int>)
    requires
        picks(before, after, places),
    ensures
        after.len() <= before.len(),
{
    places.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, before.len() as int);
    vstd::set_lib::lemma_int_range(0, before.len() as int);
    assert(places.to_set().subset_of(all));
    vstd::set_lib::lemma_len_subset(places.to_set(), all);
}

/// Nor by a `LIMIT n BY`.
pub(super) proof fn lemma_limited_by(rows: Table, of: spec_fn(Record) -> Seq<Value>, n: int)
    ensures
        limited_by(rows, of, n).len() <= rows.len(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_limited_by(rows.drop_last(), of, n);
    }
}

/// `RENAME` gives a row for each.
proof fn lemma_renamed(clauses: Seq<(Text, Text)>, of: Flow)
    ensures
        renamed_by(clauses, of).rows.len() == of.rows.len(),
    decreases clauses.len(),
{
    if clauses.len() > 0 {
        lemma_renamed(clauses.drop_last(), of);
    }
}

/// The fields of an `EVAL` give a row for each.
proof fn lemma_fields_most(
    may: spec_fn(Flow) -> bool,
    t: Told,
    fields: Seq<Field>,
    flags: Seq<bool>,
    n: nat,
    m: nat,
)
    requires
        at_most_rows(may, m),
    ensures
        at_most_rows(chained(may, t, fields, flags, n), m),
        at_most_rows(stood(may, t, fields, flags, n), m),
    decreases n,
{
    if !(n == 0 || n > fields.len() || n > flags.len()) {
        lemma_fields_most(may, t, fields, flags, (n - 1) as nat, m);
    }
}

/// Rows whose every order is of at most so many are no more than that.
proof fn lemma_turned_most(turns: Turns, may: spec_fn(Flow) -> bool, m: nat)
    requires
        at_most_rows(may, m),
    ensures
        at_most_rows(turned(turns, may), m),
{
    assert forall|f: Flow| #[trigger] turned(turns, may)(f) implies f.rows.len() <= m by {
        let found = lemma_some_order(turns, f.rows);
        let there = Flow { rows: super::sorted_proof::in_turn(f.rows, found), ..f };
        assert(may(there));
        assert(there.rows.len() == f.rows.len());
    }
}

/// A `LIMIT` leaves no more than it says.
proof fn lemma_limit_most(l: Lower<'_>, may: spec_fn(Flow) -> bool, t: Told, count: Expr, m: nat)
    requires
        is_limit(l, count, Seq::empty()),
        m >= whole_literal(count)->0 || at_most_rows(may, m),
    ensures
        at_most_rows(then(may, super::sorted_proof::limit_step(t, count)), m),
{
    let n = whole_literal(count)->0;
    let after = then(may, super::sorted_proof::limit_step(t, count));
    assert forall|f: Flow| #[trigger] after(f) implies f.rows.len() <= m by {
        let before = choose|before: Flow| #[trigger]
            may(before) && super::sorted_proof::limit_step(t, count)(before, f);
        lemma_limit_number(t, before.cols, count, n);
    }
}

/// Whether a command gives no more rows than it is given.
spec fn no_more(step: spec_fn(Flow, Flow) -> bool) -> bool {
    forall|before: Flow, after: Flow| #[trigger]
        step(before, after) ==> after.rows.len() <= before.rows.len()
}

/// Such a command leaves at most as many.
proof fn lemma_then_most(may: spec_fn(Flow) -> bool, step: spec_fn(Flow, Flow) -> bool, m: nat)
    requires
        at_most_rows(may, m),
        no_more(step),
    ensures
        at_most_rows(then(may, step), m),
{
}

/// So does one up to how a column is stored.
proof fn lemma_standing_most(step: spec_fn(Flow, Flow) -> bool)
    requires
        no_more(step),
    ensures
        no_more(standing(step)),
{
}

/// The same rows in any order are as many.
proof fn lemma_stirred_most()
    ensures
        no_more(stirred()),
{
}

/// `WHERE` gives no row more.
proof fn lemma_where_most(t: Told, cond: Expr)
    ensures
        no_more(where_step(t, cond)),
{
    assert forall|before: Flow, after: Flow| #[trigger]
        where_step(t, cond)(before, after) implies after.rows.len() <= before.rows.len() by {
        before.rows.lemma_filter_len(
            |r: Tuple| super::meaning::kept(super::stages::asked(t, before.cols, r.row), cond),
        );
    }
}

/// `STATS` without a `BY` gives one row.
proof fn lemma_stats_most(may: spec_fn(Flow) -> bool, t: Told, of: Stats)
    requires
        of.by@.len() == 0,
    ensures
        at_most_rows(then(may, stats_step(t, of)), 1),
        at_most_rows(then(may, over_step(t, of)), 1),
{
    let after = then(may, stats_step(t, of));
    assert forall|f: Flow| #[trigger] after(f) implies f.rows.len() <= 1 by {
        let before = choose|before: Flow| #[trigger] may(before) && stats_step(t, of)(before, f);
        let bare = choose|bare: Flow| #[trigger]
            super::stages::stats_command(t, of.by@, of.gives@, before, bare) && f.cols == bare.cols
                && f.series == bare.series && super::stats_proof::alike_rows(
                f.rows,
                bare.rows,
                super::stages::titles(t, of.by@),
            );
        let groups = choose|groups: Seq<Group>| #[trigger]
            super::stages::stats_groups(t, before.cols, before.rows, of.by@, of.gives@, groups)
                && bare.rows.len() == groups.len();
        assert(groups.len() == 1);
    }
    let after = then(may, over_step(t, of));
    assert forall|f: Flow| #[trigger] after(f) implies f.rows.len() <= 1 by {
        let before = choose|before: Flow| #[trigger] may(before) && over_step(t, of)(before, f);
        let bare = choose|bare: Flow| #[trigger]
            super::stages::stats_command(t, of.by@, of.gives@, before, bare)
                && super::stats_over_proof::over_alike(f, bare, super::stages::titles(t, of.by@));
        let groups = choose|groups: Seq<Group>| #[trigger]
            super::stages::stats_groups(t, before.cols, before.rows, of.by@, of.gives@, groups)
                && bare.rows.len() == groups.len();
        assert(groups.len() == 1);
    }
}

/// A command gives no more rows than the lowering counts after it.
#[verifier::spinoff_prover]
proof fn lemma_most_led(
    l: Lower<'_>,
    may: spec_fn(Flow) -> bool,
    t: Told,
    step: Step,
    way: Way,
    most: Option<u32>,
)
    requires
        is_sayable(l, step.does),
        most matches Some(m) ==> at_most_rows(may, m as nat),
        step.does matches Does::Stats(of) ==> super::stats_named::kept_so(t.text, of, way.kept),
    ensures
        most_after(most, step.does) matches Some(m) ==> at_most_rows(
            led(may, t, step, way),
            m as nat,
        ),
{
    hide(at_most_rows);
    hide(where_step);
    hide(no_more);
    if let Some(m) = most_after(most, step.does) {
        let m = m as nat;
        match step.does {
            Does::Where(c) => {
                lemma_where_most(t, c);
                lemma_then_most(may, where_step(t, c), m);
            },
            Does::Eval(of) => lemma_fields_most(may, t, of@, way.flags, of@.len(), m),
            Does::Keep(of) => {
                assert(no_more(project_step(of@, true))) by {
                    reveal(no_more);
                }
                lemma_standing_most(project_step(of@, true));
                lemma_then_most(may, standing(project_step(of@, true)), m);
            },
            Does::Drop(of) => {
                assert(no_more(project_step(of@, false))) by {
                    reveal(no_more);
                }
                lemma_standing_most(project_step(of@, false));
                lemma_then_most(may, standing(project_step(of@, false)), m);
            },
            Does::Rename(of) => {
                let clauses = stages_clauses(of@);
                assert(no_more(rename_step(clauses))) by {
                    reveal(no_more);
                    assert forall|before: Flow, after: Flow| #[trigger]
                        rename_step(clauses)(before, after) implies after.rows.len()
                        <= before.rows.len() by {
                        lemma_renamed(clauses, before);
                    }
                }
                lemma_standing_most(rename_step(clauses));
                lemma_then_most(may, standing(rename_step(clauses)), m);
            },
            Does::Sort(keys) => {
                assert(no_more(mixed_step()) && no_more(sort_step(t, keys@))) by {
                    reveal(no_more);
                }
                lemma_then_most(may, mixed_step(), m);
                lemma_then_most(may, sort_step(t, keys@), m);
            },
            Does::Limit(c, keys) => {
                if keys@.len() == 0 {
                    assert(keys@ =~= Seq::empty());
                    lemma_limit_most(l, may, t, c, m);
                } else {
                    let step = limit_by_step(t, c, keys@);
                    assert(no_more(step)) by {
                        reveal(no_more);
                        assert forall|before: Flow, after: Flow| #[trigger]
                            step(before, after) implies after.rows.len() <= before.rows.len() by {
                            lemma_limit_by_most(t, c, keys@, before, after);
                        }
                    }
                    lemma_then_most(may, step, m);
                }
            },
            Does::Other(o) => {
                if sets_columns(o) {
                    assert(no_more(other_step(t, step.at, o))) by {
                        reveal(no_more);
                    }
                    lemma_standing_most(other_step(t, step.at, o));
                    lemma_then_most(may, standing(other_step(t, step.at, o)), m);
                } else {
                    assert(no_more(sample_step())) by {
                        reveal(no_more);
                        assert forall|before: Flow, after: Flow| #[trigger]
                            sample_step()(before, after) implies after.rows.len()
                            <= before.rows.len() by {
                            let places = choose|places: Seq<int>| #[trigger]
                                picks(before.rows, after.rows, places);
                            lemma_picked(before.rows, after.rows, places);
                        }
                    }
                    lemma_then_most(may, sample_step(), m);
                }
            },
            Does::Grok(o) => {
                let made = if is_read_here(o) {
                    groks_step(t, o)
                } else {
                    grok_step(t, step.at, o)
                };
                assert(no_more(made)) by {
                    reveal(no_more);
                }
                lemma_standing_most(made);
                lemma_then_most(may, standing(made), m);
            },
            Does::Dedup => {
                assert(no_more(dedup_step())) by {
                    reveal(no_more);
                    assert forall|before: Flow, after: Flow| #[trigger]
                        dedup_step()(before, after) implies after.rows.len()
                        <= before.rows.len() by {
                        super::dedup::lemma_dedup_most(before, after);
                    }
                }
                lemma_then_most(may, dedup_step(), m);
            },
            Does::Stats(of) if of.is_inline => {
                let step = super::inline_proof::inline_step(t, way.kept);
                assert(no_more(step)) by {
                    reveal(no_more);
                }
                lemma_then_most(may, step, m);
            },
            Does::Stats(of) => {
                let had = turned(way.turns, may);
                assert(of.by@.len() == 0);
                assert(way.kept.by@ == super::stages::last_named(t, of.by@)) by {
                    reveal(super::stats_named::kept_so);
                }
                lemma_stirred_most();
                lemma_stats_most(had, t, way.kept);
                lemma_then_most(then(had, stats_step(t, way.kept)), stirred(), 1);
                lemma_then_most(then(had, over_step(t, way.kept)), stirred(), 1);
            },
            _ => {},
        }
    }
}

/// `LIMIT n BY` gives no row more.
proof fn lemma_limit_by_most(t: Told, count: Expr, by: Seq<Expr>, before: Flow, after: Flow)
    requires
        super::stages::limit_command(t, count, by, before, after),
        by.len() > 0,
    ensures
        after.rows.len() <= before.rows.len(),
{
    if let Some(n) = super::stages::row_limit(t, before.cols, count) {
        lemma_limited_by(
            before.rows,
            |r: Record|
                by.map_values(
                    |e: Expr|
                        opentide_semantics::value::one(super::stages::on(t, before.cols, r, e)),
                ),
            n,
        );
    }
}

/// The first `n` commands of a walk give no more rows than the lowering counts, where its start
/// gives no more than it says.
proof fn lemma_most(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    t: Told,
    n: nat,
    k: nat,
)
    requires
        start.from <= k <= n,
        all_ready(t, start.from, steps, been, n),
        is_for(t, first, start),
        forall|i: nat| start.from <= i < n ==> #[trigger] has_been(first, start, steps, been, i),
        start.most matches Some(m) ==> at_most_rows(begins(t, start, been), m as nat),
    ensures
        most_by(start.most, start.from, steps, k) matches Some(m) ==> at_most_rows(
            led_by(begins(t, start, been), start.from, t, steps, been, k),
            m as nat,
        ),
    decreases k,
{
    if k > start.from {
        let from = start.from;
        let i = (k - 1) as nat;
        lemma_most(first, start, steps, been, t, n, i);
        assert(has_been(first, start, steps, been, i));
        assert(all_ready(t, from, steps, been, i));
        let now = been[i as int];
        assert(one_ready(t, steps, now, i as int));
        assert(is_way(first, start, steps, now, i));
        let had = led_by(begins(t, start, been), from, t, steps, been, i);
        lemma_most_led(
            now.l,
            as_known(had, now.l),
            t,
            steps[i as int],
            now.way,
            most_by(start.most, from, steps, i),
        );
    }
}

/// A source gives no more rows than it says.
proof fn lemma_source_most(first: Lower<'_>, of: Pipeline, been: Seq<Been<'_>>, t: Told)
    ensures
        source_start(first, None, of, by_of(been)).most matches Some(m) ==> at_most_rows(
            begins(t, source_start(first, None, of, by_of(been)), been),
            m as nat,
        ),
{
    if let Does::Row(fields) = of.steps@[0].does {
        let flags = been[0].way.flags;
        let one = super::sources_proof::row_start();
        assert(at_most_rows(one, 1));
        lemma_fields_most(one, t, fields@, flags, fields@.len(), 1);
    }
}

// The query ---------------------------------------------------------------------------------
/// Whether the order of a query's rows is that of its `SORT`s, or none. The rows of a `TS` in a
/// query without a `SORT` or `STATS` come newest first to the first cut
/// ([`sorted_before`](super::stages::sorted_before), `ended`). The reader writes a `SORT` for
/// that, so what it reads is left out only where `@timestamp` may not be the events' own.
pub(super) open spec fn is_ordered(of: Pipeline) -> bool {
    super::stages::reads_series(of) ==> super::stages::orders_in(of, of.steps@.len())
}

/// Whether a plan answers a query: it gives what comes of the commands one after the other,
/// cut at the last, in an order that `turns` allows. `been` is how the lowering came to it
/// ([`has_been`]): what [`all_ready`] asks is asked of plans that give what the commands
/// before say.
pub(super) open spec fn answers(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
) -> bool {
    let n = of.steps@.len();
    &&& been.len() == n
    &&& forall|i: nat|
        1 <= i < n ==> #[trigger] has_been(first, source_start(first, None, of, by_of(been)), of.steps@, been, i)
    &&& forall|i: nat|
        1 <= i < n ==> #[trigger] has_grown(
            first,
            source_start(first, None, of, by_of(been)),
            of.steps@,
            been,
            i,
            now,
        )
    &&& forall|t: Told| #[trigger]
        all_ready(t, 1, of.steps@, been, n) && is_for(t, first, source_start(first, None, of, by_of(been))) ==> {
            let h = How { t, named: now.s.named() };
            &&& is_steady(now, turns)
            &&& pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, n, cols_of(now.env))
            &&& gives(
                r,
                h,
                cols_of(now.env),
                is_serial(source_series(of), 1, of.steps@, n as int),
                turned(
                    turns,
                    then(
                        led_by(
                            begins(t, source_start(first, None, of, by_of(been)), been),
                            1,
                            t,
                            of.steps@,
                            been,
                            n,
                        ),
                        first_step(cut),
                    ),
                ),
            )
            &&& tidy(r, h, cols_of(now.env))
        }
}

/// [`answers`] for a query with a `FORK` at command `k`: `parts` is how the walk before it and
/// the `FORK` came to be, and `been` is the walk behind it ([`fork_start`]), whose first `k + 1`
/// entries are padding.
pub(super) open spec fn answers_forked(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
) -> bool {
    let n = of.steps@.len();
    let start = fork_start(first, None, of, k, parts);
    &&& k < n
    &&& been.len() == n
    &&& leads_by(
        first,
        source_start(first, None, of, by_of(parts.been)),
        of.steps@,
        parts.been,
        k,
        parts.mid,
        parts.pipe,
        parts.input,
    )
    &&& is_forked(
        forked_from(parts),
        fork_branches(of.steps@[k as int].does),
        parts.runs,
        parts.after,
        parts.made,
    )
    &&& forall|i: nat|
        start.from <= i < n ==> #[trigger] has_been(parts.after, start, of.steps@, been, i)
    &&& forall|i: nat|
        start.from <= i < n ==> #[trigger] has_grown(parts.after, start, of.steps@, been, i, now)
    &&& forall|t: Told| #[trigger]
        all_ready(t, start.from, of.steps@, been, n) && is_for(t, parts.after, start) ==> {
            let h = How { t, named: now.s.named() };
            &&& is_steady(now, turns)
            &&& pinned(t, start, of.steps@, been, n, cols_of(now.env))
            &&& gives(
                r,
                h,
                cols_of(now.env),
                false,
                turned(
                    turns,
                    then(
                        led_by(begins(t, start, been), start.from, t, of.steps@, been, n),
                        first_step(cut),
                    ),
                ),
            )
            &&& tidy(r, h, cols_of(now.env))
        }
}

/// What the plan of a query's commands is: it [`answers`] them where there is no `FORK`, and
/// where there is one it [`answers_forked`]. Beside it stand the plans of the queries that its
/// conditions look in ([`all_looked`]).
pub(super) open spec fn whole_says(
    first: Lower<'_>,
    of: Query,
    context: Context,
    now: Lower<'_>,
    r: Json,
) -> bool {
    let cut = last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int;
    &&& is_begun(first, of.main) && is_ordered(of.main) ==> forall|k: int| #[trigger]
        one_fork(of.main.steps@, k) ==> exists|parts: Parts<'_>, been: Seq<Been<'_>>, turns: Turns|
         #[trigger]
            answers_forked(first, of.main, cut, k as nat, parts, been, turns, now, r)
    &&& is_begun(first, of.main) && is_ordered(of.main) ==> exists|
        been: Seq<Been<'_>>,
        turns: Turns,
    | #[trigger]
        answers(first, of.main, cut, been, turns, now, r)
    &&& first.aggs is None ==> all_looked(
        first.text@,
        first.names@,
        first.last_cut,
        now.s.named(),
        of.main.steps@,
        1,
        of.main.steps@.len() as int,
    )
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// The commands of a query and the cut that ends it.
    #[verus_spec(r =>
        ensures
            whole_says(*old(self), *query, context, *final(self), r.formal()),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    pub(super) fn whole(&mut self, query: &Query, context: Context) -> Plan {
        let mut pipe = Pipe {
            order: Vec::new(),
            most: None,
        };
        proof_decl! {
            let ghost first = *self;
            let ghost begun = pipe;
        }
        let main = self.pipeline(&query.main, None, &mut pipe);
        proof_decl! {
            let ghost mid = *self;
            let ghost made = main.formal();
            let ghost had = pipe;
        }
        let r = self.cut(main, query, &mut pipe, context);
        proof! {
            if first.aggs is None {
                lemma_all_looked_more(
                    first.text@, first.names@, first.last_cut, mid.s.named(), self.s.named(), query.main.steps@, 1,
                    query.main.steps@.len() as int,
                );
            }
            if is_begun(first, query.main) && is_ordered(query.main) {
                assert(starts(first, begun, query.main));
                let of = query.main;
                let n = of.steps@.len();
                let cut = last_cut(context, query.is_limited, super::stages::series_stats(query.main.steps@)) as int;
                let been = choose|been: Seq<Been<'_>>| #[trigger] super::steps::leads_by(
                    first, source_start(first, None, of, by_of(been)), of.steps@, been, n, mid, had, made,
                );
                assert forall|t: Told| #[trigger]
                    all_ready(t, 1, of.steps@, been, n) && is_for(t, first, source_start(first, None, of, by_of(been))) implies {
                    let h = How { t, named: self.s.named() };
                            &&& is_steady(*self, had.turns())
                    &&& pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, n, cols_of(self.env))
                    &&& gives(
                        r.formal(), h, cols_of(self.env), is_serial(source_series(of), 1, of.steps@, n as int),
                        turned(had.turns(), then(led_by(begins(t, source_start(first, None, of, by_of(been)), been), 1, t, of.steps@, been, n), first_step(cut))),
                    )
                    &&& tidy(r.formal(), h, cols_of(self.env))
                } by {
                    lemma_source_most(first, of, been, t);
                    lemma_most(first, source_start(first, None, of, by_of(been)), of.steps@, been, t, n, n);
                    let h = How { t, named: mid.s.named() };
                    let more = How { t, named: self.s.named() };
                            let may = led_by(begins(t, source_start(first, None, of, by_of(been)), been), 1, t, of.steps@, been, n);
                    assert(gives(made, h, cols_of(mid.env), is_serial(source_series(of), 1, of.steps@, n as int), turned(had.turns(), may)));
                    super::steps::lemma_more(
                        r.formal(), h, more, cols_of(mid.env), is_serial(source_series(of), 1, of.steps@, n as int),
                        turned(had.turns(), then(may, first_step(cut))),
                    );
                }
                assert forall|i: nat| 1 <= i < n implies #[trigger] has_grown(first, source_start(first, None, of, by_of(been)), of.steps@, been, i, *self) by {
                    assert(has_grown(first, source_start(first, None, of, by_of(been)), of.steps@, been, i, mid));
                    if i + 1 == n && holds_in(mid.s.named(), of.steps@[i as int].does) {
                        lemma_holds_in_more(mid.s.named(), self.s.named(), of.steps@[i as int].does);
                    }
                    assert forall|a: Lower<'_>| #[trigger] extends(a, mid) implies extends(a, *self) by {
                        super::fits::lemma_extends_trans(a, mid, *self);
                    }
                }
                assert(answers(first, of, cut, been, had.turns(), *self, r.formal()));
                assert forall|k: int| #[trigger] one_fork(of.steps@, k) implies exists|parts: Parts<'_>, been: Seq<Been<'_>>, turns: Turns| #[trigger] answers_forked(
                    first, of, cut, k as nat, parts, been, turns, *self, r.formal(),
                ) by {
                    let (parts, been) = choose|parts: Parts<'_>, been: Seq<Been<'_>>| #[trigger] leads_forked(
                        first, None, of, k as nat, parts, been, n, mid, had, made,
                    );
                    let start = fork_start(first, None, of, k as nat, parts);
                    assert forall|t: Told| #[trigger]
                        all_ready(t, start.from, of.steps@, been, n) && is_for(t, parts.after, start) implies {
                        let h = How { t, named: self.s.named() };
                        &&& is_steady(*self, had.turns())
                        &&& pinned(t, start, of.steps@, been, n, cols_of(self.env))
                        &&& gives(
                            r.formal(), h, cols_of(self.env), false,
                            turned(had.turns(), then(led_by(begins(t, start, been), start.from, t, of.steps@, been, n), first_step(cut))),
                        )
                        &&& tidy(r.formal(), h, cols_of(self.env))
                    } by {
                        lemma_most(parts.after, start, of.steps@, been, t, n, n);
                        let h = How { t, named: mid.s.named() };
                        let more = How { t, named: self.s.named() };
                        let may = led_by(begins(t, start, been), start.from, t, of.steps@, been, n);
                        assert(!is_serial(false, start.from, of.steps@, n as int));
                        assert(kept_behind(forked_from(parts), parts.after));
                        assert(gives(made, h, cols_of(mid.env), false, turned(had.turns(), may)));
                        super::steps::lemma_more(
                            r.formal(), h, more, cols_of(mid.env), false, turned(had.turns(), then(may, first_step(cut))),
                        );
                    }
                    assert forall|i: nat| start.from <= i < n implies #[trigger] has_grown(parts.after, start, of.steps@, been, i, *self) by {
                        assert(has_grown(parts.after, start, of.steps@, been, i, mid));
                        if i + 1 == n && holds_in(mid.s.named(), of.steps@[i as int].does) {
                            lemma_holds_in_more(mid.s.named(), self.s.named(), of.steps@[i as int].does);
                        }
                        assert forall|a: Lower<'_>| #[trigger] extends(a, mid) implies extends(a, *self) by {
                            super::fits::lemma_extends_trans(a, mid, *self);
                        }
                    }
                    assert(answers_forked(first, of, cut, k as nat, parts, been, had.turns(), *self, r.formal()));
                }
            }
        }
        r
    }
}

verus! {

// What the theorem says of a query as it is written --------------------------------------
/// A query has a source, and where the order of a `TS` is given by a command, its end gives it
/// none.
proof fn lemma_order_given(first: Lower<'_>, of: Pipeline, t: Told)
    requires
        is_begun(first, of),
        is_ordered(of),
        t.unordered == !super::stages::orders_in(of, of.steps@.len()),
        t.newest == (t.unordered && super::stages::reads_series(of)),
    ensures
        of.steps@.len() >= 1,
        !t.newest,
{
    hide(super::stages::orders_in);
    hide(super::stages::reads_series);
}

/// Whether a query gives `got`, up to where the columns are kept: each has there what the query
/// gives under its name, and no other column is known.
pub(super) open spec fn named_so(t: Told, of: Query, context: Context, got: Flow) -> bool {
    exists|last: Flow| #[trigger]
        super::meant_proof::query_so(t, of, context, last) && stands_for(last, got)
}

/// What comes of the commands of a query, and of the cut that ends it.
spec fn plain_ends(
    first: Lower<'_>,
    of: Query,
    context: Context,
    been: Seq<Been<'_>>,
    t: Told,
) -> spec_fn(Flow) -> bool {
    then(
        led_by(
            begins(t, source_start(first, None, of.main, by_of(been)), been),
            1,
            t,
            of.main.steps@,
            been,
            of.main.steps@.len(),
        ),
        first_step(
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
        ),
    )
}

/// Whether what the theorem of a whole query takes holds of the query and of what was lowered.
spec fn plain_asked(
    first: Lower<'_>,
    of: Query,
    context: Context,
    been: Seq<Been<'_>>,
    t: Told,
) -> bool {
    &&& is_begun(first, of.main)
    &&& is_ordered(of.main)
    &&& all_ready(t, 1, of.main.steps@, been, of.main.steps@.len())
    &&& is_for(t, first, source_start(first, None, of.main, by_of(been)))
    &&& first.names@ == of.names@
    &&& first.last_cut <= last_cut(
        context,
        of.is_limited,
        super::stages::series_stats(of.main.steps@),
    )
    &&& t.unordered == !super::stages::orders_in(of.main, of.main.steps@.len())
    &&& t.newest == (t.unordered && super::stages::reads_series(of.main))
}

/// What a plan that [`answers`] a query gives.
proof fn lemma_plain_ends(
    first: Lower<'_>,
    of: Query,
    context: Context,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
)
    requires
        plain_asked(first, of, context, been, t),
        answers(
            first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            been,
            turns,
            now,
            r,
        ),
    ensures
        named_turns(turns),
        tidy(r, How { t, named: now.s.named() }, cols_of(now.env)),
        gives(
            r,
            How { t, named: now.s.named() },
            cols_of(now.env),
            is_serial(source_series(of.main), 1, of.main.steps@, of.main.steps@.len() as int),
            turned(turns, plain_ends(first, of, context, been, t)),
        ),
{
    hide(led_by);
    hide(all_ready);
    hide(begins);
    hide(source_start);
    hide(has_been);
    hide(has_grown);
    hide(is_ordered);
    hide(is_begun);
    hide(pinned);
}

/// `query` says so of each table that may come of a plan that [`answers`] it.
proof fn lemma_plain_query(
    first: Lower<'_>,
    of: Query,
    context: Context,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
)
    requires
        plain_asked(first, of, context, been, t),
        answers(
            first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            been,
            turns,
            now,
            r,
        ),
    ensures
        forall|last: Flow|
            last.cols == cols_of(now.env) && #[trigger] plain_ends(first, of, context, been, t)(
                last,
            ) ==> super::meant_proof::query_so(t, of, context, last),
{
    hide(led_by);
    hide(all_ready);
    hide(begins);
    hide(super::meant_proof::query_so);
    hide(is_ordered);
    hide(is_begun);
    hide(pinned);
    lemma_order_given(first, of.main, t);
    let n = of.main.steps@.len();
    let start = source_start(first, None, of.main, by_of(been));
    let cut = last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@));
    assert(start.from == 1);
    assert(super::meant_proof::walks(first, start, of.main, been, n, t, cut));
    let cols = cols_of(now.env);
    assert forall|last: Flow|
        last.cols == cols && #[trigger] plain_ends(first, of, context, been, t)(
            last,
        ) implies super::meant_proof::query_so(t, of, context, last) by {
        super::meant_proof::lemma_cut_last(first, of, context, been, t, cols, last);
    }
}

/// The theorem of a whole query, said of `stages` alone: whatever rows a plan gives that
/// [`answers`] a query, they are, in every order that the last `SORT` allows, the rows that
/// [`query`](super::stages::query) gives, up to what
/// [`came_so`](super::meant_proof::came_so) gives up of each command.
///
/// What it asks beside `answers`: no `SET`, which the engine answers; that `t` says of the order
/// of a `TS` what `query` takes it to say; that no `SORT` is left out for a cut that is greater
/// than the last; and that the rule's `LIMIT` is not taken in by a comment at the end
/// ([`put_after`](super::stages::put_after)).
pub(super) proof fn lemma_answers_meant(
    first: Lower<'_>,
    of: Query,
    context: Context,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    node: Json,
    t: Told,
    p: means::Plan,
    w: World,
    at: Scope,
) -> (rows: Table)
    requires
        is_begun(first, of.main),
        is_ordered(of.main),
        answers(
            first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            been,
            turns,
            now,
            r,
        ),
        all_ready(t, 1, of.main.steps@, been, of.main.steps@.len()),
        is_for(t, first, source_start(first, None, of.main, by_of(been))),
        first.names@ == of.names@,
        first.last_cut <= last_cut(
            context,
            of.is_limited,
            super::stages::series_stats(of.main.steps@),
        ),
        t.unordered == !super::stages::orders_in(of.main, of.main.steps@.len()),
        t.newest == (t.unordered && super::stages::reads_series(of.main)),
        names_own(cols_of(now.env), r, node),
        says_plan(node, p),
        is_read(How { t, named: now.s.named() }, w),
    ensures
        table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(rows),
        exists|found: Seq<int>| #[trigger] allowed(turns, rows, found),
        forall|found: Seq<int>| #[trigger]
            allowed(turns, rows, found) ==> named_so(
                t,
                of,
                context,
                Flow {
                    cols: own_named(cols_of(now.env)),
                    rows: in_turn(rows, found),
                    series: is_serial(
                        source_series(of.main),
                        1,
                        of.main.steps@,
                        of.main.steps@.len() as int,
                    ),
                },
            ),
{
    hide(answers);
    hide(plain_ends);
    hide(plain_asked);
    hide(super::meant_proof::query_so);
    hide(names_own);
    hide(own_named);
    hide(stands_for);
    let cols = cols_of(now.env);
    let h = How { t, named: now.s.named() };
    let series = is_serial(source_series(of.main), 1, of.main.steps@, of.main.steps@.len() as int);
    assert(plain_asked(first, of, context, been, t)) by {
        reveal(plain_asked);
    }
    lemma_plain_ends(first, of, context, been, turns, now, r, t);
    lemma_plain_query(first, of, context, been, turns, now, r, t);
    let done = plain_ends(first, of, context, been, t);
    let rows = lemma_named_rows(cols, r, node, h, series, turns, done, p, w, at);
    assert forall|found: Seq<int>| #[trigger] allowed(turns, rows, found) implies named_so(
        t,
        of,
        context,
        Flow { cols: own_named(cols), rows: in_turn(rows, found), series },
    ) by {
        let got = Flow { cols: own_named(cols), rows: in_turn(rows, found), series };
        assert(is_named_of(cols, series, done, got));
        let last = choose|last: Flow| #[trigger]
            done(last) && last.cols == cols && last.series == series && stands_for(last, got);
    }
    rows
}

/// What [`answers_forked`] says of one way to read the query.
proof fn lemma_forked_told(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
)
    requires
        answers_forked(first, of, cut, k, parts, been, turns, now, r),
        all_ready(t, k + 1, of.steps@, been, of.steps@.len()),
        is_for(t, parts.after, fork_start(first, None, of, k, parts)),
    ensures
        ({
            let start = fork_start(first, None, of, k, parts);
            &&& is_steady(now, turns)
            &&& tidy(r, How { t, named: now.s.named() }, cols_of(now.env))
            &&& gives(
                r,
                How { t, named: now.s.named() },
                cols_of(now.env),
                false,
                turned(
                    turns,
                    then(
                        led_by(begins(t, start, been), k + 1, t, of.steps@, been, of.steps@.len()),
                        first_step(cut),
                    ),
                ),
            )
        }),
{
    lemma_fork_kept(first, of, k, parts, t);
    let start = fork_start(first, None, of, k, parts);
    assert(start.from == k + 1);
    assert(all_ready(t, start.from, of.steps@, been, of.steps@.len()));
}

/// What a plan that [`answers_forked`] a query gives.
proof fn lemma_forked_ends(
    first: Lower<'_>,
    of: Query,
    context: Context,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
)
    requires
        is_begun(first, of.main),
        is_ordered(of.main),
        one_fork(of.main.steps@, k as int),
        answers_forked(
            first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            k,
            parts,
            been,
            turns,
            now,
            r,
        ),
        all_ready(t, k + 1, of.main.steps@, been, of.main.steps@.len()),
        is_for(t, parts.after, fork_start(first, None, of.main, k, parts)),
        first.names@ == of.names@,
        first.last_cut <= last_cut(
            context,
            of.is_limited,
            super::stages::series_stats(of.main.steps@),
        ),
        t.unordered == !super::stages::orders_in(of.main, of.main.steps@.len()),
        t.newest == (t.unordered && super::stages::reads_series(of.main)),
    ensures
        named_turns(turns),
        tidy(r, How { t, named: now.s.named() }, cols_of(now.env)),
        gives(
            r,
            How { t, named: now.s.named() },
            cols_of(now.env),
            false,
            turned(turns, forked_ends(first, of, context, k, parts, been, t)),
        ),
{
    let cut = last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@));
    lemma_forked_told(first, of.main, cut as int, k, parts, been, turns, now, r, t);
}

/// `query` says so of each table that may come of a plan that [`answers_forked`] it.
proof fn lemma_forked_query(
    first: Lower<'_>,
    of: Query,
    context: Context,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
)
    requires
        is_begun(first, of.main),
        is_ordered(of.main),
        one_fork(of.main.steps@, k as int),
        answers_forked(
            first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            k,
            parts,
            been,
            turns,
            now,
            r,
        ),
        all_ready(t, k + 1, of.main.steps@, been, of.main.steps@.len()),
        is_for(t, parts.after, fork_start(first, None, of.main, k, parts)),
        first.names@ == of.names@,
        first.last_cut <= last_cut(
            context,
            of.is_limited,
            super::stages::series_stats(of.main.steps@),
        ),
        t.unordered == !super::stages::orders_in(of.main, of.main.steps@.len()),
        t.newest == (t.unordered && super::stages::reads_series(of.main)),
    ensures
        forall|last: Flow|
            last.cols == cols_of(now.env) && #[trigger] forked_ends(
                first,
                of,
                context,
                k,
                parts,
                been,
                t,
            )(last) ==> super::meant_proof::query_so(t, of, context, last),
{
    lemma_order_given(first, of.main, t);
    let n = of.main.steps@.len();
    let start = fork_start(first, None, of.main, k, parts);
    let most = last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@));
    lemma_fork_kept(first, of.main, k, parts, t);
    let may = led_by(begins(t, start, been), k + 1, t, of.main.steps@, been, n);
    let cols = cols_of(now.env);
    assert(super::meant_proof::walks(parts.after, start, of.main, been, n, t, most));
    let ends = forked_ends(first, of, context, k, parts, been, t);
    assert(ends == then(may, first_step(most as int)));
    assert forall|last: Flow|
        last.cols == cols && #[trigger] ends(last) implies super::meant_proof::query_so(
        t,
        of,
        context,
        last,
    ) by {
        super::meant_proof::lemma_cut_forked(first, of, context, k, parts, been, t, cols, last);
    }
}

/// What comes of the commands behind a `FORK`, and of the cut that ends the query.
spec fn forked_ends(
    first: Lower<'_>,
    of: Query,
    context: Context,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    t: Told,
) -> spec_fn(Flow) -> bool {
    then(
        led_by(
            begins(t, fork_start(first, None, of.main, k, parts), been),
            k + 1,
            t,
            of.main.steps@,
            been,
            of.main.steps@.len(),
        ),
        first_step(
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
        ),
    )
}

/// The same of a query with a `FORK` at command `k`, where a plan [`answers_forked`] it: each
/// branch is run on the one table before it, and the union of what they give goes on behind it
/// ([`forked_so`](super::meant_proof::forked_so)).
///
/// It asks the same, and of the `FORK` what `steps::fork_start` asks: no `SORT` whose order is
/// open before it or at the end of a branch, and branches that know their columns alike.
pub(super) proof fn lemma_forked_meant(
    first: Lower<'_>,
    of: Query,
    context: Context,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    node: Json,
    t: Told,
    p: means::Plan,
    w: World,
    at: Scope,
) -> (rows: Table)
    requires
        is_begun(first, of.main),
        is_ordered(of.main),
        one_fork(of.main.steps@, k as int),
        answers_forked(
            first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            k,
            parts,
            been,
            turns,
            now,
            r,
        ),
        all_ready(t, k + 1, of.main.steps@, been, of.main.steps@.len()),
        is_for(t, parts.after, fork_start(first, None, of.main, k, parts)),
        first.names@ == of.names@,
        first.last_cut <= last_cut(
            context,
            of.is_limited,
            super::stages::series_stats(of.main.steps@),
        ),
        t.unordered == !super::stages::orders_in(of.main, of.main.steps@.len()),
        t.newest == (t.unordered && super::stages::reads_series(of.main)),
        names_own(cols_of(now.env), r, node),
        says_plan(node, p),
        is_read(How { t, named: now.s.named() }, w),
    ensures
        table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(rows),
        exists|found: Seq<int>| #[trigger] allowed(turns, rows, found),
        forall|found: Seq<int>| #[trigger]
            allowed(turns, rows, found) ==> named_so(
                t,
                of,
                context,
                Flow {
                    cols: own_named(cols_of(now.env)),
                    rows: in_turn(rows, found),
                    series: false,
                },
            ),
{
    hide(answers_forked);
    hide(forked_ends);
    hide(all_ready);
    hide(fork_start);
    hide(super::meant_proof::query_so);
    hide(is_ordered);
    hide(is_begun);
    hide(names_own);
    hide(own_named);
    hide(stands_for);
    let cols = cols_of(now.env);
    let h = How { t, named: now.s.named() };
    lemma_forked_ends(first, of, context, k, parts, been, turns, now, r, t);
    lemma_forked_query(first, of, context, k, parts, been, turns, now, r, t);
    let done = forked_ends(first, of, context, k, parts, been, t);
    let rows = lemma_named_rows(cols, r, node, h, false, turns, done, p, w, at);
    assert forall|found: Seq<int>| #[trigger] allowed(turns, rows, found) implies named_so(
        t,
        of,
        context,
        Flow { cols: own_named(cols), rows: in_turn(rows, found), series: false },
    ) by {
        let got = Flow { cols: own_named(cols), rows: in_turn(rows, found), series: false };
        assert(is_named_of(cols, false, done, got));
        let last = choose|last: Flow| #[trigger]
            done(last) && last.cols == cols && last.series == false && stands_for(last, got);
    }
    rows
}

/// What a plan of a query has to give in a run: some table, whose rows are, in every order that
/// the columns of its last `SORT` allow (and some order is allowed), what the query gives.
pub(super) open spec fn gives_query(
    got: Result<Table, opentide_semantics::env::Stop>,
    turns: Turns,
    cols: Columns,
    series: bool,
    t: Told,
    of: Query,
    context: Context,
) -> bool {
    got matches Ok(rows) && {
        &&& exists|found: Seq<int>| #[trigger] allowed(turns, rows, found)
        &&& forall|found: Seq<int>| #[trigger]
            allowed(turns, rows, found) ==> named_so(
                t,
                of,
                context,
                Flow { cols: own_named(cols), rows: in_turn(rows, found), series },
            )
    }
}

/// Whether `t` says of the order of a `TS` what the query does.
pub(super) open spec fn told_order(t: Told, of: Pipeline) -> bool {
    &&& t.unordered == !super::stages::orders_in(of, of.steps@.len())
    &&& t.newest == (t.unordered && super::stages::reads_series(of))
}

/// **The theorem of a module**: where a module is that of a query as
/// [`lower`](super::lower) says it is, its `main` gives the rows of the query, in every run that
/// the premises speak of.
///
/// They are, for what was lowered step by step (`been`): `all_ready`, what each command asks of
/// the plan before it; `is_for`, that `t` is told of this text and that the events are as the
/// source reads them; and `is_read`, that the run is one of this module. A query with a `SET` is
/// asked of the engine as a whole, and nothing is said of it here. What is found is how the
/// query was lowered ([`answers`]), which pins it: another `been`, for which nothing is ready,
/// would be no answer.
pub(super) proof fn lemma_query_meant(
    m: means::Module,
    source: Text,
    context: Context,
    of: Query,
    d: super::result::Drafted<'_>,
) -> (found: (Seq<Been<'_>>, Turns))
    requires
        super::result::says_query(m, source, context, of, d),
        of.settings@.len() == 0,
        is_begun(d.first, of.main),
        is_ordered(of.main),
    ensures
        m.plans.contains_key("main"@),
        answers(
            d.first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            found.0,
            found.1,
            d.now,
            d.rows,
        ),
        forall|t: Told, w: World, at: Scope|
            #![trigger is_read(How { t, named: d.now.s.named() }, w), table(w, m.plans["main"@], at)]
            all_ready(t, 1, of.main.steps@, found.0, of.main.steps@.len()) && is_for(
                t,
                d.first,
                source_start(d.first, None, of.main, by_of(found.0)),
            ) && told_order(t, of.main) && is_read(How { t, named: d.now.s.named() }, w)
                ==> gives_query(
                table(w, m.plans["main"@], at),
                found.1,
                cols_of(d.now.env),
                is_serial(source_series(of.main), 1, of.main.steps@, of.main.steps@.len() as int),
                t,
                of,
                context,
            ),
{
    hide(answers);
    hide(all_ready);
    hide(is_for);
    hide(is_begun);
    hide(is_ordered);
    hide(names_own);
    hide(named_so);
    let cut = last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int;
    let (been, turns) = choose|been: Seq<Been<'_>>, turns: Turns| #[trigger]
        answers(d.first, of.main, cut, been, turns, d.now, d.rows);
    lemma_main_said(m, source, context, of, d);
    let p = m.plans["main"@];
    assert forall|t: Told, w: World, at: Scope|
        #![trigger is_read(How { t, named: d.now.s.named() }, w), table(w, m.plans["main"@], at)]
        all_ready(t, 1, of.main.steps@, been, of.main.steps@.len()) && is_for(
            t,
            d.first,
            source_start(d.first, None, of.main, by_of(been)),
        ) && told_order(t, of.main) && is_read(
            How { t, named: d.now.s.named() },
            w,
        ) implies gives_query(
        table(w, p, at),
        turns,
        cols_of(d.now.env),
        is_serial(source_series(of.main), 1, of.main.steps@, of.main.steps@.len() as int),
        t,
        of,
        context,
    ) by {
        let _ = lemma_answers_meant(
            d.first,
            of,
            context,
            been,
            turns,
            d.now,
            d.rows,
            d.named,
            t,
            p,
            w,
            at,
        );
    }
    (been, turns)
}

/// The same of a query with one `FORK`, its command `k`: `parts` is what was lowered before it
/// and in its branches, `been` what was behind it.
pub(super) proof fn lemma_forked_query_meant(
    m: means::Module,
    source: Text,
    context: Context,
    of: Query,
    d: super::result::Drafted<'_>,
    k: nat,
) -> (found: (Parts<'_>, Seq<Been<'_>>, Turns))
    requires
        super::result::says_query(m, source, context, of, d),
        of.settings@.len() == 0,
        is_begun(d.first, of.main),
        is_ordered(of.main),
        one_fork(of.main.steps@, k as int),
    ensures
        m.plans.contains_key("main"@),
        answers_forked(
            d.first,
            of.main,
            last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int,
            k,
            found.0,
            found.1,
            found.2,
            d.now,
            d.rows,
        ),
        forall|t: Told, w: World, at: Scope|
            #![trigger is_read(How { t, named: d.now.s.named() }, w), table(w, m.plans["main"@], at)]
            all_ready(t, k + 1, of.main.steps@, found.1, of.main.steps@.len()) && is_for(
                t,
                found.0.after,
                fork_start(d.first, None, of.main, k, found.0),
            ) && told_order(t, of.main) && is_read(How { t, named: d.now.s.named() }, w)
                ==> gives_query(
                table(w, m.plans["main"@], at),
                found.2,
                cols_of(d.now.env),
                false,
                t,
                of,
                context,
            ),
{
    hide(answers_forked);
    hide(all_ready);
    hide(is_for);
    hide(fork_start);
    hide(is_begun);
    hide(is_ordered);
    hide(names_own);
    hide(named_so);
    let cut = last_cut(context, of.is_limited, super::stages::series_stats(of.main.steps@)) as int;
    let (parts, been, turns) = choose|parts: Parts<'_>, been: Seq<Been<'_>>, turns: Turns|
     #[trigger]
        answers_forked(d.first, of.main, cut, k, parts, been, turns, d.now, d.rows);
    lemma_main_said(m, source, context, of, d);
    let p = m.plans["main"@];
    assert forall|t: Told, w: World, at: Scope|
        #![trigger is_read(How { t, named: d.now.s.named() }, w), table(w, m.plans["main"@], at)]
        all_ready(t, k + 1, of.main.steps@, been, of.main.steps@.len()) && is_for(
            t,
            parts.after,
            fork_start(d.first, None, of.main, k, parts),
        ) && told_order(t, of.main) && is_read(
            How { t, named: d.now.s.named() },
            w,
        ) implies gives_query(
        table(w, p, at),
        turns,
        cols_of(d.now.env),
        false,
        t,
        of,
        context,
    ) by {
        let _ = lemma_forked_meant(
            d.first,
            of,
            context,
            k,
            parts,
            been,
            turns,
            d.now,
            d.rows,
            d.named,
            t,
            p,
            w,
            at,
        );
    }
    (parts, been, turns)
}

/// The plan `main` of the module of a query without a `SET` is the one under the query's names.
proof fn lemma_main_said(
    m: means::Module,
    source: Text,
    context: Context,
    of: Query,
    d: super::result::Drafted<'_>,
)
    requires
        super::result::says_query(m, source, context, of, d),
        of.settings@.len() == 0,
    ensures
        m.plans.contains_key("main"@),
        says_plan(d.named, m.plans["main"@]),
{
    let plans = d.now.s.named().push(("main"@, d.node));
    assert(plans.last() == ("main"@, d.node));
    assert(opentide_semantics::canonical::member(plans, "main"@) == Some(d.node));
    assert(m.plans.dom().contains("main"@));
}

/// Where the walk behind a `FORK` starts, and the last cut that the lowering knows of there.
proof fn lemma_fork_kept(first: Lower<'_>, of: Pipeline, k: nat, parts: Parts<'_>, t: Told)
    requires
        leads_by(
            first,
            source_start(first, None, of, by_of(parts.been)),
            of.steps@,
            parts.been,
            k,
            parts.mid,
            parts.pipe,
            parts.input,
        ),
        is_forked(
            forked_from(parts),
            fork_branches(of.steps@[k as int].does),
            parts.runs,
            parts.after,
            parts.made,
        ),
        is_for(t, parts.after, fork_start(first, None, of, k, parts)),
    ensures
        fork_start(first, None, of, k, parts).from == k + 1,
        parts.after.last_cut == first.last_cut,
{
    hide(all_ready);
    hide(fork_ready);
    hide(super::forked::claims_union);
    hide(ran_branch);
    assert(kept_behind(forked_from(parts), parts.after));
}

// No choice of `been` empties the theorem -------------------------------------------------
/// Whether `_ignored` is a column the query knows after its first `k` commands, by the text
/// and the commands alone.
spec fn ignored_after(text: Seq<char>, names: Seq<Text>, of: Pipeline, k: nat) -> bool
    decreases k,
{
    let (t, name) = (told_of(text), "_ignored"@);
    if k <= 1 {
        match of.steps@[0].does {
            Does::Row(fields) => exists|m: int|
                0 <= m < fields@.len() && named_by(t, #[trigger] fields@[m]) == name,
            _ => metadata_of(source_of(of).metadata@).contains(name),
        }
    } else {
        let had = ignored_after(text, names, of, (k - 1) as nat);
        match of.steps@[k - 1].does {
            Does::Eval(fields) => had || exists|m: int|
                0 <= m < fields@.len() && named_by(t, #[trigger] fields@[m]) == name,
            Does::Keep(patterns) => piece_texts(patterns@).contains(seq![name]) || had
                && matched_by(piece_texts(patterns@), name),
            Does::Drop(patterns) => had && !matched_by(piece_texts(patterns@), name),
            Does::Rename(clauses) => now_names(stages_clauses(clauses@)).contains(name)
                || renamed_from(stages_clauses(clauses@), name) is Some && had,
            Does::Expand(e) => had || column_name(e)->0 == name,
            Does::Join(join) => had || join.lookup is Some && names_of(
                names,
                of.steps@.skip(k as int),
            ).contains(name) && !texts_in(join.lookup->0.on@).contains(name),
            Does::Other(o) => had || sets_columns(o) && texts_in(o.sets->0@).contains(name),
            Does::Grok(o) => had || (if is_read_here(o) {
                group_columns(grok_pattern(o)->0.groups).contains(name)
            } else {
                texts_in(o.sets->0@).contains(name)
            }),
            Does::Stats(stats) => stats.is_inline && had || titled(t, stats.by@, name) || titled(
                t,
                stats.gives@,
                name,
            ),
            _ => had,
        }
    }
}

/// Whether the query may have columns it does not know after its first `k` commands.
spec fn open_after(of: Pipeline, k: nat) -> bool
    decreases k,
{
    if k <= 1 {
        !(of.steps@[0].does is Row)
    } else {
        let had = open_after(of, (k - 1) as nat);
        match of.steps@[k - 1].does {
            Does::Keep(patterns) => had && exists|i: int|
                0 <= i < patterns@.len() && (#[trigger] piece_texts(patterns@)[i]).len() > 1,
            Does::Stats(stats) => stats.is_inline && had,
            _ => had,
        }
    }
}

/// [`is_sayable`] of command `i`, as a function of the text and the commands.
spec fn sayable_by(text: Seq<char>, names: Seq<Text>, of: Pipeline, i: nat) -> bool {
    let (ignored, open) = (ignored_after(text, names, of, i), open_after(of, i));
    match of.steps@[i as int].does {
        Does::Where(c) => (proved(c) || tests_casing(c)) && !ignored,
        Does::Eval(_) | Does::Sort(_) => true,
        Does::Keep(patterns) => all_read(patterns@) && (open ==> says_all(patterns@)),
        Does::Drop(patterns) => all_read(patterns@) && (open ==> says_all(patterns@)),
        Does::Rename(clauses) => all_named(clauses@) && all_there(stages_clauses(clauses@)),
        Does::Limit(count, keys) => {
            &&& count.says is Number
            &&& typed(closed(Map::empty()), count)
            &&& whole_literal(count) matches Some(n) && 0 <= n <= u32::MAX
            &&& keys@.len() > 0 ==> all_proved(keys@) && forall|j: int|
                0 <= j < keys@.len() ==> !written_only(#[trigger] keys@[j])
        },
        Does::Expand(e) => column_name(e) is Some,
        Does::Other(o) => sets_columns(o) || o.kind is Sample && readable(o.parts@),
        Does::Stats(stats) => !is_serial(source_series(of), 1, of.steps@, i as int) && !ignored
            && stats_named::all_named(text, stats),
        Does::Join(join) => join.lookup is Some,
        Does::Dedup => !open,
        Does::Grok(o) => if is_read_here(o) {
            grok_pattern(o) is Some && proved(o.of) && !written_only(o.of)
        } else {
            o.sets is Some && readable(grok_parts(o))
        },
        _ => false,
    }
}

/// Whether one of some fields has this name.
spec fn titled(t: Told, fields: Seq<Field>, name: Text) -> bool {
    exists|m: int| 0 <= m < fields.len() && title(t, #[trigger] fields[m]) == Some(name)
}

/// A number written alone is typed whatever the columns are.
proof fn lemma_number_typed(a: Columns, b: Columns, of: Expr)
    requires
        of.says is Number,
    ensures
        typed(a, of) == typed(b, of),
{
    reveal(super::fits_call::agrees_call_types);
    reveal(super::networks::agrees_network_types);
    assert(agrees_chain_types(a, of) && agrees_chain_types(b, of));
    assert(agrees_case_types(a, of) == agrees_case_types(b, of));
    assert(agrees_truncation(a, of) && agrees_truncation(b, of));
    assert(agrees_list_types(a, of) && agrees_list_types(b, of));
    assert(agrees_call_types(a, of) && agrees_call_types(b, of));
    assert(super::networks::agrees_network_types(a, of));
    assert(super::networks::agrees_network_types(b, of));
}

/// The columns of the keys of a `STATS` are those of their names.
proof fn lemma_keys_named(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    grouped: bool,
    to: Columns,
    name: Text,
)
    ensures
        key_columns(t, cols, by, grouped, to).known.contains_key(name) == (to.known.contains_key(
            name,
        ) || titled(t, by, name)),
        key_columns(t, cols, by, grouped, to).open == to.open,
    decreases by.len(),
{
    if by.len() > 0 {
        let less = by.drop_last();
        lemma_keys_named(t, cols, less, grouped, to, name);
        lemma_titled_push(t, by, name);
    }
}

/// The same of the aggregates.
proof fn lemma_gives_titles(
    t: Told,
    cols: Columns,
    gives: Seq<Field>,
    alone: bool,
    to: Columns,
    name: Text,
)
    ensures
        given_columns(t, cols, gives, alone, to).known.contains_key(name) == (to.known.contains_key(
            name,
        ) || titled(t, gives, name)),
        given_columns(t, cols, gives, alone, to).open == to.open,
    decreases gives.len(),
{
    if gives.len() > 0 {
        let less = gives.drop_last();
        lemma_gives_titles(t, cols, less, alone, to, name);
        lemma_titled_push(t, gives, name);
    }
}

/// A name of some fields is that of the last or of one before it.
proof fn lemma_titled_push(t: Told, fields: Seq<Field>, name: Text)
    requires
        fields.len() > 0,
    ensures
        titled(t, fields, name) == (titled(t, fields.drop_last(), name) || title(t, fields.last())
            == Some(name)),
{
    let less = fields.drop_last();
    if titled(t, less, name) {
        let m = choose|m: int| 0 <= m < less.len() && title(t, #[trigger] less[m]) == Some(name);
        assert(fields[m] == less[m]);
    }
    if titled(t, fields, name) {
        let m = choose|m: int|
            0 <= m < fields.len() && title(t, #[trigger] fields[m]) == Some(name);
        if m < less.len() {
            assert(less[m] == fields[m]);
        }
    }
    if title(t, fields.last()) == Some(name) {
        assert(fields[fields.len() - 1] == fields.last());
    }
}

/// The fields of a `STATS` that nothing shadows have all the names that its fields have.
proof fn lemma_kept_titles(t: Told, of: Stats, kept: Stats, name: Text)
    requires
        kept.by@ == last_named(t, of.by@),
        written_out(given_fields(t, of.gives@, of.by@), kept.gives@),
    ensures
        (titled(t, kept.by@, name) || titled(t, kept.gives@, name)) == (titled(t, of.by@, name)
            || titled(t, of.gives@, name)),
{
    let given = given_fields(t, of.gives@, of.by@);
    super::stats_weighed_proof::lemma_titles_out(t, given, kept.gives@);
    lemma_last_titles(t, of.by@, name);
    lemma_last_titles(t, of.gives@, name);
    let last = last_named(t, of.gives@);
    let free = |g: Field|
        !exists|k: int| 0 <= k < of.by@.len() && title(t, #[trigger] of.by@[k]) == title(t, g);
    assert(titled(t, given, name) == titled(t, kept.gives@, name)) by {
        if titled(t, given, name) {
            let m = choose|m: int|
                0 <= m < given.len() && title(t, #[trigger] given[m]) == Some(name);
            assert(title(t, kept.gives@[m]) == Some(name));
        }
        if titled(t, kept.gives@, name) {
            let m = choose|m: int|
                0 <= m < kept.gives@.len() && title(t, #[trigger] kept.gives@[m]) == Some(name);
            assert(title(t, given[m]) == Some(name));
        }
    }
    assert(given == last.filter(free));
    broadcast use vstd::seq_lib::group_filter_ensures;

    if titled(t, given, name) {
        let m = choose|m: int| 0 <= m < given.len() && title(t, #[trigger] given[m]) == Some(name);
        assert(last.filter(free).contains(given[m]));
        last.lemma_filter_contains_rev(free, given[m]);
        let n = choose|n: int| 0 <= n < last.len() && last[n] == given[m];
        assert(title(t, last[n]) == Some(name));
    }
    if titled(t, last, name) && !titled(t, of.by@, name) {
        let n = choose|n: int| 0 <= n < last.len() && title(t, #[trigger] last[n]) == Some(name);
        assert(free(last[n]));
        last.lemma_filter_contains(free, n);
        let m = choose|m: int| 0 <= m < given.len() && given[m] == last[n];
        assert(title(t, given[m]) == Some(name));
    }
}

/// [`last_named`] keeps every name.
proof fn lemma_last_titles(t: Told, fields: Seq<Field>, name: Text)
    ensures
        titled(t, last_named(t, fields), name) == titled(t, fields, name),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let less = fields.drop_last();
        lemma_last_titles(t, less, name);
        lemma_titled_push(t, fields, name);
        let had = last_named(t, less);
        let other = title(t, fields.last());
        let stays = |f: Field| title(t, f) != other;
        let now = last_named(t, fields);
        assert(now == had.filter(stays).push(fields.last()));
        assert(now.drop_last() =~= had.filter(stays));
        lemma_titled_push(t, now, name);
        if other != Some(name) {
            if titled(t, had, name) {
                let n = choose|n: int|
                    0 <= n < had.len() && title(t, #[trigger] had[n]) == Some(name);
                assert(stays(had[n]));
                had.lemma_filter_contains(stays, n);
                let m = choose|m: int|
                    0 <= m < had.filter(stays).len() && had.filter(stays)[m] == had[n];
                assert(title(t, had.filter(stays)[m]) == Some(name));
            }
            if titled(t, had.filter(stays), name) {
                let m = choose|m: int|
                    0 <= m < had.filter(stays).len() && title(t, #[trigger] had.filter(stays)[m])
                        == Some(name);
                assert(had.filter(stays).contains(had.filter(stays)[m]));
                had.lemma_filter_contains_rev(stays, had.filter(stays)[m]);
                let n = choose|n: int| 0 <= n < had.len() && had[n] == had.filter(stays)[m];
                assert(title(t, had[n]) == Some(name));
            }
        }
    }
}

/// The names that a `ROW` or an `EVAL` sets are known after it.
proof fn lemma_set_known(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    n: nat,
    name: Text,
)
    requires
        n <= fields.len(),
        flags.len() == fields.len(),
    ensures
        cols_at(t, cols, fields, flags, n).open == cols.open,
        cols_at(t, cols, fields, flags, n).known.contains_key(name) == (cols.known.contains_key(
            name,
        ) || exists|m: int| 0 <= m < n && named_by(t, #[trigger] fields[m]) == name),
    decreases n,
{
    if n > 0 {
        lemma_set_known(t, cols, fields, flags, (n - 1) as nat, name);
        let last = n - 1;
        if named_by(t, fields[last]) == name {
            assert(0 <= last < n);
        }
    }
}

/// So are those that a `DISSECT` or an `ENRICH` fills.
proof fn lemma_filled_known(cols: Columns, names: Seq<Text>, name: Text)
    ensures
        filled_columns(cols, names).open == cols.open,
        filled_columns(cols, names).known.contains_key(name) == (cols.known.contains_key(name)
            || names.contains(name)),
    decreases names.len(),
{
    if names.len() > 0 {
        let less = names.drop_last();
        lemma_filled_known(cols, less, name);
        assert(names =~= less.push(names.last()));
        if less.contains(name) {
            assert(names[less.index_of(name)] == name);
        }
        if names.contains(name) && name != names.last() {
            assert(less[names.index_of(name)] == name);
        }
        assert(names[names.len() - 1] == names.last());
    }
}

/// What the pins say of the columns before command `k`.
proof fn lemma_columns_said(first: Lower<'_>, of: Pipeline, been: Seq<Been<'_>>, t: Told, k: nat)
    requires
        !is_joined(of),
        1 <= k < of.steps@.len(),
        been.len() == of.steps@.len(),
        forall|j: nat|
            1 <= j < of.steps@.len() ==> #[trigger] has_been(
                first,
                source_start(first, None, of, by_of(been)),
                of.steps@,
                been,
                j,
            ),
        is_for(t, first, source_start(first, None, of, by_of(been))),
        all_ready(t, 1, of.steps@, been, k),
    ensures
        cols_of(been[k as int].l.env).known.contains_key("_ignored"@) == ignored_after(
            first.text@,
            texts_in(first.names@),
            of,
            k,
        ),
        cols_of(been[k as int].l.env).open == open_after(of, k),
        been[k as int].l.env.series == is_serial(source_series(of), 1, of.steps@, k as int),
        been[k as int].l.text@ == first.text@,
        been[k as int].l.aggs is None,
    decreases k,
{
    let (name, most) = ("_ignored"@, first_most(None, of));
    let (text, names, one) = (first.text@, texts_in(first.names@), been[k as int]);
    assert(has_been(first, source_start(first, None, of, by_of(been)), of.steps@, been, k));
    assert(all_ready(t, 1, of.steps@, been, k));
    let cols = cols_of(one.l.env);
    assert(pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, k, cols));
    reveal_strlit("_ignored");
    reveal_strlit("@timestamp");
    assert(name != "@timestamp"@) by {
        assert(name[0] == '_' && "@timestamp"@[0] == '@');
    }
    let said = told_of(text);
    assert forall|f: Field| named_by(t, f) == #[trigger] named_by(said, f) by {}
    assert forall|f: Field| title(t, f) == #[trigger] title(said, f) by {}
    if k <= 1 {
        match of.steps@[0].does {
            Does::Row(fields) => {
                let flags = been[0].way.flags;
                lemma_set_known(t, closed(Map::empty()), fields@, flags, fields@.len(), name);
                assert((exists|m: int|
                    0 <= m < fields@.len() && named_by(t, #[trigger] fields@[m]) == name)
                    == ignored_after(text, names, of, k)) by {
                    if ignored_after(text, names, of, k) {
                        let m = choose|m: int|
                            0 <= m < fields@.len() && named_by(said, #[trigger] fields@[m]) == name;
                        assert(named_by(t, fields@[m]) == name);
                    }
                    if exists|m: int|
                        0 <= m < fields@.len() && named_by(t, #[trigger] fields@[m]) == name {
                        let m = choose|m: int|
                            0 <= m < fields@.len() && named_by(t, #[trigger] fields@[m]) == name;
                        assert(named_by(said, fields@[m]) == name);
                    }
                }
            },
            _ => {
                let asked = metadata_of(source_of(of).metadata@);
                super::sources_proof::lemma_columns_all(asked);
                lemma_ignored_asked(asked, first.env.ecs);
            },
        }
    } else {
        let i = (k - 1) as nat;
        assert(all_ready(t, 1, of.steps@, been, i));
        lemma_columns_said(first, of, been, t, i);
        let before = been[i as int];
        assert(one_ready(t, of.steps@, before, i as int));
        assert(has_been(first, source_start(first, None, of, by_of(been)), of.steps@, been, i));
        assert(is_way(first, source_start(first, None, of, by_of(been)), of.steps@, before, i));
        let had = cols_of(before.l.env);
        let step = of.steps@[i as int];
        assert(cols_go(t, step, before.way, had, cols));
        match step.does {
            Does::Join(join) => {
                let on = texts_in(join.lookup->0.on@);
                let later = names_of(names, of.steps@.skip(k as int));
                assert(is_one_name(name));
                assert(before.way.look.read.contains(name) <==> later.contains(name)
                    && !on.contains(name));
                assert(cols.known.contains_key(name) == (had.known.contains_key(name)
                    || before.way.look.read.contains(name)));
            },
            Does::Eval(fields) => {
                lemma_set_known(t, had, fields@, before.way.flags, fields@.len(), name);
                if exists|m: int|
                    0 <= m < fields@.len() && named_by(t, #[trigger] fields@[m]) == name {
                    let m = choose|m: int|
                        0 <= m < fields@.len() && named_by(t, #[trigger] fields@[m]) == name;
                    assert(named_by(said, fields@[m]) == name);
                }
                if exists|m: int|
                    0 <= m < fields@.len() && named_by(said, #[trigger] fields@[m]) == name {
                    let m = choose|m: int|
                        0 <= m < fields@.len() && named_by(said, #[trigger] fields@[m]) == name;
                    assert(named_by(t, fields@[m]) == name);
                }
            },
            Does::Other(o) => {
                if sets_columns(o) {
                    lemma_filled_known(had, texts_in(o.sets->0@), name);
                }
            },
            Does::Grok(o) => {
                if is_read_here(o) {
                    super::grok_proof::lemma_fills(
                        had,
                        grok_pattern(o)->0.groups,
                        super::stages::is_single(had, o.of),
                        name,
                    );
                } else {
                    lemma_filled_known(had, texts_in(o.sets->0@), name);
                }
            },
            Does::Stats(stats) => {
                let kept = before.way.kept;
                assert(kept.by@ == last_named(t, stats.by@) && written_out(
                    given_fields(t, stats.gives@, stats.by@),
                    kept.gives@,
                )) by {
                    reveal(stats_named::kept_so);
                }
                if stats.is_inline {
                    let keys = key_columns(t, had, kept.by@, false, had);
                    lemma_keys_named(t, had, kept.by@, false, had, name);
                    let alone = super::stages::single_keys(had, kept.by@);
                    lemma_gives_titles(t, keys, kept.gives@, alone, keys, name);
                } else {
                    let none = closed(Map::empty());
                    let keys = key_columns(t, had, kept.by@, true, none);
                    let rows = super::stats_proof::rows_cols(t, had, kept);
                    lemma_keys_named(t, had, kept.by@, true, none, name);
                    lemma_gives_titles(t, rows, kept.gives@, true, keys, name);
                }
                lemma_kept_titles(t, stats, kept, name);
                lemma_titled_same(t, said, stats.by@, name);
                lemma_titled_same(t, said, stats.gives@, name);
            },
            _ => {},
        }
    }
}

/// Two that are told the same text name the fields alike.
proof fn lemma_titled_same(a: Told, b: Told, fields: Seq<Field>, name: Text)
    requires
        a.text == b.text,
    ensures
        titled(a, fields, name) == titled(b, fields, name),
{
    assert forall|f: Field| title(a, f) == #[trigger] title(b, f) by {}
    if titled(a, fields, name) {
        let m = choose|m: int|
            0 <= m < fields.len() && title(a, #[trigger] fields[m]) == Some(name);
        assert(title(b, fields[m]) == Some(name));
    }
    if titled(b, fields, name) {
        let m = choose|m: int|
            0 <= m < fields.len() && title(b, #[trigger] fields[m]) == Some(name);
        assert(title(a, fields[m]) == Some(name));
    }
}

/// A `FROM` knows `_ignored` where its `METADATA` asks for it.
proof fn lemma_ignored_asked(asked: Seq<Text>, ecs: bool)
    ensures
        from_columns(asked, ecs).known.contains_key("_ignored"@) == asked.contains("_ignored"@),
        from_columns(asked, ecs).open,
{
    reveal_strlit("_ignored");
    reveal_strlit("@timestamp");
    assert("_ignored"@ != "@timestamp"@) by {
        assert("_ignored"@[0] == '_' && "@timestamp"@[0] == '@');
    }
}

/// **No `been` changes which commands are proved.** For every `been` that [`answers`] may be
/// said of, whether command `i` is one of them is a function of the text and the commands,
/// where those before it are ready.
proof fn lemma_sayable_pinned(first: Lower<'_>, of: Pipeline, been: Seq<Been<'_>>, t: Told, i: nat)
    requires
        !is_joined(of),
        1 <= i < of.steps@.len(),
        been.len() == of.steps@.len(),
        forall|j: nat|
            1 <= j < of.steps@.len() ==> #[trigger] has_been(
                first,
                source_start(first, None, of, by_of(been)),
                of.steps@,
                been,
                j,
            ),
        is_for(t, first, source_start(first, None, of, by_of(been))),
        all_ready(t, 1, of.steps@, been, i),
    ensures
        is_sayable(been[i as int].l, of.steps@[i as int].does) == sayable_by(
            first.text@,
            texts_in(first.names@),
            of,
            i,
        ),
{
    lemma_columns_said(first, of, been, t, i);
    let l = been[i as int].l;
    if let Does::Limit(count, keys) = of.steps@[i as int].does {
        if count.says is Number {
            lemma_number_typed(cols_of(l.env), closed(Map::empty()), count);
        }
    }
}

// A `WHERE` gives its rows whatever `been` is ----------------------------------------------
/// Whether a row is one of a table that the `FROM` may give.
spec fn from_row(t: Told, source: Source, cols: Columns, row: Record) -> bool {
    exists|f: Flow, k: int| #[trigger]
        from_may(t, source)(f) && f.cols == cols && 0 <= k < f.rows.len() && (
        #[trigger] f.rows[k]).row == row
}

/// Each row has a place in any order of the rows.
proof fn lemma_has_place(found: Seq<int>, n: nat, k: int) -> (m: int)
    requires
        is_order(found, n),
        0 <= k < n,
    ensures
        0 <= m < n,
        found[m] == k,
{
    assert(found.no_duplicates());
    found.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(found.to_set().subset_of(all));
    vstd::set_lib::lemma_subset_equality(found.to_set(), all);
    assert(all.contains(k));
    assert(found.contains(k));
    found.index_of(k)
}

/// What two steps make of the tables with known columns they make of them all.
proof fn lemma_known_less(
    may: spec_fn(Flow) -> bool,
    l: Lower<'_>,
    one: spec_fn(Flow, Flow) -> bool,
    two: spec_fn(Flow, Flow) -> bool,
)
    ensures
        forall|f: Flow| #[trigger]
            then(then(as_known(may, l), one), two)(f) ==> then(then(may, one), two)(f),
{
    assert forall|f: Flow| #[trigger] then(then(as_known(may, l), one), two)(f) implies then(
        then(may, one),
        two,
    )(f) by {
        let mid = choose|mid: Flow| #[trigger] then(as_known(may, l), one)(mid) && two(mid, f);
        let before = choose|before: Flow| #[trigger] as_known(may, l)(before) && one(before, mid);
        assert(may(before));
        assert(then(may, one)(mid));
    }
}

/// **A `FROM` and a `WHERE`.** From [`answers`] and what is asked of the `FROM`'s own rows,
/// the plan gives the rows that the `WHERE` keeps of them, whatever `been` is.
proof fn lemma_where_answers(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
    source: Source,
    cond: Expr,
)
    requires
        is_plain(source),
        answers(first, of, cut, been, turns, now, r),
        all_looked(first.text@, first.names@, first.last_cut, now.s.named(), of.steps@, 1, 2),
        of.steps@.len() == 2,
        of.steps@[0].does == Does::From(source),
        of.steps@[1].does == Does::Where(cond),
        t.text == first.text@,
        reads_well(t, source, first.env.ecs),
        proved(cond) || tests_casing(cond),
        found_told(t, cond),
        !written_only(cond),
        !metadata_of(source.metadata@).contains("_ignored"@),
        events_mind_no_sort(t, from_columns(metadata_of(source.metadata@), first.env.ecs), cond),
        forall|row: Record|
            from_row(
                t,
                source,
                from_columns(metadata_of(source.metadata@), first.env.ecs),
                unsorted(row),
            ) ==> #[trigger] row_covered(
                t,
                from_columns(metadata_of(source.metadata@), first.env.ecs),
                cond,
                row,
            ),
    ensures
        looks(first.text@, first.names@, first.last_cut, now.s.named(), cond),
        cols_of(now.env) == from_columns(metadata_of(source.metadata@), first.env.ecs),
        gives(
            r,
            How { t, named: now.s.named() },
            cols_of(now.env),
            source.is_series,
            turned(turns, then(then(from_may(t, source), where_step(t, cond)), first_step(cut))),
        ),
{
    let cols = from_columns(metadata_of(source.metadata@), first.env.ecs);
    let (steps, one) = (of.steps@, been[1]);
    assert(source_of(of) == source);
    assert(is_for(t, first, source_start(first, None, of, by_of(been))));
    assert(all_ready(t, 1, steps, been, 1));
    assert(has_been(first, source_start(first, None, of, by_of(been)), of.steps@, been, 1));
    assert(has_grown(first, source_start(first, None, of, by_of(been)), of.steps@, been, 1, now));
    assert(looks_in(first.text@, first.names@, first.last_cut, now.s.named(), of.steps@[1].does));
    let h = How { t, named: one.l.s.named() };
    assert(pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, 1, cols_of(one.l.env)));
    assert(cols_of(one.l.env) == cols);
    lemma_sayable_pinned(first, of, been, t, 1);
    assert(sayable_by(first.text@, texts_in(first.names@), of, 1));
    assert(begins(t, source_start(first, None, of, by_of(been)), been) == from_may(t, source));
    assert(!is_serial(source_series(of), 1, of.steps@, 1) ==> !source.is_series);
    assert(is_serial(source_series(of), 1, of.steps@, 1) == source.is_series);
    assert(gives(one.input, h, cols, source.is_series, turned(one.turns, from_may(t, source))));
    assert(covers(one.input, h, cols, cond)) by {
        reveal(gives);
        reveal(covers);
        assert forall|p: means::Plan, w: World, at: Scope|
            #![trigger table(w, p, at)]
            says_plan(one.input, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows)
            ==> rows_covered(h.t, cols, cond, rows)) by {
            assert(gives_so(
                p,
                h,
                w,
                at,
                cols,
                source.is_series,
                turned(one.turns, from_may(t, source)),
            ));
            let rows = table(w, p, at)->Ok_0;
            let found = lemma_some_order(one.turns, rows);
            let read = Flow { cols, rows, series: source.is_series };
            assert(turned(one.turns, from_may(t, source))(read));
            assert(allowed(one.turns, read.rows, found));
            let there = Flow { rows: in_turn(read.rows, found), ..read };
            assert(from_may(t, source)(there));
            assert forall|k: int| 0 <= k < rows.len() implies #[trigger] row_covered(
                t,
                cols,
                cond,
                rows[k].row,
            ) by {
                let m = lemma_has_place(found, rows.len(), k);
                assert(there.rows[m].row == unsorted(rows[k].row));
                assert(from_row(t, source, cols, unsorted(rows[k].row)));
            }
        }
    }
    assert(is_ready(one.l, steps[1], one.input, h, one.way));
    assert(one_ready(t, steps, one, 1));
    assert(all_ready(t, 1, steps, been, 2)) by {
        assert forall|i: int| 1 <= i < 2 implies one_ready(t, steps, #[trigger] been[i], i) by {}
    }
    assert(is_serial(source_series(of), 1, of.steps@, 2) == source.is_series) by {
        assert forall|k: int| 1 <= k < 2 implies !((#[trigger] steps[k]).does is Stats) by {}
    }
    assert(led_by(from_may(t, source), 1, t, steps, been, 2) == then(
        as_known(from_may(t, source), one.l),
        where_step(t, cond),
    )) by {
        reveal_with_fuel(led_by, 2);
    }
    let last = steps.len();
    assert(all_ready(t, 1, steps, been, last));
    assert(pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, last, cols_of(now.env)));
    assert(cols_of(now.env) == cols);
    lemma_known_less(from_may(t, source), one.l, where_step(t, cond), first_step(cut));
    lemma_gives_weaker(
        r,
        How { t, named: now.s.named() },
        cols,
        source.is_series,
        turned(turns, then(led_by(from_may(t, source), 1, t, steps, been, 2), first_step(cut))),
        turned(turns, then(then(from_may(t, source), where_step(t, cond)), first_step(cut))),
    );
}

// A `FORK` of two `WHERE`s gives only rows that one of them keeps ------------------------------
/// The columns of a branch that leaves `cols`, with its name.
spec fn both_cols(cols: Columns) -> Columns {
    set_column(cols, "_fork"@, Ty::Text, true)
}

/// Whether `row`, of a table with the columns `got`, is a row of the source that `a` or `b`
/// keeps, with the name of that branch in `_fork`.
spec fn from_branch(
    t: Told,
    source: Source,
    cols: Columns,
    a: Expr,
    b: Expr,
    got: Columns,
    row: Record,
) -> bool {
    exists|s: Record, i: int, y: Record|
        #![trigger row_stands(both_cols(cols), forked(s, i), got, y)]
        {
            &&& from_row(t, source, cols, unsorted(s))
            &&& i == 0 && kept(asked(t, cols, unsorted(s)), a) || i == 1 && kept(
                asked(t, cols, unsorted(s)),
                b,
            )
            &&& row_stands(both_cols(cols), forked(s, i), got, y)
            &&& unsorted(row) == unsorted(y)
        }
}

spec fn only_branches(t: Told, source: Source, cols: Columns, a: Expr, b: Expr) -> spec_fn(
    Flow,
) -> bool {
    |f: Flow|
        forall|j: int|
            0 <= j < f.rows.len() ==> from_branch(
                t,
                source,
                cols,
                a,
                b,
                f.cols,
                (#[trigger] f.rows[j]).row,
            )
}

/// What is asked of a condition of a branch and of the source's rows.
spec fn asks_where(t: Told, source: Source, cols: Columns, cond: Expr) -> bool {
    &&& proved(cond) || tests_casing(cond)
    &&& !written_only(cond)
    &&& no_query(cond)
    &&& events_mind_no_sort(t, cols, cond)
    &&& forall|row: Record|
        from_row(t, source, cols, unsorted(row)) ==> #[trigger] row_covered(t, cols, cond, row)
}

/// Whether the branch is one `WHERE`.
spec fn is_where(of: Pipeline, cond: Expr) -> bool {
    of.steps@.len() == 1 && of.steps@[0].does == Does::Where(cond)
}

/// A branch of one `WHERE` is ready whatever its walk was, and gives what the `WHERE` keeps.
proof fn lemma_where_branch(
    before: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    i: int,
    t: Told,
    source: Source,
    cols: Columns,
    cond: Expr,
)
    requires
        0 <= i < runs.len(),
        ran_branch(before, of, runs, i),
        started_so(before, of, runs, i, t),
        branch_asks(before, of, runs.take(i), t),
        cols == cols_of(before.first.env),
        !cols.known.contains_key("_ignored"@),
        is_where(of[i], cond),
        asks_where(t, source, cols, cond),
        forall|m: int|
            0 <= m < read_table(before, t).rows.len() ==> from_row(
                t,
                source,
                cols,
                unsorted((#[trigger] read_table(before, t).rows[m]).row),
            ),
    ensures
        all_ready(t, 0, of[i].steps@, runs[i].been, of[i].steps@.len()),
        cols_of(runs[i].after.env) == cols,
        runs[i].pipe.turns().len() == 0,
{
    let run = runs[i];
    let steps = of[i].steps@;
    let start = branch_start(before, of, runs.take(i));
    let read = read_table(before, t);
    assert(kept_so(before, run.before));
    assert(is_for(t, run.before, start));
    assert(all_ready(t, 0, steps, run.been, 0));
    assert(has_been(run.before, start, steps, run.been, 0));
    let one = run.been[0];
    lemma_none_told(t, cond);
    let h = How { t, named: one.l.s.named() };
    let series = before.first.env.series;
    assert(cols_of(one.l.env) == cols);
    assert(!is_serial(series, 0, steps, 0) ==> !series);
    let may = turned(one.turns, led_by(begins(t, start, run.been), 0, t, steps, run.been, 0));
    assert(led_by(begins(t, start, run.been), 0, t, steps, run.been, 0) == reorders(read));
    assert(gives(one.input, h, cols, series, turned(one.turns, reorders(read))));
    assert(covers(one.input, h, cols, cond)) by {
        reveal(gives);
        reveal(covers);
        assert forall|p: means::Plan, w: World, at: Scope|
            #![trigger table(w, p, at)]
            says_plan(one.input, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows)
            ==> rows_covered(h.t, cols, cond, rows)) by {
            assert(gives_so(p, h, w, at, cols, series, turned(one.turns, reorders(read))));
            let rows = table(w, p, at)->Ok_0;
            let found = lemma_some_order(one.turns, rows);
            let got = Flow { cols, rows, series };
            assert(turned(one.turns, reorders(read))(got));
            assert(allowed(one.turns, got.rows, found));
            let there = Flow { rows: in_turn(got.rows, found), ..got };
            assert(reorders(read)(there));
            let order = choose|order: Seq<int>| #[trigger]
                is_order(order, read.rows.len()) && there == (Flow {
                    rows: in_turn(read.rows, order),
                    ..read
                });
            assert forall|k: int| 0 <= k < rows.len() implies #[trigger] row_covered(
                t,
                cols,
                cond,
                rows[k].row,
            ) by {
                let m = lemma_has_place(found, rows.len(), k);
                assert(there.rows.len() == rows.len());
                assert(there.rows[m].row == unsorted(rows[k].row));
                assert(there.rows[m].row == unsorted(read.rows[order[m]].row));
                assert(from_row(t, source, cols, unsorted(read.rows[order[m]].row)));
            }
        }
    }
    assert(is_ready(one.l, steps[0], one.input, h, one.way));
    assert(one_ready(t, steps, one, 0));
    assert(all_ready(t, 0, steps, run.been, 1)) by {
        assert forall|k: int| 0 <= k < 1 implies one_ready(
            t,
            steps,
            #[trigger] run.been[k],
            k,
        ) by {}
    }
    assert(is_sortless(0, steps, 1));
    assert(pinned(t, start, steps, run.been, 1, cols_of(run.after.env)));
}

/// A row that a `WHERE` of a branch gives is a row of the source that the condition keeps.
proof fn lemma_branch_row(
    t: Told,
    source: Source,
    cond: Expr,
    turns: Turns,
    before: Flow,
    out: Flow,
    k: int,
)
    requires
        turned(Seq::empty(), then(reorders(before), where_step(t, cond)))(out),
        0 <= k < out.rows.len(),
        forall|m: int|
            0 <= m < before.rows.len() ==> from_row(
                t,
                source,
                before.cols,
                unsorted((#[trigger] before.rows[m]).row),
            ),
    ensures
        from_row(t, source, before.cols, unsorted(out.rows[k].row)),
        kept(asked(t, before.cols, unsorted(out.rows[k].row)), cond),
        out.cols == before.cols,
{
    let found = lemma_some_order(Seq::empty(), out.rows);
    let there = Flow { rows: in_turn(out.rows, found), ..out };
    assert(then(reorders(before), where_step(t, cond))(there));
    let read = choose|read: Flow| #[trigger]
        reorders(before)(read) && where_step(t, cond)(read, there);
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, before.rows.len()) && read == (Flow {
            rows: in_turn(before.rows, order),
            ..before
        });
    let m = lemma_has_place(found, out.rows.len(), k);
    assert(there.rows[m].row == unsorted(out.rows[k].row));
    let keeps = |r: Tuple| kept(asked(t, read.cols, r.row), cond);
    assert(there.rows == read.rows.filter(keeps));
    read.rows.lemma_filter_pred(keeps, m);
    assert(there.rows.contains(there.rows[m]));
    read.rows.lemma_filter_contains_rev(keeps, there.rows[m]);
    let j = choose|j: int| 0 <= j < read.rows.len() && read.rows[j] == there.rows[m];
    assert(read.rows[j].row == unsorted(before.rows[order[j]].row));
}

/// **A `FROM` and a `FORK` of two `WHERE`s.** From [`answers_forked`], whatever its parts are,
/// every row of the answer is a row of the source that `a` or `b` keeps. What is asked is of
/// the query, of the `FROM`'s own rows, and that the engine evaluates the plan that the
/// branches share.
proof fn lemma_forked_where_answers(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
    w: World,
    source: Source,
    a: Expr,
    b: Expr,
)
    requires
        is_plain(source),
        answers_forked(first, of, cut, 1, parts, been, turns, now, r),
        of.steps@.len() == 2,
        of.steps@[0].does == Does::From(source),
        fork_branches(of.steps@[1].does).len() == 2,
        is_where(fork_branches(of.steps@[1].does)[0], a),
        is_where(fork_branches(of.steps@[1].does)[1], b),
        !source.is_series,
        t.text == first.text@,
        reads_well(t, source, first.env.ecs),
        once_of(t, parts.name) is Some,
        is_read(How { t, named: parts.mid.s.named().push((parts.name, parts.input)) }, w),
        !metadata_of(source.metadata@).contains("_ignored"@),
        leaves_fork(
            seq![
                from_columns(metadata_of(source.metadata@), first.env.ecs),
                from_columns(metadata_of(source.metadata@), first.env.ecs),
            ],
        ),
        asks_where(t, source, from_columns(metadata_of(source.metadata@), first.env.ecs), a),
        asks_where(t, source, from_columns(metadata_of(source.metadata@), first.env.ecs), b),
    ensures
        gives(
            r,
            How { t, named: now.s.named() },
            cols_of(now.env),
            false,
            only_branches(
                t,
                source,
                from_columns(metadata_of(source.metadata@), first.env.ecs),
                a,
                b,
            ),
        ),
{
    let cols = from_columns(metadata_of(source.metadata@), first.env.ecs);
    let (steps, mid) = (of.steps@, parts.mid);
    let of_branches = fork_branches(steps[1].does);
    let runs = parts.runs;
    let before = forked_from(parts);
    let first_start = source_start(first, None, of, by_of(parts.been));
    assert(source_of(of) == source);
    assert(source_series(of) == source.is_series);
    assert(is_for(t, first, first_start));
    assert(all_ready(t, 1, steps, parts.been, 1));
    assert(cols_of(mid.env) == cols);
    assert(is_serial(source_series(of), 1, steps, 1) == source.is_series);
    assert(!mid.env.series);
    assert(is_steady(mid, parts.pipe.turns()));
    assert(begins(t, first_start, parts.been) == from_may(t, source));
    assert(led_by(from_may(t, source), 1, t, steps, parts.been, 1) == from_may(t, source));
    let h0 = How { t, named: mid.s.named() };
    let may = turned(parts.pipe.turns(), from_may(t, source));
    assert(gives(parts.input, h0, cols, false, may));
    assert(tidy(parts.input, h0, cols));
    let more = How { t, named: mid.s.named().push((parts.name, parts.input)) };
    assert(more.named.is_prefix_of(more.named)) by {
        assert(more.named.subrange(0, more.named.len() as int) =~= more.named);
    }
    lemma_once_may(before, t, more, may, w);
    let read = read_table(before, t);
    assert forall|m: int| 0 <= m < read.rows.len() implies from_row(
        t,
        source,
        cols,
        unsorted((#[trigger] read.rows[m]).row),
    ) by {
        let found = lemma_some_order(parts.pipe.turns(), read.rows);
        assert(may(read));
        assert(allowed(parts.pipe.turns(), read.rows, found));
        let there = Flow { rows: in_turn(read.rows, found), ..read };
        assert(from_may(t, source)(there));
        let k = lemma_has_place(found, read.rows.len(), m);
        assert(there.rows[k].row == unsorted(read.rows[m].row));
    }
    let any = |f: Flow| true;
    lemma_gives_weaker(parts.input, h0, cols, false, may, any);
    assert(branch_asks(before, of_branches, runs.take(0), t));
    assert(runs.len() == 2);
    assert(ran_branch(before, of_branches, runs, 0));
    assert(started_so(before, of_branches, runs, 0, t));
    lemma_where_branch(before, of_branches, runs, 0, t, source, cols, a);
    assert(branch_asks(before, of_branches, runs.take(1), t)) by {
        assert forall|j: int| 0 <= j < runs.take(1).len() implies all_ready(
            t,
            0,
            of_branches[j].steps@,
            (#[trigger] runs.take(1)[j]).been,
            of_branches[j].steps@.len(),
        ) by {
            assert(runs.take(1)[j] == runs[0]);
        }
    }
    assert(ran_branch(before, of_branches, runs, 1));
    assert(started_so(before, of_branches, runs, 1, t));
    lemma_where_branch(before, of_branches, runs, 1, t, source, cols, b);
    assert(branch_asks(before, of_branches, runs, t)) by {
        assert forall|j: int| 0 <= j < runs.len() implies all_ready(
            t,
            0,
            of_branches[j].steps@,
            (#[trigger] runs[j]).been,
            of_branches[j].steps@.len(),
        ) by {
            assert(j == 0 || j == 1);
        }
    }
    let after_cols = Seq::new(runs.len(), |i: int| cols_of(runs[i].after.env));
    assert(after_cols =~= seq![cols, cols]);
    assert(fork_ready(before, of_branches, runs, t)) by {
        assert forall|i: int| 0 <= i < runs.len() implies (#[trigger] runs[i]).pipe.turns().len()
            == 0 by {
            assert(i == 0 || i == 1);
        }
    }
    assert(kept_behind(before, parts.after));
    let start = fork_start(first, None, of, 1, parts);
    assert(is_for(t, parts.after, start));
    assert(all_ready(t, 2, steps, been, 2));
    let x = (start.may)(t, start_flags(start, been));
    assert(led_by(begins(t, start, been), 2, t, steps, been, 2) == x);
    assert(!is_serial(false, 2, steps, 2));
    let whole = turned(turns, then(x, first_step(cut)));
    let h = How { t, named: now.s.named() };
    assert(gives(r, h, cols_of(now.env), false, whole));
    let only = only_branches(t, source, cols, a, b);
    assert forall|f: Flow|
        f.cols == cols_of(now.env) && f.series == false && whole(f) implies #[trigger] only(f) by {
        assert forall|j: int| 0 <= j < f.rows.len() implies from_branch(
            t,
            source,
            cols,
            a,
            b,
            f.cols,
            (#[trigger] f.rows[j]).row,
        ) by {
            let found = lemma_some_order(turns, f.rows);
            let cut_to = Flow { rows: in_turn(f.rows, found), ..f };
            assert(then(x, first_step(cut))(cut_to));
            let stirred_to = choose|s: Flow| #[trigger] x(s) && first_step(cut)(s, cut_to);
            let m = lemma_has_place(found, f.rows.len(), j);
            assert(cut_to.rows[m].row == unsorted(f.rows[j].row));
            assert(cut_to.rows == taken_first(stirred_to.rows, cut));
            assert(cut_to.rows.len() == f.rows.len());
            assert(cut_to.rows.len() <= stirred_to.rows.len());
            assert(stirred_to.rows[m] == cut_to.rows[m]);
            let a_of = turned(parts.pipe.turns(), from_may(t, source));
            let union = then(a_of, standing(fork_rel(t, of_branches, runs)));
            assert(then(union, stirred())(stirred_to));
            let u = choose|u: Flow| #[trigger] union(u) && stirred()(u, stirred_to);
            let order = choose|order: Seq<int>| #[trigger]
                is_order(order, u.rows.len()) && stirred_to == (Flow {
                    rows: in_turn(u.rows, order),
                    ..u
                });
            let p = order[m];
            assert(stirred_to.rows[m].row == unsorted(u.rows[p].row));
            let start_of = choose|s: Flow| #[trigger]
                a_of(s) && standing(fork_rel(t, of_branches, runs))(s, u);
            let meant = choose|meant: Flow| #[trigger]
                fork_rel(t, of_branches, runs)(start_of, meant) && stands_for(meant, u);
            let forked_by = forked_of(t, of_branches, runs, start_of);
            let outs = choose|outs: Seq<Flow>| #[trigger]
                outs_of(forked_by, start_of, outs) && fork_union(start_of, outs, meant);
            assert(outs.len() == 2);
            assert(forked_by.cols[0] == cols && forked_by.cols[1] == cols);
            let named = tagged(outs);
            let tables = choose|tables: Seq<Table>| #[trigger]
                all_united(named, meant.cols, Set::empty(), tables) && mixed(
                    numbered(tables),
                    meant.rows,
                );
            assert(tables.len() == 2);
            assert(table_united(named[0], meant.cols, Set::empty(), tables[0]));
            assert(table_united(named[1], meant.cols, Set::empty(), tables[1]));
            let n0 = tables[0].len();
            let parts_rows = numbered(tables);
            assert(tables.drop_last().drop_last() =~= Seq::<Table>::empty());
            assert(tables.drop_last().last() == tables[0]);
            assert(numbered(tables.drop_last().drop_last()) =~= Seq::<(int, Tuple)>::empty());
            reveal_with_fuel(numbered, 3);
            assert(parts_rows.len() == n0 + tables[1].len());
            let places = choose|places: Seq<int>| #[trigger]
                picks(rows_of(parts_rows), meant.rows, places) && (forall|i: int, j: int|
                    0 <= i < j < places.len() && parts_rows[#[trigger] places[i]].0
                        == parts_rows[#[trigger] places[j]].0 ==> places[i] < places[j]);
            assert(row_stands(meant.cols, meant.rows[p].row, u.cols, u.rows[p].row));
            let q = places[p];
            let which: int = if q < n0 {
                0
            } else {
                1
            };
            let at = if q < n0 {
                q
            } else {
                q - n0
            };
            assert(meant.rows[p] == parts_rows[q].1);
            assert(parts_rows[q].1 == tables[which][at]);
            assert(named[which].rows[at].row == forked(outs[which].rows[at].row, which));
            assert(row_united(
                named[which].cols,
                named[which].rows[at].row,
                meant.cols,
                Set::empty(),
                tables[which][at].row,
            ));
            let cond = if which == 0 {
                a
            } else {
                b
            };
            assert((forked_by.steps[which])(start_of, outs[which]));
            assert(outs_of(forked_by, start_of, outs));
            assert(outs[which].cols == cols);
            assert(outs[which].cols == start_of.cols) by {
                let some = lemma_some_order(Seq::empty(), outs[which].rows);
                let (bs, rn) = (of_branches[which].steps@, runs[which]);
                reveal_with_fuel(led_by, 2);
                assert(led_by(reorders(start_of), 0, t, bs, rn.been, bs.len()) == then(
                    as_known(reorders(start_of), rn.been[0].l),
                    where_step(t, cond),
                ));
            }
            assert(start_of.cols == cols);
            assert forall|m: int| 0 <= m < start_of.rows.len() implies from_row(
                t,
                source,
                start_of.cols,
                unsorted((#[trigger] start_of.rows[m]).row),
            ) by {
                let found = lemma_some_order(parts.pipe.turns(), start_of.rows);
                assert(allowed(parts.pipe.turns(), start_of.rows, found));
                let there = Flow { rows: in_turn(start_of.rows, found), ..start_of };
                assert(from_may(t, source)(there));
                let k = lemma_has_place(found, start_of.rows.len(), m);
                assert(there.rows[k].row == unsorted(start_of.rows[m].row));
            }
            assert(turned(Seq::empty(), then(reorders(start_of), where_step(t, cond)))(outs[which]))
                by {
                reveal_with_fuel(led_by, 2);
            }
            lemma_branch_row(t, source, cond, Seq::empty(), start_of, outs[which], at);
            let s = outs[which].rows[at].row;
            assert(from_row(t, source, cols, unsorted(s)));
            assert(named[which].cols == both_cols(cols));
            let y = u.rows[p].row;
            assert(row_stands(both_cols(cols), forked(s, which), u.cols, y)) by {
                assert forall|name: Text| #[trigger]
                    known_to(u.cols, name) && seen(both_cols(cols), forked(s, which), name) == seen(
                        u.cols,
                        y,
                        name,
                    ) || !known_to(u.cols, name) && value_at(y, doubled(name)) is Missing by {
                    assert(may_have(both_cols(cols), name));
                    let out = tables[which][at].row;
                    assert(cell(meant.cols, out, name) == cell(
                        both_cols(cols),
                        forked(s, which),
                        name,
                    ));
                    assert(known_to(u.cols, name) ==> seen(meant.cols, out, name) == seen(
                        u.cols,
                        y,
                        name,
                    ));
                }
            }
        }
    }
    lemma_gives_weaker(r, h, cols_of(now.env), false, whole, only);
}

// A later command whose premise reads the marks ------------------------------------------
/// `ROW` of a list literal that is not of one value, then an `EVAL` of one field that reads it,
/// as `MV_SORT` does: whatever `been` is, the columns before the `EVAL` are the query's own,
/// so what is asked of them is what is asked of the query. The column is not one value there,
/// as `MV_SORT` needs.
proof fn lemma_row_sort_asked(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
    row: Seq<Field>,
    sort: Seq<Field>,
    read: Expr,
)
    requires
        answers(first, of, cut, been, turns, now, r),
        is_for(t, first, source_start(first, None, of, by_of(been))),
        of.steps@.len() == 2,
        of.steps@[0].does matches Does::Row(f) && f@ == row,
        of.steps@[1].does matches Does::Eval(f) && f@ == sort,
        row.len() == 1,
        row[0].value.says matches Says::List(items) && items@.len() != 1,
        sort.len() == 1,
        read.says matches Says::Name(Some(n)) && n@ == named_by(t, row[0]),
        field_static(
            field_cols(closed(Map::empty()), named_by(t, row[0]), row[0].value, false),
            sort[0].value,
        ),
    ensures
        cols_of(been[1].l.env) == field_cols(
            closed(Map::empty()),
            named_by(t, row[0]),
            row[0].value,
            false,
        ),
        !meaning::single(cols_of(been[1].l.env), read),
        any_static(t, cols_of(been[1].l.env), sort),
{
    let none = closed(Map::empty());
    let flags = been[0].way.flags;
    assert(has_been(first, source_start(first, None, of, by_of(been)), of.steps@, been, 1));
    assert(all_ready(t, 1, of.steps@, been, 1));
    assert(pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, 1, cols_of(been[1].l.env)));
    assert(flags_fit(t, none, row, flags));
    assert(cols_at(t, none, row, flags, 0) == none);
    assert(!meaning::single(none, row[0].value));
    assert(!flags[0]);
    reveal_with_fuel(cols_at, 2);
    assert(cols_of(been[1].l.env) == field_cols(none, named_by(t, row[0]), row[0].value, false));
}

/// `FROM`, an `EVAL` of one field that calls `MV_DEDUPE`, and an `EVAL` of one field that
/// reads its column, as `MV_SORT` does: the same of the second `EVAL`, for every `been` whose
/// first `EVAL` is ready.
proof fn lemma_from_sort_asked(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
    t: Told,
    source: Source,
    dedupe: Seq<Field>,
    sort: Seq<Field>,
    read: Expr,
)
    requires
        is_plain(source),
        answers(first, of, cut, been, turns, now, r),
        is_for(t, first, source_start(first, None, of, by_of(been))),
        all_ready(t, 1, of.steps@, been, 2),
        of.steps@.len() == 3,
        of.steps@[0].does == Does::From(source),
        of.steps@[1].does matches Does::Eval(f) && f@ == dedupe,
        of.steps@[2].does matches Does::Eval(f) && f@ == sort,
        dedupe.len() == 1,
        dedupe[0].value.says matches Says::Call(c) && c.name@ == "mv_dedupe"@,
        sort.len() == 1,
        read.says matches Says::Name(Some(n)) && n@ == named_by(t, dedupe[0]),
        field_static(
            field_cols(
                from_columns(metadata_of(source.metadata@), first.env.ecs),
                named_by(t, dedupe[0]),
                dedupe[0].value,
                false,
            ),
            sort[0].value,
        ),
    ensures
        cols_of(been[2].l.env) == field_cols(
            from_columns(metadata_of(source.metadata@), first.env.ecs),
            named_by(t, dedupe[0]),
            dedupe[0].value,
            false,
        ),
        !meaning::single(cols_of(been[2].l.env), read),
        any_static(t, cols_of(been[2].l.env), sort),
{
    let cols = from_columns(metadata_of(source.metadata@), first.env.ecs);
    let flags = been[1].way.flags;
    assert(source_of(of) == source);
    assert(has_been(first, source_start(first, None, of, by_of(been)), of.steps@, been, 1));
    assert(has_been(first, source_start(first, None, of, by_of(been)), of.steps@, been, 2));
    assert(all_ready(t, 1, of.steps@, been, 1));
    assert(pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, 1, cols_of(been[1].l.env)));
    assert(cols_of(been[1].l.env) == cols);
    assert(pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, 2, cols_of(been[2].l.env)));
    assert(cols_go(t, of.steps@[1], been[1].way, cols, cols_of(been[2].l.env)));
    assert(flags_fit(t, cols, dedupe, flags));
    assert(cols_at(t, cols, dedupe, flags, 0) == cols);
    let e = dedupe[0].value;
    assert(!meaning::single(cols, e)) by {
        reveal_strlit("mv_dedupe");
        reveal_strlit("round");
        if let Says::Call(c) = e.says {
            assert(c.name@.len() != "round"@.len());
            if meaning::single(cols, e) {
                lemma_call_bounded(
                    c.name@,
                    meaning::singles_to(cols, e, c.args@.len()),
                    meaning::type_of(cols, e),
                );
            }
        }
    }
    assert(!flags[0]);
    reveal_with_fuel(cols_at, 2);
    assert(cols_of(been[2].l.env) == field_cols(cols, named_by(t, dedupe[0]), e, false));
}

} // verus!
