//! The commands of a query, one after another.
//!
//! Verus: proved in #5242
//!
//! [`Lower::command`] takes each command to the function that lowers it, and
//! [`Lower::pipeline`] goes over them. In the frame of `staged` a query is so the commands
//! of `stages` one after the other ([`led_by`]), each up to how a column is stored. What a
//! command's own proof asks of its rows and of the engine is a premise here too
//! ([`is_ready`]). It is asked of plans that give what the commands before say
//! ([`has_been`]), so no other plan makes the claim empty.
//!
//! How the lowering came to its plan ([`Been`]) is only said to exist, as its states are no
//! function of the query. A premise that hangs on a state that may be any would let a wrong
//! one empty the claim. So what stands of the first commands ([`stands`]) says the columns
//! before the next one, from the start ([`Start`]) on, each from those before it
//! ([`cols_go`]), with no word of a plan, and the text and whether the rows are a time
//! series. Whether a command is one of those that are proved is then a function of the query,
//! where the commands before are ready (`whole::lemma_sayable_pinned`), and a `FROM` and a
//! `WHERE` give their rows for every history (`whole::lemma_where_answers`, with its
//! premises). What is decided of a command ([`is_way`]: whether
//! a `SORT` is left out, the fields of a `STATS` that nothing shadows) is pinned to what the
//! query says, and the plans named before a command are the first of those named after it
//! ([`has_grown`]).
//!
//! A query with one `FORK` is read in three parts ([`leads_forked`]): the walk before it,
//! the `FORK` of what that gives ([`is_forked`](super::forked::is_forked)), and a walk that
//! starts behind it ([`fork_start`]). Elasticsearch takes one `FORK` in a query and none in a
//! branch, so a walk over a branch has none. The entries of the third walk's `been` up to the
//! `FORK` are padding, of which nothing is said. Its start is the union in any order: each
//! branch gives its rows in any order, so that says no less than the union that keeps each
//! branch's.
//!
//! What stays only said to exist:
//!
//! - The plan before a command. Where the commands before are ready it gives rows that they
//!   allow. Every premise asks something of all the plans written as it, so one that is no
//!   plan only eases a premise.
//! - Which columns of an `EVAL` or a `ROW` hold no list (`Way.flags`, one for each field), and
//!   the same of the columns that a `STATS` computes. The lowering's are right (`flags_proof`),
//!   but the theorem does not say that its flags are the lowering's. They are bounded from
//!   above: a column is said to hold no list only where the query itself says its value is none
//!   ([`flags_fit`](super::flags_proof::flags_fit), and of a `STATS`
//!   [`singles_bounded`](super::stats_over_proof::singles_bounded)). Nothing bounds them from
//!   below. `MV_SORT`, which takes no column of one value, reads them, and the bound is what it
//!   needs. A `STATS` with a first or a last value reads them too, and asks that a key leave
//!   the mark of its column as it was: where a key has the name of that column and another
//!   value, flags that fit and say too little can make that premise false. So can they where a
//!   `FORK` puts the columns of its branches together
//!   ([`of_one_shape`](super::united_proof::of_one_shape)), if two branches compute one column.
//! - The same flags of a `SORT`: its premise is asked with none of the columns known or with
//!   whichever they are, so they only ease it.
//! - The columns of the last `SORT` (`turns`).
//! - The mark of a `LOOKUP JOIN`, under which the columns of its index stand while the two
//!   are joined (`look.mark`): it begins with `$lookup.`. The join drops those columns when
//!   it is done, so no row of a command has one under any mark, and it may be any.
//!
//! Every command gives tidy rows ([`tidy`](super::columns_proof::tidy)) where it is given
//! them, so the same contract holds of a command behind a `FROM`, a `ROW` and a `STATS`. A
//! `STATS` reads the table as the plan before it has it, with the keys of the last `SORT`
//! still in it, and gives its groups in any order. `whole` puts the last cut behind the
//! commands.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Pipeline, Stats, Step};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Field, Source};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use super::among_proof::tests_casing;
#[cfg(verus_keep_ghost)]
use super::asked_proof::{
    answers_some, covers_parts, filled_columns, grok_parts, grok_step, grok_told, is_told,
    other_step, readable, sample_step, sets_columns, told_of,
};
#[cfg(verus_keep_ghost)]
use super::chained_proof::{
    lemma_eval_turned, lemma_gives_tidied, lemma_tidy_given, lemma_where_turned, stood, tidied,
    tidy_flow,
};
#[cfg(verus_keep_ghost)]
use super::columns::{carries, kept_pinned, renamed_pinned, says_all, stages_clauses};
#[cfg(verus_keep_ghost)]
use super::columns_proof::{named_turns, project_step, standing, texts_in, tidy};
#[cfg(verus_keep_ghost)]
use super::dedup::dedup_step;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{
    chained, cols_at, covers_eval, eval_given, eval_static, lemma_gives_dressed, lemma_gives_more,
    lemma_gives_named,
};
#[cfg(verus_keep_ghost)]
use super::expanded_proof::{covers_expand, expand_step, expanded_columns};
use super::expr::{Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, extends, lemma_extends_refl, lemma_extends_trans, proved, whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::flags_proof::{
    any_flat, any_static, covers_any, flags_fit, inv_fit, lemma_asks_covers, says_flags,
};
#[cfg(verus_keep_ghost)]
use super::forked::{
    Before, Branch, fork_ready, fork_rel, is_forked, is_unordered, kept_behind, lemma_forked_eased,
};
#[cfg(verus_keep_ghost)]
use super::grok_proof::{grok_ready, groks_step, groups_cols};
#[cfg(verus_keep_ghost)]
use super::inline_proof::{inline_step, window_ready, window_said};
#[cfg(verus_keep_ghost)]
use super::joined_proof::{joined_may, lemma_gives_joined};
#[cfg(verus_keep_ghost)]
use super::limited_proof::{covers_limit, limit_by_step};
#[cfg(verus_keep_ghost)]
use super::looked::{is_listed_by, is_look_of, is_looked, names_of};
#[cfg(verus_keep_ghost)]
use super::looked_proof::{
    Looked, covers_lookup, is_answered, is_index, is_named, looked_columns, lookup_step,
    lookup_wide,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, upper};
use super::others::places_of_fields;
#[cfg(verus_keep_ghost)]
use super::others::{asks_whole, is_read_here};
#[cfg(verus_keep_ghost)]
use super::queried_told::{
    all_looked, found_told, holds_both, lemma_all_looked_more, lemma_holds_more, lemma_looks_hold,
    lemma_looks_more, looks, looks_in,
};
#[cfg(verus_keep_ghost)]
use super::renamed_proof::{all_there, rename_step};
#[cfg(verus_keep_ghost)]
use super::several_proof::{
    Joined, Run, all_runs_ready, came_several, is_joined, is_several, joined_start, parts_of,
    run_ready, starts_several,
};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted::{is_limit, is_limit_by};
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, allowed, in_turn, limit_step, turned};
#[cfg(verus_keep_ghost)]
use super::sorting_proof::{covers_sort, keys_static};
#[cfg(verus_keep_ghost)]
use super::sorts_proof::{mixed_step, sort_left};
#[cfg(verus_keep_ghost)]
use super::sources_proof::{
    from_columns, from_may, is_plain, made_of_row, metadata_of, reads_well, row_ready, row_start,
};
#[cfg(verus_keep_ghost)]
use super::staged::{How, covers, gives, gives_so, is_read, then, where_step};
#[cfg(verus_keep_ghost)]
use super::stages::{
    Flow, Told, all_named, all_read, closed, grok_pattern, is_aggregate_call, is_single,
    piece_texts, projected_columns, single_keys,
};
#[cfg(verus_keep_ghost)]
use super::stats_named;
#[cfg(verus_keep_ghost)]
use super::stats_named::inline::{inline_lowered, knows_lists};
#[cfg(verus_keep_ghost)]
use super::stats_over_proof::{
    alike_cols, apart_values, covers_over, covers_split, over_ready, over_step, singles_bounded,
    split_so, widened,
};
#[cfg(verus_keep_ghost)]
use super::stats_proof::{stats_cols, stats_ready, stats_step};
#[cfg(verus_keep_ghost)]
use super::stats_whole::known_single;
#[cfg(verus_keep_ghost)]
use super::stats_whole::{covers_stats, quiet_keys};
#[cfg(verus_keep_ghost)]
use super::turned_proof::sort_step;
#[cfg(verus_keep_ghost)]
use super::united_proof::{alike, cols_in, of_one_shape};
#[cfg(verus_keep_ghost)]
use super::unsorted_proof::events_mind_no_sort;
#[cfg(verus_keep_ghost)]
use super::windowed_proof::inline_cols;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, says_plan};
use crate::words::BoxRows;

verus! {

// One command ------------------------------------------------------------------------------
/// What the lowering decides of a command.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Way {
    /// Whether each field of an `EVAL`, or each key of a `SORT`, is known to hold no list.
    pub flags: Seq<bool>,
    /// Whether it left out a `SORT` whose order nothing reads.
    pub left: bool,
    /// The fields of a `STATS` that nothing shadows.
    pub kept: Stats,
    /// The columns of the last `SORT`, which a `STATS` reads its table with.
    pub turns: Turns,
    /// How it reads a `LOOKUP JOIN`.
    pub look: Looked,
    /// Whether a later command lists all columns that it gives, as a join asks.
    pub listed: bool,
    /// Whether it knows of each key of an `INLINE STATS` that it holds no list.
    pub one: bool,
}

/// Whether the reading of a join is the one that the query says: its index, the columns of its
/// `ON` and those that the later commands name, and whether one of them lists all it gives.
pub(super) open spec fn joined_so(
    text: Seq<char>,
    names: Seq<String>,
    does: Does,
    rest: Seq<Step>,
    way: Way,
) -> bool {
    match does {
        Does::Join(join) => way.listed == is_listed_by(rest) && (join.lookup is Some && way.listed
            ==> is_look_of(way.look, text, join, names_of(texts_in(names), rest))),
        _ => true,
    }
}

/// Whether an `INLINE STATS` is lowered as one of which no key is a list wherever the lowering
/// has to know that: where each key is a column that is said to hold none.
pub(super) open spec fn inlined_so(l: Lower<'_>, input: Json, does: Does, way: Way) -> bool {
    does matches Does::Stats(of) ==> of.is_inline && stats_named::all_named(l.text@, of)
        && !l.env.series && way.kept.gives@.len() > 0 ==> way.one || knows_lists(l, input, way.kept)
}

/// Whether the query knows `_ignored`, of which a `WHERE` may be asked of the engine
/// ([`Lower::reads_index`], [`Lower::counts_index`]).
pub(super) open spec fn knows_ignored(l: Lower<'_>) -> bool {
    cols_of(l.env).known.contains_key("_ignored"@)
}

/// Whether a command is one of those that are proved, as it is written: its own proof says
/// what each of these leaves out.
///
/// A `LOOKUP JOIN` on columns is one, where a later command lists all it gives ([`is_ready`]).
/// The lowering brings the columns of the index that a later command names, and `stages` each
/// that the index has: what comes of it ([`led`]) is the rows of `stages` as they look on every
/// name but those of the index that no later command names
/// ([`lookup_step`](super::looked_proof::lookup_step)), and the commands after it are said of
/// those rows. That they give the same of the rows of `stages` itself is not proved.
///
/// The others are left out because what the lowering says of them and what
/// [`stages`](super::stages) says differ, or because one of the two says too little:
///
/// - `DISSECT` and `ENRICH` whose columns the query does not name: `stages` opens the columns,
///   and the lowering knows of no new one.
/// - `GROK` whose pattern the lowering reads and the definition of modules does not: `stages`
///   asks the engine for the columns. So is one of a value whose own proof waits.
/// - `COMPLETION`: `stages` says of the column that it is a text and no list, and the lowering
///   knows nothing of it. Its options after `WITH` are not among the parts that are asked
///   with, so two that differ there alone ask the same.
/// - `RERANK` is not read by the lowering, which then knows nothing of any column.
/// - `CHANGE_POINT`: `stages` sorts the rows by the key and cuts them at 1,000, as the
///   documentation says; the lowering keeps them all in their order. Elasticsearch runs it
///   with a platinum licence alone, so it is not measured.
/// - `DEDUP` where the index may have columns that the query does not know: the engine is asked.
/// - A command that is not read: `command_open` has no contract.
/// - `INLINE STATS` of which a key may be a list: what its plan gives is proved
///   (`stats_named::inline`), but by premises on the run that no whole query says yet, so
///   [`is_ready`] leaves it out.
/// - `FORK` is none of these, as it has no [`Way`]: [`leads_forked`] says what comes of it.
/// - A `LIMIT` of a `TS` is said to take some rows; [`sorted_before`](super::stages::sorted_before)
///   says which (`whole::is_ordered`).
pub(super) open spec fn is_sayable(l: Lower<'_>, does: Does) -> bool {
    match does {
        Does::Where(c) => (proved(c) || tests_casing(c)) && !knows_ignored(l),
        Does::Eval(_) | Does::Sort(_) => true,
        Does::Keep(of) => all_read(of@) && (l.env.open ==> says_all(of@)),
        Does::Drop(of) => all_read(of@) && (l.env.open ==> says_all(of@)),
        Does::Rename(of) => all_named(of@) && all_there(stages_clauses(of@)),
        Does::Limit(c, keys) => is_limit(l, c, keys@) || is_limit_by(l, c, keys@),
        Does::Expand(e) => meaning::column_name(e) is Some,
        Does::Other(o) => sets_columns(o) || o.kind is Sample && readable(o.parts@),
        Does::Stats(of) => !l.env.series && !knows_ignored(l) && stats_named::all_named(
            l.text@,
            of,
        ),
        Does::Join(join) => join.lookup is Some,
        Does::Dedup => !l.env.open,
        Does::Grok(of) => if is_read_here(of) {
            grok_pattern(of) is Some && proved(of.of) && !written_only(of.of)
        } else {
            of.sets is Some && readable(grok_parts(of))
        },
        _ => false,
    }
}

/// Whether a field of a `STATS` computes with what an aggregate gives, so that the lowering
/// makes an `EVAL` of it behind the aggregates.
pub(super) open spec fn computes(of: Stats) -> bool {
    exists|i: int| 0 <= i < of.gives@.len() && !is_aggregate_call((#[trigger] of.gives@[i]).value)
}

/// The tables that a plan gives wherever it is read.
pub(super) open spec fn tables_of(j: Json, h: How, cols: super::meaning::Columns) -> spec_fn(
    Flow,
) -> bool {
    |f: Flow|
        f.cols == cols && exists|p: means::Plan, w: World, at: Scope|
            says_plan(j, p) && is_read(h, w) && #[trigger] table(w, p, at) == Ok::<Table, Stop>(
                f.rows,
            )
}

/// What the proof of a command asks of the rows its input gives and of the engine.
pub(super) open spec fn is_ready(l: Lower<'_>, step: Step, input: Json, h: How, way: Way) -> bool {
    let cols = cols_of(l.env);
    match step.does {
        Does::Where(c) => covers(input, h, cols, c) && events_mind_no_sort(h.t, cols, c)
            && found_told(h.t, c),
        Does::Eval(of) => {
            &&& eval_given(h, l, of@)
            &&& any_static(h.t, cols, of@)
            &&& covers_any(input, h, cols, of@)
            &&& any_flat(h.t, cols, of@)
        },
        // The first of the two names no witness; the second asks less, where the lowering knows
        // that an address is no list.
        Does::Sort(keys) => way.left || (keys_static(h.t, cols, keys@, none_known(keys@.len()))
            || keys_static(h.t, cols, keys@, way.flags)) && covers_sort(input, h, cols, keys@),
        Does::Limit(_, keys) => keys@.len() == 0 || covers_limit(input, h, cols, keys@),
        Does::Expand(e) => covers_expand(input, h, cols, meaning::column_name(e)->0),
        Does::Join(_) => {
            &&& way.listed
            &&& covers_lookup(input, h, cols, way.look)
            &&& is_named(way.look, cols)
            &&& is_answered(h.t.env, way.look)
            &&& is_index(h.t.env, way.look)
        },
        Does::Other(o) => if sets_columns(o) {
            is_told(
                l,
                input,
                h,
                upper(o.name@),
                o.parts@,
                texts_in(o.sets->0@),
                told_of(h.t, cols, step.at, o),
            )
        } else {
            covers_parts(input, h, cols, o.parts@) && answers_some(h.t, upper(o.name@))
        },
        Does::Grok(of) => if is_read_here(of) {
            grok_ready(l, input, h, of)
        } else {
            is_told(
                l,
                input,
                h,
                upper("grok"@),
                grok_parts(of),
                texts_in(of.sets->0@),
                grok_told(h.t, cols, step.at, of),
            )
        },
        // Of the table as the plan has it, with the keys of a `SORT` still in it.
        Does::Stats(of) => if of.is_inline {
            &&& way.one
            &&& way.kept.gives@.len() > 0
            &&& single_keys(cols, way.kept.by@)
            &&& window_ready(h, l, input, way.kept)
        } else if computes(way.kept) {
            over_ready(h.t, cols, way.kept) && covers_over(
                input,
                h,
                cols,
                way.kept,
                tables_of(input, h, cols),
            )
        } else {
            &&& stats_ready(h.t, cols, way.kept)
            &&& quiet_keys(h.t, cols, way.kept)
            &&& covers_stats(input, h, cols, way.kept)
        },
        _ => true,
    }
}

/// Flags that say of nothing that it holds no list.
pub(super) open spec fn none_known(n: nat) -> Seq<bool> {
    Seq::new(n, |k: int| false)
}

/// The same rows in any order, without the columns of a `SORT`.
pub(super) open spec fn stirred() -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|found: Seq<int>| #[trigger]
            is_order(found, before.rows.len()) && after == (Flow {
                rows: in_turn(before.rows, found),
                ..before
            })
}

/// The columns a command leaves, where there were `before`: what pins the state of the
/// lowering before the next one, with no word of a plan.
pub(super) open spec fn cols_go(
    t: Told,
    step: Step,
    way: Way,
    before: super::meaning::Columns,
    after: super::meaning::Columns,
) -> bool {
    match step.does {
        Does::Where(_) | Does::Sort(_) | Does::Limit(..) | Does::Dedup => after == before,
        Does::Eval(of) => flags_fit(t, before, of@, way.flags) && after == cols_at(
            t,
            before,
            of@,
            way.flags,
            of@.len(),
        ),
        Does::Keep(of) => kept_pinned(before, piece_texts(of@), after),
        Does::Drop(of) => after == projected_columns(before, piece_texts(of@), false),
        Does::Rename(of) => renamed_pinned(stages_clauses(of@), before, after),
        Does::Expand(e) => after == expanded_columns(before, meaning::column_name(e)->0),
        Does::Join(_) => after == looked_columns(before, way.look),
        Does::Other(o) => if sets_columns(o) {
            after == filled_columns(before, texts_in(o.sets->0@))
        } else {
            after == before
        },
        Does::Grok(of) => if is_read_here(of) {
            after == groups_cols(before, grok_pattern(of)->0.groups, is_single(before, of.of))
        } else {
            after == filled_columns(before, texts_in(of.sets->0@))
        },
        Does::Stats(of) => if of.is_inline {
            after == inline_cols(t, before, way.kept)
        } else if computes(way.kept) {
            alike_cols(after, stats_cols(t, before, way.kept)) && singles_bounded(
                t,
                before,
                way.kept,
                after,
            )
        } else {
            after == stats_cols(t, before, way.kept)
        },
        _ => true,
    }
}

/// What comes of the tables that may come before, by a command as `stages` says it.
///
/// A `STATS` is said of the table that the plan before gives, where the order of the last
/// `SORT` is still in columns of its own, and then in any order.
pub(super) open spec fn led(may: spec_fn(Flow) -> bool, t: Told, step: Step, way: Way) -> spec_fn(
    Flow,
) -> bool {
    match step.does {
        Does::Where(c) => then(may, where_step(t, c)),
        Does::Eval(of) => stood(may, t, of@, way.flags, of@.len()),
        Does::Keep(of) => then(may, standing(project_step(of@, true))),
        Does::Drop(of) => then(may, standing(project_step(of@, false))),
        Does::Rename(of) => then(may, standing(rename_step(stages_clauses(of@)))),
        Does::Sort(keys) => if way.left {
            then(may, mixed_step())
        } else {
            then(may, sort_step(t, keys@))
        },
        Does::Limit(c, keys) => if keys@.len() == 0 {
            then(may, limit_step(t, c))
        } else {
            then(may, limit_by_step(t, c, keys@))
        },
        Does::Dedup => then(may, dedup_step()),
        Does::Expand(e) => then(may, standing(expand_step(meaning::column_name(e)->0))),
        Does::Join(_) => then(may, lookup_step(t, way.look)),
        Does::Other(o) => if sets_columns(o) {
            then(may, standing(other_step(t, step.at, o)))
        } else {
            then(may, sample_step())
        },
        Does::Grok(of) => if is_read_here(of) {
            then(may, standing(groks_step(t, of)))
        } else {
            then(may, standing(grok_step(t, step.at, of)))
        },
        // Each row stays, in the order of the last `SORT`.
        Does::Stats(of) => if of.is_inline {
            then(may, inline_step(t, way.kept))
        } else {
            let had = turned(way.turns, may);
            if computes(way.kept) {
                then(then(had, over_step(t, way.kept)), stirred())
            } else {
                then(then(had, stats_step(t, way.kept)), stirred())
            }
        },
        _ => |f: Flow| true,
    }
}

/// Whether a command is an `INLINE STATS`. Its rows are of a time series where those before
/// are, which the lowering does not take.
pub(super) open spec fn is_inline(does: Does) -> bool {
    does matches Does::Stats(of) && of.is_inline
}

/// Whether a command, so lowered, gives what `stages` says it gives.
pub(super) open spec fn leads(
    before: Lower<'_>,
    turns: Turns,
    input: Json,
    step: Step,
    way: Way,
    after: Lower<'_>,
    next: Turns,
    r: Json,
) -> bool {
    forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols_of(before.env), series, turned(turns, may))]
        h.t.text == before.text@ && h.named == before.s.named() && gives(
            input,
            h,
            cols_of(before.env),
            series,
            turned(turns, may),
        ) && tidy(input, h, cols_of(before.env)) && is_ready(before, step, input, h, way) && (
        is_inline(step.does) ==> !series) ==> {
            let more = How { t: h.t, named: after.s.named() };
            &&& step.does is Stats ==> !after.env.series
            &&& cols_go(h.t, step, way, cols_of(before.env), cols_of(after.env))
            &&& gives(
                r,
                more,
                cols_of(after.env),
                series && !(step.does is Stats),
                turned(next, led(may, h.t, step, way)),
            )
            &&& tidy(r, more, cols_of(after.env))
        }
}

/// Whether the module has the plans of each query that a `WHERE` looks in. How the lowering
/// made them is said of the whole query ([`all_looked`]).
pub(super) open spec fn holds_in(named: Seq<(Text, Json)>, does: Does) -> bool {
    does matches Does::Where(c) ==> holds_both(named, c)
}

/// Where the two plans of each query are as [`looks_in`] says, they are there.
proof fn lemma_holds_in(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, Json)>,
    does: Does,
)
    requires
        looks_in(text, names, cut, named, does),
    ensures
        holds_in(named, does),
{
    if let Does::Where(c) = does {
        lemma_looks_hold(text, names, cut, named, c);
    }
}

/// They stay there beside more plans.
pub(super) proof fn lemma_holds_in_more(
    named: Seq<(Text, Json)>,
    more: Seq<(Text, Json)>,
    does: Does,
)
    requires
        holds_in(named, does),
        named.is_prefix_of(more),
    ensures
        holds_in(more, does),
{
    if let Does::Where(c) = does {
        lemma_holds_more(named, more, c);
    }
}

/// What the lowering of a command says.
pub(super) open spec fn moves(
    before: Lower<'_>,
    pipe: Pipe,
    input: Json,
    step: Step,
    rest: Seq<Step>,
    way: Way,
    after: Lower<'_>,
    next: Pipe,
    r: Json,
) -> bool {
    &&& after.text@ == before.text@
    &&& extends(before, after)
    &&& next.most == most_after(pipe.most, step.does)
    &&& is_steady(after, next.turns())
    &&& !(step.does is Sort) && pipe.turns().len() == 0 ==> next.turns().len() == 0
    &&& way.left == is_left(step.does, rest, pipe.most, before.last_cut)
    &&& step.does matches Does::Stats(of) ==> stats_named::kept_so(before.text@, of, way.kept)
    &&& inlined_so(before, input, step.does, way)
    &&& way.turns == pipe.turns()
    &&& joined_so(before.text@, before.names@, step.does, rest, way)
    &&& after.last_cut == before.last_cut
    &&& !(step.does is Stats) ==> after.env.series == before.env.series
    &&& is_sayable(before, step.does) ==> holds_in(after.s.named(), step.does)
    &&& is_sayable(before, step.does) ==> leads(
        before,
        pipe.turns(),
        input,
        step,
        way,
        after,
        next.turns(),
        r,
    )
}

/// What the lowering keeps of itself between two commands.
pub(super) open spec fn is_steady(l: Lower<'_>, turns: Turns) -> bool {
    l.aggs is None && carries(texts_in(l.carried@), turns)
}

/// Whether the lowering leaves a command out: a `SORT` whose order nothing reads.
pub(super) open spec fn is_left(does: Does, rest: Seq<Step>, most: Option<u32>, cut: u32) -> bool {
    does is Sort && sort_left(rest, most, cut)
}

/// The most rows there can be after a command, where there were at most `most` before.
pub(super) open spec fn most_after(most: Option<u32>, does: Does) -> Option<u32> {
    match does {
        Does::Limit(count, keys) => if keys@.len() > 0 {
            most
        } else {
            let n = whole_literal(count)->0 as u32;
            Some(
                match most {
                    Some(least) => if least < n {
                        least
                    } else {
                        n
                    },
                    None => n,
                },
            )
        },
        Does::Expand(_) | Does::Join(_) => None,
        Does::Stats(of) => if of.is_inline {
            most
        } else if of.by@.len() == 0 {
            Some(1)
        } else {
            None
        },
        _ => most,
    }
}

/// The same after the first `n` commands, where `most` is what is counted before command `from`.
pub(super) open spec fn most_by(most: Option<u32>, from: nat, steps: Seq<Step>, n: nat) -> Option<
    u32,
>
    decreases n,
{
    if n <= from {
        most
    } else {
        most_after(most_by(most, from, steps, (n - 1) as nat), steps[n - 1].does)
    }
}

/// What a tidy plan gives is said of one that stands for it with more plans.
pub(super) proof fn lemma_tidy_more(j: Json, h: How, more: How, cols: super::meaning::Columns)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        tidy(j, h, cols),
    ensures
        tidy(j, more, cols),
{
    super::asked_proof::lemma_parts_more(j, h, more, cols, Seq::empty());
}

// The commands of a query -----------------------------------------------------------------------
/// The lowering before a command, with the plan so far.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Been<'q> {
    /// Its state.
    pub l: Lower<'q>,
    /// The columns of the last `SORT`.
    pub turns: Turns,
    /// The plan of the commands before.
    pub input: Json,
    /// What it decides of the command.
    pub way: Way,
    /// How the subqueries were lowered, of a `FROM` that has some.
    pub by: Joined<'q>,
}

/// How the subqueries of the source were lowered, where it has some.
pub(super) open spec fn by_of<'q>(been: Seq<Been<'q>>) -> Joined<'q> {
    been[0].by
}

/// Where a walk over commands starts: what is said of the table before command `from`, and of
/// the lowering then. A query starts behind its source ([`source_start`]), which is command 0.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Start {
    /// What the start asks of the engine.
    pub is_for: spec_fn(Told) -> bool,
    /// The tables it gives, by the flags of a `ROW`'s fields.
    pub may: spec_fn(Told, Seq<bool>) -> spec_fn(Flow) -> bool,
    /// Whether these are its columns, by the same flags.
    pub cols: spec_fn(Told, Seq<bool>, super::meaning::Columns) -> bool,
    /// Whether its rows are those of a time series.
    pub series: bool,
    /// The most rows it gives, where it says so.
    pub most: Option<u32>,
    /// The first command that is walked over.
    pub from: nat,
}

/// Whether the source of a query is a `TS`.
pub(super) open spec fn source_series(of: Pipeline) -> bool {
    of.steps@[0].does matches Does::From(source) && source.is_series
}

/// Whether the rows after the first `n` commands are those of a time series: those of the
/// start are, and no command from there on is a `STATS`.
pub(super) open spec fn is_serial(series: bool, from: nat, steps: Seq<Step>, n: int) -> bool {
    &&& series
    &&& forall|k: int| from <= k < n ==> !((#[trigger] steps[k]).does is Stats)
}

/// Those tables of `may` that have the columns, and are of a `TS`, as the lowering `l` says. What
/// comes before a command is said with it, so the columns between two commands are the
/// lowering's own and not only some that stand for them.
pub(super) open spec fn as_known(may: spec_fn(Flow) -> bool, l: Lower<'_>) -> spec_fn(
    Flow,
) -> bool {
    |f: Flow| may(f) && f.cols == cols_of(l.env) && f.series == l.env.series
}

/// What a plan gives has the columns that it is said to have.
proof fn lemma_as_known(
    j: Json,
    h: How,
    l: Lower<'_>,
    series: bool,
    turns: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.env.series == series,
        gives(j, h, cols_of(l.env), series, turned(turns, may)),
    ensures
        gives(j, h, cols_of(l.env), series, turned(turns, as_known(may, l))),
{
    super::sorted_proof::lemma_gives_weaker(
        j,
        h,
        cols_of(l.env),
        series,
        turned(turns, may),
        turned(turns, as_known(may, l)),
    );
}

/// What comes of the first `n` commands, where `start` is what comes before command `from`.
pub(super) open spec fn led_by(
    start: spec_fn(Flow) -> bool,
    from: nat,
    t: Told,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
) -> spec_fn(Flow) -> bool
    decreases n,
{
    if n <= from {
        start
    } else {
        let (had, now) = (led_by(start, from, t, steps, been, (n - 1) as nat), been[n - 1]);
        led(as_known(had, now.l), t, steps[n - 1], now.way)
    }
}

/// Whether command `i` is proved, and what its proof asks holds of the rows that its own
/// input gives.
pub(super) open spec fn one_ready(t: Told, steps: Seq<Step>, one: Been<'_>, i: int) -> bool {
    let h = How { t, named: one.l.s.named() };
    is_sayable(one.l, steps[i].does) && is_ready(one.l, steps[i], one.input, h, one.way)
}

/// The same of each of the first `n` commands from `from` on.
pub(super) open spec fn all_ready(
    t: Told,
    from: nat,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
) -> bool {
    forall|i: int| from <= i < n ==> one_ready(t, steps, #[trigger] been[i], i)
}

/// The source a query starts with.
pub(super) open spec fn source_of(of: Pipeline) -> Source {
    match of.steps@[0].does {
        Does::From(source) => source,
        _ => arbitrary(),
    }
}

/// The fields of a `ROW`.
pub(super) open spec fn row_fields(of: Does) -> Seq<Field> {
    match of {
        Does::Row(fields) => fields@,
        _ => Seq::empty(),
    }
}

/// The most rows that the source gives, where it says so.
pub(super) open spec fn first_most(most: Option<u32>, of: Pipeline) -> Option<u32> {
    if of.steps@[0].does is Row {
        Some(1)
    } else {
        most
    }
}

/// The start of a query: behind its source, which is a `FROM`, with subqueries or without, or a
/// `ROW`. `by` says how the subqueries were lowered.
pub(super) open spec fn source_start(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    by: Joined<'_>,
) -> Start {
    if is_joined(of) {
        joined_start(first, most, of, by)
    } else {
        plain_start(first, most, of)
    }
}

/// The start of a query: behind its source, a `FROM` of indices or the one row of a `ROW` with its fields
/// set, where the lowering was `first` and had counted at most `most` rows.
pub(super) open spec fn plain_start(first: Lower<'_>, most: Option<u32>, of: Pipeline) -> Start {
    let (env, named, source) = (first.env, first.s.named(), of.steps@[0].does);
    Start {
        // The source is read as it says. The fields of a `ROW` are proved, and what they ask
        // of the engine holds.
        is_for: |t: Told|
            match source {
                Does::Row(fields) => {
                    &&& eval_given(How { t, named }, first, fields@)
                    &&& row_ready(t, fields@)
                },
                _ => reads_well(t, source_of(of), env.ecs),
            },
        may: |t: Told, flags: Seq<bool>|
            match source {
                Does::Row(fields) => stood(row_start(), t, fields@, flags, fields@.len()),
                _ => from_may(t, source_of(of)),
            },
        cols: |t: Told, flags: Seq<bool>, cols: super::meaning::Columns|
            match source {
                Does::Row(fields) => {
                    flags_fit(t, closed(Map::empty()), fields@, flags) && cols == cols_at(
                        t,
                        closed(Map::empty()),
                        fields@,
                        flags,
                        fields@.len(),
                    )
                },
                _ => cols == from_columns(metadata_of(source_of(of).metadata@), env.ecs),
            },
        series: source_series(of),
        most: first_most(most, of),
        from: 1,
    }
}

/// The flags of the fields of the command before the walk, where there is one.
pub(super) open spec fn start_flags(start: Start, been: Seq<Been<'_>>) -> Seq<bool> {
    if start.from == 0 {
        Seq::empty()
    } else {
        been[0].way.flags
    }
}

/// The tables that the start gives.
pub(super) open spec fn begins(t: Told, start: Start, been: Seq<Been<'_>>) -> spec_fn(
    Flow,
) -> bool {
    (start.may)(t, start_flags(start, been))
}

/// Whether the columns after the first `n` commands are those of the start, or those that the
/// command leaves of the columns before it, as `been` has them.
pub(super) open spec fn pinned(
    t: Told,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
    cols: super::meaning::Columns,
) -> bool {
    if n <= start.from {
        (start.cols)(t, start_flags(start, been), cols)
    } else {
        cols_go(t, steps[n - 1], been[n - 1].way, cols_of(been[n - 1].l.env), cols)
    }
}

/// What a walk is read for: a text and an engine, of which the start asks no more.
pub(super) open spec fn is_for(t: Told, first: Lower<'_>, start: Start) -> bool {
    &&& t.text == first.text@
    &&& (start.is_for)(t)
}

/// Whether a plan gives what comes of the first `n` commands.
pub(super) open spec fn stands(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
    now: Lower<'_>,
    turns: Turns,
    r: Json,
) -> bool {
    forall|t: Told| #[trigger]
        all_ready(t, start.from, steps, been, n) && is_for(t, first, start) ==> {
            let h = How { t, named: now.s.named() };
            let serial = is_serial(start.series, start.from, steps, n as int);
            &&& now.text@ == first.text@
            &&& extends(first, now)
            &&& is_steady(now, turns)
            &&& now.env.series == serial
            &&& pinned(t, start, steps, been, n, cols_of(now.env))
            &&& gives(
                r,
                h,
                cols_of(now.env),
                serial,
                turned(turns, led_by(begins(t, start, been), start.from, t, steps, been, n)),
            )
            &&& tidy(r, h, cols_of(now.env))
        }
}

/// Whether what is said of the lowering before command `i` is so: the plan it had gives what
/// comes of the commands before, the command is left out where the query says so, and the
/// fields of a `STATS` are those that nothing shadows.
pub(super) open spec fn has_been(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    i: nat,
) -> bool {
    &&& stands(
        first,
        start,
        steps,
        been,
        i,
        been[i as int].l,
        been[i as int].turns,
        been[i as int].input,
    )
    &&& forall|t: Told| #[trigger]
        all_ready(t, start.from, steps, been, i) && is_for(t, first, start) && is_sayable(
            been[i as int].l,
            steps[i as int].does,
        ) ==> is_way(first, start, steps, been[i as int], i)
}

/// Whether what a command was lowered by is what the lowering decides: nothing of the
/// command's own premises is asked before.
pub(super) open spec fn is_way(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    one: Been<'_>,
    i: nat,
) -> bool {
    &&& one.way.left == is_left(
        steps[i as int].does,
        steps.skip((i + 1) as int),
        most_by(start.most, start.from, steps, i),
        first.last_cut,
    )
    &&& one.way.turns == one.turns
    &&& joined_so(
        first.text@,
        first.names@,
        steps[i as int].does,
        steps.skip((i + 1) as int),
        one.way,
    )
    &&& steps[i as int].does matches Does::Stats(stats) ==> stats_named::kept_so(
        first.text@,
        stats,
        one.way.kept,
    )
    &&& inlined_so(one.l, one.input, steps[i as int].does, one.way)
}

/// Whether the plans that the lowering had named before command `i` are the first of those it
/// has named after it, and those of each query that it looks in are among them.
pub(super) open spec fn has_grown(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    i: nat,
    now: Lower<'_>,
) -> bool {
    let next = if i + 1 < been.len() {
        been[(i + 1) as int].l
    } else {
        now
    };
    forall|t: Told| #[trigger]
        all_ready(t, start.from, steps, been, i) && is_for(t, first, start) && is_sayable(
            been[i as int].l,
            steps[i as int].does,
        ) ==> extends(been[i as int].l, next) && holds_in(next.s.named(), steps[i as int].does)
}

/// Whether no command from `from` on, of the first `n`, is a `SORT`.
pub(super) open spec fn is_sortless(from: nat, steps: Seq<Step>, n: int) -> bool {
    forall|k: int| from <= k < n ==> !((#[trigger] steps[k]).does is Sort)
}

/// What the plan of the first `n` commands gives, and that `been` is how it came to be:
/// what [`all_ready`] asks is asked of plans that give what the commands before say.
pub(super) open spec fn leads_by(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
    now: Lower<'_>,
    pipe: Pipe,
    r: Json,
) -> bool {
    &&& been.len() == n
    &&& start.from <= n
    &&& stands(first, start, steps, been, n, now, pipe.turns(), r)
    &&& forall|t: Told| #[trigger]
        all_ready(t, start.from, steps, been, n) && is_for(t, first, start) ==> now.last_cut
            == first.last_cut && pipe.most == most_by(start.most, start.from, steps, n) && (
        is_sortless(start.from, steps, n as int) ==> pipe.turns().len() == 0)
    &&& forall|i: nat| start.from <= i < n ==> #[trigger] has_been(first, start, steps, been, i)
    &&& forall|i: nat|
        start.from <= i < n ==> #[trigger] has_grown(first, start, steps, been, i, now)
}

/// The branches of a `FORK`.
pub(super) open spec fn fork_branches(does: Does) -> Seq<Pipeline> {
    match does {
        Does::Fork(branches) => branches@,
        _ => Seq::empty(),
    }
}

/// Whether the one `FORK` of a query is command `k`, and it has branches.
pub(super) open spec fn one_fork(steps: Seq<Step>, k: int) -> bool {
    &&& 0 <= k < steps.len()
    &&& steps[k].does is Fork
    &&& fork_branches(steps[k].does).len() > 0
    &&& forall|j: int| 0 <= j < steps.len() && j != k ==> !((#[trigger] steps[j]).does is Fork)
}

/// What the walk over a query with a `FORK` was, up to and with that command.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Parts<'q> {
    /// The commands before the `FORK`.
    pub been: Seq<Been<'q>>,
    /// The lowering before it.
    pub mid: Lower<'q>,
    /// What it had of `SORT` and of the rows then.
    pub pipe: Pipe,
    /// The plan of the commands before.
    pub input: Json,
    /// The name that the branches read that plan by.
    pub name: Text,
    /// The walks over the branches.
    pub runs: Seq<Branch<'q>>,
    /// The lowering behind the `FORK`.
    pub after: Lower<'q>,
    /// The plan of the `FORK`.
    pub made: Json,
}

/// What the `FORK` was lowered from.
pub(super) open spec fn forked_from<'q>(parts: Parts<'q>) -> Before<'q> {
    Before { first: parts.mid, name: parts.name, input: parts.input, turns: parts.pipe.turns() }
}

/// Where the walk behind the `FORK` at command `k` starts: at what the union of the branches
/// makes of what the commands before give. The union is in any order, which the walks over
/// the branches allow of each of them anyway.
pub(super) open spec fn fork_start(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    k: nat,
    parts: Parts<'_>,
) -> Start {
    let (source, branches) = (
        source_start(first, most, of, by_of(parts.been)),
        fork_branches(of.steps@[k as int].does),
    );
    Start {
        is_for: |t: Told|
            {
                &&& all_ready(t, 1, of.steps@, parts.been, k)
                &&& is_for(t, first, source)
                &&& fork_ready(forked_from(parts), branches, parts.runs, t)
            },
        may: |t: Told, flags: Seq<bool>|
            then(
                then(
                    turned(
                        parts.pipe.turns(),
                        led_by(begins(t, source, parts.been), 1, t, of.steps@, parts.been, k),
                    ),
                    standing(fork_rel(t, branches, parts.runs)),
                ),
                stirred(),
            ),
        cols: |t: Told, flags: Seq<bool>, cols: super::meaning::Columns|
            cols == cols_of(parts.after.env),
        series: false,
        most: None,
        from: k + 1,
    }
}

/// What the plan of the first `n` commands of a query with a `FORK` at command `k` gives: the
/// walk before it, the `FORK` of what that gives, and the walk behind it from there
/// ([`fork_start`]). The first `k + 1` entries of `been` are padding.
pub(super) open spec fn leads_forked(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    n: nat,
    now: Lower<'_>,
    pipe: Pipe,
    r: Json,
) -> bool {
    &&& k < n
    &&& leads_by(
        first,
        source_start(first, most, of, by_of(parts.been)),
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
    &&& leads_by(
        parts.after,
        fork_start(first, most, of, k, parts),
        of.steps@,
        been,
        n,
        now,
        pipe,
        r,
    )
}

/// The walk behind the `FORK` starts from what it gives.
proof fn lemma_fork_given(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    k: nat,
    parts: Parts<'_>,
    pipe: Pipe,
)
    requires
        k >= 1,
        leads_by(
            first,
            source_start(first, most, of, by_of(parts.been)),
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
        is_unordered(
            forked_from(parts),
            fork_branches(of.steps@[k as int].does),
            parts.runs,
            parts.after,
            pipe,
        ),
        pipe.most is None,
    ensures
        is_given(parts.after, pipe, parts.made, fork_start(first, most, of, k, parts)),
{
    let start = fork_start(first, most, of, k, parts);
    let source = source_start(first, most, of, by_of(parts.been));
    let (mid, after) = (parts.mid, parts.after);
    let branches = fork_branches(of.steps@[k as int].does);
    let b = forked_from(parts);
    assert forall|t: Told| #[trigger] is_for(t, after, start) implies after.carried@.len() == 0
        && pipe.turns().len() == 0 by {
        assert(all_ready(t, 1, of.steps@, parts.been, k));
        assert(is_for(t, first, source));
        assert(fork_ready(b, branches, parts.runs, t));
    }
    assert forall|t: Told, flags: Seq<bool>| is_for(t, after, start) implies #[trigger] given_at(
        after,
        parts.made,
        start,
        t,
        flags,
    ) by {
        assert(all_ready(t, 1, of.steps@, parts.been, k));
        assert(is_for(t, first, source));
        assert(fork_ready(b, branches, parts.runs, t));
        assert(kept_behind(b, after));
        let serial = is_serial(source.series, 1, of.steps@, k as int);
        let may = turned(
            parts.pipe.turns(),
            led_by(begins(t, source, parts.been), 1, t, of.steps@, parts.been, k),
        );
        assert(serial == mid.env.series);
        let whole = then(may, standing(fork_rel(t, branches, parts.runs)));
        let more = How { t, named: after.s.named() };
        assert(gives(parts.made, more, cols_of(after.env), false, whole));
        assert(more.named.is_prefix_of(more.named)) by {
            assert(more.named.subrange(0, more.named.len() as int) =~= more.named);
        }
        lemma_stirred(parts.made, more, more, cols_of(after.env), false, whole, Seq::empty());
    }
}

/// Whether a pipeline starts with a `FROM` of indices, of subqueries or of both, or with a `ROW`,
/// in a lowering at its start.
pub(super) open spec fn is_begun(l: Lower<'_>, of: Pipeline) -> bool {
    &&& of.steps@.len() > 0
    &&& match of.steps@[0].does {
        Does::From(source) => l.env.columns.0@.len() == 0 && (is_plain(source) || starts_several(
            l,
            source,
        )),
        Does::Row(_) => cols_of(l.env) == closed(Map::empty()) && !l.env.series,
        _ => false,
    }
    &&& l.aggs is None
    &&& l.carried@.len() == 0
}

/// The same, with no `SORT` before.
pub(super) open spec fn starts(l: Lower<'_>, pipe: Pipe, of: Pipeline) -> bool {
    is_begun(l, of) && pipe.turns().len() == 0
}

/// What was said of the first commands stays so once there is one more.
proof fn lemma_led_same(
    start: spec_fn(Flow) -> bool,
    from: nat,
    t: Told,
    steps: Seq<Step>,
    a: Seq<Been<'_>>,
    b: Seq<Been<'_>>,
    n: nat,
)
    requires
        n <= a.len(),
        a.is_prefix_of(b),
    ensures
        led_by(start, from, t, steps, a, n) == led_by(start, from, t, steps, b, n),
        all_ready(t, from, steps, b, n) == all_ready(t, from, steps, a, n),
    decreases n,
{
    assert forall|i: int| 0 <= i < n implies a[i] == b[i] by {}
    if n > from {
        lemma_led_same(start, from, t, steps, a, b, (n - 1) as nat);
        assert(a[n - 1] == b[n - 1]);
    }
    if all_ready(t, from, steps, b, n) {
        assert forall|i: int| from <= i < n implies one_ready(t, steps, #[trigger] a[i], i) by {
            assert(b[i] == a[i]);
        }
    }
    if all_ready(t, from, steps, a, n) {
        assert forall|i: int| from <= i < n implies one_ready(t, steps, #[trigger] b[i], i) by {
            assert(a[i] == b[i]);
        }
    }
}

/// The same of what a plan gives.
proof fn lemma_stands_same(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    a: Seq<Been<'_>>,
    b: Seq<Been<'_>>,
    n: nat,
    now: Lower<'_>,
    turns: Turns,
    r: Json,
)
    requires
        start.from <= n <= a.len(),
        a.is_prefix_of(b),
        stands(first, start, steps, a, n, now, turns, r),
    ensures
        stands(first, start, steps, b, n, now, turns, r),
{
    let from = start.from;
    assert forall|t: Told| #[trigger]
        all_ready(t, from, steps, b, n) && is_for(t, first, start) implies {
        let h = How { t, named: now.s.named() };
        let serial = is_serial(start.series, from, steps, n as int);
        &&& now.text@ == first.text@
        &&& extends(first, now)
        &&& is_steady(now, turns)
        &&& now.env.series == serial
        &&& pinned(t, start, steps, b, n, cols_of(now.env))
        &&& gives(
            r,
            h,
            cols_of(now.env),
            serial,
            turned(turns, led_by(begins(t, start, b), from, t, steps, b, n)),
        )
        &&& tidy(r, h, cols_of(now.env))
    } by {
        assert(start_flags(start, a) == start_flags(start, b)) by {
            if from > 0 {
                assert(a[0] == b[0]);
            }
        }
        lemma_led_same(begins(t, start, a), from, t, steps, a, b, n);
        assert(all_ready(t, from, steps, a, n));
        assert(n > from ==> a[n - 1] == b[n - 1]);
    }
}

/// Where a plan stands, and that it has a name, changes nothing of what it gives.
pub(super) proof fn lemma_eased(
    made: Json,
    placed: Json,
    r: Json,
    h: How,
    more: How,
    cols: super::meaning::Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        dressed(placed, made),
        more.t == h.t,
        r == placed && more.named == h.named || exists|name: Text| #[trigger]
            crate::session::refers(r, name) && more.named == h.named.push((name, placed)),
        gives(made, h, cols, series, may),
        tidy(made, h, cols),
    ensures
        gives(r, more, cols, series, may),
        tidy(r, more, cols),
{
    let whole = tidied(may, cols);
    lemma_gives_tidied(made, h, cols, series, may);
    lemma_gives_dressed(placed, made, h, cols, series, whole);
    if !(r == placed && more.named == h.named) {
        let name = choose|name: Text| #[trigger]
            crate::session::refers(r, name) && more.named == h.named.push((name, placed));
        lemma_gives_named(placed, r, name, h, cols, series, whole);
    }
    lemma_tidy_given(r, more, cols, series, whole);
    super::sorted_proof::lemma_gives_weaker(r, more, cols, series, whole, may);
}

/// One command more.
#[verifier::spinoff_prover]
proof fn lemma_leads_on(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    more: Seq<Been<'_>>,
    n: nat,
    before: Lower<'_>,
    pipe: Pipe,
    input: Json,
    way: Way,
    after: Lower<'_>,
    next: Pipe,
    now: Lower<'_>,
    made: Json,
    placed: Json,
    r: Json,
)
    requires
        start.from <= n < steps.len(),
        leads_by(first, start, steps, been, n, before, pipe, input),
        more == been.push(Been { l: before, turns: pipe.turns(), input, way, by: arbitrary() }),
        is_sayable(before, steps[n as int].does) && is_steady(before, pipe.turns()) ==> moves(
            before,
            pipe,
            input,
            steps[n as int],
            steps.skip((n + 1) as int),
            way,
            after,
            next,
            made,
        ),
        dressed(placed, made),
        now.env == after.env,
        now.aggs == after.aggs,
        now.carried == after.carried,
        now.text == after.text,
        now.last_cut == after.last_cut,
        now.names == after.names,
        r == placed && now.s.named() == after.s.named() || exists|name: Text| #[trigger]
            crate::session::refers(r, name) && now.s.named() == after.s.named().push(
                (name, placed),
            ),
    ensures
        leads_by(first, start, steps, more, (n + 1) as nat, now, next, r),
{
    let from = start.from;
    assert(been.is_prefix_of(more)) by {
        assert(more.subrange(0, been.len() as int) =~= been);
    }
    assert(more[n as int] == Been { l: before, turns: pipe.turns(), input, way, by: arbitrary() });
    assert(start_flags(start, more) == start_flags(start, been)) by {
        if from > 0 {
            assert(more[0] == been[0]);
        }
    }
    assert forall|i: nat| from <= i < n + 1 implies #[trigger] has_been(
        first,
        start,
        steps,
        more,
        i,
    ) by {
        if i < n {
            assert(has_been(first, start, steps, been, i));
            assert(more[i as int] == been[i as int]);
        }
        let (l, turns, had) = (more[i as int].l, more[i as int].turns, more[i as int].input);
        lemma_stands_same(first, start, steps, been, more, i, l, turns, had);
        assert forall|t: Told| #[trigger]
            all_ready(t, from, steps, more, i) && is_for(t, first, start) && is_sayable(
                l,
                steps[i as int].does,
            ) implies is_way(first, start, steps, more[i as int], i) by {
            lemma_led_same(begins(t, start, more), from, t, steps, been, more, i);
            assert(all_ready(t, from, steps, been, i));
        }
    }
    assert forall|i: nat| from <= i < n + 1 implies #[trigger] has_grown(
        first,
        start,
        steps,
        more,
        i,
        now,
    ) by {
        let until = if i + 1 < more.len() {
            more[(i + 1) as int].l
        } else {
            now
        };
        assert forall|t: Told| #[trigger]
            all_ready(t, from, steps, more, i) && is_for(t, first, start) && is_sayable(
                more[i as int].l,
                steps[i as int].does,
            ) implies extends(more[i as int].l, until) && holds_in(
            until.s.named(),
            steps[i as int].does,
        ) by {
            lemma_led_same(begins(t, start, more), from, t, steps, been, more, i);
            assert(all_ready(t, from, steps, been, i));
            if i < n {
                assert(has_grown(first, start, steps, been, i, before));
                assert(more[i as int] == been[i as int]);
            } else {
                assert(extends(before, after));
                assert(extends(after, now)) by {
                    assert(after.s.named().is_prefix_of(now.s.named())) by {
                        assert(now.s.named().subrange(0, after.s.named().len() as int)
                            =~= after.s.named());
                    }
                }
                lemma_extends_trans(before, after, now);
                lemma_holds_in_more(after.s.named(), now.s.named(), steps[i as int].does);
            }
        }
    }
    assert forall|t: Told| #[trigger]
        all_ready(t, from, steps, more, (n + 1) as nat) && is_for(t, first, start) implies {
        let h = How { t, named: now.s.named() };
        let serial = is_serial(start.series, from, steps, (n + 1) as int);
        &&& now.text@ == first.text@
        &&& extends(first, now)
        &&& is_steady(now, next.turns())
        &&& now.env.series == serial
        &&& pinned(t, start, steps, more, (n + 1) as nat, cols_of(now.env))
        &&& gives(
            r,
            h,
            cols_of(now.env),
            serial,
            turned(
                next.turns(),
                led_by(begins(t, start, more), from, t, steps, more, (n + 1) as nat),
            ),
        )
        &&& tidy(r, h, cols_of(now.env))
        &&& now.last_cut == first.last_cut
        &&& next.most == most_by(start.most, from, steps, (n + 1) as nat)
        &&& is_sortless(from, steps, (n + 1) as int) ==> next.turns().len() == 0
    } by {
        if is_sortless(from, steps, (n + 1) as int) {
            assert(is_sortless(from, steps, n as int)) by {
                assert forall|k: int| from <= k < n implies !((
                #[trigger] steps[k]).does is Sort) by {}
            }
            assert(!(steps[n as int].does is Sort));
        }
        let h = How { t, named: before.s.named() };
        let mid = How { t, named: after.s.named() };
        let may = led_by(begins(t, start, more), from, t, steps, been, n);
        let step = steps[n as int];
        let serial = is_serial(start.series, from, steps, (n + 1) as int);
        lemma_led_same(begins(t, start, more), from, t, steps, been, more, n);
        assert(all_ready(t, from, steps, more, n));
        assert(all_ready(t, from, steps, been, n));
        assert(more[n as int] == Been { l: before, turns: pipe.turns(), input, way, by: arbitrary() });
        assert(one_ready(t, steps, more[n as int], n as int));
        let had = is_serial(start.series, from, steps, n as int);
        assert(serial == (had && !(step.does is Stats)));
        assert(gives(input, h, cols_of(before.env), had, turned(pipe.turns(), may)));
        lemma_as_known(input, h, before, had, pipe.turns(), may);
        let led_to = led(as_known(may, before), t, step, way);
        assert(led_to == led_by(begins(t, start, more), from, t, steps, more, (n + 1) as nat));
        let whole = turned(next.turns(), led_to);
        assert(gives(made, mid, cols_of(after.env), serial, whole));
        lemma_eased(
            made,
            placed,
            r,
            mid,
            How { t, named: now.s.named() },
            cols_of(after.env),
            serial,
            whole,
        );
    }
}

/// What comes of a `STATS`, in any order.
proof fn lemma_stirred(
    j: Json,
    h: How,
    more: How,
    cols: super::meaning::Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    next: Turns,
)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        gives(j, h, cols, series, may),
    ensures
        gives(j, more, cols, series, turned(next, then(may, stirred()))),
{
    let whole = turned(next, then(may, stirred()));
    assert forall|f: Flow| f.cols == cols && f.series == series && may(f) implies #[trigger] whole(
        f,
    ) by {
        assert forall|found: Seq<int>| #[trigger] allowed(next, f.rows, found) implies then(
            may,
            stirred(),
        )(Flow { rows: in_turn(f.rows, found), ..f }) by {
            assert(is_order(found, f.rows.len()));
            assert(stirred()(f, Flow { rows: in_turn(f.rows, found), ..f }));
        }
    }
    super::sorted_proof::lemma_gives_weaker(j, h, cols, series, may, whole);
    lemma_gives_more(j, h, more, cols, series, whole);
}

/// What a plan gives is one of its own tables.
proof fn lemma_gives_tables(
    j: Json,
    h: How,
    cols: super::meaning::Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    both: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, may),
        forall|f: Flow| may(f) && #[trigger] tables_of(j, h, cols)(f) ==> both(f),
    ensures
        gives(j, h, cols, series, both),
{
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        both,
    ) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        let f = Flow { cols, rows: table(w, p, at)->Ok_0, series };
        assert(tables_of(j, h, cols)(f));
        assert(both(f));
    }
}

/// What the proof of a `STATS` asks of some tables, it asks of fewer.
proof fn lemma_over_fewer(
    j: Json,
    h: How,
    cols: super::meaning::Columns,
    of: Stats,
    may: spec_fn(Flow) -> bool,
    less: spec_fn(Flow) -> bool,
)
    requires
        covers_over(j, h, cols, of, may),
        forall|f: Flow| #[trigger] less(f) ==> may(f),
    ensures
        covers_over(j, h, cols, of, less),
{
    assert forall|wide: Stats, inner: Stats, after: Seq<Field>, places: Seq<int>|
        #![trigger widened(h.t.text, of, wide), split_so(h.t.text, wide, inner, after, places)]
        widened(h.t.text, of, wide) && split_so(h.t.text, wide, inner, after, places)
            && apart_values(inner.gives@) implies covers_split(j, h, cols, inner, after, less) by {
        assert(covers_split(j, h, cols, inner, after, may));
        let step = stats_step(h.t, inner);
        assert forall|mid: Flow| #[trigger] then(less, step)(mid) implies then(may, step)(mid) by {
            let before = choose|before: Flow| #[trigger] less(before) && step(before, mid);
            assert(may(before));
        }
    }
}

/// What [`Lower::stats`] says of a `STATS`, as the order of the rows before it stands.
#[verifier::spinoff_prover]
proof fn lemma_stats_led(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    way: Way,
    r: Plan,
    step: Step,
    next: Turns,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        step.does == Does::Stats(of),
        !of.is_inline,
        stats_named::stats_lowered(before, after, input, of, way.kept, Some(r)),
        stats_named::all_named(before.text@, of),
        stats_named::is_open_to(before, h),
        gives(input, h, cols_of(before.env), series, turned(way.turns, may)),
        is_ready(before, step, input, h, way),
    ensures
        !after.env.series,
        cols_go(h.t, step, way, cols_of(before.env), cols_of(after.env)),
        gives(
            r.formal(),
            How { t: h.t, named: after.s.named() },
            cols_of(after.env),
            false,
            turned(next, led(may, h.t, step, way)),
        ),
        tidy(r.formal(), How { t: h.t, named: after.s.named() }, cols_of(after.env)),
{
    hide(over_ready);
    hide(covers_over);
    hide(over_step);
    hide(stats_step);
    hide(stats_ready);
    hide(quiet_keys);
    hide(stirred);
    hide(computes);
    let cols = cols_of(before.env);
    let more = How { t: h.t, named: after.s.named() };
    let had = turned(way.turns, may);
    assert(more.named.is_prefix_of(more.named)) by {
        assert(more.named.subrange(0, more.named.len() as int) =~= more.named);
    }
    if computes(way.kept) {
        let all = tables_of(input, h, cols);
        let both = |f: Flow| had(f) && all(f);
        lemma_gives_tables(input, h, cols, series, had, both);
        lemma_over_fewer(input, h, cols, way.kept, all, both);
        let (some, whole) = (
            then(both, over_step(h.t, way.kept)),
            then(had, over_step(h.t, way.kept)),
        );
        assert(stats_named::stats_given(after, h, some, Some(r)));
        assert forall|f: Flow| #[trigger] some(f) implies whole(f) by {
            let from = choose|from: Flow| #[trigger]
                both(from) && over_step(h.t, way.kept)(from, f);
            assert(had(from));
        }
        super::sorted_proof::lemma_gives_weaker(
            r.formal(),
            more,
            cols_of(after.env),
            false,
            some,
            whole,
        );
        lemma_stirred(r.formal(), more, more, cols_of(after.env), false, whole, next);
    } else {
        let whole = then(had, stats_step(h.t, way.kept));
        assert(stats_named::stats_given(after, h, whole, Some(r)));
        lemma_stirred(r.formal(), more, more, cols_of(after.env), false, whole, next);
    }
}

/// What [`Lower::inline_stats`] says of an `INLINE STATS`, as the order of the rows before it
/// stands.
proof fn lemma_inline_led(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    way: Way,
    r: Plan,
    step: Step,
    h: How,
    may: spec_fn(Flow) -> bool,
)
    requires
        step.does == Does::Stats(of),
        of.is_inline,
        is_sayable(before, step.does),
        is_steady(before, way.turns),
        inline_lowered(before, after, input, of, way.kept, way.one, Some(r)),
        gives(input, h, cols_of(before.env), false, turned(way.turns, may)),
        tidy(input, h, cols_of(before.env)),
        is_ready(before, step, input, h, way),
    ensures
        !after.env.series,
        cols_go(h.t, step, way, cols_of(before.env), cols_of(after.env)),
        gives(
            r.formal(),
            How { t: h.t, named: after.s.named() },
            cols_of(after.env),
            false,
            turned(way.turns, led(may, h.t, step, way)),
        ),
        tidy(r.formal(), How { t: h.t, named: after.s.named() }, cols_of(after.env)),
{
    hide(window_ready);
    hide(inline_cols);
    assert(window_said(before, after, input, way.kept, r.formal()));
}

/// What is said of an `INLINE STATS` asks nothing of the last cut.
proof fn lemma_same_end(
    before: Lower<'_>,
    mid: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    kept: Stats,
    one: bool,
    r: Option<Plan>,
)
    requires
        inline_lowered(before, mid, input, of, kept, one, r),
        after.env == mid.env,
        after.s == mid.s,
    ensures
        inline_lowered(before, after, input, of, kept, one, r),
{
    hide(window_ready);
    hide(inline_cols);
}

/// A column that is said to hold no list is one of which that is known.
proof fn lemma_known_single(cols: super::meaning::Columns, by: Seq<Field>)
    ensures
        known_single(cols, by) ==> single_keys(cols, by),
{
}

/// What a plan gives, it gives where the session has more plans.
pub(super) proof fn lemma_more(
    j: Json,
    h: How,
    more: How,
    cols: super::meaning::Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        gives(j, h, cols, series, may),
        tidy(j, h, cols),
    ensures
        gives(j, more, cols, series, may),
        tidy(j, more, cols),
{
    lemma_gives_more(j, h, more, cols, series, may);
    lemma_tidy_more(j, h, more, cols);
}

/// A command that asks nothing of the rows but that they are tidy.
proof fn lemma_leads_kept(
    before: Lower<'_>,
    after: Lower<'_>,
    turns: Turns,
    input: Json,
    step: Step,
    way: Way,
    r: Json,
)
    requires
        !(step.does is Stats),
        is_sayable(before, step.does) && carries(texts_in(before.carried@), turns) ==> extends(
            before,
            after,
        ) && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols_of(before.env), series, turned(turns, may))]
            gives(input, h, cols_of(before.env), series, turned(turns, may)) && tidy(
                input,
                h,
                cols_of(before.env),
            ) ==> gives(r, h, cols_of(after.env), series, turned(turns, led(may, h.t, step, way)))
                && tidy(r, h, cols_of(after.env)),
        is_sayable(before, step.does) && carries(texts_in(before.carried@), turns) ==> forall|
            t: Told,
        | #[trigger]
            cols_go(t, step, way, cols_of(before.env), cols_of(after.env)),
    ensures
        is_sayable(before, step.does) && carries(texts_in(before.carried@), turns) ==> leads(
            before,
            turns,
            input,
            step,
            way,
            after,
            turns,
            r,
        ),
{
    if is_sayable(before, step.does) && carries(texts_in(before.carried@), turns) {
        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
            #![trigger gives(input, h, cols_of(before.env), series, turned(turns, may))]
            h.t.text == before.text@ && h.named == before.s.named() && gives(
                input,
                h,
                cols_of(before.env),
                series,
                turned(turns, may),
            ) && tidy(input, h, cols_of(before.env)) && is_ready(
                before,
                step,
                input,
                h,
                way,
            ) implies {
            let more = How { t: h.t, named: after.s.named() };
            &&& cols_go(h.t, step, way, cols_of(before.env), cols_of(after.env))
            &&& gives(r, more, cols_of(after.env), series, turned(turns, led(may, h.t, step, way)))
            &&& tidy(r, more, cols_of(after.env))
        } by {
            let more = How { t: h.t, named: after.s.named() };
            lemma_more(
                r,
                h,
                more,
                cols_of(after.env),
                series,
                turned(turns, led(may, h.t, step, way)),
            );
        }
    }
}

/// The source of a query.
proof fn lemma_leads_first(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    after: Lower<'_>,
    pipe: Pipe,
    now: Lower<'_>,
    made: Json,
    placed: Json,
    r: Json,
)
    requires
        of.steps@[0].does is From || of.steps@[0].does is Row,
        first.carried@.len() == 0,
        been.len() == 1,
        after.text@ == first.text@,
        extends(first, after),
        after.aggs is None,
        after.last_cut == first.last_cut,
        pipe.most == first_most(most, of),
        forall|t: Told| #[trigger]
            is_for(t, first, source_start(first, most, of, by_of(been))) ==> {
                let h = How { t, named: after.s.named() };
                &&& pipe.turns().len() == 0
                &&& after.carried == first.carried
                &&& after.env.series == source_series(of)
                &&& gives(
                    made,
                    h,
                    cols_of(after.env),
                    source_series(of),
                    turned(Seq::empty(), begins(t, source_start(first, most, of, by_of(been)), been)),
                )
                &&& tidy(made, h, cols_of(after.env))
                &&& pinned(t, source_start(first, most, of, by_of(been)), of.steps@, been, 1, cols_of(after.env))
            },
        dressed(placed, made),
        now.env == after.env,
        now.aggs == after.aggs,
        now.carried == after.carried,
        now.text == after.text,
        now.last_cut == after.last_cut,
        now.names == after.names,
        r == placed && now.s.named() == after.s.named() || exists|name: Text| #[trigger]
            crate::session::refers(r, name) && now.s.named() == after.s.named().push(
                (name, placed),
            ),
    ensures
        leads_by(first, source_start(first, most, of, by_of(been)), of.steps@, been, 1, now, pipe, r),
{
    let steps = of.steps@;
    let start = source_start(first, most, of, by_of(been));
    let series = source_series(of);
    assert(is_serial(start.series, 1, steps, 1) == series);
    assert(texts_in(first.carried@) =~= Seq::empty());
    assert forall|t: Told| #[trigger]
        all_ready(t, 1, steps, been, 1) && is_for(t, first, start) implies {
        let h = How { t, named: now.s.named() };
        &&& now.text@ == first.text@
        &&& extends(first, now)
        &&& is_steady(now, pipe.turns())
        &&& now.env.series == series
        &&& pinned(t, start, steps, been, 1, cols_of(now.env))
        &&& gives(
            r,
            h,
            cols_of(now.env),
            series,
            turned(pipe.turns(), led_by(begins(t, start, been), 1, t, steps, been, 1)),
        )
        &&& tidy(r, h, cols_of(now.env))
    } by {
        assert(pipe.turns() =~= Seq::empty());
        lemma_eased(
            made,
            placed,
            r,
            How { t, named: after.s.named() },
            How { t, named: now.s.named() },
            cols_of(after.env),
            series,
            turned(Seq::empty(), begins(t, start, been)),
        );
    }
}

/// The plan of a `FROM` with subqueries gives what the walk behind it starts from.
proof fn lemma_joined_given(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    had: Pipe,
    after: Lower<'_>,
    pipe: Pipe,
    made: Json,
)
    requires
        is_joined(of),
        been.len() == 1,
        had.turns().len() == 0,
        by_of(been).after == after,
        came_several(first, had, source_of(of), by_of(been).runs, after, pipe, made),
    ensures
        forall|t: Told| #[trigger]
            is_for(t, first, source_start(first, most, of, by_of(been))) ==> {
                let h = How { t, named: after.s.named() };
                &&& pipe.turns().len() == 0
                &&& after.carried == first.carried
                &&& after.env.series == source_series(of)
                &&& gives(
                    made,
                    h,
                    cols_of(after.env),
                    source_series(of),
                    turned(Seq::empty(), begins(t, source_start(first, most, of, by_of(been)), been)),
                )
                &&& tidy(made, h, cols_of(after.env))
                &&& pinned(
                    t,
                    source_start(first, most, of, by_of(been)),
                    of.steps@,
                    been,
                    1,
                    cols_of(after.env),
                )
            },
{
    let (source, runs) = (source_of(of), by_of(been).runs);
    let start = source_start(first, most, of, by_of(been));
    let cols = cols_of(after.env);
    assert forall|t: Told| #[trigger] is_for(t, first, start) implies {
        let h = How { t, named: after.s.named() };
        &&& pipe.turns().len() == 0
        &&& after.carried == first.carried
        &&& after.env.series == source_series(of)
        &&& gives(made, h, cols, source_series(of), turned(Seq::empty(), begins(t, start, been)))
        &&& tidy(made, h, cols)
        &&& pinned(t, start, of.steps@, been, 1, cols)
    } by {
        let h = How { t, named: after.s.named() };
        let parts = parts_of(t, first.env.ecs, source, runs);
        assert(all_runs_ready(t, first.env.ecs, source, runs) && of_one_shape(cols_in(parts)));
        assert forall|i: int| 0 <= i < runs.len() implies (#[trigger] runs[i]).pipe.turns().len()
            == 0 by {
            assert(run_ready(t, runs[i], source.subqueries@[i]));
        }
        assert(cols_in(parts).len() == parts.len());
        assert(alike(parts[0].cols, cols));
        lemma_gives_joined(made, h, parts, cols, source.is_series);
        super::sorted_proof::lemma_gives_weaker(
            made,
            h,
            cols,
            source.is_series,
            turned(Seq::empty(), joined_may(parts, cols, source.is_series)),
            turned(Seq::empty(), begins(t, start, been)),
        );
    }
}

/// Whether a plan gives what a walk starts from, where the run is `t` and the commands before it
/// said `flags`.
pub(super) open spec fn given_at(
    first: Lower<'_>,
    input: Json,
    start: Start,
    t: Told,
    flags: Seq<bool>,
) -> bool {
    let h = How { t, named: first.s.named() };
    &&& first.aggs is None
    &&& first.env.series == start.series
    &&& (start.cols)(t, flags, cols_of(first.env))
    &&& gives(
        input,
        h,
        cols_of(first.env),
        start.series,
        turned(Seq::empty(), (start.may)(t, flags)),
    )
    &&& tidy(input, h, cols_of(first.env))
}

// A walk from a table that is given ----------------------------------------------------------
/// Whether `start` says of a walk that starts from a plan, at a lowering `first`, no more than
/// there is: the plan gives the start's tables with the lowering's columns, which are tidy,
/// wherever the start's premise holds, and no `SORT` is before. The start says the same for
/// whatever flags: no command of the walk is before it.
pub(super) open spec fn is_given(first: Lower<'_>, pipe: Pipe, input: Json, start: Start) -> bool {
    &&& pipe.most == start.most
    &&& forall|t: Told| #[trigger]
        is_for(t, first, start) ==> first.carried@.len() == 0 && pipe.turns().len() == 0
    &&& forall|t: Told, flags: Seq<bool>|
        is_for(t, first, start) ==> #[trigger] given_at(first, input, start, t, flags)
}

/// A walk from a given table, before its first command. What `been` says of the commands
/// before it is padding.
pub(super) proof fn lemma_leads_given<'q>(
    first: Lower<'q>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'q>>,
    pipe: Pipe,
    input: Json,
)
    requires
        is_given(first, pipe, input, start),
        been.len() == start.from,
    ensures
        leads_by(first, start, steps, been, start.from, first, pipe, input),
{
    broadcast use {lemma_extends_refl, lemma_extends_trans};

    let from = start.from;
    assert forall|t: Told| #[trigger]
        all_ready(t, from, steps, been, from) && is_for(t, first, start) implies {
        let h = How { t, named: first.s.named() };
        &&& first.text@ == first.text@
        &&& extends(first, first)
        &&& is_steady(first, pipe.turns())
        &&& first.env.series == is_serial(start.series, from, steps, from as int)
        &&& pinned(t, start, steps, been, from, cols_of(first.env))
        &&& gives(
            input,
            h,
            cols_of(first.env),
            is_serial(start.series, from, steps, from as int),
            turned(pipe.turns(), led_by(begins(t, start, been), from, t, steps, been, from)),
        )
        &&& tidy(input, h, cols_of(first.env))
    } by {
        let flags = start_flags(start, been);
        assert(is_for(t, first, start));
        assert(pipe.turns() =~= Seq::empty());
        assert(texts_in(first.carried@) =~= Seq::empty());
        assert(given_at(first, input, start, t, flags));
    }
}

/// A command and what is written after it only put plans behind those before them.
proof fn lemma_goes_on(first: Lower<'_>, before: Lower<'_>, mid: Lower<'_>, now: Lower<'_>)
    requires
        extends(first, before),
        extends(before, mid),
        mid.names == now.names,
        mid.s.named().is_prefix_of(now.s.named()),
    ensures
        extends(first, now),
{
    lemma_extends_trans(first, before, mid);
    assert(extends(mid, now));
    lemma_extends_trans(first, mid, now);
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// Commands one after another. The first is the source, where no plan is
    /// given.
    ///
    /// A query of the commands that are proved, from a `FROM` of indices or a `ROW`, gives what
    /// [`stages`](super::stages) says of each of them, one after the other. So do commands that
    /// start from a plan which is given, as a branch of a `FORK` does ([`is_given`]).
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            extends(*old(self), *final(self)),
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).aggs is None && final(self).last_cut == old(self).last_cut,
            old(self).aggs is None ==> all_looked(
                old(self).text@, old(self).names@, old(self).last_cut, final(self).s.named(), of.steps@,
                if input is None { 1int } else { 0 }, of.steps@.len() as int,
            ),
            input is None && starts(*old(self), *old(pipe), *of) ==> forall|k: int| #[trigger]
                one_fork(of.steps@, k) ==> exists|parts: Parts<'_>, been: Seq<Been<'_>>| #[trigger] leads_forked(
                    *old(self), old(pipe).most, *of, k as nat, parts, been, of.steps@.len(), *final(self), *final(pipe), r.formal(),
                ),
            input is None && starts(*old(self), *old(pipe), *of) ==> exists|been: Seq<Been<'_>>|
                #[trigger] leads_by(
                    *old(self), source_start(*old(self), old(pipe).most, *of, by_of(been)), of.steps@, been, of.steps@.len(), *final(self), *final(pipe), r.formal(),
                ),
            input is Some ==> forall|start: Start| #[trigger]
                is_given(*old(self), *old(pipe), input->0.formal(), start) && start.from == 0 ==> exists|been: Seq<Been<'_>>|
                    #[trigger] leads_by(
                        *old(self), start, of.steps@, been, of.steps@.len(), *final(self), *final(pipe), r.formal(),
                    ),
    )]
    pub(super) fn pipeline(&mut self, of: &Pipeline, input: Option<Plan>, pipe: &mut Pipe) -> Plan {
        let mut plan = input;
        let mut n = 0;
        proof_decl! {
            let ghost first = *self;
            let ghost begun = *pipe;
            let ghost mut been: Seq<Been<'_>> = Seq::empty();
            let ghost is_mine = input is None && starts(*self, *pipe, *of);
            let ghost given = input;
            let ghost from = if input is None { 1int } else { 0 };
            let ghost mut walked: Seq<Been<'_>> = Seq::empty();
            let ghost mut parts: Parts<'_> = arbitrary();
            let ghost mut behind: Seq<Been<'_>> = Seq::empty();
        }
        proof! {
            lemma_extends_refl(*self);
            if let Some(p) = given {
                assert forall|start: Start| #[trigger] is_given(first, begun, p.formal(), start) && start.from == 0
                    implies leads_by(first, start, of.steps@, walked, 0, first, begun, p.formal()) by {
                    lemma_leads_given(first, start, of.steps@, walked, begun, p.formal());
                }
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of.steps@.len(),
                extends(first, *self),
                self.text@ == first.text@,
                first.aggs is None ==> self.aggs is None && self.last_cut == first.last_cut,
                first.aggs is None ==> all_looked(first.text@, first.names@, first.last_cut, self.s.named(), of.steps@, from, n as int),
                from == (if input is None { 1int } else { 0 }),
                is_mine == (input is None && starts(first, begun, *of)),
                n == 0 ==> *self == first && *pipe == begun && plan == input && walked =~= Seq::empty(),
                given == input,
                n > 0 ==> plan is Some,
                given is Some ==> plan is Some && walked.len() == n && (plan matches Some(q) && forall|start: Start| #[trigger]
                    is_given(first, begun, given->0.formal(), start) && start.from == 0 ==> leads_by(
                        first, start, of.steps@, walked, n as nat, *self, *pipe, q.formal(),
                    )),
                is_mine && n > 0 ==> (plan matches Some(p) && leads_by(
                    first, source_start(first, begun.most, *of, by_of(been)), of.steps@, been, n as nat, *self, *pipe, p.formal(),
                )),
                is_mine ==> forall|k: int| #[trigger] one_fork(of.steps@, k) && k < n ==> (plan matches Some(p)
                    && leads_forked(first, begun.most, *of, k as nat, parts, behind, n as nat, *self, *pipe, p.formal())),
        ))]
        while n < of.steps.len() {
            let step = &of.steps[n];
            proof_decl! {
                let ghost before = *self;
                let ghost had = *pipe;
                let ghost so_far = plan->0.formal();
            }
            let rest = slice_subrange(of.steps.as_slice(), n + 1, of.steps.len());
            proof! { assert(rest@ =~= of.steps@.skip((n + 1) as int)); }
            let made = match plan {
                None => self.source(step, rest, pipe),
                Some(plan) => self.command(plan, step, rest, pipe),
            };
            proof_decl! {
                let ghost mid = *self;
                let ghost bare = made.formal();
            }
            let place = self.s.place(step.at);
            let made = made.at(place, self.s.via());
            proof_decl! { let ghost placed = made.formal(); }
            let eased = self.s.eased(made);
            proof! {
                let (had, now) = (mid.s.named(), self.s.named());
                assert(now.subrange(0, had.len() as int) =~= had);
                lemma_goes_on(first, before, mid, *self);
                if first.aggs is None {
                    lemma_all_looked_more(
                        first.text@, first.names@, first.last_cut, before.s.named(), now, of.steps@, from, n as int,
                    );
                    assert(all_looked(first.text@, first.names@, first.last_cut, now, of.steps@, from, n + 1)) by {
                        if let Does::Where(c) = step.does {
                            if n >= from {
                                assert(looks(before.text@, before.names@, before.last_cut, had, c));
                                lemma_looks_more(first.text@, first.names@, first.last_cut, had, now, c);
                            }
                        }
                    }
                }
            }
            proof! {
                if is_mine && n == 0 {
                    assert forall|k: int| #[trigger] one_fork(of.steps@, k) implies !(k < 1) by {
                        assert(!(of.steps@[0].does is Fork));
                    }
                    let flags = if step.does is Row {
                        choose|flags: Seq<bool>| #[trigger]
                            made_of_row(first, mid, row_fields(step.does), flags, bare)
                    } else {
                        Seq::empty()
                    };
                    let way = Way { flags, left: false, kept: arbitrary(), turns: had.turns(), look: arbitrary(), listed: false, one: false };
                    let by = if is_joined(*of) {
                        let runs = choose|runs: Seq<Run<'_>>| #[trigger] came_several(first, begun, source_of(*of), runs, mid, *pipe, bare);
                        Joined { runs, after: mid }
                    } else {
                        arbitrary()
                    };
                    been = seq![Been { l: before, turns: had.turns(), input: so_far, way, by }];
                    if step.does is Row {
                        let fields = row_fields(step.does);
                        assert forall|t: Told| #[trigger] is_for(t, first, source_start(first, begun.most, *of, by_of(been))) implies {
                            let h = How { t, named: mid.s.named() };
                            &&& gives(bare, h, cols_of(mid.env), false, turned(Seq::empty(), begins(t, source_start(first, begun.most, *of, by_of(been)), been)))
                            &&& tidy(bare, h, cols_of(mid.env))
                            &&& pinned(t, source_start(first, begun.most, *of, by_of(been)), of.steps@, been, 1, cols_of(mid.env))
                        } by {
                            let start = How { t, named: first.s.named() };
                            assert(eval_given(start, first, fields));
                        }
                    } else if is_joined(*of) {
                        lemma_joined_given(first, begun.most, *of, been, begun, mid, *pipe, bare);
                    } else {
                        assert forall|t: Told| #[trigger] is_for(t, first, source_start(first, begun.most, *of, by_of(been))) implies {
                            let h = How { t, named: mid.s.named() };
                            let source = source_of(*of);
                            &&& gives(bare, h, cols_of(mid.env), source.is_series, turned(Seq::empty(), from_may(t, source)))
                            &&& tidy(bare, h, cols_of(mid.env))
                            &&& pinned(t, source_start(first, begun.most, *of, by_of(been)), of.steps@, been, 1, cols_of(mid.env))
                        } by {
                            assert(reads_well(How { t, named: mid.s.named() }.t, source_of(*of), first.env.ecs));
                        }
                    }
                    broadcast use {lemma_extends_refl, lemma_extends_trans};
                    assert(extends(first, mid));
                    lemma_leads_first(
                        first, begun.most, *of, been, mid, *pipe, *self, bare, placed, eased.formal(),
                    );
                } else if given is Some {
                    let way = choose|way: Way| #[trigger] moves(
                        before, had, so_far, *step, of.steps@.skip((n + 1) as int), way, mid, *pipe, bare,
                    );
                    let more = walked.push(Been { l: before, turns: had.turns(), input: so_far, way, by: arbitrary() });
                    assert forall|start: Start| #[trigger] is_given(first, begun, given->0.formal(), start) && start.from == 0
                        implies leads_by(first, start, of.steps@, more, (n + 1) as nat, *self, *pipe, eased.formal()) by {
                        lemma_leads_on(
                            first, start, of.steps@, walked, more, n as nat, before, had, so_far, way, mid, *pipe, *self,
                            bare, placed, eased.formal(),
                        );
                    }
                    walked = more;
                } else if is_mine {
                    let way = choose|way: Way| #[trigger] moves(
                        before, had, so_far, *step, of.steps@.skip((n + 1) as int), way, mid, *pipe, bare,
                    );
                    let one = Been { l: before, turns: had.turns(), input: so_far, way, by: arbitrary() };
                    let more = been.push(one);
                    if one_fork(of.steps@, n as int) {
                        let branches = fork_branches(step.does);
                        let (name, runs) = choose|name: Text, runs: Seq<Branch<'_>>| #[trigger] is_forked(
                            Before { first: before, name, input: so_far, turns: had.turns() }, branches, runs, mid, bare,
                        ) && is_unordered(
                            Before { first: before, name, input: so_far, turns: had.turns() }, branches, runs, mid, *pipe,
                        );
                        parts = Parts {
                            been, mid: before, pipe: had, input: so_far, name, runs, after: *self, made: eased.formal(),
                        };
                        lemma_forked_eased(
                            forked_from(parts), branches, runs, mid, bare, *self, placed, eased.formal(),
                        );
                        lemma_fork_given(first, begun.most, *of, n as nat, parts, *pipe);
                        behind = more;
                        lemma_leads_given(
                            *self, fork_start(first, begun.most, *of, n as nat, parts), of.steps@, behind, *pipe,
                            eased.formal(),
                        );
                        assert forall|k: int| #[trigger] one_fork(of.steps@, k) && k < n + 1
                            implies leads_forked(first, begun.most, *of, k as nat, parts, behind, (n + 1) as nat, *self, *pipe, eased.formal()) by {
                            assert(of.steps@[n as int].does is Fork);
                        }
                    } else if exists|k: int| #[trigger] one_fork(of.steps@, k) && k < n {
                        let k = choose|k: int| #[trigger] one_fork(of.steps@, k) && k < n;
                        let start = fork_start(first, begun.most, *of, k as nat, parts);
                        let on = behind.push(one);
                        lemma_leads_on(
                            parts.after, start, of.steps@, behind, on, n as nat, before, had, so_far, way, mid, *pipe, *self,
                            bare, placed, eased.formal(),
                        );
                        behind = on;
                        assert forall|j: int| #[trigger] one_fork(of.steps@, j) && j < n + 1
                            implies leads_forked(first, begun.most, *of, j as nat, parts, behind, (n + 1) as nat, *self, *pipe, eased.formal()) by {
                            assert(of.steps@[k].does is Fork);
                            assert(j == k);
                        }
                    } else {
                        assert forall|j: int| #[trigger] one_fork(of.steps@, j) implies !(j < n + 1) by {
                            if j < n {
                                assert(one_fork(of.steps@, j) && j < n);
                            }
                        }
                    }
                    assert(by_of(more) == by_of(been));
                    lemma_leads_on(
                        first, source_start(first, begun.most, *of, by_of(been)), of.steps@, been, more, n as nat, before, had, so_far, way, mid, *pipe, *self,
                        bare, placed, eased.formal(),
                    );
                    been = more;
                }
            }
            plan = Some(eased);
            n += 1;
        }
        match plan {
            Some(plan) => plan,
            None => Plan::values(Vec::new(), Vec::new()),
        }
    }

    /// One command: the plan of the rows that its input gives, as it changes them.
    ///
    /// Each of these is proved where it is lowered; here their contracts are one.
    #[verus_spec(r =>
        ensures
            extends(*old(self), *final(self)),
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).aggs is None && final(self).last_cut == old(self).last_cut,
            looks_in(
                old(self).text@, old(self).names@, old(self).last_cut, final(self).s.named(), step.does,
            ),
            is_sayable(*old(self), step.does) && is_steady(*old(self), old(pipe).turns()) ==> exists|way: Way| #[trigger] moves(
                    *old(self), *old(pipe), plan.formal(), *step, rest@, way, *final(self), *final(pipe),
                    r.formal(),
                ),
            step.does is Fork && fork_branches(step.does).len() > 0 ==> {
                &&& final(pipe).most is None
                &&& exists|name: Text, runs: Seq<Branch<'_>>| #[trigger] is_forked(
                    Before { first: *old(self), name, input: plan.formal(), turns: old(pipe).turns() },
                    fork_branches(step.does), runs, *final(self), r.formal(),
                ) && is_unordered(
                    Before { first: *old(self), name, input: plan.formal(), turns: old(pipe).turns() },
                    fork_branches(step.does), runs, *final(self), *final(pipe),
                )
            },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    fn command(&mut self, plan: Plan, step: &Step, rest: &[Step], pipe: &mut Pipe) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
            let ghost cols = cols_of(self.env);
            let ghost turns = pipe.turns();
            let ghost mut way = Way { flags: Seq::empty(), left: false, kept: arbitrary(), turns, look: arbitrary(), listed: false, one: false };
        }
        proof! {
            broadcast use {lemma_extends_refl, lemma_extends_trans};
            if is_steady(before, pipe.turns()) {
                assert(named_turns(turns)) by {
                    assert forall|k: int| 0 <= k < turns.len()
                        implies super::sorted_proof::sort_column((#[trigger] turns[k]).0) by {
                        assert(texts_in(before.carried@).contains(turns[k].0));
                    }
                }
            }
        }
        let r = match &step.does {
            Does::Where(condition) if self.reads_index(condition, pipe) => {
                self.look(condition);
                self.where_asked(plan, condition)
            }
            Does::Where(condition) => {
                let r = self.where_stage(plan, condition);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, pipe.turns()) {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& cols_go(h.t, *step, way, cols, cols_of(self.env))
                                &&& gives(r.formal(), more, cols, series, turned(turns, led(may, h.t, *step, way)))
                                &&& tidy(r.formal(), more, cols)
                            } by {
                            let more = How { t: h.t, named: self.s.named() };
                            let whole = tidied(turned(turns, may), cols);
                            lemma_gives_tidied(input, h, cols, series, turned(turns, may));
                            assert(gives(input, h, cols, series, whole));
                            assert(found_told(more.t, *condition));
                            lemma_where_turned(r.formal(), more, cols, *condition, series, turns, may);
                        }
                    }
                }
                r
            }
            Does::Eval(fields) => {
                let r = self.eval(plan, step.at, fields, "eval");
                proof! {
                    if is_steady(before, pipe.turns()) {
                        let flags = choose|flags: Seq<bool>| #![trigger flags.len()]
                            flags.len() == fields@.len() && says_flags(before, fields@, flags) && inv_fit(before, fields@, flags, fields@.len()) && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                                #![trigger gives(input, h, cols, series, may), eval_static(h.t, cols, fields@, flags)]
                                eval_given(h, before, fields@) && gives(input, h, cols, series, may)
                                    && eval_static(h.t, cols, fields@, flags)
                                    && covers_eval(input, h, cols, fields@, flags) ==> cols_of(self.env)
                                    == cols_at(h.t, cols, fields@, flags, fields@.len()) && gives(
                                    r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env),
                                    series, chained(may, h.t, fields@, flags, fields@.len() as nat),
                                );
                        way = Way { flags, left: false, kept: arbitrary(), turns, look: arbitrary(), listed: false, one: false };
                        assert(flags.len() == fields@.len());
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& cols_go(h.t, *step, way, cols, cols_of(self.env))
                                &&& gives(r.formal(), more, cols_of(self.env), series, turned(turns, led(may, h.t, *step, way)))
                                &&& tidy(r.formal(), more, cols_of(self.env))
                            } by {
                            let more = How { t: h.t, named: self.s.named() };
                            let whole = tidied(turned(turns, may), cols);
                            lemma_gives_tidied(input, h, cols, series, turned(turns, may));
                            assert(gives(input, h, cols, series, whole));
                            assert(flags_fit(h.t, cols, fields@, flags));
                            lemma_asks_covers(before, input, h, fields@, flags, series, turned(turns, may));
                            lemma_eval_turned(r.formal(), more, cols, fields@, flags, series, turns, may);
                        }
                    }
                }
                r
            }
            Does::Keep(patterns) => {
                let r = self.keep_columns(plan, step.at, patterns);
                proof! { lemma_leads_kept(before, *self, turns, input, *step, way, r.formal()); }
                r
            }
            Does::Drop(patterns) => {
                let r = self.drop_columns(plan, step.at, patterns);
                proof! { lemma_leads_kept(before, *self, turns, input, *step, way, r.formal()); }
                r
            }
            Does::Rename(clauses) => {
                let r = self.rename(plan, step.at, clauses);
                proof! { lemma_leads_kept(before, *self, turns, input, *step, way, r.formal()); }
                r
            }
            Does::Sort(keys) => {
                proof_decl! { let ghost left = sort_left(rest@, pipe.most, self.last_cut); }
                let r = self.sort(plan, step.at, keys, rest, pipe);
                proof! {
                    way = Way { flags: Seq::empty(), left, kept: arbitrary(), turns, look: arbitrary(), listed: false, one: false };
                    if is_steady(before, old(pipe).turns()) && left {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& cols_go(h.t, *step, way, cols, cols_of(self.env))
                                &&& gives(r.formal(), more, cols, series, turned(pipe.turns(), led(may, h.t, *step, way)))
                                &&& tidy(r.formal(), more, cols)
                            } by {
                            let more = How { t: h.t, named: self.s.named() };
                            lemma_more(r.formal(), h, more, cols, series, turned(pipe.turns(), led(may, h.t, *step, way)));
                        }
                    } else if is_steady(before, old(pipe).turns()) {
                        let flags = choose|flags: Seq<bool>| #![trigger flags.len()]
                            flags.len() == keys@.len() && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                                #![trigger gives(input, h, cols, series, turned(turns, may)), keys_static(h.t, cols, keys@, flags)]
                                h.t.text == before.text@ && h.named == before.s.named()
                                    && gives(input, h, cols, series, turned(turns, may)) && tidy(input, h, cols)
                                    && keys_static(h.t, cols, keys@, flags) && covers_sort(input, h, cols, keys@) ==> {
                                    let more = How { t: h.t, named: self.s.named() };
                                    &&& gives(r.formal(), more, cols, series, turned(pipe.turns(), then(may, sort_step(h.t, keys@))))
                                    &&& tidy(r.formal(), more, cols)
                                };
                        assert(flags.len() == keys@.len());
                        way = Way { flags, left, kept: arbitrary(), turns, look: arbitrary(), listed: false, one: false };
                        assert forall|t: Told| #[trigger] keys_static(t, cols, keys@, none_known(keys@.len()))
                            implies keys_static(t, cols, keys@, flags) by {
                            assert forall|i: int| 0 <= i < keys@.len()
                                implies super::sorting_proof::key_static(t, cols, #[trigger] keys@[i], flags[i]) by {
                                assert(!none_known(keys@.len())[i]);
                            }
                        }
                    }
                }
                r
            }
            Does::Limit(count, keys) => {
                let r = self.limit(plan, count, keys, pipe);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) && keys@.len() == 0 {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& gives(r.formal(), more, cols, series, turned(turns, led(may, h.t, *step, way)))
                                &&& tidy(r.formal(), more, cols)
                            } by {
                            let more = How { t: h.t, named: self.s.named() };
                            lemma_more(r.formal(), h, more, cols, series, turned(turns, led(may, h.t, *step, way)));
                        }
                    }
                }
                r
            }
            Does::Join(of) => {
                pipe.most = None;
                let r = self.lookup(plan, step.at, of, rest);
                proof! {
                    let listed = is_listed_by(rest@);
                    let look = if of.lookup is Some && listed {
                        choose|l: Looked|
                            is_look_of(l, before.text@, *of, names_of(texts_in(before.names@), rest@))
                                && #[trigger] is_looked(before, *self, input, r.formal(), l)
                    } else {
                        arbitrary()
                    };
                    way = Way { flags: Seq::empty(), left: false, kept: arbitrary(), turns, look, listed, one: false };
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& cols_go(h.t, *step, way, cols, cols_of(self.env))
                                &&& gives(r.formal(), more, cols_of(self.env), series, turned(turns, led(may, h.t, *step, way)))
                                &&& tidy(r.formal(), more, cols_of(self.env))
                            } by {
                            assert(is_looked(before, *self, input, r.formal(), look));
                            assert(lookup_wide(r.formal(), h, looked_columns(cols, look), series, may, look));
                        }
                        assert(leads(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                    }
                }
                r
            }
            Does::Expand(of) => {
                let r = self.expand(plan, step.at, of, pipe);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) {
                        assert(leads(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                    }
                }
                r
            }
            Does::Other(of) => {
                let r = self.other(plan, step.at, of, pipe);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) {
                        assert(leads(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                    }
                }
                r
            }
            Does::Grok(of) => {
                let r = self.grok(plan, step.at, of);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) {
                        assert(named_turns(turns));
                        assert(leads(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                    }
                }
                r
            }
            Does::Dedup if !self.env.open => {
                let r = self.dedup(plan, step.at, pipe);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) {
                        assert(leads(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                    }
                }
                r
            }
            Does::Stats(of) if self.counts_index(of, pipe) => {
                self.carried.clear();
                pipe.order.clear();
                if !of.is_inline {
                    pipe.most = Some(1);
                }
                self.stats_asked(step.at, of, plan)
            }
            Does::Stats(of) if !of.is_inline => {
                let r = self.stats_stage(plan, step.at, of, pipe);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) {
                        let kept = choose|kept: Stats| #[trigger]
                            stats_named::stats_lowered(before, *self, input, *of, kept, Some(r));
                        way = Way { flags: Seq::empty(), left: false, kept, turns, look: arbitrary(), listed: false, one: false };
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& !self.env.series
                                &&& cols_go(h.t, *step, way, cols, cols_of(self.env))
                                &&& gives(
                                    r.formal(), more, cols_of(self.env), false,
                                    turned(pipe.turns(), led(may, h.t, *step, way)),
                                )
                                &&& tidy(r.formal(), more, cols_of(self.env))
                            } by {
                            lemma_stats_led(before, *self, input, *of, way, r, *step, pipe.turns(), h, series, may);
                        }
                    }
                }
                r
            }
            Does::Stats(of) => {
                let r = self.inline_stage(plan, step.at, of, pipe);
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, old(pipe).turns()) {
                        let (kept, one) = choose|kept: Stats, one: bool| #[trigger] inline_lowered(
                            before, *self, input, *of, kept, one, Some(r),
                        ) && (one ==> pipe.turns() == turns);
                        way = Way { flags: Seq::empty(), left: false, kept, turns, look: arbitrary(), listed: false, one };
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) && !series implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& !self.env.series
                                &&& cols_go(h.t, *step, way, cols, cols_of(self.env))
                                &&& gives(
                                    r.formal(), more, cols_of(self.env), false,
                                    turned(pipe.turns(), led(may, h.t, *step, way)),
                                )
                                &&& tidy(r.formal(), more, cols_of(self.env))
                            } by {
                            lemma_inline_led(before, *self, input, *of, way, r, *step, h, may);
                        }
                    }
                }
                r
            }
            Does::Fork(branches) => self.fork(plan, step.at, branches, rest, pipe),
            _ => self.command_open(plan, step, pipe),
        };
        proof! {
            lemma_holds_in(before.text@, before.names@, before.last_cut, self.s.named(), step.does);
            if is_steady(before, old(pipe).turns()) {
                if is_sayable(before, step.does) {
                    assert(leads(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                }
                if is_sayable(before, step.does) {
                    assert(moves(
                        before, *old(pipe), input, *step, rest@, way, *self, *pipe, r.formal(),
                    ));
                }
            }
        }
        r
    }

    /// `STATS`, whose rows have no order and are one where there is no `BY`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(pipe).turns() =~= Seq::empty(),
            final(pipe).most == (if of.by@.len() == 0 { Some(1u32) } else { None }),
            old(self).aggs is None ==> is_steady(*final(self), final(pipe).turns()),
            final(self).last_cut == old(self).last_cut,
            exists|kept: Stats| #[trigger] stats_named::stats_lowered(
                *old(self), *final(self), plan.formal(), *of, kept, Some(r),
            ),
    )]
    fn stats_stage(&mut self, plan: Plan, at: ByteSpan, of: &Stats, pipe: &mut Pipe) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
        }
        pipe.order.clear();
        pipe.most = if of.by.is_empty() { Some(1) } else { None };
        let again = plan.again();
        // No `STATS` changes it, which its contract does not say.
        let last_cut = self.last_cut;
        let made = self.stats(plan, of, at);
        proof_decl! {
            let ghost mid = *self;
            let ghost given = made;
        }
        self.carried.clear();
        self.last_cut = last_cut;
        let r = match made {
            Some(made) => made,
            None => self.stats_asked(at, of, again),
        };
        proof! {
            broadcast use {lemma_extends_refl, lemma_extends_trans};
            assert(extends(before, mid) && extends(mid, *self));
            assert(texts_in(self.carried@) =~= Seq::empty());
            let kept = choose|kept: Stats| #[trigger]
                stats_named::stats_lowered(before, mid, input, *of, kept, given);
            assert(stats_named::stats_lowered(before, *self, input, *of, kept, Some(r)));
        }
        r
    }

    /// `INLINE STATS`, whose rows keep their `$sort.` columns, and so their order. Nothing says
    /// so of the box that stands for one that is not lowered.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(pipe).most == old(pipe).most,
            old(pipe).turns().len() == 0 ==> final(pipe).turns().len() == 0,
            old(self).aggs is None ==> final(self).aggs is None,
            is_steady(*old(self), old(pipe).turns()) ==> is_steady(*final(self), final(pipe).turns()),
            final(self).last_cut == old(self).last_cut,
            exists|kept: Stats, one: bool| #[trigger] inline_lowered(
                *old(self), *final(self), plan.formal(), *of, kept, one, Some(r),
            ) && (one ==> final(pipe).turns() == old(pipe).turns()),
    )]
    fn inline_stage(&mut self, plan: Plan, at: ByteSpan, of: &Stats, pipe: &mut Pipe) -> Plan {
        proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
        }
        let again = plan.again();
        // No `INLINE STATS` changes it, which its contract does not say.
        let last_cut = self.last_cut;
        let made = self.inline_stats(plan, of, at);
        proof_decl! {
            let ghost mid = *self;
            let ghost given = made;
        }
        self.last_cut = last_cut;
        proof! {
            let (kept, one) = choose|kept: Stats, one: bool| #[trigger]
                inline_lowered(before, mid, input, *of, kept, one, given);
            if given is Some {
                lemma_same_end(before, mid, *self, input, *of, kept, one, given);
            }
        }
        match made {
            Some(made) => made,
            None => {
                self.carried.clear();
                pipe.order.clear();
                let r = self.stats_asked(at, of, again);
                proof! {
                    let (kept, one) = choose|kept: Stats, one: bool| #[trigger]
                        inline_lowered(before, mid, input, *of, kept, one, given);
                    assert(texts_in(self.carried@) =~= Seq::empty());
                    lemma_known_single(cols_of(before.env), kept.by@);
                    assert(inline_lowered(before, *self, input, *of, kept, false, Some(r)));
                }
                r
            }
        }
    }

    /// A `STATS` that the module does not compute, asked of the engine.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(self).aggs == old(self).aggs,
            final(self).carried == old(self).carried,
            final(self).last_cut == old(self).last_cut,
            asks_whole(
                old(self).text@, input.formal(), if of.is_inline { "inline stats"@ } else { "stats"@ },
                of.gives@.map_values(|one: Field| one.at) + of.by@.map_values(|one: Field| one.at), BoxRows::Any, r.formal(),
            ),
    )]
    fn stats_asked(&mut self, at: ByteSpan, of: &Stats, input: Plan) -> Plan {
        self.env = Env {
            columns: super::expr::Columns(Vec::new()),
            open: true,
            ecs: false,
            clock: false,
            series: false,
        };
        let name = if of.is_inline {
            "inline stats"
        } else {
            "stats"
        };
        self.whole_boxed(
            input,
            at,
            name,
            &places_of_fields(&of.gives, &of.by),
            BoxRows::Any,
        )
    }

    /// The commands of which nothing is claimed: [`is_sayable`] says why of each. The engine is
    /// asked of both.
    #[verus_spec(r =>
        ensures
            extends(*old(self), *final(self)),
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).aggs is None && final(self).last_cut == old(self).last_cut,
    )]
    fn command_open(&mut self, plan: Plan, step: &Step, pipe: &mut Pipe) -> Plan {
        match &step.does {
            Does::Dedup => {
                let set = Some(Vec::new());
                self.boxed_stage(step.at, "dedup", Vec::new(), BoxRows::Some, vec![plan], set)
            }
            // What is too deep to read; a source stands only first.
            _ => {
                self.forget(pipe);
                self.unread(step.at, vec![plan])
            }
        }
    }
}
