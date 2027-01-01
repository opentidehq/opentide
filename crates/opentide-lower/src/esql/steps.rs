//! The commands of a query, one after another.
//!
//! Verus: proved in #5242
//!
//! [`Lower::command`] takes each command to the function that lowers it, and
//! [`Lower::pipeline`] goes over them. In the frame of `staged` a query is so the commands
//! of `stages` one after the other ([`led_by`]), each up to how a column is stored. What a
//! command's own proof asks of its rows and of the engine is a premise here too
//! ([`is_ready`]). It is asked of plans that give what the commands before say
//! ([`has_been`]), so no other plan makes the claim empty. Two things are only said to
//! exist, not which they are: the `flags` of an `EVAL` or a `SORT`, of which columns hold no
//! list, and the reasons a lowering had given before a command (`named`). A premise is asked
//! of them as they are found, and nothing here says that they are the ones the code took.
//!
//! After a `STATS` and after a `ROW` the commands are proved that need no tidy rows
//! ([`is_sayable_after`]), as the contracts of [`Lower::stats`] and [`Lower::row`] do not say
//! that theirs are ([`tidy`](super::columns_proof::tidy)). `whole` puts the last cut behind
//! the commands.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Pipeline, Stats, Step};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Field, Source};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use super::among_proof::tests_casing;
#[cfg(verus_keep_ghost)]
use super::asked_proof::{
    answers_some, covers_parts, is_told, other_step, readable, sample_step, sets_columns, told_of,
};
#[cfg(verus_keep_ghost)]
use super::chained_proof::{
    fields_flat, lemma_eval_turned, lemma_gives_tidied, lemma_tidy_given, lemma_where_turned,
    stood, tidied, tidy_flow,
};
#[cfg(verus_keep_ghost)]
use super::columns::{carries, says_all, stages_clauses};
#[cfg(verus_keep_ghost)]
use super::columns_proof::{named_turns, project_step, standing, texts_in, tidy};
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{
    chained, cols_at, covers_eval, eval_given, eval_ok, eval_static, lemma_gives_dressed,
    lemma_gives_more, lemma_gives_named,
};
#[cfg(verus_keep_ghost)]
use super::expanded_proof::{covers_expand, expand_step};
use super::expr::{Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, extends, lemma_extends_refl, lemma_extends_trans, proved, whole_literal,
};
#[cfg(verus_keep_ghost)]
use super::limited_proof::{covers_limit, limit_by_step};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, upper};
#[cfg(verus_keep_ghost)]
use super::renamed_proof::{all_there, rename_step};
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
    events_ok, from_may, is_plain, made_of_row, one_row, row_start, says_ecs,
};
#[cfg(verus_keep_ghost)]
use super::staged::{How, covers, gives, then, where_step};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, Told, all_named, all_read, closed};
#[cfg(verus_keep_ghost)]
use super::stats_named;
#[cfg(verus_keep_ghost)]
use super::stats_proof::{stats_ready, stats_step};
#[cfg(verus_keep_ghost)]
use super::stats_whole::{covers_stats, quiet_keys};
#[cfg(verus_keep_ghost)]
use super::turned_proof::sort_step;
#[cfg(verus_keep_ghost)]
use super::unsorted_proof::events_mind_no_sort;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{From, Keys, Limit, Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
use crate::words::{BoxRows, MissingKey};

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
}

/// Whether the query knows `_ignored`, of which a `WHERE` may be asked of the engine
/// ([`Lower::reads_index`], [`Lower::counts_index`]).
pub(super) open spec fn knows_ignored(l: Lower<'_>) -> bool {
    cols_of(l.env).known.contains_key("_ignored"@)
}

/// Whether a command is one of those that are proved, as it is written: its own proof says
/// what each of these leaves out.
///
/// The others are left out because what the lowering says of them and what
/// [`stages`](super::stages) says differ, or because one of the two says too little:
///
/// - `IP_LOCATION`, `URI_PARTS`, `REGISTERED_DOMAIN` and `USER_AGENT`: the lowering names the
///   columns under the target (`others::other_sets`), the plain tree does not, so `stages`
///   says only that any column may be set ([`columns_command`](super::stages::columns_command)
///   of `None`).
/// - `DISSECT` and `ENRICH` whose columns the query does not name: `stages` opens the columns,
///   and the lowering knows of no new one.
/// - `GROK`: `stages` asks the engine for the columns. The lowering computes them from the
///   captures of a regular expression, and that those are the engine's answer would be a
///   premise on the whole of Grok. One that stays a box is proved (`others::grok_boxed`).
/// - `COMPLETION`: `stages` says of the column that it is a text and no list, and the lowering
///   knows nothing of it. Its options after `WITH` are not among the parts that are asked
///   with, so two that differ there alone ask the same.
/// - `RERANK` is not read by the lowering, which then knows nothing of any column.
/// - `CHANGE_POINT`: `stages` sorts the rows by the key and cuts them at 1,000, as the
///   documentation says; the lowering keeps them all in their order. Elasticsearch runs it
///   with a platinum licence alone, so it is not measured.
/// - `DEDUP`: Elasticsearch 9.5.6 does not read it.
/// - `INLINE STATS`, `FORK` and a command that is not read: `command_open` and its functions
///   have no contract.
/// - `LOOKUP JOIN`: the lowering brings the columns of the index that a later command names,
///   and `stages` each that the index has. That the rows are the same for every name that is
///   read later is a statement on all commands after it, not on the join.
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
        _ => false,
    }
}

/// What the proof of a command asks of the rows its input gives and of the engine.
pub(super) open spec fn is_ready(l: Lower<'_>, step: Step, input: Json, h: How, way: Way) -> bool {
    let cols = cols_of(l.env);
    match step.does {
        Does::Where(c) => covers(input, h, cols, c) && events_mind_no_sort(h.t, cols, c),
        Does::Eval(of) => {
            &&& eval_given(h, l, of@)
            &&& eval_static(h.t, cols, of@, way.flags)
            &&& covers_eval(input, h, cols, of@, way.flags)
            &&& fields_flat(h.t, cols, of@, way.flags)
        },
        Does::Sort(keys) => way.left || keys_static(h.t, cols, keys@, way.flags) && covers_sort(
            input,
            h,
            cols,
            keys@,
        ),
        Does::Limit(_, keys) => keys@.len() == 0 || covers_limit(input, h, cols, keys@),
        Does::Expand(e) => covers_expand(input, h, cols, meaning::column_name(e)->0),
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
        _ => true,
    }
}

/// The commands that are proved also where nothing says that the rows are tidy, as the proof
/// of a `STATS` does not of those it gives, and the `STATS` itself.
pub(super) open spec fn is_sayable_after(l: Lower<'_>, does: Does) -> bool {
    match does {
        Does::Where(c) => (proved(c) || tests_casing(c)) && !knows_ignored(l),
        Does::Eval(_) => true,
        Does::Limit(c, keys) => keys@.len() == 0 && is_limit(l, c, keys@),
        Does::Stats(of) => !of.is_inline && !l.env.series && !knows_ignored(l)
            && stats_named::all_named(l.text@, of),
        _ => false,
    }
}

/// What their proofs ask of the rows and of the engine.
pub(super) open spec fn is_ready_after(
    l: Lower<'_>,
    step: Step,
    input: Json,
    h: How,
    way: Way,
) -> bool {
    let cols = cols_of(l.env);
    match step.does {
        Does::Where(c) => covers(input, h, cols, c),
        Does::Eval(of) => {
            &&& eval_given(h, l, of@)
            &&& eval_static(h.t, cols, of@, way.flags)
            &&& covers_eval(input, h, cols, of@, way.flags)
        },
        Does::Stats(_) => {
            &&& stats_ready(h.t, cols, way.kept)
            &&& quiet_keys(h.t, cols, way.kept)
            &&& covers_stats(input, h, cols, way.kept)
        },
        _ => true,
    }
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

/// What comes of the tables that may come before, by one of these. A `LIMIT` takes the first
/// rows in the order of the last `SORT`. Each other is said of the table that the plan before
/// gives, where that order is still in columns of its own, and then in any order: no `SORT`
/// is between a `STATS` and it.
pub(super) open spec fn led_after(
    turns: Turns,
    may: spec_fn(Flow) -> bool,
    t: Told,
    step: Step,
    way: Way,
) -> spec_fn(Flow) -> bool {
    let had = turned(turns, may);
    match step.does {
        Does::Where(c) => then(then(had, where_step(t, c)), stirred()),
        Does::Eval(of) => then(chained(had, t, of@, way.flags, of@.len()), stirred()),
        Does::Stats(_) => then(then(had, stats_step(t, way.kept)), stirred()),
        Does::Limit(c, _) => then(may, limit_step(t, c)),
        _ => |f: Flow| true,
    }
}

/// What comes of the tables that may come before, by a command as `stages` says it.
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
        Does::Expand(e) => then(may, standing(expand_step(meaning::column_name(e)->0))),
        Does::Other(o) => if sets_columns(o) {
            then(may, standing(other_step(t, step.at, o)))
        } else {
            then(may, sample_step())
        },
        _ => |f: Flow| true,
    }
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
        ) && tidy(input, h, cols_of(before.env)) && is_ready(before, step, input, h, way) ==> {
            let more = How { t: h.t, named: after.s.named() };
            &&& gives(r, more, cols_of(after.env), series, turned(next, led(may, h.t, step, way)))
            &&& tidy(r, more, cols_of(after.env))
        }
}

/// Whether a `STATS`, so lowered, gives what `stages` says of the fields that nothing shadows.
pub(super) open spec fn stats_gives(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    kept: Stats,
    r: Json,
) -> bool {
    &&& stats_named::all_named(before.text@, of) ==> stats_named::kept_so(before.text@, of, kept)
    &&& forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols_of(before.env), series, may)]
        stats_named::all_named(before.text@, of) && before.aggs is None && !before.env.series
            && h.t.text == before.text@ && h.named == before.s.named() && gives(
            input,
            h,
            cols_of(before.env),
            series,
            may,
        ) && stats_ready(h.t, cols_of(before.env), kept) && quiet_keys(
            h.t,
            cols_of(before.env),
            kept,
        ) && covers_stats(input, h, cols_of(before.env), kept) ==> !after.env.series && gives(
            r,
            How { t: h.t, named: after.s.named() },
            cols_of(after.env),
            false,
            then(may, stats_step(h.t, kept)),
        )
}

/// The same of a command whose input nothing says is tidy.
pub(super) open spec fn leads_after(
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
        ) && is_ready_after(before, step, input, h, way) ==> {
            let more = How { t: h.t, named: after.s.named() };
            &&& step.does is Stats ==> !after.env.series
            &&& gives(
                r,
                more,
                cols_of(after.env),
                series && !(step.does is Stats),
                turned(next, led_after(turns, may, h.t, step, way)),
            )
        }
}

/// What the lowering of a command says, whichever way it is taken.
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
    &&& way.left == is_left(step.does, rest, pipe.most, before.last_cut)
    &&& step.does matches Does::Stats(of) ==> stats_named::kept_so(before.text@, of, way.kept)
    &&& !(step.does is Stats) ==> after.last_cut == before.last_cut && after.env.series
        == before.env.series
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
    &&& is_sayable_after(before, step.does) ==> leads_after(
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
        Does::Expand(_) => None,
        Does::Stats(of) => if of.by@.len() == 0 {
            Some(1)
        } else {
            None
        },
        _ => most,
    }
}

/// The same after the first `n` commands, the first being the source.
pub(super) open spec fn most_by(most: Option<u32>, steps: Seq<Step>, n: nat) -> Option<u32>
    decreases n,
{
    if n <= 1 {
        most
    } else {
        most_after(most_by(most, steps, (n - 1) as nat), steps[n - 1].does)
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
}

/// Whether the rows after the first `n` commands are said to be tidy: the source is no `ROW`,
/// whose contract does not say it, and none of them is a `STATS`.
pub(super) open spec fn is_neat(steps: Seq<Step>, n: int) -> bool {
    !(steps[0].does is Row) && forall|k: int| 1 <= k < n ==> !((#[trigger] steps[k]).does is Stats)
}

/// Whether command `i` is a `STATS` or comes after one, or after a `ROW`.
pub(super) open spec fn is_after(steps: Seq<Step>, i: int) -> bool {
    !is_neat(steps, i + 1)
}

/// What comes of the first `n` commands, the first being the source.
pub(super) open spec fn led_by(
    start: spec_fn(Flow) -> bool,
    t: Told,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
) -> spec_fn(Flow) -> bool
    decreases n,
{
    if n <= 1 {
        start
    } else {
        let (had, now) = (led_by(start, t, steps, been, (n - 1) as nat), been[n - 1]);
        if is_after(steps, n - 1) {
            led_after(now.turns, had, t, steps[n - 1], now.way)
        } else {
            led(had, t, steps[n - 1], now.way)
        }
    }
}

/// Whether command `i` is proved, and what its proof asks holds of the rows that its own
/// input gives.
pub(super) open spec fn one_ready(t: Told, steps: Seq<Step>, one: Been<'_>, i: int) -> bool {
    let h = How { t, named: one.l.s.named() };
    if is_after(steps, i) {
        is_sayable_after(one.l, steps[i].does) && is_ready_after(
            one.l,
            steps[i],
            one.input,
            h,
            one.way,
        )
    } else {
        is_sayable(one.l, steps[i].does) && is_ready(one.l, steps[i], one.input, h, one.way)
    }
}

/// The same of each of the first `n` commands but the source.
pub(super) open spec fn all_ready(t: Told, steps: Seq<Step>, been: Seq<Been<'_>>, n: nat) -> bool {
    forall|i: int| 1 <= i < n ==> one_ready(t, steps, #[trigger] been[i], i)
}

/// The source a query starts with.
pub(super) open spec fn source_of(of: Pipeline) -> Source {
    match of.steps@[0].does {
        Does::From(source) => source,
        _ => arbitrary(),
    }
}

/// The tables that the source gives: those of a `FROM`, or the one row of a `ROW` with its
/// fields set.
pub(super) open spec fn begins(t: Told, of: Pipeline, been: Seq<Been<'_>>) -> spec_fn(
    Flow,
) -> bool {
    match of.steps@[0].does {
        Does::Row(fields) => row_may(t, fields@, been[0].way.flags),
        _ => from_may(t, source_of(of)),
    }
}

/// The fields of a `ROW`.
pub(super) open spec fn row_fields(of: Does) -> Seq<Field> {
    match of {
        Does::Row(fields) => fields@,
        _ => Seq::empty(),
    }
}

/// What `ROW` gives: each of its fields sets a column of one row that has none.
pub(super) open spec fn row_may(t: Told, fields: Seq<Field>, flags: Seq<bool>) -> spec_fn(
    Flow,
) -> bool {
    then(chained(row_start(), t, fields, flags, fields.len()), stirred())
}

/// What a query is read for: a text and an engine, whose source is read as it says. The
/// fields of a `ROW` are proved, and what they ask of the engine holds.
pub(super) open spec fn is_for(
    t: Told,
    first: Lower<'_>,
    of: Pipeline,
    been: Seq<Been<'_>>,
) -> bool {
    &&& t.text == first.text@
    &&& match of.steps@[0].does {
        Does::Row(fields) => {
            let (none, flags) = (closed(Map::empty()), been[0].way.flags);
            &&& eval_given(How { t, named: first.s.named() }, first, fields@)
            &&& eval_static(t, none, fields@, flags)
            &&& eval_ok(t, none, fields@, flags, one_row())
        },
        _ => events_ok(t) && says_ecs(source_of(of), first.env.ecs),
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

/// Whether a plan gives what comes of the first `n` commands.
pub(super) open spec fn stands(
    first: Lower<'_>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    n: nat,
    now: Lower<'_>,
    turns: Turns,
    r: Json,
) -> bool {
    forall|t: Told| #[trigger]
        all_ready(t, of.steps@, been, n) && is_for(t, first, of, been) ==> {
            let h = How { t, named: now.s.named() };
            let source = source_of(of);
            &&& now.text@ == first.text@
            &&& extends(first, now)
            &&& is_steady(now, turns)
            &&& now.env.series == (source.is_series && is_neat(of.steps@, n as int))
            &&& gives(
                r,
                h,
                cols_of(now.env),
                source.is_series && is_neat(of.steps@, n as int),
                turned(turns, led_by(begins(t, of, been), t, of.steps@, been, n)),
            )
            &&& is_neat(of.steps@, n as int) ==> tidy(r, h, cols_of(now.env))
        }
}

/// Whether what is said of the lowering before command `i` is so: the plan it had gives what
/// comes of the commands before, the command is left out where the query says so, and the
/// fields of a `STATS` are those that nothing shadows.
pub(super) open spec fn has_been(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    i: nat,
) -> bool {
    &&& stands(first, of, been, i, been[i as int].l, been[i as int].turns, been[i as int].input)
    &&& forall|t: Told| #[trigger]
        all_ready(t, of.steps@, been, i + 1) && is_for(t, first, of, been)
            ==> been[i as int].way.left == is_left(
            of.steps@[i as int].does,
            of.steps@.skip((i + 1) as int),
            most_by(most, of.steps@, i),
            first.last_cut,
        ) && (of.steps@[i as int].does matches Does::Stats(stats) ==> stats_named::kept_so(
            first.text@,
            stats,
            been[i as int].way.kept,
        ))
}

/// What the plan of the first `n` commands gives, and that `been` is how it came to be:
/// what [`all_ready`] asks is asked of plans that give what the commands before say.
pub(super) open spec fn leads_by(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    n: nat,
    now: Lower<'_>,
    pipe: Pipe,
    r: Json,
) -> bool {
    &&& been.len() == n
    &&& of.steps@[0].does is From || of.steps@[0].does is Row
    &&& stands(first, of, been, n, now, pipe.turns(), r)
    &&& forall|t: Told| #[trigger]
        all_ready(t, of.steps@, been, n) && is_for(t, first, of, been) ==> (is_neat(
            of.steps@,
            n as int,
        ) ==> now.last_cut == first.last_cut) && pipe.most == most_by(most, of.steps@, n)
    &&& forall|i: nat| 1 <= i < n ==> #[trigger] has_been(first, most, of, been, i)
}

/// Whether a pipeline starts with a `FROM` that is proved or with a `ROW`, in a lowering at its
/// start.
pub(super) open spec fn is_begun(l: Lower<'_>, of: Pipeline) -> bool {
    &&& of.steps@.len() > 0
    &&& match of.steps@[0].does {
        Does::From(source) => is_plain(source) && l.env.columns.0@.len() == 0,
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
        led_by(start, t, steps, a, n) == led_by(start, t, steps, b, n),
        all_ready(t, steps, b, n) == all_ready(t, steps, a, n),
    decreases n,
{
    assert forall|i: int| 0 <= i < n implies a[i] == b[i] by {}
    if n > 1 {
        lemma_led_same(start, t, steps, a, b, (n - 1) as nat);
        assert(a[n - 1] == b[n - 1]);
    }
    if all_ready(t, steps, b, n) {
        assert forall|i: int| 1 <= i < n implies one_ready(t, steps, #[trigger] a[i], i) by {
            assert(b[i] == a[i]);
        }
    }
    if all_ready(t, steps, a, n) {
        assert forall|i: int| 1 <= i < n implies one_ready(t, steps, #[trigger] b[i], i) by {
            assert(a[i] == b[i]);
        }
    }
}

/// The same of what a plan gives.
proof fn lemma_stands_same(
    first: Lower<'_>,
    of: Pipeline,
    a: Seq<Been<'_>>,
    b: Seq<Been<'_>>,
    n: nat,
    now: Lower<'_>,
    turns: Turns,
    r: Json,
)
    requires
        1 <= n <= a.len(),
        a.is_prefix_of(b),
        stands(first, of, a, n, now, turns, r),
    ensures
        stands(first, of, b, n, now, turns, r),
{
    assert forall|t: Told| #[trigger]
        all_ready(t, of.steps@, b, n) && is_for(t, first, of, b) implies {
        let h = How { t, named: now.s.named() };
        let source = source_of(of);
        &&& now.text@ == first.text@
        &&& extends(first, now)
        &&& is_steady(now, turns)
        &&& now.env.series == (source.is_series && is_neat(of.steps@, n as int))
        &&& gives(
            r,
            h,
            cols_of(now.env),
            source.is_series && is_neat(of.steps@, n as int),
            turned(turns, led_by(begins(t, of, b), t, of.steps@, b, n)),
        )
        &&& is_neat(of.steps@, n as int) ==> tidy(r, h, cols_of(now.env))
    } by {
        assert(begins(t, of, a) == begins(t, of, b)) by {
            assert(a[0] == b[0]);
        }
        lemma_led_same(begins(t, of, a), t, of.steps@, a, b, n);
        assert(all_ready(t, of.steps@, a, n));
    }
}

/// Where a plan stands, and that it has a name, changes nothing of what it gives.
proof fn lemma_eased(
    made: Json,
    placed: Json,
    r: Json,
    h: How,
    more: How,
    cols: super::meaning::Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    is_tidy: bool,
)
    requires
        dressed(placed, made),
        more.t == h.t,
        r == placed && more.named == h.named || exists|name: Text| #[trigger]
            crate::session::refers(r, name) && more.named == h.named.push((name, placed)),
        gives(made, h, cols, series, may),
        is_tidy ==> tidy(made, h, cols),
    ensures
        gives(r, more, cols, series, may),
        is_tidy ==> tidy(r, more, cols),
{
    let whole = if is_tidy {
        tidied(may, cols)
    } else {
        may
    };
    if is_tidy {
        lemma_gives_tidied(made, h, cols, series, may);
    }
    lemma_gives_dressed(placed, made, h, cols, series, whole);
    if !(r == placed && more.named == h.named) {
        let name = choose|name: Text| #[trigger]
            crate::session::refers(r, name) && more.named == h.named.push((name, placed));
        lemma_gives_named(placed, r, name, h, cols, series, whole);
    }
    if is_tidy {
        lemma_tidy_given(r, more, cols, series, whole);
    }
    super::sorted_proof::lemma_gives_weaker(r, more, cols, series, whole, may);
}

/// One command more.
#[verifier::spinoff_prover]
proof fn lemma_leads_on(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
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
        1 <= n < of.steps@.len(),
        leads_by(first, most, of, been, n, before, pipe, input),
        more == been.push(Been { l: before, turns: pipe.turns(), input, way }),
        (is_sayable(before, of.steps@[n as int].does) || is_sayable_after(
            before,
            of.steps@[n as int].does,
        )) && is_steady(before, pipe.turns()) ==> moves(
            before,
            pipe,
            input,
            of.steps@[n as int],
            of.steps@.skip((n + 1) as int),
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
        r == placed && now.s.named() == after.s.named() || exists|name: Text| #[trigger]
            crate::session::refers(r, name) && now.s.named() == after.s.named().push(
                (name, placed),
            ),
    ensures
        leads_by(first, most, of, more, (n + 1) as nat, now, next, r),
{
    let steps = of.steps@;
    let source = source_of(of);
    assert(been.is_prefix_of(more)) by {
        assert(more.subrange(0, been.len() as int) =~= been);
    }
    assert(more[n as int] == Been { l: before, turns: pipe.turns(), input, way });
    assert(more[0] == been[0]);
    assert forall|i: nat| 1 <= i < n + 1 implies #[trigger] has_been(first, most, of, more, i) by {
        if i < n {
            assert(has_been(first, most, of, been, i));
            assert(more[i as int] == been[i as int]);
        }
        let (l, turns, had) = (more[i as int].l, more[i as int].turns, more[i as int].input);
        lemma_stands_same(first, of, been, more, i, l, turns, had);
        assert forall|t: Told| #[trigger]
            all_ready(t, steps, more, i + 1) && is_for(
                t,
                first,
                of,
                more,
            ) implies more[i as int].way.left == is_left(
            steps[i as int].does,
            steps.skip((i + 1) as int),
            most_by(most, steps, i),
            first.last_cut,
        ) && (steps[i as int].does matches Does::Stats(stats) ==> stats_named::kept_so(
            first.text@,
            stats,
            more[i as int].way.kept,
        )) by {
            let start = begins(t, of, more);
            assert(all_ready(t, steps, more, i));
            assert(one_ready(t, steps, more[i as int], i as int));
            if i < n {
                lemma_led_same(start, t, steps, been, more, i + 1);
                assert(all_ready(t, steps, been, i + 1));
            } else {
                lemma_led_same(start, t, steps, been, more, i);
                assert(all_ready(t, steps, been, n));
                if steps[n as int].does is Sort {
                    assert(is_neat(steps, n as int));
                }
            }
        }
    }
    assert forall|t: Told| #[trigger]
        all_ready(t, steps, more, (n + 1) as nat) && is_for(t, first, of, more) implies {
        let h = How { t, named: now.s.named() };
        let neat = is_neat(steps, (n + 1) as int);
        &&& now.text@ == first.text@
        &&& extends(first, now)
        &&& is_steady(now, next.turns())
        &&& now.env.series == (source.is_series && neat)
        &&& gives(
            r,
            h,
            cols_of(now.env),
            source.is_series && neat,
            turned(next.turns(), led_by(begins(t, of, more), t, steps, more, (n + 1) as nat)),
        )
        &&& neat ==> tidy(r, h, cols_of(now.env))
        &&& neat ==> now.last_cut == first.last_cut
        &&& next.most == most_by(most, steps, (n + 1) as nat)
    } by {
        let h = How { t, named: before.s.named() };
        let mid = How { t, named: after.s.named() };
        let may = led_by(begins(t, of, more), t, steps, been, n);
        let step = steps[n as int];
        let neat = is_neat(steps, (n + 1) as int);
        lemma_led_same(begins(t, of, more), t, steps, been, more, n);
        assert(all_ready(t, steps, more, n));
        assert(all_ready(t, steps, been, n));
        assert(more[n as int] == Been { l: before, turns: pipe.turns(), input, way });
        assert(one_ready(t, steps, more[n as int], n as int));
        assert(neat ==> is_neat(steps, n as int));
        assert(neat == (is_neat(steps, n as int) && !(step.does is Stats)));
        let had = source.is_series && is_neat(steps, n as int);
        assert(gives(input, h, cols_of(before.env), had, turned(pipe.turns(), may)));
        let led_to = if neat {
            led(may, t, step, way)
        } else {
            led_after(pipe.turns(), may, t, step, way)
        };
        assert(led_to == led_by(begins(t, of, more), t, steps, more, (n + 1) as nat));
        let whole = turned(next.turns(), led_to);
        assert(gives(made, mid, cols_of(after.env), source.is_series && neat, whole));
        lemma_eased(
            made,
            placed,
            r,
            mid,
            How { t, named: now.s.named() },
            cols_of(after.env),
            source.is_series && neat,
            whole,
            neat,
        );
    }
}

/// What comes of one of the commands after a `STATS`, in any order.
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

/// What a plan gives, it gives where the session has more plans.
proof fn lemma_more(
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

/// The same, of a plan whose rows may not be said to be tidy.
pub(super) proof fn lemma_kept_more(
    j: Json,
    h: How,
    more: How,
    cols: super::meaning::Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    is_tidy: bool,
)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        gives(j, h, cols, series, may),
        is_tidy ==> tidy(j, h, cols),
    ensures
        gives(j, more, cols, series, may),
        is_tidy ==> tidy(j, more, cols),
{
    lemma_gives_more(j, h, more, cols, series, may);
    if is_tidy {
        lemma_tidy_more(j, h, more, cols);
    }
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
        pipe.turns().len() == 0,
        been.len() == 1,
        after.text@ == first.text@,
        extends(first, after),
        after.aggs is None,
        after.carried == first.carried,
        after.last_cut == first.last_cut,
        pipe.most == most,
        after.env.series == (source_of(of).is_series && is_neat(of.steps@, 1)),
        forall|t: Told| #[trigger]
            is_for(t, first, of, been) ==> {
                let h = How { t, named: after.s.named() };
                &&& gives(
                    made,
                    h,
                    cols_of(after.env),
                    source_of(of).is_series && is_neat(of.steps@, 1),
                    turned(Seq::empty(), begins(t, of, been)),
                )
                &&& is_neat(of.steps@, 1) ==> tidy(made, h, cols_of(after.env))
            },
        dressed(placed, made),
        now.env == after.env,
        now.aggs == after.aggs,
        now.carried == after.carried,
        now.text == after.text,
        now.last_cut == after.last_cut,
        r == placed && now.s.named() == after.s.named() || exists|name: Text| #[trigger]
            crate::session::refers(r, name) && now.s.named() == after.s.named().push(
                (name, placed),
            ),
    ensures
        leads_by(first, most, of, been, 1, now, pipe, r),
{
    let steps = of.steps@;
    let series = source_of(of).is_series && is_neat(steps, 1);
    assert(pipe.turns() =~= Seq::empty());
    assert(texts_in(first.carried@) =~= Seq::empty());
    assert forall|t: Told| #[trigger]
        all_ready(t, steps, been, 1) && is_for(t, first, of, been) implies {
        let h = How { t, named: now.s.named() };
        &&& now.text@ == first.text@
        &&& extends(first, now)
        &&& is_steady(now, pipe.turns())
        &&& now.env.series == series
        &&& gives(
            r,
            h,
            cols_of(now.env),
            series,
            turned(pipe.turns(), led_by(begins(t, of, been), t, steps, been, 1)),
        )
        &&& is_neat(steps, 1) ==> tidy(r, h, cols_of(now.env))
    } by {
        lemma_eased(
            made,
            placed,
            r,
            How { t, named: after.s.named() },
            How { t, named: now.s.named() },
            cols_of(after.env),
            series,
            turned(Seq::empty(), begins(t, of, been)),
            is_neat(steps, 1),
        );
    }
}

/// What [`Lower::source`] says of a `ROW`, in any order.
proof fn lemma_row_first(
    first: Lower<'_>,
    of: Pipeline,
    fields: Seq<Field>,
    been: Seq<Been<'_>>,
    after: Lower<'_>,
    made: Json,
)
    requires
        of.steps@[0].does matches Does::Row(fs) && fs@ == fields,
        made_of_row(first, after, fields, been[0].way.flags, made),
    ensures
        forall|t: Told| #[trigger]
            is_for(t, first, of, been) ==> gives(
                made,
                How { t, named: after.s.named() },
                cols_of(after.env),
                false,
                turned(Seq::empty(), begins(t, of, been)),
            ),
{
    assert forall|t: Told| #[trigger] is_for(t, first, of, been) implies gives(
        made,
        How { t, named: after.s.named() },
        cols_of(after.env),
        false,
        turned(Seq::empty(), begins(t, of, been)),
    ) by {
        let flags = been[0].way.flags;
        let start = How { t, named: first.s.named() };
        let h = How { t, named: after.s.named() };
        assert(eval_static(start.t, closed(Map::empty()), fields, flags));
        assert(after.s.named().subrange(0, after.s.named().len() as int) =~= after.s.named());
        lemma_stirred(
            made,
            h,
            h,
            cols_of(after.env),
            false,
            chained(row_start(), t, fields, flags, fields.len()),
            Seq::empty(),
        );
    }
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// Commands one after another. The first is the source, where no plan is
    /// given.
    ///
    /// A query of the commands that are proved, from a `FROM` of indices or a `ROW`, gives what
    /// [`stages`](super::stages) says of each of them, one after the other.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            input is None && starts(*old(self), *old(pipe), *of) ==> exists|been: Seq<Been<'_>>|
                #[trigger] leads_by(
                    *old(self), first_most(old(pipe).most, *of), *of, been, of.steps@.len(), *final(self), *final(pipe), r.formal(),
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
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of.steps@.len(),
                is_mine == (input is None && starts(first, begun, *of)),
                n == 0 ==> *self == first && *pipe == begun && plan == input,
                is_mine && n > 0 ==> (plan matches Some(p) && leads_by(
                    first, first_most(begun.most, *of), *of, been, n as nat, *self, *pipe, p.formal(),
                )),
        ))]
        while n < of.steps.len() {
            let step = &of.steps[n];
            proof_decl! {
                let ghost before = *self;
                let ghost had = *pipe;
                let ghost so_far = plan->0.formal();
            }
            let made = match plan {
                None => self.source(step, pipe),
                Some(plan) => {
                    let rest = slice_subrange(of.steps.as_slice(), n + 1, of.steps.len());
                    proof! { assert(rest@ =~= of.steps@.skip((n + 1) as int)); }
                    self.command(plan, step, rest, pipe)
                }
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
                if is_mine && n == 0 {
                    let flags = if step.does is Row {
                        choose|flags: Seq<bool>| #[trigger]
                            made_of_row(first, mid, row_fields(step.does), flags, bare)
                    } else {
                        Seq::empty()
                    };
                    let way = Way { flags, left: false, kept: arbitrary() };
                    been = seq![Been { l: before, turns: had.turns(), input: so_far, way }];
                    if step.does is Row {
                        lemma_row_first(first, *of, row_fields(step.does), been, mid, bare);
                    } else {
                        assert forall|t: Told| #[trigger] is_for(t, first, *of, been) implies {
                            let h = How { t, named: mid.s.named() };
                            let source = source_of(*of);
                            &&& gives(bare, h, cols_of(mid.env), source.is_series, turned(Seq::empty(), from_may(t, source)))
                            &&& tidy(bare, h, cols_of(mid.env))
                        } by {
                            assert(events_ok(How { t, named: mid.s.named() }.t));
                        }
                    }
                    broadcast use {lemma_extends_refl, lemma_extends_trans};
                    assert(extends(first, mid));
                    lemma_leads_first(
                        first, first_most(begun.most, *of), *of, been, mid, *pipe, *self, bare, placed, eased.formal(),
                    );
                } else if is_mine {
                    let way = choose|way: Way| #[trigger] moves(
                        before, had, so_far, *step, of.steps@.skip((n + 1) as int), way, mid, *pipe, bare,
                    );
                    let more = been.push(Been { l: before, turns: had.turns(), input: so_far, way });
                    lemma_leads_on(
                        first, first_most(begun.most, *of), *of, been, more, n as nat, before, had, so_far, way, mid, *pipe, *self,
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
            (is_sayable(*old(self), step.does) || is_sayable_after(*old(self), step.does))
                && is_steady(*old(self), old(pipe).turns()) ==> exists|way: Way| #[trigger] moves(
                    *old(self), *old(pipe), plan.formal(), *step, rest@, way, *final(self), *final(pipe),
                    r.formal(),
                ),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    fn command(&mut self, plan: Plan, step: &Step, rest: &[Step], pipe: &mut Pipe) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
            let ghost cols = cols_of(self.env);
            let ghost turns = pipe.turns();
            let ghost mut way = Way { flags: Seq::empty(), left: false, kept: arbitrary() };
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
                self.where_asked(plan, condition)
            }
            Does::Where(condition) => {
                let r = self.where_stage(plan, condition);
                proof! {
                    if before.aggs is None && (proved(*condition) || tests_casing(*condition)) {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && is_ready_after(before, *step, input, h, way) implies gives(
                                    r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), series,
                                    turned(pipe.turns(), led_after(turns, may, h.t, *step, way)),
                                ) by {
                            let more = How { t: h.t, named: self.s.named() };
                            lemma_stirred(r.formal(), h, more, cols_of(self.env), series, then(turned(turns, may), where_step(h.t, *condition)), pipe.turns());
                        }
                    }
                }
                proof! {
                    if is_sayable(before, step.does) && is_steady(before, pipe.turns()) {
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
                            let whole = tidied(turned(turns, may), cols);
                            lemma_gives_tidied(input, h, cols, series, turned(turns, may));
                            assert(gives(input, h, cols, series, whole));
                            lemma_where_turned(r.formal(), h, cols, *condition, series, turns, may);
                            lemma_more(r.formal(), h, more, cols, series, turned(turns, led(may, h.t, *step, way)));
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
                            flags.len() == fields@.len() && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                                #![trigger gives(input, h, cols, series, may), eval_static(h.t, cols, fields@, flags)]
                                eval_given(h, before, fields@) && gives(input, h, cols, series, may)
                                    && eval_static(h.t, cols, fields@, flags)
                                    && covers_eval(input, h, cols, fields@, flags) ==> cols_of(self.env)
                                    == cols_at(h.t, cols, fields@, flags, fields@.len()) && gives(
                                    r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env),
                                    series, chained(may, h.t, fields@, flags, fields@.len() as nat),
                                );
                        way = Way { flags, left: false, kept: arbitrary() };
                        assert(flags.len() == fields@.len());
                    if true {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && is_ready_after(before, *step, input, h, way) implies gives(
                                    r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), series,
                                    turned(pipe.turns(), led_after(turns, may, h.t, *step, way)),
                                ) by {
                            let more = How { t: h.t, named: self.s.named() };
                            lemma_stirred(r.formal(), more, more, cols_of(self.env), series, chained(turned(turns, may), h.t, fields@, flags, fields@.len() as nat), pipe.turns());
                        }
                    }
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
                                &&& gives(r.formal(), more, cols_of(self.env), series, turned(turns, led(may, h.t, *step, way)))
                                &&& tidy(r.formal(), more, cols_of(self.env))
                            } by {
                            let more = How { t: h.t, named: self.s.named() };
                            let whole = tidied(turned(turns, may), cols);
                            lemma_gives_tidied(input, h, cols, series, turned(turns, may));
                            assert(gives(input, h, cols, series, whole));
                            assert(eval_static(h.t, cols, fields@, flags));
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
                    way = Way { flags: Seq::empty(), left, kept: arbitrary() };
                    if is_steady(before, old(pipe).turns()) && left {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && tidy(input, h, cols) && is_ready(before, *step, input, h, way) implies {
                                let more = How { t: h.t, named: self.s.named() };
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
                        way = Way { flags, left, kept: arbitrary() };
                    }
                }
                r
            }
            Does::Limit(count, keys) => {
                let r = self.limit(plan, count, keys, pipe);
                proof! {
                    if is_sayable_after(before, step.does) {
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && is_ready_after(before, *step, input, h, way) implies gives(
                                    r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), series,
                                    turned(pipe.turns(), led_after(turns, may, h.t, *step, way)),
                                ) by {
                            let more = How { t: h.t, named: self.s.named() };
                            lemma_gives_more(r.formal(), h, more, cols_of(self.env), series, turned(turns, led_after(turns, may, h.t, *step, way)));
                        }
                    }
                }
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
                    if is_sayable_after(before, step.does) && is_steady(before, old(pipe).turns()) {
                        let kept = choose|kept: Stats| #[trigger]
                            stats_gives(before, *self, input, *of, kept, r.formal());
                        way = Way { flags: Seq::empty(), left: false, kept };
                        assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                            #![trigger gives(input, h, cols, series, turned(turns, may))]
                            h.t.text == before.text@ && h.named == before.s.named()
                                && gives(input, h, cols, series, turned(turns, may))
                                && is_ready_after(before, *step, input, h, way) implies !self.env.series && gives(
                                    r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), false,
                                    turned(pipe.turns(), led_after(turns, may, h.t, *step, way)),
                                ) by {
                            let more = How { t: h.t, named: self.s.named() };
                            lemma_stirred(
                                r.formal(), more, more, cols_of(self.env), false,
                                then(turned(turns, may), stats_step(h.t, kept)), pipe.turns(),
                            );
                        }
                    }
                }
                r
            }
            _ => self.command_open(plan, step, rest, pipe),
        };
        proof! {
            if is_steady(before, old(pipe).turns()) {
                if is_sayable(before, step.does) {
                    assert(leads(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                }
                if is_sayable_after(before, step.does) {
                    assert(leads_after(before, turns, input, *step, way, *self, pipe.turns(), r.formal()));
                }
                if is_sayable(before, step.does) || is_sayable_after(before, step.does) {
                    assert(moves(
                        before, *old(pipe), input, *step, rest@, way, *self, *pipe, r.formal(),
                    ));
                }
            }
        }
        r
    }

    /// `STATS`, whose rows have no order and are one where there is no `BY`.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(pipe).turns() =~= Seq::empty(),
            final(pipe).most == (if of.by@.len() == 0 { Some(1u32) } else { None }),
            old(self).aggs is None ==> is_steady(*final(self), final(pipe).turns()),
            exists|kept: Stats| #[trigger]
                stats_gives(*old(self), *final(self), plan.formal(), *of, kept, r.formal()),
    )]
    fn stats_stage(&mut self, plan: Plan, at: ByteSpan, of: &Stats, pipe: &mut Pipe) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
        }
        pipe.order.clear();
        pipe.most = if of.by.is_empty() { Some(1) } else { None };
        let again = plan.again();
        let made = self.stats(plan, of, at);
        proof_decl! {
            let ghost mid = *self;
            let ghost given = made;
        }
        self.carried.clear();
        let r = match made {
            Some(made) => made,
            None => self.stats_asked(at, of, again),
        };
        proof! {
            broadcast use {lemma_extends_refl, lemma_extends_trans};
            assert(extends(before, mid) && extends(mid, *self));
            assert(texts_in(self.carried@) =~= Seq::empty());
            let kept = choose|kept: Stats|
                #![trigger stats_named::kept_so(before.text@, *of, kept)]
                (stats_named::all_named(before.text@, *of) ==> stats_named::kept_so(before.text@, *of, kept))
                && (forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols_of(before.env), series, may)]
                    stats_named::all_named(before.text@, *of) && before.aggs is None && !before.env.series
                        && h.t.text == before.text@ && h.named == before.s.named()
                        && gives(input, h, cols_of(before.env), series, may)
                        && stats_ready(h.t, cols_of(before.env), kept)
                        && quiet_keys(h.t, cols_of(before.env), kept)
                        && covers_stats(input, h, cols_of(before.env), kept)
                        ==> !mid.env.series && given is Some && gives(
                            given->Some_0.formal(), How { t: h.t, named: mid.s.named() }, cols_of(mid.env),
                            false, then(may, stats_step(h.t, kept)),
                        ));
            assert(stats_gives(before, *self, input, *of, kept, r.formal()));
        }
        r
    }

    /// A `STATS` that the module does not compute, asked of the engine.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(self).aggs == old(self).aggs,
            final(self).carried == old(self).carried,
    )]
    fn stats_asked(&mut self, at: ByteSpan, of: &Stats, input: Plan) -> Plan {
        self.env = Env {
            open: true,
            ..Env::default()
        };
        let name = if of.is_inline {
            "inline stats"
        } else {
            "stats"
        };
        let fields = of.gives.iter().chain(&of.by);
        let args = self.texts(fields.map(|field| field.at));
        self.boxed_stage(at, name, args, BoxRows::Any, vec![input], None)
    }

    /// The commands that are not proved here yet: [`is_sayable`] says why of each.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    fn command_open(&mut self, plan: Plan, step: &Step, rest: &[Step], pipe: &mut Pipe) -> Plan {
        match &step.does {
            // `INLINE STATS`: the other is taken before.
            Does::Stats(of) => {
                self.carried.clear();
                pipe.order.clear();
                let again = plan.again();
                match self.inline_stats(plan, of, step.at) {
                    Some(made) => made,
                    None => self.stats_asked(step.at, of, again),
                }
            }
            Does::Grok(of) => self.grok(plan, step.at, of),
            Does::Fork(branches) => self.fork(plan, branches, pipe),
            Does::Join(of) => {
                pipe.most = None;
                self.lookup(plan, step.at, of, rest)
            }
            Does::Dedup if !self.env.open => {
                let mut columns: Vec<_> = self.env.columns.list().iter().map(|(_, c)| c).collect();
                columns.sort_unstable_by(|a, b| a.stored.cmp(&b.stored));
                let keys = columns
                    .iter()
                    .map(|c| Term::field(&c.stored, None))
                    .collect();
                plan.keep(
                    Limit::by(From::Engine, 1),
                    Keys::by(keys, MissingKey::Same),
                    Order::default(),
                )
            }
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
