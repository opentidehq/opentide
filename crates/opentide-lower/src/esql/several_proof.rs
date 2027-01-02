//! What a `FROM` of several parts gives: the rows of its indices and those that each of its
//! subqueries gives, where the parts know the columns alike.
//!
//! A subquery is a query of its own, so what is said of it is what
//! [`leads_by`](super::steps::leads_by) says of every query. The theorem is on the plan of
//! the whole `FROM`: see [`is_several`].
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Does, Pipeline, Source};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::World;
use vstd::prelude::*;

use super::columns_proof::{tidy, tidy_row};
use super::evaluated_proof::lemma_gives_more;
use super::expr::{Env, Lower};
use super::fits::{cols_of, extends};
use super::joined_proof::joined_may;
use super::meaning::Columns;
use super::sorted::Pipe;
use super::sorted_proof::turned;
use super::sources_proof::{events_ok, from_columns, from_may, is_plain, metadata_of, reads_well};
use super::staged::{How, gives, gives_so, is_read, singles};
use super::stages::{Flow, Told, all_rows, asked, of_subquery};
use super::steps::{
    Been, Start, all_ready, begins, by_of, is_begun, is_for, leads_by, led_by, plain_start, source_of,
    source_start,
};
use super::united::{cols_each, plans_each};
use super::united_proof::{
    Part, alike, cols_in, lemma_gives_alike, lemma_gives_union, lemma_tidy_alike, of_one_shape,
    one_of_each, rows_of_each, told_as,
};
use crate::form::{Plan, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, says_plan};

verus! {

/// How a subquery was lowered.
pub(super) ghost struct Run<'q> {
    /// The lowering before it.
    pub first: Lower<'q>,
    /// What was before each of its commands.
    pub been: Seq<Been<'q>>,
    /// The lowering after it.
    pub now: Lower<'q>,
    /// What is known of its rows.
    pub pipe: Pipe,
    /// Its plan.
    pub r: Json,
}

/// How the subqueries of a `FROM` were lowered, and the lowering behind them. Elasticsearch
/// takes no subquery in a subquery of a `FROM` ("Nested subqueries are not supported").
pub(super) ghost struct Joined<'q> {
    /// Each subquery.
    pub runs: Seq<Run<'q>>,
    /// The lowering behind all of them.
    pub after: Lower<'q>,
}

/// Whether a subquery starts with a `FROM` of indices or a `ROW`.
pub(super) open spec fn is_led(of: Pipeline) -> bool {
    of.steps@.len() > 0 && match of.steps@[0].does {
        Does::From(source) => is_plain(source),
        Does::Row(_) => true,
        _ => false,
    }
}

/// Whether a query may start a lowering that knows no column yet: with a `FROM` of indices, of
/// subqueries or of both, or with a `ROW`.
pub(super) open spec fn may_lead(of: Pipeline) -> bool {
    &&& of.steps@.len() > 0
    &&& match of.steps@[0].does {
        Does::From(source) => is_plain(source) || all_led(source),
        Does::Row(_) => true,
        _ => false,
    }
}

/// Whether each subquery of a `FROM` starts with a `FROM` of indices or a `ROW`.
pub(super) open spec fn all_led(of: Source) -> bool {
    forall|i: int| 0 <= i < of.subqueries@.len() ==> is_led(#[trigger] of.subqueries@[i])
}

/// Whether a query starts with a `FROM` that has subqueries.
pub(super) open spec fn is_joined(of: Pipeline) -> bool {
    of.steps@.len() > 0 && (of.steps@[0].does matches Does::From(source) && !is_plain(source))
}

/// The start of a query behind a `FROM` with subqueries: the rows of its parts in some order.
pub(super) open spec fn joined_start(
    first: Lower<'_>,
    most: Option<u32>,
    of: Pipeline,
    by: Joined<'_>,
) -> Start {
    let (source, ecs) = (source_of(of), first.env.ecs);
    Start {
        is_for: |t: Told|
            {
                &&& all_runs_ready(t, ecs, source, by.runs)
                &&& of_one_shape(cols_in(parts_of(t, ecs, source, by.runs)))
                &&& by.after.env.series == source.is_series
                // The rows of a `TS` are in no order that the engine gives them.
                &&& forall|i: int|
                    0 <= i < source.subqueries@.len() ==> !of_subquery(
                        t,
                        #[trigger] source.subqueries@[i],
                    ).newest
            },
        may: |t: Told, flags: Seq<bool>|
            |f: Flow|
                {
                    &&& in_line(first, source, by.runs)
                    &&& by.runs.len() == source.subqueries@.len()
                    &&& joined_may(
                        parts_of(t, ecs, source, by.runs),
                        cols_of(by.after.env),
                        source.is_series,
                    )(f)
                },
        cols: |t: Told, flags: Seq<bool>, cols: Columns| cols == cols_of(by.after.env),
        series: source.is_series,
        most,
        from: 1,
    }
}

/// Whether this is how a subquery was lowered.
pub(super) open spec fn ran(run: Run<'_>, of: Pipeline) -> bool {
    leads_by(
        run.first,
        source_start(run.first, None, of, by_of(run.been)),
        of.steps@,
        run.been,
        of.steps@.len(),
        run.now,
        run.pipe,
        run.r,
    )
}

/// The same of a subquery of a `FROM`, which has none itself.
pub(super) open spec fn ran_part(run: Run<'_>, of: Pipeline) -> bool {
    leads_by(
        run.first,
        plain_start(run.first, None, of),
        of.steps@,
        run.been,
        of.steps@.len(),
        run.now,
        run.pipe,
        run.r,
    )
}

/// Whether what the proof of each command of a subquery of a `FROM` asks holds.
pub(super) open spec fn run_ready(t: Told, run: Run<'_>, of: Pipeline) -> bool {
    all_ready(of_subquery(t, of), 1, of.steps@, run.been, of.steps@.len()) && is_for(
        of_subquery(t, of),
        run.first,
        plain_start(run.first, None, of),
    )
}

/// The same of a query that is run for its column, as `IN` does.
pub(super) open spec fn query_ready(t: Told, run: Run<'_>, of: Pipeline) -> bool {
    all_ready(of_subquery(t, of), 1, of.steps@, run.been, of.steps@.len()) && is_for(
        of_subquery(t, of),
        run.first,
        source_start(run.first, None, of, by_of(run.been)),
    )
}

/// What a subquery gives.
pub(super) open spec fn part_of(t: Told, run: Run<'_>, of: Pipeline) -> Part {
    part_from(t, run, of, plain_start(run.first, None, of))
}

/// What a query gives that is run for its column.
pub(super) open spec fn query_part(t: Told, run: Run<'_>, of: Pipeline) -> Part {
    part_from(t, run, of, source_start(run.first, None, of, by_of(run.been)))
}

/// What comes of the commands of a query behind `start`.
pub(super) open spec fn part_from(t: Told, run: Run<'_>, of: Pipeline, start: Start) -> Part {
    let own = of_subquery(t, of);
    Part {
        cols: cols_of(run.now.env),
        series: run.now.env.series,
        may: turned(
            run.pipe.turns(),
            led_by(begins(own, start, run.been), 1, own, of.steps@, run.been, of.steps@.len()),
        ),
    }
}

/// The parts of a `FROM`: its indices, where it names some, and its subqueries.
pub(super) open spec fn parts_of(t: Told, ecs: bool, of: Source, runs: Seq<Run<'_>>) -> Seq<Part> {
    main_part(t, ecs, of) + Seq::new(runs.len(), |i: int| part_of(t, runs[i], of.subqueries@[i]))
}

/// The part of its indices.
pub(super) open spec fn main_part(t: Told, ecs: bool, of: Source) -> Seq<Part> {
    if of.indices@.len() == 0 {
        Seq::empty()
    } else {
        seq![
            Part {
                cols: from_columns(metadata_of(of.metadata@), ecs),
                series: of.is_series,
                may: turned(Seq::empty(), from_may(t, of)),
            },
        ]
    }
}

/// Whether a `FROM` of several parts is one that is proved, in a lowering at its start:
/// each subquery starts with a `FROM` of indices or a `ROW`.
pub(super) open spec fn starts_several(l: Lower<'_>, of: Source) -> bool {
    &&& l.env.columns.0@.len() == 0
    &&& l.aggs is None
    &&& l.carried@.len() == 0
    &&& all_led(of)
}

/// Whether the subqueries were lowered one after the other, from `first` on.
pub(super) open spec fn in_line(first: Lower<'_>, of: Source, runs: Seq<Run<'_>>) -> bool {
    &&& runs.len() <= of.subqueries@.len()
    &&& forall|i: int|
        0 <= i < runs.len() ==> ran_part(#[trigger] runs[i], of.subqueries@[i]) && runs[i].first.text@
            == first.text@ && runs[i].first.s.named() == named_before(first, runs, i)
            && runs[i].first.names@ == first.names@ && runs[i].first.last_cut <= first.last_cut
            && is_begun(runs[i].first, of.subqueries@[i])
}

/// The plans that the session had before subquery `i`.
pub(super) open spec fn named_before(first: Lower<'_>, runs: Seq<Run<'_>>, i: int) -> Seq<
    (opentide_semantics::value::Text, Json),
> {
    if i <= 0 {
        first.s.named()
    } else {
        runs[i - 1].now.s.named()
    }
}

/// What is asked of an engine, so that the parts give what they say. The claim is of subqueries
/// that end in no `SORT`, whose order the rows keep behind the union (`branched`).
pub(super) open spec fn all_runs_ready(t: Told, ecs: bool, of: Source, runs: Seq<Run<'_>>) -> bool {
    &&& events_ok(t)
    &&& of.indices@.len() > 0 ==> reads_well(t, of, ecs)
    &&& forall|i: int|
        0 <= i < of.subqueries@.len() ==> run_ready(t, #[trigger] runs[i], of.subqueries@[i])
            && runs[i].pipe.turns().len() == 0
}

/// What the lowering of a `FROM` of several parts says: where the parts know the columns
/// alike, its plan gives the rows that each part gives, one part after the other, and its
/// columns are those of each part. With [`lemma_union_stands`] this is the union that
/// [`from_command`](super::stages::from_command) says, of the tables that the parts give.
///
/// [`lemma_union_stands`]: super::united_proof::lemma_union_stands
pub(super) open spec fn is_several(
    first: Lower<'_>,
    of: Source,
    runs: Seq<Run<'_>>,
    now: Lower<'_>,
    r: Json,
) -> bool {
    &&& in_line(first, of, runs)
    &&& runs.len() == of.subqueries@.len()
    &&& now.aggs is None
    &&& now.carried == first.carried
    &&& now.last_cut == first.last_cut
    &&& now.names == first.names
    &&& forall|t: Told| #[trigger]
        all_runs_ready(t, first.env.ecs, of, runs) && of_one_shape(
            cols_in(parts_of(t, first.env.ecs, of, runs)),
        ) ==> {
            let h = How { t, named: now.s.named() };
            let parts = parts_of(t, first.env.ecs, of, runs);
            &&& gives(r, h, cols_of(now.env), now.env.series, rows_of_each(parts))
            &&& forall|i: int|
                0 <= i < parts.len() ==> alike((#[trigger] parts[i]).cols, cols_of(now.env))
            &&& tidy(r, h, cols_of(now.env))
        }
}

/// The same, with what the lowering knows of the rows then: where no subquery ends in a `SORT`
/// whose order is open, it is what it knew before.
pub(super) open spec fn came_several(
    first: Lower<'_>,
    had: Pipe,
    of: Source,
    runs: Seq<Run<'_>>,
    now: Lower<'_>,
    pipe: Pipe,
    r: Json,
) -> bool {
    &&& is_several(first, of, runs, now, r)
    &&& pipe.most == had.most
    &&& (forall|i: int| 0 <= i < runs.len() ==> (#[trigger] runs[i]).pipe.turns().len() == 0)
        ==> pipe == had
}

/// Which way the rows of a `TS` are put, nothing in the frame reads.
proof fn lemma_newest(
    t: Told,
    of: Pipeline,
    named: Seq<(opentide_semantics::value::Text, Json)>,
    w: World,
)
    ensures
        is_read(How { t, named }, w) == is_read(How { t: of_subquery(t, of), named }, w),
        forall|cols: Columns, row: opentide_semantics::value::Record| #[trigger]
            asked(t, cols, row) == asked(of_subquery(t, of), cols, row),
{
    let (a, b) = (How { t, named }, How { t: of_subquery(t, of), named });
    assert(super::staged::stands_still(a, w) == super::staged::stands_still(b, w)) by {
        assert forall|i: int|
            super::staged::is_table(a, w, i) == #[trigger] super::staged::is_table(b, w, i) by {}
    }
}

/// What a query gives, said of the engine of the whole query, with the plans named since.
pub(super) proof fn lemma_query_given(t: Told, run: Run<'_>, of: Pipeline, more: How)
    requires
        ran(run, of),
        query_ready(t, run, of),
        more.t == t,
        run.now.s.named().is_prefix_of(more.named),
    ensures
        gives(
            run.r,
            more,
            query_part(t, run, of).cols,
            query_part(t, run, of).series,
            query_part(t, run, of).may,
        ),
        tidy(run.r, more, query_part(t, run, of).cols),
{
    let own = of_subquery(t, of);
    let part = query_part(t, run, of);
    let n = of.steps@.len();
    assert(all_ready(own, 1, of.steps@, run.been, n) && is_for(
        own,
        run.first,
        source_start(run.first, None, of, by_of(run.been)),
    ));
    let h = How { t: own, named: run.now.s.named() };
    let wide = How { t: own, named: more.named };
    assert(gives(run.r, h, part.cols, part.series, part.may));
    lemma_gives_more(run.r, h, wide, part.cols, part.series, part.may);
    assert forall|w: World| is_read(more, w) implies #[trigger] is_read(wide, w) by {
        lemma_newest(t, of, more.named, w);
    }
    assert(gives(run.r, more, part.cols, part.series, part.may)) by {
        reveal(gives);
        assert forall|
            p: opentide_semantics::module::Plan,
            w: World,
            at: opentide_semantics::env::Scope,
        |
            says_plan(run.r, p) && is_read(more, w) implies #[trigger] gives_so(
            p,
            more,
            w,
            at,
            part.cols,
            part.series,
            part.may,
        ) by {
            lemma_newest(t, of, more.named, w);
            assert(gives_so(p, wide, w, at, part.cols, part.series, part.may));
            let rows = opentide_semantics::meaning::table(w, p, at)->Ok_0;
            assert(singles(wide.t, part.cols, rows));
            assert forall|k: int| 0 <= k < rows.len() implies super::fits::singles_hold(
                asked(t, part.cols, (#[trigger] rows[k]).row),
            ) by {
                assert(asked(t, part.cols, rows[k].row) == asked(own, part.cols, rows[k].row));
            }
        }
    }
    super::steps::lemma_tidy_more(run.r, h, wide, part.cols);
    reveal(tidy);
}

/// The same of a subquery of a `FROM`.
proof fn lemma_part_given(t: Told, run: Run<'_>, of: Pipeline, more: How)
    requires
        ran_part(run, of),
        run_ready(t, run, of),
        is_led(of),
        more.t == t,
        run.now.s.named().is_prefix_of(more.named),
    ensures
        gives(
            run.r,
            more,
            part_of(t, run, of).cols,
            part_of(t, run, of).series,
            part_of(t, run, of).may,
        ),
        tidy(run.r, more, part_of(t, run, of).cols),
{
    assert(!is_joined(of));
    lemma_query_given(t, run, of, more);
}

/// The plans only grow from one subquery to the next.
proof fn lemma_line_grows(t: Told, first: Lower<'_>, of: Source, runs: Seq<Run<'_>>, i: int, j: int)
    requires
        in_line(first, of, runs),
        runs.len() == of.subqueries@.len(),
        forall|k: int|
            0 <= k < of.subqueries@.len() ==> run_ready(t, #[trigger] runs[k], of.subqueries@[k]),
        0 <= i <= j < runs.len(),
    ensures
        runs[i].now.s.named().is_prefix_of(runs[j].now.s.named()),
    decreases j - i,
{
    if i < j {
        lemma_line_grows(t, first, of, runs, i, j - 1);
        assert(run_ready(t, runs[j], of.subqueries@[j]));
        assert(ran_part(runs[j], of.subqueries@[j]));
        assert(extends(runs[j].first, runs[j].now));
        assert(runs[j].first.s.named() == runs[j - 1].now.s.named());
    } else {
        let all = runs[i].now.s.named();
        assert(all.subrange(0, all.len() as int) =~= all);
    }
}

/// Whether the inputs of a union are the parts of a `FROM`: its indices, where it names some,
/// and its subqueries.
pub(super) open spec fn are_parts(
    first: Lower<'_>,
    of: Source,
    runs: Seq<Run<'_>>,
    inputs: Seq<(Plan, Env)>,
) -> bool {
    let main = count_main(of);
    &&& inputs.len() == main + runs.len()
    &&& main == 1 ==> is_main(inputs[0], first, of)
    &&& forall|i: int|
        main <= i < inputs.len() ==> (#[trigger] inputs[i]).0.formal() == runs[i - main].r
            && inputs[i].1 == runs[i - main].now.env
}

/// How many parts its indices are.
pub(super) open spec fn count_main(of: Source) -> int {
    if of.indices@.len() > 0 {
        1
    } else {
        0
    }
}

/// What one part gives, in the session after all of them.
#[verifier::spinoff_prover]
proof fn lemma_one_part(
    t: Told,
    first: Lower<'_>,
    of: Source,
    runs: Seq<Run<'_>>,
    inputs: Seq<(Plan, Env)>,
    h: How,
    i: int,
)
    requires
        in_line(first, of, runs),
        runs.len() == of.subqueries@.len(),
        starts_several(first, of),
        are_parts(first, of, runs, inputs),
        all_runs_ready(t, first.env.ecs, of, runs),
        h.t == t,
        h.named == named_before(first, runs, runs.len() as int),
        0 <= i < inputs.len(),
    ensures
        ({
            let part = parts_of(t, first.env.ecs, of, runs)[i];
            &&& part.cols == cols_of(inputs[i].1)
            &&& part.series == inputs[i].1.series
            &&& gives(inputs[i].0.formal(), h, part.cols, part.series, part.may)
            &&& tidy(inputs[i].0.formal(), h, part.cols)
        }),
{
    let ecs = first.env.ecs;
    let parts = parts_of(t, ecs, of, runs);
    let main = count_main(of);
    assert(main_part(t, ecs, of).len() == main);
    if i < main {
        assert(is_main(inputs[0], first, of));
        assert(parts[0] == main_part(t, ecs, of)[0]);
        assert(reads_well(h.t, of, ecs));
    } else {
        let k = i - main;
        let sub = of.subqueries@[k];
        assert(inputs[i].1 == runs[k].now.env && inputs[i].0.formal() == runs[k].r);
        assert(parts[i] == part_of(t, runs[k], sub));
        assert(run_ready(t, runs[k], sub));
        assert(ran_part(runs[k], sub));
        assert(is_led(sub));
        lemma_line_grows(t, first, of, runs, k, runs.len() - 1);
        lemma_part_given(t, runs[k], sub, h);
    }
}

/// One part alone gives the rows of each part.
proof fn lemma_gives_only(r: Json, h: How, parts: Seq<Part>, cols: Columns)
    requires
        parts.len() == 1,
        alike(parts[0].cols, cols),
        gives(r, h, parts[0].cols, parts[0].series, parts[0].may),
    ensures
        gives(r, h, cols, parts[0].series, rows_of_each(parts)),
        tidy(r, h, parts[0].cols) ==> tidy(r, h, cols),
{
    let part = parts[0];
    lemma_gives_alike(r, h, part.cols, cols, part.series, part.may);
    let (had, whole) = (told_as(part.cols, part.may), rows_of_each(parts));
    assert forall|f: Flow|
        f.cols == cols && f.series == part.series && had(f) implies #[trigger] whole(f) by {
        let sub = Flow { cols: part.cols, ..f };
        let subs = seq![sub];
        assert(one_of_each(parts, subs));
        lemma_one_alone(sub);
    }
    super::sorted_proof::lemma_gives_weaker(r, h, cols, part.series, had, whole);
    if tidy(r, h, part.cols) {
        lemma_tidy_alike(r, h, part.cols, cols);
    }
}

/// The plan of a `FROM` of several parts, from the plans of the parts.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_is_several(
    first: Lower<'_>,
    of: Source,
    runs: Seq<Run<'_>>,
    inputs: Seq<(Plan, Env)>,
    now: Lower<'_>,
    r: Json,
)
    requires
        in_line(first, of, runs),
        runs.len() == of.subqueries@.len(),
        starts_several(first, of),
        now.s.named() == named_before(first, runs, runs.len() as int),
        are_parts(first, of, runs, inputs),
        now.env.series == exists|i: int| 0 <= i < inputs.len() && (#[trigger] inputs[i]).1.series,
        now.aggs is None,
        now.carried == first.carried,
        now.last_cut == first.last_cut,
        now.names == first.names,
        of_one_shape(cols_each(inputs)) ==> {
            &&& forall|i: int|
                0 <= i < inputs.len() ==> alike(#[trigger] cols_each(inputs)[i], cols_of(now.env))
            &&& inputs.len() == 1 ==> r == inputs[0].0.formal()
            &&& inputs.len() > 1 ==> is_node(
                r,
                "union"@,
                seq![("inputs"@, each(plans_each(inputs)))],
            )
        },
    ensures
        is_several(first, of, runs, now, r),
{
    hide(all_runs_ready);
    hide(are_parts);
    hide(in_line);
    hide(part_of);
    hide(alike);
    hide(starts_several);
    let ecs = first.env.ecs;
    let cols = cols_of(now.env);
    let plans = plans_each(inputs);
    assert(inputs.len() == count_main(of) + runs.len()) by {
        reveal(are_parts);
    }
    assert forall|t: Told| #[trigger]
        all_runs_ready(t, ecs, of, runs) && of_one_shape(
            cols_in(parts_of(t, ecs, of, runs)),
        ) implies {
        let h = How { t, named: now.s.named() };
        let parts = parts_of(t, ecs, of, runs);
        &&& gives(r, h, cols, now.env.series, rows_of_each(parts))
        &&& forall|i: int| 0 <= i < parts.len() ==> alike((#[trigger] parts[i]).cols, cols)
        &&& tidy(r, h, cols)
    } by {
        let h = How { t, named: now.s.named() };
        let parts = parts_of(t, ecs, of, runs);
        assert(parts.len() == inputs.len());
        assert forall|i: int| 0 <= i < parts.len() implies {
            &&& (#[trigger] parts[i]).cols == cols_of(inputs[i].1)
            &&& parts[i].series == inputs[i].1.series
            &&& gives(plans[i].formal(), h, parts[i].cols, parts[i].series, parts[i].may)
            &&& tidy(plans[i].formal(), h, parts[i].cols)
        } by {
            assert(plans[i] == inputs[i].0);
            lemma_one_part(t, first, of, runs, inputs, h, i);
        }
        assert(cols_each(inputs) =~= cols_in(parts)) by {
            assert forall|i: int| 0 <= i < parts.len() implies cols_each(inputs)[i] == cols_in(
                parts,
            )[i] by {
                assert(parts[i].cols == cols_of(inputs[i].1));
            }
        }
        assert forall|i: int| 0 <= i < parts.len() implies alike(
            (#[trigger] parts[i]).cols,
            cols,
        ) by {
            assert(cols_each(inputs)[i] == parts[i].cols);
        }
        assert(parts.len() > 0);
        if parts.len() == 1 {
            assert(plans[0] == inputs[0].0);
            assert(parts[0].series == inputs[0].1.series);
            lemma_gives_only(r, h, parts, cols);
        } else {
            lemma_gives_union(r, plans, h, parts, cols, now.env.series);
        }
    }
}

/// The rows of one table alone.
proof fn lemma_one_alone(f: Flow)
    ensures
        all_rows(seq![f]) == f.rows,
{
    let tables = seq![f].map_values(|p: Flow| p.rows);
    assert(tables =~= seq![f.rows]);
    tables.lemma_flatten_one_element();
}

/// Whether an input is the indices of a `FROM`, as the lowering reads them.
pub(super) open spec fn is_main(input: (Plan, Env), first: Lower<'_>, of: Source) -> bool {
    let cols = from_columns(metadata_of(of.metadata@), first.env.ecs);
    &&& cols_of(input.1) == cols
    &&& input.1.series == of.is_series
    &&& forall|h: How|
        #![trigger reads_well(h.t, of, first.env.ecs)]
        reads_well(h.t, of, first.env.ecs) ==> gives(
            input.0.formal(),
            h,
            cols,
            of.is_series,
            turned(Seq::empty(), from_may(h.t, of)),
        ) && tidy(input.0.formal(), h, cols)
}

} // verus!
