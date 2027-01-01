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
use super::meaning::Columns;
use super::sorted::Pipe;
use super::sorted_proof::turned;
use super::sources_proof::{events_ok, from_columns, from_may, is_indexed, metadata_of, says_ecs};
use super::staged::{How, gives, gives_so, is_read, singles};
use super::stages::{Flow, Told, all_rows, asked, of_subquery};
use super::steps::{Been, all_ready, is_for, is_neat, leads_by, led_by, source_of, starts};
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

/// Whether a subquery starts with a `FROM` of indices.
pub(super) open spec fn is_led(of: Pipeline) -> bool {
    of.steps@.len() > 0 && (of.steps@[0].does matches Does::From(source)
        && super::sources_proof::is_plain(source))
}

/// Whether this is how a subquery was lowered.
pub(super) open spec fn ran(run: Run<'_>, of: Pipeline) -> bool {
    leads_by(run.first, None, of, run.been, of.steps@.len(), run.now, run.pipe, run.r)
}

/// Whether what the proof of each command of a subquery asks holds.
pub(super) open spec fn run_ready(t: Told, run: Run<'_>, of: Pipeline) -> bool {
    all_ready(of_subquery(t, of), of.steps@, run.been, of.steps@.len()) && is_for(
        of_subquery(t, of),
        run.first,
        of,
        run.been,
    )
}

/// What a subquery gives.
pub(super) open spec fn part_of(t: Told, run: Run<'_>, of: Pipeline) -> Part {
    let own = of_subquery(t, of);
    Part {
        cols: cols_of(run.now.env),
        series: run.now.env.series,
        may: turned(
            run.pipe.turns(),
            led_by(from_may(own, source_of(of)), own, of.steps@, run.been, of.steps@.len()),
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

/// Whether a `FROM` of several parts is one that is proved, in a lowering at its start: its
/// metadata is what each event has, and each subquery starts with a `FROM` of indices.
pub(super) open spec fn starts_several(l: Lower<'_>, of: Source) -> bool {
    &&& l.env.columns.0@.len() == 0
    &&& l.aggs is None
    &&& l.carried@.len() == 0
    &&& has_plain_metadata(of)
    &&& forall|i: int| 0 <= i < of.subqueries@.len() ==> is_led(#[trigger] of.subqueries@[i])
}

/// Whether its metadata is what each event has.
pub(super) open spec fn has_plain_metadata(of: Source) -> bool {
    forall|j: int|
        0 <= j < of.metadata@.len() ==> super::sources_proof::plain_metadata(
            (#[trigger] of.metadata@[j])@,
        )
}

/// Whether the subqueries were lowered one after the other, from `first` on.
pub(super) open spec fn in_line(first: Lower<'_>, of: Source, runs: Seq<Run<'_>>) -> bool {
    &&& runs.len() <= of.subqueries@.len()
    &&& forall|i: int|
        0 <= i < runs.len() ==> ran(#[trigger] runs[i], of.subqueries@[i]) && runs[i].first.text@
            == first.text@ && runs[i].first.s.named() == named_before(first, runs, i)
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

/// What is asked of an engine, so that the parts give what they say.
pub(super) open spec fn all_runs_ready(t: Told, ecs: bool, of: Source, runs: Seq<Run<'_>>) -> bool {
    &&& events_ok(t)
    &&& of.indices@.len() > 0 ==> says_ecs(of, ecs)
    &&& forall|i: int|
        0 <= i < of.subqueries@.len() ==> run_ready(t, #[trigger] runs[i], of.subqueries@[i])
}

/// Whether no subquery has a `STATS`.
pub(super) open spec fn all_neat(of: Source) -> bool {
    forall|i: int|
        0 <= i < of.subqueries@.len() ==> is_neat(
            (#[trigger] of.subqueries@[i]).steps@,
            of.subqueries@[i].steps@.len() as int,
        )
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
    &&& forall|t: Told| #[trigger]
        all_runs_ready(t, first.env.ecs, of, runs) && of_one_shape(
            cols_in(parts_of(t, first.env.ecs, of, runs)),
        ) ==> {
            let h = How { t, named: now.s.named() };
            let parts = parts_of(t, first.env.ecs, of, runs);
            &&& gives(r, h, cols_of(now.env), now.env.series, rows_of_each(parts))
            &&& forall|i: int|
                0 <= i < parts.len() ==> alike((#[trigger] parts[i]).cols, cols_of(now.env))
            &&& all_neat(of) ==> tidy(r, h, cols_of(now.env))
        }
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

/// What a subquery gives, said of the engine of the whole query, with the plans named since.
proof fn lemma_part_given(t: Told, run: Run<'_>, of: Pipeline, more: How)
    requires
        ran(run, of),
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
        is_neat(of.steps@, of.steps@.len() as int) ==> tidy(run.r, more, part_of(t, run, of).cols),
{
    let own = of_subquery(t, of);
    let part = part_of(t, run, of);
    let n = of.steps@.len();
    assert(all_ready(own, of.steps@, run.been, n) && is_for(own, run.first, of, run.been));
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
    if is_neat(of.steps@, n as int) {
        super::steps::lemma_tidy_more(run.r, h, wide, part.cols);
        reveal(tidy);
    }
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
        assert(ran(runs[j], of.subqueries@[j]));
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
            &&& all_neat(of) ==> tidy(inputs[i].0.formal(), h, part.cols)
        }),
{
    let ecs = first.env.ecs;
    let parts = parts_of(t, ecs, of, runs);
    let main = count_main(of);
    assert(main_part(t, ecs, of).len() == main);
    if i < main {
        assert(is_main(inputs[0], first, of));
        assert(parts[0] == main_part(t, ecs, of)[0]);
        assert(events_ok(h.t));
    } else {
        let k = i - main;
        let sub = of.subqueries@[k];
        assert(inputs[i].1 == runs[k].now.env && inputs[i].0.formal() == runs[k].r);
        assert(parts[i] == part_of(t, runs[k], sub));
        assert(run_ready(t, runs[k], sub));
        assert(ran(runs[k], sub));
        assert(is_led(sub));
        lemma_line_grows(t, first, of, runs, k, runs.len() - 1);
        lemma_part_given(t, runs[k], sub, h);
        if all_neat(of) {
            assert(is_neat(sub.steps@, sub.steps@.len() as int));
        }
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
        &&& all_neat(of) ==> tidy(r, h, cols)
    } by {
        let h = How { t, named: now.s.named() };
        let parts = parts_of(t, ecs, of, runs);
        assert(parts.len() == inputs.len());
        assert forall|i: int| 0 <= i < parts.len() implies {
            &&& (#[trigger] parts[i]).cols == cols_of(inputs[i].1)
            &&& parts[i].series == inputs[i].1.series
            &&& gives(plans[i].formal(), h, parts[i].cols, parts[i].series, parts[i].may)
            &&& all_neat(of) ==> tidy(plans[i].formal(), h, parts[i].cols)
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
        #![trigger events_ok(h.t)]
        events_ok(h.t) && says_ecs(of, first.env.ecs) ==> gives(
            input.0.formal(),
            h,
            cols,
            of.is_series,
            turned(Seq::empty(), from_may(h.t, of)),
        ) && tidy(input.0.formal(), h, cols)
}

} // verus!
