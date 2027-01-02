//! What a query is proved to give, said of `stages` alone.
//!
//! The theorem of a whole query ([`answers`](super::whole::answers)) speaks of
//! [`led`](super::steps::led), which says of each command what the lowering makes of it. What a
//! query means is written in [`stages`](super::stages): [`step`], `run` and [`ended`]. Here the
//! first is shown to be the second, up to a loosening that is written out, command by command:
//! [`stepped`] is [`step`] with what may differ ([`came_so`]), [`run_so`] the steps one after
//! another, and [`query_so`] a whole query with its end. Nothing in those four knows the lowering
//! but for which columns of a join's index a later command names, and the `SORT`s that it leaves
//! out ([`is_left`]).
//!
//! [`lemma_led_step`] proves each command, [`lemma_started`] the source, [`lemma_run`] the
//! commands one after another, by induction over them, and [`lemma_cut_last`] the end. The
//! theorem is `whole::lemma_answers_meant`: a mistake in `led`, or in the cut at the end of a
//! query, is noticed there. Of a query with one `FORK` it is `whole::lemma_forked_meant`, where
//! the walks before the `FORK`, in each branch and behind it are runs of their own
//! ([`forked_so`]).
//!
//! The loosening stands between any two commands, so this does not say that one run of `stages`
//! gives the rows: each command is that of `stages`, of rows that look like those that the one
//! before it gives. That an expression gives the same of two rows that look alike would close it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Command, Does, Field, Pipeline, Query, Stats, Step};
use opentide_semantics::env::{Table, Tuple, is_order};
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

use super::chained_proof::{lemma_some_order, standing_same, stood};
use super::columns_proof::{
    apart, known_to, lemma_doubled_one, lemma_stored_kinds, row_stands, seen, stands_for,
};
use super::evaluated_proof::{cols_at, field_cols, field_row, field_step, field_tuple, named_by};
use super::expr::Lower;
use super::fits::{cols_of, named_type, said_single};
use super::flags_proof::flags_fit;
use super::forked::{
    Before, Branch, branch_asks, branch_start, fork_ready, fork_rel, forked_of, is_forked, kept_so,
    ran_branch, reorders, started_so,
};
use super::forked_proof::outs_of;
use super::joined_proof::{come_united, joined_may, put_so};
use super::looked::{is_look_of, names_of};
use super::looked_proof::looks_as;
use super::meaning::{Columns, single, stored, value};
use super::renamed_proof::lemma_put_at;
use super::several_proof::{
    Joined, Run, is_joined, is_led, joined_start, part_of, parts_of, ran_part, run_ready,
};
use super::sorted::last_cut;
use super::sorted_proof::{first_step, in_turn, turned};
use super::staged::then;
use super::stages::{
    Flow, Told, all_titled, asked, closed, ended, eval_command, evaled, fork_union, from_command,
    last_named, nothing, of_branch, of_events, of_subquery, put, rearranged, series_stats, step,
    taken_first, title, titles, without_hidden,
};
use super::stats_named;
use super::stats_over_proof::over_alike;
use super::stats_proof::alike_rows;
use super::stats_weighed_proof::{lemma_command_out, lemma_inline_out, written_out};
use super::steps::{
    Been, Parts, Start, Way, all_ready, as_known, begins, by_of, cols_go, computes, first_most,
    fork_branches, fork_start, forked_from, has_been, is_begun, is_for, is_left, is_ready,
    is_sayable, is_way, joined_so, leads_by, led, led_by, most_after, most_by, one_ready, pinned,
    plain_start, source_of, source_start, stirred,
};
use super::value::doubled;

verus! {

// What may differ -------------------------------------------------------------------------
/// Whether `got` looks like `meant`: as many rows in the same order, of the same events, and
/// each column that `got` knows reads the same and is of the same type; one that it does not
/// know is not there.
///
/// It gives up where a column is stored and, of a column that holds no list, that this is known.
/// Each column of `meant` is one that `got` knows, so a command may not forget one.
pub(super) open spec fn looks_like(meant: Flow, got: Flow) -> bool {
    &&& forall|name: Text| #[trigger]
        known_to(got.cols, name) ==> named_type(meant.cols, name) == named_type(got.cols, name) && (
        said_single(got.cols, name) ==> said_single(meant.cols, name))
    &&& forall|name: Text| #[trigger] known_to(meant.cols, name) ==> known_to(got.cols, name)
    &&& meant.series == got.series
    &&& meant.rows.len() == got.rows.len()
    &&& forall|i: int|
        0 <= i < meant.rows.len() ==> (#[trigger] meant.rows[i]).behind == got.rows[i].behind
            && row_stands(meant.cols, meant.rows[i].row, got.cols, got.rows[i].row)
}

/// The same of the groups of a `STATS`, that may come in any order, their keys as the plan
/// writes them.
pub(super) open spec fn grouped_like(t: Told, of: Stats, meant: Flow, got: Flow) -> bool {
    let keys = titles(t, last_named(t, of.by@));
    exists|made: Flow| #[trigger]
        stirred()(made, got) && (over_alike(made, meant, keys) || made.cols == meant.cols
            && made.series == meant.series && alike_rows(made.rows, meant.rows, keys))
}

/// The same rows in the same order, behind the same events, each of which reads the same in
/// every column: what an `INLINE STATS` gives.
pub(super) open spec fn inlined_like(meant: Flow, got: Flow) -> bool {
    &&& got.cols == meant.cols
    &&& got.series == meant.series
    &&& got.rows.len() == meant.rows.len()
    &&& forall|i: int|
        0 <= i < got.rows.len() ==> super::stats_over_proof::reads_alike(
            (#[trigger] got.rows[i]).row,
            meant.rows[i].row,
            Seq::empty(),
        ) && got.rows[i].behind == meant.rows[i].behind
}

/// Whether `got` may come of command `i` where `stages` says `meant`: the one place that says
/// what the theorem of a whole query gives up of each command.
///
/// - `WHERE`, `SORT`, `LIMIT`, `DEDUP` and `SAMPLE`: nothing.
/// - `FROM`, `KEEP`, `DROP`, `RENAME`, `MV_EXPAND`, `GROK`, `DISSECT`, `ENRICH` and the
///   others that set columns: [`looks_like`].
/// - `STATS`: the order of its groups ([`grouped_like`]).
/// - `INLINE STATS`: where in the row a column stands ([`inlined_like`]).
/// - `LOOKUP JOIN`: the columns of the index that no later command names
///   ([`looks_as`]).
pub(super) open spec fn came_so(
    t: Told,
    names: Seq<String>,
    steps: Seq<Step>,
    i: int,
    meant: Flow,
    got: Flow,
) -> bool {
    match steps[i].does {
        Does::Where(_) | Does::Sort(_) | Does::Limit(..) | Does::Dedup => got == meant,
        Does::Stats(of) => if of.is_inline {
            inlined_like(meant, got)
        } else {
            grouped_like(t, of, meant, got)
        },
        Does::Join(join) => exists|look: super::looked_proof::Looked|
            is_look_of(
                look,
                t.text,
                join,
                names_of(super::columns_proof::texts_in(names), steps.skip(i + 1)),
            ) && #[trigger] looks_as(look, meant, got),
        Does::Other(of) => if of.kind is Sample {
            got == meant
        } else {
            looks_like(meant, got)
        },
        _ => looks_like(meant, got),
    }
}

/// The first `n` fields of an `EVAL`, each an `EVAL` of its own, and after each what
/// [`looks_like`] gives up.
pub(super) open spec fn evaled_so(
    t: Told,
    fields: Seq<Field>,
    n: nat,
    before: Flow,
    got: Flow,
) -> bool
    decreases n,
{
    if n == 0 || n > fields.len() {
        got == before
    } else {
        exists|mid: Flow, meant: Flow|
            evaled_so(t, fields, (n - 1) as nat, before, mid) && #[trigger] eval_command(
                t,
                seq![fields[n - 1]],
                mid,
                meant,
            ) && looks_like(meant, got)
    }
}

/// The rows a `STATS` reads: those before it in an order of the engine's, without the columns
/// that the keys of a `SORT` are in.
pub(super) open spec fn in_some_order(had: Flow, before: Flow) -> bool {
    exists|found: Seq<int>| #[trigger]
        is_order(found, had.rows.len()) && before == (Flow {
            rows: in_turn(had.rows, found),
            ..had
        })
}

/// Where some commands start: before command `from`, with at most `most` rows, where that is known.
pub(super) ghost struct Since {
    /// The number of the first of them.
    pub from: nat,
    /// The most rows that come to it.
    pub most: Option<u32>,
}

/// The commands of a query behind its source.
pub(super) open spec fn behind_source(of: Pipeline) -> Since {
    Since { from: 1, most: first_most(None, of) }
}

/// The most rows that come to command `i`, where that is known. Of what a `FORK` gives it is not.
pub(super) open spec fn most_known(since: Since, steps: Seq<Step>, i: nat) -> Option<u32>
    decreases i,
{
    if i <= since.from {
        since.most
    } else if steps[i - 1].does is Fork {
        None
    } else {
        most_after(most_known(since, steps, (i - 1) as nat), steps[i - 1].does)
    }
}

/// Whether `SORT` `i` may be left out, as a later command does not read its order, or as no more
/// rows come to it than the last cut takes (`most`).
pub(super) open spec fn sort_unread(of: Pipeline, since: Since, i: nat, most: u32) -> bool {
    is_left(
        of.steps@[i as int].does,
        of.steps@.skip((i + 1) as int),
        most_known(since, of.steps@, i),
        most,
    )
}

/// Command `i` of a query behind its source, from `before` to `got`, as [`step`] says it up to
/// [`came_so`].
pub(super) open spec fn stepped(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    i: nat,
    most: u32,
    before: Flow,
    got: Flow,
) -> bool {
    match of.steps@[i as int].does {
        Does::Eval(fields) => evaled_so(t, fields@, fields@.len(), before, got),
        Does::Stats(stats) => exists|had: Flow, meant: Flow|
            (if stats.is_inline {
                had == before
            } else {
                in_some_order(had, before)
            }) && #[trigger] step(t, of, i as int, had, meant) && came_so(
                t,
                names,
                of.steps@,
                i as int,
                meant,
                got,
            ),
        _ => {
            ||| exists|meant: Flow| #[trigger]
                step(t, of, i as int, before, meant) && came_so(
                    t,
                    names,
                    of.steps@,
                    i as int,
                    meant,
                    got,
                )
            ||| sort_unread(of, since, i, most) && got.cols == before.cols && got.series
                == before.series && rearranged(before.rows, got.rows)
        },
    }
}

/// The source of a query: a `FROM` with subqueries puts together what each of them gives
/// ([`sub_ran`]) and the rows of its indices.
pub(super) open spec fn started(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    most: u32,
    got: Flow,
) -> bool {
    if is_joined(of) {
        exists|subs: Seq<Flow>, meant: Flow| #[trigger]
            joins_so(t, names, of, most, subs, meant) && looks_like(meant, got)
    } else {
        begun_so(t, of, got)
    }
}

/// Whether `meant` is what a `FROM` with subqueries puts together of the tables `subs`, one that
/// each subquery gives.
pub(super) open spec fn joins_so(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    most: u32,
    subs: Seq<Flow>,
    meant: Flow,
) -> bool {
    let source = source_of(of);
    &&& subs.len() == source.subqueries@.len()
    &&& forall|i: int|
        0 <= i < subs.len() ==> sub_ran(
            of_subquery(t, source.subqueries@[i]),
            names,
            source.subqueries@[i],
            most,
            #[trigger] subs[i],
        )
    &&& from_command(t, source, subs, meant)
}

/// What a subquery of a `FROM` gives, all its commands one after another, in some order.
pub(super) open spec fn sub_ran(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    most: u32,
    out: Flow,
) -> bool {
    exists|begun: Flow, last: Flow|
        {
            &&& begun_so(t, of, begun)
            &&& #[trigger] run_from(
                t,
                names,
                of,
                behind_source(of),
                of.steps@.len(),
                most,
                begun,
                last,
            )
            &&& in_some_order(out, last)
        }
}

/// A source without subqueries.
pub(super) open spec fn begun_so(t: Told, of: Pipeline, got: Flow) -> bool {
    match of.steps@[0].does {
        Does::Row(fields) => evaled_so(
            t,
            fields@,
            fields@.len(),
            Flow { rows: super::sources_proof::one_row(), ..nothing() },
            got,
        ),
        _ => exists|meant: Flow| #[trigger]
            step(t, of, 0, nothing(), meant) && looks_like(meant, got),
    }
}

/// The commands from `since` up to the first `n` of a pipeline, one after another.
pub(super) open spec fn run_from(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    n: nat,
    most: u32,
    begun: Flow,
    got: Flow,
) -> bool
    decreases n,
{
    if n <= since.from {
        got == begun
    } else {
        exists|before: Flow|
            run_from(t, names, of, since, (n - 1) as nat, most, begun, before)
                && #[trigger] stepped(t, names, of, since, (n - 1) as nat, most, before, got)
    }
}

/// What a branch of a `FORK` gives of the rows `had`, all its commands one after another: it
/// reads them in some order, and what it gives comes in some order.
pub(super) open spec fn branch_ran(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    most: u32,
    had: Flow,
    out: Flow,
) -> bool {
    exists|begun: Flow, last: Flow|
        {
            &&& in_some_order(had, begun)
            &&& #[trigger] run_from(
                t,
                names,
                of,
                Since { from: 0, most: None },
                of.steps@.len(),
                most,
                begun,
                last,
            )
            &&& in_some_order(out, last)
        }
}

/// The `FORK` at command `k`, from `before` to `got`, as [`step`] says it: each branch is run on
/// the one table before ([`branch_ran`]), and [`fork_union`] puts together what they give, up to
/// [`looks_like`] and the order of its rows.
pub(super) open spec fn forked_so(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    k: nat,
    most: u32,
    before: Flow,
    got: Flow,
) -> bool {
    let branches = fork_branches(of.steps@[k as int].does);
    exists|had: Flow, outs: Seq<Flow>, meant: Flow, stood: Flow|
        {
            &&& in_some_order(had, before)
            &&& outs.len() == branches.len()
            &&& forall|j: int|
                0 <= j < branches.len() ==> branch_ran(
                    of_branch(t, of, k as int),
                    names,
                    branches[j],
                    most,
                    had,
                    #[trigger] outs[j],
                )
            &&& #[trigger] fork_union(had, outs, meant)
            &&& #[trigger] looks_like(meant, stood)
            &&& #[trigger] stirred()(stood, got)
        }
}

/// Command `i` of a query behind its source: [`forked_so`] of a `FORK`, [`stepped`] of any other.
pub(super) open spec fn went(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    i: nat,
    most: u32,
    before: Flow,
    got: Flow,
) -> bool {
    if of.steps@[i as int].does is Fork {
        forked_so(t, names, of, i, most, before, got)
    } else {
        stepped(t, names, of, behind_source(of), i, most, before, got)
    }
}

/// The first `n` commands of a query, one after another.
pub(super) open spec fn run_so(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    n: nat,
    most: u32,
    got: Flow,
) -> bool
    decreases n,
{
    if n <= 1 {
        started(t, names, of, most, got)
    } else {
        exists|before: Flow|
            run_so(t, names, of, (n - 1) as nat, most, before) && #[trigger] went(
                t,
                names,
                of,
                (n - 1) as nat,
                most,
                before,
                got,
            )
    }
}

/// Whether a query, in the `context` of a rule, gives `got` once the module's own
/// columns are taken from it: [`query`](super::stages::query), of one without `SET`, with
/// [`run_so`] for its commands.
pub(super) open spec fn query_so(t: Told, of: Query, context: super::Context, got: Flow) -> bool {
    let most = last_cut(context, of.is_limited, series_stats(of.main.steps@));
    exists|last: Flow| #[trigger]
        run_so(t, of.names@, of.main, of.main.steps@.len(), most, last) && ended(
            t,
            of,
            put_by(context),
            last,
            Flow { rows: without_hidden(got.cols, got.rows), ..got },
        )
}

/// The `LIMIT` that a run puts after the query.
pub(super) open spec fn put_by(context: super::Context) -> Option<nat> {
    match context.limit {
        Some(n) => Some(n as nat),
        None => None,
    }
}

/// The first rows of what the commands give, as many as the last cut takes, end a query.
pub(super) proof fn lemma_ends(
    t: Told,
    of: Query,
    context: super::Context,
    most: u32,
    last: Flow,
    got: Flow,
)
    requires
        !t.newest,
        most == last_cut(context, of.is_limited, series_stats(of.main.steps@)),
        got == (Flow { rows: taken_first(last.rows, most as int), ..last }),
    ensures
        ended(
            t,
            of,
            put_by(context),
            last,
            Flow { rows: without_hidden(got.cols, got.rows), ..got },
        ),
{
    hide(series_stats);
    hide(without_hidden);
    hide(taken_first);
    hide(super::stages::first_cut);
    hide(super::stages::on_the_clock);
    hide(super::stages::newest_first);
    assert(super::stages::cut_at(of, put_by(context)) == most as int);
    assert(taken_first(last.rows, most as int) == got.rows);
}

// Each command ------------------------------------------------------------------------------
/// What stands for a flow looks like it.
proof fn lemma_stands_like(a: Flow, b: Flow)
    requires
        stands_for(a, b),
    ensures
        looks_like(a, b),
{
}

/// A field that the lowering sets is an `EVAL` of it.
#[verifier::spinoff_prover]
proof fn lemma_field_meant(t: Told, field: Field, flag: bool, before: Flow, got: Flow) -> (meant:
    Flow)
    requires
        apart(before.cols),
        title(t, field) is Some,
        flag ==> single(before.cols, field.value),
        standing_same(field_step(t, named_by(t, field), field.value, flag))(before, got),
    ensures
        eval_command(t, seq![field], before, meant),
        looks_like(meant, got),
        got.cols == field_cols(before.cols, named_by(t, field), field.value, flag),
{
    let (name, e, cols) = (named_by(t, field), field.value, before.cols);
    let fields = seq![field];
    let made = choose|made: Flow| #[trigger]
        field_step(t, name, e, flag)(before, made) && stands_for(made, got) && got.cols
            == made.cols;
    let meant = Flow {
        cols: evaled(t, fields, 1, cols, Seq::empty()).0,
        rows: before.rows.map_values(
            |r: Tuple| of_events(r, evaled(t, fields, fields.len(), cols, r.row).1),
        ),
        series: before.series,
    };
    reveal_with_fuel(evaled, 2);
    assert(fields[0] == field);
    let s = stored(cols, name);
    assert forall|i: int| 0 <= i < meant.rows.len() implies (#[trigger] meant.rows[i]).behind
        == got.rows[i].behind && row_stands(
        meant.cols,
        meant.rows[i].row,
        got.cols,
        got.rows[i].row,
    ) by {
        let row = before.rows[i].row;
        let v = value(asked(t, cols, row), e);
        assert(meant.rows[i].row == put(row, s, v));
        assert(made.rows[i] == field_tuple(t, cols, name, e)(before.rows[i]));
        assert(made.rows[i].row == field_row(t, cols, name, e, row));
        assert(made.rows[i].behind == got.rows[i].behind);
        assert forall|other: Text| #[trigger] known_to(got.cols, other) implies seen(
            meant.cols,
            meant.rows[i].row,
            other,
        ) == seen(got.cols, got.rows[i].row, other) by {
            assert(seen(made.cols, made.rows[i].row, other) == seen(
                got.cols,
                got.rows[i].row,
                other,
            ));
            lemma_put_at(row, s, v, stored(meant.cols, other));
            super::chained_proof::lemma_with_at(row, doubled(name), v, stored(made.cols, other));
            if other != name {
                assert(stored(meant.cols, other) == stored(cols, other));
                assert(stored(made.cols, other) == stored(cols, other));
                lemma_stored_kinds(cols, other);
                lemma_stored_kinds(cols, name);
                if stored(cols, other) == doubled(name) {
                    lemma_doubled_one(other, name);
                }
            }
        }
        assert forall|other: Text| !#[trigger] known_to(got.cols, other) implies value_at(
            got.rows[i].row,
            doubled(other),
        ) is Missing by {}
    }
    meant
}

/// The fields of an `EVAL` that the lowering sets are those of `stages`.
proof fn lemma_fields_meant(
    may: spec_fn(Flow) -> bool,
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    n: nat,
    got: Flow,
) -> (before: Flow)
    requires
        n <= fields.len(),
        apart(cols),
        forall|f: Flow| #[trigger] may(f) ==> f.cols == cols,
        all_titled(t, fields),
        flags_fit(t, cols, fields, flags),
        stood(may, t, fields, flags, n)(got),
    ensures
        may(before),
        evaled_so(t, fields, n, before, got),
        got.cols == cols_at(t, cols, fields, flags, n),
    decreases n,
{
    if n == 0 {
        got
    } else {
        let k = (n - 1) as nat;
        let prior = stood(may, t, fields, flags, k);
        let one = standing_same(
            field_step(t, named_by(t, fields[k as int]), fields[k as int].value, flags[k as int]),
        );
        let mid = choose|mid: Flow| #[trigger] prior(mid) && one(mid, got);
        let before = lemma_fields_meant(may, t, cols, fields, flags, k, mid);
        super::chained_proof::lemma_cols_apart(t, cols, fields, flags, k);
        let meant = lemma_field_meant(t, fields[k as int], flags[k as int], mid, got);
        before
    }
}

/// The facts that [`lemma_led_step`] needs of a command: what the lowering decides of it is
/// what the query says, and its flags are true.
pub(super) open spec fn decided(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    i: nat,
    most: u32,
    l: Lower<'_>,
    way: Way,
) -> bool {
    let does = of.steps@[i as int].does;
    &&& is_sayable(l, does)
    &&& l.text@ == t.text
    &&& apart(cols_of(l.env))
    &&& way.left ==> sort_unread(of, since, i, most)
    &&& joined_so(t.text, names, does, of.steps@.skip((i + 1) as int), way)
    &&& does matches Does::Stats(stats) ==> stats_named::kept_so(l.text@, stats, way.kept)
    &&& does matches Does::Eval(fields) ==> flags_fit(t, cols_of(l.env), fields@, way.flags)
    &&& does is Join ==> way.listed
}

/// Whether every field of an `EVAL` or a `ROW` has a name that is read.
pub(super) open spec fn titled(t: Told, does: Does) -> bool {
    match does {
        Does::Eval(fields) => all_titled(t, fields@),
        Does::Row(fields) => all_titled(t, fields@),
        _ => true,
    }
}

/// The keys and fields of a `STATS` that are lowered are those that `stages` reads, a
/// `WEIGHTED_AVG` of two columns written as a quotient of sums.
proof fn lemma_kept_named(t: Told, text: Text, of: Stats, kept: Stats)
    requires
        stats_named::kept_so(text, of, kept),
        t.text == text,
    ensures
        kept.by@ == last_named(t, of.by@),
        written_out(super::stages::given_fields(t, of.gives@, of.by@), kept.gives@),
{
    reveal(stats_named::kept_so);
}

/// What `led` allows of a `STATS` is one that `stages` gives, of rows in some order.
#[verifier::spinoff_prover]
proof fn lemma_stats_meant(
    may: spec_fn(Flow) -> bool,
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    i: nat,
    most: u32,
    l: Lower<'_>,
    way: Way,
    got: Flow,
) -> (before: Flow)
    requires
        i < of.steps@.len(),
        of.steps@[i as int].does matches Does::Stats(stats) && !stats.is_inline,
        decided(t, names, of, since, i, most, l, way),
        led(as_known(may, l), t, of.steps@[i as int], way)(got),
    ensures
        may(before),
        stepped(t, names, of, since, i, most, before, got),
{
    let stats = match of.steps@[i as int].does {
        Does::Stats(stats) => stats,
        _ => arbitrary(),
    };
    let known = as_known(may, l);
    let had_all = turned(way.turns, known);
    let one = if computes(way.kept) {
        super::stats_over_proof::over_step(t, way.kept)
    } else {
        super::stats_proof::stats_step(t, way.kept)
    };
    let mid = super::staged::then(had_all, one);
    assert(super::staged::then(mid, stirred())(got));
    let made = choose|made: Flow| #[trigger] mid(made) && stirred()(made, got);
    let had = choose|had: Flow| #[trigger] had_all(had) && one(had, made);
    let found = lemma_some_order(way.turns, had.rows);
    let before = Flow { rows: in_turn(had.rows, found), ..had };
    assert(known(before));
    assert(in_some_order(had, before));
    assert(t.text == l.text@);
    let by = last_named(t, stats.by@);
    let gives = super::stages::given_fields(t, stats.gives@, stats.by@);
    lemma_kept_named(t, l.text@, stats, way.kept);
    assert(all_titled(t, stats.by@)) by {
        assert forall|k: int| 0 <= k < stats.by@.len() implies title(
            t,
            #[trigger] stats.by@[k],
        ) is Some by {
            assert(super::stats_over_proof::named(t.text, stats.by@[k]) is Some);
        }
    }
    assert(all_titled(t, stats.gives@)) by {
        assert forall|k: int| 0 <= k < stats.gives@.len() implies title(
            t,
            #[trigger] stats.gives@[k],
        ) is Some by {
            assert(super::stats_over_proof::named(t.text, stats.gives@[k]) is Some);
        }
    }
    let keys = titles(t, by);
    let out = way.kept.gives@;
    let meant = if computes(way.kept) {
        choose|bare: Flow| #[trigger]
            super::stages::stats_command(t, by, out, had, bare) && over_alike(made, bare, keys)
    } else {
        choose|bare: Flow| #[trigger]
            super::stages::stats_command(t, by, out, had, bare) && made.cols == bare.cols
                && made.series == bare.series && alike_rows(made.rows, bare.rows, keys)
    };
    lemma_command_out(t, by, gives, out, had, meant);
    assert(super::stages::stats_command(t, by, gives, had, meant));
    assert(step(t, of, i as int, had, meant));
    assert(grouped_like(t, stats, meant, got));
    assert(came_so(t, names, of.steps@, i as int, meant, got));
    before
}

/// What `led` allows of an `INLINE STATS` is one that `stages` gives, of the rows in the order
/// they come.
#[verifier::spinoff_prover]
proof fn lemma_inline_meant(
    may: spec_fn(Flow) -> bool,
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    i: nat,
    most: u32,
    l: Lower<'_>,
    way: Way,
    got: Flow,
) -> (before: Flow)
    requires
        i < of.steps@.len(),
        of.steps@[i as int].does matches Does::Stats(stats) && stats.is_inline,
        decided(t, names, of, since, i, most, l, way),
        led(as_known(may, l), t, of.steps@[i as int], way)(got),
    ensures
        may(before),
        stepped(t, names, of, since, i, most, before, got),
{
    let stats = match of.steps@[i as int].does {
        Does::Stats(stats) => stats,
        _ => arbitrary(),
    };
    let known = as_known(may, l);
    let before = choose|before: Flow| #[trigger]
        known(before) && super::inline_proof::inline_step(t, way.kept)(before, got);
    lemma_kept_named(t, l.text@, stats, way.kept);
    assert(all_titled(t, stats.by@)) by {
        assert forall|k: int| 0 <= k < stats.by@.len() implies title(
            t,
            #[trigger] stats.by@[k],
        ) is Some by {
            assert(super::stats_over_proof::named(t.text, stats.by@[k]) is Some);
        }
    }
    assert(all_titled(t, stats.gives@)) by {
        assert forall|k: int| 0 <= k < stats.gives@.len() implies title(
            t,
            #[trigger] stats.gives@[k],
        ) is Some by {
            assert(super::stats_over_proof::named(t.text, stats.gives@[k]) is Some);
        }
    }
    let meant = choose|bare: Flow|
        {
            &&& #[trigger] super::stages::inline_command(
                t,
                way.kept.by@,
                way.kept.gives@,
                before,
                bare,
            )
            &&& got.cols == bare.cols
            &&& got.series == bare.series
            &&& got.rows.len() == bare.rows.len()
            &&& forall|i: int|
                0 <= i < got.rows.len() ==> super::stats_over_proof::reads_alike(
                    (#[trigger] got.rows[i]).row,
                    bare.rows[i].row,
                    Seq::empty(),
                ) && got.rows[i].behind == bare.rows[i].behind
        };
    lemma_inline_out(
        t,
        way.kept.by@,
        super::stages::given_fields(t, stats.gives@, stats.by@),
        way.kept.gives@,
        before,
        meant,
    );
    assert(step(t, of, i as int, before, meant));
    assert(inlined_like(meant, got));
    assert(came_so(t, names, of.steps@, i as int, meant, got));
    before
}

/// Each command: what [`led`] allows is what `stages` says of a table that may come before it,
/// up to [`came_so`]. `is_sayable` says which commands.
#[verifier::spinoff_prover]
proof fn lemma_led_step(
    may: spec_fn(Flow) -> bool,
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    i: nat,
    most: u32,
    l: Lower<'_>,
    way: Way,
    got: Flow,
) -> (before: Flow)
    requires
        i < of.steps@.len(),
        !t.newest,
        titled(t, of.steps@[i as int].does),
        decided(t, names, of, since, i, most, l, way),
        led(as_known(may, l), t, of.steps@[i as int], way)(got),
    ensures
        may(before),
        stepped(t, names, of, since, i, most, before, got),
{
    hide(looks_like);
    hide(apart);
    hide(sort_unread);
    let now = of.steps@[i as int];
    let known = as_known(may, l);
    match now.does {
        Does::Stats(stats) => if stats.is_inline {
            lemma_inline_meant(may, t, names, of, since, i, most, l, way, got)
        } else {
            lemma_stats_meant(may, t, names, of, since, i, most, l, way, got)
        },
        Does::Eval(fields) => lemma_fields_meant(
            known,
            t,
            cols_of(l.env),
            fields@,
            way.flags,
            fields@.len(),
            got,
        ),
        Does::Where(c) => {
            let before = choose|before: Flow| #[trigger]
                known(before) && super::staged::where_step(t, c)(before, got);
            assert(step(t, of, i as int, before, got));
            before
        },
        Does::Limit(c, keys) => {
            let before = if keys@.len() == 0 {
                assert(keys@ =~= Seq::empty());
                choose|before: Flow| #[trigger]
                    known(before) && super::sorted_proof::limit_step(t, c)(before, got)
            } else {
                choose|before: Flow| #[trigger]
                    known(before) && super::limited_proof::limit_by_step(t, c, keys@)(before, got)
            };
            assert(step(t, of, i as int, before, got));
            before
        },
        Does::Dedup => {
            let before = choose|before: Flow| #[trigger]
                known(before) && super::dedup::dedup_step()(before, got);
            assert(step(t, of, i as int, before, got));
            before
        },
        Does::Sort(keys) => {
            if way.left {
                choose|before: Flow| #[trigger]
                    known(before) && super::sorts_proof::mixed_step()(before, got)
            } else {
                let before = choose|before: Flow| #[trigger]
                    known(before) && super::turned_proof::sort_step(t, keys@)(before, got);
                assert(step(t, of, i as int, before, got));
                before
            }
        },
        Does::Keep(ps) => lemma_standing_step(
            known,
            super::columns_proof::project_step(ps@, true),
            t,
            names,
            of,
            since,
            i,
            most,
            got,
        ),
        Does::Drop(ps) => lemma_standing_step(
            known,
            super::columns_proof::project_step(ps@, false),
            t,
            names,
            of,
            since,
            i,
            most,
            got,
        ),
        Does::Rename(rs) => lemma_standing_step(
            known,
            super::renamed_proof::rename_step(super::columns::stages_clauses(rs@)),
            t,
            names,
            of,
            since,
            i,
            most,
            got,
        ),
        Does::Expand(e) => lemma_standing_step(
            known,
            super::expanded_proof::expand_step(super::meaning::column_name(e)->0),
            t,
            names,
            of,
            since,
            i,
            most,
            got,
        ),
        Does::Join(join) => {
            let before = choose|before: Flow| #[trigger]
                known(before) && super::looked_proof::lookup_step(t, way.look)(before, got);
            let meant = choose|meant: Flow| #[trigger]
                super::stages::lookup_command(t, way.look.index, way.look.on, before, meant)
                    && looks_as(way.look, meant, got);
            let lookup = join.lookup->0;
            assert(super::columns_proof::texts_in(lookup.on@) =~= lookup.on@.map_values(
                |s: String| s@,
            ));
            assert(step(t, of, i as int, before, meant));
            assert(came_so(t, names, of.steps@, i as int, meant, got));
            before
        },
        Does::Other(o) => if super::asked_proof::sets_columns(o) {
            assert forall|a: Flow, b: Flow| #[trigger]
                super::asked_proof::other_step(t, now.at, o)(a, b) implies step(
                t,
                of,
                i as int,
                a,
                b,
            ) by {
                let said = |r: Record|
                    super::stages::of_one_row(t, a.cols, o.name@, now.at, o.parts@, r);
                assert(super::asked_proof::told_of(t, a.cols, now.at, o) =~= said);
            }
            lemma_standing_step(
                known,
                super::asked_proof::other_step(t, now.at, o),
                t,
                names,
                of,
                since,
                i,
                most,
                got,
            )
        } else {
            let before = choose|before: Flow| #[trigger]
                known(before) && super::asked_proof::sample_step()(before, got);
            assert(step(t, of, i as int, before, got));
            before
        },
        Does::Grok(o) => {
            let one = if super::others::is_read_here(o) {
                super::grok_proof::groks_step(t, o)
            } else {
                super::asked_proof::grok_step(t, now.at, o)
            };
            assert forall|a: Flow, b: Flow| #[trigger] one(a, b) implies step(
                t,
                of,
                i as int,
                a,
                b,
            ) by {}
            lemma_standing_step(known, one, t, names, of, since, i, most, got)
        },
        _ => got,
    }
}

/// A command that is proved up to what stands for its rows.
proof fn lemma_standing_step(
    known: spec_fn(Flow) -> bool,
    one: spec_fn(Flow, Flow) -> bool,
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    i: nat,
    most: u32,
    got: Flow,
) -> (before: Flow)
    requires
        ({
            let does = of.steps@[i as int].does;
            does is Keep || does is Drop || does is Rename || does is Expand || does is Grok || (
            does matches Does::Other(o) && !(o.kind is Sample))
        }),
        forall|a: Flow, b: Flow| #[trigger] one(a, b) ==> step(t, of, i as int, a, b),
        super::staged::then(known, super::columns_proof::standing(one))(got),
    ensures
        known(before),
        stepped(t, names, of, since, i, most, before, got),
{
    let before = choose|before: Flow| #[trigger]
        known(before) && super::columns_proof::standing(one)(before, got);
    let meant = choose|meant: Flow| #[trigger] one(before, meant) && stands_for(meant, got);
    lemma_stands_like(meant, got);
    assert(step(t, of, i as int, before, meant));
    assert(came_so(t, names, of.steps@, i as int, meant, got));
    before
}

// The commands, one after another --------------------------------------------------------
/// A source without subqueries gives what `stages` says of it.
proof fn lemma_begun(
    first: Lower<'_>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    got: Flow,
)
    requires
        is_begun(first, of),
        !is_joined(of),
        is_for(t, first, plain_start(first, None, of)),
        pinned(t, plain_start(first, None, of), of.steps@, been, 1, cols),
        begins(t, plain_start(first, None, of), been)(got),
    ensures
        begun_so(t, of, got),
{
    hide(looks_like);
    hide(stands_for);
    let start = plain_start(first, None, of);
    match of.steps@[0].does {
        Does::Row(fields) => {
            super::sources_proof::lemma_empty_apart();
            let flags = super::steps::start_flags(start, been);
            let begun = lemma_fields_meant(
                super::sources_proof::row_start(),
                t,
                closed(Map::empty()),
                fields@,
                flags,
                fields@.len(),
                got,
            );
            assert(begun == Flow { rows: super::sources_proof::one_row(), ..nothing() });
        },
        Does::From(source) => {
            let meant = choose|meant: Flow| #[trigger]
                super::stages::from_command(t, source, Seq::empty(), meant) && stands_for(
                    meant,
                    got,
                );
            lemma_stands_like(meant, got);
            let subs: Seq<Flow> = Seq::empty();
            assert(subs.len() == source.subqueries@.len());
            assert(step(t, of, 0, nothing(), meant));
        },
        _ => {},
    }
}

/// A `SORT` that is left out for a last cut is so for a greater one.
proof fn lemma_left_more(rest: Seq<Step>, most: Option<u32>, a: u32, b: u32)
    requires
        a <= b,
        super::sorts_proof::sort_left(rest, most, a),
    ensures
        super::sorts_proof::sort_left(rest, most, b),
    decreases rest.len(),
{
    hide(super::sorts_proof::branch_reads);
    hide(super::sorts_proof::times);
    hide(super::sorts_proof::some_reach_end);
    reveal(super::sorts_proof::sort_left);
    if rest.len() > 0 {
        match rest[0].does {
            Does::Limit(..) | Does::Expand(_) | Does::Sort(_) | Does::Join(_) => {},
            Does::Stats(of) if !of.is_inline => {},
            Does::Fork(branches) => if super::sorts_proof::some_reach_end(branches@) {
                lemma_left_more(
                    rest.skip(1),
                    super::sorts_proof::times(most, branches@.len()),
                    a,
                    b,
                );
            },
            _ => lemma_left_more(rest.skip(1), most, a, b),
        }
    }
}

/// What holds before command `i` of a walk whose commands are ready.
proof fn lemma_stood_by(
    first: Lower<'_>,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    t: Told,
    i: nat,
)
    requires
        i < steps.len(),
        is_for(t, first, start),
        all_ready(t, start.from, steps, been, i),
        has_been(first, start, steps, been, i),
    ensures
        been[i as int].l.text@ == first.text@,
        apart(cols_of(been[i as int].l.env)),
        pinned(t, start, steps, been, i, cols_of(been[i as int].l.env)),
        is_sayable(been[i as int].l, steps[i as int].does) ==> is_way(
            first,
            start,
            steps,
            been[i as int],
            i,
        ),
{
    hide(is_way);
    hide(pinned);
    hide(led_by);
    hide(all_ready);
    hide(is_for);
    hide(is_sayable);
    hide(apart);
    hide(begins);
    hide(super::steps::is_serial);
    hide(super::steps::is_steady);
    hide(super::fits::extends);
    reveal(super::columns_proof::tidy);
}

/// Commands that are ready are so up to any of them, and that one is.
proof fn lemma_ready_to(t: Told, from: nat, steps: Seq<Step>, been: Seq<Been<'_>>, i: nat, n: nat)
    requires
        from <= i < n,
        all_ready(t, from, steps, been, n),
    ensures
        all_ready(t, from, steps, been, i),
        one_ready(t, steps, been[i as int], i as int),
{
    hide(one_ready);
    assert(one_ready(t, steps, been[i as int], i as int));
}

/// A command that is ready is one that is proved, the fields it sets have names, and a join
/// lists its columns.
proof fn lemma_ready_says(t: Told, steps: Seq<Step>, one: Been<'_>, i: int)
    requires
        one_ready(t, steps, one, i),
        !(steps[i].does is Row),
    ensures
        is_sayable(one.l, steps[i].does),
        titled(t, steps[i].does),
        steps[i].does is Join ==> one.way.listed,
{
    hide(is_sayable);
    hide(all_titled);
}

/// The columns that an `EVAL` leaves are those of its flags.
proof fn lemma_go_flags(t: Told, l: Lower<'_>, step: Step, way: Way, after: Columns)
    requires
        cols_go(t, step, way, cols_of(l.env), after),
    ensures
        step.does matches Does::Eval(fields) ==> flags_fit(t, cols_of(l.env), fields@, way.flags),
{
    hide(flags_fit);
}

/// A command that is ready is one that is proved.
proof fn lemma_ready_sayable(t: Told, steps: Seq<Step>, one: Been<'_>, i: int)
    requires
        one_ready(t, steps, one, i),
    ensures
        is_sayable(one.l, steps[i].does),
{
    hide(is_sayable);
    hide(is_ready);
}

/// Before the first command the theorem speaks of what the source gives.
proof fn lemma_led_first(
    start: spec_fn(Flow) -> bool,
    t: Told,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    got: Flow,
)
    requires
        led_by(start, 1, t, steps, been, 1)(got),
    ensures
        start(got),
{
}

/// Where a walk starts, as [`sort_unread`] asks.
pub(super) open spec fn since_of(start: Start) -> Since {
    Since { from: start.from, most: start.most }
}

/// Where no `FORK` comes between, the lowering knows of as many rows as [`most_known`].
proof fn lemma_most_known(since: Since, steps: Seq<Step>, i: nat)
    requires
        since.from <= i,
        forall|j: int| since.from <= j < i ==> !((#[trigger] steps[j]).does is Fork),
    ensures
        most_known(since, steps, i) == most_by(since.most, since.from, steps, i),
    decreases i,
{
    hide(most_after);
    if i > since.from {
        lemma_most_known(since, steps, (i - 1) as nat);
        assert(!(steps[i - 1].does is Fork));
    }
}

/// Of what comes before a `FORK` nothing is known behind it.
proof fn lemma_most_behind(since: Since, steps: Seq<Step>, k: nat, i: nat)
    requires
        since.from <= k < i,
        steps[k as int].does is Fork,
    ensures
        most_known(since, steps, i) == most_known(Since { from: k + 1, most: None }, steps, i),
    decreases i,
{
    hide(most_after);
    if i > k + 1 {
        lemma_most_behind(since, steps, k, (i - 1) as nat);
    }
}

/// No command that is ready is a `FORK`.
proof fn lemma_no_fork(t: Told, from: nat, steps: Seq<Step>, been: Seq<Been<'_>>, n: nat)
    requires
        all_ready(t, from, steps, been, n),
    ensures
        forall|j: int| from <= j < n ==> !((#[trigger] steps[j]).does is Fork),
{
    hide(is_ready);
    assert forall|j: int| from <= j < n implies !((#[trigger] steps[j]).does is Fork) by {
        assert(one_ready(t, steps, been[j], j));
    }
}

/// What the lowering decides of a `SORT` that it leaves out is what the query says.
proof fn lemma_way_left(
    first: Lower<'_>,
    start: Start,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cut: u32,
    i: nat,
)
    requires
        first.last_cut <= cut,
        start.from <= i,
        all_ready(t, start.from, of.steps@, been, i),
        is_way(first, start, of.steps@, been[i as int], i),
    ensures
        been[i as int].way.left ==> sort_unread(of, since_of(start), i, cut),
{
    hide(joined_so);
    hide(super::steps::inlined_so);
    hide(most_by);
    hide(most_known);
    hide(all_ready);
    hide(super::sorts_proof::sort_left);
    hide(stats_named::kept_so);
    lemma_no_fork(t, start.from, of.steps@, been, i);
    lemma_most_known(since_of(start), of.steps@, i);
    if been[i as int].way.left {
        lemma_left_more(
            of.steps@.skip((i + 1) as int),
            most_by(start.most, start.from, of.steps@, i),
            first.last_cut,
            cut,
        );
    }
}

/// What the lowering decides of a join and of a `STATS` is what the query says.
proof fn lemma_way_read(first: Lower<'_>, start: Start, steps: Seq<Step>, one: Been<'_>, i: nat)
    requires
        is_way(first, start, steps, one, i),
    ensures
        joined_so(
            first.text@,
            first.names@,
            steps[i as int].does,
            steps.skip((i + 1) as int),
            one.way,
        ),
        steps[i as int].does matches Does::Stats(stats) ==> stats_named::kept_so(
            first.text@,
            stats,
            one.way.kept,
        ),
{
    hide(joined_so);
    hide(super::steps::inlined_so);
    hide(most_by);
    hide(is_left);
    hide(stats_named::kept_so);
}

/// What the lowering decides of command `i` is what the query says, where the commands up to it
/// are ready.
proof fn lemma_decided(
    first: Lower<'_>,
    start: Start,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    after: Columns,
    cut: u32,
    i: nat,
)
    requires
        first.last_cut <= cut,
        t.text == first.text@,
        start.from <= i < of.steps@.len(),
        !(of.steps@[i as int].does is Row),
        all_ready(t, start.from, of.steps@, been, i),
        one_ready(t, of.steps@, been[i as int], i as int),
        been[i as int].l.text@ == first.text@,
        apart(cols_of(been[i as int].l.env)),
        is_way(first, start, of.steps@, been[i as int], i),
        cols_go(t, of.steps@[i as int], been[i as int].way, cols_of(been[i as int].l.env), after),
    ensures
        decided(t, first.names@, of, since_of(start), i, cut, been[i as int].l, been[i as int].way),
        titled(t, of.steps@[i as int].does),
{
    hide(is_way);
    hide(one_ready);
    hide(all_ready);
    hide(is_sayable);
    hide(joined_so);
    hide(apart);
    hide(flags_fit);
    hide(sort_unread);
    hide(cols_go);
    hide(titled);
    hide(stats_named::kept_so);
    hide(most_known);
    hide(since_of);
    let one = been[i as int];
    lemma_ready_says(t, of.steps@, one, i as int);
    lemma_way_left(first, start, of, been, t, cut, i);
    lemma_way_read(first, start, of.steps@, one, i);
    lemma_go_flags(t, one.l, of.steps@[i as int], one.way, after);
}

/// What the theorem speaks of after `n` commands is what it says of the last of them.
proof fn lemma_led_last(
    begun: spec_fn(Flow) -> bool,
    from: nat,
    t: Told,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
    got: Flow,
)
    requires
        from < n,
        led_by(begun, from, t, steps, been, n)(got),
    ensures
        led(
            as_known(led_by(begun, from, t, steps, been, (n - 1) as nat), been[n - 1].l),
            t,
            steps[n - 1],
            been[n - 1].way,
        )(got),
{
    hide(led);
    hide(as_known);
}

/// The columns after a command are those that it leaves.
proof fn lemma_pinned_last(
    t: Told,
    start: Start,
    steps: Seq<Step>,
    been: Seq<Been<'_>>,
    n: nat,
    cols: Columns,
)
    requires
        start.from < n,
        pinned(t, start, steps, been, n, cols),
    ensures
        cols_go(t, steps[n - 1], been[n - 1].way, cols_of(been[n - 1].l.env), cols),
{
    hide(cols_go);
}

/// What the theorem of a whole query asks of a walk over its first `n` commands, for an engine
/// and a text that it speaks of: each command is ready, and the lowering before each is as
/// [`has_been`] says.
pub(super) open spec fn walks(
    first: Lower<'_>,
    start: Start,
    of: Pipeline,
    been: Seq<Been<'_>>,
    n: nat,
    t: Told,
    cut: u32,
) -> bool {
    &&& n <= of.steps@.len()
    &&& !t.newest
    &&& first.last_cut <= cut
    &&& is_for(t, first, start)
    &&& all_ready(t, start.from, of.steps@, been, n)
    &&& forall|i: nat| start.from <= i < n ==> #[trigger] has_been(first, start, of.steps@, been, i)
}

/// What holds of command `i` of such a walk.
proof fn lemma_walked(
    first: Lower<'_>,
    start: Start,
    of: Pipeline,
    been: Seq<Been<'_>>,
    n: nat,
    t: Told,
    cut: u32,
    i: nat,
)
    requires
        walks(first, start, of, been, n, t, cut),
        start.from <= i < n,
    ensures
        i < of.steps@.len(),
        !t.newest,
        first.last_cut <= cut,
        t.text == first.text@,
        all_ready(t, start.from, of.steps@, been, i),
        one_ready(t, of.steps@, been[i as int], i as int),
        been[i as int].l.text@ == first.text@,
        apart(cols_of(been[i as int].l.env)),
        pinned(t, start, of.steps@, been, i, cols_of(been[i as int].l.env)),
        is_way(first, start, of.steps@, been[i as int], i),
{
    hide(is_sayable);
    hide(one_ready);
    hide(has_been);
    hide(all_ready);
    hide(is_way);
    hide(is_for);
    hide(pinned);
    hide(apart);
    assert(t.text == first.text@) by {
        reveal(is_for);
    }
    assert(has_been(first, start, of.steps@, been, i));
    lemma_ready_to(t, start.from, of.steps@, been, i, n);
    lemma_ready_sayable(t, of.steps@, been[i as int], i as int);
    lemma_stood_by(first, start, of.steps@, been, t, i);
}

/// A row that the theorem speaks of after command `i` is one that `stages` gives of a table that
/// it speaks of before it, up to [`came_so`].
proof fn lemma_last_step(
    first: Lower<'_>,
    start: Start,
    begun: spec_fn(Flow) -> bool,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    cut: u32,
    i: nat,
    got: Flow,
) -> (before: Flow)
    requires
        !t.newest,
        first.last_cut <= cut,
        t.text == first.text@,
        start.from <= i < of.steps@.len(),
        all_ready(t, start.from, of.steps@, been, i),
        one_ready(t, of.steps@, been[i as int], i as int),
        been[i as int].l.text@ == first.text@,
        apart(cols_of(been[i as int].l.env)),
        is_way(first, start, of.steps@, been[i as int], i),
        cols_go(t, of.steps@[i as int], been[i as int].way, cols_of(been[i as int].l.env), cols),
        led_by(begun, start.from, t, of.steps@, been, i + 1)(got),
    ensures
        led_by(begun, start.from, t, of.steps@, been, i)(before),
        stepped(t, first.names@, of, since_of(start), i, cut, before, got),
{
    hide(stepped);
    hide(all_ready);
    hide(is_ready);
    hide(one_ready);
    hide(led);
    hide(led_by);
    hide(decided);
    hide(titled);
    hide(is_way);
    hide(cols_go);
    hide(apart);
    hide(since_of);
    hide(is_sayable);
    let one = been[i as int];
    lemma_not_row(t, of.steps@, one, i as int);
    lemma_decided(first, start, of, been, t, cols, cut, i);
    lemma_led_last(begun, start.from, t, of.steps@, been, i + 1, got);
    let had = led_by(begun, start.from, t, of.steps@, been, i);
    lemma_led_step(had, t, first.names@, of, since_of(start), i, cut, one.l, one.way, got)
}

/// No command that is ready is a `ROW`.
proof fn lemma_not_row(t: Told, steps: Seq<Step>, one: Been<'_>, i: int)
    requires
        one_ready(t, steps, one, i),
    ensures
        !(steps[i].does is Row),
{
    hide(is_ready);
}

/// From what the theorem speaks of after `n` commands to what it speaks of before the last of
/// them: the one is what `stages` gives of the other, up to [`came_so`].
proof fn lemma_run_back(
    first: Lower<'_>,
    start: Start,
    begun: spec_fn(Flow) -> bool,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    cut: u32,
    n: nat,
    got: Flow,
) -> (before: Flow)
    requires
        walks(first, start, of, been, n, t, cut),
        start.from < n,
        pinned(t, start, of.steps@, been, n, cols),
        led_by(begun, start.from, t, of.steps@, been, n)(got),
    ensures
        pinned(t, start, of.steps@, been, (n - 1) as nat, cols_of(been[n - 1].l.env)),
        led_by(begun, start.from, t, of.steps@, been, (n - 1) as nat)(before),
        stepped(t, first.names@, of, since_of(start), (n - 1) as nat, cut, before, got),
{
    hide(walks);
    hide(stepped);
    hide(one_ready);
    hide(all_ready);
    hide(is_way);
    hide(pinned);
    hide(led_by);
    hide(cols_go);
    hide(since_of);
    hide(apart);
    let i = (n - 1) as nat;
    lemma_walked(first, start, of, been, n, t, cut, i);
    lemma_pinned_last(t, start, of.steps@, been, n, cols);
    lemma_last_step(first, start, begun, of, been, t, cols, cut, i, got)
}

/// A walk over fewer commands is one.
proof fn lemma_walks_less(
    first: Lower<'_>,
    start: Start,
    of: Pipeline,
    been: Seq<Been<'_>>,
    n: nat,
    t: Told,
    cut: u32,
)
    requires
        0 < n,
        walks(first, start, of, been, n, t, cut),
    ensures
        walks(first, start, of, been, (n - 1) as nat, t, cut),
{
    hide(one_ready);
    hide(has_been);
    hide(is_for);
}

/// What the theorem speaks of after the first `n` commands is what `stages` says of them one
/// after another from where the walk starts, up to [`came_so`].
///
/// `cols` are the columns after them, and `cut` is the last cut: the lowering leaves out a
/// `SORT` for no greater one.
proof fn lemma_ran(
    first: Lower<'_>,
    start: Start,
    begun: spec_fn(Flow) -> bool,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    cut: u32,
    n: nat,
    got: Flow,
) -> (base: Flow)
    requires
        walks(first, start, of, been, n, t, cut),
        start.from <= n,
        pinned(t, start, of.steps@, been, n, cols),
        led_by(begun, start.from, t, of.steps@, been, n)(got),
    ensures
        begun(base),
        run_from(t, first.names@, of, since_of(start), n, cut, base, got),
    decreases n,
{
    hide(walks);
    hide(stepped);
    hide(pinned);
    hide(led_by);
    if n <= start.from {
        reveal_with_fuel(led_by, 1);
        got
    } else {
        let i = (n - 1) as nat;
        let before = lemma_run_back(first, start, begun, of, been, t, cols, cut, n, got);
        lemma_walks_less(first, start, of, been, n, t, cut);
        lemma_ran(first, start, begun, of, been, t, cols_of(been[i as int].l.env), cut, i, before)
    }
}

/// A command reads of where the walk started only how many rows come to it.
proof fn lemma_stepped_since(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    a: Since,
    b: Since,
    i: nat,
    most: u32,
    before: Flow,
    got: Flow,
)
    requires
        most_known(a, of.steps@, i) == most_known(b, of.steps@, i),
        stepped(t, names, of, a, i, most, before, got),
    ensures
        stepped(t, names, of, b, i, most, before, got),
{
    hide(most_known);
    hide(came_so);
    hide(step);
    hide(evaled_so);
    hide(in_some_order);
    hide(is_left);
    assert(sort_unread(of, a, i, most) == sort_unread(of, b, i, most));
}

/// The commands behind the source of a query are walked from there.
proof fn lemma_source_since(first: Lower<'_>, of: Pipeline, by: Joined<'_>)
    ensures
        source_start(first, None, of, by).from == 1,
        since_of(source_start(first, None, of, by)) == behind_source(of),
{
}

/// Commands behind the first `m` of a query, none of them a `FORK`, are more of its run.
proof fn lemma_run_on(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    since: Since,
    n: nat,
    most: u32,
    base: Flow,
    got: Flow,
)
    requires
        1 <= since.from <= n,
        run_so(t, names, of, since.from, most, base),
        run_from(t, names, of, since, n, most, base, got),
        forall|i: nat|
            since.from <= i < n ==> !(of.steps@[i as int].does is Fork) && #[trigger] most_known(
                since,
                of.steps@,
                i,
            ) == most_known(behind_source(of), of.steps@, i),
    ensures
        run_so(t, names, of, n, most, got),
    decreases n,
{
    hide(started);
    hide(most_known);
    hide(behind_source);
    hide(forked_so);
    hide(stepped);
    if n > since.from {
        let i = (n - 1) as nat;
        let before = choose|before: Flow|
            run_from(t, names, of, since, i, most, base, before) && #[trigger] stepped(
                t,
                names,
                of,
                since,
                i,
                most,
                before,
                got,
            );
        lemma_run_on(t, names, of, since, i, most, base, before);
        assert(most_known(since, of.steps@, i) == most_known(behind_source(of), of.steps@, i));
        lemma_stepped_since(t, names, of, since, behind_source(of), i, most, before, got);
        assert(went(t, names, of, i, most, before, got));
    }
}

/// One command more of a run.
proof fn lemma_run_more(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    n: nat,
    most: u32,
    before: Flow,
    got: Flow,
)
    requires
        1 < n,
        run_so(t, names, of, (n - 1) as nat, most, before),
        went(t, names, of, (n - 1) as nat, most, before, got),
    ensures
        run_so(t, names, of, n, most, got),
{
    hide(started);
    hide(went);
}

/// A subquery of a `FROM` gives what `stages` says of its commands one after another.
proof fn lemma_sub_ran(run: Run<'_>, of: Pipeline, t: Told, cut: u32, out: Flow)
    requires
        ran_part(run, of),
        is_led(of),
        is_begun(run.first, of),
        run_ready(t, run, of),
        run.pipe.turns().len() == 0,
        !of_subquery(t, of).newest,
        run.first.last_cut <= cut,
        (part_of(t, run, of).may)(out),
    ensures
        sub_ran(of_subquery(t, of), run.first.names@, of, cut, out),
{
    hide(led_by);
    hide(one_ready);
    hide(has_been);
    hide(run_from);
    hide(begun_so);
    hide(super::fits::extends);
    hide(super::steps::is_steady);
    let own = of_subquery(t, of);
    let (start, n) = (plain_start(run.first, None, of), of.steps@.len());
    let found = lemma_some_order(Seq::empty(), out.rows);
    let last = Flow { rows: in_turn(out.rows, found), ..out };
    let begun = begins(own, start, run.been);
    assert(run.pipe.turns() =~= Seq::empty());
    assert(led_by(begun, 1, own, of.steps@, run.been, n)(last));
    assert(is_for(own, run.first, start) && all_ready(own, 1, of.steps@, run.been, n));
    assert(walks(run.first, start, of, run.been, n, own, cut));
    let cols = cols_of(run.now.env);
    let base = lemma_ran(run.first, start, begun, of, run.been, own, cols, cut, n, last);
    let firsts = if n > 1 {
        lemma_walked(run.first, start, of, run.been, n, own, cut, 1);
        cols_of(run.been[1].l.env)
    } else {
        cols
    };
    lemma_begun(run.first, of, run.been, own, firsts, base);
    assert(since_of(start) == behind_source(of));
    assert(in_some_order(out, last));
}

/// A `FROM` with subqueries gives what `stages` says of it.
proof fn lemma_joined_started(
    first: Lower<'_>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cut: u32,
    got: Flow,
)
    requires
        is_begun(first, of),
        is_joined(of),
        first.last_cut <= cut,
        is_for(t, first, joined_start(first, None, of, by_of(been))),
        begins(t, joined_start(first, None, of, by_of(been)), been)(got),
    ensures
        started(t, first.names@, of, cut, got),
{
    hide(sub_ran);
    hide(looks_like);
    hide(run_ready);
    hide(part_of);
    hide(ran_part);
    hide(from_command);
    let (source, by, ecs) = (source_of(of), by_of(been), first.env.ecs);
    let parts = parts_of(t, ecs, source, by.runs);
    let cols = cols_of(by.after.env);
    assert(joined_may(parts, cols, source.is_series)(got));
    let (subs, names, tables, found) = choose|
        subs: Seq<Flow>,
        names: Set<Text>,
        tables: Seq<Table>,
        found: Seq<int>,
    | #[trigger]
        come_united(parts, cols, subs, names, tables) && #[trigger] put_so(tables, found, got.rows);
    let main = super::several_proof::count_main(source);
    assert(super::several_proof::main_part(t, ecs, source).len() == main);
    assert(super::united_proof::cols_in(parts).len() == parts.len());
    assert(source.subqueries@.len() > 0);
    let come = (subs, names, tables);
    super::joined_proof::lemma_joined_meant(t, source, ecs, parts, come, found, got);
    let rest = subs.skip(main);
    assert forall|i: int| 0 <= i < rest.len() implies sub_ran(
        of_subquery(t, source.subqueries@[i]),
        first.names@,
        source.subqueries@[i],
        cut,
        #[trigger] rest[i],
    ) by {
        let sub = source.subqueries@[i];
        assert(rest[i] == subs[i + main]);
        assert(parts[i + main] == part_of(t, by.runs[i], sub));
        assert((parts[i + main].may)(subs[i + main]));
        assert(is_led(sub));
        lemma_sub_ran(by.runs[i], sub, t, cut, rest[i]);
    }
    assert(joins_so(t, first.names@, of, cut, rest, got));
}

/// The source of a query, and the commands behind it up to the first `FORK`.
pub(super) proof fn lemma_run(
    first: Lower<'_>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    cut: u32,
    n: nat,
    got: Flow,
)
    requires
        is_begun(first, of),
        walks(first, source_start(first, None, of, by_of(been)), of, been, n, t, cut),
        1 <= n,
        pinned(t, source_start(first, None, of, by_of(been)), of.steps@, been, n, cols),
        led_by(begins(t, source_start(first, None, of, by_of(been)), been), 1, t, of.steps@, been, n)(got),
    ensures
        run_so(t, first.names@, of, n, cut, got),
{
    hide(walks);
    hide(run_so);
    hide(run_from);
    hide(started);
    hide(begins);
    hide(pinned);
    hide(led_by);
    hide(is_begun);
    hide(most_known);
    hide(source_start);
    let start = source_start(first, None, of, by_of(been));
    lemma_source_since(first, of, by_of(been));
    let begun = begins(t, start, been);
    let base = lemma_ran(first, start, begun, of, been, t, cols, cut, n, got);
    let firsts = if n > 1 {
        lemma_walked(first, start, of, been, n, t, cut, 1);
        cols_of(been[1].l.env)
    } else {
        cols
    };
    assert(is_for(t, first, start)) by {
        reveal(walks);
    }
    assert(started(t, first.names@, of, cut, base)) by {
        reveal(walks);
        reveal(source_start);
        if is_joined(of) {
            assert(begins(t, start, been)(base)) by {
                reveal(begins);
            }
            lemma_joined_started(first, of, been, t, cut, base);
        } else {
            lemma_begun(first, of, been, t, firsts, base);
            reveal(started);
        }
    }
    assert(run_so(t, first.names@, of, 1, cut, base)) by {
        reveal_with_fuel(run_so, 1);
    }
    assert(all_ready(t, 1, of.steps@, been, n)) by {
        reveal(walks);
    }
    lemma_no_fork(t, 1, of.steps@, been, n);
    lemma_run_on(t, first.names@, of, since_of(start), n, cut, base, got);
}

// A `FORK` ---------------------------------------------------------------------------------
/// A branch gives what `stages` says of its commands one after another, of the rows that the
/// plan before the `FORK` gives.
proof fn lemma_branch_ran(
    b: Before<'_>,
    of: Seq<Pipeline>,
    runs: Seq<Branch<'_>>,
    j: int,
    t: Told,
    cut: u32,
    had: Flow,
    out: Flow,
)
    requires
        0 <= j < runs.len(),
        runs.len() == of.len(),
        !t.newest,
        b.first.last_cut <= cut,
        ran_branch(b, of, runs, j),
        started_so(b, of, runs, j, t),
        fork_ready(b, of, runs, t),
        (forked_of(t, of, runs, had).steps[j])(had, out),
    ensures
        branch_ran(t, b.first.names@, of[j], cut, had, out),
{
    hide(led_by);
    hide(one_ready);
    hide(has_been);
    hide(pinned);
    hide(run_from);
    hide(super::fits::extends);
    hide(super::steps::is_steady);
    let (run, start) = (runs[j], branch_start(b, of, runs.take(j)));
    let (steps, n) = (of[j].steps@, of[j].steps@.len());
    assert(branch_asks(b, of, runs.take(j), t)) by {
        assert forall|i: int| 0 <= i < runs.take(j).len() implies all_ready(
            t,
            0,
            of[i].steps@,
            (#[trigger] runs.take(j)[i]).been,
            of[i].steps@.len(),
        ) by {
            assert(runs.take(j)[i] == runs[i]);
        }
    }
    assert(is_for(t, run.before, start));
    assert(all_ready(t, 0, steps, run.been, n));
    let found = lemma_some_order(Seq::empty(), out.rows);
    let last = Flow { rows: in_turn(out.rows, found), ..out };
    let begun = reorders(had);
    assert(led_by(begun, 0, t, steps, run.been, n)(last));
    assert(walks(run.before, start, of[j], run.been, n, t, cut));
    let base = lemma_ran(
        run.before,
        start,
        begun,
        of[j],
        run.been,
        t,
        cols_of(run.after.env),
        cut,
        n,
        last,
    );
    assert(since_of(start) == Since { from: 0, most: None });
    assert(in_some_order(had, base));
    assert(in_some_order(out, last));
}

/// A `FORK` gives what `stages` says of it, of rows that come before it.
proof fn lemma_forked(
    first: Lower<'_>,
    of: Pipeline,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    t: Told,
    cut: u32,
    got: Flow,
) -> (before: Flow)
    requires
        1 <= k < of.steps@.len(),
        !t.newest,
        parts.mid.last_cut <= cut,
        parts.mid.names == first.names,
        is_forked(
            forked_from(parts),
            fork_branches(of.steps@[k as int].does),
            parts.runs,
            parts.after,
            parts.made,
        ),
        fork_ready(forked_from(parts), fork_branches(of.steps@[k as int].does), parts.runs, t),
        begins(t, fork_start(first, None, of, k, parts), been)(got),
    ensures
        led_by(
            begins(t, source_start(first, None, of, by_of(parts.been)), parts.been),
            1,
            t,
            of.steps@,
            parts.been,
            k,
        )(before),
        forked_so(t, first.names@, of, k, cut, before, got),
{
    hide(led_by);
    hide(source_start);
    hide(fork_ready);
    hide(fork_union);
    hide(looks_like);
    hide(stands_for);
    hide(branch_ran);
    hide(ran_branch);
    hide(started_so);
    hide(super::forked::claims_union);
    let b = forked_from(parts);
    let branches = fork_branches(of.steps@[k as int].does);
    let may = led_by(
        begins(t, source_start(first, None, of, by_of(parts.been)), parts.been),
        1,
        t,
        of.steps@,
        parts.been,
        k,
    );
    let rel = fork_rel(t, branches, parts.runs);
    let turns = parts.pipe.turns();
    let stood = choose|stood: Flow| #[trigger]
        then(turned(turns, may), super::columns_proof::standing(rel))(stood) && stirred()(
            stood,
            got,
        );
    let had = choose|had: Flow| #[trigger]
        turned(turns, may)(had) && super::columns_proof::standing(rel)(had, stood);
    let meant = choose|meant: Flow| #[trigger] rel(had, meant) && stands_for(meant, stood);
    let outs = choose|outs: Seq<Flow>| #[trigger]
        outs_of(forked_of(t, branches, parts.runs, had), had, outs) && fork_union(had, outs, meant);
    lemma_stands_like(meant, stood);
    let found = lemma_some_order(turns, had.rows);
    let before = Flow { rows: in_turn(had.rows, found), ..had };
    assert(may(before));
    assert(in_some_order(had, before));
    assert(of_branch(t, of, k as int) == t);
    assert forall|j: int| 0 <= j < branches.len() implies branch_ran(
        of_branch(t, of, k as int),
        first.names@,
        branches[j],
        cut,
        had,
        #[trigger] outs[j],
    ) by {
        assert(ran_branch(b, branches, parts.runs, j));
        assert(started_so(b, branches, parts.runs, j, t));
        lemma_branch_ran(b, branches, parts.runs, j, t, cut, had, outs[j]);
    }
    before
}

/// The commands of a query with a `FORK` at command `k`, one after another.
pub(super) proof fn lemma_run_forked(
    first: Lower<'_>,
    of: Pipeline,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    cut: u32,
    n: nat,
    got: Flow,
)
    requires
        is_begun(first, of),
        of.steps@[k as int].does is Fork,
        k < n,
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
        first.last_cut <= cut,
        walks(parts.after, fork_start(first, None, of, k, parts), of, been, n, t, cut),
        pinned(t, fork_start(first, None, of, k, parts), of.steps@, been, n, cols),
        led_by(
            begins(t, fork_start(first, None, of, k, parts), been),
            k + 1,
            t,
            of.steps@,
            been,
            n,
        )(got),
    ensures
        run_so(t, first.names@, of, n, cut, got),
{
    hide(is_begun);
    hide(run_so);
    hide(run_from);
    hide(pinned);
    hide(led_by);
    hide(begins);
    hide(has_been);
    hide(all_ready);
    hide(fork_ready);
    hide(forked_so);
    hide(most_known);
    hide(super::steps::is_steady);
    hide(source_start);
    let (source, start) = (source_start(first, None, of, by_of(parts.been)), fork_start(first, None, of, k, parts));
    lemma_source_since(first, of, by_of(parts.been));
    let (begun, since) = (begins(t, start, been), since_of(start));
    assert(since == Since { from: k + 1, most: None });
    let base = lemma_ran(parts.after, start, begun, of, been, t, cols, cut, n, got);
    assert(super::forked::kept_behind(forked_from(parts), parts.after));
    let before = lemma_forked(first, of, k, parts, been, t, cut, base);
    assert(walks(first, source, of, parts.been, k, t, cut));
    lemma_run(first, of, parts.been, t, cols_of(parts.mid.env), cut, k, before);
    assert(went(t, first.names@, of, k, cut, before, base));
    lemma_run_more(t, first.names@, of, k + 1, cut, before, base);
    lemma_no_fork(t, k + 1, of.steps@, been, n);
    assert forall|i: nat| k + 1 <= i < n implies !(of.steps@[i as int].does is Fork)
        && #[trigger] most_known(since, of.steps@, i) == most_known(
        behind_source(of),
        of.steps@,
        i,
    ) by {
        lemma_most_behind(behind_source(of), of.steps@, k, i);
    }
    lemma_run_on(t, first.names@, of, since, n, cut, base, got);
}

// The end ----------------------------------------------------------------------------------
/// What the last cut leaves of what the commands give is what a query gives.
pub(super) proof fn lemma_cut_last(
    first: Lower<'_>,
    of: Query,
    context: super::Context,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    got: Flow,
)
    requires
        is_begun(first, of.main),
        walks(
            first,
            source_start(first, None, of.main, by_of(been)),
            of.main,
            been,
            of.main.steps@.len(),
            t,
            last_cut(context, of.is_limited, series_stats(of.main.steps@)),
        ),
        of.main.steps@.len() >= 1,
        !t.newest,
        pinned(
            t,
            source_start(first, None, of.main, by_of(been)),
            of.main.steps@,
            been,
            of.main.steps@.len(),
            cols,
        ),
        first.names@ == of.names@,
        then(
            led_by(
                begins(t, source_start(first, None, of.main, by_of(been)), been),
                1,
                t,
                of.main.steps@,
                been,
                of.main.steps@.len(),
            ),
            first_step(last_cut(context, of.is_limited, series_stats(of.main.steps@)) as int),
        )(got),
    ensures
        query_so(t, of, context, got),
{
    hide(led_by);
    hide(walks);
    hide(begins);
    hide(source_start);
    hide(pinned);
    hide(is_begun);
    hide(run_so);
    hide(ended);
    hide(last_cut);
    hide(series_stats);
    hide(without_hidden);
    hide(taken_first);
    let n = of.main.steps@.len();
    let most = last_cut(context, of.is_limited, series_stats(of.main.steps@));
    let may = led_by(
        begins(t, source_start(first, None, of.main, by_of(been)), been),
        1,
        t,
        of.main.steps@,
        been,
        n,
    );
    let last = choose|last: Flow| #[trigger] may(last) && first_step(most as int)(last, got);
    lemma_run(first, of.main, been, t, cols, most, n, last);
    lemma_ends(t, of, context, most, last, got);
}

/// The same of a query with a `FORK` at command `k`.
pub(super) proof fn lemma_cut_forked(
    first: Lower<'_>,
    of: Query,
    context: super::Context,
    k: nat,
    parts: Parts<'_>,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    got: Flow,
)
    requires
        is_begun(first, of.main),
        of.main.steps@[k as int].does is Fork,
        k < of.main.steps@.len(),
        leads_by(
            first,
            source_start(first, None, of.main, by_of(parts.been)),
            of.main.steps@,
            parts.been,
            k,
            parts.mid,
            parts.pipe,
            parts.input,
        ),
        is_forked(
            forked_from(parts),
            fork_branches(of.main.steps@[k as int].does),
            parts.runs,
            parts.after,
            parts.made,
        ),
        first.last_cut <= last_cut(context, of.is_limited, series_stats(of.main.steps@)),
        !t.newest,
        walks(
            parts.after,
            fork_start(first, None, of.main, k, parts),
            of.main,
            been,
            of.main.steps@.len(),
            t,
            last_cut(context, of.is_limited, series_stats(of.main.steps@)),
        ),
        pinned(
            t,
            fork_start(first, None, of.main, k, parts),
            of.main.steps@,
            been,
            of.main.steps@.len(),
            cols,
        ),
        first.names@ == of.names@,
        then(
            led_by(
                begins(t, fork_start(first, None, of.main, k, parts), been),
                k + 1,
                t,
                of.main.steps@,
                been,
                of.main.steps@.len(),
            ),
            first_step(last_cut(context, of.is_limited, series_stats(of.main.steps@)) as int),
        )(got),
    ensures
        query_so(t, of, context, got),
{
    hide(led_by);
    hide(walks);
    hide(begins);
    hide(source_start);
    hide(fork_start);
    hide(leads_by);
    hide(is_forked);
    hide(pinned);
    hide(is_begun);
    hide(run_so);
    hide(ended);
    hide(last_cut);
    hide(series_stats);
    hide(without_hidden);
    hide(taken_first);
    let n = of.main.steps@.len();
    let most = last_cut(context, of.is_limited, series_stats(of.main.steps@));
    let may = led_by(
        begins(t, fork_start(first, None, of.main, k, parts), been),
        k + 1,
        t,
        of.main.steps@,
        been,
        n,
    );
    let last = choose|last: Flow| #[trigger] may(last) && first_step(most as int)(last, got);
    lemma_run_forked(first, of.main, k, parts, been, t, cols, most, n, last);
    lemma_ends(t, of, context, most, last, got);
}

} // verus!
