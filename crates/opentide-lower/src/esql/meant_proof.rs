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
//! Proved are each command ([`lemma_led_step`]) and the source ([`lemma_started`]). Pending in
//! #5242: that [`led_by`](super::steps::led_by) is [`run_so`], by induction with these two, and
//! that `answers` is then [`query_so`]. Until then a mistake in `led` is noticed, and one in the
//! end of a query is not.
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
use super::looked::{is_look_of, names_of};
use super::looked_proof::looks_as;
use super::meaning::{Columns, single, stored, value};
use super::renamed_proof::lemma_put_at;
use super::sorted_proof::{in_turn, turned};
use super::stages::{
    Flow, Told, all_titled, asked, closed, ended, eval_command, evaled, last_named, nothing,
    of_events, orders_in, put, rearranged, step, title, titles,
};
use super::stats_named;
use super::stats_over_proof::over_alike;
use super::stats_proof::alike_rows;
use super::steps::{
    Been, Way, as_known, begins, computes, first_most, is_begun, is_for, is_left, is_sayable,
    joined_so, led, most_by, pinned, source_start, stirred,
};
use super::value::doubled;

verus! {

// What may differ -------------------------------------------------------------------------
/// Whether `got` looks like `meant`: as many rows in the same order, of the same events, and
/// each column that `got` knows reads the same and is of the same type; one that it does not
/// know is not there.
///
/// It gives up where a column is stored, which columns there are beside those that `got` knows,
/// and, of a column that holds no list, that this is known.
pub(super) open spec fn looks_like(meant: Flow, got: Flow) -> bool {
    &&& forall|name: Text| #[trigger]
        known_to(got.cols, name) ==> named_type(meant.cols, name) == named_type(got.cols, name) && (
        said_single(got.cols, name) ==> said_single(meant.cols, name))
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

/// Whether `got` may come of command `i` where `stages` says `meant`: the one place that says
/// what the theorem of a whole query gives up of each command.
///
/// - `WHERE`, `SORT`, `LIMIT` and `SAMPLE`: nothing.
/// - `FROM`, `KEEP`, `DROP`, `RENAME`, `MV_EXPAND`, `DISSECT` and `ENRICH`: [`looks_like`].
/// - `STATS`: the order of its groups ([`grouped_like`]).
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
        Does::Where(_) | Does::Sort(_) | Does::Limit(..) => got == meant,
        Does::Stats(of) => grouped_like(t, of, meant, got),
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

/// Whether `SORT` `i` may be left out, as a later command does not read its order, or as no more
/// rows come to it than the last cut takes (`most`).
pub(super) open spec fn sort_unread(of: Pipeline, i: nat, most: u32) -> bool {
    is_left(
        of.steps@[i as int].does,
        of.steps@.skip((i + 1) as int),
        most_by(first_most(None, of), 1, of.steps@, i),
        most,
    )
}

/// Command `i` of a query behind its source, from `before` to `got`, as [`step`] says it up to
/// [`came_so`].
pub(super) open spec fn stepped(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    i: nat,
    most: u32,
    before: Flow,
    got: Flow,
) -> bool {
    match of.steps@[i as int].does {
        Does::Eval(fields) => evaled_so(t, fields@, fields@.len(), before, got),
        Does::Stats(_) => exists|had: Flow, meant: Flow|
            in_some_order(had, before) && #[trigger] step(t, of, i as int, had, meant) && came_so(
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
            ||| sort_unread(of, i, most) && got.cols == before.cols && got.series == before.series
                && rearranged(before.rows, got.rows)
        },
    }
}

/// The source of a query.
pub(super) open spec fn started(t: Told, of: Pipeline, got: Flow) -> bool {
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
        started(t, of, got)
    } else {
        exists|before: Flow| #[trigger]
            run_so(t, names, of, (n - 1) as nat, most, before) && stepped(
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
    let most = super::sorted::last_cut(
        context,
        of.is_limited,
        super::stages::series_stats(of.main.steps@),
    );
    exists|last: Flow| #[trigger]
        run_so(t, of.names@, of.main, of.main.steps@.len(), most, last) && ended(
            t,
            of,
            put_by(context),
            last,
            Flow { rows: super::stages::without_hidden(got.cols, got.rows), ..got },
        )
}

/// The `LIMIT` that a run puts after the query.
pub(super) open spec fn put_by(context: super::Context) -> Option<nat> {
    match context.limit {
        Some(n) => Some(n as nat),
        None => None,
    }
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
    i: nat,
    most: u32,
    l: Lower<'_>,
    way: Way,
) -> bool {
    let does = of.steps@[i as int].does;
    &&& is_sayable(l, does)
    &&& l.text@ == t.text
    &&& apart(cols_of(l.env))
    &&& way.left ==> sort_unread(of, i, most)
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

/// The keys and fields of a `STATS` that are lowered are those that `stages` reads.
proof fn lemma_kept_named(t: Told, text: Text, of: Stats, kept: Stats)
    requires
        stats_named::kept_so(text, of, kept),
        t.text == text,
    ensures
        kept.by@ == last_named(t, of.by@),
        kept.gives@ == super::stages::given_fields(t, of.gives@, of.by@),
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
    i: nat,
    most: u32,
    l: Lower<'_>,
    way: Way,
    got: Flow,
) -> (before: Flow)
    requires
        1 <= i < of.steps@.len(),
        of.steps@[i as int].does is Stats,
        decided(t, names, of, i, most, l, way),
        led(as_known(may, l), t, of.steps@[i as int], way)(got),
    ensures
        may(before),
        stepped(t, names, of, i, most, before, got),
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
    let meant = if computes(way.kept) {
        choose|bare: Flow| #[trigger]
            super::stages::stats_command(t, by, gives, had, bare) && over_alike(made, bare, keys)
    } else {
        choose|bare: Flow| #[trigger]
            super::stages::stats_command(t, by, gives, had, bare) && made.cols == bare.cols
                && made.series == bare.series && alike_rows(made.rows, bare.rows, keys)
    };
    assert(super::stages::stats_command(t, by, gives, had, meant));
    assert(step(t, of, i as int, had, meant));
    assert(grouped_like(t, stats, meant, got));
    assert(came_so(t, names, of.steps@, i as int, meant, got));
    before
}

/// Each command: what [`led`] allows is what `stages` says of a table that may come before it,
/// up to [`came_so`]. `is_sayable` says which commands.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_led_step(
    may: spec_fn(Flow) -> bool,
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    i: nat,
    most: u32,
    l: Lower<'_>,
    way: Way,
    got: Flow,
) -> (before: Flow)
    requires
        1 <= i < of.steps@.len(),
        !t.newest,
        titled(t, of.steps@[i as int].does),
        decided(t, names, of, i, most, l, way),
        led(as_known(may, l), t, of.steps@[i as int], way)(got),
    ensures
        may(before),
        stepped(t, names, of, i, most, before, got),
{
    hide(looks_like);
    hide(apart);
    hide(sort_unread);
    let now = of.steps@[i as int];
    let known = as_known(may, l);
    match now.does {
        Does::Stats(_) => lemma_stats_meant(may, t, names, of, i, most, l, way, got),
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
    i: nat,
    most: u32,
    got: Flow,
) -> (before: Flow)
    requires
        ({
            let does = of.steps@[i as int].does;
            does is Keep || does is Drop || does is Rename || does is Expand || (
            does matches Does::Other(o) && !(o.kind is Sample))
        }),
        forall|a: Flow, b: Flow| #[trigger] one(a, b) ==> step(t, of, i as int, a, b),
        super::staged::then(known, super::columns_proof::standing(one))(got),
    ensures
        known(before),
        stepped(t, names, of, i, most, before, got),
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
/// The source of a query gives what `stages` says of it.
pub(super) proof fn lemma_started(
    first: Lower<'_>,
    of: Pipeline,
    been: Seq<Been<'_>>,
    t: Told,
    cols: Columns,
    got: Flow,
)
    requires
        is_begun(first, of),
        is_for(t, first, source_start(first, None, of)),
        pinned(t, source_start(first, None, of), of.steps@, been, 1, cols),
        begins(t, source_start(first, None, of), been)(got),
    ensures
        started(t, of, got),
{
    hide(looks_like);
    hide(stands_for);
    let start = source_start(first, None, of);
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
pub(super) proof fn lemma_left_more(rest: Seq<Step>, most: Option<u32>, a: u32, b: u32)
    requires
        a <= b,
        super::sorts_proof::sort_left(rest, most, a),
    ensures
        super::sorts_proof::sort_left(rest, most, b),
    decreases rest.len(),
{
    if rest.len() > 0 && !(rest[0].does is Sort || rest[0].does is Stats || rest[0].does is Fork
        || rest[0].does is Join) {
        lemma_left_more(rest.skip(1), most, a, b);
    }
}

} // verus!
