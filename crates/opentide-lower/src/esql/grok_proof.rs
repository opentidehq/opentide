//! That the `map` of a `GROK` gives what [`stages`](super::stages) says of the command, row by
//! row.
//!
//! Verus: proved in #5242
//!
//! The terms are those of [`grok_terms`](super::grok_terms), one for each group of the pattern,
//! and the frame is that of the commands that a box answers (`asked_proof`): each row stays,
//! with each column of the pattern under its own name.
use opentide_esql::reading::{Expr, Given, Grok, Says};
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::formed::admits;
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, holds, one, over, place, value_at};
use vstd::prelude::*;

use super::asked_proof::{
    columns_filled, covers_parts, fills, fills_at, lemma_gives_filled, lemma_parts_more,
    parts_row_ok, says_same, singles_kept, told_columns, told_row,
};
use super::call_proof::gives_term;
use super::columns_proof::{
    apart, flat, is_remade, lemma_flat_reads, lemma_place_named, lemma_sort_own,
    lemma_stored_kinds, lemma_unsorted_at, named_turns, remade_tuple, remakes, standing, tidy,
    tidy_row,
};
use super::dedup::lemma_flat_left;
use super::evaluated_proof::{lemma_gives_more, lemma_map_names, lemma_stays, plain};
use super::expr::Lower;
use super::fits::{
    cols_of, covered, fits, gives_expr, proved, said_single, singles_hold, steady, written_only,
};
use super::grok_terms::{answers_numbers, column_of, held, lemma_column_held, lemma_held_flat};
use super::grokked::{Named, Reading};
use super::meaning::{Column, Columns, read, single, stored, value};
use super::sorted_proof::{Turns, turned, unsorted};
use super::staged::{How, gives, gives_so, is_read, singles, then};
use super::stages::{
    Flow, Told, as_record, asked, filled, grok_command_so, grok_pattern, grokked, group_columns,
    group_type, of_events, on, with_groups,
};
use super::value::{Val, doubled};
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, pair, says_plan, says_term};
use crate::told::worth;

verus! {

// The columns ----------------------------------------------------------------------------------
/// The columns of the lowering after a `GROK`: each under its own name.
pub(super) open spec fn groups_cols(cols: Columns, groups: Seq<Named>, single: bool) -> Columns
    decreases groups.len(),
{
    if groups.len() == 0 {
        cols
    } else {
        let before = groups_cols(cols, groups.drop_last(), single);
        let g = groups.last();
        Columns {
            known: before.known.insert(
                g.column,
                Column { stored: doubled(g.column), ty: group_type(g.to), single },
            ),
            ..before
        }
    }
}

/// What the two know of a column after it.
proof fn lemma_fills(cols: Columns, groups: Seq<Named>, single: bool, name: Text)
    ensures
        fills_at(
            cols,
            group_columns(groups),
            with_groups(cols, groups, single),
            groups_cols(cols, groups, single),
            name,
        ),
        group_columns(groups).contains(name) ==> groups_cols(
            cols,
            groups,
            single,
        ).known[name].single == single,
    decreases groups.len(),
{
    let names = group_columns(groups);
    if groups.len() > 0 {
        let rest = groups.drop_last();
        let less = group_columns(rest);
        lemma_fills(cols, rest, single, name);
        lemma_fills(cols, rest, single, groups.last().column);
        assert(names =~= less.push(groups.last().column));
        if less.contains(name) {
            assert(names[less.index_of(name)] == name);
        }
        if names.contains(name) && name != groups.last().column {
            assert(less[names.index_of(name)] == name);
        }
        assert(names[names.len() - 1] == groups.last().column);
    }
}

/// No two groups set one column.
pub(super) open spec fn columns_apart(groups: Seq<Named>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < groups.len() ==> (#[trigger] groups[i]).column != (#[trigger] groups[j]).column
}

// Whether a column holds a list -----------------------------------------------------------------
/// Whether the value of a `GROK` is a column that is known to hold no list.
pub(super) open spec fn is_single(cols: Columns, e: Expr) -> bool {
    (e.says matches Says::Name(Some(_))) && single(cols, e)
}

/// Such a column has no list, also in a row read without the keys of a `SORT`.
proof fn lemma_single(t: Told, cols: Columns, e: Expr, row: Record)
    requires
        apart(cols),
        tidy_row(cols, row),
        singles_hold(asked(t, cols, row)),
        is_single(cols, e),
    ensures
        !(value(asked(t, cols, unsorted(row)), e) is List),
{
    if let Says::Name(Some(n)) = e.says {
        let name = n@;
        assert(said_single(cols, name));
        assert(!(read(asked(t, cols, row), name) is List));
        lemma_stored_kinds(cols, name);
        lemma_sort_own(stored(cols, name));
        lemma_unsorted_at(row, stored(cols, name));
        lemma_flat_reads(row, stored(cols, name));
        lemma_flat_left(row);
        lemma_flat_reads(unsorted(row), stored(cols, name));
        assert(read(asked(t, cols, unsorted(row)), name) == read(asked(t, cols, row), name));
        assert(value(asked(t, cols, unsorted(row)), e) == read(
            asked(t, cols, unsorted(row)),
            name,
        ));
    }
}

// What a row has --------------------------------------------------------------------------------
/// What the lowering writes of a value in the column of a group. A value that is said to be no
/// list is none on any row that the input gives; of another row it is whatever `stages` says.
spec fn wrote(t: Told, read: Reading, single: bool, k: int, v: Value) -> Value {
    if single && v is List {
        held(t.env, read.pattern, read.groups, k, v)
    } else {
        column_of(t.env, single, read.pattern, read.groups, k, v)
    }
}

/// The same of each group.
spec fn wrote_all(t: Told, cols: Columns, of: Expr, read: Reading, single: bool) -> spec_fn(
    Record,
) -> Value {
    |row: Record|
        {
            let v = value(asked(t, cols, row), of);
            Value::Map(
                Seq::new(
                    read.groups.len(),
                    |k: int| (read.groups[k].column, wrote(t, read, single, k, v)),
                ),
            )
        }
}

/// What `stages` says of each group.
pub(super) open spec fn said_all(t: Told, cols: Columns, of: Expr, read: Reading) -> spec_fn(
    Record,
) -> Value {
    |row: Record| grokked(t, read, value(asked(t, cols, row), of))
}

/// A record of the columns of the groups has under each the value at its place.
proof fn lemma_group_at(groups: Seq<Named>, values: spec_fn(int) -> Value, i: int)
    requires
        columns_apart(groups),
        0 <= i < groups.len(),
    ensures
        value_at(Seq::new(groups.len(), |k: int| (groups[k].column, values(k))), groups[i].column)
            == values(i),
{
    let r = Seq::new(groups.len(), |k: int| (groups[k].column, values(k)));
    let name = groups[i].column;
    lemma_place_named(r, name);
    assert(r[i].0 == name);
    let p = place(r, name);
    assert(r[p].0 == name);
    assert(groups[p].column == groups[i].column);
    assert(p == i);
}

/// What the lowering writes says what `stages` says.
proof fn lemma_says_same(t: Told, cols: Columns, of: Expr, read: Reading, single: bool)
    requires
        columns_apart(read.groups),
        answers_numbers(t.env),
    ensures
        says_same(
            group_columns(read.groups),
            said_all(t, cols, of, read),
            wrote_all(t, cols, of, read, single),
        ),
{
    let names = group_columns(read.groups);
    let (said, had) = (said_all(t, cols, of, read), wrote_all(t, cols, of, read, single));
    assert forall|row: Record, i: int| 0 <= i < names.len() implies flat(
        #[trigger] value_at(as_record(had(row)), names[i]),
    ) && one(value_at(as_record(had(row)), names[i])) == one(
        value_at(as_record(said(row)), names[i]),
    ) by {
        let v = value(asked(t, cols, row), of);
        lemma_group_at(read.groups, |k: int| wrote(t, read, single, k, v), i);
        lemma_group_at(read.groups, |k: int| held(t.env, read.pattern, read.groups, k, v), i);
        assert(as_record(had(row)) =~= Seq::new(
            read.groups.len(),
            |k: int| (read.groups[k].column, (|k: int| wrote(t, read, single, k, v))(k)),
        ));
        assert(as_record(said(row)) =~= Seq::new(
            read.groups.len(),
            |k: int|
                (read.groups[k].column, (|k: int| held(t.env, read.pattern, read.groups, k, v))(k)),
        ));
        lemma_held_flat(t.env, read.pattern, read.groups, i, v);
        if !(single && v is List) {
            lemma_column_held(t.env, single, read.pattern, read.groups, i, v);
        }
    }
}

/// Whether a term has what the column of a group is worth.
pub(super) open spec fn gives_column(
    r: Term,
    of: Term,
    single: bool,
    read: Reading,
    k: int,
) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of, at, v) && admits(w.module, w.env) && answers_numbers(w.env) && (single ==> !(
        v is List)) ==> worth(w, r, at, column_of(w.env, single, read.pattern, read.groups, k, v))
}

/// Whether a list of columns is that of a pattern, each with its term.
pub(super) open spec fn sets_groups(
    set: Seq<(String, Term)>,
    of: Term,
    single: bool,
    read: Reading,
) -> bool {
    &&& set.len() == read.groups.len()
    &&& forall|k: int|
        0 <= k < set.len() ==> (#[trigger] set[k]).0@ == doubled(read.groups[k].column)
            && gives_column(set[k].1, of, single, read, k)
}

/// What is asked of the rows that the input gives and of the engine.
pub(super) open spec fn grok_ready(l: Lower<'_>, input: Json, h: How, of: Grok) -> bool {
    &&& h.t.text == l.text@
    &&& h.named == l.s.named()
    &&& tidy(input, h, cols_of(l.env))
    &&& covers_parts(input, h, cols_of(l.env), seq![Given::Value(of.of)])
    &&& answers_numbers(h.t.env)
}

/// A `map` of the columns makes each row what [`told_row`] says.
#[verifier::spinoff_prover]
proof fn lemma_grok_remakes(
    l: Lower<'_>,
    input: Json,
    node: Json,
    set: Seq<(String, Term)>,
    of: Val,
    e: Expr,
    read: Reading,
    lone: bool,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        gives_expr(l, of, e, plain()),
        proved(e),
        !written_only(e),
        columns_apart(read.groups),
        sets_groups(set, of.term, lone, read),
        lone ==> of.one,
        gives(input, h, cols_of(l.env), series, may),
        covers_parts(input, h, cols_of(l.env), seq![Given::Value(e)]),
        answers_numbers(h.t.env),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
    ensures
        remakes(
            input,
            node,
            h,
            told_row(group_columns(read.groups), wrote_all(h.t, cols_of(l.env), e, read, lone)),
        ),
{
    hide(covered);
    hide(steady);
    hide(singles_hold);
    hide(value);
    let cols = cols_of(l.env);
    let names = group_columns(read.groups);
    let had = wrote_all(h.t, cols, e, read, lone);
    let made = told_row(names, had);
    let parts = seq![Given::Value(e)];
    reveal(remakes);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] is_remade(p, w, at, input, made) by {
        lemma_map_names(input, each_pair(set), node, p);
        let (q, sets, listed) = (*p->Map_input, p->Map_set, each_pair(set)->List_0);
        let (keep, drop) = (p->Map_keep, p->Map_drop);
        assert(gives_so(q, h, w, at.part(0), cols, series, may)) by {
            reveal(gives);
        }
        let good = |row: Record|
            singles_hold(asked(h.t, cols, row)) && parts_row_ok(h.t, cols, parts, row);
        let values = |row: Record|
            {
                let v = value(asked(h.t, cols, row), e);
                Seq::new(
                    names.len(),
                    |k: int| column_of(w.env, lone, read.pattern, read.groups, k, v),
                )
            };
        assert(listed.len() == set.len());
        assert forall|k: int| 0 <= k < sets.len() implies (#[trigger] sets[k]).0 == doubled(
            names[k],
        ) && says_term(set[k].1.formal(), sets[k].1) by {
            assert(listed[k] == pair(set[k]));
        }
        assert forall|here: Scope, k: int|
            crate::told::rows::within(here, at) && good(here.row) && 0 <= k
                < sets.len() implies #[trigger] crate::told::gives(
            w,
            sets[k].1,
            here,
            values(here.row)[k],
        ) by {
            let v = value(asked(h.t, cols, here.row), e);
            lemma_read_here(l, of, e, h, w, here);
            assert(gives_column(set[k].1, of.term, lone, read, k));
            assert(worth(w, of.term, here, v));
            assert(worth(
                w,
                set[k].1,
                here,
                column_of(w.env, lone, read.pattern, read.groups, k, v),
            ));
            assert(says_term(set[k].1.formal(), sets[k].1));
        }
        let rows = table(w, q, at.part(0))->Ok_0;
        assert(singles(h.t, cols, rows));
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
            reveal(covers_parts);
            assert(parts_row_ok(h.t, cols, parts, rows[i].row));
        }
        crate::told::rows::lemma_map_on(w, p, at, values, good);
        let out = table(w, p, at)->Ok_0;
        let to = rows.map_values(remade_tuple(made));
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] out[i] == to[i] by {
            let row = rows[i].row;
            assert(good(row));
            let here = Scope { row, ..at };
            lemma_read_here(l, of, e, h, w, here);
            lemma_same_unsorted(h.t, cols, e, row);
            lemma_stays(row, keep, drop);
            lemma_row_set(h.t, cols, e, read, lone, row, sets, values(row));
        }
        assert(out =~= to);
    }
}

/// The parts agree with the row as it is read without the keys of a `SORT`.
proof fn lemma_same_unsorted(t: Told, cols: Columns, e: Expr, row: Record)
    requires
        parts_row_ok(t, cols, seq![Given::Value(e)], row),
    ensures
        value(asked(t, cols, unsorted(row)), e) == value(asked(t, cols, row), e),
{
    let parts = seq![Given::Value(e)];
    assert(parts[0] == Given::Value(e));
}

/// The value of the field is what the expression says, on a row that is covered.
proof fn lemma_read_here(l: Lower<'_>, of: Val, e: Expr, h: How, w: World, here: Scope)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        is_read(h, w),
        gives_expr(l, of, e, plain()),
        proved(e),
        !written_only(e),
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
        parts_row_ok(h.t, cols_of(l.env), seq![Given::Value(e)], here.row),
    ensures
        admits(w.module, w.env),
        w.env == h.t.env,
        worth(w, of.term, here, value(asked(h.t, cols_of(l.env), here.row), e)),
        of.one ==> !(value(asked(h.t, cols_of(l.env), here.row), e) is List),
{
    hide(covered);
    hide(steady);
    hide(singles_hold);
    hide(value);
    let q = asked(h.t, cols_of(l.env), here.row);
    let parts = seq![Given::Value(e)];
    assert(parts[0] == Given::Value(e));
    assert(fits(l, q, w, here));
    assert(crate::told::filled::stays_worth(w, of.term, here, value(q, e)));
    assert(crate::told::filled::elsewhere(here, here));
}

/// The columns that the `map` sets are those that the row is told.
proof fn lemma_row_set(
    t: Told,
    cols: Columns,
    e: Expr,
    read: Reading,
    single: bool,
    row: Record,
    sets: Seq<(Text, means::Term)>,
    values: Seq<Value>,
)
    requires
        columns_apart(read.groups),
        value(asked(t, cols, unsorted(row)), e) == value(asked(t, cols, row), e),
        single ==> !(value(asked(t, cols, row), e) is List),
        sets.len() == read.groups.len(),
        values.len() == read.groups.len(),
        forall|k: int|
            0 <= k < sets.len() ==> (#[trigger] sets[k]).0 == doubled(read.groups[k].column),
        forall|k: int|
            0 <= k < values.len() ==> #[trigger] values[k] == column_of(
                t.env,
                single,
                read.pattern,
                read.groups,
                k,
                value(asked(t, cols, row), e),
            ),
    ensures
        over(row, Seq::new(sets.len(), |k: int| (sets[k].0, values[k]))) == told_row(
            group_columns(read.groups),
            wrote_all(t, cols, e, read, single),
        )(row),
{
    let names = group_columns(read.groups);
    let had = wrote_all(t, cols, e, read, single);
    let v = value(asked(t, cols, unsorted(row)), e);
    let all = Seq::new(sets.len(), |k: int| (sets[k].0, values[k]));
    let told = told_columns(names, as_record(had(unsorted(row))));
    assert forall|k: int| 0 <= k < all.len() implies #[trigger] all[k] == told[k] by {
        lemma_group_at(read.groups, |k: int| wrote(t, read, single, k, v), k);
        assert(as_record(had(unsorted(row))) =~= Seq::new(
            read.groups.len(),
            |k: int| (read.groups[k].column, (|k: int| wrote(t, read, single, k, v))(k)),
        ));
        assert(names[k] == read.groups[k].column);
    }
    assert(all =~= told);
}

/// `GROK` with a pattern that is read, as `stages` says it.
pub(super) open spec fn groks_step(t: Told, of: Grok, single: bool) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        grok_command_so(t, of.of, grok_pattern(of)->0, single, before, after)
}

/// The `map` of a `GROK` gives what the command gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_grok(
    l: Lower<'_>,
    input: Json,
    node: Json,
    set: Seq<(String, Term)>,
    of: Val,
    grok: Grok,
    lone: bool,
    h: How,
    more: How,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.aggs is None,
        grok_pattern(grok) is Some,
        gives_expr(l, of, grok.of, plain()),
        proved(grok.of),
        !written_only(grok.of),
        columns_apart(grok_pattern(grok)->0.groups),
        sets_groups(set, of.term, lone, grok_pattern(grok)->0),
        lone ==> of.one && is_single(cols_of(l.env), grok.of),
        grok_ready(l, input, h, grok),
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        named_turns(by),
        gives(input, h, cols_of(l.env), series, turned(by, may)),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
    ensures
        ({
            let after = groups_cols(cols_of(l.env), grok_pattern(grok)->0.groups, lone);
            &&& gives(
                node,
                more,
                after,
                series,
                turned(by, then(may, standing(groks_step(h.t, grok, lone)))),
            )
            &&& tidy(node, more, after)
        }),
{
    hide(singles_hold);
    let cols = cols_of(l.env);
    let (e, read) = (grok.of, grok_pattern(grok)->0);
    let names = group_columns(read.groups);
    let (meant, after) = (
        with_groups(cols, read.groups, lone),
        groups_cols(cols, read.groups, lone),
    );
    let (said, had) = (said_all(h.t, cols, e, read), wrote_all(h.t, cols, e, read, lone));
    let step = groks_step(h.t, grok, lone);
    assert(apart(cols)) by {
        reveal(tidy);
    }
    lemma_gives_more(input, h, more, cols, series, turned(by, may));
    lemma_parts_more(input, h, more, cols, seq![Given::Value(e)]);
    lemma_grok_remakes(l, input, node, set, of, e, read, lone, more, series, turned(by, may));
    lemma_says_same(h.t, cols, e, read, lone);
    assert(fills(cols, names, meant, after)) by {
        assert forall|name: Text| #[trigger] fills_at(cols, names, meant, after, name) by {
            lemma_fills(cols, read.groups, lone, name);
        }
    }
    assert forall|row: Record| #[trigger] singles_kept(h.t, cols, names, after, had, row) by {
        if lone && tidy_row(cols, row) && singles_hold(asked(h.t, cols, row)) {
            lemma_single(h.t, cols, e, row);
            let v = value(asked(h.t, cols, unsorted(row)), e);
            assert forall|i: int| 0 <= i < names.len() implies !(one(
                value_at(as_record(had(unsorted(row))), #[trigger] names[i]),
            ) is List) by {
                lemma_group_at(read.groups, |k: int| wrote(h.t, read, lone, k, v), i);
                assert(as_record(had(unsorted(row))) =~= Seq::new(
                    read.groups.len(),
                    |k: int| (read.groups[k].column, (|k: int| wrote(h.t, read, lone, k, v))(k)),
                ));
                lemma_column_held(h.t.env, lone, read.pattern, read.groups, i, v);
            }
        } else if !lone {
            assert forall|i: int|
                0 <= i < names.len() implies !after.known[#[trigger] names[i]].single by {
                lemma_fills(cols, read.groups, lone, names[i]);
            }
        }
    }
    assert forall|before: Flow, out: Flow|
        before.cols == cols && columns_filled(
            said,
            names,
            meant,
            before,
            out,
        ) implies #[trigger] step(before, out) by {
        assert(out.rows =~= before.rows.map_values(
            |r: Tuple|
                of_events(
                    r,
                    filled(
                        r.row,
                        before.cols,
                        names,
                        as_record(grokked(h.t, read, on(h.t, before.cols, r.row, grok.of))),
                    ),
                ),
        ));
    }
    lemma_gives_filled(
        input,
        node,
        names,
        cols,
        meant,
        after,
        said,
        had,
        step,
        more,
        series,
        by,
        may,
    );
}

} // verus!
