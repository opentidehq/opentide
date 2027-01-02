//! What the plan of the rows of `x IN (FROM …)` gives: the one column of what the query's
//! commands give, as `stages` has them.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Pipeline;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Scope, Stop, Table, Tuple, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Record, Text, Value, column, holds, one, over, place, value_at, with,
};
use vstd::prelude::*;

use super::chained_proof::{lemma_some_order, lemma_with_at};
use super::columns_proof::{apart, lemma_flat_reads, lemma_unsorted_at, tidy, tidy_row};
use super::fits::cols_of;
use super::meaning::Columns;
use super::meant_proof::{lemma_run, run_so, walks};
use super::queried_found::{column_values, value_cell};
use super::queried_proof::found_under;
use super::queried_told::{reads_field, rows_at};
use super::several_proof::{Run, is_led, lemma_part_given, part_of, ran, run_ready};
use super::sorted_proof::{in_turn, turned};
use super::staged::{
    How, gives, gives_so, is_read, is_table, lemma_read_less, once_of, once_place, with_left,
};
use super::stages::{Flow, Told, of_subquery, only_column, reordered};
use super::steps::{is_begun, source_start};
use crate::form::{Term, Value as _};
use crate::made::nodes::{is_node, lemma_map_says};
use crate::made::{each, each_pair, pair, says_plan};
use crate::told::rows::{lemma_map_tells, set_on};
use crate::told::{gives as term_gives, lemma_plain_gives};

verus! {

/// Whether these are the values of the one column of a query in parentheses, row by row in
/// some order: [`says_column`](super::stages::says_column), with [`run_so`] for its commands, and
/// each value as it is read, where a list of one is that one.
pub(super) open spec fn column_so(
    t: Told,
    names: Seq<String>,
    of: Pipeline,
    most: u32,
    values: Seq<Value>,
) -> bool {
    exists|out: Flow, name: Text|
        {
            &&& #[trigger] run_so(of_subquery(t, of), names, of, of.steps@.len(), most, out)
            &&& #[trigger] only_column(out.cols, name)
            &&& reordered(
                out.rows.map_values(|r: Tuple| one(value_at(r.row, out.cols.known[name].stored))),
                values,
            )
        }
}

/// A world that has more plans, where as many `ref`s are left as there are of the first ones.
proof fn lemma_read_at(h: How, i: int, w: World)
    requires
        is_read(h, w),
        0 <= i <= h.named.len(),
    ensures
        is_read(How { t: h.t, named: h.named.take(i) }, with_left(w, i as nat)),
{
    let less = How { t: h.t, named: h.named.take(i) };
    assert(less.named.is_prefix_of(h.named)) by {
        assert(h.named.subrange(0, i) =~= less.named);
    }
    lemma_read_less(less, h, w);
    let v = with_left(w, i as nat);
    assert forall|k: int|
        0 <= k < less.named.len() && once_of(
            less.t,
            (#[trigger] less.named[k]).0,
        ) is Some implies v.module.once.contains(less.named[k].0) && is_table(less, v, k) by {
        assert(is_table(less, w, k));
        assert forall|left: nat| with_left(v, left) == with_left(w, left) by {}
    }
}

/// Such a `map` is read as one.
#[verifier::spinoff_prover]
proof fn lemma_cut_read(
    node: Json,
    input: Json,
    set: Seq<(String, Term)>,
    stored: Text,
    p: means::Plan,
)
    requires
        says_plan(node, p),
        is_node(node, "map"@, cut_members(input, set)),
        set.len() == 1,
        set[0].0@ == "value"@,
        reads_field(set[0].1, stored),
    ensures
        p matches means::Plan::Map { input: q, set: made, .. } && says_plan(input, *q) && made.len()
            == 1 && made[0].0 == "value"@ && made[0].1 == means::Term::Field(stored, None),
{
    letters!["node" "input" "set" "keep" "map"];
    assert("node"@.len() == 4 && "input"@.len() == 5 && "set"@.len() == 3 && "keep"@.len() == 4);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k');
    reveal_with_fuel(member, 5);
    let n = ("node"@, Json::Str("map"@));
    let more = cut_members(input, set);
    let s1 = seq![n];
    let s2 = s1.push(more[0]);
    let s3 = s2.push(more[1]);
    let s4 = s3.push(more[2]);
    assert(s1.drop_last() =~= Seq::<(Text, Json)>::empty());
    assert(s2.drop_last() =~= s1);
    assert(s3.drop_last() =~= s2);
    assert(s4.drop_last() =~= s3);
    assert(seq![n] + more =~= s4);
    assert(get(node, "node"@) == member(s4, "node"@));
    assert(get(node, "input"@) == member(s4, "input"@));
    assert(get(node, "set"@) == member(s4, "set"@));
    lemma_map_says(node, p);
    let made = p->Map_set;
    let all = each_pair(set)->List_0;
    assert(all[0] == pair(set[0]));
    assert(all[0]->List_0[1] == set[0].1.formal());
}

/// What the column stands for in such a plan.
pub(super) open spec fn cut_members(input: Json, set: Seq<(String, Term)>) -> Seq<(Text, Json)> {
    seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(Seq::<String>::empty()))]
}

/// What a `map` of the one column makes of a row.
spec fn cut_to(stored: Text) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| seq![one(column(Value::Map(row), stored))]
}

/// A `map` that keeps one column gives its value in each row.
#[verifier::spinoff_prover]
proof fn lemma_cut_rows(
    node: Json,
    input: Json,
    set: Seq<(String, Term)>,
    stored: Text,
    p: means::Plan,
    w: World,
    at: Scope,
    rows: Table,
)
    requires
        says_plan(node, p),
        is_node(node, "map"@, cut_members(input, set)),
        set.len() == 1,
        set[0].0@ == "value"@,
        reads_field(set[0].1, stored),
        p matches means::Plan::Map { input: q, .. } ==> table(w, *q, at.part(0)) == Ok::<
            Table,
            Stop,
        >(rows),
        forall|i: int|
            0 <= i < rows.len() ==> super::columns_proof::flat_row((#[trigger] rows[i]).row),
    ensures
        table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|i: int|
            0 <= i < rows.len() ==> value_cell((#[trigger] out[i]).row) == one(
                value_at(rows[i].row, stored),
            ),
{
    lemma_cut_read(node, input, set, stored, p);
    let made = p->Map_set;
    let values = cut_to(stored);
    assert forall|here: Scope, k: int|
        crate::told::rows::within(here, at) && 0 <= k < made.len() implies #[trigger] term_gives(
        w,
        made[k].1,
        here,
        values(here.row)[k],
    ) by {
        lemma_plain_gives(w, made[k].1, here, one(column(Value::Map(here.row), stored)));
    }
    lemma_map_tells(w, p, at, values);
    let (keep, drop) = (p->Map_keep, p->Map_drop);
    let out = table(w, p, at)->Ok_0;
    assert forall|i: int| 0 <= i < rows.len() implies value_cell((#[trigger] out[i]).row) == one(
        value_at(rows[i].row, stored),
    ) by {
        let row = rows[i].row;
        lemma_flat_reads(row, stored);
        let v = one(value_at(row, stored));
        let stays = opentide_semantics::nodes::staying(row, keep, drop);
        let more = Seq::new(made.len(), |k: int| (made[k].0, values(row)[k]));
        assert(out[i].row == over(stays, more));
        assert(more =~= seq![("value"@, v)]);
        assert(more.drop_last() =~= Seq::empty());
        reveal_with_fuel(over, 2);
        assert(out[i].row == with(stays, "value"@, v));
        lemma_with_at(stays, "value"@, v, "value"@);
        lemma_with_holds(stays, "value"@, v);
        lemma_there(out[i].row, "value"@, v);
        super::compared_proof::lemma_one_twice(value_at(row, stored));
    }
}

/// A row with a column set has it.
proof fn lemma_with_holds(row: Record, name: Text, v: Value)
    ensures
        holds(with(row, name, v), name),
    decreases row.len(),
{
    reveal_with_fuel(with, 2);
    reveal_with_fuel(place, 2);
    if row.len() > 0 {
        lemma_with_holds(row.drop_last(), name, v);
    }
    let made = with(row, name, v);
    assert(made.len() > 0);
    if made.last().0 != name {
        assert(made.drop_last() =~= with(row.drop_last(), name, v));
    }
}

/// A row that has something under a name reads it there.
proof fn lemma_there(row: Record, name: Text, v: Value)
    requires
        value_at(row, name) == v,
        holds(row, name),
    ensures
        column(Value::Map(row), name) == v,
{
    reveal(column);
}

/// **The plan of the rows holds the column.** Where the plan of the rows is that of a lowered
/// query and what the proof of each of its commands asks holds, the table it has in a run has
/// the values that [`column_so`] allows. So to take them for
/// [`one_column`](super::meaning::one_column), as [`found_at`](super::queried_told::found_at)
/// does, is to take one that the query may give.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_column_meant(
    h: How,
    w: World,
    run: Run<'_>,
    i: int,
    set: Seq<(String, Term)>,
    sub: Pipeline,
    name: Text,
    rows: Table,
)
    requires
        is_read(h, w),
        rows_at(h.named, run, i, set),
        h.named[i].0 == found_under(sub.at, true),
        is_led(sub),
        is_begun(run.first, sub),
        ran(run, sub),
        run_ready(h.t, run, sub),
        !of_subquery(h.t, sub).newest,
        once_of(h.t, found_under(sub.at, true)) == Some(rows),
        only_column(cols_of(run.now.env), name),
        !run.now.env.open,
    ensures
        column_so(h.t, run.first.names@, sub, run.first.last_cut, column_values(rows)),
{
    hide(run_so);
    hide(super::steps::pinned);
    hide(super::steps::led_by);
    hide(super::steps::all_ready);
    hide(is_begun);
    hide(super::steps::begins);
    hide(source_start);
    let under = found_under(sub.at, true);
    let (own, cut, n) = (of_subquery(h.t, sub), run.first.last_cut, sub.steps@.len());
    let less = How { t: h.t, named: h.named.take(i) };
    let near = with_left(w, i as nat);
    lemma_read_at(h, i, w);
    assert(run.now.s.named().is_prefix_of(less.named)) by {
        assert(less.named.subrange(0, less.named.len() as int) =~= less.named);
    }
    lemma_part_given(h.t, run, sub, less);
    let part = part_of(h.t, run, sub);
    let cols = part.cols;
    let stored = cols.known[name].stored;
    let at = once_place(w.run.id, under);
    assert(is_table(h, w, i));
    let p = w.module.plans[under];
    assert(w.module.plans.contains_key(h.named[i].0) && says_plan(h.named[i].1, p));
    assert(table(near, p, at) == Ok::<Table, Stop>(rows));
    lemma_cut_read(h.named[i].1, run.r, set, stored, p);
    let q = *p->Map_input;
    assert(gives_so(q, less, near, at.part(0), cols, part.series, part.may)) by {
        reveal(gives);
    }
    let before = table(near, q, at.part(0))->Ok_0;
    assert forall|k: int| 0 <= k < before.len() implies super::columns_proof::flat_row(
        (#[trigger] before[k]).row,
    ) by {
        reveal(tidy);
        assert(tidy_row(cols, before[k].row));
    }
    lemma_cut_rows(h.named[i].1, run.r, set, stored, p, near, at, before);
    let found = lemma_some_order(run.pipe.turns(), before);
    let got = Flow { cols, rows: in_turn(before, found), series: part.series };
    let led = super::steps::led_by(
        super::sources_proof::from_may(own, super::steps::source_of(sub)),
        1,
        own,
        sub.steps@,
        run.been,
        n,
    );
    let f = Flow { cols, rows: before, series: part.series };
    assert(part.may == turned(run.pipe.turns(), led));
    assert((part.may)(f));
    assert(got == Flow { rows: in_turn(f.rows, found), ..f });
    assert(led(got));
    let start = source_start(run.first, None, sub);
    assert(super::steps::begins(own, start, run.been) == super::sources_proof::from_may(
        own,
        super::steps::source_of(sub),
    ) && start.from == 1) by {
        reveal(super::steps::begins);
        reveal(source_start);
    }
    assert(walks(run.first, start, sub, run.been, n, own, cut));
    lemma_run(run.first, sub, run.been, own, cols, cut, n, got);
    assert(apart(cols)) by {
        reveal(tidy);
    }
    lemma_same_column(cols, name, before, rows, found);
    let values = got.rows.map_values(|r: Tuple| one(value_at(r.row, got.cols.known[name].stored)));
    assert(values =~= column_of(got.rows, stored));
}

/// The values of a column, each as it is read.
spec fn column_of(rows: Table, stored: Text) -> Seq<Value> {
    rows.map_values(|r: Tuple| one(value_at(r.row, stored)))
}

/// The rows in another order, without the keys of a `SORT`, have the same values there.
#[verifier::spinoff_prover]
proof fn lemma_same_column(cols: Columns, name: Text, before: Table, cut: Table, found: Seq<int>)
    requires
        apart(cols),
        cols.known.contains_key(name),
        is_order(found, before.len()),
        cut.len() == before.len(),
        forall|k: int|
            0 <= k < before.len() ==> value_cell((#[trigger] cut[k]).row) == one(
                value_at(before[k].row, cols.known[name].stored),
            ),
    ensures
        reordered(column_of(in_turn(before, found), cols.known[name].stored), column_values(cut)),
{
    let stored = cols.known[name].stored;
    let (had, values) = (column_of(in_turn(before, found), stored), column_values(cut));
    super::columns_proof::lemma_stored_kinds(cols, name);
    assert(had =~= crate::told::orders::turned(values, found)) by {
        assert forall|k: int| 0 <= k < found.len() implies #[trigger] had[k]
            == values[found[k]] by {
            crate::told::lemma_is_order(found, before.len());
            assert(0 <= found[k] < before.len());
            lemma_unsorted_at(before[found[k]].row, stored);
            assert(value_cell(cut[found[k]].row) == one(value_at(before[found[k]].row, stored)));
        }
    }
    let undo = crate::told::orders::lemma_turned_back(values, found);
    assert(values =~= undo.map_values(|k: int| had[k]));
}

} // verus!
