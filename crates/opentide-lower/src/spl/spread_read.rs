//! How the nodes of an `mvexpand` are read, and what they give: the table that
//! [`spread_said`](super::spread_said) tells of ([`lemma_nodes_give`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, is_order, taken};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one, with};
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

use super::cells::is_plain_row;
use super::firsts::lemma_reads_order;
use super::flows::{as_told, flow_in, flowing, is_row, may_run, order_known, rows_in, ways};
use super::held::{Whole, is_flat};
use super::mapped::{made_row, maps, no_names};
use super::meaning::Layout;
use super::meaning::stages::Flow;
use super::meaning::stages::rows::at as at_of;
use super::pins::is_read;
use super::spread_said::{
    are_alike, filled, given_by, has_place, in_line, is_early, lemma_opened_rows, lemma_rows,
    opening, opens, or_else, place_name, row_name, spread_rows,
};
use super::table::{Running, keys_of, runs_by};
use crate::form::{Agg, Frame, Predicate, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, is_node, lemma_agg, lemma_aggregate_says, lemma_expand_says, lemma_set,
    lemma_window_says, two,
};
use crate::made::{lemma_absent, lemma_there, says, says_plan, says_term};
use crate::told::expanded::{lemma_expand_tells, spread};
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
use crate::told::rows::{directions, is_sorted, lemma_filter_on, lemma_map_on, set_on, within};
use crate::told::windows::{lemma_numbered_on, numbered};
use crate::told::{gives, kept, tells, true_when, worth};

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- How they are read
/// The members of the node that numbers the rows.
pub open spec fn numbering(input: formal::Json, order: formal::Json) -> Seq<(Text, formal::Json)> {
    seq![
        ("input"@, input),
        ("partition"@, formal::Json::List(Seq::empty())),
        ("order"@, order),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(seq![aggregate_json("$row"@, Agg::RowNumber)])),
    ]
}

/// Whether a node numbers the rows of its input in the order of some keys.
pub(in crate::spl) open spec fn numbers(
    j: formal::Json,
    input: formal::Json,
    keys: Seq<(Term, bool)>,
) -> bool {
    exists|order: formal::Json| #[trigger]
        runs_by(order, keys) && is_node(j, "window"@, numbering(input, order))
}

/// What such a node is read as.
spec fn is_numbering(p: means::Plan, input: formal::Json, keys: Seq<(Term, bool)>) -> bool {
    p matches means::Plan::Window { input: q, partition, order, before, after, aggs, .. } && {
        &&& says_plan(input, *q)
        &&& partition.terms.len() == 0
        &&& before is None && after is None
        &&& aggs.len() == 1 && aggs[0].agg is RowNumber && aggs[0].name == row_name()
        &&& order matches means::Choice::Set(all) && all.len() == keys.len() && (forall|i: int|
            0 <= i < keys.len() ==> says_term((#[trigger] keys[i]).0.formal(), all[i].by))
            && forall|e: opentide_semantics::env::Env| #[trigger] directions(e, all) == ways(keys)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_reads_numbers(
    j: formal::Json,
    input: formal::Json,
    keys: Seq<(Term, bool)>,
    p: means::Plan,
)
    requires
        numbers(j, input, keys),
        says_plan(j, p),
    ensures
        is_numbering(p, input, keys),
{
    letters!["node" "input" "partition" "order" "frame" "aggs" "reset" "window" "name" "agg"];
    let order = choose|order: formal::Json| #[trigger]
        runs_by(order, keys) && is_node(j, "window"@, numbering(input, order));
    let one = aggregate_json("$row"@, Agg::RowNumber);
    let of = numbering(input, order);
    let all = seq![("node"@, formal::Json::Str("window"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "partition"@) == member(all, "partition"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "aggs"@) == member(all, "aggs"@));
    assert(get(j, "reset"@) == member(all, "reset"@));
    lemma_window_says(j, p);
    let a = p->Window_aggs[0];
    assert(seq![one][0] == one);
    lemma_aggregate_says(one, a);
    lemma_agg("$row"@, Agg::RowNumber, one, a.agg);
    let own = one->Object_0;
    lemma_there(own, 0);
    assert(own[0] == ("name"@, formal::Json::Str("$row"@)));
    lemma_reads_order(order, keys, p->Window_order);
}

/// The members of the node that opens a field.
pub open spec fn opener(input: formal::Json, c: Text) -> Seq<(Text, formal::Json)> {
    seq![
        ("input"@, input),
        (
            "columns"@,
            formal::Json::List(
                seq![formal::Json::List(seq![formal::Json::Str(c), formal::Json::Str(c)])],
            ),
        ),
        ("index"@, formal::Json::Str("$index"@)),
        ("missing"@, DropKeep::Keep.formal()),
        ("empty"@, DropKeep::Drop.formal()),
        ("maps"@, Maps::One.formal()),
    ]
}

/// What such a node is read as.
#[verifier::spinoff_prover]
proof fn lemma_reads_opener(j: formal::Json, input: formal::Json, c: Text, p: means::Plan)
    requires
        is_node(j, "expand"@, opener(input, c)),
        says_plan(j, p),
    ensures
        p matches means::Plan::Expand { input: q, columns, index, missing, empty, maps } && {
            &&& says_plan(input, *q)
            &&& columns == seq![(c, c)]
            &&& index == Some(place_name())
            &&& missing == means::Choice::Set(DropKeep::Keep)
            &&& empty == means::Choice::Set(DropKeep::Drop)
            &&& maps == means::Choice::Set(Maps::One)
        },
{
    letters!["node" "input" "columns" "index" "missing" "empty" "maps" "expand"];
    let of = opener(input, c);
    let all = seq![("node"@, formal::Json::Str("expand"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_there(all, 6);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "columns"@) == member(all, "columns"@));
    assert(get(j, "index"@) == member(all, "index"@));
    assert(get(j, "missing"@) == member(all, "missing"@));
    assert(get(j, "empty"@) == member(all, "empty"@));
    assert(get(j, "maps"@) == member(all, "maps"@));
    lemma_expand_says(j, p);
    lemma_set(DropKeep::Keep, p->Expand_missing);
    lemma_set(DropKeep::Drop, p->Expand_empty);
    lemma_set(Maps::One, p->Expand_maps);
    lemma_one_pair(c, p->Expand_columns);
}

/// One pair of names is read as it is.
proof fn lemma_one_pair(c: Text, read: Seq<(Text, Text)>)
    requires
        form::two_names(
            formal::Json::List(
                seq![formal::Json::List(seq![formal::Json::Str(c), formal::Json::Str(c)])],
            ),
        ) == Some(read),
    ensures
        read == seq![(c, c)],
{
    reveal(form::two_names);
    assert(read =~= seq![(c, c)]);
}

// ---- What they give
/// Whether rows are those of an `mvexpand` of a table that is allowed: in line, and each like one
/// that the meaning says.
pub(in crate::spl) open spec fn spread_from(
    of: Whole,
    cols: Layout,
    c: Text,
    most: nat,
    other: spec_fn(Ground) -> Value,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Tuples) -> bool {
    |g: Ground, rows: Tuples|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_in(g, of, was) && {
                let out = rows.map_values(|t: Tuple| t.row);
                in_line(out, 1) && are_alike(
                    out,
                    was.rows.map_values(|row: Record| given_by(row, c, most, other(g))).flatten(),
                )
            }
}

/// The rows of a table in an order, each with its number.
spec fn numbered_rows(rows: Tuples, turn: Seq<int>) -> Tuples {
    Seq::new(rows.len(), |i: int| numbered(rows[turn[i]], row_name(), i))
}

/// The node that numbers the rows gives them in an order of the table.
#[verifier::spinoff_prover]
proof fn lemma_numbered_told(
    all: Names,
    of: Whole,
    cols: Layout,
    input: formal::Json,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    w: World,
    p: means::Plan,
    at: Scope,
) -> (r: (Tuples, Seq<int>))
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order is By,
        has_plans(w, all),
        is_numbering(p, input, keys_of(order)),
    ensures
        is_order(r.1, r.0.len()),
        gives_table(w, p, at) == Ok::<Tuples, opentide_semantics::env::Stop>(
            numbered_rows(r.0, r.1),
        ),
        may(ground(w), flow_in(cols, r.0, r.1)),
        rows_in(ground(w), of, flow_in(cols, r.0, r.1)),
{
    let keys = keys_of(order);
    let told = as_told(of, cols, order, values, may);
    let g = ground(w);
    let (q, by) = (*p->Window_input, p->Window_order->Set_0);
    lemma_table_of(w, input, q, at.part(0), all, told);
    let rows = gives_table(w, q, at.part(0))->Ok_0;
    let of_row = |row: Record| values(g, row);
    let good = |row: Record| is_plain_row(row);
    assert(flowing(g, of, cols, order, values, may, rows));
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        assert(is_row(g, of, cols, rows[i].row));
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < by.len() implies #[trigger] gives(
        w,
        by[k].by,
        here,
        of_row(here.row)[k],
    ) by {
        assert(worth(w, keys[k].0, here, values(g, here.row)[k]));
    }
    assert forall|row: Record| #[trigger] of_row(row).len() == by.len() by {
        assert(values(g, row).len() == keys.len());
    }
    lemma_numbered_on(w, p, at, of_row, good);
    let out = gives_table(w, p, at)->Ok_0;
    let turn = choose|turn: Seq<int>| #[trigger]
        is_order(turn, rows.len()) && is_sorted(rows, turn, directions(w.env, by), of_row) && out
            == Seq::new(rows.len(), |i: int| numbered(rows[turn[i]], p->Window_aggs[0].name, i));
    assert(out =~= numbered_rows(rows, turn));
    assert(may_run(g, order, values, rows, turn));
    let f = flow_in(cols, rows, turn);
    assert forall|i: int| 0 <= i < f.rows.len() implies is_row(
        g,
        of,
        f.cols,
        #[trigger] f.rows[i],
    ) by {
        assert(f.rows[i] == rows[turn[i]].row);
    }
    (rows, turn)
}

/// What the nodes of an `mvexpand` give.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_nodes_give(
    all: Names,
    of: Whole,
    cols: Layout,
    input: formal::Json,
    j: formal::Json,
    a: formal::Json,
    b: formal::Json,
    d: formal::Json,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    c: Text,
    most: nat,
    test: Predicate,
    value: Term,
    other: spec_fn(Ground) -> Value,
)
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order is By,
        numbers(a, input, keys_of(order)),
        is_node(b, "expand"@, opener(a, c)),
        most == 0 ==> d == b,
        most > 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(d, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
                b,
                *q,
            ) && says(test.formal(), condition)),
        most > 0 ==> forall|w: World, here: Scope| #[trigger]
            has_plans(w, all) && has_place(here.row) ==> #[trigger] true_when(
                w,
                test,
                here,
                is_early(most)(here.row),
            ),
        maps(j, d, seq![(c, value.formal())], None, no_names()),
        forall|w: World, here: Scope|
            has_plans(w, all) && is_plain_row(here.row) ==> #[trigger] worth(
                w,
                value,
                here,
                or_else(at_of(here.row, c), other(ground(w))),
            ),
        forall|g: Ground| is_flat(one(#[trigger] other(g))),
        is_read(c),
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> opens(f.rows[i], c),
    ensures
        table_of(j, all, spread_from(of, cols, c, most, other, may)),
{
    hide(opens);
    hide(given_by);
    hide(filled);
    hide(is_early);
    hide(in_line);
    reveal(table_of);
    let next = spread_from(of, cols, c, most, other, may);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, all) && #[trigger] says_plan(j, p) implies (#[trigger] gives_table(
        w,
        p,
        at,
    ) matches Ok(rows) && next(ground(w), rows)) by {
        let g = ground(w);
        let cut = *p->Map_input;
        let under = at.part(0);
        let (open, below) = if most == 0 {
            (cut, under)
        } else {
            (*cut->Filter_input, under.part(0))
        };
        assert(says_plan(b, open));
        lemma_reads_opener(b, a, c, open);
        let n = *open->Expand_input;
        lemma_reads_numbers(a, input, keys_of(order), n);
        let (had, turn) = lemma_numbered_told(
            all,
            of,
            cols,
            input,
            order,
            values,
            may,
            w,
            n,
            below.part(0),
        );
        let was = flow_in(cols, had, turn);
        let rows = numbered_rows(had, turn);
        assert forall|i: int| 0 <= i < was.rows.len() implies opens(#[trigger] was.rows[i], c) by {
            assert(may(g, was));
        }
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).row == with(
            was.rows[i],
            row_name(),
            Value::Int(i + 1),
        ) by {
            assert(was.rows[i] == had[turn[i]].row);
        }
        lemma_expand_tells(w, open, below, rows);
        let opened = spread(rows, opening(c));
        assert(gives_table(w, open, below) == Ok::<Tuples, opentide_semantics::env::Stop>(opened));
        lemma_opened_rows(rows, c, was.rows);
        let some = kept(opened, is_early(most));
        if most > 0 {
            let condition = cut->Filter_condition;
            assert forall|here: Scope|
                within(here, under) && has_place(here.row) implies #[trigger] tells(
                w,
                condition,
                here,
                is_early(most)(here.row),
            ) by {
                assert(true_when(w, test, here, is_early(most)(here.row)));
            }
            lemma_filter_on(w, cut, under, is_early(most), |row: Record| has_place(row));
        } else {
            reveal(is_early);
            lemma_all_kept(opened, is_early(most));
        }
        assert(gives_table(w, cut, under) == Ok::<Tuples, opentide_semantics::env::Stop>(some));
        let set = p->Map_set;
        let v = other(g);
        let worths = |row: Record| seq![or_else(at_of(row, c), v)];
        assert forall|here: Scope, k: int|
            within(here, at) && is_plain_row(here.row) && 0 <= k
                < set.len() implies #[trigger] gives(w, set[k].1, here, worths(here.row)[k]) by {
            assert(worth(w, value, here, or_else(at_of(here.row, c), other(ground(w)))));
        }
        assert forall|i: int| 0 <= i < some.len() implies is_plain_row(
            (#[trigger] some[i]).row,
        ) by {
            lemma_kept_among(opened, is_early(most), i);
        }
        lemma_map_on(w, p, at, worths, |row: Record| is_plain_row(row));
        let pairs = seq![(c, value.formal())];
        let out = spread_rows(rows, c, pairs, v, most);
        let got = gives_table(w, p, at)->Ok_0;
        assert(got =~= out) by {
            assert forall|i: int| 0 <= i < some.len() implies #[trigger] got[i] == out[i] by {
                let row = some[i].row;
                reveal(filled);
                assert(Seq::new(1, |k: int| (pairs[k].0, worths(row)[k])) =~= Seq::new(
                    set.len(),
                    |k: int| (set[k].0, worths(row)[k]),
                ));
                assert(filled(c, pairs, v)(row) == set_on(row, set, None, no_names(), worths(row)));
            }
        }
        lemma_rows(rows, c, pairs, v, most, was.rows);
        assert(may(g, was) && was.cols == cols);
        assert(next(g, got));
    }
}

/// With no limit every row stays.
proof fn lemma_all_kept(rows: Tuples, holds: spec_fn(Record) -> bool)
    requires
        forall|row: Record| #[trigger] holds(row),
    ensures
        kept(rows, holds) == rows,
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_all_kept(rows.drop_last(), holds);
        assert(rows.drop_last().push(rows.last()) =~= rows);
    } else {
        assert(kept(rows, holds) =~= rows);
    }
}

/// A row that a filter keeps is one of its input.
proof fn lemma_kept_among(rows: Tuples, holds: spec_fn(Record) -> bool, i: int)
    requires
        0 <= i < kept(rows, holds).len(),
    ensures
        exists|k: int| 0 <= k < rows.len() && #[trigger] rows[k] == kept(rows, holds)[i],
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        if i < kept(rest, holds).len() {
            lemma_kept_among(rest, holds, i);
            let k = choose|k: int|
                0 <= k < rest.len() && #[trigger] rest[k] == kept(rest, holds)[i];
            assert(rows[k] == rest[k]);
        } else {
            assert(rows[rows.len() - 1] == rows.last());
        }
    }
}

} // verus!
