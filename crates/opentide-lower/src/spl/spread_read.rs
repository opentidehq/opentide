//! How the nodes of an `mvexpand` are read, and what they give: the table that
//! [`spread_said`](super::spread_said) tells of ([`lemma_nodes_give`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::aggregated;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, is_order, taken};
use opentide_semantics::form;
use opentide_semantics::function::present;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, listed, one, over, with};
use opentide_semantics::words::{DropKeep, ListKey, Maps};
use vstd::prelude::*;

#[allow(unused_imports)]
use super::cells::{is_plain_row, lemma_one_twice, lemma_reads_itself, lemma_written};
use super::firsts::lemma_reads_order;
use super::flows::{as_told, flow_in, flowing, is_row, may_run, order_known, rows_in, ways};
use super::held::{Whole, is_flat};
use super::mapped::{made_row, maps, no_names};
use super::meaning::Layout;
use super::meaning::stages::Flow;
use super::meaning::stages::rows::{at as at_of, expanded_missing, some_has};
use super::pins::is_read;
use super::spread_said::{
    are_alike, filled, given_by, has_place, have_name, have_said, in_line, is_early,
    lemma_alike_follow, lemma_counted_rows, lemma_names, lemma_opened_rows, lemma_rows, opening,
    opens, or_else, place_name, row_name, spread_rows,
};
use super::table::{Running, keys_of, reads, runs_by};
use crate::form::{Agg, Frame, Predicate, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, is_node, lemma_agg, lemma_aggregate_says, lemma_expand_says, lemma_frame,
    lemma_set, lemma_window_says, says_aggregate,
};
use crate::made::{lemma_absent, lemma_there, says, says_plan, says_term};
use crate::told::expanded::{lemma_expand_tells, spread};
use crate::told::groups::is_said;
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
use crate::told::rows::{directions, is_sorted, lemma_filter_on, lemma_map_on, set_on, within};
use crate::told::windows::{
    frame_rows, frames_by, is_over, is_said_at, lemma_window_whole, reads_over,
};
use crate::told::{gives, kept, tells, true_when, worth};

verus! {

// ---- How they are read
/// The members of the node that counts the rows that have the field, and numbers them.
pub open spec fn numbering(input: formal::Json, order: formal::Json, field: Term) -> Seq<
    (Text, formal::Json),
> {
    seq![
        ("input"@, input),
        ("partition"@, formal::Json::List(Seq::empty())),
        ("order"@, order),
        ("frame"@, Frame::All.formal()),
        (
            "aggs"@,
            formal::Json::List(
                seq![
                    aggregate_json("$have"@, Agg::Count(field)),
                    aggregate_json("$row"@, Agg::RowNumber),
                ],
            ),
        ),
    ]
}

/// Whether a node counts the rows of its input that have the field, and numbers all in the order
/// of some keys.
pub(in crate::spl) open spec fn numbers(
    j: formal::Json,
    input: formal::Json,
    keys: Seq<(Term, bool)>,
    c: Text,
) -> bool {
    exists|order: formal::Json, field: Term|
        #![trigger runs_by(order, keys), reads(field, c)]
        runs_by(order, keys) && reads(field, c) && is_node(
            j,
            "window"@,
            numbering(input, order, field),
        )
}

/// What such a node is read as.
spec fn is_numbering(
    p: means::Plan,
    input: formal::Json,
    keys: Seq<(Term, bool)>,
    c: Text,
) -> bool {
    p matches means::Plan::Window { input: q, partition, order, frame, before, after, aggs } && {
        &&& says_plan(input, *q)
        &&& partition.terms.len() == 0
        &&& partition.missing is None
        &&& partition.list == means::Choice::Set(ListKey::Whole)
        &&& frame is All
        &&& before is None && after is None
        &&& aggs.len() == 2
        &&& is_bare(aggs[0]) && aggs[0].agg is Count && aggs[0].name == have_name()
        &&& aggs[0].of matches Some(x) && exists|field: Term| #[trigger]
            reads(field, c) && says_term(field.formal(), x)
        &&& is_bare(aggs[1]) && aggs[1].agg is RowNumber && aggs[1].name == row_name()
        &&& aggs[1].of is None
        &&& order matches means::Choice::Set(all) && all.len() == keys.len() && (forall|i: int|
            0 <= i < keys.len() ==> says_term((#[trigger] keys[i]).0.formal(), all[i].by))
            && forall|e: opentide_semantics::env::Env| #[trigger] directions(e, all) == ways(keys)
    }
}

/// Whether an aggregate reads every row of the frame, as it is.
pub open spec fn is_bare(a: means::Aggregate) -> bool {
    !a.each && a.order is None && a.estimate is None && a.condition is None
}

spec fn plan_input(p: means::Plan, input: formal::Json) -> bool {
    p matches means::Plan::Window { input: q, .. } && says_plan(input, *q)
}

spec fn plan_whole(p: means::Plan) -> bool {
    p matches means::Plan::Window { partition, frame, before, after, .. } && {
        &&& partition.terms.len() == 0
        &&& partition.missing is None
        &&& partition.list == means::Choice::Set(ListKey::Whole)
        &&& frame is All
        &&& before is None && after is None
    }
}

spec fn plan_aggs(p: means::Plan, c: Text) -> bool {
    p matches means::Plan::Window { aggs, .. } && {
        &&& aggs.len() == 2
        &&& is_bare(aggs[0]) && aggs[0].agg is Count && aggs[0].name == have_name()
        &&& aggs[0].of matches Some(x) && exists|field: Term| #[trigger]
            reads(field, c) && says_term(field.formal(), x)
        &&& is_bare(aggs[1]) && aggs[1].agg is RowNumber && aggs[1].name == row_name()
        &&& aggs[1].of is None
    }
}

spec fn plan_order(p: means::Plan, keys: Seq<(Term, bool)>) -> bool {
    p matches means::Plan::Window { order, .. } && (order matches means::Choice::Set(all)
        && all.len() == keys.len() && (forall|i: int|
        0 <= i < keys.len() ==> says_term((#[trigger] keys[i]).0.formal(), all[i].by)) && forall|
        e: opentide_semantics::env::Env,
    | #[trigger]
        directions(e, all) == ways(keys))
}

/// A count that a node makes is read as one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_reads_count(
    j: formal::Json,
    name: Text,
    field: Term,
    a: means::Aggregate,
)
    requires
        j == aggregate_json(name, Agg::Count(field)),
        says_aggregate(j, a),
    ensures
        is_bare(a) && a.agg is Count && a.name == name,
        a.of matches Some(x) && says_term(field.formal(), x),
{
    letters!["name" "agg" "of" "where" "elements" "skip_missing" "empty" "order" "max" "estimate"];
    lemma_aggregate_says(j, a);
    lemma_agg(name, Agg::Count(field), j, a.agg);
    let own = j->Object_0;
    lemma_there(own, 0);
    lemma_there(own, 2);
    lemma_absent(own);
    assert(own[0] == ("name"@, formal::Json::Str(name)));
    assert(own[2] == ("of"@, field.formal()));
}

/// The number that it makes is.
#[verifier::spinoff_prover]
proof fn lemma_reads_row(j: formal::Json, a: means::Aggregate)
    requires
        j == aggregate_json("$row"@, Agg::RowNumber),
        says_aggregate(j, a),
    ensures
        is_bare(a) && a.agg is RowNumber && a.name == row_name() && a.of is None,
{
    letters!["name" "agg" "of" "where" "elements" "skip_missing" "empty" "order" "max" "estimate"];
    lemma_aggregate_says(j, a);
    lemma_agg("$row"@, Agg::RowNumber, j, a.agg);
    let own = j->Object_0;
    lemma_there(own, 0);
    lemma_absent(own);
    assert(own[0] == ("name"@, formal::Json::Str("$row"@)));
}

#[verifier::spinoff_prover]
proof fn lemma_reads_numbers(
    j: formal::Json,
    input: formal::Json,
    keys: Seq<(Term, bool)>,
    c: Text,
    p: means::Plan,
)
    requires
        numbers(j, input, keys, c),
        says_plan(j, p),
    ensures
        is_numbering(p, input, keys, c),
{
    letters!["node" "input" "partition" "order" "frame" "aggs" "reset" "window" "name" "agg"];
    letters!["before" "after" "missing_key" "list_key"];
    let (order, field) = choose|order: formal::Json, field: Term|
        #![trigger runs_by(order, keys), reads(field, c)]
        runs_by(order, keys) && reads(field, c) && is_node(
            j,
            "window"@,
            numbering(input, order, field),
        );
    let (have, row) = (
        aggregate_json("$have"@, Agg::Count(field)),
        aggregate_json("$row"@, Agg::RowNumber),
    );
    let of = numbering(input, order, field);
    let all = seq![("node"@, formal::Json::Str("window"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "partition"@) == member(all, "partition"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "frame"@) == member(all, "frame"@));
    assert(get(j, "aggs"@) == member(all, "aggs"@));
    assert(get(j, "reset"@) == member(all, "reset"@));
    assert(get(j, "before"@) == member(all, "before"@));
    assert(get(j, "after"@) == member(all, "after"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    lemma_window_says(j, p);
    lemma_frame(Frame::All, p->Window_frame);
    assert(seq![have, row][0] == have && seq![have, row][1] == row);
    let (a, b) = (p->Window_aggs[0], p->Window_aggs[1]);
    lemma_reads_count(have, have_name(), field, a);
    lemma_reads_row(row, b);
    lemma_reads_order(order, keys, p->Window_order);
    assert(reads(field, c) && says_term(field.formal(), a.of->0));
    assert(plan_input(p, input));
    assert(plan_whole(p));
    assert(plan_aggs(p, c));
    assert(plan_order(p, keys));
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
pub(in crate::spl) proof fn lemma_reads_opener(
    j: formal::Json,
    input: formal::Json,
    c: Text,
    p: means::Plan,
)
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
    may: spec_fn(Ground, Flow) -> bool,
    stays: spec_fn(Ground) -> bool,
) -> spec_fn(Ground, Tuples) -> bool {
    |g: Ground, rows: Tuples|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_in(g, of, was) && {
                let out = rows.map_values(|t: Tuple| t.row);
                in_line(out, 1) && are_alike(out, spread_said_of(was.rows, c, most, stays(g)))
            }
}

/// The rows that each of some rows gives, one after the other, where the field `stays` a column
/// with no value in it or does not.
pub(in crate::spl) open spec fn spread_said_of(
    rows: Seq<Record>,
    c: Text,
    most: nat,
    stays: bool,
) -> Seq<Record> {
    let other = expanded_missing(some_has(rows, c) || stays, c);
    rows.map_values(|row: Record| given_by(row, c, most, other)).flatten()
}

/// A count that the node made of the rows is more than none where one of them has the field.
pub(in crate::spl) proof fn lemma_some_counted(
    e: opentide_semantics::env::Env,
    a: means::Aggregate,
    rows: Tuples,
    turn: Seq<int>,
    c: Text,
    v: Value,
)
    requires
        a.agg is Count,
        is_order(turn, rows.len()),
        is_said(e, a, rows, turn, Some(|row: Record| at_of(row, c)), v),
    ensures
        v matches Value::Int(k) && k >= 0 && (k > 0) == some_has(flow_rows(rows, turn), c),
{
    let value = |row: Record| at_of(row, c);
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, turn.len()) && {
            let every = order.map_values(|i: int| one(value(rows[turn[i]].row)));
            v == aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| one(value(rows[turn[i]].row)));
    let there = |x: Value| !(x is Missing);
    let read = present(every);
    assert(v == Value::Int(read.len() as int));
    let was = flow_rows(rows, turn);
    assert forall|k: int| 0 <= k < every.len() implies #[trigger] every[k] == at_of(
        was[order[k]],
        c,
    ) by {
        assert(0 <= order[k] < turn.len());
        lemma_one_twice(column_of_row(was[order[k]], c));
    }
    broadcast use vstd::seq_lib::group_filter_ensures;

    if read.len() > 0 {
        let x = read[0];
        assert(every.filter(there).contains(x));
        every.lemma_filter_contains_rev(there, x);
        let k = choose|k: int| 0 <= k < every.len() && every[k] == x;
        assert(!(at_of(was[order[k]], c) is Missing));
    }
    if some_has(was, c) {
        let i = choose|i: int| 0 <= i < was.len() && !(at_of(#[trigger] was[i], c) is Missing);
        assert(order.contains(i)) by {
            lemma_order_has(order, turn.len(), i);
        }
        let k = choose|k: int| 0 <= k < order.len() && order[k] == i;
        assert(every[k] == at_of(was[i], c));
        assert(there(every[k]));
        assert(every.filter(there).contains(every[k]));
    }
}

/// An order of some numbers has each.
pub(in crate::spl) proof fn lemma_order_has(order: Seq<int>, n: nat, i: int)
    requires
        is_order(order, n),
        0 <= i < n,
    ensures
        order.contains(i),
{
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, n as int);
    let all = vstd::set_lib::set_int_range(0, n as int);
    assert(order.to_set().subset_of(all)) by {
        assert forall|x: int| #[trigger] order.to_set().contains(x) implies all.contains(x) by {
            let k = choose|k: int| 0 <= k < order.len() && order[k] == x;
            assert(0 <= order[k] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), all);
    assert(all.contains(i));
}

/// What is read of a column of a row.
spec fn column_of_row(row: Record, c: Text) -> Value {
    column(Value::Map(row), c)
}

/// The rows of a table in an order.
pub(in crate::spl) open spec fn flow_rows(rows: Tuples, turn: Seq<int>) -> Seq<Record> {
    Seq::new(rows.len(), |i: int| rows[turn[i]].row)
}

/// The node that counts and numbers the rows gives them in an order of the table, each with
/// whether some row has the field, and its number.
#[verifier::spinoff_prover]
proof fn lemma_numbered_told(
    all: Names,
    of: Whole,
    cols: Layout,
    input: formal::Json,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    c: Text,
    w: World,
    p: means::Plan,
    at: Scope,
) -> (r: (Flow, Seq<Record>, Tuples))
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order is By,
        is_read(c),
        has_plans(w, all),
        is_numbering(p, input, keys_of(order), c),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, opentide_semantics::env::Stop>(r.2),
        may(ground(w), r.0),
        r.0.cols == cols,
        rows_in(ground(w), of, r.0),
        r.1.len() == r.0.rows.len() == r.2.len(),
        forall|i: int|
            0 <= i < r.1.len() ==> have_said(#[trigger] r.1[i], some_has(r.0.rows, c)) && r.1[i]
                == with(r.0.rows[i], have_name(), at_of(r.1[i], have_name())),
        forall|i: int|
            0 <= i < r.2.len() ==> (#[trigger] r.2[i]).row == with(
                r.1[i],
                row_name(),
                Value::Int(i + 1),
            ),
{
    hide(is_row);
    let keys = keys_of(order);
    let told = as_told(of, cols, order, values, may);
    let g = ground(w);
    let (q, by, aggs) = (*p->Window_input, p->Window_order->Set_0, p->Window_aggs);
    lemma_table_of(w, input, q, at.part(0), all, told);
    let rows = gives_table(w, q, at.part(0))->Ok_0;
    let of_row = |row: Record| values(g, row);
    let good = |row: Record| is_plain_row(row);
    assert(flowing(g, of, cols, order, values, may, rows));
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        assert(is_row(g, of, cols, rows[i].row));
        reveal(is_row);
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
    let value = |row: Record| at_of(row, c);
    let read: Seq<Option<spec_fn(Record) -> Value>> = seq![Some(value), None];
    let meets: Seq<Option<spec_fn(Record) -> bool>> = seq![None, None];
    let span = |row: Record| Value::Missing;
    let frame = p->Window_frame;
    let x = aggs[0].of->0;
    let field = choose|field: Term| #[trigger] reads(field, c) && says_term(field.formal(), x);
    assert(reads_over(w, aggs, at, read, meets, good)) by {
        assert forall|here: Scope, k: int|
            #![trigger within(here, at), aggs[k]]
            within(here, at) && good(here.row) && 0 <= k < aggs.len() implies {
            &&& aggs[k].of matches Some(t) ==> gives(w, t, here, (read[k]->Some_0)(here.row))
            &&& aggs[k].condition matches Some(q) ==> tells(
                w,
                q,
                here,
                (meets[k]->Some_0)(here.row),
            )
        } by {
            if k == 0 {
                lemma_reads_itself(here.row, c);
                assert(worth(w, field, here, one(column(Value::Map(here.row), c))));
            }
        }
    }
    assert(frames_by(w, frame, at, span, good));
    lemma_window_whole(w, p, at, of_row, read, meets, span, good);
    let out = gives_table(w, p, at)->Ok_0;
    let turn = choose|turn: Seq<int>|
        #![trigger is_order(turn, rows.len())]
        {
            &&& is_order(turn, rows.len())
            &&& is_sorted(rows, turn, directions(w.env, by), of_row)
            &&& forall|i: int|
                0 <= i < rows.len() ==> is_over(
                    w.env,
                    rows,
                    aggs,
                    frame,
                    span,
                    read,
                    meets,
                    turn,
                    i,
                    #[trigger] out[i],
                )
        };
    assert(may_run(g, order, values, rows, turn));
    let f = flow_in(cols, rows, turn);
    assert forall|i: int| 0 <= i < f.rows.len() implies is_row(
        g,
        of,
        f.cols,
        #[trigger] f.rows[i],
    ) by {
        assert(f.rows[i] == rows[turn[i]].row);
        assert(is_row(g, of, cols, rows[turn[i]].row));
    }
    assert(f.rows =~= flow_rows(rows, turn));
    let counted = Seq::new(
        rows.len(),
        |i: int| with(f.rows[i], have_name(), at_of(out[i].row, have_name())),
    );
    assert forall|i: int| 0 <= i < rows.len() implies have_said(
        #[trigger] counted[i],
        some_has(f.rows, c),
    ) && counted[i] == with(f.rows[i], have_name(), at_of(counted[i], have_name())) && out[i].row
        == with(counted[i], row_name(), Value::Int(i + 1)) by {
        assert(f.rows[i] == rows[turn[i]].row);
        assert(good(rows[turn[i]].row));
        assert(is_over(w.env, rows, aggs, frame, span, read, meets, turn, i, out[i]));
        lemma_counted_row(w.env, rows, aggs, frame, span, c, turn, i, out[i]);
    }
    assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]).row == with(
        counted[i],
        row_name(),
        Value::Int(i + 1),
    ) by {
        assert(have_said(counted[i], some_has(f.rows, c)));
    }
    (f, counted, out)
}

/// One row that the node makes.
#[verifier::spinoff_prover]
proof fn lemma_counted_row(
    e: opentide_semantics::env::Env,
    rows: Tuples,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    span: spec_fn(Record) -> Value,
    c: Text,
    turn: Seq<int>,
    i: int,
    t: Tuple,
)
    requires
        frame is All,
        aggs.len() == 2,
        aggs[0].agg is Count && aggs[0].name == have_name(),
        aggs[1].agg is RowNumber && aggs[1].name == row_name(),
        is_order(turn, rows.len()),
        0 <= i < rows.len(),
        is_plain_row(rows[turn[i]].row),
        is_over(
            e,
            rows,
            aggs,
            frame,
            span,
            seq![Some(|row: Record| at_of(row, c)), None],
            seq![None, None],
            turn,
            i,
            t,
        ),
    ensures
        ({
            let row = with(rows[turn[i]].row, have_name(), at_of(t.row, have_name()));
            &&& have_said(row, some_has(flow_rows(rows, turn), c))
            &&& row == with(rows[turn[i]].row, have_name(), at_of(row, have_name()))
            &&& t.row == with(row, row_name(), Value::Int(i + 1))
        }),
{
    lemma_names();
    let was = rows[turn[i]].row;
    let value = |row: Record| at_of(row, c);
    let read: Seq<Option<spec_fn(Record) -> Value>> = seq![Some(value), None];
    let meets: Seq<Option<spec_fn(Record) -> bool>> = seq![None, None];
    let framed = frame_rows(e, frame, rows, span, turn, i);
    assert(framed == turn);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said_at(
                e,
                aggs[k],
                rows,
                turn,
                i,
                frame_rows(e, frame, rows, span, turn, i),
                read[k],
                meets[k],
                #[trigger] said[k],
            )) && t.row == over(was, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])));
    assert(is_said_at(e, aggs[0], rows, turn, i, framed, read[0], meets[0], said[0]));
    assert(is_said_at(e, aggs[1], rows, turn, i, framed, read[1], meets[1], said[1]));
    assert(said[1] == Value::Int(i + 1));
    lemma_some_counted(e, aggs[0], rows, turn, c, said[0]);
    let set = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    assert(set =~= seq![(have_name(), said[0]), (row_name(), said[1])]);
    assert(set.drop_last() =~= seq![(have_name(), said[0])]);
    assert(set.drop_last().drop_last() =~= Seq::<(Text, Value)>::empty());
    reveal_with_fuel(over, 3);
    let row = with(was, have_name(), said[0]);
    assert(t.row == with(row, row_name(), said[1]));
    let k = said[0]->Int_0;
    assert(is_flat(one(said[0]))) by {
        assert(listed(said[0]) =~= seq![said[0]]);
    }
    lemma_written(was, have_name(), said[0]);
    lemma_reads_itself(row, have_name());
    assert(at_of(row, have_name()) == said[0]);
    assert(is_flat(one(said[1]))) by {
        assert(listed(said[1]) =~= seq![said[1]]);
    }
    lemma_written(row, row_name(), said[1]);
    lemma_reads_itself(t.row, have_name());
    assert(at_of(t.row, have_name()) == said[0]);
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
    stays: spec_fn(Ground) -> bool,
)
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order is By,
        numbers(a, input, keys_of(order), c),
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
            has_plans(w, all) && is_counted_row(here.row) ==> #[trigger] worth(
                w,
                value,
                here,
                or_else(at_of(here.row, c), left_of(here.row, c, stays(ground(w)))),
            ),
        is_read(c),
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> opens(f.rows[i], c),
    ensures
        table_of(j, all, spread_from(of, cols, c, most, may, stays)),
{
    hide(opens);
    hide(given_by);
    hide(filled);
    hide(is_early);
    hide(in_line);
    reveal(table_of);
    let next = spread_from(of, cols, c, most, may, stays);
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
        lemma_reads_numbers(a, input, keys_of(order), c, n);
        let (was, counted, rows) = lemma_numbered_told(
            all,
            of,
            cols,
            input,
            order,
            values,
            may,
            c,
            w,
            n,
            below.part(0),
        );
        let some = some_has(was.rows, c);
        let stay = stays(g);
        let v = expanded_missing(some || stay, c);
        assert(is_flat(one(v))) by {
            assert(listed(v) =~= seq![v]);
        }
        assert forall|i: int| 0 <= i < was.rows.len() implies opens(#[trigger] was.rows[i], c) by {
            assert(may(g, was));
        }
        lemma_counted_rows(was.rows, counted, c, most, v, some);
        lemma_expand_tells(w, open, below, rows);
        let opened = spread(rows, opening(c));
        assert(gives_table(w, open, below) == Ok::<Tuples, opentide_semantics::env::Stop>(opened));
        lemma_opened_rows(rows, c, counted, some);
        let there = kept(opened, is_early(most));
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
        assert(gives_table(w, cut, under) == Ok::<Tuples, opentide_semantics::env::Stop>(there));
        let set = p->Map_set;
        let worths = |row: Record| seq![or_else(at_of(row, c), left_of(row, c, stay))];
        let good = |row: Record| is_counted_row(row) && have_said(row, some);
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
            w,
            set[k].1,
            here,
            worths(here.row)[k],
        ) by {
            assert(worth(w, value, here, or_else(at_of(here.row, c), left_of(here.row, c, stay))));
        }
        assert forall|i: int| 0 <= i < there.len() implies good((#[trigger] there[i]).row) by {
            lemma_kept_among(opened, is_early(most), i);
            let k = choose|k: int| 0 <= k < opened.len() && #[trigger] opened[k] == there[i];
            assert(has_place(opened[k].row) && have_said(opened[k].row, some));
        }
        lemma_map_on(w, p, at, worths, good);
        let pairs = seq![(c, value.formal())];
        let out = spread_rows(rows, c, pairs, v, most);
        let got = gives_table(w, p, at)->Ok_0;
        assert(got =~= out) by {
            assert forall|i: int| 0 <= i < there.len() implies #[trigger] got[i] == out[i] by {
                let row = there[i].row;
                reveal(filled);
                assert(good(row));
                assert(left_of(row, c, stay) == v);
                assert(Seq::new(1, |k: int| (pairs[k].0, worths(row)[k])) =~= Seq::new(
                    set.len(),
                    |k: int| (set[k].0, worths(row)[k]),
                ));
                assert(filled(c, pairs, v)(row) == set_on(row, set, None, no_names(), worths(row)));
            }
        }
        lemma_rows(rows, c, pairs, v, most, counted);
        lemma_alike_follow(
            got.map_values(|t: Tuple| t.row),
            counted.map_values(|row: Record| given_by(row, c, most, v)).flatten(),
            spread_said_of(was.rows, c, most, stay),
        );
        assert(may(g, was) && was.cols == cols);
        assert(next(g, got));
    }
}

/// Whether a row says how many rows have the field.
pub(in crate::spl) open spec fn is_counted_row(row: Record) -> bool {
    is_plain_row(row) && (at_of(row, have_name()) matches Value::Int(k) && k >= 0)
}

/// What a row without the field gets, by what the row says of the others, and by whether the field
/// `stays` a column with no value in it.
pub(in crate::spl) open spec fn left_of(row: Record, c: Text, stays: bool) -> Value {
    expanded_missing(at_of(row, have_name())->Int_0 > 0 || stays, c)
}

/// With no limit every row stays.
pub(in crate::spl) proof fn lemma_all_kept(rows: Tuples, holds: spec_fn(Record) -> bool)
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
pub(in crate::spl) proof fn lemma_kept_among(rows: Tuples, holds: spec_fn(Record) -> bool, i: int)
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
