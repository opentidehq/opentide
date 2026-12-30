//! What a `window` that numbers its rows gives: with no partition, each row of the input with its
//! place in the order, counted from 1, and the rows in that order.
//!
//! Only ghost code: a normal build has none of it.
use super::rows::{directions, is_sorted, lemma_ordered_rows, numbers, within};
use super::windowed::lemma_one_part;
use super::{gives, lemma_each, lemma_each_one, lemma_one_group};
use opentide_semantics::aggregate::AggregateOf;
use opentide_semantics::env::{Fate, Scope, Stop, Table, Tuple, each, each_row, is_order};
use opentide_semantics::equation::window_is;
use opentide_semantics::keys::{By, KeyedBy, Placed, grouped_by, ordered};
use opentide_semantics::meaning::{World, frame, keyed, ordering, says, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{self, FrameOf, parts, window, windowed};
use opentide_semantics::value::{Record, Text, Value, over};
use vstd::prelude::*;

verus! {

/// A row with its place, counted from 1.
pub open spec fn numbered_row(t: Tuple, name: Text, i: int) -> Tuple {
    Tuple { row: opentide_semantics::value::with(t.row, name, Value::Int(i + 1)), ..t }
}

/// The rows as an order has them, each with its place.
pub open spec fn numbered_rows(rows: Table, found: Seq<int>, name: Text) -> Table {
    Seq::new(found.len(), |i: int| numbered_row(rows[found[i]], name, i))
}

/// Whether a plan is a `window` that has the place of each row as its one aggregate: no
/// partition, an order the query says, and nothing that starts the places again.
pub open spec fn numbers_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: Seq<means::OrderKey>,
    name: Text,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    &&& p matches means::Plan::Window { partition, order, before, after, aggs, .. }
        && partition.terms.len() == 0 && order == means::Choice::Set(keys) && before is None
        && after is None && aggs.len() == 1 && aggs[0].agg is RowNumber && aggs[0].name == name
    &&& forall|here: Scope, k: int|
        within(here, at) && 0 <= k < keys.len() ==> #[trigger] gives(
            w,
            keys[k].by,
            here,
            values(here.row)[k],
        )
    &&& forall|row: Record| #[trigger] values(row).len() == keys.len()
}

/// The one row that a window gives for a place.
spec fn one_row(
    w: World,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    order: Seq<By>,
    rows: Table,
    part: Seq<Placed>,
    i: int,
    at: Scope,
) -> Fate<Table> {
    match each(
        aggs.len(),
        |a: int|
            windowed(
                w.env,
                aggs[a],
                frame,
                order,
                rows,
                part,
                i,
                at.part(1).site,
                at.part(3).part(part[i].row as nat),
            ),
    ) {
        Err(stop) => Err(stop),
        Ok(values) => {
            let t = rows[part[i].row];
            Ok(
                seq![
                    Tuple {
                        row: over(
                            t.row,
                            Seq::new(aggs.len(), |a: int| (aggs[a].agg.name, values[a])),
                        ),
                        ..t
                    },
                ],
            )
        },
    }
}

/// It is the row with its place.
proof fn lemma_one_row(
    w: World,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    order: Seq<By>,
    rows: Table,
    part: Seq<Placed>,
    i: int,
    at: Scope,
)
    requires
        aggs.len() == 1,
        aggs[0].agg.agg is RowNumber,
    ensures
        one_row(w, aggs, frame, order, rows, part, i, at) == Ok::<Table, Stop>(
            seq![numbered_row(rows[part[i].row], aggs[0].agg.name, i)],
        ),
{
    let f = |a: int|
        windowed(
            w.env,
            aggs[a],
            frame,
            order,
            rows,
            part,
            i,
            at.part(1).site,
            at.part(3).part(part[i].row as nat),
        );
    assert(f(0) == Ok::<Value, Stop>(Value::Int(i + 1)));
    lemma_each(1, f);
    let values = each(1, f)->Ok_0;
    let t = rows[part[i].row];
    let set = Seq::new(aggs.len(), |a: int| (aggs[a].agg.name, values[a]));
    assert(values[0] == Value::Int(i + 1)) by {
        assert(f(0) == Ok::<Value, Stop>(values[0]));
    }
    assert(set.last() == (aggs[0].agg.name, Value::Int(i + 1)));
    assert(set.drop_last() =~= Record::empty());
    reveal_with_fuel(over, 2);
}

/// The window of one group, of rows in an order.
#[verifier::spinoff_prover]
proof fn lemma_one_window(
    w: World,
    rows: Table,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    aggs: Seq<AggregateOf>,
    at: Scope,
    placed: Seq<Placed>,
)
    requires
        by.terms.len() == 0,
        aggs.len() == 1,
        aggs[0].agg.agg is RowNumber,
        placed.len() == rows.len(),
        ordered(w.env, order, rows, Seq::new(rows.len(), |i: int| i), at.part(1)) == Ok::<
            Seq<Placed>,
            Stop,
        >(placed),
    ensures
        window(w.env, rows, by, order, frame, None, None, aggs, at) == Ok::<Table, Stop>(
            numbered_rows(rows, numbers(placed), aggs[0].agg.name),
        ),
{
    hide(windowed);
    hide(ordered);
    hide(parts);
    hide(over);
    let name = aggs[0].agg.name;
    let want = numbered_rows(rows, numbers(placed), name);
    lemma_one_group(by, rows, at.part(0), rows.len());
    lemma_one_part(rows, placed, at.part(2));
    let split = seq![placed];
    let of_row = |i: int| one_row(w, aggs, frame, order, rows, placed, i, at);
    assert forall|i: int| 0 <= i < placed.len() implies #[trigger] of_row(i) == Ok::<Table, Stop>(
        seq![want[i]],
    ) by {
        lemma_one_row(w, aggs, frame, order, rows, placed, i, at);
    }
    lemma_each_one(placed.len(), of_row, want);
    assert(want.take(placed.len() as int) =~= want);
    reveal(window);
    reveal_with_fuel(each_row, 2);
    broadcast use opentide_semantics::reading::each_row_same;

    let of_part = |p: int|
        each_row(split[p].len(), |i: int| one_row(w, aggs, frame, order, rows, split[p], i, at));
    assert(of_part(0) == Ok::<Table, Stop>(want));
    assert(each_row(1, of_part) == Ok::<Table, Stop>(want)) by {
        assert(Seq::<Tuple>::empty() + want =~= want);
    }
    let got = window(w.env, rows, by, order, frame, None, None, aggs, at);
    if rows.len() == 0 {
        assert(got->Ok_0 =~= want);
    } else {
        assert(got->Ok_0 =~= want);
    }
}

/// "Every input row, with aggregates over its frame", where the aggregate is the row's place: the
/// rows come out as the order has them, each with its place, and the engine picks between those
/// that tie. It stops only where its input does.
pub proof fn lemma_numbered_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: Seq<means::OrderKey>,
    name: Text,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        numbers_rows(w, p, at, keys, name, values),
    ensures
        p matches means::Plan::Window { input, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|found: Seq<int>| #[trigger]
                is_order(found, rows.len()) && is_sorted(
                    rows,
                    found,
                    directions(w.env, keys),
                    values,
                ) && out == numbered_rows(rows, found, name),
        },
{
    window_is(w, p, at);
    if let means::Plan::Window {
        input,
        partition,
        order,
        frame: rows_of,
        before,
        after,
        aggs: list,
    } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let keys_by = keyed(w, partition);
            assert(keys_by.terms.len() == 0) by {
                reveal(opentide_semantics::meaning::keyed);
                reveal(opentide_semantics::meaning::reads);
            }
            assert(ordering(w, order) == opentide_semantics::meaning::by(w, keys)) by {
                reveal(opentide_semantics::meaning::ordering);
            }
            assert(says(w, before) is None && says(w, after) is None) by {
                reveal(opentide_semantics::meaning::says);
            }
            let of = opentide_semantics::meaning::aggs(w, list);
            assert(of.len() == 1 && of[0].agg == list[0]) by {
                reveal(opentide_semantics::meaning::aggs);
                reveal(opentide_semantics::meaning::agg);
            }
            let there = at.part(9);
            lemma_ordered_rows(w, keys, rows, at, there.part(1), values);
            let by = opentide_semantics::meaning::by(w, keys);
            let all = Seq::new(rows.len(), |i: int| i);
            let placed = ordered(w.env, by, rows, all, there.part(1))->Ok_0;
            lemma_one_window(w, rows, keys_by, by, frame(w, rows_of), of, there, placed);
            assert(is_order(numbers(placed), rows.len()));
        }
    }
}

} // verus!
