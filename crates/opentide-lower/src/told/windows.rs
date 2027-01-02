//! What the nodes that put tables one after the other, open a list into rows, or
//! set columns over a part of the rows give of their input's rows.
//!
//! What is proved: a `union` with no tag gives the rows of its inputs, one input
//! after the other. A `window` with no keys whose one aggregate is `row_number`
//! gives the rows of its input in the order of its keys, each with its place from
//! 1. An `expand` of one column gives a row for each element of each row's list.
//! A `window` with any keys, order, frame and simple aggregates gives each row of its
//! input once, part by part, with what the aggregates say for its place. Each stops
//! only where an input does.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{AggregateOf, Item, aggregate, items_of, own_scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Site, Table, both, is_order, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{expand_is, union_is, window_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::placed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    Reads, against, as_keys, as_ordered, choices, different_keys, distance, first_in, keys_of,
    last_in, product,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{says, tables};
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Record, column, key_lists, key_maps, keys, lemma_one_is_the_same_key, listed, one,
    over, texts, turned, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, DropKeep, Edges, ListKey, Maps, MissingKey, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::groups::is_said;
#[cfg(verus_keep_ghost)]
use super::rows::{directions, is_sorted, stands, within};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ---- `union`
/// What the input with this number gives, read in its own place.
pub open spec fn input_table(w: World, inputs: Seq<means::Plan>, at: Scope, i: int) -> Fate<Table> {
    table(w, inputs[i], at.part(i as nat))
}

/// The tables of the inputs, in their order, where each has one.
pub open spec fn input_tables(w: World, inputs: Seq<means::Plan>, at: Scope) -> Seq<Table> {
    Seq::new(inputs.len(), |i: int| input_table(w, inputs, at, i)->Ok_0)
}

/// "Every row of every input": a `union` with no tag gives the rows of its inputs,
/// one input after the other. It stops as the first input that stops does, and
/// only then.
pub proof fn lemma_union_tells(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Union { tag, .. } && tag is None,
    ensures
        p matches means::Plan::Union { inputs, .. } && {
            &&& (forall|i: int|
                0 <= i < inputs.len() ==> (#[trigger] input_table(w, inputs, at, i)) is Ok)
                ==> table(w, p, at) == Ok::<Table, Stop>(input_tables(w, inputs, at).flatten())
            &&& forall|i: int|
                0 <= i < inputs.len() && (#[trigger] input_table(w, inputs, at, i)) is Err && !(
                input_table(w, inputs, at, i)->Err_0 is Row) && (forall|j: int|
                    0 <= j < i ==> (#[trigger] input_table(w, inputs, at, j)) is Ok) ==> table(
                    w,
                    p,
                    at,
                ) == Err::<Table, Stop>(input_table(w, inputs, at, i)->Err_0)
        },
{
    union_is(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        let n = inputs.len();
        let f = |i: int|
            if 0 <= i < inputs.len() {
                table(w, inputs[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            };
        assert(tables(w, inputs, at) == each(n, f)) by {
            reveal(opentide_semantics::meaning::tables);
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] f(i) == input_table(
            w,
            inputs,
            at,
            i,
        ) by {}
        if forall|i: int| 0 <= i < n ==> (#[trigger] input_table(w, inputs, at, i)) is Ok {
            lemma_each(n, f);
            assert forall|i: int| 0 <= i < n implies (#[trigger] f(i)) is Ok by {
                assert(input_table(w, inputs, at, i) is Ok);
            }
            let found = each(n, f)->Ok_0;
            assert forall|i: int| 0 <= i < n implies #[trigger] found[i] == input_tables(
                w,
                inputs,
                at,
            )[i] by {
                assert(f(i) == Ok::<Table, Stop>(found[i]));
            }
            assert(found =~= input_tables(w, inputs, at));
            lemma_no_tag(found);
        }
        assert forall|i: int|
            0 <= i < n && (#[trigger] input_table(w, inputs, at, i)) is Err && !(input_table(
                w,
                inputs,
                at,
                i,
            )->Err_0 is Row) && (forall|j: int|
                0 <= j < i ==> (#[trigger] input_table(w, inputs, at, j)) is Ok) implies table(
            w,
            p,
            at,
        ) == Err::<Table, Stop>(input_table(w, inputs, at, i)->Err_0) by {
            assert(f(i) == input_table(w, inputs, at, i));
            assert forall|j: int| 0 <= j < i implies (#[trigger] f(j)) is Ok by {
                assert(input_table(w, inputs, at, j) is Ok);
            }
            lemma_first_stop(n, f, i);
        }
    }
}

/// The same of two inputs: the rows of the first, then those of the second.
pub proof fn lemma_union_two(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2,
    ensures
        p matches means::Plan::Union { inputs, .. } && table(w, p, at) == match both(
            table(w, inputs[0], at.part(0)),
            table(w, inputs[1], at.part(1)),
        ) {
            Err(stop) => Err(stop),
            Ok((first, second)) => Ok::<Table, Stop>(first + second),
        },
{
    lemma_union_tells(w, p, at);
    union_is(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        let (a, b) = (input_table(w, inputs, at, 0), input_table(w, inputs, at, 1));
        let n = inputs.len();
        let f = |i: int|
            if 0 <= i < inputs.len() {
                table(w, inputs[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            };
        assert(tables(w, inputs, at) == each(n, f)) by {
            reveal(opentide_semantics::meaning::tables);
        }
        reveal_with_fuel(each, 3);
        assert(f(0) == a && f(1) == b);
        if a is Ok && b is Ok {
            assert forall|i: int| 0 <= i < inputs.len() implies (#[trigger] input_table(
                w,
                inputs,
                at,
                i,
            )) is Ok by {
                assert(i == 0 || i == 1);
            }
            let found = input_tables(w, inputs, at);
            let (x, y) = (a->Ok_0, b->Ok_0);
            assert(found =~= Seq::<Table>::empty().push(x).push(y));
            Seq::<Table>::empty().lemma_flatten_push(x);
            Seq::<Table>::empty().push(x).lemma_flatten_push(y);
            assert(Seq::<Table>::empty().flatten() =~= Seq::<Tuple>::empty());
            assert(found.flatten() =~= x + y);
        }
    }
}

/// With no tag, the rows of the tables are as they were.
proof fn lemma_no_tag(found: Seq<Table>)
    ensures
        nodes::union(found, None) == found.flatten(),
{
    reveal(opentide_semantics::nodes::union);
    let tag: Option<Text> = None;
    let same = Seq::new(
        found.len(),
        |i: int|
            found[i].map_values(
                |t: Tuple|
                    match tag {
                        Some(name) => Tuple { row: with(t.row, name, Value::Int(i)), ..t },
                        None => t,
                    },
            ),
    );
    assert(nodes::union(found, tag) == same.flatten());
    assert forall|i: int| 0 <= i < found.len() implies #[trigger] same[i] == found[i] by {
        assert(same[i] =~= found[i]);
    }
    assert(same =~= found);
}

/// What each number gives stops as the first of them that stops does.
proof fn lemma_first_stop<T>(n: nat, f: spec_fn(int) -> Fate<T>, i: int)
    requires
        0 <= i < n,
        f(i) is Err,
        !(f(i)->Err_0 is Row),
        forall|j: int| 0 <= j < i ==> (#[trigger] f(j)) is Ok,
    ensures
        each(n, f) == Err::<Seq<T>, Stop>(f(i)->Err_0),
    decreases n,
{
    let k = (n - 1) as nat;
    if i < k {
        lemma_first_stop(k, f, i);
    } else {
        lemma_each(k, f);
        assert forall|j: int| 0 <= j < k implies (#[trigger] f(j)) is Ok by {}
    }
}

// ---- `expand`
/// The elements that the value of a column gives rows for: none where the row
/// lacks the column; a list's elements, in order, and for a list with no element
/// one that is missing where such a row stays; any other value by itself, a map
/// too.
pub open spec fn elements(v: Value, stays: bool) -> Seq<Value> {
    match v {
        Value::Missing => Seq::empty(),
        Value::List(items) => if items.len() == 0 && stays {
            seq![Value::Missing]
        } else {
            items
        },
        _ => seq![v],
    }
}

/// The rows one row gives: for each element of its column `from`, the row with
/// that element under `to`. An element that is a list of one is its value.
pub open spec fn opened(t: Tuple, from: Text, to: Text, stays: bool) -> Table {
    elements(column(Value::Map(t.row), from), stays).map_values(
        |x: Value| Tuple { row: with(t.row, to, one(x)), ..t },
    )
}

/// "One row per element of a list column": an `expand` of one column into one
/// name, where a row that lacks the column goes and a map is one element, gives
/// the rows that each row of its input gives, one row's after another's. `empty`
/// says whether a row whose list has no element gives one row.
pub proof fn lemma_expand_tells(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Expand { columns, index, missing, maps, .. } && {
            &&& columns.len() == 1
            &&& index is None
            &&& taken(w.env, missing) is Drop
            &&& taken(w.env, maps) is One
        },
    ensures
        p matches means::Plan::Expand { input, columns, empty, .. } && table(w, p, at)
            == match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple| opened(t, columns[0].0, columns[0].1, taken(w.env, empty) is Keep),
                ).flatten(),
            ),
        },
{
    expand_is(w, p, at);
    if let means::Plan::Expand { input, columns, index, missing, empty, maps } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (from, to) = columns[0];
            let (gone, bare) = (taken(w.env, missing), taken(w.env, empty));
            let one_each = taken(w.env, maps);
            let made = rows.map_values(
                |t: Tuple| nodes::expanded(t, columns, index, gone, bare, one_each),
            );
            let want = rows.map_values(|t: Tuple| opened(t, from, to, bare is Keep));
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] made[i] == want[i] by {
                lemma_opened(rows[i], columns, gone, bare, one_each);
            }
            assert(made =~= want);
        }
    }
}

/// The same of one row.
proof fn lemma_opened(
    t: Tuple,
    columns: Seq<(Text, Text)>,
    missing: DropKeep,
    empty: DropKeep,
    maps: Maps,
)
    requires
        columns.len() == 1,
        missing is Drop,
        maps is One,
    ensures
        nodes::expanded(t, columns, None, missing, empty, maps) == opened(
            t,
            columns[0].0,
            columns[0].1,
            empty is Keep,
        ),
{
    reveal_with_fuel(nodes::longest, 2);
    reveal_with_fuel(over, 2);
    let (from, to) = columns[0];
    let v = column(Value::Map(t.row), from);
    let values = columns.map_values(|c: (Text, Text)| column(Value::Map(t.row), c.0));
    let lists = values.map_values(
        |v: Value|
            match v {
                Value::Missing => Seq::empty(),
                Value::Map(r) => if maps is Entries {
                    r.map_values(|x: (Text, Value)| Value::Map(seq![x]))
                } else {
                    seq![v]
                },
                _ => listed(v),
            },
    );
    assert(values[0] == v);
    assert(lists.drop_last() =~= Seq::empty());
    assert(nodes::longest(lists) == lists[0].len());
    let want = opened(t, from, to, empty is Keep);
    let got = nodes::expanded(t, columns, None, missing, empty, maps);
    assert(got.len() == want.len());
    assert forall|i: int| 0 <= i < got.len() implies #[trigger] got[i] == want[i] by {
        let new = Seq::new(
            columns.len(),
            |c: int|
                (
                    columns[c].1,
                    if i < lists[c].len() {
                        one(lists[c][i])
                    } else {
                        Value::Missing
                    },
                ),
        );
        assert(new.drop_last() =~= Seq::empty());
    }
    assert(got =~= want);
}

// ---- `window`
/// Whether each of the rows has what `good` asks.
pub open spec fn all_rows_are(rows: Table, good: spec_fn(Record) -> bool) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row)
}

/// The row with its place in its part, counted from 1, under this name.
pub open spec fn numbered(t: Tuple, name: Text, place: int) -> Tuple {
    Tuple { row: with(t.row, name, Value::Int(place + 1)), ..t }
}

/// "The row's place in its partition": with no keys, a `window` whose one
/// aggregate is `row_number` gives the rows of its input in an order that goes by
/// its keys, each with its place in it, from 1. Rows that tie, and all rows where
/// there is no key to order by, are as the engine picks them.
pub proof fn lemma_numbered_on(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Window { partition, order, before, after, aggs, .. } && {
            &&& partition.terms.len() == 0
            &&& order is Set
            &&& before is None && after is None
            &&& aggs.len() == 1 && aggs[0].agg is RowNumber
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
        },
        forall|row: Record| #[trigger] values(row).len() == p->Window_order->Set_0.len(),
        table(w, *p->Window_input, at.part(0)) matches Ok(rows) ==> all_rows_are(rows, good),
    ensures
        p matches means::Plan::Window { input, order, aggs, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|turn: Seq<int>| #[trigger]
                is_order(turn, rows.len()) && is_sorted(
                    rows,
                    turn,
                    directions(w.env, order->Set_0),
                    values,
                ) && out == Seq::new(rows.len(), |i: int| numbered(rows[turn[i]], aggs[0].name, i)),
        },
{
    window_is(w, p, at);
    if let means::Plan::Window { input, partition, order, frame, before, after, aggs } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let top = at.part(9);
            let of = order->Set_0;
            let by = keyed(w, partition);
            let ways = ordering(w, order);
            let made = opentide_semantics::meaning::aggs(w, aggs);
            let framing = opentide_semantics::meaning::frame(w, frame);
            assert(ways =~= opentide_semantics::meaning::by(w, of)) by {
                reveal(opentide_semantics::meaning::ordering);
                reveal(opentide_semantics::meaning::by);
            }
            assert(by.terms.len() == 0) by {
                reveal(opentide_semantics::meaning::keyed);
                reveal(opentide_semantics::meaning::reads);
            }
            assert(made.len() == 1 && made[0].agg == aggs[0]) by {
                reveal(opentide_semantics::meaning::aggs);
                reveal(opentide_semantics::meaning::agg);
            }
            assert(says(w, before) is None && says(w, after) is None) by {
                reveal(opentide_semantics::meaning::says);
            }
            let len = rows.len();
            let all = Seq::new(len, |i: int| i);
            assert(within(top.part(1), at));
            lemma_sorted_members(w, of, rows, all, at, top.part(1), values, good);
            let sorted_rows = ordered(w.env, ways, rows, all, top.part(1))->Ok_0;
            let turn = sorted_rows.map_values(|x: Placed| x.row);
            assert(is_order(turn, len)) by {
                assert forall|i: int| 0 <= i < len implies 0 <= #[trigger] turn[i] < len by {
                    assert(turn.contains(turn[i]));
                    assert(all.contains(turn[i]));
                }
            }
            lemma_numbered_node(w.env, rows, by, ways, framing, made, top, sorted_rows);
            let out = Seq::new(len, |i: int| numbered(rows[turn[i]], aggs[0].name, i));
            assert(Seq::new(len, |i: int| numbered(rows[sorted_rows[i].row], made[0].agg.name, i))
                =~= out);
            assert(is_order(turn, len));
        }
    }
}

/// The same of the node's table, where all the rows stand in this order.
proof fn lemma_numbered_node(
    e: Env,
    rows: Table,
    by: KeyedBy,
    ways: Seq<By>,
    framing: nodes::FrameOf,
    made: Seq<AggregateOf>,
    at: Scope,
    turn: Seq<Placed>,
)
    requires
        by.terms.len() == 0,
        made.len() == 1 && made[0].agg.agg is RowNumber,
        turn.len() == rows.len(),
        ordered(e, ways, rows, Seq::new(rows.len(), |i: int| i), at.part(1)) == Ok::<
            Seq<Placed>,
            Stop,
        >(turn),
    ensures
        nodes::window(e, rows, by, ways, framing, None, None, made, at) == Ok::<Table, Stop>(
            Seq::new(rows.len(), |i: int| numbered(rows[turn[i].row], made[0].agg.name, i)),
        ),
{
    hide(grouped_by);
    hide(ordered);
    hide(nodes::windowed);
    let len = rows.len();
    let out = Seq::new(len, |i: int| numbered(rows[turn[i].row], made[0].agg.name, i));
    super::lemma_one_group(by, rows, at.part(0), len);
    let groups = grouped_by(by, rows, at.part(0), len)->Ok_0.groups;
    let turns = if len == 0 {
        Seq::<Seq<Placed>>::empty()
    } else {
        seq![turn]
    };
    let outs = if len == 0 {
        Seq::<Table>::empty()
    } else {
        seq![out]
    };
    assert forall|g: int, i: int|
        0 <= g < groups.len() && 0 <= i < turns[g].len() implies #[trigger] made_row(
        e,
        made,
        framing,
        ways,
        rows,
        turns[g],
        i,
        at,
    ) == Ok::<Table, Stop>(seq![outs[g][i]]) by {
        lemma_numbered_row(e, made, framing, ways, rows, turns[g], i, at);
    }
    let none = Seq::<int>::empty();
    lemma_window_node(e, rows, by, ways, framing, made, at, groups, none, turns, outs);
    assert(rows_alone(rows, made, none) + outs.flatten() =~= outs.flatten());
    if len == 0 {
        assert(outs.flatten() =~= out);
    } else {
        lemma_flatten_one(out);
    }
}

/// The row that a `row_number` alone makes of the row at place `i`.
proof fn lemma_numbered_row(
    e: Env,
    made: Seq<AggregateOf>,
    framing: nodes::FrameOf,
    ways: Seq<By>,
    rows: Table,
    part: Seq<Placed>,
    i: int,
    at: Scope,
)
    requires
        made.len() == 1 && made[0].agg.agg is RowNumber,
        0 <= i < part.len(),
    ensures
        made_row(e, made, framing, ways, rows, part, i, at) == Ok::<Table, Stop>(
            seq![numbered(rows[part[i].row], made[0].agg.name, i)],
        ),
{
    reveal_with_fuel(each, 2);
    reveal_with_fuel(over, 2);
    let here = at.part(3).part(part[i].row as nat);
    let f = |a: int|
        nodes::windowed(e, made[a], framing, ways, rows, part, i, at.part(1).site, here);
    assert(f(0) == Ok::<Value, Stop>(Value::Int(i + 1)));
    let said = each(1, f)->Ok_0;
    assert(said =~= seq![Value::Int(i + 1)]);
    let set = Seq::new(made.len(), |a: int| (made[a].agg.name, said[a]));
    assert(set.drop_last() =~= Seq::empty());
}

// ---- A `window` with any keys, frame and aggregates
/// A place held to the places of a part: not before the first, not past the end.
pub open spec fn held_to(n: int, len: nat) -> int {
    if n < 0 {
        0
    } else if n > len {
        len as int
    } else {
        n
    }
}

/// The rows of a part from `from` places to `to` places of the row at place `i`, the
/// part's first or last row where there is no limit.
pub open spec fn near(part: Seq<int>, from: Option<int>, to: Option<int>, i: int) -> Seq<int> {
    let first = match from {
        Some(a) => held_to(i + a, part.len()),
        None => 0,
    };
    let end = match to {
        Some(b) => held_to(i + b + 1, part.len()),
        None => part.len() as int,
    };
    if first <= end {
        part.subrange(first, end)
    } else {
        Seq::empty()
    }
}

/// "Rows whose term is from a to b away from this row's": whether `there` is as far
/// from `here` as a frame asks. A value that has no distance to `here` is not.
pub open spec fn in_span(
    here: Value,
    there: Value,
    low: Option<Value>,
    high: Option<Value>,
    edges: Edges,
) -> bool {
    opentide_semantics::nodes::near_by(here, there, low, high, edges)
}

/// The rows of the frame of the row at place `i` of a part, as they stand in the part.
/// `span` is what the term of a span gives on a row.
pub open spec fn frame_rows(
    e: Env,
    frame: means::Frame,
    rows: Table,
    span: spec_fn(Record) -> Value,
    part: Seq<int>,
    i: int,
) -> Seq<int> {
    match frame {
        means::Frame::All => part,
        means::Frame::Rows(from, to) => near(part, from, to, i),
        means::Frame::Span { from, to, edges, rows: ends, .. } => {
            let (first, last) = match ends {
                Some(ends) => ends,
                None => (None, None),
            };
            near(part, first, last, i).filter(
                |m: int|
                    in_span(span(rows[part[i]].row), span(rows[m].row), from, to, taken(e, edges)),
            )
        },
    }
}

/// The rows that the `where` of an aggregate lets it read: all where it has none.
pub open spec fn meeting(
    rows: Table,
    members: Seq<int>,
    meets: Option<spec_fn(Record) -> bool>,
) -> Seq<int> {
    match meets {
        None => members,
        Some(holds) => members.filter(|m: int| holds(rows[m].row)),
    }
}

/// What is read of the row at place `j` of a part; missing where the part has no
/// such place.
pub open spec fn value_in(
    rows: Table,
    part: Seq<int>,
    j: int,
    value: spec_fn(Record) -> Value,
) -> Value {
    if 0 <= j < part.len() {
        value(rows[part[j]].row)
    } else {
        Value::Missing
    }
}

/// Whether this is what an aggregate of a `window` says for the row at place `i` of
/// a part, whose frame has the rows `framed`: its place from 1, the value so many
/// places before or after, or what [`is_said`] asks of the frame's rows that meet
/// its `where`.
pub open spec fn is_said_at(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    part: Seq<int>,
    i: int,
    framed: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    meets: Option<spec_fn(Record) -> bool>,
    v: Value,
) -> bool {
    match a.agg {
        means::Agg::RowNumber => v == Value::Int(i + 1),
        means::Agg::Lag(n) => v == value_in(rows, part, i - n, value->Some_0),
        means::Agg::Lead(n) => v == value_in(rows, part, i + n, value->Some_0),
        _ => is_said(e, a, rows, meeting(rows, framed, meets), value, v),
    }
}

/// Whether this is the row at place `i` of a part with what each aggregate says for
/// it set over it, under the aggregate's name. The events behind it are its own.
pub open spec fn is_over(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    span: spec_fn(Record) -> Value,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    part: Seq<int>,
    i: int,
    t: Tuple,
) -> bool {
    &&& t.behind == rows[part[i]].behind
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said_at(
                e,
                aggs[k],
                rows,
                part,
                i,
                frame_rows(e, frame, rows, span, part, i),
                read[k],
                meets[k],
                #[trigger] said[k],
            )) && t.row == over(
            rows[part[i]].row,
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

/// Whether one of the parts has this row.
pub open spec fn in_a_part(parts: Seq<Seq<int>>, row: int) -> bool {
    exists|g: int| 0 <= g < parts.len() && (#[trigger] parts[g]).contains(row)
}

/// Whether these are the rows of a table by part, each part in an order: every row
/// stands in one part and once, two rows are in one part exactly when their keys are
/// the same, and each part goes by the values of the order's keys.
pub open spec fn is_parted(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    parts: Seq<Seq<int>>,
) -> bool {
    &&& forall|g: int|
        0 <= g < parts.len() ==> (#[trigger] parts[g]).len() > 0 && parts[g].no_duplicates()
            && is_sorted(rows, parts[g], ways, values)
    &&& forall|g: int, i: int|
        0 <= g < parts.len() && 0 <= i < parts[g].len() ==> 0 <= #[trigger] parts[g][i] < rows.len()
    &&& forall|r: int| 0 <= r < rows.len() ==> #[trigger] in_a_part(parts, r)
    &&& forall|g: int, h: int, i: int, j: int|
        0 <= g < parts.len() && 0 <= h < parts.len() && 0 <= i < parts[g].len() && 0 <= j
            < parts[h].len() ==> (as_keys(keys(rows[#[trigger] parts[g][i]].row)) == as_keys(
            keys(rows[#[trigger] parts[h][j]].row),
        ) <==> g == h)
}

/// What the aggregates of a `window` read of a row: each reads it once and as it
/// is, with no order and no estimate, and none is a rank. `read` says what the term
/// of the `k`th gives, where it has one, and `meets` what its `where` tells, where it
/// has one. Only a count and a row number may have no term.
pub open spec fn reads_over(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& read.len() == aggs.len()
    &&& meets.len() == aggs.len()
    &&& forall|k: int|
        0 <= k < aggs.len() ==> {
            let a = #[trigger] aggs[k];
            &&& !a.each && a.order is None && a.estimate is None && !(a.agg is Rank)
            &&& a.of is None <==> read[k] is None
            &&& a.condition is None <==> meets[k] is None
            &&& a.of is None ==> a.agg is Count || a.agg is RowNumber
        }
    &&& forall|here: Scope, k: int|
        #![trigger within(here, at), aggs[k]]
        within(here, at) && good(here.row) && 0 <= k < aggs.len() ==> {
            &&& aggs[k].of matches Some(x) ==> gives(w, x, here, (read[k]->Some_0)(here.row))
            &&& aggs[k].condition matches Some(q) ==> tells(
                w,
                q,
                here,
                (meets[k]->Some_0)(here.row),
            )
        }
}

/// Whether the term of a span, where the frame has one, gives what `span` says on
/// each row of which `good` holds.
pub open spec fn frames_by(
    w: World,
    frame: means::Frame,
    at: Scope,
    span: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
) -> bool {
    frame matches means::Frame::Span { of, .. } ==> forall|here: Scope|
        within(here, at) && good(here.row) ==> #[trigger] gives(w, of, here, span(here.row))
}

/// "Every input row, with aggregates over its frame": a `window` with nothing that
/// starts a part again, whose key is one value of each term and a missing one a value
/// like any other. Its rows fall into parts by key, each part in an order that goes by
/// the order's keys, the engine picking between rows that tie. It gives the parts one
/// after the other, in each the rows in that order, each with what the aggregates say
/// for its place.
pub proof fn lemma_window_on(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    span: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& partition.missing matches Some(missing) ==> taken(w.env, missing) is Same
            &&& taken(w.env, partition.list) is Whole
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < partition.terms.len()
                    ==> #[trigger] gives(w, partition.terms[k], here, keys(here.row)[k])
            &&& order is Set
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
            &&& before is None && after is None
            &&& reads_over(w, aggs, at, read, meets, good)
            &&& frames_by(w, frame, at, span, good)
        },
        forall|row: Record| #[trigger] keys(row).len() == p->Window_partition.terms.len(),
        forall|row: Record| #[trigger] values(row).len() == p->Window_order->Set_0.len(),
        table(w, *p->Window_input, at.part(0)) matches Ok(rows) ==> all_rows_are(rows, good),
    ensures
        p matches means::Plan::Window { input, order, frame, aggs, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|
                parts: Seq<Seq<int>>,
                outs: Seq<Table>,
            |
                #![trigger parts.len(), outs.len()]
                {
                    &&& is_parted(rows, keys, directions(w.env, order->Set_0), values, parts)
                    &&& outs.len() == parts.len()
                    &&& forall|g: int|
                        0 <= g < parts.len() ==> (#[trigger] outs[g]).len() == parts[g].len()
                    &&& forall|g: int, i: int|
                        0 <= g < parts.len() && 0 <= i < parts[g].len() ==> is_over(
                            w.env,
                            rows,
                            aggs,
                            frame,
                            span,
                            read,
                            meets,
                            parts[g],
                            i,
                            #[trigger] outs[g][i],
                        )
                    &&& out == outs.flatten()
                },
        },
{
    window_is(w, p, at);
    if let means::Plan::Window { input, partition, order, frame, before, after, aggs } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let top = at.part(9);
            let by = keyed(w, partition);
            let ways = ordering(w, order);
            assert(ways =~= opentide_semantics::meaning::by(w, order->Set_0)) by {
                reveal(opentide_semantics::meaning::ordering);
                reveal(opentide_semantics::meaning::by);
            }
            assert(says(w, before) is None && says(w, after) is None) by {
                reveal(opentide_semantics::meaning::says);
            }
            let single = |row: Record| keys(row).map_values(|v: Value| one(v));
            assert forall|i: int| 0 <= i < rows.len() implies row_keys(
                by,
                top.part(0).on(i as nat, (#[trigger] rows[i]).row),
            ) == Ok::<Seq<RowKey>, Stop>(seq![Some(single(rows[i].row))]) by {
                let here = top.part(0).on(i as nat, rows[i].row);
                assert(good(rows[i].row));
                assert(within(here, at));
                lemma_whole_key(w, partition, at, here, keys, good);
            }
            lemma_grouped_one(by, rows, top.part(0), single, rows.len());
            let groups = grouped_by(by, rows, top.part(0), rows.len())->Ok_0.groups;
            let (parts, outs) = lemma_window_parts(
                w,
                p,
                at,
                rows,
                groups,
                keys,
                values,
                read,
                meets,
                span,
                good,
            );
            assert(is_parted(rows, keys, directions(w.env, order->Set_0), values, parts));
        }
    }
}

/// The same with no keys: the rows are one part, so the node gives each row of its
/// input once, in an order of all of them.
pub proof fn lemma_window_whole(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    span: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& partition.terms.len() == 0
            &&& partition.missing matches Some(missing) ==> taken(w.env, missing) is Same
            &&& taken(w.env, partition.list) is Whole
            &&& order is Set
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
            &&& before is None && after is None
            &&& reads_over(w, aggs, at, read, meets, good)
            &&& frames_by(w, frame, at, span, good)
        },
        forall|row: Record| #[trigger] values(row).len() == p->Window_order->Set_0.len(),
        table(w, *p->Window_input, at.part(0)) matches Ok(rows) ==> all_rows_are(rows, good),
    ensures
        p matches means::Plan::Window { input, order, frame, aggs, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && exists|
                turn: Seq<int>,
            |
                #![trigger is_order(turn, rows.len())]
                {
                    &&& is_order(turn, rows.len())
                    &&& is_sorted(rows, turn, directions(w.env, order->Set_0), values)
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
                },
        },
{
    let keys = |row: Record| Seq::<Value>::empty();
    lemma_window_on(w, p, at, keys, values, read, meets, span, good);
    if let means::Plan::Window { input, order, frame, aggs, .. } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let ways = directions(w.env, order->Set_0);
            let (parts, outs) = choose|parts: Seq<Seq<int>>, outs: Seq<Table>|
                #![trigger parts.len(), outs.len()]
                {
                    &&& is_parted(rows, keys, ways, values, parts)
                    &&& outs.len() == parts.len()
                    &&& forall|g: int|
                        0 <= g < parts.len() ==> (#[trigger] outs[g]).len() == parts[g].len()
                    &&& forall|g: int, i: int|
                        0 <= g < parts.len() && 0 <= i < parts[g].len() ==> is_over(
                            w.env,
                            rows,
                            aggs,
                            frame,
                            span,
                            read,
                            meets,
                            parts[g],
                            i,
                            #[trigger] outs[g][i],
                        )
                    &&& out == outs.flatten()
                };
            lemma_one_part_of_all(rows, keys, ways, values, parts);
            if rows.len() == 0 {
                let turn = Seq::<int>::empty();
                assert(outs =~= Seq::empty());
                assert(is_order(turn, rows.len()));
                assert(is_sorted(rows, turn, ways, values));
            } else {
                let turn = parts[0];
                assert(outs =~= seq![outs[0]]);
                lemma_flatten_one(outs[0]);
                assert(is_order(turn, rows.len()));
                assert(out == outs[0]);
                assert(is_sorted(rows, turn, ways, values));
            }
        }
    }
}

/// With no keys there is one part, of all the rows, or none where there is no row.
proof fn lemma_one_part_of_all(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    parts: Seq<Seq<int>>,
)
    requires
        is_parted(rows, keys, ways, values, parts),
        forall|row: Record| #[trigger] keys(row) == Seq::<Value>::empty(),
    ensures
        rows.len() == 0 ==> parts.len() == 0,
        rows.len() > 0 ==> parts.len() == 1 && is_order(parts[0], rows.len()),
{
    if rows.len() == 0 {
        if parts.len() > 0 {
            assert(parts[0].len() > 0);
            assert(0 <= parts[0][0] < rows.len());
        }
    } else {
        assert(in_a_part(parts, 0));
        if parts.len() > 1 {
            assert(parts[0].len() > 0 && parts[1].len() > 0);
            assert(keys(rows[parts[0][0]].row) == keys(rows[parts[1][0]].row));
        }
        let turn = parts[0];
        assert forall|r: int| 0 <= r < rows.len() implies #[trigger] turn.contains(r) by {
            assert(in_a_part(parts, r));
        }
        lemma_all_of_them(turn, rows.len());
    }
}

/// Numbers below `n`, each once and each there, are an order of `n`.
proof fn lemma_all_of_them(turn: Seq<int>, n: nat)
    requires
        turn.no_duplicates(),
        forall|i: int| 0 <= i < turn.len() ==> 0 <= #[trigger] turn[i] < n,
        forall|r: int| 0 <= r < n ==> #[trigger] turn.contains(r),
    ensures
        is_order(turn, n),
{
    let all = Seq::new(n, |i: int| i);
    assert(all.no_duplicates());
    assert forall|x: int| turn.to_set().contains(x) <==> all.to_set().contains(x) by {
        if turn.contains(x) {
            let k = choose|k: int| 0 <= k < turn.len() && turn[k] == x;
            assert(0 <= turn[k] < n);
            assert(all[x] == x);
        }
        if all.contains(x) {
            let k = choose|k: int| 0 <= k < all.len() && all[k] == x;
            assert(turn.contains(x));
        }
    }
    assert(turn.to_set() =~= all.to_set());
    turn.unique_seq_to_set();
    all.unique_seq_to_set();
}

/// The distance of two times: in a span that reaches `width` back and ends at the
/// row itself, open at its start, are the times after `a - width` up to `a`.
pub proof fn lemma_time_span(a: int, b: int, width: int)
    ensures
        in_span(
            Value::Time(a),
            Value::Time(b),
            Some(Value::Duration(-width)),
            Some(Value::Duration(0)),
            Edges::LeftOpen,
        ) <==> a - width < b <= a,
{
    assert(distance(Value::Time(a), Value::Time(b)) == Some((b - a, 1int)));
}

// ---- The parts of a `window`
/// Whether these are the groups of the first `n` rows, where each has one key.
spec fn holds_rows(
    rows: Table,
    key: spec_fn(Record) -> Seq<Value>,
    n: int,
    groups: Seq<Group>,
) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g]).rows.len() > 0
            && groups[g].rows.no_duplicates()
    &&& forall|g: int, i: int|
        0 <= g < groups.len() && 0 <= i < groups[g].rows.len() ==> 0 <= #[trigger] groups[g].rows[i]
            < n && as_keys(key(rows[groups[g].rows[i]].row)) == as_keys(groups[g].values)
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(
            (#[trigger] groups[h]).values,
        )
    &&& forall|i: int| 0 <= i < n ==> #[trigger] has_row(groups, i)
}

/// Whether one of the groups has this row.
spec fn has_row(groups: Seq<Group>, row: int) -> bool {
    exists|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(row)
}

/// Where each row has one key, no row stands alone and the groups are the rows by it.
proof fn lemma_grouped_one(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    key: spec_fn(Record) -> Seq<Value>,
    n: nat,
)
    requires
        n <= rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> row_keys(by, at.on(i as nat, (#[trigger] rows[i]).row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(seq![Some(key(rows[i].row))]),
    ensures
        grouped_by(by, rows, at, n) matches Ok(found) && found.alone == Seq::<int>::empty()
            && holds_rows(rows, key, n as int, found.groups),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_grouped_one(by, rows, at, key, i);
        let before = grouped_by(by, rows, at, i)->Ok_0;
        let k = key(rows[i as int].row);
        let found = seq![Some(k)];
        assert(row_keys(by, at.on(i, rows[i as int].row)) == Ok::<Seq<RowKey>, Stop>(found));
        assert(found.drop_last() =~= Seq::<RowKey>::empty());
        reveal_with_fuel(with_row, 2);
        assert(with_row(before, found, i as int) == Groups {
            groups: joined_by(before.groups, k, i as int),
            ..before
        });
        lemma_one_more(rows, key, i as int, before.groups);
    }
}

/// The next row joins the group of its key, or starts one.
proof fn lemma_one_more(rows: Table, key: spec_fn(Record) -> Seq<Value>, n: int, groups: Seq<Group>)
    requires
        0 <= n,
        holds_rows(rows, key, n, groups),
    ensures
        holds_rows(rows, key, n + 1, joined_by(groups, key(rows[n].row), n)),
{
    let k = key(rows[n].row);
    lemma_joined(groups, k, n);
    if exists|g: int|
        0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(k) {
        let at = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(k);
        assert forall|h: int| 0 <= h < groups.len() && h != at implies as_keys(
            (#[trigger] groups[h]).values,
        ) != as_keys(k) by {
            if h < at {
                assert(as_keys(groups[h].values) != as_keys(groups[at].values));
            } else {
                assert(as_keys(groups[at].values) != as_keys(groups[h].values));
            }
        }
        lemma_joins(rows, key, n, groups, at);
    } else {
        lemma_starts(rows, key, n, groups);
    }
}

/// A row that has the key of a group joins it.
proof fn lemma_joins(
    rows: Table,
    key: spec_fn(Record) -> Seq<Value>,
    n: int,
    groups: Seq<Group>,
    at: int,
)
    requires
        0 <= n,
        holds_rows(rows, key, n, groups),
        0 <= at < groups.len(),
        as_keys(groups[at].values) == as_keys(key(rows[n].row)),
    ensures
        holds_rows(
            rows,
            key,
            n + 1,
            groups.update(at, Group { rows: groups[at].rows.push(n), ..groups[at] }),
        ),
{
    let old = groups[at];
    let more = Group { rows: old.rows.push(n), ..old };
    let got = groups.update(at, more);
    assert(old.rows.len() > 0 && old.rows.no_duplicates());
    assert(more.rows.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < more.rows.len() && 0 <= j < more.rows.len() && i != j implies more.rows[i]
            != more.rows[j] by {
            if i < old.rows.len() {
                assert(0 <= groups[at].rows[i] < n);
            }
            if j < old.rows.len() {
                assert(0 <= groups[at].rows[j] < n);
            }
        }
    }
    assert forall|g: int| 0 <= g < got.len() implies (#[trigger] got[g]).rows.len() > 0
        && got[g].rows.no_duplicates() by {
        assert(groups[g].rows.len() > 0 && groups[g].rows.no_duplicates());
    }
    assert forall|g: int, i: int| 0 <= g < got.len() && 0 <= i < got[g].rows.len() implies 0
        <= #[trigger] got[g].rows[i] < n + 1 && as_keys(key(rows[got[g].rows[i]].row)) == as_keys(
        got[g].values,
    ) by {
        if g != at || i < old.rows.len() {
            assert(got[g].rows[i] == groups[g].rows[i]);
            assert(0 <= groups[g].rows[i] < n);
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < got.len() implies as_keys((#[trigger] got[g]).values)
        != as_keys((#[trigger] got[h]).values) by {
        assert(got[g].values == groups[g].values);
        assert(got[h].values == groups[h].values);
    }
    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] has_row(got, i) by {
        if i == n {
            assert(more.rows[old.rows.len() as int] == n);
            assert(got[at].rows.contains(i));
        } else {
            assert(has_row(groups, i));
            let g = choose|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i);
            if g == at {
                lemma_push_holds(old.rows, n, i);
            }
            assert(got[g].rows.contains(i));
        }
    }
}

/// A row that has a key that none had before starts a group.
proof fn lemma_starts(rows: Table, key: spec_fn(Record) -> Seq<Value>, n: int, groups: Seq<Group>)
    requires
        0 <= n,
        holds_rows(rows, key, n, groups),
        forall|g: int|
            0 <= g < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(
                key(rows[n].row),
            ),
    ensures
        holds_rows(
            rows,
            key,
            n + 1,
            seq![Group { values: key(rows[n].row), rows: seq![n] }] + groups,
        ),
{
    let new = Group { values: key(rows[n].row), rows: seq![n] };
    let got = seq![new] + groups;
    assert forall|g: int| 0 < g < got.len() implies #[trigger] got[g] == groups[g - 1] by {}
    assert(got[0] == new);
    assert forall|g: int| 0 <= g < got.len() implies (#[trigger] got[g]).rows.len() > 0
        && got[g].rows.no_duplicates() by {
        if g > 0 {
            assert(got[g] == groups[g - 1]);
        }
    }
    assert forall|g: int, i: int| 0 <= g < got.len() && 0 <= i < got[g].rows.len() implies 0
        <= #[trigger] got[g].rows[i] < n + 1 && as_keys(key(rows[got[g].rows[i]].row)) == as_keys(
        got[g].values,
    ) by {
        if g > 0 {
            assert(got[g] == groups[g - 1]);
            assert(0 <= groups[g - 1].rows[i] < n);
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < got.len() implies as_keys((#[trigger] got[g]).values)
        != as_keys((#[trigger] got[h]).values) by {
        assert(got[h] == groups[h - 1]);
        if g > 0 {
            assert(got[g] == groups[g - 1]);
        }
    }
    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] has_row(got, i) by {
        if i == n {
            assert(seq![n][0] == n);
            assert(got[0].rows.contains(i));
        } else {
            assert(has_row(groups, i));
            let g = choose|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i);
            assert(got[g + 1] == groups[g]);
        }
    }
}

/// What [`joined_by`] does where no two groups have one key.
proof fn lemma_joined(groups: Seq<Group>, values: Seq<Value>, row: int)
    ensures
        (forall|g: int|
            0 <= g < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(values))
            ==> joined_by(groups, values, row) == seq![Group { values, rows: seq![row] }] + groups,
        forall|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(values) && (
            forall|h: int|
                0 <= h < groups.len() && h != g ==> as_keys((#[trigger] groups[h]).values)
                    != as_keys(values)) ==> joined_by(groups, values, row) == groups.update(
                g,
                Group { rows: groups[g].rows.push(row), ..groups[g] },
            ),
    decreases groups.len(),
{
    let new = Group { values, rows: seq![row] };
    if groups.len() == 0 {
        assert(seq![new] + groups =~= seq![new]);
    } else {
        let rest = groups.drop_last();
        let last = groups.last();
        let end = groups.len() - 1;
        lemma_joined(rest, values, row);
        assert forall|h: int| 0 <= h < rest.len() implies #[trigger] rest[h] == groups[h] by {}
        if forall|g: int|
            0 <= g < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(values) {
            assert(as_keys(groups[end].values) != as_keys(values));
            assert forall|h: int| 0 <= h < rest.len() implies as_keys((#[trigger] rest[h]).values)
                != as_keys(values) by {
                assert(rest[h] == groups[h]);
            }
            assert((seq![new] + rest).push(last) =~= seq![new] + groups);
        }
        assert forall|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(values) && (
            forall|h: int|
                0 <= h < groups.len() && h != g ==> as_keys((#[trigger] groups[h]).values)
                    != as_keys(values)) implies joined_by(groups, values, row) == groups.update(
            g,
            Group { rows: groups[g].rows.push(row), ..groups[g] },
        ) by {
            let more = Group { rows: groups[g].rows.push(row), ..groups[g] };
            if g == end {
                assert(rest.push(more) =~= groups.update(g, more));
            } else {
                assert(as_keys(groups[end].values) != as_keys(values));
                assert(rest[g] == groups[g]);
                assert forall|h: int| 0 <= h < rest.len() && h != g implies as_keys(
                    (#[trigger] rest[h]).values,
                ) != as_keys(values) by {
                    assert(rest[h] == groups[h]);
                }
                assert(rest.update(g, more).push(last) =~= groups.update(g, more));
            }
        }
    }
}

/// The one key of a row: each term's value, a list of one as its value.
proof fn lemma_whole_key(
    w: World,
    by: means::Keyed,
    at: Scope,
    here: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        good(here.row),
        taken(w.env, by.list) is Whole,
        by.missing matches Some(missing) ==> taken(w.env, missing) is Same,
        forall|there: Scope, k: int|
            within(there, at) && good(there.row) && 0 <= k < by.terms.len() ==> #[trigger] gives(
                w,
                by.terms[k],
                there,
                keys(there.row)[k],
            ),
        keys(here.row).len() == by.terms.len(),
    ensures
        row_keys(keyed(w, by), here) == Ok::<Seq<RowKey>, Stop>(
            seq![Some(keys(here.row).map_values(|v: Value| one(v)))],
        ),
{
    reveal(opentide_semantics::meaning::keyed);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::missing_key);
    let made = keyed(w, by);
    let of = keys(here.row);
    assert(made.terms.len() == by.terms.len());
    assert forall|k: int| 0 <= k < made.terms.len() implies #[trigger] (made.terms[k])(
        here.part(k as nat),
    ) == Ok::<Value, Stop>(of[k]) by {
        let there = here.part(k as nat);
        assert(within(there, at));
        assert(gives(w, by.terms[k], there, keys(there.row)[k]));
        reveal(gives);
        assert(alike(there, there));
    }
    lemma_read(made.terms, here, of);
    let single = of.map_values(|v: Value| one(v));
    let columns = of.map_values(|v: Value| choices(v, made.list));
    assert(columns =~= Seq::new(single.len(), |i: int| seq![single[i]]));
    lemma_product_single(single);
    let ways = seq![single];
    reveal_with_fuel(different_keys, 2);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(different_keys(ways) =~= ways);
    assert(made.missing is Same);
    assert(keys_of(made, of) =~= seq![Some(single)]);
}

/// One way to take one value of each of some that have one.
proof fn lemma_product_single(of: Seq<Value>)
    ensures
        product(Seq::new(of.len(), |i: int| seq![of[i]])) == seq![of],
    decreases of.len(),
{
    let columns = Seq::new(of.len(), |i: int| seq![of[i]]);
    if of.len() == 0 {
        assert(of =~= Seq::empty());
    } else {
        let rest = of.drop_last();
        lemma_product_single(rest);
        assert(columns.drop_last() =~= Seq::new(rest.len(), |i: int| seq![rest[i]]));
        let last = columns.last();
        let longer = |front: Seq<Value>| last.map_values(|v: Value| front.push(v));
        let made = product(columns.drop_last()).map_values(longer);
        assert(longer(rest) =~= seq![of]) by {
            assert(rest.push(of.last()) =~= of);
        }
        assert(made =~= seq![seq![of]]);
        lemma_flatten_one(seq![of]);
    }
}

// ---- The rows of each part
/// The parts and their rows, from the groups of the node.
proof fn lemma_window_parts(
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Table,
    groups: Seq<Group>,
    keys: spec_fn(Record) -> Seq<Value>,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    span: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
) -> (r: (Seq<Seq<int>>, Seq<Table>))
    requires
        p matches means::Plan::Window { order, frame, aggs, .. } && {
            &&& order is Set
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
            &&& reads_over(w, aggs, at, read, meets, good)
            &&& frames_by(w, frame, at, span, good)
        },
        forall|row: Record| #[trigger] values(row).len() == p->Window_order->Set_0.len(),
        all_rows_are(rows, good),
        holds_rows(
            rows,
            |row: Record| keys(row).map_values(|v: Value| one(v)),
            rows.len() as int,
            groups,
        ),
        grouped_by(keyed(w, p->Window_partition), rows, at.part(9).part(0), rows.len()) == Ok::<
            Groups,
            Stop,
        >(Groups { groups, alone: Seq::empty() }),
    ensures
        p matches means::Plan::Window { partition, order, frame, aggs, .. } && {
            let (parts, outs) = r;
            &&& is_parted(rows, keys, directions(w.env, order->Set_0), values, parts)
            &&& outs.len() == parts.len()
            &&& forall|g: int| 0 <= g < parts.len() ==> (#[trigger] outs[g]).len() == parts[g].len()
            &&& forall|g: int, i: int|
                0 <= g < parts.len() && 0 <= i < parts[g].len() ==> is_over(
                    w.env,
                    rows,
                    aggs,
                    frame,
                    span,
                    read,
                    meets,
                    parts[g],
                    i,
                    #[trigger] outs[g][i],
                )
            &&& nodes::window(
                w.env,
                rows,
                keyed(w, partition),
                opentide_semantics::meaning::by(w, order->Set_0),
                opentide_semantics::meaning::frame(w, frame),
                None,
                None,
                opentide_semantics::meaning::aggs(w, aggs),
                at.part(9),
            ) == Ok::<Table, Stop>(outs.flatten())
        },
{
    hide(grouped_by);
    hide(ordered);
    hide(nodes::windowed);
    hide(reads_over);
    hide(frames_by);
    hide(is_over);
    let partition = p->Window_partition;
    let of = p->Window_order->Set_0;
    let frame = p->Window_frame;
    let aggs = p->Window_aggs;
    let top = at.part(9);
    let by = keyed(w, partition);
    let ways = opentide_semantics::meaning::by(w, of);
    let framing = opentide_semantics::meaning::frame(w, frame);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let turns = Seq::new(
        groups.len(),
        |g: int| ordered(w.env, ways, rows, groups[g].rows, top.part(1))->Ok_0,
    );
    let parts = Seq::new(groups.len(), |g: int| turns[g].map_values(|x: Placed| x.row));
    let outs = Seq::new(
        groups.len(),
        |g: int|
            Seq::new(
                turns[g].len(),
                |i: int| made_row(w.env, made, framing, ways, rows, turns[g], i, top)->Ok_0[0],
            ),
    );
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& ordered(w.env, ways, rows, (#[trigger] groups[g]).rows, top.part(1)) == Ok::<
            Seq<Placed>,
            Stop,
        >(turns[g])
        &&& parts[g].len() == groups[g].rows.len()
        &&& parts[g].no_duplicates()
        &&& forall|x: int| #[trigger] parts[g].contains(x) <==> groups[g].rows.contains(x)
        &&& is_sorted(rows, parts[g], directions(w.env, of), values)
    } by {
        let members = groups[g].rows;
        assert(members.no_duplicates());
        assert forall|i: int| 0 <= i < members.len() implies 0 <= #[trigger] members[i]
            < rows.len() by {
            assert(0 <= groups[g].rows[i] < rows.len());
        }
        assert(within(top.part(1), at));
        lemma_sorted_members(w, of, rows, members, at, top.part(1), values, good);
    }
    assert forall|g: int, i: int| 0 <= g < groups.len() && 0 <= i < turns[g].len() implies {
        &&& #[trigger] made_row(w.env, made, framing, ways, rows, turns[g], i, top) == Ok::<
            Table,
            Stop,
        >(seq![outs[g][i]])
        &&& is_over(w.env, rows, aggs, frame, span, read, meets, parts[g], i, outs[g][i])
    } by {
        let turn = turns[g];
        assert(turn.map_values(|x: Placed| x.row) == parts[g]);
        assert(groups[g].rows.no_duplicates());
        assert forall|j: int| 0 <= j < parts[g].len() implies 0 <= #[trigger] parts[g][j]
            < rows.len() by {
            assert(parts[g].contains(parts[g][j]));
            assert(groups[g].rows.contains(parts[g][j]));
            let m = choose|m: int|
                0 <= m < groups[g].rows.len() && groups[g].rows[m] == parts[g][j];
            assert(0 <= groups[g].rows[m] < rows.len());
        }
        assert forall|j: int| 0 <= j < turn.len() implies 0 <= (#[trigger] turn[j]).row
            < rows.len() by {
            assert(parts[g][j] == turn[j].row);
        }
        lemma_made_row(w, aggs, frame, ways, rows, turn, i, at, top, read, meets, span, good);
    }
    assert forall|g: int, i: int| 0 <= g < parts.len() && 0 <= i < parts[g].len() implies is_over(
        w.env,
        rows,
        aggs,
        frame,
        span,
        read,
        meets,
        parts[g],
        i,
        #[trigger] outs[g][i],
    ) by {
        assert(made_row(w.env, made, framing, ways, rows, turns[g], i, top) is Ok);
    }
    let none = Seq::<int>::empty();
    lemma_window_node(w.env, rows, by, ways, framing, made, top, groups, none, turns, outs);
    assert(rows_alone(rows, made, none) + outs.flatten() =~= outs.flatten());
    lemma_parted(rows, keys, directions(w.env, of), values, groups, parts);
    (parts, outs)
}

/// The groups' rows, in their orders, are the rows by part.
proof fn lemma_parted(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    parts: Seq<Seq<int>>,
)
    requires
        holds_rows(
            rows,
            |row: Record| keys(row).map_values(|v: Value| one(v)),
            rows.len() as int,
            groups,
        ),
        parts.len() == groups.len(),
        forall|g: int|
            #![trigger groups[g]]
            0 <= g < groups.len() ==> {
                &&& parts[g].len() == groups[g].rows.len()
                &&& parts[g].no_duplicates()
                &&& forall|x: int| #[trigger] parts[g].contains(x) <==> groups[g].rows.contains(x)
                &&& is_sorted(rows, parts[g], ways, values)
            },
    ensures
        is_parted(rows, keys, ways, values, parts),
{
    assert forall|g: int| 0 <= g < parts.len() implies (#[trigger] parts[g]).len() > 0
        && parts[g].no_duplicates() && is_sorted(rows, parts[g], ways, values) by {
        assert(groups[g].rows.len() > 0);
    }
    assert forall|g: int, i: int| 0 <= g < parts.len() && 0 <= i < parts[g].len() implies 0
        <= #[trigger] parts[g][i] < rows.len() && as_keys(keys(rows[parts[g][i]].row)) == as_keys(
        groups[g].values,
    ) by {
        let x = parts[g][i];
        assert(groups[g].rows.len() > 0);
        assert(parts[g].contains(x));
        assert(groups[g].rows.contains(x));
        let m = choose|m: int| 0 <= m < groups[g].rows.len() && groups[g].rows[m] == x;
        assert(0 <= groups[g].rows[m] < rows.len());
        lemma_single_keys(keys(rows[x].row));
    }
    assert forall|r: int| 0 <= r < rows.len() implies #[trigger] in_a_part(parts, r) by {
        assert(has_row(groups, r));
        let g = choose|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(r);
        assert(parts[g].contains(r));
    }
    assert forall|g: int, h: int, i: int, j: int|
        0 <= g < parts.len() && 0 <= h < parts.len() && 0 <= i < parts[g].len() && 0 <= j
            < parts[h].len() implies (as_keys(keys(rows[#[trigger] parts[g][i]].row)) == as_keys(
        keys(rows[#[trigger] parts[h][j]].row),
    ) <==> g == h) by {
        assert(as_keys(keys(rows[parts[g][i]].row)) == as_keys(groups[g].values));
        assert(as_keys(keys(rows[parts[h][j]].row)) == as_keys(groups[h].values));
        if g < h {
            assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        } else if h < g {
            assert(as_keys(groups[h].values) != as_keys(groups[g].values));
        }
    }
}

/// A list of one is the same key as its value, so the values of a key and those that
/// a group has are one key.
proof fn lemma_single_keys(of: Seq<Value>)
    ensures
        as_keys(of.map_values(|v: Value| one(v))) == as_keys(of),
{
    let single = of.map_values(|v: Value| one(v));
    assert forall|i: int| 0 <= i < of.len() implies as_keys(single)[i] == #[trigger] as_keys(
        of,
    )[i] by {
        lemma_one_is_the_same_key(of[i]);
    }
    assert(as_keys(single) =~= as_keys(of));
}

// ---- One row of a part
/// What the node makes of the row at place `i` of a part is that row with what the
/// aggregates say for it.
proof fn lemma_made_row(
    w: World,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    ways: Seq<By>,
    rows: Table,
    turn: Seq<Placed>,
    i: int,
    at: Scope,
    top: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    span: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        within(top, at),
        reads_over(w, aggs, at, read, meets, good),
        frames_by(w, frame, at, span, good),
        all_rows_are(rows, good),
        0 <= i < turn.len(),
        turn.map_values(|x: Placed| x.row).no_duplicates(),
        forall|j: int| 0 <= j < turn.len() ==> 0 <= (#[trigger] turn[j]).row < rows.len(),
    ensures
        made_row(
            w.env,
            opentide_semantics::meaning::aggs(w, aggs),
            opentide_semantics::meaning::frame(w, frame),
            ways,
            rows,
            turn,
            i,
            top,
        ) matches Ok(out) && out.len() == 1 && is_over(
            w.env,
            rows,
            aggs,
            frame,
            span,
            read,
            meets,
            turn.map_values(|x: Placed| x.row),
            i,
            out[0],
        ),
{
    hide(nodes::windowed);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let framing = opentide_semantics::meaning::frame(w, frame);
    let part = turn.map_values(|x: Placed| x.row);
    let here = top.part(3).part(turn[i].row as nat);
    let f = |a: int|
        nodes::windowed(w.env, made[a], framing, ways, rows, turn, i, top.part(1).site, here);
    let n = aggs.len();
    reveal(opentide_semantics::meaning::aggs);
    reveal(opentide_semantics::meaning::agg);
    assert(made.len() == n);
    assert(within(here, at));
    assert forall|k: int| 0 <= k < n implies (#[trigger] f(k)) is Ok && is_said_at(
        w.env,
        aggs[k],
        rows,
        part,
        i,
        frame_rows(w.env, frame, rows, span, part, i),
        read[k],
        meets[k],
        f(k)->Ok_0,
    ) && made[k].agg.name == aggs[k].name by {
        let a = aggs[k];
        assert(made[k] == opentide_semantics::meaning::agg(w, a));
        assert(made[k].agg == a);
        lemma_windowed(
            w,
            aggs,
            k,
            frame,
            ways,
            rows,
            turn,
            i,
            at,
            here,
            top.part(1).site,
            read,
            meets,
            span,
            good,
        );
    }
    lemma_each(n, f);
    let said = each(n, f)->Ok_0;
    let t = rows[part[i]];
    let row = over(t.row, Seq::new(n, |k: int| (aggs[k].name, said[k])));
    assert forall|k: int| 0 <= k < n implies is_said_at(
        w.env,
        aggs[k],
        rows,
        part,
        i,
        frame_rows(w.env, frame, rows, span, part, i),
        read[k],
        meets[k],
        #[trigger] said[k],
    ) by {
        assert(f(k) == Ok::<Value, Stop>(said[k]));
        assert(f(k) is Ok);
    }
    assert(Seq::new(made.len(), |a: int| (made[a].agg.name, said[a])) =~= Seq::new(
        n,
        |k: int| (aggs[k].name, said[k]),
    )) by {
        assert forall|k: int| 0 <= k < n implies (#[trigger] made[k]).agg.name == aggs[k].name by {
            assert(f(k) is Ok);
        }
    }
    assert(said.len() == n);
    assert(made_row(w.env, made, framing, ways, rows, turn, i, top) == Ok::<Table, Stop>(
        seq![Tuple { row, ..t }],
    ));
    assert(is_over(w.env, rows, aggs, frame, span, read, meets, part, i, Tuple { row, ..t }));
}

/// What one aggregate says for the row at place `i` of a part.
proof fn lemma_windowed(
    w: World,
    aggs: Seq<means::Aggregate>,
    k: int,
    frame: means::Frame,
    ways: Seq<By>,
    rows: Table,
    turn: Seq<Placed>,
    i: int,
    at: Scope,
    here: Scope,
    site: Site,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    span: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        0 <= k < aggs.len(),
        reads_over(w, aggs, at, read, meets, good),
        frames_by(w, frame, at, span, good),
        all_rows_are(rows, good),
        0 <= i < turn.len(),
        turn.map_values(|x: Placed| x.row).no_duplicates(),
        forall|j: int| 0 <= j < turn.len() ==> 0 <= (#[trigger] turn[j]).row < rows.len(),
    ensures
        nodes::windowed(
            w.env,
            opentide_semantics::meaning::agg(w, aggs[k]),
            opentide_semantics::meaning::frame(w, frame),
            ways,
            rows,
            turn,
            i,
            site,
            here,
        ) matches Ok(v) && is_said_at(
            w.env,
            aggs[k],
            rows,
            turn.map_values(|x: Placed| x.row),
            i,
            frame_rows(w.env, frame, rows, span, turn.map_values(|x: Placed| x.row), i),
            read[k],
            meets[k],
            v,
        ),
{
    let a = aggs[k];
    let made = opentide_semantics::meaning::agg(w, a);
    let framing = opentide_semantics::meaning::frame(w, frame);
    let part = turn.map_values(|x: Placed| x.row);
    assert(made.agg == a && (made.of is None <==> a.of is None)) by {
        reveal(opentide_semantics::meaning::agg);
    }
    assert(!a.each && a.order is None && a.estimate is None && !(a.agg is Rank));
    assert(a.of is None ==> a.agg is Count || a.agg is RowNumber);
    assert forall|there: Scope|
        #![trigger within(there, here)]
        within(there, here) && good(there.row) implies {
        &&& a.of matches Some(x) ==> gives(w, x, there, (read[k]->Some_0)(there.row))
        &&& a.condition matches Some(q) ==> tells(w, q, there, (meets[k]->Some_0)(there.row))
    } by {
        assert(within(there, at));
        assert(within(there, at) && aggs[k] == a);
    }
    match a.agg {
        means::Agg::RowNumber => {},
        means::Agg::Lag(n) => {
            let own = own_scope(a, here.part(1));
            assert forall|there: Scope|
                #![trigger within(there, own)]
                within(there, own) && good(there.row) implies a.of matches Some(x) ==> gives(
                w,
                x,
                there,
                (read[k]->Some_0)(there.row),
            ) by {
                assert(within(there, here));
            }
            lemma_value_in(w, a, rows, turn, i - n, own, read[k]->Some_0, good);
        },
        means::Agg::Lead(n) => {
            let own = own_scope(a, here.part(1));
            assert forall|there: Scope|
                #![trigger within(there, own)]
                within(there, own) && good(there.row) implies a.of matches Some(x) ==> gives(
                w,
                x,
                there,
                (read[k]->Some_0)(there.row),
            ) by {
                assert(within(there, here));
            }
            lemma_value_in(w, a, rows, turn, i + n, own, read[k]->Some_0, good);
        },
        _ => {
            assert(within(here.part(0), at));
            lemma_framed(w, frame, rows, turn, i, at, here.part(0), span, good);
            let framed = frame_rows(w.env, frame, rows, span, part, i);
            lemma_frame_members(w.env, frame, rows, span, part, i);
            assert forall|j: int| 0 <= j < framed.len() implies 0 <= #[trigger] framed[j]
                < rows.len() by {
                assert(part.contains(framed[j]));
                let m = choose|m: int| 0 <= m < part.len() && part[m] == framed[j];
                assert(0 <= turn[m].row < rows.len());
            }
            assert forall|there: Scope|
                #![trigger within(there, here.part(1))]
                within(there, here.part(1)) && good(there.row) implies {
                &&& a.of matches Some(x) ==> gives(w, x, there, (read[k]->Some_0)(there.row))
                &&& a.condition matches Some(q) ==> tells(
                    w,
                    q,
                    there,
                    (meets[k]->Some_0)(there.row),
                )
            } by {
                assert(within(there, here));
            }
            lemma_aggregate_over(w, a, rows, framed, site, here.part(1), read[k], meets[k], good);
        },
    }
}

/// What `lag` and `lead` read: the value at another place of the part.
proof fn lemma_value_in(
    w: World,
    a: means::Aggregate,
    rows: Table,
    turn: Seq<Placed>,
    j: int,
    here: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        all_rows_are(rows, good),
        forall|m: int| 0 <= m < turn.len() ==> 0 <= (#[trigger] turn[m]).row < rows.len(),
    ensures
        opentide_semantics::meaning::agg(w, a).of matches Some(of) && (0 <= j < turn.len() ==> of(
            here.on(turn[j].row as nat, rows[turn[j].row].row),
        ) == Ok::<Value, Stop>(value_in(rows, turn.map_values(|x: Placed| x.row), j, value))),
{
    reveal(opentide_semantics::meaning::agg);
    if 0 <= j < turn.len() {
        let row = rows[turn[j].row].row;
        let there = here.on(turn[j].row as nat, row);
        assert(0 <= turn[j].row < rows.len());
        assert(good(row));
        assert(within(there, here));
        assert(gives(w, a.of->Some_0, there, value(there.row)));
        reveal(gives);
        assert(alike(there, there));
    }
}

/// The rows of a frame are rows of its part, each once.
proof fn lemma_frame_members(
    e: Env,
    frame: means::Frame,
    rows: Table,
    span: spec_fn(Record) -> Value,
    part: Seq<int>,
    i: int,
)
    requires
        part.no_duplicates(),
        0 <= i < part.len(),
    ensures
        ({
            let got = frame_rows(e, frame, rows, span, part, i);
            &&& got.no_duplicates()
            &&& forall|j: int| 0 <= j < got.len() ==> part.contains(#[trigger] got[j])
        }),
{
    match frame {
        means::Frame::All => {
            assert forall|j: int| 0 <= j < part.len() implies part.contains(
                #[trigger] part[j],
            ) by {}
        },
        means::Frame::Rows(from, to) => {
            lemma_near(part, from, to, i);
        },
        means::Frame::Span { from, to, edges, rows: ends, .. } => {
            let (first, last) = match ends {
                Some(ends) => ends,
                None => (None, None),
            };
            lemma_near(part, first, last, i);
            let some = near(part, first, last, i);
            let keeps = |m: int|
                in_span(span(rows[part[i]].row), span(rows[m].row), from, to, taken(e, edges));
            lemma_filtered_rows(some, part, keeps);
        },
    }
}

/// So are the rows near a place.
proof fn lemma_near(part: Seq<int>, from: Option<int>, to: Option<int>, i: int)
    requires
        part.no_duplicates(),
    ensures
        near(part, from, to, i).no_duplicates(),
        forall|j: int|
            0 <= j < near(part, from, to, i).len() ==> part.contains(
                #[trigger] near(part, from, to, i)[j],
            ),
{
    let got = near(part, from, to, i);
    let first = match from {
        Some(a) => held_to(i + a, part.len()),
        None => 0,
    };
    assert forall|j: int| 0 <= j < got.len() implies part.contains(#[trigger] got[j]) by {
        assert(got[j] == part[first + j]);
    }
    assert forall|j: int, k: int| 0 <= j < got.len() && 0 <= k < got.len() && j != k implies got[j]
        != got[k] by {
        assert(got[j] == part[first + j]);
        assert(got[k] == part[first + k]);
    }
}

// algebra: replace with algebra::seqs::lemma_filter_has, PR 4, once it is in (the plan's statement, a copy here)
/// And those that something keeps of them.
proof fn lemma_filtered_rows(some: Seq<int>, part: Seq<int>, keeps: spec_fn(int) -> bool)
    requires
        some.no_duplicates(),
        forall|j: int| 0 <= j < some.len() ==> part.contains(#[trigger] some[j]),
    ensures
        some.filter(keeps).no_duplicates(),
        forall|j: int|
            0 <= j < some.filter(keeps).len() ==> part.contains(#[trigger] some.filter(keeps)[j])
                && some.contains(some.filter(keeps)[j]),
    decreases some.len(),
{
    reveal(Seq::filter);
    if some.len() > 0 {
        let rest = some.drop_last();
        assert(rest.no_duplicates());
        assert forall|j: int| 0 <= j < rest.len() implies part.contains(#[trigger] rest[j]) by {
            assert(rest[j] == some[j]);
        }
        lemma_filtered_rows(rest, part, keeps);
        let before = rest.filter(keeps);
        let got = some.filter(keeps);
        let last = some.last();
        assert(part.contains(some[some.len() - 1]));
        assert(some.contains(some[some.len() - 1]));
        assert forall|j: int| 0 <= j < before.len() implies #[trigger] before[j] != last
            && some.contains(before[j]) by {
            assert(rest.contains(before[j]));
            let m = choose|m: int| 0 <= m < rest.len() && rest[m] == before[j];
            assert(some[m] == before[j]);
            assert(some[m] != some[some.len() - 1]);
        }
        if keeps(last) {
            assert(got =~= before.push(last));
        } else {
            assert(got =~= before);
        }
    }
}

// algebra: replace with algebra::seqs::lemma_each_row_kept, PR 4, once it is in (the plan's statement, a copy here)
/// Where each number below `n` gives its item or nothing, the rows are the items
/// that are kept.
proof fn lemma_each_kept(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<int>>,
    items: Seq<int>,
    keeps: spec_fn(int) -> bool,
)
    requires
        n <= items.len(),
        forall|k: int|
            0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<int>, Stop>(
                if keeps(items[k]) {
                    seq![items[k]]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) == Ok::<Seq<int>, Stop>(items.take(n as int).filter(keeps)),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(items.take(0).filter(keeps) =~= Seq::<int>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_each_kept(k, f, items, keeps);
        assert(items.take(n as int).drop_last() =~= items.take(k as int));
        assert(items.take(n as int).last() == items[k as int]);
        let before = items.take(k as int).filter(keeps);
        assert(f(k as int) is Ok);
        assert(before + Seq::<int>::empty() =~= before);
        assert(before + seq![items[k as int]] =~= before.push(items[k as int]));
    }
}

/// The node's frame of a row is [`frame_rows`].
pub(super) proof fn lemma_framed(
    w: World,
    frame: means::Frame,
    rows: Table,
    turn: Seq<Placed>,
    i: int,
    at: Scope,
    here: Scope,
    span: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        frames_by(w, frame, at, span, good),
        all_rows_are(rows, good),
        0 <= i < turn.len(),
        forall|j: int| 0 <= j < turn.len() ==> 0 <= (#[trigger] turn[j]).row < rows.len(),
    ensures
        nodes::framed(opentide_semantics::meaning::frame(w, frame), rows, turn, i, here) == Ok::<
            Seq<int>,
            Stop,
        >(frame_rows(w.env, frame, rows, span, turn.map_values(|x: Placed| x.row), i)),
{
    reveal(opentide_semantics::meaning::frame);
    let framing = opentide_semantics::meaning::frame(w, frame);
    let part = turn.map_values(|x: Placed| x.row);
    let (from, to) = framing.rows;
    let first = match from {
        Some(a) => held_to(i + a, part.len()),
        None => 0,
    };
    let end = match to {
        Some(b) => held_to(i + b + 1, part.len()),
        None => part.len() as int,
    };
    let some = near(part, from, to, i);
    let taken_rows = if first <= end {
        turn.subrange(first, end)
    } else {
        Seq::empty()
    }.map_values(|x: Placed| x.row);
    assert(taken_rows =~= some);
    match frame {
        means::Frame::All => {
            assert(some =~= part);
        },
        means::Frame::Rows(..) => {},
        means::Frame::Span { from: low, to: high, of, edges, rows: ends } => {
            assert(forall|there: Scope|
                within(there, at) && good(there.row) ==> #[trigger] gives(
                    w,
                    of,
                    there,
                    span(there.row),
                ));
            let kind = taken(w.env, edges);
            let read_of = framing.span->Some_0.0;
            let mine = span(rows[part[i]].row);
            let keeps = |m: int| in_span(mine, span(rows[m].row), low, high, kind);
            assert forall|m: int| 0 <= m < rows.len() implies #[trigger] read_of(
                here.on(m as nat, rows[m].row),
            ) == Ok::<Value, Stop>(span(rows[m].row)) by {
                let there = here.on(m as nat, rows[m].row);
                assert(good(rows[m].row));
                assert(within(there, at));
                assert(gives(w, of, there, span(there.row)));
                reveal(gives);
                assert(alike(there, there));
            }
            assert(0 <= turn[i].row < rows.len());
            assert(read_of(here.on(turn[i].row as nat, rows[turn[i].row].row)) == Ok::<Value, Stop>(
                mine,
            ));
            assert(turn.no_duplicates() || true);
            assert forall|j: int| 0 <= j < some.len() implies 0 <= #[trigger] some[j]
                < rows.len() by {
                assert(some[j] == part[first + j]);
                assert(0 <= turn[first + j].row < rows.len());
            }
            let f = |k: int|
                match read_of(here.on(some[k] as nat, rows[some[k]].row)) {
                    Err(stop) => Err(stop),
                    Ok(there) => Ok(
                        if opentide_semantics::nodes::near_by(mine, there, low, high, kind) {
                            seq![some[k]]
                        } else {
                            Seq::empty()
                        },
                    ),
                };
            assert forall|k: int| 0 <= k < some.len() implies #[trigger] f(k) == Ok::<
                Seq<int>,
                Stop,
            >(
                if keeps(some[k]) {
                    seq![some[k]]
                } else {
                    Seq::empty()
                },
            ) by {
                assert(0 <= some[k] < rows.len());
                assert(read_of(here.on(some[k] as nat, rows[some[k]].row)) == Ok::<Value, Stop>(
                    span(rows[some[k]].row),
                ));
            }
            lemma_each_kept(some.len(), f, some, keeps);
            assert(some.take(some.len() as int) =~= some);
            assert(nodes::framed(framing, rows, turn, i, here) == each_row(some.len(), f));
        },
    }
}

// ---- An aggregate over a frame
/// What an aggregate reads of some rows: the value of each, in turn.
proof fn lemma_items(
    w: World,
    a: means::Aggregate,
    table: Table,
    turn: Seq<int>,
    here: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        !a.each && a.order is None,
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        forall|k: int| 0 <= k < turn.len() ==> good(table[#[trigger] turn[k]].row),
    ensures
        items_of(opentide_semantics::meaning::agg(w, a), table, turn, here) matches Ok(items)
            && items.map_values(|i: Item| i.value) == turn.map_values(
            |i: int| one(value(table[i].row)),
        ),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    reveal(gives);
    reveal_with_fuel(each_row, 2);
    let made = opentide_semantics::meaning::agg(w, a);
    let x = a.of->Some_0;
    let n = turn.len();
    let item = |k: int|
        Item { value: one(value(table[turn[k]].row)), row: turn[k], place: Seq::empty() };
    let all = Seq::new(n, item);
    let f = |k: int|
        {
            let there = here.on(turn[k] as nat, table[turn[k]].row);
            match made.of {
                None => Ok(Seq::empty()),
                Some(of) => match of(there.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(v) => {
                        let values = if made.agg.each {
                            listed(v).map_values(|v: Value| one(v))
                        } else {
                            seq![one(v)]
                        };
                        each_row(
                            values.len(),
                            |j: int|
                                match made.order {
                                    None => Ok(
                                        seq![
                                            Item {
                                                value: values[j],
                                                row: turn[k],
                                                place: Seq::empty(),
                                            },
                                        ],
                                    ),
                                    Some(order) => match place_of(
                                        order,
                                        there.element(j as nat, "value"@, values[j]),
                                    ) {
                                        Err(stop) => Err(stop),
                                        Ok(place) => Ok(
                                            seq![Item { value: values[j], row: turn[k], place }],
                                        ),
                                    },
                                },
                        )
                    },
                },
            }
        };
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Seq<Item>, Stop>(
        seq![all[k]],
    ) by {
        let there = here.on(turn[k] as nat, table[turn[k]].row);
        assert(good(table[turn[k]].row));
        assert(within(there, here));
        assert(gives(w, x, there, value(there.row)));
        assert(alike(there.part(0), there));
        assert(seq![one(value(there.row))][0] == one(value(there.row)));
        assert(f(k)->Ok_0 =~= seq![all[k]]);
    }
    super::lemma_each_one(n, f, all);
    assert(all.take(n as int) =~= all);
    assert(items_of(made, table, turn, here) =~= each_row(n, f));
    assert(all.map_values(|i: Item| i.value) =~= turn.map_values(
        |i: int| one(value(table[i].row)),
    ));
}

/// An aggregate over some rows says what [`is_said`] asks of those that meet its
/// `where`.
proof fn lemma_aggregate_over(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: Option<spec_fn(Record) -> Value>,
    meets: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
)
    requires
        !a.each && a.order is None && a.estimate is None,
        a.of is None <==> value is None,
        a.condition is None <==> meets is None,
        a.of is None ==> a.agg is Count,
        members.no_duplicates(),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < table.len(),
        all_rows_are(table, good),
        forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> {
                &&& a.of matches Some(x) ==> gives(w, x, there, (value->Some_0)(there.row))
                &&& a.condition matches Some(q) ==> tells(w, q, there, (meets->Some_0)(there.row))
            },
    ensures
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && is_said(w.env, a, table, meeting(table, members, meets), value, v),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    let made = opentide_semantics::meaning::agg(w, a);
    assert(made.agg == a);
    assert(made.order is None);
    assert(made.of is None <==> a.of is None);
    let own = own_scope(a, here);
    let kept = meeting(table, members, meets);
    if a.condition is Some {
        assert forall|there: Scope|
            #![trigger within(there, own)]
            within(there, own) && good(there.row) implies tells(
            w,
            a.condition->Some_0,
            there,
            (meets->Some_0)(there.row),
        ) by {
            assert(within(there, here));
        }
        lemma_passing(w, a.condition->Some_0, table, members, own, meets->Some_0, good);
        lemma_filtered_rows(members, members, |m: int| (meets->Some_0)(table[m].row));
    }
    assert(kept.no_duplicates());
    assert forall|i: int| 0 <= i < kept.len() implies 0 <= #[trigger] kept[i] < table.len() by {
        if a.condition is Some {
            assert(members.contains(kept[i]));
            let m = choose|m: int| 0 <= m < members.len() && members[m] == kept[i];
            assert(0 <= members[m] < table.len());
        }
    }
    if a.of is Some {
        let read = value->Some_0;
        let x = a.of->Some_0;
        assert forall|there: Scope|
            #![trigger within(there, own)]
            within(there, own) && good(there.row) implies gives(w, x, there, read(there.row)) by {
            assert(within(there, here));
        }
        if opentide_semantics::aggregate::by_row(a) {
            let there = Scope { site: turn, ..here };
            let rows = in_picked_order(w.env, table, kept, there);
            assert(as_ordered(picked(w.env, turn, table.len()), kept) == rows);
            lemma_picked_members(w.env, table, kept, there);
            assert forall|k: int| 0 <= k < rows.len() implies good(
                table[#[trigger] rows[k]].row,
            ) by {
                assert(rows.contains(rows[k]));
                assert(kept.contains(rows[k]));
                let m = choose|m: int| 0 <= m < kept.len() && kept[m] == rows[k];
                assert(0 <= kept[m] < table.len());
            }
            lemma_items(w, a, table, rows, own, read, good);
            let order = Seq::new(rows.len(), |j: int| kept.index_of(rows[j]));
            assert forall|j: int| 0 <= j < rows.len() implies 0 <= #[trigger] order[j] < kept.len()
                && kept[order[j]] == rows[j] by {
                assert(rows.contains(rows[j]));
                assert(kept.contains(rows[j]));
            }
            assert(is_order(order, kept.len())) by {
                assert forall|i: int, j: int| 0 <= i < j < kept.len() implies #[trigger] order[i]
                    != #[trigger] order[j] by {
                    assert(kept[order[i]] == rows[i]);
                    assert(kept[order[j]] == rows[j]);
                    assert(rows[i] != rows[j]);
                }
            }
            let every = order.map_values(|i: int| one(read(table[kept[i]].row)));
            assert(every =~= rows.map_values(|i: int| one(read(table[i].row))));
        } else {
            assert forall|k: int| 0 <= k < kept.len() implies good(
                table[#[trigger] kept[k]].row,
            ) by {
                assert(0 <= kept[k] < table.len());
            }
            lemma_items(w, a, table, kept, own, read, good);
            let items = items_of(made, table, kept, own)->Ok_0;
            let values = items.map_values(|i: opentide_semantics::aggregate::Item| i.value);
            let order = picked(w.env, own.site, items.len());
            assert(values.len() == kept.len());
            assert(is_order(order, kept.len())) by {
                assert(is_order(Seq::new(items.len(), |i: int| i), items.len()));
            }
            let every = order.map_values(|i: int| one(read(table[kept[i]].row)));
            assert forall|k: int| 0 <= k < order.len() implies #[trigger] every[k]
                == items[order[k]].value by {
                assert(values[order[k]] == items[order[k]].value);
                assert(kept.map_values(|i: int| one(read(table[i].row)))[order[k]] == one(
                    read(table[kept[order[k]]].row),
                ));
            }
            assert(every =~= shuffled(w.env, own.site, items).map_values(
                |i: opentide_semantics::aggregate::Item| i.value,
            ));
        }
    }
}

/// The rows a `where` is true of are those that are so.
pub(crate) proof fn lemma_passing(
    w: World,
    q: means::Predicate,
    table: Table,
    members: Seq<int>,
    here: Scope,
    holds: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
)
    requires
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < table.len(),
        all_rows_are(table, good),
        forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> tells(w, q, there, holds(there.row)),
    ensures
        passing(opentide_semantics::equation::saying(w, q), table, members, here.part(1)) == Ok::<
            Seq<int>,
            Stop,
        >(members.filter(|m: int| holds(table[m].row))),
{
    let says = opentide_semantics::equation::saying(w, q);
    let at = here.part(1);
    let f = |k: int|
        match says(at.on(members[k] as nat, table[members[k]].row)) {
            Ok(Truth::True) => Ok(seq![members[k]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        };
    let keeps = |m: int| holds(table[m].row);
    assert forall|k: int| 0 <= k < members.len() implies #[trigger] f(k) == Ok::<Seq<int>, Stop>(
        if keeps(members[k]) {
            seq![members[k]]
        } else {
            Seq::empty()
        },
    ) by {
        let there = at.on(members[k] as nat, table[members[k]].row);
        assert(0 <= members[k] < table.len());
        assert(good(table[members[k]].row));
        assert(within(there, here));
        assert(tells(w, q, there, holds(there.row)));
        reveal(tells);
        assert(alike(there, there));
    }
    lemma_each_kept(members.len(), f, members, keeps);
    assert(members.take(members.len() as int) =~= members);
    assert(passing(says, table, members, at) == each_row(members.len(), f));
}

// ---- A `window` as a whole
/// What a `window` with no part that starts again makes of the row at place `i`.
pub(super) open spec fn made_row(
    e: Env,
    made: Seq<AggregateOf>,
    framing: nodes::FrameOf,
    ways: Seq<By>,
    rows: Table,
    part: Seq<Placed>,
    i: int,
    at: Scope,
) -> Fate<Table> {
    match each(
        made.len(),
        |a: int|
            nodes::windowed(
                e,
                made[a],
                framing,
                ways,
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
                            Seq::new(made.len(), |a: int| (made[a].agg.name, values[a])),
                        ),
                        ..t
                    },
                ],
            )
        },
    }
}

/// Two that agree on each number give the same rows. A node's own step has no
/// name, so this is how one that has a name takes its place.
broadcast proof fn lemma_same_rows<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<T>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        #[trigger] each_row(n, f) == #[trigger] each_row(n, g),
    decreases n,
{
    if n > 0 {
        lemma_same_rows((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// The rows that stand alone, with nothing for each aggregate.
pub(super) open spec fn rows_alone(rows: Table, made: Seq<AggregateOf>, alone: Seq<int>) -> Table {
    alone.map_values(
        |i: int|
            Tuple {
                row: over(
                    rows[i].row,
                    made.map_values(|a: AggregateOf| (a.agg.name, Value::Missing)),
                ),
                ..rows[i]
            },
    )
}

/// The table of the node, where its groups stand in these orders and each row of
/// them is made into these.
pub(super) proof fn lemma_window_node(
    e: Env,
    rows: Table,
    by: KeyedBy,
    ways: Seq<By>,
    framing: nodes::FrameOf,
    made: Seq<AggregateOf>,
    at: Scope,
    groups: Seq<Group>,
    alone: Seq<int>,
    turns: Seq<Seq<Placed>>,
    outs: Seq<Table>,
)
    requires
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(
            Groups { groups, alone },
        ),
        turns.len() == groups.len(),
        outs.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> ordered(
                e,
                ways,
                rows,
                (#[trigger] groups[g]).rows,
                at.part(1),
            ) == Ok::<Seq<Placed>, Stop>(turns[g]),
        forall|g: int| 0 <= g < groups.len() ==> (#[trigger] outs[g]).len() == turns[g].len(),
        forall|g: int, i: int|
            0 <= g < groups.len() && 0 <= i < turns[g].len() ==> #[trigger] made_row(
                e,
                made,
                framing,
                ways,
                rows,
                turns[g],
                i,
                at,
            ) == Ok::<Table, Stop>(seq![outs[g][i]]),
    ensures
        nodes::window(e, rows, by, ways, framing, None, None, made, at) == Ok::<Table, Stop>(
            rows_alone(rows, made, alone) + outs.flatten(),
        ),
{
    hide(grouped_by);
    hide(ordered);
    hide(nodes::windowed);
    reveal(opentide_semantics::nodes::window);
    let step = |g: int|
        match ordered(e, ways, rows, groups[g].rows, at.part(1)) {
            Err(stop) => Err(stop),
            Ok(turn) => match nodes::parts(rows, turn, None, None, at.part(2)) {
                Err(stop) => Err(stop),
                Ok(parts) => each_row(
                    parts.len(),
                    |p: int|
                        each_row(
                            parts[p].len(),
                            |i: int| made_row(e, made, framing, ways, rows, parts[p], i, at),
                        ),
                ),
            },
        };
    assert forall|g: int| 0 <= g < groups.len() implies #[trigger] step(g) == Ok::<Table, Stop>(
        outs[g],
    ) by {
        let turn = turns[g];
        assert(ordered(e, ways, rows, groups[g].rows, at.part(1)) == Ok::<Seq<Placed>, Stop>(turn));
        lemma_one_part(rows, turn, at.part(2));
        let parts = seq![turn];
        let inner = |i: int| made_row(e, made, framing, ways, rows, turn, i, at);
        assert(outs[g].len() == turn.len());
        assert forall|i: int| 0 <= i < turn.len() implies #[trigger] inner(i) == Ok::<Table, Stop>(
            seq![outs[g][i]],
        ) by {
            assert(made_row(e, made, framing, ways, rows, turns[g], i, at) == Ok::<Table, Stop>(
                seq![outs[g][i]],
            ));
        }
        super::lemma_each_one(turn.len(), inner, outs[g]);
        assert(outs[g].take(turn.len() as int) =~= outs[g]);
        let outer = |p: int|
            each_row(
                parts[p].len(),
                |i: int| made_row(e, made, framing, ways, rows, parts[p], i, at),
            );
        assert(outer(0) == Ok::<Table, Stop>(outs[g])) by {
            let again = |i: int| made_row(e, made, framing, ways, rows, parts[0], i, at);
            lemma_same_rows(turn.len(), again, inner);
        }
        reveal_with_fuel(each_row, 2);
        assert(Seq::<Tuple>::empty() + outs[g] =~= outs[g]);
        assert(each_row(1, outer) == Ok::<Table, Stop>(outs[g]));
    }
    lemma_each_list(groups.len(), step, outs);
    assert(outs.take(groups.len() as int) =~= outs);
    broadcast use lemma_same_rows;

}

/// With nothing to start it again, a part is all its rows.
proof fn lemma_one_part(rows: Table, turn: Seq<Placed>, at: Scope)
    ensures
        nodes::parts(rows, turn, None, None, at) == Ok::<Seq<Seq<Placed>>, Stop>(seq![turn]),
    decreases turn.len(),
{
    if turn.len() == 0 {
        assert(turn =~= Seq::empty());
    } else {
        let rest = turn.drop_last();
        lemma_one_part(rows, rest, at);
        let done = seq![rest];
        assert(rest.push(turn.last()) =~= turn);
        assert(done.drop_last().push(done.last().push(turn.last())) =~= seq![turn]);
    }
}

/// Where each number below `n` gives a table, the rows are those tables, one after
/// the other.
proof fn lemma_each_list<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, of: Seq<Seq<T>>)
    requires
        n <= of.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(of[k]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int).flatten()),
    decreases n,
{
    if n == 0 {
        assert(of.take(0) =~= Seq::<Seq<T>>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_each_list(k, f, of);
        assert(f(k as int) == Ok::<Seq<T>, Stop>(of[k as int]));
        of.take(k as int).lemma_flatten_push(of[k as int]);
        assert(of.take(k as int).push(of[k as int]) =~= of.take(n as int));
    }
}

/// One list, put after nothing, is that list.
proof fn lemma_flatten_one<T>(of: Seq<T>)
    ensures
        seq![of].flatten() == of,
{
    Seq::<Seq<T>>::empty().lemma_flatten_push(of);
    assert(Seq::<Seq<T>>::empty().push(of) =~= seq![of]);
    assert(Seq::<Seq<T>>::empty().flatten() =~= Seq::<T>::empty());
    assert(Seq::<T>::empty() + of =~= of);
}

// ---- Some rows in order
/// The rows with these numbers, sorted as a `window` or a `keep` sorts them: each
/// once, in an order that goes by the values of the order's keys.
pub(super) proof fn lemma_sorted_members(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    members: Seq<int>,
    at: Scope,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        forall|one: Scope, k: int|
            within(one, at) && good(one.row) && 0 <= k < of.len() ==> #[trigger] gives(
                w,
                of[k].by,
                one,
                values(one.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == of.len(),
        all_rows_are(rows, good),
        members.no_duplicates(),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
    ensures
        ordered(w.env, opentide_semantics::meaning::by(w, of), rows, members, here) matches Ok(out)
            && {
            let turn = out.map_values(|x: Placed| x.row);
            &&& turn.len() == members.len()
            &&& turn.no_duplicates()
            &&& forall|x: int| #[trigger] turn.contains(x) <==> members.contains(x)
            &&& is_sorted(rows, turn, directions(w.env, of), values)
        },
{
    let order = opentide_semantics::meaning::by(w, of);
    lemma_picked_members(w.env, rows, members, here);
    let chosen = in_picked_order(w.env, rows, members, here);
    let len = chosen.len();
    let place = |k: int|
        match place_of(order, here.on(chosen[k] as nat, rows[chosen[k]].row)) {
            Ok(place) => Ok(seq![Placed { row: chosen[k], place }]),
            Err(stop) => Err(stop),
        };
    let found = Seq::new(
        len,
        |k: int| Placed { row: chosen[k], place: as_keys(values(rows[chosen[k]].row)) },
    );
    assert forall|k: int| 0 <= k < len implies #[trigger] place(k) == Ok::<Seq<Placed>, Stop>(
        seq![found[k]],
    ) by {
        assert(chosen.contains(chosen[k]));
        assert(members.contains(chosen[k]));
        assert(0 <= chosen[k] < rows.len());
        let row = rows[chosen[k]].row;
        assert(good(row));
        lemma_place(w, of, at, here.on(chosen[k] as nat, row), values, good);
    }
    super::lemma_each_one(len, place, found);
    assert(found.take(len as int) =~= found);
    assert(each_row(len, place) == Ok::<Seq<Placed>, Stop>(found));
    let cmp = |a: Placed, b: Placed| places(order, a.place, b.place, order.len());
    assert(cmp =~= by_places(order));
    assert(ordered(w.env, order, rows, members, here) == Ok::<Seq<Placed>, Stop>(
        sorted(found, cmp),
    ));
    lemma_sorted_places(w, of, rows, chosen, values, found);
}

/// Rows with their places, sorted by them, are the same rows, each once, and no
/// later one stands before an earlier one.
proof fn lemma_sorted_places(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    chosen: Seq<int>,
    values: spec_fn(Record) -> Seq<Value>,
    found: Seq<Placed>,
)
    requires
        chosen.no_duplicates(),
        found.len() == chosen.len(),
        forall|k: int|
            0 <= k < found.len() ==> (#[trigger] found[k]).row == chosen[k] && found[k].place
                == as_keys(values(rows[chosen[k]].row)),
    ensures
        ({
            let order = opentide_semantics::meaning::by(w, of);
            let out = sorted(found, by_places(order));
            let turn = out.map_values(|x: Placed| x.row);
            &&& turn.len() == chosen.len()
            &&& turn.no_duplicates()
            &&& forall|x: int| #[trigger] turn.contains(x) <==> chosen.contains(x)
            &&& is_sorted(rows, turn, directions(w.env, of), values)
        }),
{
    let order = opentide_semantics::meaning::by(w, of);
    let len = chosen.len();
    let cmp = by_places(order);
    lemma_places_sort(order, found);
    let out = sorted(found, cmp);
    let turn = out.map_values(|x: Placed| x.row);
    assert forall|i: int| 0 <= i < len implies #[trigger] chosen.contains(turn[i]) && out[i].place
        == as_keys(values(rows[turn[i]].row)) by {
        assert(found.contains(out[i]));
        let m = choose|m: int| 0 <= m < found.len() && found[m] == out[i];
        assert(chosen[m] == turn[i]);
    }
    assert(turn.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < turn.len() && 0 <= j < turn.len() && i != j implies turn[i] != turn[j] by {
            if i < j {
                assert(out[i].row != out[j].row);
            } else {
                assert(out[j].row != out[i].row);
            }
        }
    }
    lemma_same_numbers(turn, chosen);
    assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]).place == as_keys(
        values(rows[out[i].row].row),
    ) by {
        assert(chosen.contains(turn[i]));
    }
    lemma_turn_sorted(w, of, rows, out, values);
}

/// Rows with their places, none after a later one, are sorted as the keys say.
#[verifier::spinoff_prover]
proof fn lemma_turn_sorted(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    out: Seq<Placed>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        forall|i: int|
            0 <= i < out.len() ==> (#[trigger] out[i]).place == as_keys(
                values(rows[out[i].row].row),
            ),
        forall|i: int, j: int|
            0 <= i < j < out.len() ==> !(by_places(opentide_semantics::meaning::by(w, of))(
                #[trigger] out[i],
                #[trigger] out[j],
            ) is After),
    ensures
        is_sorted(rows, out.map_values(|x: Placed| x.row), directions(w.env, of), values),
{
    let order = opentide_semantics::meaning::by(w, of);
    let cmp = by_places(order);
    let turn = out.map_values(|x: Placed| x.row);
    let ways = directions(w.env, of);
    reveal(opentide_semantics::meaning::by);
    assert forall|i: int, j: int| 0 <= i < j < turn.len() implies !(stands(
        ways,
        as_keys(values(rows[#[trigger] turn[i]].row)),
        as_keys(values(rows[#[trigger] turn[j]].row)),
        ways.len(),
    ) is After) by {
        assert(!(cmp(out[i], out[j]) is After));
        assert(out[i].place == as_keys(values(rows[out[i].row].row)));
        assert(out[j].place == as_keys(values(rows[out[j].row].row)));
        lemma_places_stand(order, ways, out[i].place, out[j].place, ways.len());
    }
}

/// What a `window` and a `keep` sort by.
spec fn by_places(order: Seq<By>) -> spec_fn(Placed, Placed) -> Order {
    |a: Placed, b: Placed| places(order, a.place, b.place, order.len())
}

/// Rows with their places, sorted by them: each still once, none after a later one.
proof fn lemma_places_sort(order: Seq<By>, found: Seq<Placed>)
    requires
        forall|i: int, j: int|
            0 <= i < j < found.len() ==> (#[trigger] found[i]).row != (#[trigger] found[j]).row,
    ensures
        ({
            let out = sorted(found, by_places(order));
            &&& out.len() == found.len()
            &&& forall|i: int| 0 <= i < found.len() ==> found.contains(#[trigger] out[i])
            &&& forall|i: int, j: int|
                0 <= i < j < found.len() ==> (#[trigger] out[i]).row != (#[trigger] out[j]).row
            &&& forall|i: int, j: int|
                0 <= i < j < found.len() ==> !(by_places(order)(
                    #[trigger] out[i],
                    #[trigger] out[j],
                ) is After)
        }),
{
    let cmp = by_places(order);
    assert forall|a: Placed, b: Placed| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        lemma_places_order(order, a.place, b.place, a.place, order.len());
    }
    assert forall|a: Placed, b: Placed, c: Placed|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        lemma_places_order(order, a.place, b.place, c.place, order.len());
    }
    let row = |p: Placed| p.row;
    assert forall|i: int, j: int| 0 <= i < j < found.len() implies row(#[trigger] found[i]) != row(
        #[trigger] found[j],
    ) by {}
    lemma_sorted_order(found, cmp, row);
    let out = sorted(found, cmp);
    assert forall|i: int, j: int| 0 <= i < j < found.len() implies (#[trigger] out[i]).row != (
    #[trigger] out[j]).row by {
        assert(row(out[i]) != row(out[j]));
    }
}

/// As many numbers, each once and all of them among others that are each once, are
/// those others.
proof fn lemma_same_numbers(turn: Seq<int>, chosen: Seq<int>)
    requires
        turn.len() == chosen.len(),
        turn.no_duplicates(),
        chosen.no_duplicates(),
        forall|i: int| 0 <= i < turn.len() ==> #[trigger] chosen.contains(turn[i]),
    ensures
        forall|x: int| #[trigger] turn.contains(x) <==> chosen.contains(x),
{
    assert forall|x: int| turn.to_set().contains(x) implies chosen.to_set().contains(x) by {
        let i = choose|i: int| 0 <= i < turn.len() && turn[i] == x;
        assert(chosen.contains(turn[i]));
    }
    turn.unique_seq_to_set();
    chosen.unique_seq_to_set();
    vstd::set_lib::lemma_subset_equality(turn.to_set(), chosen.to_set());
    assert forall|x: int| #[trigger] turn.contains(x) <==> chosen.contains(x) by {
        assert(turn.to_set().contains(x) <==> chosen.to_set().contains(x));
    }
}

/// What a row is ordered by.
proof fn lemma_place(
    w: World,
    of: Seq<means::OrderKey>,
    at: Scope,
    there: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(there, at),
        good(there.row),
        forall|one: Scope, k: int|
            within(one, at) && good(one.row) && 0 <= k < of.len() ==> #[trigger] gives(
                w,
                of[k].by,
                one,
                values(one.row)[k],
            ),
        values(there.row).len() == of.len(),
    ensures
        place_of(opentide_semantics::meaning::by(w, of), there) == Ok::<Seq<Key>, Stop>(
            as_keys(values(there.row)),
        ),
{
    reveal(opentide_semantics::meaning::by);
    let order = opentide_semantics::meaning::by(w, of);
    let terms = order.map_values(|b: By| b.term);
    assert forall|j: int| 0 <= j < terms.len() implies #[trigger] (terms[j])(there.part(j as nat))
        == Ok::<Value, Stop>(values(there.row)[j]) by {
        let one = there.part(j as nat);
        assert(within(one, at));
        assert(gives(w, of[j].by, one, values(one.row)[j]));
        reveal(gives);
        assert(alike(one, one));
    }
    lemma_read(terms, there, values(there.row));
}

/// Terms that are read in turn give their values.
pub(super) proof fn lemma_read(terms: Seq<Reads>, here: Scope, of: Seq<Value>)
    requires
        terms.len() == of.len(),
        forall|k: int|
            0 <= k < terms.len() ==> #[trigger] (terms[k])(here.part(k as nat)) == Ok::<
                Value,
                Stop,
            >(of[k]),
    ensures
        read_all(terms, here) == Ok::<Seq<Value>, Stop>(of),
{
    let f = |i: int| (terms[i])(here.part(i as nat));
    lemma_each(terms.len(), f);
    assert forall|i: int| 0 <= i < terms.len() implies (#[trigger] f(i)) is Ok by {
        assert((terms[i])(here.part(i as nat)) == Ok::<Value, Stop>(of[i]));
    }
    let read = each(terms.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] read[i] == of[i] by {
        assert(f(i) == Ok::<Value, Stop>(read[i]));
        assert((terms[i])(here.part(i as nat)) == Ok::<Value, Stop>(of[i]));
    }
    assert(read =~= of);
    assert(read_all(terms, here) == each(terms.len(), f));
}

// ---- The engine's pick of some rows
// algebra: replace with algebra::orders::lemma_is_order, PR 5, once it is in (the plan's statement, a copy here)
/// An order of all rows has each of them.
proof fn lemma_order_has(order: Seq<int>, len: nat, x: int)
    requires
        is_order(order, len),
        0 <= x < len,
    ensures
        order.contains(x),
{
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, len as int);
    vstd::set_lib::lemma_int_range(0, len as int);
    assert forall|y: int| order.to_set().contains(y) implies #[trigger] all.contains(y) by {
        let k = choose|k: int| 0 <= k < order.len() && order[k] == y;
        assert(0 <= order[k] < len);
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), all);
    assert(order.to_set().contains(x));
}

/// What a list holds with one more.
proof fn lemma_push_holds(of: Seq<int>, x: int, asked: int)
    ensures
        of.push(x).contains(asked) <==> of.contains(asked) || asked == x,
{
    let more = of.push(x);
    if of.contains(asked) {
        let k = choose|k: int| 0 <= k < of.len() && of[k] == asked;
        assert(more[k] == asked);
    }
    if asked == x {
        assert(more[of.len() as int] == asked);
    }
    if more.contains(asked) && asked != x {
        let k = choose|k: int| 0 <= k < more.len() && more[k] == asked;
        assert(of[k] == asked);
    }
}

/// A number stands once among some that are each once, or not at all.
proof fn lemma_times(members: Seq<int>, x: int)
    requires
        members.no_duplicates(),
    ensures
        times_in(members, x) == if members.contains(x) {
            1nat
        } else {
            0nat
        },
    decreases members.len(),
{
    if members.len() > 0 {
        let rest = members.drop_last();
        assert(rest.no_duplicates());
        lemma_times(rest, x);
        assert(rest.push(members.last()) =~= members);
        lemma_push_holds(rest, members.last(), x);
        if members.last() == x && rest.contains(x) {
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == x;
            assert(members[k] == members[members.len() - 1]);
        }
    }
}

/// The members in the order of some numbers are those of both, each once.
proof fn lemma_in_order_of(order: Seq<int>, members: Seq<int>)
    requires
        order.no_duplicates(),
        members.no_duplicates(),
    ensures
        as_ordered(order, members).no_duplicates(),
        forall|x: int| #[trigger]
            as_ordered(order, members).contains(x) <==> order.contains(x) && members.contains(x),
    decreases order.len(),
{
    if order.len() > 0 {
        let rest = order.drop_last();
        let last = order.last();
        assert(rest.no_duplicates());
        lemma_in_order_of(rest, members);
        lemma_times(members, last);
        let before = as_ordered(rest, members);
        let got = as_ordered(order, members);
        assert(rest.push(last) =~= order);
        assert(!rest.contains(last)) by {
            if rest.contains(last) {
                let k = choose|k: int| 0 <= k < rest.len() && rest[k] == last;
                assert(order[k] == order[order.len() - 1]);
            }
        }
        if members.contains(last) {
            assert(got =~= before.push(last));
            assert(!before.contains(last));
            assert forall|i: int, j: int|
                0 <= i < got.len() && 0 <= j < got.len() && i != j implies got[i] != got[j] by {
                if i < before.len() {
                    assert(before.contains(before[i]));
                }
                if j < before.len() {
                    assert(before.contains(before[j]));
                }
            }
        } else {
            assert(got =~= before);
        }
        assert forall|x: int| #[trigger]
            got.contains(x) <==> order.contains(x) && members.contains(x) by {
            lemma_push_holds(rest, last, x);
            lemma_push_holds(before, last, x);
        }
    }
}

/// Some rows in the order the engine picks are those rows, each once.
proof fn lemma_picked_members(e: Env, table: Table, members: Seq<int>, at: Scope)
    requires
        members.no_duplicates(),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < table.len(),
    ensures
        ({
            let got = in_picked_order(e, table, members, at);
            &&& got.len() == members.len()
            &&& got.no_duplicates()
            &&& forall|x: int| #[trigger] got.contains(x) <==> members.contains(x)
        }),
{
    let len = table.len();
    let order = picked(e, at.site, len);
    assert(is_order(order, len)) by {
        assert(is_order(Seq::new(len, |i: int| i), len));
    }
    assert(order.no_duplicates());
    lemma_in_order_of(order, members);
    let got = in_picked_order(e, table, members, at);
    assert forall|x: int| #[trigger] got.contains(x) <==> members.contains(x) by {
        if members.contains(x) {
            let k = choose|k: int| 0 <= k < members.len() && members[k] == x;
            assert(0 <= members[k] < len);
            lemma_order_has(order, len, x);
        }
    }
    assert(got.to_set() =~= members.to_set());
    got.unique_seq_to_set();
    members.unique_seq_to_set();
}

// ---- How places of rows stand, and sorting by it
// These are as in `rows.rs`, which keeps them to itself.
/// Whether `ac` is how a stands to c, when `ab` and `bc` are how a stands to b and
/// b to c.
spec fn chained(ab: Order, bc: Order, ac: Order) -> bool {
    &&& ab is Tied ==> ac == bc
    &&& bc is Tied ==> ac == ab
    &&& ab == bc ==> ac == ab
}

/// Texts turn round.
proof fn lemma_texts_turn(a: Text, b: Text)
    ensures
        texts(b, a) == turned(texts(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts_turn(a.skip(1), b.skip(1));
    }
}

/// Texts chain.
proof fn lemma_texts_chain(a: Text, b: Text, c: Text)
    ensures
        chained(texts(a, b), texts(b, c), texts(a, c)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        lemma_texts_chain(a.skip(1), b.skip(1), c.skip(1));
    }
}

/// Keys turn round.
proof fn lemma_key_turn(a: Key, b: Key)
    ensures
        keys(b, a) == turned(keys(a, b)),
    decreases a, 1nat, 0nat,
{
    match (a, b) {
        (Key::Str(x), Key::Str(y)) => lemma_texts_turn(x, y),
        (Key::List(_), Key::List(_)) => lemma_lists_turn(a, b, 0),
        (Key::Map(_), Key::Map(_)) => lemma_maps_turn(a, b, 0),
        _ => {},
    }
}

/// So do lists, from a place on.
proof fn lemma_lists_turn(a: Key, b: Key, i: nat)
    requires
        a is List,
        b is List,
    ensures
        key_lists(b, a->List_0, i) == turned(key_lists(a, b->List_0, i)),
    decreases a, 0nat, b->List_0.len() - i,
{
    let (x, y) = (a->List_0, b->List_0);
    if i < x.len() && i < y.len() {
        lemma_key_turn(x[i as int], y[i as int]);
        lemma_lists_turn(a, b, i + 1);
    }
}

/// And maps.
proof fn lemma_maps_turn(a: Key, b: Key, i: nat)
    requires
        a is Map,
        b is Map,
    ensures
        key_maps(b, a->Map_0, i) == turned(key_maps(a, b->Map_0, i)),
    decreases a, 0nat, b->Map_0.len() - i,
{
    let (x, y) = (a->Map_0, b->Map_0);
    if i < x.len() && i < y.len() {
        lemma_texts_turn(x[i as int].0, y[i as int].0);
        lemma_key_turn(x[i as int].1, y[i as int].1);
        lemma_maps_turn(a, b, i + 1);
    }
}

/// Keys chain: what is before what is before a key is before it.
proof fn lemma_key_chain(a: Key, b: Key, c: Key)
    ensures
        chained(keys(a, b), keys(b, c), keys(a, c)),
    decreases a, 1nat, 0nat,
{
    match (a, b, c) {
        (Key::Str(x), Key::Str(y), Key::Str(z)) => lemma_texts_chain(x, y, z),
        (Key::List(_), Key::List(_), Key::List(_)) => lemma_lists_chain(a, b, c, 0),
        (Key::Map(_), Key::Map(_), Key::Map(_)) => lemma_maps_chain(a, b, c, 0),
        _ => {
            lemma_keys(a, b);
            lemma_keys(b, c);
        },
    }
}

/// So do lists, from a place on.
proof fn lemma_lists_chain(a: Key, b: Key, c: Key, i: nat)
    requires
        a is List,
        b is List,
        c is List,
    ensures
        chained(key_lists(a, b->List_0, i), key_lists(b, c->List_0, i), key_lists(a, c->List_0, i)),
    decreases a, 0nat, a->List_0.len() - i,
{
    let (x, y, z) = (a->List_0, b->List_0, c->List_0);
    if i < x.len() && i < y.len() && i < z.len() {
        lemma_key_chain(x[i as int], y[i as int], z[i as int]);
        lemma_lists_chain(a, b, c, i + 1);
    }
}

/// And maps.
proof fn lemma_maps_chain(a: Key, b: Key, c: Key, i: nat)
    requires
        a is Map,
        b is Map,
        c is Map,
    ensures
        chained(key_maps(a, b->Map_0, i), key_maps(b, c->Map_0, i), key_maps(a, c->Map_0, i)),
    decreases a, 0nat, a->Map_0.len() - i,
{
    let (x, y, z) = (a->Map_0, b->Map_0, c->Map_0);
    if i < x.len() && i < y.len() && i < z.len() {
        lemma_texts_chain(x[i as int].0, y[i as int].0, z[i as int].0);
        lemma_key_chain(x[i as int].1, y[i as int].1, z[i as int].1);
        lemma_maps_chain(a, b, c, i + 1);
    }
}

// algebra: replace with told::rows::lemma_places_order (a public twin), PR 5, once it is in (the plan's statement, a copy here)
/// How the places of rows stand is an order, which a sort can go by.
proof fn lemma_places_order(order: Seq<By>, a: Seq<Key>, b: Seq<Key>, c: Seq<Key>, n: nat)
    ensures
        chained(places(order, a, b, n), places(order, b, c, n), places(order, a, c, n)),
        places(order, b, a, n) == turned(places(order, a, b, n)),
    decreases n,
{
    hide(keys);
    if 0 < n <= order.len() {
        let m = (n - 1) as nat;
        lemma_places_order(order, a, b, c, m);
        let (x, y, z) = (a[m as int], b[m as int], c[m as int]);
        lemma_key_chain(x, y, z);
        lemma_key_turn(x, y);
        lemma_key_turn(y, z);
        lemma_key_turn(x, z);
    }
}

/// The places of an order stand as its directions say.
proof fn lemma_places_stand(order: Seq<By>, by: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>, n: nat)
    requires
        order.len() == by.len(),
        forall|k: int|
            0 <= k < order.len() ==> (#[trigger] order[k]).dir == by[k].0 && order[k].missing
                == by[k].1,
    ensures
        places(order, a, b, n) == stands(by, a, b, n),
    decreases n,
{
    if 0 < n <= by.len() {
        lemma_places_stand(order, by, a, b, (n - 1) as nat);
        assert(order[n - 1].dir == by[n - 1].0);
    }
}

/// Where `placed` puts one more item: behind the last that does not come after it.
spec fn slot<T>(items: Seq<T>, x: T, by: spec_fn(T, T) -> Order) -> int
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        slot(items.drop_last(), x, by)
    } else {
        items.len() as int
    }
}

/// `placed` puts the item in at one place, and moves none of the others.
proof fn lemma_placed_slot<T>(items: Seq<T>, x: T, by: spec_fn(T, T) -> Order)
    ensures
        0 <= slot(items, x, by) <= items.len(),
        placed(items, x, by) == items.insert(slot(items, x, by), x),
        slot(items, x, by) > 0 ==> !(by(items[slot(items, x, by) - 1], x) is After),
        forall|i: int|
            slot(items, x, by) <= i < items.len() ==> by(#[trigger] items[i], x) is After,
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        let rest = items.drop_last();
        lemma_placed_slot(rest, x, by);
        let k = slot(rest, x, by);
        assert(rest.insert(k, x).push(items.last()) =~= items.insert(k, x));
        assert forall|i: int| k <= i < items.len() implies by(#[trigger] items[i], x) is After by {
            if i < rest.len() {
                assert(rest[i] == items[i]);
            }
        }
    } else {
        assert(items.push(x) =~= items.insert(items.len() as int, x));
    }
}

// algebra: replace with told::rows::lemma_sorted_order and algebra::orders::lemma_sorted, PR 5, once it is in (the plan's statement, a copy here)
/// Sorting by an order gives the same items, each once by what `of` tells them
/// apart by, and none after a later one.
proof fn lemma_sorted_order<T>(items: Seq<T>, by: spec_fn(T, T) -> Order, of: spec_fn(T) -> int)
    requires
        forall|a: T, b: T| #[trigger] by(b, a) == turned(by(a, b)),
        forall|a: T, b: T, c: T|
            !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) ==> !(by(
                a,
                c,
            ) is After),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> of(#[trigger] items[i]) != of(#[trigger] items[j]),
    ensures
        sorted(items, by).len() == items.len(),
        forall|i: int| 0 <= i < items.len() ==> items.contains(#[trigger] sorted(items, by)[i]),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> of(#[trigger] sorted(items, by)[i]) != of(
                #[trigger] sorted(items, by)[j],
            ),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> !(by(
                #[trigger] sorted(items, by)[i],
                #[trigger] sorted(items, by)[j],
            ) is After),
    decreases items.len(),
{
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert forall|i: int, j: int| 0 <= i < j < front.len() implies of(#[trigger] front[i])
            != of(#[trigger] front[j]) by {
            assert(front[i] == items[i] && front[j] == items[j]);
        }
        lemma_sorted_order(front, by, of);
        let rest = sorted(front, by);
        lemma_placed_slot(rest, x, by);
        let k = slot(rest, x, by);
        let out = sorted(items, by);
        assert(out == rest.insert(k, x));
        assert forall|i: int| 0 <= i < rest.len() implies items.contains(#[trigger] rest[i]) && of(
            rest[i],
        ) != of(x) by {
            let m = choose|m: int| 0 <= m < front.len() && front[m] == rest[i];
            assert(items[m] == rest[i]);
            assert(of(items[m]) != of(items[items.len() - 1]));
        }
        assert forall|i: int| 0 <= i < items.len() implies items.contains(#[trigger] out[i]) by {
            if i == k {
                assert(items[items.len() - 1] == out[i]);
            } else {
                assert(out[i] == rest[if i < k {
                    i
                } else {
                    i - 1
                }]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < items.len() implies of(#[trigger] out[i]) != of(
            #[trigger] out[j],
        ) && !(by(out[i], out[j]) is After) by {
            if i == k {
                assert(out[j] == rest[j - 1]);
                assert(by(rest[j - 1], x) is After);
            } else if j == k {
                assert(out[i] == rest[i]);
                assert(!(by(rest[k - 1], x) is After));
                if i < k - 1 {
                    assert(!(by(rest[i], rest[k - 1]) is After));
                }
            } else {
                let (a, b) = (
                    if i < k {
                        i
                    } else {
                        i - 1
                    },
                    if j < k {
                        j
                    } else {
                        j - 1
                    },
                );
                assert(out[i] == rest[a] && out[j] == rest[b]);
                assert(of(rest[a]) != of(rest[b]));
                assert(!(by(rest[a], rest[b]) is After));
            }
        }
    }
}

/// Each lemma on a table of a few rows: an answer it allows and one it refuses.
#[cfg(verus_keep_ghost)]
mod sane {
    use super::super::rows::{directions, is_sorted, stands};
    use super::*;
    use opentide_semantics::env::{Env, is_order};
    use opentide_semantics::keys::as_keys;
    use opentide_semantics::records::lemma_texts;
    use opentide_semantics::value::{Key, Order, Record, below, column, place, texts, with};
    use opentide_semantics::words::{Dir, DropKeep, Edges, ListKey, Maps, MissingKey, Place};

    /// A row that only its number tells from another.
    spec fn row(n: int) -> Tuple {
        Tuple { row: seq![("n"@, Value::Int(n))], behind: Set::empty() }
    }

    /// Two rows and then one are the three in that order, and in no other.
    proof fn union_of_two(w: World, p: means::Plan, at: Scope)
        requires
            p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2
                && table(w, inputs[0], at.part(0)) == Ok::<Table, Stop>(seq![row(1), row(2)])
                && table(w, inputs[1], at.part(1)) == Ok::<Table, Stop>(seq![row(3)]),
        ensures
            table(w, p, at) == Ok::<Table, Stop>(seq![row(1), row(2), row(3)]),
            table(w, p, at) != Ok::<Table, Stop>(seq![row(3), row(1), row(2)]),
    {
        lemma_union_two(w, p, at);
        assert(seq![row(1), row(2)] + seq![row(3)] =~= seq![row(1), row(2), row(3)]);
        assert(row(1).row[0].1 != row(3).row[0].1);
        assert(seq![row(1), row(2), row(3)][0] != seq![row(3), row(1), row(2)][0]);
    }

    /// Where the first input stops, so does the node, whatever the second gives.
    proof fn union_of_a_stop(w: World, p: means::Plan, at: Scope)
        requires
            p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2
                && table(w, inputs[0], at.part(0)) == Err::<Table, Stop>(Stop::Run),
        ensures
            table(w, p, at) == Err::<Table, Stop>(Stop::Run),
            table(w, p, at) != Ok::<Table, Stop>(Seq::empty()),
    {
        lemma_union_tells(w, p, at);
        if let means::Plan::Union { inputs, tag } = p {
            assert(input_table(w, inputs, at, 0) is Err);
        }
    }

    /// A row with a time, and an event of its own behind it.
    spec fn stamped(n: nat) -> Tuple {
        Tuple {
            row: seq![("t"@, Value::Time(n as int))],
            behind: Set::empty().insert(Seq::new(n, |i: int| 'e')),
        }
    }

    /// The value a row has first.
    spec fn first_value(row: Record) -> Value {
        row[0].1
    }

    /// The one order of the two rows that goes by their times.
    proof fn later_first(
        rows: Table,
        turn: Seq<int>,
        ways: Seq<(Dir, Place)>,
        values: spec_fn(Record) -> Seq<Value>,
    )
        requires
            rows == seq![stamped(2), stamped(1)],
            ways.len() == 1 && ways[0] == (Dir::Asc, Place::Last),
            forall|row: Record| #[trigger] values(row) == seq![first_value(row)],
            is_order(turn, 2),
            is_sorted(rows, turn, ways, values),
        ensures
            turn[0] == 1 && turn[1] == 0,
    {
        assert(turn[0] != turn[1]);
        if turn[0] == 0 {
            reveal_with_fuel(stands, 2);
            assert(values(rows[0].row) == seq![Value::Time(2)]);
            assert(values(rows[1].row) == seq![Value::Time(1)]);
            assert(as_keys(seq![Value::Time(2)]) =~= seq![Key::Time(2)]);
            assert(as_keys(seq![Value::Time(1)]) =~= seq![Key::Time(1)]);
            assert(stands(
                ways,
                as_keys(values(rows[turn[0]].row)),
                as_keys(values(rows[turn[1]].row)),
                ways.len(),
            ) is After);
        }
    }

    /// Two rows numbered by their time: the earlier one is first, and not the other.
    proof fn numbered_by_time(w: World, p: means::Plan, at: Scope)
        requires
            p matches means::Plan::Window { input, partition, order, before, after, aggs, .. } && {
                &&& partition.terms.len() == 0
                &&& before is None && after is None
                &&& aggs.len() == 1 && aggs[0].agg is RowNumber
                &&& order matches means::Choice::Set(of) && of.len() == 1 && of[0].dir
                    == means::Choice::Set(Dir::Asc) && of[0].missing == means::Choice::Set(
                    Place::Last,
                ) && forall|here: Scope| #[trigger] gives(w, of[0].by, here, first_value(here.row))
                &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(seq![stamped(2), stamped(1)])
            },
        ensures
            p matches means::Plan::Window { aggs, .. } && {
                &&& table(w, p, at) == Ok::<Table, Stop>(
                    seq![
                        numbered(stamped(1), aggs[0].name, 0),
                        numbered(stamped(2), aggs[0].name, 1),
                    ],
                )
                &&& table(w, p, at) != Ok::<Table, Stop>(
                    seq![
                        numbered(stamped(2), aggs[0].name, 0),
                        numbered(stamped(1), aggs[0].name, 1),
                    ],
                )
            },
    {
        let values = |row: Record| seq![first_value(row)];
        let good = |row: Record| true;
        lemma_numbered_on(w, p, at, values, good);
        if let means::Plan::Window { order, aggs, .. } = p {
            let rows = seq![stamped(2), stamped(1)];
            let name = aggs[0].name;
            let out = table(w, p, at)->Ok_0;
            let ways = directions(w.env, order->Set_0);
            assert(ways[0] == (Dir::Asc, Place::Last));
            let turn = choose|turn: Seq<int>| #[trigger]
                is_order(turn, rows.len()) && is_sorted(rows, turn, ways, values) && out
                    == Seq::new(rows.len(), |i: int| numbered(rows[turn[i]], name, i));
            later_first(rows, turn, ways, values);
            assert(out =~= seq![numbered(stamped(1), name, 0), numbered(stamped(2), name, 1)]);
            let early: Text = Seq::new(1, |i: int| 'e');
            assert(stamped(1).behind.contains(early));
            assert(!stamped(2).behind.contains(early)) by {
                assert(Seq::new(2, |i: int| 'e').len() != early.len());
            }
            assert(out[0] != numbered(stamped(2), name, 0));
        }
    }

    /// A row whose one column holds this value.
    spec fn holding(v: Value) -> Tuple {
        Tuple { row: seq![("a"@, v)], behind: Set::empty() }
    }

    /// A list of two, a list of none and a row without the column: two rows for the
    /// first, one with nothing in it for the second where it stays, none for the last.
    proof fn expand_of_lists(w: World, p: means::Plan, at: Scope)
        requires
            p matches means::Plan::Expand { input, columns, index, missing, empty, maps } && {
                &&& columns == seq![("a"@, "a"@)]
                &&& index is None
                &&& missing == means::Choice::Set(DropKeep::Drop)
                &&& empty == means::Choice::Set(DropKeep::Keep)
                &&& maps == means::Choice::Set(Maps::One)
                &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(
                    seq![
                        holding(Value::List(seq![Value::Int(1), Value::Int(2)])),
                        holding(Value::List(Seq::empty())),
                        Tuple { row: Seq::empty(), behind: Set::empty() },
                    ],
                )
            },
        ensures
            table(w, p, at) == Ok::<Table, Stop>(
                seq![holding(Value::Int(1)), holding(Value::Int(2)), holding(Value::Missing)],
            ),
            table(w, p, at) != Ok::<Table, Stop>(
                seq![holding(Value::Int(1)), holding(Value::Int(2))],
            ),
    {
        lemma_expand_tells(w, p, at);
        reveal(column);
        reveal_with_fuel(place, 2);
        reveal_with_fuel(below, 2);
        reveal_with_fuel(with, 2);
        lemma_texts("a"@, "a"@);
        reveal_strlit("a");
        let two = holding(Value::List(seq![Value::Int(1), Value::Int(2)]));
        let none = holding(Value::List(Seq::empty()));
        let bare = Tuple { row: Seq::<(Text, Value)>::empty(), behind: Set::<Text>::empty() };
        let a = opened(two, "a"@, "a"@, true);
        let b = opened(none, "a"@, "a"@, true);
        let c = opened(bare, "a"@, "a"@, true);
        assert(two.row.drop_last() =~= Seq::empty());
        assert(none.row.drop_last() =~= Seq::empty());
        assert(column(Value::Map(two.row), "a"@) == two.row[0].1);
        assert(column(Value::Map(none.row), "a"@) == none.row[0].1);
        assert(column(Value::Map(bare.row), "a"@) == Value::Missing);
        assert(a =~= seq![holding(Value::Int(1)), holding(Value::Int(2))]) by {
            assert(a[0].row =~= holding(Value::Int(1)).row);
            assert(a[1].row =~= holding(Value::Int(2)).row);
        }
        assert(b =~= seq![holding(Value::Missing)]) by {
            assert(b[0].row =~= holding(Value::Missing).row);
        }
        assert(c =~= Seq::empty());
        let all = Seq::<Table>::empty().push(a).push(b).push(c);
        Seq::<Table>::empty().lemma_flatten_push(a);
        Seq::<Table>::empty().push(a).lemma_flatten_push(b);
        Seq::<Table>::empty().push(a).push(b).lemma_flatten_push(c);
        assert(Seq::<Table>::empty().flatten() =~= Seq::<Tuple>::empty());
        let rows = seq![two, none, bare];
        assert(rows.map_values(|t: Tuple| opened(t, "a"@, "a"@, true)) =~= all);
        assert(all.flatten() =~= seq![
            holding(Value::Int(1)),
            holding(Value::Int(2)),
            holding(Value::Missing),
        ]);
    }

    /// Whether this is a count of the rows of a frame, with no term and no `where`.
    spec fn plain_count(a: means::Aggregate) -> bool {
        a.agg is Count && a.of is None && a.condition is None && !a.each && a.order is None
            && a.estimate is None
    }

    /// A count that is all that a `window` sets on a row.
    proof fn count_set(
        e: Env,
        rows: Table,
        aggs: Seq<means::Aggregate>,
        frame: means::Frame,
        part: Seq<int>,
        i: int,
        t: Tuple,
    )
        requires
            aggs.len() == 1 && plain_count(aggs[0]),
            is_over(
                e,
                rows,
                aggs,
                frame,
                |row: Record| Value::Missing,
                seq![None],
                seq![None],
                part,
                i,
                t,
            ),
        ensures
            t == numbered(
                rows[part[i]],
                aggs[0].name,
                frame_rows(e, frame, rows, |row: Record| Value::Missing, part, i).len() - 1,
            ),
    {
        reveal_with_fuel(over, 2);
        let span = |row: Record| Value::Missing;
        let many = frame_rows(e, frame, rows, span, part, i).len();
        let said = choose|said: Seq<Value>|
            #![trigger said.len()]
            said.len() == aggs.len() && (forall|k: int|
                0 <= k < aggs.len() ==> is_said_at(
                    e,
                    aggs[k],
                    rows,
                    part,
                    i,
                    frame_rows(e, frame, rows, span, part, i),
                    seq![None::<spec_fn(Record) -> Value>][k],
                    seq![None::<spec_fn(Record) -> bool>][k],
                    #[trigger] said[k],
                )) && t.row == over(
                rows[part[i]].row,
                Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
            );
        assert(is_said_at(
            e,
            aggs[0],
            rows,
            part,
            i,
            frame_rows(e, frame, rows, span, part, i),
            None,
            None,
            said[0],
        ));
        assert(said[0] == Value::Int(many as int));
        let set = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
        assert(set.drop_last() =~= Seq::empty());
    }

    /// A running count by time: one for the earlier row and two for the later.
    proof fn running_count(w: World, p: means::Plan, at: Scope)
        requires
            p matches means::Plan::Window { input, partition, order, frame, before, after, aggs }
                && {
                &&& partition.terms.len() == 0 && partition.missing is None
                &&& partition.list == means::Choice::Set(ListKey::Whole)
                &&& frame == means::Frame::Rows(None, Some(0int))
                &&& before is None && after is None
                &&& aggs.len() == 1 && plain_count(aggs[0])
                &&& order matches means::Choice::Set(of) && of.len() == 1 && of[0].dir
                    == means::Choice::Set(Dir::Asc) && of[0].missing == means::Choice::Set(
                    Place::Last,
                ) && forall|here: Scope| #[trigger] gives(w, of[0].by, here, first_value(here.row))
                &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(seq![stamped(2), stamped(1)])
            },
        ensures
            p matches means::Plan::Window { aggs, .. } && {
                &&& table(w, p, at) == Ok::<Table, Stop>(
                    seq![
                        numbered(stamped(1), aggs[0].name, 0),
                        numbered(stamped(2), aggs[0].name, 1),
                    ],
                )
                &&& table(w, p, at) != Ok::<Table, Stop>(
                    seq![
                        numbered(stamped(1), aggs[0].name, 1),
                        numbered(stamped(2), aggs[0].name, 0),
                    ],
                )
            },
    {
        hide(is_over);
        let values = |row: Record| seq![first_value(row)];
        let good = |row: Record| true;
        let span = |row: Record| Value::Missing;
        let read: Seq<Option<spec_fn(Record) -> Value>> = seq![None];
        let meets: Seq<Option<spec_fn(Record) -> bool>> = seq![None];
        if let means::Plan::Window { order, frame, aggs, .. } = p {
            assert(reads_over(w, aggs, at, read, meets, good));
            assert(frames_by(w, frame, at, span, good));
            lemma_window_whole(w, p, at, values, read, meets, span, good);
            let rows = seq![stamped(2), stamped(1)];
            let name = aggs[0].name;
            let out = table(w, p, at)->Ok_0;
            let ways = directions(w.env, order->Set_0);
            assert(ways[0] == (Dir::Asc, Place::Last));
            let turn = choose|turn: Seq<int>|
                #![trigger is_order(turn, rows.len())]
                {
                    &&& is_order(turn, rows.len())
                    &&& is_sorted(rows, turn, ways, values)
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
            later_first(rows, turn, ways, values);
            counted_in_turn(w.env, rows, aggs, frame, turn, out);
            counts_refused(name, out);
        }
    }

    /// Each row of a running count in the order of the times has its place as count.
    proof fn counted_in_turn(
        e: Env,
        rows: Table,
        aggs: Seq<means::Aggregate>,
        frame: means::Frame,
        turn: Seq<int>,
        out: Table,
    )
        requires
            rows == seq![stamped(2), stamped(1)],
            aggs.len() == 1 && plain_count(aggs[0]),
            frame == means::Frame::Rows(None, Some(0int)),
            turn.len() == 2 && turn[0] == 1 && turn[1] == 0,
            out.len() == 2,
            forall|i: int|
                0 <= i < rows.len() ==> is_over(
                    e,
                    rows,
                    aggs,
                    frame,
                    |row: Record| Value::Missing,
                    seq![None],
                    seq![None],
                    turn,
                    i,
                    #[trigger] out[i],
                ),
        ensures
            out == seq![
                numbered(stamped(1), aggs[0].name, 0),
                numbered(stamped(2), aggs[0].name, 1),
            ],
    {
        hide(is_over);
        let name = aggs[0].name;
        assert forall|i: int| 0 <= i < 2 implies #[trigger] out[i] == numbered(
            rows[turn[i]],
            name,
            i,
        ) by {
            count_set(e, rows, aggs, frame, turn, i, out[i]);
            assert(near(turn, None, Some(0int), i).len() == i + 1);
        }
        assert(out =~= seq![numbered(stamped(1), name, 0), numbered(stamped(2), name, 1)]);
    }

    /// The counts the other way round are other rows.
    proof fn counts_refused(name: Text, out: Table)
        requires
            out == seq![numbered(stamped(1), name, 0), numbered(stamped(2), name, 1)],
        ensures
            out != seq![numbered(stamped(1), name, 1), numbered(stamped(2), name, 0)],
    {
        lemma_counts_apart(stamped(1), name);
        assert(out[0] != numbered(stamped(1), name, 1));
    }

    /// The two rows are two, whatever is set on them.
    proof fn lemma_apart(name: Text)
        ensures
            !(stamped(1).behind =~= stamped(2).behind),
    {
        let early: Text = Seq::new(1, |i: int| 'e');
        assert(stamped(1).behind.contains(early));
        assert(!stamped(2).behind.contains(early)) by {
            assert(Seq::new(2, |i: int| 'e').len() != early.len());
        }
    }

    /// A row with one count is not that row with another.
    proof fn lemma_counts_apart(t: Tuple, name: Text)
        requires
            t == stamped(1),
        ensures
            numbered(t, name, 0).row != numbered(t, name, 1).row,
    {
        reveal_with_fuel(with, 2);
        let a = numbered(t, name, 0).row;
        let b = numbered(t, name, 1).row;
        assert(t.row.drop_last() =~= Seq::empty());
        match texts("t"@, name) {
            Order::Before => {
                assert(a[1].1 != b[1].1);
            },
            _ => {
                assert(a[0].1 != b[0].1);
            },
        }
    }

    /// A count by the time of each row: two parts of one row, each counted by itself.
    proof fn counts_by_part(w: World, p: means::Plan, at: Scope)
        requires
            p matches means::Plan::Window { input, partition, order, frame, before, after, aggs }
                && {
                &&& partition.terms.len() == 1 && partition.missing == Some(
                    means::Choice::Set(MissingKey::Same),
                )
                &&& partition.list == means::Choice::Set(ListKey::Whole)
                &&& forall|here: Scope| #[trigger]
                    gives(w, partition.terms[0], here, first_value(here.row))
                &&& frame == means::Frame::All
                &&& before is None && after is None
                &&& aggs.len() == 1 && plain_count(aggs[0])
                &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
                &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(seq![stamped(2), stamped(1)])
            },
        ensures
            p matches means::Plan::Window { aggs, .. } && {
                let (late, early) = (
                    numbered(stamped(2), aggs[0].name, 0),
                    numbered(stamped(1), aggs[0].name, 0),
                );
                &&& table(w, p, at) == Ok::<Table, Stop>(seq![late, early]) || table(w, p, at)
                    == Ok::<Table, Stop>(seq![early, late])
                &&& table(w, p, at) != Ok::<Table, Stop>(
                    seq![early, numbered(stamped(2), aggs[0].name, 1)],
                )
            },
    {
        let keys = |row: Record| seq![first_value(row)];
        let values = |row: Record| Seq::<Value>::empty();
        let good = |row: Record| true;
        let span = |row: Record| Value::Missing;
        let read: Seq<Option<spec_fn(Record) -> Value>> = seq![None];
        let meets: Seq<Option<spec_fn(Record) -> bool>> = seq![None];
        if let means::Plan::Window { order, frame, aggs, .. } = p {
            assert(reads_over(w, aggs, at, read, meets, good));
            assert(frames_by(w, frame, at, span, good));
            lemma_window_on(w, p, at, keys, values, read, meets, span, good);
            let rows = seq![stamped(2), stamped(1)];
            let name = aggs[0].name;
            let out = table(w, p, at)->Ok_0;
            let ways = directions(w.env, order->Set_0);
            let (parts, outs) = choose|parts: Seq<Seq<int>>, outs: Seq<Table>|
                #![trigger parts.len(), outs.len()]
                {
                    &&& is_parted(rows, keys, ways, values, parts)
                    &&& outs.len() == parts.len()
                    &&& forall|g: int|
                        0 <= g < parts.len() ==> (#[trigger] outs[g]).len() == parts[g].len()
                    &&& forall|g: int, i: int|
                        0 <= g < parts.len() && 0 <= i < parts[g].len() ==> is_over(
                            w.env,
                            rows,
                            aggs,
                            frame,
                            span,
                            read,
                            meets,
                            parts[g],
                            i,
                            #[trigger] outs[g][i],
                        )
                    &&& out == outs.flatten()
                };
            two_parts(rows, keys, ways, values, parts);
            assert forall|g: int| 0 <= g < 2 implies (#[trigger] outs[g]) =~= seq![
                numbered(rows[parts[g][0]], name, 0),
            ] by {
                assert(outs[g].len() == 1);
                count_set(w.env, rows, aggs, frame, parts[g], 0, outs[g][0]);
            }
            let (a, b) = (outs[0], outs[1]);
            assert(outs =~= Seq::<Table>::empty().push(a).push(b));
            Seq::<Table>::empty().lemma_flatten_push(a);
            Seq::<Table>::empty().push(a).lemma_flatten_push(b);
            assert(Seq::<Table>::empty().flatten() =~= Seq::<Tuple>::empty());
            assert(out =~= seq![a[0], b[0]]);
            lemma_apart(name);
            assert(out[1] != numbered(stamped(2), name, 1)) by {
                if parts[0][0] == 1 {
                    reveal_with_fuel(with, 2);
                    let x = numbered(stamped(2), name, 0).row;
                    let y = numbered(stamped(2), name, 1).row;
                    assert(stamped(2).row.drop_last() =~= Seq::empty());
                    match texts("t"@, name) {
                        Order::Before => assert(x[1].1 != y[1].1),
                        _ => assert(x[0].1 != y[0].1),
                    }
                }
            }
        }
    }

    /// Of the two rows, a part holds one, which its first row is.
    proof fn one_of_two(
        keys: spec_fn(Record) -> Seq<Value>,
        ways: Seq<(Dir, Place)>,
        values: spec_fn(Record) -> Seq<Value>,
        parts: Seq<Seq<int>>,
        f: int,
    )
        requires
            forall|row: Record| #[trigger] keys(row) == seq![first_value(row)],
            is_parted(seq![stamped(2), stamped(1)], keys, ways, values, parts),
            0 <= f < parts.len(),
        ensures
            parts[f].len() == 1,
            0 <= parts[f][0] < 2,
    {
        let rows = seq![stamped(2), stamped(1)];
        assert(parts[f].len() > 0 && parts[f].no_duplicates());
        let x = parts[f][0];
        assert(0 <= x < 2);
        if parts[f].len() > 1 {
            let y = parts[f][1];
            assert(0 <= y < 2);
            assert(y != x);
            assert(as_keys(keys(rows[parts[f][0]].row)) == as_keys(keys(rows[parts[f][1]].row)));
            two_keys(keys);
        }
    }

    /// The two rows have two keys.
    proof fn two_keys(keys: spec_fn(Record) -> Seq<Value>)
        requires
            forall|row: Record| #[trigger] keys(row) == seq![first_value(row)],
        ensures
            as_keys(keys(stamped(2).row)) != as_keys(keys(stamped(1).row)),
            as_keys(keys(stamped(1).row)) != as_keys(keys(stamped(2).row)),
    {
        assert(keys(stamped(2).row) == seq![Value::Time(2)]);
        assert(keys(stamped(1).row) == seq![Value::Time(1)]);
        assert(as_keys(seq![Value::Time(2)])[0] != as_keys(seq![Value::Time(1)])[0]);
    }

    /// Two parts whose first rows are one row are one part.
    proof fn same_first(
        keys: spec_fn(Record) -> Seq<Value>,
        ways: Seq<(Dir, Place)>,
        values: spec_fn(Record) -> Seq<Value>,
        parts: Seq<Seq<int>>,
        f: int,
        g: int,
    )
        requires
            is_parted(seq![stamped(2), stamped(1)], keys, ways, values, parts),
            0 <= f < parts.len(),
            0 <= g < parts.len(),
            parts[f].len() > 0 && parts[g].len() > 0,
            parts[f][0] == parts[g][0],
        ensures
            f == g,
    {
        let rows = seq![stamped(2), stamped(1)];
        assert(as_keys(keys(rows[parts[f][0]].row)) == as_keys(keys(rows[parts[g][0]].row)));
    }

    /// Two rows whose keys differ are two parts of one row.
    proof fn two_parts(
        rows: Table,
        keys: spec_fn(Record) -> Seq<Value>,
        ways: Seq<(Dir, Place)>,
        values: spec_fn(Record) -> Seq<Value>,
        parts: Seq<Seq<int>>,
    )
        requires
            rows == seq![stamped(2), stamped(1)],
            forall|row: Record| #[trigger] keys(row) == seq![first_value(row)],
            is_parted(rows, keys, ways, values, parts),
        ensures
            parts.len() == 2,
            parts[0].len() == 1 && parts[1].len() == 1,
            parts[0][0] != parts[1][0],
            0 <= parts[0][0] < 2 && 0 <= parts[1][0] < 2,
    {
        hide(is_parted);
        assert(in_a_part(parts, 0) && in_a_part(parts, 1)) by {
            reveal(is_parted);
            assert(rows.len() == 2);
        }
        let g = choose|g: int| 0 <= g < parts.len() && (#[trigger] parts[g]).contains(0);
        let h = choose|h: int| 0 <= h < parts.len() && (#[trigger] parts[h]).contains(1);
        one_of_two(keys, ways, values, parts, g);
        one_of_two(keys, ways, values, parts, h);
        assert(parts[g][0] == 0);
        assert(parts[h][0] == 1);
        assert(g != h);
        assert(parts.len() >= 2);
        one_of_two(keys, ways, values, parts, 0);
        one_of_two(keys, ways, values, parts, 1);
        if parts[0][0] == parts[1][0] {
            same_first(keys, ways, values, parts, 0, 1);
        }
        if parts.len() > 2 {
            one_of_two(keys, ways, values, parts, 2);
            if parts[2][0] == parts[0][0] {
                same_first(keys, ways, values, parts, 2, 0);
            } else {
                same_first(keys, ways, values, parts, 2, 1);
            }
        }
    }

    /// A span of a minute back holds the row's own time, and not one a minute before.
    proof fn span_of_a_minute(a: int)
        ensures
            in_span(
                Value::Time(a),
                Value::Time(a),
                Some(Value::Duration(-60)),
                Some(Value::Duration(0)),
                Edges::LeftOpen,
            ),
            !in_span(
                Value::Time(a),
                Value::Time(a - 60),
                Some(Value::Duration(-60)),
                Some(Value::Duration(0)),
                Edges::LeftOpen,
            ),
    {
        lemma_time_span(a, a, 60);
        lemma_time_span(a, a - 60, 60);
    }

}

} // verus!
