//! What the nodes that put tables one after the other, open a list into rows, or
//! set columns over a part of the rows give of their input's rows.
//!
//! What is proved: a `union` with no tag gives the rows of its inputs, one input
//! after the other. A `window` with no keys whose one aggregate is `row_number`
//! gives the rows of its input in the order of its keys, each with its place from
//! 1. An `expand` of one column gives a row for each element of each row's list.
//! Each stops only where an input does.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::AggregateOf;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{expand_is, union_is, window_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::placed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Reads, as_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{says, tables};
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Record, column, key_lists, key_maps, keys, listed, one, over, texts, turned, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, DropKeep, Maps, Place};
use vstd::prelude::*;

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
                0 <= i < inputs.len() ==> (#[trigger] input_table(w, inputs, at, i)) is Ok) ==> table(
                w,
                p,
                at,
            ) == Ok::<Table, Stop>(input_tables(w, inputs, at).flatten())
            &&& forall|i: int|
                0 <= i < inputs.len() && (#[trigger] input_table(w, inputs, at, i)) is Err && (forall|
                    j: int,
                |
                    0 <= j < i ==> (#[trigger] input_table(w, inputs, at, j)) is Ok) ==> table(w, p, at)
                    == Err::<Table, Stop>(input_table(w, inputs, at, i)->Err_0)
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
        assert forall|i: int| 0 <= i < n implies #[trigger] f(i) == input_table(w, inputs, at, i) by {}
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
            0 <= i < n && (#[trigger] input_table(w, inputs, at, i)) is Err && (forall|j: int|
                0 <= j < i ==> (#[trigger] input_table(w, inputs, at, j)) is Ok) implies table(w, p, at)
            == Err::<Table, Stop>(input_table(w, inputs, at, i)->Err_0) by {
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
        p matches means::Plan::Union { inputs, .. } && table(w, p, at) == match (
            table(w, inputs[0], at.part(0)),
            table(w, inputs[1], at.part(1)),
        ) {
            (Err(stop), _) => Err(stop),
            (_, Err(stop)) => Err(stop),
            (Ok(first), Ok(second)) => Ok::<Table, Stop>(first + second),
        },
{
    lemma_union_tells(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        let (a, b) = (input_table(w, inputs, at, 0), input_table(w, inputs, at, 1));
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
        } else if a is Err {
            assert(input_table(w, inputs, at, 0) is Err);
        } else {
            assert(input_table(w, inputs, at, 1) is Err);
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
        p matches means::Plan::Expand { input, columns, empty, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple|
                        opened(t, columns[0].0, columns[0].1, taken(w.env, empty) is Keep),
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
                ) && out == Seq::new(
                    rows.len(),
                    |i: int| numbered(rows[turn[i]], aggs[0].name, i),
                ),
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
    lemma_window_node(e, rows, by, ways, framing, made, at, groups, turns, outs);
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
    let f = |a: int| nodes::windowed(e, made[a], framing, ways, rows, part, i, here);
    assert(f(0) == Ok::<Value, Stop>(Value::Int(i + 1)));
    let said = each(1, f)->Ok_0;
    assert(said =~= seq![Value::Int(i + 1)]);
    let set = Seq::new(made.len(), |a: int| (made[a].agg.name, said[a]));
    assert(set.drop_last() =~= Seq::empty());
}

// ---- A `window` as a whole
/// What a `window` with no part that starts again makes of the row at place `i`.
spec fn made_row(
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

/// The table of the node, where its groups stand in these orders and each row of
/// them is made into these.
proof fn lemma_window_node(
    e: Env,
    rows: Table,
    by: KeyedBy,
    ways: Seq<By>,
    framing: nodes::FrameOf,
    made: Seq<AggregateOf>,
    at: Scope,
    groups: Seq<Group>,
    turns: Seq<Seq<Placed>>,
    outs: Seq<Table>,
)
    requires
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(
            Groups { groups, alone: Seq::empty() },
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
            outs.flatten(),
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
    assert(Seq::<int>::empty().map_values(
        |i: int|
            Tuple {
                row: over(
                    rows[i].row,
                    made.map_values(|a: AggregateOf| (a.agg.name, Value::Missing)),
                ),
                ..rows[i]
            },
    ) =~= Seq::<Tuple>::empty());
    assert(Seq::<Tuple>::empty() + outs.flatten() =~= outs.flatten());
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
proof fn lemma_sorted_members(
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
        ordered(w.env, opentide_semantics::meaning::by(w, of), rows, members, here) matches Ok(
            out,
        ) && {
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
    let ways = directions(w.env, of);
    assert(is_sorted(rows, turn, ways, values)) by {
        reveal(opentide_semantics::meaning::by);
        assert forall|i: int, j: int| 0 <= i < j < turn.len() implies !(stands(
            ways,
            as_keys(values(rows[#[trigger] turn[i]].row)),
            as_keys(values(rows[#[trigger] turn[j]].row)),
            ways.len(),
        ) is After) by {
            assert(chosen.contains(turn[i]) && chosen.contains(turn[j]));
            assert(!(cmp(out[i], out[j]) is After));
            lemma_places_stand(order, ways, out[i].place, out[j].place, ways.len());
        }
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
proof fn lemma_read(terms: Seq<Reads>, here: Scope, of: Seq<Value>)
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
    assert forall|y: int| order.to_set().contains(y) implies all.contains(y) by {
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

} // verus!

/// Each lemma on a table of a few rows: an answer it allows and one it refuses.
#[cfg(verus_keep_ghost)]
mod sane {
    use super::super::rows::{directions, is_sorted, stands};
    use super::*;
    use opentide_semantics::env::is_order;
    use opentide_semantics::keys::as_keys;
    use opentide_semantics::records::lemma_texts;
    use opentide_semantics::value::{Key, Record, below, column, place, with};
    use opentide_semantics::words::{Dir, DropKeep, Maps, Place};

    verus! {

/// A row that only its number tells from another.
spec fn row(n: int) -> Tuple {
    Tuple { row: seq![("n"@, Value::Int(n))], behind: Set::empty() }
}

/// Two rows and then one are the three in that order, and in no other.
proof fn union_of_two(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2 && table(
            w,
            inputs[0],
            at.part(0),
        ) == Ok::<Table, Stop>(seq![row(1), row(2)]) && table(w, inputs[1], at.part(1)) == Ok::<
            Table,
            Stop,
        >(seq![row(3)]),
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
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2 && table(
            w,
            inputs[0],
            at.part(0),
        ) == Err::<Table, Stop>(Stop::Run),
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
                == means::Choice::Set(Dir::Asc) && of[0].missing == means::Choice::Set(Place::Last)
                && forall|here: Scope| #[trigger] gives(w, of[0].by, here, first_value(here.row))
            &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(seq![stamped(2), stamped(1)])
        },
    ensures
        p matches means::Plan::Window { aggs, .. } && {
            &&& table(w, p, at) == Ok::<Table, Stop>(
                seq![numbered(stamped(1), aggs[0].name, 0), numbered(stamped(2), aggs[0].name, 1)],
            )
            &&& table(w, p, at) != Ok::<Table, Stop>(
                seq![numbered(stamped(2), aggs[0].name, 0), numbered(stamped(1), aggs[0].name, 1)],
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
            is_order(turn, rows.len()) && is_sorted(rows, turn, ways, values) && out == Seq::new(
                rows.len(),
                |i: int| numbered(rows[turn[i]], name, i),
            );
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

    } // verus!
}
