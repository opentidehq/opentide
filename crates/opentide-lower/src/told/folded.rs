//! What a `group` without keys gives: one row of what each aggregate says of all the
//! rows, or none; and what an aggregate says that reads each row once.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{AggregateOf, aggregate, aggregated, items_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, behind, each, each_row, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::group_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self, KeyedBy, grouped_by, in_picked_order, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::keyed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnEmpty;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::groups::{group_step, key_columns, lemma_group_steps, lemma_items, lemma_picked_rows};
#[cfg(verus_keep_ghost)]
use super::lookup::lemma_one_group;
#[cfg(verus_keep_ghost)]
use super::rows::within;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// The numbers of so many rows.
pub open spec fn every(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// Where a `group` reads its aggregates, when it stands at `at` and has one group.
pub open spec fn group_at(at: Scope) -> Scope {
    at.part(9).part(3)
}

/// The order in which the aggregates of the one group read the rows.
pub open spec fn read_order(e: Env, rows: Table, at: Scope) -> Seq<int> {
    in_picked_order(e, rows, every(rows.len()), group_at(at))
}

/// Every number below `n` once.
pub proof fn lemma_read_order(e: Env, rows: Table, at: Scope)
    ensures
        ({
            let turn = read_order(e, rows, at);
            &&& turn.len() == rows.len()
            &&& turn.no_duplicates()
            &&& forall|i: int| 0 <= i < turn.len() ==> 0 <= #[trigger] turn[i] < rows.len()
        }),
{
    let all = every(rows.len());
    assert(all.no_duplicates());
    lemma_picked_rows(e, rows, all, group_at(at));
    let turn = read_order(e, rows, at);
    assert forall|i: int| 0 <= i < turn.len() implies 0 <= #[trigger] turn[i] < rows.len() by {
        assert(all.contains(turn[i]));
    }
}

/// The row of the one group: what each aggregate says, under its name.
pub open spec fn row_said(aggs: Seq<means::Aggregate>, said: Seq<Value>) -> Record {
    over(Seq::empty(), Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])))
}

/// The aggregates of a node, one by one.
proof fn lemma_each_aggregate(w: World, of: Seq<means::Aggregate>)
    ensures
        opentide_semantics::meaning::aggs(w, of).len() == of.len(),
        forall|k: int|
            0 <= k < of.len() ==> #[trigger] opentide_semantics::meaning::aggs(w, of)[k]
                == opentide_semantics::meaning::agg(w, of[k]),
{
    reveal(opentide_semantics::meaning::aggs);
    reveal(opentide_semantics::meaning::agg);
}

/// What the node makes of its one group: the row of what the aggregates say.
proof fn lemma_one_step(
    w: World,
    aggs: Seq<means::Aggregate>,
    made: Seq<AggregateOf>,
    by: KeyedBy,
    names: Seq<Text>,
    at: Scope,
    rows: Table,
    groups: Seq<keys::Group>,
    said: Seq<Value>,
)
    requires
        names.len() == 0,
        by.terms.len() == 0,
        groups.len() == 1,
        groups[0].values.len() == 0,
        groups[0].rows == every(rows.len()),
        said.len() == aggs.len(),
        made.len() == aggs.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> #[trigger] made[k] == opentide_semantics::meaning::agg(
                w,
                aggs[k],
            ),
        forall|k: int|
            0 <= k < aggs.len() ==> #[trigger] aggregate(
                w.env,
                opentide_semantics::meaning::agg(w, aggs[k]),
                rows,
                every(rows.len()),
                group_at(at),
            ) == Ok::<Value, Stop>(said[k]),
    ensures
        group_step(w.env, rows, names, by, made, at.part(9), groups)(0) == Ok::<Table, Stop>(
            seq![
                Tuple { row: row_said(aggs, said), behind: behind(those(rows, every(rows.len()))) },
            ],
        ),
{
    hide(opentide_semantics::aggregate::aggregate);
    let here = at.part(9).part(3);
    let g = groups[0];
    let f = |i: int| aggregate(w.env, made[i], rows, g.rows, here);
    assert forall|k: int| 0 <= k < aggs.len() implies #[trigger] f(k) == Ok::<Value, Stop>(
        said[k],
    ) by {
        assert(made[k] == opentide_semantics::meaning::agg(w, aggs[k]));
    }
    lemma_each(made.len(), f);
    let values = each(made.len(), f)->Ok_0;
    assert(values =~= said) by {
        assert forall|k: int| 0 <= k < aggs.len() implies #[trigger] values[k] == said[k] by {
            assert(f(k) == Ok::<Value, Stop>(values[k]));
        }
    }
    assert forall|k: int| 0 <= k < aggs.len() implies (#[trigger] made[k]).agg.name
        == aggs[k].name by {
        reveal(opentide_semantics::meaning::agg);
    }
    let more = nodes::aggregates(w.env, made, rows, g.rows, here);
    assert(more matches Ok(found) && found =~= Seq::new(
        aggs.len(),
        |k: int| (aggs[k].name, said[k]),
    ));
    assert(over(Seq::empty(), Seq::<(Text, Value)>::empty()) =~= Seq::empty());
    assert(key_columns(names, g.values) =~= Seq::<(Text, Value)>::empty());
}

/// A `group` without keys over these rows: the one row of what its aggregates say,
/// but no row where there are no rows and none is asked for.
pub proof fn lemma_one_row(w: World, p: means::Plan, at: Scope, rows: Table, said: Seq<Value>)
    requires
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, .. } && {
            &&& names.len() == 0
            &&& keys.terms.len() == 0
            &&& max_groups is None
            &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(rows)
            &&& said.len() == aggs.len()
            &&& forall|k: int|
                0 <= k < aggs.len() ==> #[trigger] aggregate(
                    w.env,
                    opentide_semantics::meaning::agg(w, aggs[k]),
                    rows,
                    every(rows.len()),
                    group_at(at),
                ) == Ok::<Value, Stop>(said[k])
        },
    ensures
        p matches means::Plan::Group { aggs, on_empty, .. } && table(w, p, at) == Ok::<Table, Stop>(
            if rows.len() == 0 && !(on_empty matches Some(c) && taken(w.env, c) is Row) {
                Seq::empty()
            } else {
                seq![
                    Tuple {
                        row: row_said(aggs, said),
                        behind: behind(those(rows, every(rows.len()))),
                    },
                ]
            },
        ),
{
    hide(opentide_semantics::aggregate::aggregate);
    hide(group_step);
    group_is(w, p, at);
    if let means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } = p {
        let top = at.part(9);
        let by = keyed(w, keys);
        assert(by.terms.len() == 0) by {
            reveal(opentide_semantics::meaning::keyed);
            reveal(opentide_semantics::meaning::reads);
        }
        let made = opentide_semantics::meaning::aggs(w, aggs);
        lemma_each_aggregate(w, aggs);
        lemma_one_group(by, rows, top.part(0), rows.len());
        let found = grouped_by(by, rows, top.part(0), rows.len())->Ok_0;
        let empty = seq![keys::Group { values: Seq::empty(), rows: Seq::empty() }];
        let groups = if found.groups.len() == 0 && taken_if(w.env, on_empty) == Some(OnEmpty::Row) {
            empty
        } else {
            found.groups
        };
        lemma_group_steps(
            w.env,
            rows,
            names,
            by,
            made,
            taken_if(w.env, past),
            taken_if(w.env, on_empty),
            top,
            found,
            groups,
        );
        let step = group_step(w.env, rows, names, by, made, top, groups);
        if groups.len() == 0 {
            assert(rows.len() == 0);
            assert(each_row(0nat, step) == Ok::<Table, Stop>(Seq::empty())) by {
                reveal_with_fuel(each_row, 1);
            }
        } else {
            assert(groups.len() == 1);
            assert(groups[0].rows =~= every(rows.len()));
            let row = Tuple {
                row: row_said(aggs, said),
                behind: behind(those(rows, every(rows.len()))),
            };
            lemma_one_step(w, aggs, made, by, names, at, rows, groups, said);
            super::lemma_each_one(1, step, seq![row]);
            assert(seq![row].take(1) =~= seq![row]);
        }
    }
}

/// What an aggregate says that reads each row once, as it is: with nothing to read,
/// of how many rows there are; else of what it reads of each, in the order it reads.
pub open spec fn said_of(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    turn: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
) -> Value {
    match value {
        None => Value::Int(turn.len() as int),
        Some(value) => {
            let read = turn.map_values(|i: int| one(value(rows[i].row)));
            aggregated(e, a, read, present(read))
        },
    }
}

/// An aggregate with no condition and no order, before what an estimate of it may
/// be, says [`said_of`] the rows in the order the node reads them.
pub proof fn lemma_exact_of_all(
    w: World,
    a: means::Aggregate,
    rows: Table,
    at: Scope,
    value: Option<spec_fn(Record) -> Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        !a.each,
        a.order is None,
        a.condition is None,
        a.of is None <==> value is None,
        a.of is None ==> a.agg is Count,
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        a.of matches Some(x) ==> forall|there: Scope|
            #![trigger within(there, group_at(at))]
            within(there, group_at(at)) && good(there.row) ==> gives(
                w,
                x,
                there,
                (value->Some_0)(there.row),
            ),
    ensures
        ({
            let turn = read_order(w.env, rows, at);
            opentide_semantics::aggregate::exact(
                w.env,
                opentide_semantics::meaning::agg(w, a),
                rows,
                every(rows.len()),
                group_at(at),
            ) matches Ok((v, many)) && v == said_of(w.env, a, rows, turn, value)
        }),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    let made = opentide_semantics::meaning::agg(w, a);
    let here = group_at(at);
    let all = every(rows.len());
    assert(made.agg == a && made.order is None && made.condition is None);
    assert(made.of is None <==> a.of is None);
    lemma_read_order(w.env, rows, at);
    let turn = read_order(w.env, rows, at);
    if a.of is Some {
        let read = value->Some_0;
        lemma_items(w, a, rows, turn, here, read, good);
    }
}

} // verus!
