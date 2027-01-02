//! What one aggregate of a `group` node gives of some rows, as the values that it reads in the order
//! that the engine picks: what the proof of each aggregate of a query starts from.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{aggregate, aggregated};
use opentide_semantics::env::{Env, Scope, Site, Table as Tuples, is_order};
use opentide_semantics::function::present;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value, one};
use vstd::prelude::*;

use super::flows::plain;
use super::group_told::{always_gives, gave, gave_at};
use super::meaning::groups::in_this_turn;
use crate::told::groups::{are_rows, counted, is_said, lemma_aggregate};
use crate::told::rows::within;
use crate::told::{gives as term_gives, tells};

verus! {

/// Whether an aggregate without an order reads `value` of each row, and the rows that `only` says,
/// where a row is one of which `good` holds.
pub open spec fn reads(
    w: World,
    m: means::Aggregate,
    value: spec_fn(Record) -> Value,
    only: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& !m.each
    &&& m.order is None
    &&& m.of is None ==> m.agg is Count
    &&& m.of matches Some(x) ==> forall|here: Scope|
        plain(here) && good(here.row) ==> #[trigger] term_gives(w, x, here, value(here.row))
    &&& match m.condition {
        Some(c) => forall|here: Scope|
            plain(here) && good(here.row) ==> #[trigger] tells(w, c, here, only(here.row)),
        None => forall|row: Record| good(row) ==> #[trigger] only(row),
    }
}

/// The rows of a group that an aggregate reads.
pub open spec fn rows_read(rows: Tuples, members: Seq<int>, only: spec_fn(Record) -> bool) -> Seq<
    int,
> {
    members.filter(|i: int| only(rows[i].row))
}

/// The values of some rows, in the order of the rows.
pub open spec fn values_read(
    rows: Tuples,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
) -> Seq<Value> {
    Seq::new(members.len(), |j: int| one(value(rows[members[j]].row)))
}

/// What an aggregate says of some values read in one order of their rows.
pub open spec fn said_in(
    e: Env,
    m: means::Aggregate,
    read: Seq<Value>,
    turn: Seq<int>,
    v: Value,
) -> bool {
    is_order(turn, read.len()) && v == if m.of is None {
        Value::Int(read.len() as int)
    } else {
        aggregated(e, m, in_this_turn(read, turn), present(in_this_turn(read, turn)))
    }
}

/// Whether `v` is what an aggregate says of some values in some order, or an estimate of that where it
/// is one.
pub open spec fn says_of(e: Env, m: means::Aggregate, read: Seq<Value>, v: Value) -> bool {
    exists|turn: Seq<int>, exact: Value| #[trigger]
        said_in(e, m, read, turn, exact) && (v == exact || (m.estimate is Some && exists|site: Site|
         #[trigger]
            (e.estimates)(site, exact) == v))
}

/// A filter of which every number passes leaves them all.
proof fn lemma_all_stay(of: Seq<int>, f: spec_fn(int) -> bool)
    requires
        forall|k: int| 0 <= k < of.len() ==> f(#[trigger] of[k]),
    ensures
        of.filter(f) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies f(#[trigger] rest[k]) by {
            assert(rest[k] == of[k]);
        }
        lemma_all_stay(rest, f);
        assert(f(of[of.len() - 1]));
        assert(rest.push(of.last()) =~= of);
    }
}

/// An aggregate without an order gives a value of any rows, and it is what the aggregate says of the
/// values of those that it reads.
pub proof fn lemma_gave(
    w: World,
    m: means::Aggregate,
    rows: Tuples,
    value: spec_fn(Record) -> Value,
    only: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
)
    requires
        reads(w, m, value, only, good),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        always_gives(w, m, rows),
        forall|members: Seq<int>, v: Value|
            are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) ==> says_of(
                w.env,
                m,
                values_read(rows, rows_read(rows, members, only), value),
                v,
            ),
{
    let read = if m.of is Some {
        Some(value)
    } else {
        None::<spec_fn(Record) -> Value>
    };
    let says = if m.condition is Some {
        Some(only)
    } else {
        None::<spec_fn(Record) -> bool>
    };
    assert forall|members: Seq<int>, turn: Site, at: Scope|
        are_rows(members, rows.len()) && plain(at) implies ({
        let got = #[trigger] aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, m),
            rows,
            members,
            turn,
            at,
        );
        got matches Ok(v) && says_of(
            w.env,
            m,
            values_read(rows, rows_read(rows, members, only), value),
            v,
        )
    }) by {
        if m.of is Some {
            let x = m.of->Some_0;
            assert forall|there: Scope|
                #![trigger within(there, at)]
                within(there, at) && good(there.row) implies term_gives(
                w,
                x,
                there,
                value(there.row),
            ) by {
                assert(plain(there));
            }
        }
        if m.condition is Some {
            let c = m.condition->Some_0;
            assert forall|there: Scope|
                #![trigger within(there, at)]
                within(there, at) && good(there.row) implies tells(
                w,
                c,
                there,
                only(there.row),
            ) by {
                assert(plain(there));
            }
        }
        lemma_aggregate(w, m, rows, members, turn, at, read, says, good);
        let kept = rows_read(rows, members, only);
        assert(counted(rows, members, says) == kept) by {
            if says is None {
                assert forall|k: int| 0 <= k < members.len() implies only(
                    rows[#[trigger] members[k]].row,
                ) by {
                    assert(good(rows[members[k]].row));
                }
                lemma_all_stay(members, |i: int| only(rows[i].row));
            } else {
                assert(counted(rows, members, says) =~= kept);
            }
        }
        let v = aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, m),
            rows,
            members,
            turn,
            at,
        )->Ok_0;
        let values = values_read(rows, kept, value);
        let exact = choose|exact: Value| #[trigger]
            is_said(w.env, m, rows, kept, read, exact) && (v == exact || (m.estimate is Some
                && exists|site: Site| #[trigger] (w.env.estimates)(site, exact) == v));
        let order = if m.of is None {
            Seq::new(values.len(), |i: int| i)
        } else {
            choose|order: Seq<int>| #[trigger]
                is_order(order, kept.len()) && {
                    let every = order.map_values(|i: int| one(value(rows[kept[i]].row)));
                    exact == aggregated(w.env, m, every, present(every))
                }
        };
        assert(is_order(order, values.len()));
        if m.of is Some {
            assert(order.map_values(|i: int| one(value(rows[kept[i]].row))) =~= in_this_turn(
                values,
                order,
            ));
        }
        assert(said_in(w.env, m, values, order, exact));
    }
    assert forall|members: Seq<int>, v: Value|
        are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) implies says_of(
        w.env,
        m,
        values_read(rows, rows_read(rows, members, only), value),
        v,
    ) by {
        let (turn, at) = choose|turn: Site, at: Scope| #[trigger]
            gave_at(w, m, rows, members, turn, at, v);
        assert(aggregate(w.env, opentide_semantics::meaning::agg(w, m), rows, members, turn, at)
            == Ok::<Value, opentide_semantics::env::Stop>(v));
    }
}

} // verus!
