//! What one aggregate of a `group` node gives of some rows, as the values that it reads in the order
//! that the engine picks: what the proof of each aggregate of a query starts from.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::aggregated;
use opentide_semantics::env::{Env, Scope, Site, Table as Tuples, is_order};
use opentide_semantics::function::present;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value, one};
use vstd::prelude::*;

use super::flows::plain;
use super::group_told::{always_gives, gave};
use super::meaning::groups::in_this_turn;
use crate::told::groups::are_rows;
use crate::told::{gives, tells};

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
        plain(here) && good(here.row) ==> #[trigger] gives(w, x, here, value(here.row))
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

/// An aggregate without an order gives a value of any rows, and it is what the aggregate says of the
/// values of those that it reads.
#[verifier::external_body]  // TEMP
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
}

} // verus!
