//! What the rows of a plan are, node by node: the shared part of each language's proof for what it
//! does with rows rather than with one event. A `map` sets columns, a `union` puts tables after one
//! another, and a `window` over a span of time gives each row aggregates of the rows of its group
//! that are near it.
//!
//! Terms are said by what they read of a row (`reads_row`), so a caller speaks of rows alone and
//! never of the place in a module where a term is read.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::aggregated;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table, Tuple, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{against, as_keys, distance, first_in, last_in, lacks};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, missing_key, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Edges, MissingKey};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::gives;

verus! {

/// What a term reads of a row, whichever row that is and wherever the term stands.
pub open spec fn reads_row(w: World, x: means::Term, says: spec_fn(Record) -> Value) -> bool {
    forall|at: Scope| #[trigger] gives(w, x, at, says(at.row))
}

/// What some terms read of a row.
pub open spec fn reads_rows(
    w: World,
    xs: Seq<means::Term>,
    says: Seq<spec_fn(Record) -> Value>,
) -> bool {
    &&& xs.len() == says.len()
    &&& forall|i: int| 0 <= i < xs.len() ==> reads_row(w, #[trigger] xs[i], says[i])
}

/// The values of some such readings.
pub open spec fn values_of(says: Seq<spec_fn(Record) -> Value>, row: Record) -> Seq<Value> {
    says.map_values(|one: spec_fn(Record) -> Value| one(row))
}

/// A row with columns that such readings give.
pub open spec fn row_with(
    names: Seq<Text>,
    says: Seq<spec_fn(Record) -> Value>,
    row: Record,
) -> Record {
    over(row, Seq::new(names.len(), |k: int| (names[k], values_of(says, row)[k])))
}

/// A `map` that keeps every column sets those that its terms give, in each row.
pub proof fn lemma_map_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    says: Seq<spec_fn(Record) -> Value>,
)
    requires
        p matches means::Plan::Map { set, keep, drop, .. } && keep is None && drop.names.len() == 0
            && drop.like.len() == 0 && reads_rows(
            w,
            set.map_values(|s: (Text, means::Term)| s.1),
            says,
        ),
    ensures
        p matches means::Plan::Map { input, set, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) == Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple|
                        Tuple {
                            row: row_with(set.map_values(|s: (Text, means::Term)| s.0), says, t.row),
                            ..t
                        },
                ),
            ),
        },
{
    admit();
}

/// The places where the inputs of a union are read.
pub open spec fn input_at(at: Scope, i: nat) -> Scope {
    at.part(i)
}

/// A `union` without a tag gives the rows of each input, one input after the other.
pub proof fn lemma_union_rows(w: World, p: means::Plan, at: Scope, of: Seq<Table>)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == of.len()
            && forall|i: int|
            0 <= i < inputs.len() ==> #[trigger] table(w, inputs[i], input_at(at, i as nat)) == Ok::<
                Table,
                Stop,
            >(of[i]),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(of.flatten()),
{
    admit();
}

/// Whether a row has a key at all, under a way to treat a missing part.
pub open spec fn has_key(missing: MissingKey, values: Seq<Value>) -> bool {
    missing is Same || !lacks(values)
}

/// Whether a value lies from `low` to `high` away from another one.
pub open spec fn is_near(here: Value, there: Value, low: Value, high: Value, edges: Edges) -> bool {
    match distance(here, there) {
        None => false,
        Some(away) => {
            &&& match against(away, low) {
                Order::Before => false,
                Order::Tied => first_in(edges),
                Order::After => true,
            }
            &&& match against(away, high) {
                Order::Before => true,
                Order::Tied => last_in(edges),
                Order::After => false,
            }
        },
    }
}

/// What a `window` is of: its key, and its frame where it has one.
pub ghost struct Windowed {
    /// What the key's terms read.
    pub by: Seq<spec_fn(Record) -> Value>,
    /// What a missing part of a key does.
    pub missing: MissingKey,
    /// What the frame's term reads, its two ends, and whether they belong to it.
    pub frame: Option<(spec_fn(Record) -> Value, Value, Value, Edges)>,
}

/// Whether a row is in the frame of another: in its group, and near it.
pub open spec fn frames(of: Windowed, rows: Table, i: int, j: int) -> bool {
    let (a, b) = (rows[i].row, rows[j].row);
    &&& 0 <= j < rows.len()
    &&& has_key(of.missing, values_of(of.by, b))
    &&& as_keys(values_of(of.by, a)) == as_keys(values_of(of.by, b))
    &&& match of.frame {
        None => true,
        Some((time, low, high, edges)) => is_near(time(a), time(b), low, high, edges),
    }
}

/// Whether some rows are those of a row's frame, each once: in the order that the product reads
/// them, whichever that is.
pub open spec fn frame_of(of: Windowed, rows: Table, i: int, order: Seq<int>) -> bool {
    &&& order.no_duplicates()
    &&& forall|j: int| #[trigger] order.contains(j) <==> frames(of, rows, i, j)
}

/// Whether a plan is a `window` of these, over what its aggregates read of a row.
pub open spec fn is_window(
    w: World,
    p: means::Plan,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
) -> bool {
    p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
        &&& reads_rows(w, partition.terms, of.by)
        &&& missing_key(w, partition.missing) == of.missing
        &&& !(of.missing is Alone)
        &&& taken(w.env, partition.list) is Whole
        &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
        &&& before is None
        &&& after is None
        &&& aggs.len() == reads.len()
        &&& forall|a: int|
            #![trigger aggs[a]]
            0 <= a < aggs.len() ==> {
                &&& aggs[a].of matches Some(x) && reads_row(w, x, reads[a])
                &&& aggs[a].agg is Distinct || aggs[a].agg is Sum || aggs[a].agg is Avg
                    || aggs[a].agg is Min || aggs[a].agg is Max || aggs[a].agg is Percentile
                &&& aggs[a].condition is None
                &&& !aggs[a].each
                &&& aggs[a].order is None
                &&& aggs[a].estimate is None
            }
        &&& match (frame, of.frame) {
            (means::Frame::All, None) => true,
            (
                means::Frame::Span { from: Some(from), to: Some(to), of, edges, rows: None },
                Some((time, low, high, ends)),
            ) => reads_row(w, of, time) && from == low && to == high && taken(w.env, edges) == ends,
            _ => false,
        }
    }
}

/// What an aggregate gives of the rows of a frame, read in an order.
pub open spec fn aggregate_of(
    w: World,
    a: means::Aggregate,
    says: spec_fn(Record) -> Value,
    rows: Table,
    order: Seq<int>,
) -> Value {
    let every = order.map_values(|j: int| opentide_semantics::value::one(says(rows[j].row)));
    aggregated(w.env, a, every, present(every))
}

/// A row of a window's output: the input's, with a column for each aggregate.
pub open spec fn windowed_row(
    w: World,
    aggs: Seq<means::Aggregate>,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Table,
    i: int,
    order: Seq<int>,
) -> Tuple {
    Tuple {
        row: over(
            rows[i].row,
            Seq::new(
                aggs.len(),
                |a: int| (aggs[a].name, aggregate_of(w, aggs[a], reads[a], rows, order)),
            ),
        ),
        ..rows[i]
    }
}

/// Whether some rows are the output of a window: every input row that has a key, each once, in an
/// order that the product picks, with the aggregates of its frame.
pub open spec fn windows(
    w: World,
    aggs: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Table,
    out: Table,
    which: Seq<int>,
) -> bool {
    &&& which.len() == out.len()
    &&& which.no_duplicates()
    &&& forall|i: int| #[trigger]
        which.contains(i) <==> 0 <= i < rows.len() && has_key(
            of.missing,
            values_of(of.by, rows[i].row),
        )
    &&& forall|k: int|
        0 <= k < out.len() ==> exists|order: Seq<int>| #[trigger]
            frame_of(of, rows, which[k], order) && #[trigger] out[k] == windowed_row(
                w,
                aggs,
                reads,
                rows,
                which[k],
                order,
            )
}

/// The rows of a window. It stops only where its input does.
pub proof fn lemma_window_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
)
    requires
        is_window(w, p, of, reads),
    ensures
        p matches means::Plan::Window { input, aggs, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|which: Seq<int>| #[trigger]
                windows(w, aggs, of, reads, rows, out, which),
        },
{
    admit();
}

} // verus!
