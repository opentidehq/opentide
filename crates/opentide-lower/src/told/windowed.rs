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
use opentide_semantics::aggregate::{AggregateOf, Item, aggregate, aggregated};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Fate, Scope, Stop, Table, Tuple, each, each_row, is_order, picked, taken,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{map_is, union_is, window_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{placed, present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, KeyedBy, Placed, Reads, RowKey, Says, Sets, against, as_keys, as_ordered, choices,
    different_keys, distance, first_in, grouped_by, in_picked_order, joined_by, keys_of, lacks,
    last_in, ordered, place_of, places, product, read_all, row_keys, times_in, with_row,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, agg, aggs, frame, keyed, missing_key, ordering, reads, says, sets, table, tables, term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{FrameOf, framed, holds_on, map, parts, union, window, windowed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Edges, ListKey, MissingKey};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{alike, gives, lemma_each};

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

/// What a term reads of a row, at one place.
pub proof fn lemma_reads_row(w: World, x: means::Term, says: spec_fn(Record) -> Value, at: Scope)
    requires
        reads_row(w, x, says),
    ensures
        term(w, x, at) == Ok::<Value, Stop>(says(at.row)),
{
    reveal(gives);
    assert(gives(w, x, at, says(at.row)));
    assert(alike(at, at));
}

/// Terms read together give the values of their readings.
pub proof fn lemma_read_all(
    w: World,
    xs: Seq<means::Term>,
    says: Seq<spec_fn(Record) -> Value>,
    at: Scope,
)
    requires
        reads_rows(w, xs, says),
    ensures
        read_all(reads(w, xs), at) == Ok::<Seq<Value>, Stop>(values_of(says, at.row)),
{
    reveal(reads);
    let terms = reads(w, xs);
    let f = |i: int| (terms[i])(at.part(i as nat));
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        says[i](at.row),
    ) by {
        lemma_reads_row(w, xs[i], says[i], at.part(i as nat));
    }
    broadcast use each_same;

    lemma_each(terms.len(), f);
    if let Ok(of) = each(terms.len(), f) {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] == values_of(
            says,
            at.row,
        )[i] by {
            assert(f(i) == Ok::<Value, Stop>(of[i]));
        }
        assert(of =~= values_of(says, at.row));
    }
}

/// What `each_row` gives where each number has its rows.
pub open spec fn gathered<T>(n: nat, of: spec_fn(int) -> Seq<T>) -> Seq<T>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        gathered((n - 1) as nat, of) + of(n - 1)
    }
}

/// `each_row` of what never stops is its rows, one after the other.
pub proof fn lemma_each_row_gathered<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    of: spec_fn(int) -> Seq<T>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Ok::<Seq<T>, Stop>(of(i)),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(gathered(n, of)),
    decreases n,
{
    if n > 0 {
        lemma_each_row_gathered((n - 1) as nat, f, of);
        assert(f(n - 1) == Ok::<Seq<T>, Stop>(of(n - 1)));
    }
}

/// The same where each number has one row.
pub proof fn lemma_each_row_ones<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    one_of: spec_fn(int) -> T,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Ok::<Seq<T>, Stop>(seq![one_of(i)]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(Seq::new(n, one_of)),
    decreases n,
{
    if n > 0 {
        lemma_each_row_ones((n - 1) as nat, f, one_of);
        assert(f(n - 1) == Ok::<Seq<T>, Stop>(seq![one_of(n - 1)]));
        assert(Seq::new((n - 1) as nat, one_of) + seq![one_of(n - 1)] =~= Seq::new(n, one_of));
    } else {
        assert(Seq::new(n, one_of) =~= Seq::empty());
    }
}

/// `each_row` of one number is what that gives.
broadcast proof fn lemma_each_row_single<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>)
    requires
        n == 1,
        f(0) is Ok,
    ensures
        #[trigger] each_row(n, f) == f(0),
{
    reveal_with_fuel(each_row, 2);
    if let Ok(more) = f(0) {
        assert(Seq::<T>::empty() + more =~= more);
    }
}

/// What a `map` that keeps every column makes of one row.
spec fn map_row(t: Tuple, sets: Sets, says: Seq<spec_fn(Record) -> Value>) -> Tuple {
    Tuple { row: row_with(sets.map_values(|s: (Text, Reads)| s.0), says, t.row), ..t }
}

/// A filter that everything passes changes nothing.
broadcast proof fn lemma_filter_all<T>(of: Seq<T>, p: spec_fn(T) -> bool)
    requires
        forall|x: T| #[trigger] p(x),
    ensures
        #[trigger] of.filter(p) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_filter_all(of.drop_last(), p);
        assert(p(of.last()));
        assert(of.drop_last().push(of.last()) =~= of);
    }
}

/// A `map` that drops and keeps by nothing leaves a row's columns as they are.
proof fn lemma_all_stay(row: Record, drop: means::Naming)
    requires
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        opentide_semantics::nodes::staying(row, None, drop) == row,
{
    broadcast use lemma_filter_all;

}

/// The node `map` over columns that such readings give.
proof fn lemma_map_node(
    w: World,
    rows: Table,
    set: Seq<(Text, means::Term)>,
    drop: means::Naming,
    says: Seq<spec_fn(Record) -> Value>,
    at: Scope,
)
    requires
        drop.names.len() == 0,
        drop.like.len() == 0,
        reads_rows(w, set.map_values(|s: (Text, means::Term)| s.1), says),
    ensures
        map(rows, sets(w, set), None, drop, at) == Ok::<Table, Stop>(
            rows.map_values(
                |t: Tuple|
                    Tuple {
                        row: row_with(set.map_values(|s: (Text, means::Term)| s.0), says, t.row),
                        ..t
                    },
            ),
        ),
{
    reveal(map);
    reveal(sets);
    let of = sets(w, set);
    let terms = of.map_values(|s: (Text, Reads)| s.1);
    let names = set.map_values(|s: (Text, means::Term)| s.0);
    let xs = set.map_values(|s: (Text, means::Term)| s.1);
    assert forall|x: Scope| #[trigger]
        read_all(terms, x) == Ok::<Seq<Value>, Stop>(values_of(says, x.row)) by {
        reveal(reads);
        lemma_read_all(w, xs, says, x);
        assert forall|i: int| 0 <= i < terms.len() implies #[trigger] terms[i] == reads(
            w,
            xs,
        )[i] by {
            assert(terms[i] =~= reads(w, xs)[i]);
        }
        assert(terms =~= reads(w, xs));
    }
    let made = |i: int| Tuple { row: row_with(names, says, rows[i].row), ..rows[i] };
    let f = |i: int|
        {
            let t = rows[i];
            match read_all(terms, at.on(i as nat, t.row)) {
                Err(stop) => Err(stop),
                Ok(values) => Ok(
                    seq![
                        Tuple {
                            row: over(
                                opentide_semantics::nodes::staying(t.row, None, drop),
                                Seq::new(of.len(), |k: int| (of[k].0, values[k])),
                            ),
                            ..t
                        },
                    ],
                ),
            }
        };
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
        seq![made(i)],
    ) by {
        let t = rows[i];
        lemma_all_stay(t.row, drop);
        let values = values_of(says, t.row);
        assert(Seq::new(of.len(), |k: int| (of[k].0, values[k])) =~= Seq::new(
            names.len(),
            |k: int| (names[k], values[k]),
        ));
    }
    lemma_each_row_ones(rows.len(), f, made);
    broadcast use each_row_same;

    assert(Seq::new(rows.len(), made) =~= rows.map_values(
        |t: Tuple| Tuple { row: row_with(names, says, t.row), ..t },
    ));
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
                            row: row_with(
                                set.map_values(|s: (Text, means::Term)| s.0),
                                says,
                                t.row,
                            ),
                            ..t
                        },
                ),
            ),
        },
{
    map_is(w, p, at);
    if let means::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            lemma_map_node(w, rows, set, drop, says, at.part(9));
        }
    }
}

/// The places where the inputs of a union are read.
pub open spec fn input_at(at: Scope, i: nat) -> Scope {
    at.part(i)
}

/// A union that puts no tag on its rows is its tables, one after the other.
proof fn lemma_untagged(tables: Seq<Table>)
    ensures
        union(tables, None) == tables.flatten(),
{
    reveal(union);
    let tag = None::<Text>;
    let same = Seq::new(
        tables.len(),
        |i: int|
            tables[i].map_values(
                |t: Tuple|
                    match tag {
                        Some(name) => Tuple {
                            row: opentide_semantics::value::with(t.row, name, Value::Int(i)),
                            ..t
                        },
                        None => t,
                    },
            ),
    );
    assert forall|i: int| 0 <= i < tables.len() implies #[trigger] same[i] == tables[i] by {
        assert(same[i] =~= tables[i]);
    }
    assert(same =~= tables);
}

/// A `union` without a tag gives the rows of each input, one input after the other.
pub proof fn lemma_union_rows(w: World, p: means::Plan, at: Scope, of: Seq<Table>)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == of.len()
            && forall|i: int|
            0 <= i < inputs.len() ==> #[trigger] table(w, inputs[i], input_at(at, i as nat))
                == Ok::<Table, Stop>(of[i]),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(of.flatten()),
{
    union_is(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        reveal(tables);
        let f = |i: int|
            if 0 <= i < inputs.len() {
                table(w, inputs[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            };
        assert forall|i: int| 0 <= i < inputs.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
            of[i],
        ) by {
            assert(table(w, inputs[i], input_at(at, i as nat)) == Ok::<Table, Stop>(of[i]));
        }
        lemma_each(inputs.len(), f);
        broadcast use each_same;

        if let Ok(found) = each(inputs.len(), f) {
            assert forall|i: int| 0 <= i < found.len() implies #[trigger] found[i] == of[i] by {
                assert(f(i) == Ok::<Table, Stop>(found[i]));
            }
            assert(found =~= of);
        }
        lemma_untagged(of);
    }
}

/// The values as a key reads them: a list of one value is that value.
pub open spec fn ones(values: Seq<Value>) -> Seq<Value> {
    values.map_values(|v: Value| one(v))
}

/// Whether a row has a key at all, under a way to treat a missing part. A part
/// that is a list of `missing` alone is missing as well.
pub open spec fn has_key(missing: MissingKey, values: Seq<Value>) -> bool {
    missing is Same || !lacks(ones(values))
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

/// Whether a row of the output is that of the input's row `i`: with the
/// aggregates of its frame, read in an order that the product picks.
pub open spec fn made_of(
    w: World,
    aggs: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Table,
    i: int,
    t: Tuple,
) -> bool {
    exists|order: Seq<int>| #[trigger]
        frame_of(of, rows, i, order) && t == windowed_row(w, aggs, reads, rows, i, order)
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
        #![trigger which[k]]
        #![trigger out[k]]
        0 <= k < out.len() ==> made_of(w, aggs, of, reads, rows, which[k], out[k])
}

/// Sequences gathered from ones that hold nothing twice and nothing in common.
pub proof fn lemma_gathered_once<T>(n: nat, of: spec_fn(int) -> Seq<T>)
    requires
        forall|g: int| 0 <= g < n ==> (#[trigger] of(g)).no_duplicates(),
        forall|g: int, h: int, x: T|
            0 <= g < n && 0 <= h < n && #[trigger] of(g).contains(x) && #[trigger] of(h).contains(x)
                ==> g == h,
    ensures
        gathered(n, of).no_duplicates(),
        forall|x: T| #[trigger]
            gathered(n, of).contains(x) <==> exists|g: int|
                0 <= g < n && #[trigger] of(g).contains(x),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gathered_once(m, of);
        let (before, last) = (gathered(m, of), of(n - 1));
        assert(gathered(n, of) == before + last);
        assert forall|i: int, j: int| 0 <= i < before.len() && 0 <= j < last.len() implies before[i]
            != last[j] by {
            let x = before[i];
            assert(before.contains(x));
            let g = choose|g: int| 0 <= g < m && #[trigger] of(g).contains(x);
            if x == last[j] {
                assert(last.contains(x));
                assert(of(g).contains(x) && of(n - 1).contains(x));
            }
        }
        assert(last.no_duplicates());
        vstd::seq_lib::lemma_no_dup_in_concat(before, last);
        assert forall|x: T| #[trigger]
            gathered(n, of).contains(x) <==> exists|g: int|
                0 <= g < n && #[trigger] of(g).contains(x) by {
            lemma_concat_contains(before, last, x);
            if before.contains(x) {
                let g = choose|g: int| 0 <= g < m && #[trigger] of(g).contains(x);
                assert(0 <= g < n && of(g).contains(x));
            }
            if last.contains(x) {
                assert(of(n - 1).contains(x));
            }
            if exists|g: int| 0 <= g < n && #[trigger] of(g).contains(x) {
                let g = choose|g: int| 0 <= g < n && #[trigger] of(g).contains(x);
                if g < m {
                    assert(of(g).contains(x));
                }
            }
        }
    }
}

/// What two sequences hold, one after the other.
proof fn lemma_concat_contains<T>(a: Seq<T>, b: Seq<T>, x: T)
    ensures
        (a + b).contains(x) <==> a.contains(x) || b.contains(x),
{
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert((a + b)[i] == x);
    }
    if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert((a + b)[a.len() + i] == x);
    }
    if (a + b).contains(x) {
        let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == x;
        if i < a.len() {
            assert(a[i] == x);
        } else {
            assert(b[i - a.len()] == x);
        }
    }
}

/// Two gatherings side by side, where each pair of parts is paired.
pub proof fn lemma_gathered_pairs<S, T>(
    n: nat,
    left: spec_fn(int) -> Seq<S>,
    right: spec_fn(int) -> Seq<T>,
    pair: spec_fn(S, T) -> bool,
)
    requires
        forall|g: int| 0 <= g < n ==> (#[trigger] left(g)).len() == right(g).len(),
        forall|g: int, k: int|
            0 <= g < n && 0 <= k < left(g).len() ==> pair(
                #[trigger] left(g)[k],
                #[trigger] right(g)[k],
            ),
    ensures
        gathered(n, left).len() == gathered(n, right).len(),
        forall|k: int|
            0 <= k < gathered(n, left).len() ==> pair(
                #[trigger] gathered(n, left)[k],
                gathered(n, right)[k],
            ),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gathered_pairs(m, left, right, pair);
        let (a, b) = (gathered(m, left), gathered(m, right));
        assert(left(n - 1).len() == right(n - 1).len());
        assert forall|k: int| 0 <= k < gathered(n, left).len() implies pair(
            #[trigger] gathered(n, left)[k],
            gathered(n, right)[k],
        ) by {
            if k >= a.len() {
                let j = k - a.len();
                assert(pair(left(n - 1)[j], right(n - 1)[j]));
            }
        }
    }
}

/// A key reads a list of one value as that value.
pub proof fn lemma_key_one(v: Value)
    ensures
        key(one(v)) == key(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_key_one(items[0]);
        }
    }
}

/// The same of all the values of a key.
pub proof fn lemma_keys_ones(values: Seq<Value>)
    ensures
        as_keys(ones(values)) == as_keys(values),
{
    assert forall|i: int| 0 <= i < values.len() implies key(one(#[trigger] values[i])) == key(
        values[i],
    ) by {
        lemma_key_one(values[i]);
    }
    assert(as_keys(ones(values)) =~= as_keys(values));
}

/// Columns of one choice each have one way to take them.
proof fn lemma_product_single(columns: Seq<Seq<Value>>, row: Seq<Value>)
    requires
        columns.len() == row.len(),
        forall|i: int| 0 <= i < row.len() ==> #[trigger] columns[i] == seq![row[i]],
    ensures
        product(columns) == seq![row],
    decreases columns.len(),
{
    if columns.len() == 0 {
        assert(row =~= Seq::empty());
    } else {
        let before = row.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] columns.drop_last()[i]
            == seq![before[i]] by {
            assert(columns[i] == seq![row[i]]);
        }
        lemma_product_single(columns.drop_last(), before);
        let last = columns.last();
        assert(last == seq![row.last()]) by {
            assert(columns[row.len() - 1] == seq![row[row.len() - 1]]);
        }
        let each_way = product(columns.drop_last()).map_values(
            |front: Seq<Value>| last.map_values(|v: Value| front.push(v)),
        );
        assert(before.push(row.last()) =~= row);
        assert(last.map_values(|v: Value| before.push(v)) =~= seq![row]);
        assert(each_way =~= seq![seq![row]]);
        reveal_with_fuel(Seq::flatten, 2);
        assert(seq![seq![row]].drop_first() =~= Seq::empty());
        assert(each_way.flatten() =~= seq![row]);
    }
}

/// The keys of a row whose key is read whole: one, or none.
pub open spec fn whole_keys(missing: MissingKey, values: Seq<Value>) -> Seq<RowKey> {
    if has_key(missing, values) {
        seq![Some(ones(values))]
    } else {
        Seq::empty()
    }
}

/// Read whole, the values of a row are taken one way.
proof fn lemma_whole_ways(list: ListKey, values: Seq<Value>)
    requires
        list is Whole,
    ensures
        product(values.map_values(|v: Value| choices(v, list))) == seq![ones(values)],
{
    let columns = values.map_values(|v: Value| choices(v, list));
    let row = ones(values);
    assert forall|i: int| 0 <= i < row.len() implies #[trigger] columns[i] == seq![row[i]] by {
        assert(choices(values[i], list) == seq![one(values[i])]);
    }
    lemma_product_single(columns, row);
}

/// One key is all the different ones.
proof fn lemma_one_key(row: Seq<Value>)
    ensures
        different_keys(seq![row]) == seq![row],
{
    reveal_with_fuel(different_keys, 2);
    assert(seq![row].drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(different_keys(seq![row]) =~= seq![row]);
}

/// Of one key, a `drop` leaves it where no value is missing.
proof fn lemma_one_present(row: Seq<Value>, stays: spec_fn(Seq<Value>) -> bool)
    ensures
        seq![row].filter(stays) == if stays(row) {
            seq![row]
        } else {
            Seq::empty()
        },
{
    reveal_with_fuel(Seq::filter, 2);
    if stays(row) {
        assert(seq![row].filter(stays) =~= seq![row]);
    } else {
        assert(seq![row].filter(stays) =~= Seq::<Seq<Value>>::empty());
    }
}

/// With `list_key` of `whole` a row has one key or none.
pub proof fn lemma_whole_keys(by: KeyedBy, values: Seq<Value>)
    requires
        by.list is Whole,
        !(by.missing is Alone),
    ensures
        keys_of(by, values) == whole_keys(by.missing, values),
{
    let row = ones(values);
    lemma_whole_ways(by.list, values);
    lemma_one_key(row);
    if by.missing is Same {
        assert(seq![row].map_values(|k: Seq<Value>| Some(k)) =~= seq![Some(row)]);
    } else {
        let present = |k: Seq<Value>| !lacks(k);
        lemma_one_present(row, present);
        assert(seq![row].filter(present).map_values(|k: Seq<Value>| Some(k)) =~= whole_keys(
            by.missing,
            values,
        ));
    }
}

/// Whether a row belongs to the group of a key.
pub open spec fn in_group(
    missing: MissingKey,
    values: spec_fn(int) -> Seq<Value>,
    keys: Seq<Key>,
    j: int,
) -> bool {
    has_key(missing, values(j)) && as_keys(values(j)) == keys
}

/// Whether some groups are those of the first `n` rows: each holds the rows of
/// its key, each once, no two have one key, and every row with a key has its
/// group. `values` are those of each row's key terms.
pub open spec fn grouped_right(
    groups: Seq<Group>,
    missing: MissingKey,
    values: spec_fn(int) -> Seq<Value>,
    n: int,
) -> bool {
    &&& forall|g: int| 0 <= g < groups.len() ==> (#[trigger] groups[g]).rows.no_duplicates()
    &&& forall|g: int, j: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g].rows.contains(j) <==> 0 <= j < n
            && in_group(missing, values, as_keys(groups[g].values), j))
    &&& forall|g: int, h: int|
        0 <= g < groups.len() && 0 <= h < groups.len() && as_keys((#[trigger] groups[g]).values)
            == as_keys((#[trigger] groups[h]).values) ==> g == h
    &&& forall|j: int|
        0 <= j < n && #[trigger] has_key(missing, values(j)) ==> exists|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(values(j))
}

/// A row of a key that no group has starts a group, in front.
proof fn lemma_joined_new(groups: Seq<Group>, values: Seq<Value>, row: int)
    requires
        forall|g: int|
            0 <= g < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(values),
    ensures
        joined_by(groups, values, row) == seq![Group { values, rows: seq![row] }] + groups,
    decreases groups.len(),
{
    let new = Group { values, rows: seq![row] };
    if groups.len() == 0 {
        assert(seq![new] + groups =~= seq![new]);
    } else {
        assert(as_keys(groups[groups.len() - 1].values) != as_keys(values));
        let before = groups.drop_last();
        assert forall|g: int| 0 <= g < before.len() implies as_keys((#[trigger] before[g]).values)
            != as_keys(values) by {
            assert(before[g] == groups[g]);
        }
        lemma_joined_new(before, values, row);
        assert((seq![new] + before).push(groups.last()) =~= seq![new] + groups);
    }
}

/// A row of the key of a group joins it.
proof fn lemma_joined_old(groups: Seq<Group>, values: Seq<Value>, row: int, at: int)
    requires
        0 <= at < groups.len(),
        as_keys(groups[at].values) == as_keys(values),
        forall|g: int|
            0 <= g < groups.len() && g != at ==> as_keys((#[trigger] groups[g]).values) != as_keys(
                values,
            ),
    ensures
        joined_by(groups, values, row) == groups.update(
            at,
            Group { rows: groups[at].rows.push(row), ..groups[at] },
        ),
    decreases groups.len(),
{
    let more = Group { rows: groups[at].rows.push(row), ..groups[at] };
    if at == groups.len() - 1 {
        assert(groups.drop_last().push(more) =~= groups.update(at, more));
    } else {
        assert(as_keys(groups[groups.len() - 1].values) != as_keys(values));
        let before = groups.drop_last();
        assert(before[at] == groups[at]);
        assert forall|g: int| 0 <= g < before.len() && g != at implies as_keys(
            (#[trigger] before[g]).values,
        ) != as_keys(values) by {
            assert(before[g] == groups[g]);
        }
        lemma_joined_old(before, values, row, at);
        assert(before.update(at, more).push(groups.last()) =~= groups.update(at, more));
    }
}

/// One more row that has no key leaves the groups as they are.
proof fn lemma_group_without(
    groups: Seq<Group>,
    missing: MissingKey,
    values: spec_fn(int) -> Seq<Value>,
    n: int,
)
    requires
        0 <= n,
        grouped_right(groups, missing, values, n),
        !has_key(missing, values(n)),
    ensures
        grouped_right(groups, missing, values, n + 1),
{
}

/// One more row that has a key joins the group of its key.
proof fn lemma_group_with(
    groups: Seq<Group>,
    missing: MissingKey,
    values: spec_fn(int) -> Seq<Value>,
    n: int,
)
    requires
        0 <= n,
        grouped_right(groups, missing, values, n),
        has_key(missing, values(n)),
    ensures
        grouped_right(joined_by(groups, ones(values(n)), n), missing, values, n + 1),
{
    let new = ones(values(n));
    let keys = as_keys(values(n));
    lemma_keys_ones(values(n));
    let after = joined_by(groups, new, n);
    if exists|g: int| 0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == keys {
        let at = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == keys;
        lemma_joined_old(groups, new, n, at);
        let more = Group { rows: groups[at].rows.push(n), ..groups[at] };
        assert(!groups[at].rows.contains(n));
        assert forall|g: int| 0 <= g < after.len() implies (
        #[trigger] after[g]).rows.no_duplicates() by {
            assert(groups[g].rows.no_duplicates());
            if g == at {
                lemma_push_once(groups[at].rows, n);
            }
        }
        assert forall|g: int, j: int| 0 <= g < after.len() implies (
        #[trigger] after[g].rows.contains(j) <==> 0 <= j < n + 1 && in_group(
            missing,
            values,
            as_keys(after[g].values),
            j,
        )) by {
            assert(groups[g].rows.contains(j) <==> 0 <= j < n && in_group(
                missing,
                values,
                as_keys(groups[g].values),
                j,
            ));
            if g == at {
                lemma_push_once(groups[at].rows, n);
                assert(more.rows.contains(j) <==> groups[at].rows.contains(j) || j == n);
            } else {
                assert(after[g] == groups[g]);
                assert(as_keys(groups[g].values) != keys);
            }
        }
        assert forall|g: int, h: int|
            0 <= g < after.len() && 0 <= h < after.len() && as_keys((#[trigger] after[g]).values)
                == as_keys((#[trigger] after[h]).values) implies g == h by {
            assert(after[g].values == groups[g].values);
            assert(after[h].values == groups[h].values);
        }
        assert forall|j: int|
            0 <= j < n + 1 && #[trigger] has_key(missing, values(j)) implies exists|g: int|
            0 <= g < after.len() && as_keys((#[trigger] after[g]).values) == as_keys(values(j)) by {
            let g = if j == n {
                at
            } else {
                choose|g: int|
                    0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                        values(j),
                    )
            };
            assert(after[g].values == groups[g].values);
        }
    } else {
        assert forall|g: int| 0 <= g < groups.len() implies as_keys((#[trigger] groups[g]).values)
            != as_keys(new) by {}
        lemma_joined_new(groups, new, n);
        let first = Group { values: new, rows: seq![n] };
        assert(after == seq![first] + groups);
        assert forall|g: int| 0 < g < after.len() implies #[trigger] after[g] == groups[g - 1] by {}
        assert(after[0] == first);
        assert forall|g: int| 0 <= g < after.len() implies (
        #[trigger] after[g]).rows.no_duplicates() by {
            if g > 0 {
                assert(groups[g - 1].rows.no_duplicates());
            }
        }
        assert forall|g: int, j: int| 0 <= g < after.len() implies (
        #[trigger] after[g].rows.contains(j) <==> 0 <= j < n + 1 && in_group(
            missing,
            values,
            as_keys(after[g].values),
            j,
        )) by {
            if g > 0 {
                assert(groups[g - 1].rows.contains(j) <==> 0 <= j < n && in_group(
                    missing,
                    values,
                    as_keys(groups[g - 1].values),
                    j,
                ));
                assert(as_keys(groups[g - 1].values) != keys);
            } else {
                assert(seq![n][0] == n);
                assert(first.rows.contains(j) <==> j == n);
                if 0 <= j < n && in_group(missing, values, keys, j) {
                    assert(has_key(missing, values(j)));
                }
            }
        }
        assert forall|g: int, h: int|
            0 <= g < after.len() && 0 <= h < after.len() && as_keys((#[trigger] after[g]).values)
                == as_keys((#[trigger] after[h]).values) implies g == h by {
            if g > 0 && h > 0 {
                assert(as_keys(groups[g - 1].values) == as_keys(groups[h - 1].values));
            } else if g > 0 {
                assert(as_keys(groups[g - 1].values) != keys);
            } else if h > 0 {
                assert(as_keys(groups[h - 1].values) != keys);
            }
        }
        assert forall|j: int|
            0 <= j < n + 1 && #[trigger] has_key(missing, values(j)) implies exists|g: int|
            0 <= g < after.len() && as_keys((#[trigger] after[g]).values) == as_keys(values(j)) by {
            if j == n {
                assert(as_keys(after[0].values) == keys);
            } else {
                let g = choose|g: int|
                    0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                        values(j),
                    );
                assert(after[g + 1] == groups[g]);
            }
        }
    }
}

/// What a sequence holds with one more that it did not.
proof fn lemma_push_once(of: Seq<int>, x: int)
    requires
        of.no_duplicates(),
        !of.contains(x),
    ensures
        of.push(x).no_duplicates(),
        forall|j: int| #[trigger] of.push(x).contains(j) <==> of.contains(j) || j == x,
{
    assert(of.push(x) =~= of + seq![x]);
    assert(seq![x][0] == x);
    assert forall|i: int, k: int| 0 <= i < of.len() && 0 <= k < 1 implies of[i] != seq![x][k] by {
        assert(of.contains(of[i]));
    }
    vstd::seq_lib::lemma_no_dup_in_concat(of, seq![x]);
    assert forall|j: int| #[trigger] of.push(x).contains(j) <==> of.contains(j) || j == x by {
        lemma_concat_contains(of, seq![x], j);
        assert(seq![x].contains(j) <==> j == x);
    }
}

/// With keys read whole, `grouped_by` puts each row that has a key in the one
/// group of its key, and leaves none alone.
pub proof fn lemma_grouped_rows(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    values: spec_fn(int) -> Seq<Value>,
    n: nat,
)
    requires
        by.list is Whole,
        !(by.missing is Alone),
        n <= rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> read_all(by.terms, at.on(i as nat, rows[i].row)) == Ok::<
                Seq<Value>,
                Stop,
            >(#[trigger] values(i)),
    ensures
        grouped_by(by, rows, at, n) matches Ok(found) && found.alone.len() == 0 && grouped_right(
            found.groups,
            by.missing,
            values,
            n as int,
        ),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_grouped_rows(by, rows, at, values, i);
        let here = at.on(i, rows[i as int].row);
        assert(read_all(by.terms, here) == Ok::<Seq<Value>, Stop>(values(i as int)));
        lemma_whole_keys(by, values(i as int));
        let keys = whole_keys(by.missing, values(i as int));
        assert(row_keys(by, here) == Ok::<Seq<RowKey>, Stop>(keys));
        if let Ok(before) = grouped_by(by, rows, at, i) {
            if has_key(by.missing, values(i as int)) {
                reveal_with_fuel(with_row, 2);
                assert(keys.drop_last() =~= Seq::<RowKey>::empty());
                lemma_group_with(before.groups, by.missing, values, i as int);
            } else {
                lemma_group_without(before.groups, by.missing, values, i as int);
            }
        }
    }
}

/// Some rows with nothing to order them by.
pub open spec fn unplaced(rows: Seq<int>) -> Seq<Placed> {
    rows.map_values(|r: int| Placed { row: r, place: Seq::empty() })
}

/// Sorting what is all tied leaves it as it is.
broadcast proof fn lemma_sorted_tied<T>(items: Seq<T>, by: spec_fn(T, T) -> Order)
    requires
        forall|a: T, b: T| !(#[trigger] by(a, b) is After),
    ensures
        #[trigger] sorted(items, by) == items,
    decreases items.len(),
{
    if items.len() > 0 {
        lemma_sorted_tied(items.drop_last(), by);
        let before = items.drop_last();
        if before.len() > 0 {
            assert(!(by(before.last(), items.last()) is After));
        }
        assert(placed(before, items.last(), by) == before.push(items.last()));
        assert(before.push(items.last()) =~= items);
    }
}

/// With no order, a node reads rows in the order that the product picks.
pub proof fn lemma_no_order(
    e: opentide_semantics::env::Env,
    table: Table,
    rows: Seq<int>,
    at: Scope,
)
    ensures
        ordered(e, Seq::<By>::empty(), table, rows, at) == Ok::<Seq<Placed>, Stop>(
            unplaced(in_picked_order(e, table, rows, at)),
        ),
{
    let order = Seq::<By>::empty();
    let picked = in_picked_order(e, table, rows, at);
    assert forall|x: Scope| #[trigger] place_of(order, x) == Ok::<Seq<Key>, Stop>(Seq::empty()) by {
        let terms = order.map_values(|b: By| b.term);
        assert(read_all(terms, x) == Ok::<Seq<Value>, Stop>(Seq::empty()));
        assert(as_keys(Seq::<Value>::empty()) =~= Seq::<Key>::empty());
    }
    let made = |k: int| Placed { row: picked[k], place: Seq::empty() };
    let f = |k: int|
        match place_of(order, at.on(picked[k] as nat, table[picked[k]].row)) {
            Ok(place) => Ok(seq![Placed { row: picked[k], place }]),
            Err(stop) => Err(stop),
        };
    assert forall|k: int| 0 <= k < picked.len() implies #[trigger] f(k) == Ok::<Seq<Placed>, Stop>(
        seq![made(k)],
    ) by {}
    lemma_each_row_ones(picked.len(), f, made);
    assert(Seq::new(picked.len(), made) =~= unplaced(picked));
    broadcast use {each_row_same, lemma_sorted_tied};

}

/// How often a row stands among rows that hold nothing twice.
proof fn lemma_times_once(rows: Seq<int>, row: int)
    requires
        rows.no_duplicates(),
    ensures
        times_in(rows, row) == if rows.contains(row) {
            1nat
        } else {
            0nat
        },
    decreases rows.len(),
{
    if rows.len() > 0 {
        let (before, last) = (rows.drop_last(), rows.last());
        lemma_times_once(before, row);
        assert(rows =~= before.push(last));
        assert(!before.contains(last)) by {
            if before.contains(last) {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == last;
                assert(rows[i] == rows[rows.len() - 1]);
            }
        }
        lemma_push_once(before, last);
        assert(rows.contains(row) <==> before.contains(row) || row == last);
    }
}

/// Rows without repeats in an order without repeats are those of both.
proof fn lemma_as_ordered(order: Seq<int>, rows: Seq<int>)
    requires
        order.no_duplicates(),
        rows.no_duplicates(),
    ensures
        as_ordered(order, rows).no_duplicates(),
        forall|j: int| #[trigger]
            as_ordered(order, rows).contains(j) <==> order.contains(j) && rows.contains(j),
    decreases order.len(),
{
    if order.len() > 0 {
        let (before, last) = (order.drop_last(), order.last());
        assert(order =~= before.push(last));
        assert(!before.contains(last)) by {
            if before.contains(last) {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == last;
                assert(order[i] == order[order.len() - 1]);
            }
        }
        lemma_push_once(before, last);
        lemma_as_ordered(before, rows);
        lemma_times_once(rows, last);
        let done = as_ordered(before, rows);
        let again = Seq::new(times_in(rows, last), |k: int| last);
        assert(as_ordered(order, rows) == done + again);
        if rows.contains(last) {
            assert(again =~= seq![last]);
            lemma_push_once(done, last);
            assert(done + again =~= done.push(last));
        } else {
            assert(done + again =~= done);
        }
        assert forall|j: int| #[trigger]
            as_ordered(order, rows).contains(j) <==> order.contains(j) && rows.contains(j) by {
            assert(order.contains(j) <==> before.contains(j) || j == last);
        }
    }
}

/// An order of `n` rows holds each of their numbers once.
proof fn lemma_is_order(s: Seq<int>, n: nat)
    requires
        is_order(s, n),
    ensures
        s.no_duplicates(),
        forall|j: int| #[trigger] s.contains(j) <==> 0 <= j < n,
{
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i]
        != s[j] by {
        if i < j {
            assert(s[i] != s[j]);
        } else {
            assert(s[j] != s[i]);
        }
    }
    s.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(s.to_set().subset_of(all)) by {
        assert forall|x: int| #[trigger] s.to_set().contains(x) implies all.contains(x) by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(0 <= s[i] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(s.to_set(), all);
    assert forall|j: int| #[trigger] s.contains(j) <==> 0 <= j < n by {
        assert(s.contains(j) <==> s.to_set().contains(j));
        assert(all.contains(j) <==> 0 <= j < n);
    }
}

/// The order that the product picks of some rows of a table holds each once.
pub proof fn lemma_in_picked_order(
    e: opentide_semantics::env::Env,
    table: Table,
    rows: Seq<int>,
    at: Scope,
)
    requires
        rows.no_duplicates(),
        forall|j: int| #[trigger] rows.contains(j) ==> 0 <= j < table.len(),
    ensures
        in_picked_order(e, table, rows, at).no_duplicates(),
        forall|j: int| #[trigger]
            in_picked_order(e, table, rows, at).contains(j) <==> rows.contains(j),
{
    let n = table.len();
    let order = picked(e, at.site, n);
    assert(is_order(order, n));
    lemma_is_order(order, n);
    lemma_as_ordered(order, rows);
    assert forall|j: int| #[trigger]
        in_picked_order(e, table, rows, at).contains(j) <==> rows.contains(j) by {
        assert(as_ordered(order, rows).contains(j) <==> order.contains(j) && rows.contains(j));
        assert(order.contains(j) <==> 0 <= j < n);
    }
}

/// With no `before` and no `after` a partition is one part.
pub proof fn lemma_one_part(table: Table, rows: Seq<Placed>, at: Scope)
    ensures
        parts(table, rows, None, None, at) == Ok::<Seq<Seq<Placed>>, Stop>(seq![rows]),
    decreases rows.len(),
{
    if rows.len() == 0 {
        assert(rows =~= Seq::empty());
    } else {
        let (before, last) = (rows.drop_last(), rows.last());
        lemma_one_part(table, before, at);
        assert(holds_on(None, table, last.row, at.part(0)) == Ok::<bool, Stop>(false));
        assert(holds_on(None, table, last.row, at.part(1)) == Ok::<bool, Stop>(false));
        assert(before.push(last) =~= rows);
        assert(seq![before].drop_last().push(seq![before].last().push(last)) =~= seq![rows]);
    }
}

/// Whether the frame's term puts a row near another, where there is a frame.
pub open spec fn in_frame(of: Windowed, rows: Table, i: int, j: int) -> bool {
    match of.frame {
        None => true,
        Some((time, low, high, edges)) => is_near(
            time(rows[i].row),
            time(rows[j].row),
            low,
            high,
            edges,
        ),
    }
}

/// Whether a frame, by what it reads, is that of a window.
pub open spec fn frame_reads(f: FrameOf, of: Windowed) -> bool {
    &&& f.rows == (None::<int>, None::<int>)
    &&& match of.frame {
        None => f.span is None,
        Some((time, low, high, edges)) => f.span matches Some((read, from, to, ends)) && from
            == Some(low) && to == Some(high) && ends == edges && forall|at: Scope| #[trigger]
            read(at) == Ok::<Value, Stop>(time(at.row)),
    }
}

/// The frame of a window reads as said.
proof fn lemma_frame_says(w: World, f: means::Frame, of: Windowed)
    requires
        match (f, of.frame) {
            (means::Frame::All, None) => true,
            (
                means::Frame::Span { from: Some(from), to: Some(to), of, edges, rows: None },
                Some((time, low, high, ends)),
            ) => reads_row(w, of, time) && from == low && to == high && taken(w.env, edges) == ends,
            _ => false,
        },
    ensures
        frame_reads(frame(w, f), of),
{
    reveal(frame);
    if let means::Frame::Span { from, to, of: x, edges, rows } = f {
        if let Some((time, low, high, ends)) = of.frame {
            if let Some((read, from, to, ends)) = frame(w, f).span {
                assert forall|at: Scope| #[trigger] read(at) == Ok::<Value, Stop>(time(at.row)) by {
                    lemma_reads_row(w, x, time, at);
                }
            }
        }
    }
}

/// `each_row` that keeps each item or not is a filter.
pub proof fn lemma_each_row_filter<T>(
    of: Seq<T>,
    f: spec_fn(int) -> Fate<Seq<T>>,
    keep: spec_fn(T) -> bool,
    n: nat,
)
    requires
        n <= of.len(),
        forall|k: int|
            0 <= k < of.len() ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(
                if keep(of[k]) {
                    seq![of[k]]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int).filter(keep)),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(of.take(0).filter(keep) =~= Seq::empty());
    } else {
        let k = n - 1;
        lemma_each_row_filter(of, f, keep, k as nat);
        assert(f(k) == f(n - 1));
        let now = of.take(n as int);
        assert(now.drop_last() =~= of.take(k));
        assert(now.last() == of[k]);
        let done = of.take(k).filter(keep);
        assert(done + seq![of[k]] =~= done.push(of[k]));
        assert(done + Seq::<T>::empty() =~= done);
    }
}

/// A filter of what holds nothing twice holds those that pass, each once.
pub proof fn lemma_filter_once(of: Seq<int>, keep: spec_fn(int) -> bool)
    requires
        of.no_duplicates(),
    ensures
        of.filter(keep).no_duplicates(),
        forall|j: int| #[trigger] of.filter(keep).contains(j) <==> of.contains(j) && keep(j),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let (before, last) = (of.drop_last(), of.last());
        assert(of =~= before.push(last));
        assert(!before.contains(last)) by {
            if before.contains(last) {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == last;
                assert(of[i] == of[of.len() - 1]);
            }
        }
        lemma_push_once(before, last);
        lemma_filter_once(before, keep);
        let done = before.filter(keep);
        assert(done.contains(last) <==> before.contains(last) && keep(last));
        if keep(last) {
            lemma_push_once(done, last);
        }
        assert forall|j: int| #[trigger]
            of.filter(keep).contains(j) <==> of.contains(j) && keep(j) by {
            assert(of.contains(j) <==> before.contains(j) || j == last);
            assert(done.contains(j) <==> before.contains(j) && keep(j));
        }
    } else {
        assert(of.filter(keep) =~= Seq::empty());
    }
}

/// The rows of a part that are near one of its rows.
pub open spec fn near_rows(of: Windowed, rows: Table, part: Seq<int>, i: int) -> Seq<int> {
    part.filter(|j: int| in_frame(of, rows, i, j))
}

/// A frame holds the rows of its part that are near, in the part's order.
pub proof fn lemma_framed(
    f: FrameOf,
    of: Windowed,
    table: Table,
    part: Seq<Placed>,
    i: int,
    at: Scope,
)
    requires
        frame_reads(f, of),
        0 <= i < part.len(),
    ensures
        framed(f, table, part, i, at) == Ok::<Seq<int>, Stop>(
            near_rows(of, table, part.map_values(|p: Placed| p.row), part[i].row),
        ),
{
    let every = part.map_values(|p: Placed| p.row);
    let here = part[i].row;
    let keep = |j: int| in_frame(of, table, here, j);
    assert(part.subrange(0, part.len() as int) =~= part);
    if let Some((read, low, high, edges)) = f.span {
        if let Some((time, from, to, ends)) = of.frame {
            let g = |k: int|
                Ok::<Seq<int>, Stop>(
                    if keep(every[k]) {
                        seq![every[k]]
                    } else {
                        Seq::empty()
                    },
                );
            lemma_each_row_filter(every, g, keep, every.len());
            assert(every.take(every.len() as int) =~= every);
            broadcast use each_row_same;

        }
    } else {
        lemma_filter_all(every, keep);
    }
}

/// Whether an aggregate is one that reads the values of a term, each row's as
/// one, with nothing else to it.
pub open spec fn plain_agg(w: World, a: means::Aggregate, says: spec_fn(Record) -> Value) -> bool {
    &&& a.of matches Some(x) && reads_row(w, x, says)
    &&& a.agg is Distinct || a.agg is Sum || a.agg is Avg || a.agg is Min || a.agg is Max
        || a.agg is Percentile
    &&& a.condition is None
    &&& !a.each
    &&& a.order is None
    &&& a.estimate is None
}

/// What such an aggregate gives of some rows.
pub proof fn lemma_plain_aggregate(
    w: World,
    a: means::Aggregate,
    says: spec_fn(Record) -> Value,
    table: Table,
    rows: Seq<int>,
    at: Scope,
)
    requires
        plain_agg(w, a, says),
    ensures
        aggregate(w.env, agg(w, a), table, rows, at) == Ok::<Value, Stop>(
            aggregate_of(w, a, says, table, in_picked_order(w.env, table, rows, at)),
        ),
{
    reveal(agg);
    reveal(opentide_semantics::meaning::says);
    let by = agg(w, a);
    assert(by.agg == a && by.condition is None && by.order is None);
    if let (Some(x), Some(read)) = (a.of, by.of) {
        assert forall|s: Scope| #[trigger] read(s) == Ok::<Value, Stop>(says(s.row)) by {
            lemma_reads_row(w, x, says, s);
        }
    }
    let order = in_picked_order(w.env, table, rows, at);
    let made = |k: int|
        Item { value: one(says(table[order[k]].row)), row: order[k], place: Seq::empty() };
    let items = Seq::new(order.len(), made);
    assert(opentide_semantics::aggregate::items_of(by, table, order, at) == Ok::<Seq<Item>, Stop>(
        items,
    )) by {
        lemma_plain_items(by, says, table, order, at);
    }
    let every = items.map_values(|i: Item| i.value);
    assert(every =~= order.map_values(|j: int| one(says(table[j].row))));
}

/// The items such an aggregate reads, row by row.
proof fn lemma_plain_items(
    a: AggregateOf,
    says: spec_fn(Record) -> Value,
    table: Table,
    rows: Seq<int>,
    at: Scope,
)
    requires
        a.of matches Some(read) && forall|s: Scope| #[trigger]
            read(s) == Ok::<Value, Stop>(says(s.row)),
        a.order is None,
        !a.agg.each,
    ensures
        opentide_semantics::aggregate::items_of(a, table, rows, at) == Ok::<Seq<Item>, Stop>(
            Seq::new(
                rows.len(),
                |k: int|
                    Item {
                        value: one(says(table[rows[k]].row)),
                        row: rows[k],
                        place: Seq::empty(),
                    },
            ),
        ),
{
    let made = |k: int|
        Item { value: one(says(table[rows[k]].row)), row: rows[k], place: Seq::empty() };
    let f = |k: int| Ok::<Seq<Item>, Stop>(seq![made(k)]);
    lemma_each_row_ones(rows.len(), f, made);
    assert(Seq::new(rows.len(), made) =~= Seq::new(
        rows.len(),
        |k: int| Item { value: one(says(table[rows[k]].row)), row: rows[k], place: Seq::empty() },
    ));
    broadcast use {each_row_same, lemma_each_row_single};

}

/// The row a window makes of one, as the semantics reads it.
spec fn window_row(
    w: World,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    table: Table,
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
                Seq::<By>::empty(),
                table,
                part,
                i,
                at.part(3).part(part[i].row as nat),
            ),
    ) {
        Err(stop) => Err(stop),
        Ok(values) => {
            let t = table[part[i].row];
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

/// Those of a group.
spec fn window_group(
    w: World,
    aggs: Seq<AggregateOf>,
    frame: FrameOf,
    before: Option<Says>,
    after: Option<Says>,
    table: Table,
    rows: Seq<int>,
    at: Scope,
) -> Fate<Table> {
    match ordered(w.env, Seq::<By>::empty(), table, rows, at.part(1)) {
        Err(stop) => Err(stop),
        Ok(rows) => match parts(table, rows, before, after, at.part(2)) {
            Err(stop) => Err(stop),
            Ok(parts) => each_row(
                parts.len(),
                |p: int|
                    each_row(
                        parts[p].len(),
                        |i: int| window_row(w, aggs, frame, table, parts[p], i, at),
                    ),
            ),
        },
    }
}

/// The rows whose key leaves them alone.
spec fn window_alone(aggs: Seq<AggregateOf>, table: Table, alone: Seq<int>) -> Table {
    alone.map_values(
        |i: int|
            Tuple {
                row: over(
                    table[i].row,
                    aggs.map_values(|a: AggregateOf| (a.agg.name, Value::Missing)),
                ),
                ..table[i]
            },
    )
}

/// A `window` with no order is those.
#[verifier::spinoff_prover]
proof fn lemma_window_is(
    w: World,
    table: Table,
    by: KeyedBy,
    frame: FrameOf,
    aggs: Seq<AggregateOf>,
    at: Scope,
)
    ensures
        window(w.env, table, by, Seq::<By>::empty(), frame, None, None, aggs, at)
            == match grouped_by(by, table, at.part(0), table.len()) {
            Err(stop) => Err(stop),
            Ok(found) => match each_row(
                found.groups.len(),
                |g: int| window_group(w, aggs, frame, None, None, table, found.groups[g].rows, at),
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(window_alone(aggs, table, found.alone) + rows),
            },
        },
{
    hide(windowed);
    hide(grouped_by);
    hide(ordered);
    hide(parts);
    reveal(window);
    broadcast use each_row_same;

}

/// The order in which the aggregates of a row read the rows of its frame.
spec fn row_order(w: World, of: Windowed, table: Table, part: Seq<int>, i: int, at: Scope) -> Seq<
    int,
> {
    in_picked_order(w.env, table, near_rows(of, table, part, i), at.part(3).part(i as nat).part(1))
}

/// The order in which the rows of a group come out.
spec fn group_order(w: World, table: Table, rows: Seq<int>, at: Scope) -> Seq<int> {
    in_picked_order(w.env, table, rows, at.part(1))
}

/// What a group gives.
spec fn group_output(
    w: World,
    aggs: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    table: Table,
    rows: Seq<int>,
    at: Scope,
) -> Table {
    let part = group_order(w, table, rows, at);
    Seq::new(
        part.len(),
        |k: int|
            windowed_row(
                w,
                aggs,
                reads,
                table,
                part[k],
                row_order(w, of, table, part, part[k], at),
            ),
    )
}

/// What such an aggregate of a window gives for one row of a part.
#[verifier::spinoff_prover]
proof fn lemma_plain_windowed(
    w: World,
    a: means::Aggregate,
    of: Windowed,
    says: spec_fn(Record) -> Value,
    table: Table,
    frame_of: FrameOf,
    part: Seq<int>,
    i: int,
    here: Scope,
)
    requires
        plain_agg(w, a, says),
        frame_reads(frame_of, of),
        0 <= i < part.len(),
    ensures
        windowed(w.env, agg(w, a), frame_of, Seq::<By>::empty(), table, unplaced(part), i, here)
            == Ok::<Value, Stop>(
            aggregate_of(
                w,
                a,
                says,
                table,
                in_picked_order(w.env, table, near_rows(of, table, part, part[i]), here.part(1)),
            ),
        ),
        agg(w, a).agg == a,
{
    hide(framed);
    hide(aggregate);
    hide(aggregate_of);
    let placed = unplaced(part);
    assert(placed.map_values(|p: Placed| p.row) =~= part);
    assert(placed[i].row == part[i]);
    lemma_framed(frame_of, of, table, placed, i, here.part(0));
    lemma_plain_aggregate(w, a, says, table, near_rows(of, table, part, part[i]), here.part(1));
    assert(agg(w, a).agg == a) by {
        reveal(agg);
    }
}

/// One row of a window's output.
#[verifier::spinoff_prover]
proof fn lemma_window_row(
    w: World,
    list: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    table: Table,
    frame_of: FrameOf,
    part: Seq<int>,
    i: int,
    at: Scope,
)
    requires
        list.len() == reads.len(),
        forall|a: int| 0 <= a < list.len() ==> plain_agg(w, #[trigger] list[a], reads[a]),
        frame_reads(frame_of, of),
        0 <= i < part.len(),
    ensures
        window_row(w, aggs(w, list), frame_of, table, unplaced(part), i, at) == Ok::<Table, Stop>(
            seq![
                windowed_row(
                    w,
                    list,
                    reads,
                    table,
                    part[i],
                    row_order(w, of, table, part, part[i], at),
                ),
            ],
        ),
{
    hide(windowed);
    hide(aggregate_of);
    hide(plain_agg);
    hide(frame_reads);
    hide(in_picked_order);
    hide(near_rows);
    let by = aggs(w, list);
    let placed = unplaced(part);
    let here = at.part(3).part(part[i] as nat);
    let order = row_order(w, of, table, part, part[i], at);
    assert(by.len() == list.len()) by {
        reveal(aggs);
    }
    assert(placed[i].row == part[i]);
    let f = |a: int| windowed(w.env, by[a], frame_of, Seq::<By>::empty(), table, placed, i, here);
    let value = |a: int| aggregate_of(w, list[a], reads[a], table, order);
    assert forall|a: int| 0 <= a < by.len() implies #[trigger] f(a) == Ok::<Value, Stop>(value(a))
        && by[a].agg == list[a] by {
        assert(by[a] == agg(w, list[a])) by {
            reveal(aggs);
        }
        assert(plain_agg(w, list[a], reads[a]));
        lemma_plain_windowed(w, list[a], of, reads[a], table, frame_of, part, i, here);
    }
    lemma_each(by.len(), f);
    assert(each(by.len(), f) is Ok);
    broadcast use each_same;

    if let Ok(values) = each(by.len(), f) {
        assert forall|a: int| 0 <= a < by.len() implies #[trigger] values[a] == value(a) by {
            assert(f(a) == Ok::<Value, Stop>(values[a]));
        }
        assert forall|a: int| 0 <= a < by.len() implies (#[trigger] by[a]).agg.name
            == list[a].name by {
            assert(f(a) is Ok);
        }
        assert(Seq::new(by.len(), |a: int| (by[a].agg.name, values[a])) =~= Seq::new(
            list.len(),
            |a: int| (list[a].name, aggregate_of(w, list[a], reads[a], table, order)),
        ));
    }
}

/// The rows of one group of a window.
#[verifier::spinoff_prover]
proof fn lemma_window_group(
    w: World,
    list: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    table: Table,
    frame_of: FrameOf,
    rows: Seq<int>,
    at: Scope,
)
    requires
        list.len() == reads.len(),
        forall|a: int| 0 <= a < list.len() ==> plain_agg(w, #[trigger] list[a], reads[a]),
        frame_reads(frame_of, of),
    ensures
        window_group(w, aggs(w, list), frame_of, None, None, table, rows, at) == Ok::<Table, Stop>(
            group_output(w, list, of, reads, table, rows, at),
        ),
{
    hide(window_row);
    let by = aggs(w, list);
    let part = group_order(w, table, rows, at);
    let placed = unplaced(part);
    lemma_no_order(w.env, table, rows, at.part(1));
    lemma_one_part(table, placed, at.part(2));
    let f = |i: int| window_row(w, by, frame_of, table, placed, i, at);
    let made = |k: int|
        windowed_row(w, list, reads, table, part[k], row_order(w, of, table, part, part[k], at));
    assert forall|i: int| 0 <= i < part.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
        seq![made(i)],
    ) by {
        lemma_window_row(w, list, of, reads, table, frame_of, part, i, at);
    }
    lemma_each_row_ones(placed.len(), f, made);
    assert(Seq::new(placed.len(), made) =~= group_output(w, list, of, reads, table, rows, at));
    broadcast use {each_row_same, lemma_each_row_single};

}

/// The rows of a group, each with its frame.
proof fn lemma_group_made(
    w: World,
    list: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    table: Table,
    group: Group,
    values: spec_fn(int) -> Seq<Value>,
    at: Scope,
)
    requires
        forall|j: int| #[trigger] values(j) == values_of(of.by, table[j].row),
        group.rows.no_duplicates(),
        forall|j: int| #[trigger]
            group.rows.contains(j) <==> 0 <= j < table.len() && in_group(
                of.missing,
                values,
                as_keys(group.values),
                j,
            ),
    ensures
        group_order(w, table, group.rows, at).no_duplicates(),
        forall|j: int| #[trigger]
            group_order(w, table, group.rows, at).contains(j) <==> group.rows.contains(j),
        group_order(w, table, group.rows, at).len() == group_output(
            w,
            list,
            of,
            reads,
            table,
            group.rows,
            at,
        ).len(),
        forall|k: int|
            0 <= k < group_order(w, table, group.rows, at).len() ==> made_of(
                w,
                list,
                of,
                reads,
                table,
                #[trigger] group_order(w, table, group.rows, at)[k],
                group_output(w, list, of, reads, table, group.rows, at)[k],
            ),
{
    let rows = group.rows;
    lemma_in_picked_order(w.env, table, rows, at.part(1));
    let part = group_order(w, table, rows, at);
    assert forall|k: int| 0 <= k < part.len() implies made_of(
        w,
        list,
        of,
        reads,
        table,
        #[trigger] part[k],
        group_output(w, list, of, reads, table, rows, at)[k],
    ) by {
        let i = part[k];
        assert(part.contains(i));
        assert(rows.contains(i));
        let keep = |j: int| in_frame(of, table, i, j);
        lemma_filter_once(part, keep);
        let near = near_rows(of, table, part, i);
        assert forall|j: int| #[trigger] near.contains(j) implies 0 <= j < table.len() by {
            assert(part.contains(j) && keep(j));
            assert(rows.contains(j));
        }
        let here = at.part(3).part(i as nat).part(1);
        lemma_in_picked_order(w.env, table, near, here);
        let order = row_order(w, of, table, part, i, at);
        assert forall|j: int| #[trigger] order.contains(j) <==> frames(of, table, i, j) by {
            assert(order.contains(j) <==> near.contains(j));
            assert(near.contains(j) <==> part.contains(j) && keep(j));
            assert(part.contains(j) <==> rows.contains(j));
            assert(values(j) == values_of(of.by, table[j].row));
            assert(values(i) == values_of(of.by, table[i].row));
        }
        assert(frame_of(of, table, i, order));
    }
}

/// Whether some rows are what a group gives: its rows, each once, each with its
/// frame.
spec fn group_made(
    w: World,
    aggs: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Table,
    members: Seq<int>,
    which: Seq<int>,
    out: Table,
) -> bool {
    &&& which.no_duplicates()
    &&& which.len() == out.len()
    &&& forall|j: int| #[trigger] which.contains(j) <==> members.contains(j)
    &&& forall|k: int|
        0 <= k < which.len() ==> made_of(w, aggs, of, reads, rows, #[trigger] which[k], out[k])
}

/// What the groups give, one after the other, is the output of the window.
#[verifier::spinoff_prover]
proof fn lemma_windows_of_groups(
    w: World,
    list: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Table,
    groups: Seq<Group>,
    values: spec_fn(int) -> Seq<Value>,
    outs: spec_fn(int) -> Table,
    whichs: spec_fn(int) -> Seq<int>,
)
    requires
        forall|j: int| #[trigger] values(j) == values_of(of.by, rows[j].row),
        grouped_right(groups, of.missing, values, rows.len() as int),
        forall|g: int|
            0 <= g < groups.len() ==> group_made(
                w,
                list,
                of,
                reads,
                rows,
                groups[g].rows,
                #[trigger] whichs(g),
                outs(g),
            ),
    ensures
        windows(
            w,
            list,
            of,
            reads,
            rows,
            gathered(groups.len(), outs),
            gathered(groups.len(), whichs),
        ),
{
    hide(windowed_row);
    hide(frame_of);
    let n = groups.len();
    let out = gathered(n, outs);
    let which = gathered(n, whichs);
    let pair = |i: int, t: Tuple| made_of(w, list, of, reads, rows, i, t);
    assert forall|g: int, h: int, x: int|
        0 <= g < n && 0 <= h < n && #[trigger] whichs(g).contains(x) && #[trigger] whichs(
            h,
        ).contains(x) implies g == h by {
        assert(groups[g].rows.contains(x));
        assert(groups[h].rows.contains(x));
        assert(as_keys(groups[g].values) == as_keys(values(x)));
        assert(as_keys(groups[h].values) == as_keys(values(x)));
    }
    assert forall|g: int| 0 <= g < n implies (#[trigger] whichs(g)).no_duplicates() by {}
    lemma_gathered_once(n, whichs);
    assert forall|g: int| 0 <= g < n implies (#[trigger] whichs(g)).len() == outs(g).len() by {}
    assert forall|g: int, k: int| 0 <= g < n && 0 <= k < whichs(g).len() implies pair(
        #[trigger] whichs(g)[k],
        #[trigger] outs(g)[k],
    ) by {
        assert(group_made(w, list, of, reads, rows, groups[g].rows, whichs(g), outs(g)));
    }
    lemma_gathered_pairs(n, whichs, outs, pair);
    assert(which.len() == out.len());
    assert(which.no_duplicates());
    assert forall|i: int| #[trigger]
        which.contains(i) <==> 0 <= i < rows.len() && has_key(
            of.missing,
            values_of(of.by, rows[i].row),
        ) by {
        assert(values(i) == values_of(of.by, rows[i].row));
        if which.contains(i) {
            let g = choose|g: int| 0 <= g < n && #[trigger] whichs(g).contains(i);
            assert(groups[g].rows.contains(i));
        }
        if 0 <= i < rows.len() && has_key(of.missing, values(i)) {
            let g = choose|g: int|
                0 <= g < n && as_keys((#[trigger] groups[g]).values) == as_keys(values(i));
            assert(groups[g].rows.contains(i));
            assert(whichs(g).contains(i));
        }
    }
    assert forall|k: int| 0 <= k < out.len() implies made_of(
        w,
        list,
        of,
        reads,
        rows,
        #[trigger] which[k],
        out[k],
    ) by {
        assert(pair(which[k], out[k]));
    }
}

/// The rows of a window's node are what its groups give.
#[verifier::spinoff_prover]
proof fn lemma_window_gathers(
    w: World,
    list: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Table,
    by: KeyedBy,
    frame_by: FrameOf,
    found: opentide_semantics::keys::Groups,
    outs: spec_fn(int) -> Table,
    at: Scope,
)
    requires
        list.len() == reads.len(),
        forall|a: int| 0 <= a < list.len() ==> plain_agg(w, #[trigger] list[a], reads[a]),
        frame_reads(frame_by, of),
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<
            opentide_semantics::keys::Groups,
            Stop,
        >(found),
        found.alone.len() == 0,
        forall|g: int| #[trigger]
            outs(g) == group_output(w, list, of, reads, rows, found.groups[g].rows, at),
    ensures
        window(w.env, rows, by, Seq::<By>::empty(), frame_by, None, None, aggs(w, list), at)
            == Ok::<Table, Stop>(gathered(found.groups.len(), outs)),
{
    hide(plain_agg);
    hide(frame_reads);
    hide(group_output);
    hide(window_group);
    hide(grouped_by);
    lemma_window_is(w, rows, by, frame_by, aggs(w, list), at);
    let groups = found.groups;
    let n = groups.len();
    let f = |g: int| window_group(w, aggs(w, list), frame_by, None, None, rows, groups[g].rows, at);
    assert forall|g: int| 0 <= g < n implies #[trigger] f(g) == Ok::<Table, Stop>(outs(g)) by {
        lemma_window_group(w, list, of, reads, rows, frame_by, groups[g].rows, at);
    }
    lemma_each_row_gathered(n, f, outs);
    let out = gathered(n, outs);
    assert(window_alone(aggs(w, list), rows, found.alone) =~= Seq::empty());
    assert(Seq::<Tuple>::empty() + out =~= out);
    broadcast use each_row_same;

}

/// A window's node, by what its parts read.
#[verifier::spinoff_prover]
proof fn lemma_window_node(
    w: World,
    list: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Table,
    by: KeyedBy,
    frame_by: FrameOf,
    at: Scope,
)
    requires
        list.len() == reads.len(),
        forall|a: int| 0 <= a < list.len() ==> plain_agg(w, #[trigger] list[a], reads[a]),
        frame_reads(frame_by, of),
        by.list is Whole,
        by.missing == of.missing,
        !(of.missing is Alone),
        forall|x: Scope| #[trigger]
            read_all(by.terms, x) == Ok::<Seq<Value>, Stop>(values_of(of.by, x.row)),
    ensures
        window(
            w.env,
            rows,
            by,
            Seq::<By>::empty(),
            frame_by,
            None,
            None,
            aggs(w, list),
            at,
        ) matches Ok(out) && exists|which: Seq<int>| #[trigger]
            windows(w, list, of, reads, rows, out, which),
{
    hide(plain_agg);
    hide(frame_reads);
    hide(group_output);
    hide(made_of);
    hide(windows);
    hide(grouped_by);
    let values = |j: int| values_of(of.by, rows[j].row);
    lemma_grouped_rows(by, rows, at.part(0), values, rows.len());
    if let Ok(found) = grouped_by(by, rows, at.part(0), rows.len()) {
        let groups = found.groups;
        let n = groups.len();
        let outs = |g: int| group_output(w, list, of, reads, rows, groups[g].rows, at);
        let whichs = |g: int| group_order(w, rows, groups[g].rows, at);
        lemma_window_gathers(w, list, of, reads, rows, by, frame_by, found, outs, at);
        assert forall|g: int| 0 <= g < n implies group_made(
            w,
            list,
            of,
            reads,
            rows,
            groups[g].rows,
            #[trigger] whichs(g),
            outs(g),
        ) by {
            assert(groups[g].rows.no_duplicates());
            lemma_group_made(w, list, of, reads, rows, groups[g], values, at);
        }
        lemma_windows_of_groups(w, list, of, reads, rows, groups, values, outs, whichs);
        let given = window(
            w.env,
            rows,
            by,
            Seq::<By>::empty(),
            frame_by,
            None,
            None,
            aggs(w, list),
            at,
        );
        assert(given == Ok::<Table, Stop>(gathered(n, outs)));
        assert(windows(w, list, of, reads, rows, given->Ok_0, gathered(n, whichs)));
    }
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
            let by = keyed(w, partition);
            let frame_by = frame(w, rows_of);
            // `reads` here is what the aggregates read; this is the function.
            let terms = opentide_semantics::meaning::reads(w, partition.terms);
            assert(by.list is Whole && by.missing == of.missing && by.terms == terms) by {
                reveal(keyed);
                reveal(opentide_semantics::meaning::reads);
            }
            assert forall|x: Scope| #[trigger]
                read_all(by.terms, x) == Ok::<Seq<Value>, Stop>(values_of(of.by, x.row)) by {
                lemma_read_all(w, partition.terms, of.by, x);
            }
            assert(ordering(w, order) =~= Seq::<By>::empty()) by {
                reveal(ordering);
                reveal(opentide_semantics::meaning::by);
            }
            assert(says(w, before) is None && says(w, after) is None) by {
                reveal(opentide_semantics::meaning::says);
            }
            assert forall|a: int| 0 <= a < list.len() implies plain_agg(
                w,
                #[trigger] list[a],
                reads[a],
            ) by {}
            lemma_frame_says(w, rows_of, of);
            lemma_window_node(w, list, of, reads, rows, by, frame_by, at.part(9));
        }
    }
}

} // verus!
