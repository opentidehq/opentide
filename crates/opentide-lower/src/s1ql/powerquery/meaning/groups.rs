//! What `group` and `top` give, and each aggregate.
//!
//! The page is PowerQuery's (<https://app.scalyr.com/help/power-queries>), as the
//! profile (`data/catalogs/s1ql/mir/powerquery.toml`) quotes it. Numbers are those of
//! the module (`opentide_semantics::aggregate`): exact, and made a `real` once.
//!
//! # Where no page says
//!
//! - The profile's open names decide, each with its first candidate first here:
//!   "null-order" and "null-order-descending" (a null before, or after), "null-as-end"
//!   (`first`, `last`, `oldest` and `newest` pass over a null, or count it),
//!   "percentile-method" (the nearest rank, or between the two values) and "one-value-stdev"
//!   (`NaN`, or 0).
//! - A value that is no number, no text and no null (`true`, a list of several) is left
//!   out of `sum`, `avg`, a percentile and `stddev`. `min` and `max` put it in the order of
//!   all values.
//! - `array_agg` of no values is the empty list.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
pub use opentide_s1ql::hunt::seen_to::{is_column, is_key, is_named, is_set_after};
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::{Agg, Gives, Group, Set, Top};
#[cfg(verus_keep_ghost)]
use opentide_s1ql::reading::Part;
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{deviation, mean, percentile_at, summed, total};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Reply, Site, Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::with_ints;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::fraction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Method, OfOne, Over, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::kind::Kind;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    core, holds, is_number, kept, kind_of, maybe_nan, source_at, value, written_number,
};
#[cfg(verus_keep_ghost)]
use super::rows::{null_place, set_names, unusable};
#[cfg(verus_keep_ghost)]
use super::{Flow, Hunted, Row, cell, keys_of, on, second, seen};
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;

verus! {

// ---- What is a box
/// Whether the digits of a percentile write a number from 0 to 100, as `pct(N, x)`
/// asks.
pub open spec fn percentage(digits: Text) -> bool {
    match written_number(digits) {
        Some(v) => !(keys(key(v), key(Value::Int(0))) is Before) && !(keys(
            key(v),
            key(Value::Int(100)),
        ) is After),
        None => false,
    }
}

/// Whether an aggregate is one that no page says: one "not given what it takes", or a
/// percentage that is none.
pub open spec fn unsaid_aggregate(of: Agg) -> bool {
    match of.gives {
        Gives::Unread(_) => true,
        Gives::Percentile(_, digits) => !percentage(digits@),
        _ => false,
    }
}

/// Whether a `group` is a box: a column without a name, or of one that is the module's own, or two
/// of one name. An aggregate that no page says is a box of its column alone ([`allowed`]).
pub open spec fn group_is_box(of: Group) -> bool {
    unusable(of.names@.map_values(|n: String| n@))
}

/// The columns of a `top`: its keys, its score, and the place of each.
pub open spec fn top_names(of: Top) -> Seq<Text> {
    set_names(of.by@).push(of.score.column@).push("rank"@)
}

/// The same of a `top`.
pub open spec fn top_is_box(of: Top) -> bool {
    unusable(top_names(of))
}

/// Whether an aggregate is said, of the table before. One that no page says is not
/// ([`unsaid_aggregate`]). "first and last: the value of the first
/// or last row in the order of a sort before; without one a box", and so of a `sort` that names no
/// key, which only a query with errors has; "newest and oldest:
/// after a group, sort or limit a box". The value of one that is not allowed is the engine's
/// answer ([`unsaid`]).
pub open spec fn allowed(wide: Flow, of: Agg) -> bool {
    !unsaid_aggregate(of) && match of.gives {
        Gives::First(_) | Gives::Last(_) => wide.sorted && wide.ways.len() > 0,
        Gives::Oldest(_) | Gives::Newest(_) => wide.events,
        _ => true,
    }
}

/// Whether the engine is asked the text of an aggregate, on a row.
pub open spec fn asks_of(s: Hunted, of: Agg, row: Record, a: Ask) -> bool {
    &&& a.args == seq![Value::Str(source_at(s.query, of.at)), Value::Map(visible(row))]
    &&& a.inputs == Seq::<Tuples>::empty()
}

/// Whether a value is what the engine answers of an aggregate that is not allowed, asked on a
/// row that has the keys of the group.
pub open spec fn unsaid(s: Hunted, of: Agg, row: Record, v: Value) -> bool {
    exists|a: Ask| #[trigger] asks_of(s, of, row, a) && (s.env.boxes)(a) == Reply::Gives(v)
}

// ---- What an aggregate reads
/// The values of an expression that is computed with, on the rows with these numbers.
pub open spec fn computed_at(
    s: Hunted,
    found: Seq<Value>,
    wide: Flow,
    rows: Seq<int>,
    of: Part,
) -> Seq<Value> {
    Seq::new(rows.len(), |k: int| one(value(on(s, wide.rows[rows[k]].cols, found), of)))
}

/// The same of one that is only copied, ordered or used as a key.
pub open spec fn copied_at(
    s: Hunted,
    found: Seq<Value>,
    wide: Flow,
    rows: Seq<int>,
    of: Part,
) -> Seq<Value> {
    Seq::new(rows.len(), |k: int| one(kept(on(s, wide.rows[rows[k]].cols, found), of)))
}

/// The same as it is, a list of one being a list.
pub open spec fn as_it_is(
    s: Hunted,
    found: Seq<Value>,
    wide: Flow,
    rows: Seq<int>,
    of: Part,
) -> Seq<Value> {
    Seq::new(rows.len(), |k: int| kept(on(s, wide.rows[rows[k]].cols, found), of))
}

// ---- The numbers
/// Whether an expression surely gives a number or null: a field that SentinelOne publishes as a
/// number or a time ("the fields SentinelOne publishes have types"), or what is computed of such.
pub open spec fn is_sure(of: Part) -> bool {
    kind_of(of) == Some(Kind::Time) || (kind_of(of) == Some(Kind::Number) && !maybe_nan(of))
}

/// Whether one of the values of an expression is a text, where that is not ruled out.
pub open spec fn told_text(of: Part, read: Seq<Value>) -> bool {
    !is_sure(of) && has_text(read)
}

/// Whether one of the values is a text.
pub open spec fn has_text(read: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < read.len() && (#[trigger] read[i]) is Str
}

/// The numbers among the values: "nulls left out".
pub open spec fn numbers(read: Seq<Value>) -> Seq<Value> {
    summed(present(read))
}

/// The text `NaN`.
pub open spec fn nan() -> Value {
    Value::Str("NaN"@)
}

/// "NaN where there is none": what an aggregate that has no number gives, also where numbers that
/// do not go together, as a time and a size, have no mean.
pub open spec fn or_nan(v: Value) -> Value {
    if v is Missing {
        nan()
    } else {
        v
    }
}

/// "the sum, 0 where there is no value and NaN where one is a text".
pub open spec fn sum_of(x: Part, read: Seq<Value>) -> Value {
    if told_text(x, read) {
        nan()
    } else if numbers(read).len() == 0 {
        Value::Int(0)
    } else {
        total(numbers(read))
    }
}

/// "the mean of the numbers, nulls left out, NaN where there is none and where one is a
/// text".
pub open spec fn mean_of(x: Part, read: Seq<Value>) -> Value {
    if told_text(x, read) || numbers(read).len() == 0 {
        nan()
    } else {
        or_nan(mean(numbers(read)))
    }
}

/// "the least or greatest, nulls left out, NaN where there is none and where one is a
/// text". Of numbers that are equal, any. A time stays one: it is only picked.
pub open spec fn outer_of(x: Part, read: Seq<Value>, greatest: bool, v: Value) -> bool {
    let of = present(read);
    if told_text(x, read) || of.len() == 0 {
        v == nan()
    } else {
        exists|i: int|
            0 <= i < of.len() && v == #[trigger] of[i] && forall|j: int|
                0 <= j < of.len() ==> keys(key(#[trigger] of[j]), key(v)) != if greatest {
                    Order::After
                } else {
                    Order::Before
                }
    }
}

/// Whether some numbers are others in order, the least first.
pub open spec fn in_size(of: Seq<Value>, sorted: Seq<Value>) -> bool {
    &&& sorted.to_multiset() == of.to_multiset()
    &&& forall|i: int, j: int|
        0 <= i < j < sorted.len() ==> !(keys(
            key(#[trigger] sorted[i]),
            key(#[trigger] sorted[j]),
        ) is After)
}

/// "a percentile, how it falls between two values being open, NaN where there is no
/// value and where one is a text".
pub open spec fn percentile_of(
    s: Hunted,
    x: Part,
    read: Seq<Value>,
    digits: Text,
    v: Value,
) -> bool {
    let of = numbers(read);
    let p = fraction(written_number(digits)->0);
    let method = if second(s, "percentile-method"@) {
        Method::Linear
    } else {
        Method::Nearest
    };
    if told_text(x, read) || of.len() == 0 {
        v == nan()
    } else {
        exists|sorted: Seq<Value>| #[trigger]
            in_size(of, sorted) && v == or_nan(percentile_at(sorted, p, method))
    }
}

/// "the sample standard deviation, what one value gives being open, NaN where there is no
/// value and where one is a text".
pub open spec fn deviation_of(s: Hunted, x: Part, read: Seq<Value>) -> Value {
    let of = numbers(read);
    if told_text(x, read) || of.len() == 0 {
        nan()
    } else if of.len() == 1 {
        if second(s, "one-value-stdev"@) {
            Value::Int(0)
        } else {
            nan()
        }
    } else {
        or_nan(deviation(of, Over::Sample, OfOne::Missing))
    }
}

// ---- Estimates
/// Whether an engine gives this at a site for an aggregate that is `exact`.
pub open spec fn estimated_at(s: Hunted, site: Site, exact: Value, v: Value) -> bool {
    v == (s.env.estimates)(site, exact)
}

/// Whether a value is an estimate of another: what the engine gives at some site, or the value
/// itself.
pub open spec fn is_estimate(s: Hunted, exact: Value, v: Value) -> bool {
    v == exact || exists|site: Site| #[trigger] estimated_at(s, site, exact, v)
}

/// Whether a value is one more than another where a null is counted, and else the other.
pub open spec fn with_null(s: Hunted, read: Seq<Value>, without: Value, v: Value) -> bool {
    let null = exists|i: int| 0 <= i < read.len() && (#[trigger] read[i]) is Missing;
    v == core(
        s.env,
        means::Function::Add,
        seq![
            one(without),
            Value::Int(
                if null {
                    1
                } else {
                    0
                },
            ),
        ],
    )
}

/// "an estimate of the different values, a null being one of them": an estimate of how many
/// different ones there are, and one more where a row has a null.
pub open spec fn distinct_of(s: Hunted, read: Seq<Value>, v: Value) -> bool {
    exists|without: Value| #[trigger]
        is_estimate(s, Value::Int(different(present(read)).len() as int), without) && with_null(
            s,
            read,
            without,
            v,
        )
}

// ---- The values that are picked
/// Some values in another order.
pub open spec fn in_this_turn(read: Seq<Value>, turn: Seq<int>) -> Seq<Value> {
    Seq::new(turn.len(), |i: int| read[turn[i]])
}

/// The first `most` of some values, all where it names none or more than there are.
pub open spec fn at_most(of: Seq<Value>, most: Option<u32>) -> Seq<Value> {
    match most {
        Some(n) => if n < of.len() {
            of.take(n as int)
        } else {
            of
        },
        None => of,
    }
}

/// `array_agg` of the values in one order of their rows: "the list of the values, up to
/// the most it names", nulls left out; `array_agg_distinct`, "the values without
/// repeats".
pub open spec fn list_in_turn(
    read: Seq<Value>,
    turn: Seq<int>,
    distinct: bool,
    most: Option<u32>,
) -> Value {
    let of = present(in_this_turn(read, turn));
    let of = if distinct {
        different(of)
    } else {
        of
    };
    Value::List(at_most(of, most))
}

/// The same in some order, which the engine picks.
pub open spec fn list_of(read: Seq<Value>, distinct: bool, most: Option<u32>, v: Value) -> bool {
    exists|turn: Seq<int>| #[trigger]
        is_order(turn, read.len()) && v == list_in_turn(read, turn, distinct, most)
}

/// "a value the engine picks": of one of the rows that has one.
pub open spec fn any_of(read: Seq<Value>, v: Value) -> bool {
    if forall|i: int| 0 <= i < read.len() ==> (#[trigger] read[i]) is Missing {
        v is Missing
    } else {
        exists|i: int| 0 <= i < read.len() && !(v is Missing) && v == #[trigger] read[i]
    }
}

/// Whether a row's value may be the first or the last: where "null-as-end" is its second
/// candidate, a null too.
pub open spec fn counts(s: Hunted, v: Value) -> bool {
    second(s, "null-as-end"@) || !(v is Missing)
}

/// Whether the first of two comes before the other by what each stands by.
pub open spec fn precedes(ways: Seq<(Dir, Place)>, a: Seq<Value>, b: Seq<Value>) -> bool {
    stands(ways, keys_of(a), keys_of(b), ways.len()) is Before
}

/// The value of the first or the last of some rows, by what each stands by; of rows that tie, any.
pub open spec fn end_of(
    s: Hunted,
    ways: Seq<(Dir, Place)>,
    ranks: Seq<Seq<Value>>,
    read: Seq<Value>,
    last: bool,
    v: Value,
) -> bool {
    if forall|i: int| 0 <= i < read.len() ==> !counts(s, #[trigger] read[i]) {
        v is Missing
    } else {
        exists|i: int|
            0 <= i < read.len() && counts(s, read[i]) && v == #[trigger] read[i] && forall|j: int|
                0 <= j < read.len() && counts(s, #[trigger] read[j]) ==> !if last {
                    precedes(ways, ranks[i], ranks[j])
                } else {
                    precedes(ways, ranks[j], ranks[i])
                }
    }
}

/// What the rows with these numbers stand by in the order of the table: "the value of the first
/// or last row in the order of a sort before".
pub open spec fn ranks_at(wide: Flow, rows: Seq<int>) -> Seq<Seq<Value>> {
    Seq::new(rows.len(), |k: int| wide.rows[rows[k]].rank)
}

/// What they stand by in time: "the value of the newest or oldest event", by the events' own times.
pub open spec fn times_at(wide: Flow, rows: Seq<int>) -> Seq<Seq<Value>> {
    Seq::new(rows.len(), |k: int| seq![one(cell(wide.rows[rows[k]].cols, "$time"@))])
}

/// The order of time. Every event has one; were there one that has none, it would stand where a
/// null does in an ascending `sort`.
pub open spec fn time_ways(s: Hunted) -> Seq<(Dir, Place)> {
    seq![(Dir::Asc, null_place(s, Dir::Asc))]
}

/// Whether a row has a value of both: "rows with a null of either left out". A list is no null, also
/// an empty one.
pub open spec fn has_both(a: Value, b: Value) -> bool {
    !(a is Missing) && !(b is Missing)
}

/// Whether a value has a size that `min_by` and `max_by` compare.
pub open spec fn is_sized(v: Value) -> bool {
    is_number(v) || v is Time
}

/// "the value of the row with the least or greatest second argument, rows with a null of
/// either left out"; of rows that tie, any. "If y is not numeric, the result is an unspecified value
/// of x": that of any of these rows. `by` is the second argument as it is, which is compared as the
/// value of a list of one.
pub open spec fn by_of(read: Seq<Value>, by: Seq<Value>, greatest: bool, v: Value) -> bool {
    if forall|i: int| 0 <= i < read.len() ==> !has_both(#[trigger] read[i], by[i]) {
        v is Missing
    } else {
        exists|i: int|
            0 <= i < read.len() && v == #[trigger] read[i] && has_both(read[i], by[i]) && forall|
                j: int,
            |
                0 <= j < read.len() && has_both(#[trigger] read[j], by[j]) && all_sized(read, by)
                    ==> keys(key(one(by[j])), key(one(by[i]))) != if greatest {
                    Order::After
                } else {
                    Order::Before
                }
    }
}

/// Whether the second argument is a number, or a time, on each row that counts.
pub open spec fn all_sized(read: Seq<Value>, by: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < read.len() && has_both(#[trigger] read[i], by[i]) ==> is_sized(one(by[i]))
}

/// Whether an aggregate of the rows with these numbers may give `v`.
pub open spec fn gives(
    s: Hunted,
    of: Gives,
    found: Seq<Value>,
    wide: Flow,
    rows: Seq<int>,
    v: Value,
) -> bool {
    match of {
        // "the rows, or those its argument is true of": the argument is a condition of
        // the rows.
        Gives::Count => v == Value::Int(rows.len() as int),
        Gives::Sum(x) => v == sum_of(x, computed_at(s, found, wide, rows, x)),
        Gives::Mean(x) => v == mean_of(x, computed_at(s, found, wide, rows, x)),
        Gives::Min(x) => outer_of(x, copied_at(s, found, wide, rows, x), false, v),
        Gives::Max(x) => outer_of(x, copied_at(s, found, wide, rows, x), true, v),
        Gives::Percentile(x, digits) => percentile_of(
            s,
            x,
            computed_at(s, found, wide, rows, x),
            digits@,
            v,
        ),
        Gives::Deviation(x) => v == deviation_of(s, x, computed_at(s, found, wide, rows, x)),
        Gives::Distinct(x) => distinct_of(s, computed_at(s, found, wide, rows, x), v),
        // No page says what an array holds of a time: each is the number that it is.
        Gives::List(x, most) => list_of(computed_at(s, found, wide, rows, x), false, most, v),
        Gives::Set(x, most) => list_of(computed_at(s, found, wide, rows, x), true, most, v),
        Gives::Any(x) => any_of(copied_at(s, found, wide, rows, x), v),
        // "whether one or every row meets the condition".
        Gives::AnyTrue(x) => v == Value::Bool(
            exists|i: int|
                0 <= i < rows.len() && holds(
                    on(s, wide.rows[#[trigger] rows[i]].cols, found),
                    x,
                    false,
                ),
        ),
        Gives::AllTrue(x) => v == Value::Bool(
            forall|i: int|
                0 <= i < rows.len() ==> holds(
                    on(s, wide.rows[#[trigger] rows[i]].cols, found),
                    x,
                    false,
                ),
        ),
        Gives::First(x) => end_of(
            s,
            wide.ways,
            ranks_at(wide, rows),
            copied_at(s, found, wide, rows, x),
            false,
            v,
        ),
        Gives::Last(x) => end_of(
            s,
            wide.ways,
            ranks_at(wide, rows),
            copied_at(s, found, wide, rows, x),
            true,
            v,
        ),
        Gives::Oldest(x) => end_of(
            s,
            time_ways(s),
            times_at(wide, rows),
            copied_at(s, found, wide, rows, x),
            false,
            v,
        ),
        Gives::Newest(x) => end_of(
            s,
            time_ways(s),
            times_at(wide, rows),
            copied_at(s, found, wide, rows, x),
            true,
            v,
        ),
        Gives::MinBy(x, y) => by_of(
            copied_at(s, found, wide, rows, x),
            as_it_is(s, found, wide, rows, y),
            false,
            v,
        ),
        Gives::MaxBy(x, y) => by_of(
            copied_at(s, found, wide, rows, x),
            as_it_is(s, found, wide, rows, y),
            true,
            v,
        ),
        // A box: `allowed` is false.
        Gives::Unread(_) => true,
    }
}

// ---- Groups
/// What a row has as a key: the value of a `by` field.
pub open spec fn key_value(s: Hunted, found: Seq<Value>, wide: Flow, i: int, by: Set) -> Value {
    one(kept(on(s, wide.rows[i].cols, found), by.value))
}

/// The same as a table of groups shows it: a whole number as an int.
pub open spec fn shown_key(s: Hunted, found: Seq<Value>, wide: Flow, i: int, by: Set) -> Value {
    with_ints(key_value(s, found, wide, i, by))
}

/// Whether two rows are of one group: "a null being a key, several values being one key".
pub open spec fn together(
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    i: int,
    k: int,
) -> bool {
    forall|b: int|
        0 <= b < by.len() ==> key(key_value(s, found, wide, i, #[trigger] by[b])) == key(
            key_value(s, found, wide, k, by[b]),
        )
}

/// Whether these are rows of the table, one of each of some groups.
pub open spec fn one_of_each(
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
) -> bool {
    &&& forall|j: int| 0 <= j < reps.len() ==> 0 <= #[trigger] reps[j] < wide.rows.len()
    &&& forall|j: int, k: int|
        0 <= j < k < reps.len() ==> !together(
            s,
            by,
            found,
            wide,
            #[trigger] reps[j],
            #[trigger] reps[k],
        )
}

/// Whether the group of a row has one among these.
pub open spec fn covered(
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
    i: int,
) -> bool {
    exists|j: int| 0 <= j < reps.len() && together(s, by, found, wide, i, #[trigger] reps[j])
}

/// Whether no group is left out. A table of no rows has none: "A group of no rows gives
/// no row, also without by."
pub open spec fn every_group(
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
) -> bool {
    forall|i: int| 0 <= i < wide.rows.len() ==> #[trigger] covered(s, by, found, wide, reps, i)
}

/// Whether a row meets every condition of an aggregate.
pub open spec fn meets(s: Hunted, when: Seq<Part>, found: Seq<Value>, row: Record) -> bool {
    forall|c: int| 0 <= c < when.len() ==> holds(on(s, row, found), #[trigger] when[c], false)
}

/// Whether an aggregate of the group of `rep` reads the row at `i`.
pub open spec fn reads_row(
    s: Hunted,
    by: Seq<Set>,
    when: Seq<Part>,
    found: Seq<Value>,
    wide: Flow,
    rep: int,
    i: int,
) -> bool {
    together(s, by, found, wide, i, rep) && meets(s, when, found, wide.rows[i].cols)
}

/// Whether the rows of a table have more groups than a `group` keeps: "a group keeps at most
/// 100,000 rows and then gives a partial answer". Which groups are there is then the engine's
/// pick, and so is which of their rows an aggregate has seen.
pub open spec fn is_partial(
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
) -> bool {
    !s.nolimit && reps.len() == 100_000 && !every_group(s, by, found, wide, reps)
}

/// Whether these are the numbers of the rows that an aggregate of a group reads, each
/// once, in an order that says nothing; some of them where the answer is `partial`.
pub open spec fn members(
    s: Hunted,
    by: Seq<Set>,
    when: Seq<Part>,
    found: Seq<Value>,
    wide: Flow,
    partial: bool,
    rep: int,
    rows: Seq<int>,
) -> bool {
    &&& forall|k: int|
        0 <= k < rows.len() ==> 0 <= #[trigger] rows[k] < wide.rows.len() && reads_row(
            s,
            by,
            when,
            found,
            wide,
            rep,
            rows[k],
        )
    &&& rows.no_duplicates()
    &&& forall|i: int|
        !partial && 0 <= i < wide.rows.len() && #[trigger] reads_row(
            s,
            by,
            when,
            found,
            wide,
            rep,
            i,
        ) ==> rows.contains(i)
}

/// Whether an aggregate of the group of `rep` may give `v`: "Aggregates see only the rows
/// that meet" its conditions.
pub open spec fn of_group(
    s: Hunted,
    by: Seq<Set>,
    agg: Agg,
    found: Seq<Value>,
    wide: Flow,
    partial: bool,
    rep: int,
    v: Value,
) -> bool {
    exists|rows: Seq<int>| #[trigger]
        members(s, by, agg.when@, found, wide, partial, rep, rows) && gives(
            s,
            agg.gives,
            found,
            wide,
            rows,
            v,
        )
}

/// Whether a row has the keys of the group of `rep`.
pub open spec fn has_keys(
    s: Hunted,
    by: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    rep: int,
    row: Record,
) -> bool {
    forall|b: int|
        0 <= b < by.len() ==> value_at(row, (#[trigger] by[b]).name@) == shown_key(
            s,
            found,
            wide,
            rep,
            by[b],
        )
}

/// Whether the engine may answer this of an aggregate that is not allowed, for the group of `rep`.
pub open spec fn of_engine(
    s: Hunted,
    by: Seq<Set>,
    agg: Agg,
    found: Seq<Value>,
    wide: Flow,
    rep: int,
    v: Value,
) -> bool {
    exists|row: Record| #[trigger] has_keys(s, by, found, wide, rep, row) && unsaid(s, agg, row, v)
}

/// The row that the assignments after the aggregates read: "the by columns and the
/// aggregates' columns", and no other. What a column of an aggregate that is not allowed
/// holds is the engine's answer.
pub open spec fn inner_row(
    s: Hunted,
    of: Group,
    found: Seq<Value>,
    wide: Flow,
    partial: bool,
    rep: int,
    row: Record,
) -> bool {
    &&& has_keys(s, of.by@, found, wide, rep, row)
    &&& forall|a: int|
        0 <= a < of.aggs@.len() && allowed(wide, #[trigger] of.aggs@[a]) ==> of_group(
            s,
            of.by@,
            of.aggs@[a],
            found,
            wide,
            partial,
            rep,
            value_at(row, of.aggs@[a].column@),
        )
    &&& forall|a: int|
        0 <= a < of.aggs@.len() && !allowed(wide, #[trigger] of.aggs@[a]) ==> of_engine(
            s,
            of.by@,
            of.aggs@[a],
            found,
            wide,
            rep,
            value_at(row, of.aggs@[a].column@),
        )
    &&& forall|name: Text|
        !is_key(of.by@, name) && !is_column(of.aggs@, name) ==> #[trigger] value_at(
            row,
            name,
        ) is Missing
}

/// A row of the result, from the one that its assignments read: the columns of the names
/// of the command, and no other that a query can name.
pub open spec fn outer_row(
    s: Hunted,
    of: Group,
    found: Seq<Value>,
    wide: Flow,
    inner: Record,
    row: Record,
) -> bool {
    &&& forall|k: int|
        0 <= k < of.after@.len() ==> value_at(row, (#[trigger] of.after@[k]).name@) == kept(
            on(s, inner, found),
            of.after@[k].value,
        )
    &&& forall|i: int|
        0 <= i < of.names@.len() && !is_set_after(of.after@, (#[trigger] of.names@[i])@)
            ==> value_at(row, of.names@[i]@) == value_at(inner, of.names@[i]@)
    &&& forall|name: Text|
        seen(name) && !is_named(of.names@, name) ==> #[trigger] value_at(row, name) is Missing
}

/// What a row of a `group` stands by: "its rows in the order of its by fields", each as a read of
/// its column gives it.
pub open spec fn group_rank(s: Hunted, by: Seq<Set>, row: Record) -> Seq<Value> {
    Seq::new(
        by.len(),
        |b: int| super::rows::rank_value(s, kind_of(by[b].value), one(cell(row, by[b].name@))),
    )
}

/// "group without a sort after it gives its rows in the order of its by fields": each
/// ascending, "A null is before the other keys of a group, as the page shows".
pub open spec fn group_ways(by: Seq<Set>) -> Seq<(Dir, Place)> {
    Seq::new(by.len(), |b: int| (Dir::Asc, Place::First))
}

/// Whether the rows of `after` are those of the groups of `reps`, place by place, where
/// their assignments read the rows of `mid`.
pub open spec fn rows_of_groups(
    s: Hunted,
    of: Group,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
    mid: Seq<Record>,
    after: Seq<Row>,
) -> bool {
    &&& reps.len() == after.len()
    &&& mid.len() == after.len()
    &&& forall|j: int|
        0 <= j < after.len() ==> {
            &&& inner_row(
                s,
                of,
                found,
                wide,
                is_partial(s, of.by@, found, wide, reps),
                reps[j],
                #[trigger] mid[j],
            )
            &&& outer_row(s, of, found, wide, mid[j], after[j].cols)
            &&& after[j].rank == group_rank(s, of.by@, after[j].cols)
        }
}

/// `group a = count() by b`: "a group by its by fields, a null being a key, several
/// values being one key, no row for no input, and at most 100,000 groups". "A group keeps
/// at most 100,000 rows and then gives a partial answer": which groups stay is the
/// engine's pick. "nolimit raises these."
pub open spec fn grouped(s: Hunted, of: Group, found: Seq<Value>, wide: Flow, after: Flow) -> bool {
    &&& after.ways == group_ways(of.by@)
    &&& !after.sorted
    &&& !after.events
    &&& !after.clock
    &&& !s.nolimit ==> after.rows.len() <= 100_000
    &&& exists|reps: Seq<int>, mid: Seq<Record>|
        {
            &&& #[trigger] rows_of_groups(s, of, found, wide, reps, mid, after.rows)
            &&& one_of_each(s, of.by@, found, wide, reps)
            &&& s.nolimit || reps.len() < 100_000 ==> every_group(s, of.by@, found, wide, reps)
        }
}

// ---- top
/// Whether the score of a `top` may be the text `NaN`: a count is a number, a sum of numbers one too,
/// and "the result is NaN if there are no eligible inputs" of the least and the greatest.
pub open spec fn may_be_nan(of: Top) -> bool {
    match of.score.gives {
        Gives::Count => false,
        Gives::Sum(x) => !is_sure(x),
        _ => true,
    }
}

/// Where a score stands before its own value is asked: whether `NaN` comes before or after the
/// numbers is open, as in a `sort` ("order-of-nan"). A null stays where its own value puts it.
pub open spec fn nan_place(s: Hunted, v: Value) -> Value {
    if !second(s, "order-of-nan"@) {
        Value::Int(0)
    } else if v is Str {
        Value::Int(0)
    } else if v is Missing {
        Value::Missing
    } else {
        Value::Int(1)
    }
}

/// What a row of a `top` stands by.
pub open spec fn score_rank(s: Hunted, of: Top, v: Value) -> Seq<Value> {
    if may_be_nan(of) {
        seq![nan_place(s, one(v)), one(v)]
    } else {
        seq![one(v)]
    }
}

/// The order of the scores: the greatest first, a null by "null-order-descending".
pub open spec fn score_ways(s: Hunted, of: Top) -> Seq<(Dir, Place)> {
    let way = (Dir::Desc, null_place(s, Dir::Desc));
    if may_be_nan(of) {
        seq![way, way]
    } else {
        seq![way]
    }
}

/// Whether a score comes before another.
pub open spec fn ranks_before(s: Hunted, of: Top, a: Value, b: Value) -> bool {
    stands(
        score_ways(s, of),
        keys_of(score_rank(s, of, a)),
        keys_of(score_rank(s, of, b)),
        score_ways(s, of).len(),
    ) is Before
}

/// Whether a score is what the engine gives at some site for the value of an aggregate. A list of one
/// value is that value.
pub open spec fn scored_at(s: Hunted, site: Site, of: Value, exact: Value, v: Value) -> bool {
    one(of) == one(exact) && one(v) == one((s.env.estimates)(site, of))
}

/// Whether a score is an estimate of an aggregate. `NaN`, which says that there is a text, is none.
pub open spec fn is_score(s: Hunted, exact: Value, v: Value) -> bool {
    if exact == nan() {
        v == nan()
    } else {
        v == exact || exists|site: Site, of: Value| #[trigger] scored_at(s, site, of, exact, v)
    }
}

/// What the group of `rep` scores: "count and sum are estimates".
pub open spec fn scores(
    s: Hunted,
    of: Top,
    found: Seq<Value>,
    wide: Flow,
    partial: bool,
    rep: int,
    v: Value,
) -> bool {
    if of.estimated {
        exists|exact: Value| #[trigger]
            is_score(s, exact, v) && of_group(s, of.by@, of.score, found, wide, partial, rep, exact)
    } else {
        of_group(s, of.by@, of.score, found, wide, partial, rep, v)
    }
}

/// Whether these are all the groups, each with its score, the greatest first. Those that
/// tie come in any order. Of more than 100,000 it ranks a partial answer, as a `group` gives.
pub open spec fn ranking(
    s: Hunted,
    of: Top,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
    of_each: Seq<Value>,
) -> bool {
    &&& one_of_each(s, of.by@, found, wide, reps)
    &&& !s.nolimit ==> reps.len() <= 100_000
    &&& s.nolimit || reps.len() < 100_000 ==> every_group(s, of.by@, found, wide, reps)
    &&& of_each.len() == reps.len()
    &&& forall|j: int|
        0 <= j < reps.len() ==> scores(
            s,
            of,
            found,
            wide,
            is_partial(s, of.by@, found, wide, reps),
            reps[j],
            #[trigger] of_each[j],
        )
    &&& forall|j: int, k: int|
        0 <= j < k < reps.len() ==> !ranks_before(
            s,
            of,
            #[trigger] of_each[k],
            #[trigger] of_each[j],
        )
}

/// A row of a `top`: the keys, the score, and `rank`, its place from 1.
pub open spec fn top_row(
    s: Hunted,
    of: Top,
    found: Seq<Value>,
    wide: Flow,
    place: int,
    rep: int,
    score: Value,
    row: Row,
) -> bool {
    &&& forall|b: int|
        0 <= b < of.by@.len() ==> value_at(row.cols, (#[trigger] of.by@[b]).name@) == shown_key(
            s,
            found,
            wide,
            rep,
            of.by@[b],
        )
    &&& value_at(row.cols, of.score.column@) == score
    &&& value_at(row.cols, "rank"@) == Value::Int(place + 1)
    &&& forall|name: Text|
        seen(name) && !is_key(of.by@, name) && name != of.score.column@ && name != "rank"@
            ==> #[trigger] value_at(row.cols, name) is Missing
    &&& row.rank == score_rank(s, of, score)
}

/// Whether the rows of `after` are the first of a ranking, each at some place of it.
pub open spec fn rows_of_ranking(
    s: Hunted,
    of: Top,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
    of_each: Seq<Value>,
    which: Seq<int>,
    after: Seq<Row>,
) -> bool {
    &&& after.len() == if of.n < reps.len() {
        of.n as int
    } else {
        reps.len() as int
    }
    &&& is_order(which, after.len())
    &&& forall|i: int|
        0 <= i < after.len() ==> top_row(
            s,
            of,
            found,
            wide,
            which[i],
            reps[which[i]],
            of_each[which[i]],
            #[trigger] after[i],
        )
}

/// `top 10 count() by a`: "a group, the rows with the greatest score and their rank".
pub open spec fn topped(s: Hunted, of: Top, found: Seq<Value>, wide: Flow, after: Flow) -> bool {
    &&& after.ways == score_ways(s, of)
    &&& after.sorted
    &&& !after.events
    &&& !after.clock
    &&& exists|reps: Seq<int>, of_each: Seq<Value>, which: Seq<int>|
        {
            &&& ranking(s, of, found, wide, reps, of_each)
            &&& #[trigger] rows_of_ranking(s, of, found, wide, reps, of_each, which, after.rows)
        }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// What the definitions allow on tiny tables, and what they refuse.
mod checks {
    use super::*;

    /// "A group of no rows gives no row, also without by": no row may come of none.
    proof fn no_rows_no_row(s: Hunted, of: Group, found: Seq<Value>, wide: Flow, after: Flow)
        requires
            wide.rows.len() == 0,
            grouped(s, of, found, wide, after),
        ensures
            after.rows.len() == 0,
    {
        let (reps, mid) = choose|reps: Seq<int>, mid: Seq<Record>|
            {
                &&& #[trigger] rows_of_groups(s, of, found, wide, reps, mid, after.rows)
                &&& one_of_each(s, of.by@, found, wide, reps)
                &&& s.nolimit || reps.len() < 100_000 ==> every_group(s, of.by@, found, wide, reps)
            };
        assert(rows_of_groups(s, of, found, wide, reps, mid, after.rows));
        assert(reps.len() == after.rows.len());
        assert(one_of_each(s, of.by@, found, wide, reps));
        if after.rows.len() > 0 {
            let first = reps[0];
            assert(0 <= first < wide.rows.len());
        }
    }

    /// The row of the next check, before what comes after the aggregates.
    proof fn a_row_that_counts_two(s: Hunted, of: Group, found: Seq<Value>, wide: Flow, row: Record)
        requires
            of.by@.len() == 0,
            of.after@.len() == 0,
            of.aggs@.len() == 1,
            of.aggs@[0].gives is Count,
            of.aggs@[0].when@.len() == 0,
            of.names@.len() == 1,
            of.names@[0]@ == of.aggs@[0].column@,
            wide.rows.len() == 2,
            row == seq![(of.aggs@[0].column@, Value::Int(2))],
        ensures
            inner_row(s, of, found, wide, false, 0, row),
            outer_row(s, of, found, wide, row, row),
    {
        let agg = of.aggs@[0];
        let name = agg.column@;
        reveal_with_fuel(opentide_semantics::value::place, 2);
        assert(value_at(row, name) == Value::Int(2));
        assert forall|other: Text| other != name implies #[trigger] value_at(
            row,
            other,
        ) is Missing by {}
        let rows = seq![0int, 1int];
        assert(rows[0] == 0 && rows[1] == 1);
        assert(members(s, of.by@, agg.when@, found, wide, false, 0, rows));
        assert(gives(s, agg.gives, found, wide, rows, Value::Int(2)));
        assert(of_group(s, of.by@, agg, found, wide, false, 0, Value::Int(2)));
    }

    /// `group c = count()` of two rows may give the one row that counts 2.
    proof fn a_count_of_two_is_allowed(
        s: Hunted,
        of: Group,
        found: Seq<Value>,
        wide: Flow,
        after: Flow,
    )
        requires
            of.by@.len() == 0,
            of.after@.len() == 0,
            of.aggs@.len() == 1,
            of.aggs@[0].gives is Count,
            of.aggs@[0].when@.len() == 0,
            of.names@.len() == 1,
            of.names@[0]@ == of.aggs@[0].column@,
            wide.rows.len() == 2,
            after.rows.len() == 1,
            after.rows[0].cols == seq![(of.aggs@[0].column@, Value::Int(2))],
            after.rows[0].rank == Seq::<Value>::empty(),
            after.ways == Seq::<(Dir, Place)>::empty(),
            !after.sorted,
            !after.events,
            !after.clock,
        ensures
            grouped(s, of, found, wide, after),
    {
        let row = after.rows[0].cols;
        a_row_that_counts_two(s, of, found, wide, row);
        let reps = seq![0int];
        let mid = seq![row];
        assert(!is_partial(s, of.by@, found, wide, reps));
        assert(group_rank(s, of.by@, row) =~= Seq::<Value>::empty());
        assert(group_ways(of.by@) =~= Seq::<(Dir, Place)>::empty());
        assert(rows_of_groups(s, of, found, wide, reps, mid, after.rows));
        assert(one_of_each(s, of.by@, found, wide, reps));
        assert forall|i: int| 0 <= i < wide.rows.len() implies #[trigger] covered(
            s,
            of.by@,
            found,
            wide,
            reps,
            i,
        ) by {
            assert(together(s, of.by@, found, wide, i, reps[0]));
        }
    }

    /// `group c = count()` of two rows: one row, which counts 2 and not 3.
    proof fn two_rows_are_counted(s: Hunted, of: Group, found: Seq<Value>, wide: Flow, after: Flow)
        requires
            of.by@.len() == 0,
            of.after@.len() == 0,
            of.aggs@.len() == 1,
            of.aggs@[0].gives is Count,
            of.aggs@[0].when@.len() == 0,
            of.names@.len() == 1,
            of.names@[0]@ == of.aggs@[0].column@,
            wide.rows.len() == 2,
            after.rows.len() == 1,
            grouped(s, of, found, wide, after),
        ensures
            value_at(after.rows[0].cols, of.aggs@[0].column@) == Value::Int(2),
            value_at(after.rows[0].cols, of.aggs@[0].column@) != Value::Int(3),
    {
        let (reps, mid) = choose|reps: Seq<int>, mid: Seq<Record>|
            {
                &&& #[trigger] rows_of_groups(s, of, found, wide, reps, mid, after.rows)
                &&& one_of_each(s, of.by@, found, wide, reps)
                &&& s.nolimit || reps.len() < 100_000 ==> every_group(s, of.by@, found, wide, reps)
            };
        let agg = of.aggs@[0];
        let name = of.aggs@[0].column@;
        assert(inner_row(
            s,
            of,
            found,
            wide,
            is_partial(s, of.by@, found, wide, reps),
            reps[0],
            mid[0],
        ));
        assert(allowed(wide, of.aggs@[0]));
        let v = value_at(mid[0], name);
        assert(of_group(s, of.by@, agg, found, wide, false, reps[0], v));
        let rows = choose|rows: Seq<int>| #[trigger]
            members(s, of.by@, agg.when@, found, wide, false, reps[0], rows) && gives(
                s,
                agg.gives,
                found,
                wide,
                rows,
                v,
            );
        assert(reads_row(s, of.by@, agg.when@, found, wide, reps[0], 0));
        assert(reads_row(s, of.by@, agg.when@, found, wide, reps[0], 1));
        assert(rows.contains(0));
        assert(rows.contains(1));
        if rows.len() > 2 {
            assert(rows[0] != rows[1] && rows[1] != rows[2] && rows[0] != rows[2]);
            assert(0 <= rows[0] < 2 && 0 <= rows[1] < 2 && 0 <= rows[2] < 2);
        }
        assert(rows.len() == 2);
        assert(outer_row(s, of, found, wide, mid[0], after.rows[0].cols));
        assert(!is_set_after(of.after@, of.names@[0]@));
    }

    /// "0 where there is no value and NaN where one is a text".
    proof fn a_sum_of_a_text_is_nan(x: Part)
        requires
            !is_sure(x),
        ensures
            sum_of(x, seq![Value::Int(1), Value::Str("a"@)]) == nan(),
            sum_of(x, seq![Value::Missing]) == Value::Int(0),
    {
        let texts = seq![Value::Int(1), Value::Str("a"@)];
        assert(texts[1] is Str);
        let none = seq![Value::Missing];
        reveal_with_fuel(Seq::filter, 2);
        assert(numbers(none) =~= Seq::<Value>::empty());
        assert(!has_text(none));
    }

    /// `any` of a null and 7 is 7, and no null.
    proof fn any_passes_over_a_null()
        ensures
            any_of(seq![Value::Missing, Value::Int(7)], Value::Int(7)),
            !any_of(seq![Value::Missing, Value::Int(7)], Value::Missing),
    {
        let read = seq![Value::Missing, Value::Int(7)];
        assert(read[1] == Value::Int(7));
    }

    /// "rows with a null of either left out": of rows that all have one, nothing.
    proof fn min_by_leaves_nulls_out()
        ensures
            by_of(seq![Value::Int(1)], seq![Value::Missing], false, Value::Missing),
            !by_of(seq![Value::Int(1)], seq![Value::Missing], false, Value::Int(1)),
    {
    }

}

} // verus!
