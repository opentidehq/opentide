//! Aggregates (specs/mir.md, "Aggregates").
//!
//! Sums, means and spreads of numbers are exact, and become a `real` once, at
//! the end, so they do not depend on the order the values come in.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::exact::{RealFunction, real_function};
#[cfg(verus_keep_ghost)]
use crate::function::{different, extreme, present, sorted};
use crate::keys::*;
use crate::module::{Agg, Aggregate};
use crate::number::*;
use crate::value::*;
use crate::words::*;

verus! {

/// An aggregate, its terms by what they read.
pub ghost struct AggregateOf {
    /// As written.
    pub agg: Aggregate,
    /// What it reads of a row.
    pub of: Option<Reads>,
    /// Which rows.
    pub condition: Option<Says>,
    /// In which order.
    pub order: Option<Seq<By>>,
}

/// A value of `of`, and the row it was read from.
pub ghost struct Item {
    /// The value.
    pub value: Value,
    /// The row's number.
    pub row: int,
    /// What it is ordered by.
    pub place: Seq<Key>,
}

/// The sum of some fractions.
pub open spec fn sum(items: Seq<Value>) -> (int, int)
    decreases items.len(),
{
    if items.len() == 0 {
        (0, 1)
    } else {
        let ((n, d), (m, e)) = (sum(items.drop_last()), fraction(items.last()));
        (n * e + m * d, d * e)
    }
}

/// The sum of their squares.
pub open spec fn squares(items: Seq<Value>) -> (int, int)
    decreases items.len(),
{
    if items.len() == 0 {
        (0, 1)
    } else {
        let ((n, d), (m, e)) = (squares(items.drop_last()), fraction(items.last()));
        (n * (e * e) + m * m * d, d * (e * e))
    }
}

/// What the values of a sum or a mean are: they count only when they are all
/// of one sort.
pub ghost enum Sort {
    /// All `int`.
    Ints,
    /// Numbers, some `real`.
    Reals,
    /// Durations.
    Durations,
    /// Times.
    Times,
    /// Not one sort.
    Mixed,
}

/// Which it is.
pub open spec fn sort_of(items: Seq<Value>) -> Sort {
    if forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Int {
        Sort::Ints
    } else if forall|i: int| 0 <= i < items.len() ==> !clocked(#[trigger] items[i]) {
        Sort::Reals
    } else if forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Duration {
        Sort::Durations
    } else if forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Time {
        Sort::Times
    } else {
        Sort::Mixed
    }
}

/// The sum of the values; `missing` for times, which have none.
pub open spec fn total(items: Seq<Value>) -> Value {
    let (n, d) = sum(items);
    match sort_of(items) {
        Sort::Ints => int_value(n),
        Sort::Reals => real_value(n, d),
        Sort::Durations => duration(n),
        _ => Value::Missing,
    }
}

/// Their mean.
pub open spec fn mean(items: Seq<Value>) -> Value {
    let (n, d) = sum(items);
    let many = items.len() as int;
    match sort_of(items) {
        Sort::Ints | Sort::Reals => real_value(n, d * many),
        Sort::Durations => duration(down(n, many)),
        Sort::Times => time(down(n, many)),
        Sort::Mixed => Value::Missing,
    }
}

/// By how much they are divided for a variance: `n` or `n - 1`.
pub open spec fn degrees(items: Seq<Value>, over: Over) -> int {
    if over is Sample {
        items.len() - 1
    } else {
        items.len() as int
    }
}

/// Their exact variance as a fraction: the squares' mean less the mean's
/// square, over `n` or `n - 1`.
pub open spec fn exact_variance(items: Seq<Value>, over: Over) -> (int, int) {
    let ((n, d), (s, t)) = (sum(items), squares(items));
    let many = items.len() as int;
    (many * s * (d * d) - n * n * t, many * degrees(items, over) * t * (d * d))
}

/// Their variance; `of_one` where there is nothing to divide by.
pub open spec fn variance(items: Seq<Value>, over: Over, of_one: OfOne) -> Value {
    spread(items, over, of_one, |n: int, d: int| real_value(n, d))
}

/// Their standard deviation: "the root of the exact variance, which is not
/// rounded before".
pub open spec fn deviation(items: Seq<Value>, over: Over, of_one: OfOne) -> Value {
    spread(
        items,
        over,
        of_one,
        |n: int, d: int|
            match real_function(RealFunction::Sqrt, (n, d), (n, d)) {
                Some(r) => Value::Real(r),
                None => Value::Missing,
            },
    )
}

/// What is made of their variance; `of_one` where there is nothing to divide
/// by, and `missing` unless they are all numbers.
pub open spec fn spread(
    items: Seq<Value>,
    over: Over,
    of_one: OfOne,
    made: spec_fn(int, int) -> Value,
) -> Value {
    if degrees(items, over) == 0 {
        if of_one is Zero {
            Value::Int(0)
        } else {
            Value::Missing
        }
    } else {
        match sort_of(items) {
            Sort::Ints | Sort::Reals => {
                let (n, d) = exact_variance(items, over);
                made(n, d)
            },
            _ => Value::Missing,
        }
    }
}

/// The value below which p in a hundred of them lie, of values in order.
pub open spec fn percentile(items: Seq<Value>, p: Value, method: Method) -> Value {
    let (n, d) = fraction(p);
    let many = items.len() as int;
    if method is Nearest {
        let nth = -down(-(n * many), 100 * d) - 1;
        items[if nth < 0 {
            0
        } else if nth >= many {
            many - 1
        } else {
            nth
        }]
    } else {
        // Between the two values around the place `n (many - 1) / 100 d`.
        let (x, y) = (n * (many - 1), 100 * d);
        let low = down(x, y);
        let high = if low + 1 < many {
            low + 1
        } else {
            low
        };
        let ((a, b), (g, h)) = (fraction(items[low]), fraction(items[high]));
        let part = x - low * y;
        let (top, under) = (a * h * y + (g * b - a * h) * part, b * h * y);
        match sort_of(items) {
            Sort::Ints | Sort::Reals => real_value(top, under),
            Sort::Durations => duration(rounded(top, under, Half::Even)),
            Sort::Times => time(rounded(top, under, Half::Even)),
            Sort::Mixed => Value::Missing,
        }
    }
}

/// The values an aggregate reads of some rows, row by row as these stand.
pub open spec fn items_of(a: AggregateOf, table: Table, rows: Seq<int>, at: Scope) -> Fate<
    Seq<Item>,
> {
    each_row(
        rows.len(),
        |k: int|
            {
                let here = at.on(rows[k] as nat, table[rows[k]].row);
                match a.of {
                    None => Ok(Seq::empty()),
                    Some(of) => match of(here.part(0)) {
                        Err(stop) => Err(stop),
                        Ok(v) => {
                            // "A list counts as one value unless `\"elements\": \"each\"`."
                            let values = if a.agg.each {
                                listed(v)
                            } else {
                                seq![one(v)]
                            };
                            each_row(
                                values.len(),
                                |j: int|
                                    match a.order {
                                        None => Ok(
                                            seq![
                                                Item {
                                                    value: values[j],
                                                    row: rows[k],
                                                    place: Seq::empty(),
                                                },
                                            ],
                                        ),
                                        // "`{\"element\": \"value\"}` is the value itself."
                                        Some(order) => match place_of(
                                            order,
                                            here.element(j as nat, "value"@, values[j]),
                                        ) {
                                            Err(stop) => Err(stop),
                                            Ok(place) => Ok(
                                                seq![
                                                    Item { value: values[j], row: rows[k], place },
                                                ],
                                            ),
                                        },
                                    },
                            )
                        },
                    },
                }
            },
    )
}

/// Whether an aggregate reads the elements of lists as values of their own.
/// `first` and `last` read a row: "aggregates of one node with the same `order`
/// and `where` read the same row".
pub open spec fn by_element(a: Aggregate) -> bool {
    a.each && !(a.agg is First) && !(a.agg is Last)
}

/// Where the engine picks the order of the values an aggregate reads.
pub open spec fn values_site(a: Aggregate, at: Scope) -> Site {
    at.site.at(Crumb::Values(a.name))
}

/// The values an aggregate reads, in the order the engine picks: of the rows,
/// "the same throughout the node", or of the elements it takes out of their
/// lists, which no row holds together.
pub open spec fn items_in_turn(
    e: Env,
    a: AggregateOf,
    table: Table,
    rows: Seq<int>,
    at: Scope,
) -> Fate<Seq<Item>> {
    if by_element(a.agg) {
        match items_of(a, table, rows, at) {
            Err(stop) => Err(stop),
            Ok(items) => Ok(shuffled(e, values_site(a.agg, at), items)),
        }
    } else {
        items_of(a, table, in_picked_order(e, table, rows, at), at)
    }
}

/// The value "with no value to read"; `None` stands for the empty list.
pub open spec fn when_empty(a: Aggregate) -> Value {
    match a.empty {
        Some(v) => v,
        None => Value::List(Seq::empty()),
    }
}

/// An aggregate over some rows of a table, and how many values it read.
pub open spec fn exact(e: Env, a: AggregateOf, table: Table, rows: Seq<int>, at: Scope) -> Fate<
    (Value, nat),
> {
    match match a.condition {
        Some(says) => passing(says, table, rows, at.part(1)),
        None => Ok(rows),
    } {
        Err(stop) => Err(stop),
        Ok(rows) => if a.of is None {
            // "How many rows."
            Ok(
                (
                    if a.agg.agg is Count {
                        Value::Int(rows.len() as int)
                    } else {
                        Value::Missing
                    },
                    rows.len(),
                ),
            )
        } else {
            match items_in_turn(e, a, table, rows, at) {
                Err(stop) => Err(stop),
                Ok(items) => {
                    let items = match a.order {
                        Some(order) => sorted(
                            items,
                            |x: Item, y: Item| places(order, x.place, y.place, order.len()),
                        ),
                        None => items,
                    };
                    let every = items.map_values(|i: Item| i.value);
                    let read = present(every);
                    Ok((aggregated(e, a.agg, every, read), read.len()))
                },
            }
        },
    }
}

/// An aggregate's value: of `read`, the values in order without `missing`, or
/// of `every`, with it.
pub open spec fn aggregated(e: Env, a: Aggregate, every: Seq<Value>, read: Seq<Value>) -> Value {
    // What a sum, a mean or a spread is of.
    let sums = present(
        read.map_values(
            |v: Value|
                match operand(v) {
                    Some(v) => v,
                    None => Value::Missing,
                },
        ),
    );
    let or_empty = |items: Seq<Value>, v: Value|
        if items.len() == 0 {
            when_empty(a)
        } else {
            v
        };
    match a.agg {
        Agg::Count => Value::Int(read.len() as int),
        Agg::Distinct => Value::Int(different(read).len() as int),
        Agg::Sum => or_empty(sums, total(sums)),
        Agg::Avg => or_empty(sums, mean(sums)),
        Agg::Min => or_empty(read, extreme(read, false)),
        Agg::Max => or_empty(read, extreme(read, true)),
        Agg::Variance(over, of_one) => if sums.len() == 0 {
            Value::Missing
        } else {
            variance(sums, taken(e, over), taken(e, of_one))
        },
        Agg::Stdev(over, of_one) => if sums.len() == 0 {
            Value::Missing
        } else {
            deviation(sums, taken(e, over), taken(e, of_one))
        },
        Agg::Percentile(p, method) => if sums.len() == 0 {
            Value::Missing
        } else {
            percentile(sorted(sums, |x: Value, y: Value| keys(key(x), key(y))), p, taken(e, method))
        },
        // "Rows where `of` is `missing` are skipped, except by `first`, `last`,
        // `lag` and `lead` with `\"skip_missing\": false`."
        Agg::First | Agg::Last => {
            let from = if taken(e, a.skip_missing) {
                read
            } else {
                every
            };
            if from.len() == 0 {
                Value::Missing
            } else if a.agg is First {
                from[0]
            } else {
                from.last()
            }
        },
        // "A value the engine picks": the first in the order it picks.
        Agg::Any => if read.len() == 0 {
            Value::Missing
        } else {
            read[0]
        },
        Agg::List | Agg::Distincts => {
            let values = if a.agg is List {
                read
            } else {
                different(read)
            };
            let values = match taken_if(e, a.max) {
                Some(most) if most < values.len() => values.take(most as int),
                _ => values,
            };
            if values.len() == 0 {
                when_empty(a)
            } else {
                Value::List(values)
            }
        },
        _ => Value::Missing,
    }
}

/// What an engine gives for it. "The value is any that a guarantee allows, and
/// any at all without one": exact up to so many values, and only too low, or
/// too high, where the vendor says so.
pub open spec fn aggregate(e: Env, a: AggregateOf, table: Table, rows: Seq<int>, at: Scope) -> Fate<
    Value,
> {
    match exact(e, a, table, rows, at) {
        Err(stop) => Err(stop),
        Ok((v, many)) => match a.agg.estimate {
            None => Ok(v),
            Some(said) => {
                let given = (e.estimates)(at.site, v);
                let stands = keys(key(given), key(v));
                if (said.exact_up_to matches Some(n) && many <= n) || (said.low == Some(true)
                    && stands is After) || (said.low == Some(false) && stands is Before) {
                    Ok(v)
                } else {
                    Ok(given)
                }
            },
        },
    }
}

} // verus!
