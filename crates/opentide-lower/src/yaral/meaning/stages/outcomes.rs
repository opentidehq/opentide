//! `outcome`: what each aggregate is of the values of a group, and the outcome variables in turn.
//!
//! - "The outcome section operates on all events in a match window" (outcome syntax), on each of
//!   the joined rows: "there is a separate item in the aggregation for each combination of events"
//!   (known issues).
//! - "`count()` … returns a non-distinct count of possible values", "`array_distinct()` …
//!   Deduplication to produce a distinct list is applied first, then truncation", "truncated to a
//!   maximum of 25 random elements" in rules and dashboards and 1,000 in Search (outcome syntax).
//! - "Outcome variables must be defined before they can be referenced" (outcome syntax).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{mean, total, variance};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, extreme, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{RealFunction, fraction, real_call, real_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::starts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{OfOne, Over};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind, Line, Part, Query, Says, Sign};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::data::is_zero;
#[cfg(verus_keep_ghost)]
use super::events::{Ctx, Member, asked_at};
#[cfg(verus_keep_ghost)]
use super::given::value;
#[cfg(verus_keep_ghost)]
use super::reads::{is_table, named, parts_of, sharers_named, uses};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, Typing};

verus! {

/// Whether a function aggregates the rows of a group (outcome syntax; statistics in search;
/// functions, `window.*`).
pub open spec fn is_aggregate(name: Text) -> bool {
    name == "count"@ || name == "count_distinct"@ || name == "sum"@ || name == "avg"@ || name
        == "min"@ || name == "max"@ || name == "stddev"@ || name == "array"@ || name
        == "array_distinct"@ || name == "earliest"@ || name == "latest"@ || starts(name, "window."@)
}

/// The aggregates of an expression, each with where it is written.
pub open spec fn aggregates(part: Part) -> Seq<(ByteSpan, Call)>
    decreases part,
{
    match part.is {
        Kind::Call(call) => if is_aggregate(call.name@) {
            seq![(part.at, call)]
        } else {
            Seq::new(
                call.args@.len(),
                |i: int|
                    if 0 <= i < call.args@.len() {
                        match call.args@[i].value {
                            Some(v) => aggregates(v),
                            None => Seq::empty(),
                        }
                    } else {
                        Seq::empty()
                    },
            ).flatten()
        },
        Kind::And(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    aggregates(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Or(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    aggregates(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::If(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    aggregates(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Of(_, of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    aggregates(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Array(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    aggregates(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Not(of) => aggregates(*of),
        Kind::Minus(of) => aggregates(*of),
        Kind::Compare(a, _, b, _) => aggregates(*a) + aggregates(*b),
        Kind::In(a, _, _, _) => aggregates(*a),
        Kind::Math(first, rest) => aggregates(*first) + Seq::new(
            rest@.len(),
            |i: int|
                if 0 <= i < rest@.len() {
                    aggregates(rest@[i].1)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        _ => Seq::empty(),
    }
}

/// The aggregates of `outcome`.
pub open spec fn calls_of(query: Query) -> Seq<(ByteSpan, Call)> {
    parts_of(query.outcome@).map_values(|p: Part| aggregates(p)).flatten()
}

/// Whether `outcome` aggregates.
pub open spec fn is_aggregated(query: Query) -> bool {
    calls_of(query).len() > 0
}

/// The argument at a place, where it is written.
pub open spec fn argument(call: Call, n: int) -> Option<Part> {
    if 0 <= n < call.args@.len() {
        call.args@[n].value
    } else {
        None
    }
}

/// Whether a row has a value to aggregate. Where every event that an argument reads is absent, a
/// data table's row is not counted ("count matched rows", data tables), and whether an absent
/// event's field counts with its zero value is open (`absent_values`).
pub open spec fn counted(ctx: Ctx, m: Member, arg: Part) -> bool {
    let read = uses(arg, false).map_values(|u: super::reads::Use| u.var).to_set() + sharers_named(
        ctx.query,
        named(arg),
        ctx.query.events@.len() + 1,
    );
    let lacking = !read.is_empty() && forall|v: Text| #[trigger]
        read.contains(v) ==> !m.picks.contains_key(v);
    !lacking || (!(forall|v: Text| #[trigger] read.contains(v) ==> is_table(v)) && !second(
        ctx.base.env,
        "yaral:absent_values"@,
    ))
}

/// The value of an argument on each row of a group that has one; `*` counts every row.
pub open spec fn column(ctx: Ctx, members: Seq<Member>, arg: Option<Part>) -> Seq<Value> {
    match arg {
        Some(arg) => members.filter(|m: Member| counted(ctx, m, arg)).map_values(
            |m: Member| value(asked_at(ctx, m.picks, m.held), arg, 0),
        ),
        None => members.map_values(|m: Member| Value::Int(1)),
    }
}

/// The value of one argument beside that of another, on each row that has the second.
pub open spec fn pairs(ctx: Ctx, members: Seq<Member>, by: Part, of: Part) -> Seq<(Value, Value)> {
    members.filter(|m: Member| counted(ctx, m, of)).map_values(
        |m: Member|
            (
                value(asked_at(ctx, m.picks, m.held), by, 0),
                value(asked_at(ctx, m.picks, m.held), of, 0),
            ),
    )
}

/// A number as a float: the `window` functions of numbers return `FLOAT`.
pub open spec fn as_float(v: Value) -> Value {
    let (n, d) = fraction(v);
    real_value(n, d)
}

/// The values that are not zero, where a second argument says to ignore zeros.
pub open spec fn zeros_left_out(values: Seq<Value>, ignore: bool) -> Seq<Value> {
    if ignore {
        values.filter(|v: Value| !is_zero(v, Typing::Unknown))
    } else {
        values
    }
}

/// How `stddev` of the pages' word `over` and of one value are picked (`stdev_over`,
/// `stdev_one`).
pub open spec fn of_one(env: Env) -> OfOne {
    if second(env, "yaral:stdev_one"@) {
        OfOne::Missing
    } else {
        OfOne::Zero
    }
}

/// The square root of the variance.
pub open spec fn deviation(values: Seq<Value>, over: Over, one: OfOne) -> Value {
    match variance(values, over, one) {
        Value::Real(r) => real_call(RealFunction::Sqrt, Value::Real(r), Value::Real(r)),
        v => v,
    }
}

/// A time cut to whole microseconds: `earliest` and `latest` have "microsecond resolution".
pub open spec fn to_microseconds(v: Value) -> Value {
    match v {
        Value::Time(n) => Value::Time(n / 1_000 * 1_000),
        _ => v,
    }
}

/// Whether `v` is a list of `many` of some values, each taken once, in any order.
pub open spec fn is_picked(v: Value, from: Seq<Value>, many: nat) -> bool {
    exists|at: Seq<int>|
        {
            &&& #[trigger] at.len() == many
            &&& at.no_duplicates()
            &&& forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < from.len()
            &&& v == Value::List(at.map_values(|i: int| from[i]))
        }
}

/// The smaller of two counts.
pub open spec fn smaller(a: nat, b: nat) -> nat {
    if a < b {
        a
    } else {
        b
    }
}

/// How many elements an array keeps.
pub open spec fn cap(search: bool) -> nat {
    if search {
        1_000
    } else {
        25
    }
}

/// The values in the order of their keys.
pub open spec fn ascending(values: Seq<Value>) -> Seq<Value> {
    sorted(values, |a: Value, b: Value| keys(key(a), key(b)))
}

/// Whether `v` is a middle value: "If there are 2 median values, only 1 will be
/// non-deterministically chosen" (`window.median`), and 0 where none is left.
pub open spec fn is_median(v: Value, values: Seq<Value>) -> bool {
    let n = values.len();
    let order = ascending(values);
    if n == 0 {
        v == Value::Int(0)
    } else if n % 2 == 1 {
        v == as_float(order[n as int / 2])
    } else {
        v == as_float(order[n as int / 2 - 1]) || v == as_float(order[n as int / 2])
    }
}

/// Whether `v` is the value of a row whose sort value is the least, or the greatest: "a string
/// value derived from an event with the lowest correlated int value" (`window.first`).
pub open spec fn is_end(v: Value, rows: Seq<(Value, Value)>, greatest: bool) -> bool {
    exists|i: int|
        0 <= i < rows.len() && v == (#[trigger] rows[i]).1 && forall|j: int|
            0 <= j < rows.len() ==> {
                let stands = keys(key(rows[i].0), key((#[trigger] rows[j]).0));
                if greatest {
                    !(stands is Before)
                } else {
                    !(stands is After)
                }
            }
}

/// Whether `v` may be what an aggregate of the values gives. With no value a count, a sum and a
/// number are 0 and an array is empty.
pub open spec fn is_of(
    env: Env,
    search: bool,
    name: Text,
    values: Seq<Value>,
    ignore: bool,
    v: Value,
) -> bool {
    let none = values.len() == 0;
    let left = zeros_left_out(values, ignore);
    if name == "count"@ {
        v == Value::Int(values.len() as int)
    } else if name == "count_distinct"@ {
        v == Value::Int(different(values).len() as int)
    } else if name == "sum"@ {
        v == if none {
            Value::Int(0)
        } else {
            total(values)
        }
    } else if name == "avg"@ {
        v == if none {
            Value::Int(0)
        } else {
            mean(values)
        }
    } else if name == "min"@ || name == "max"@ {
        v == if none {
            Value::Int(0)
        } else {
            extreme(values, name == "max"@)
        }
    } else if name == "earliest"@ || name == "latest"@ {
        v == if none {
            Value::Time(0)
        } else {
            to_microseconds(extreme(values, name == "latest"@))
        }
    } else if name == "stddev"@ {
        v == if none {
            Value::Int(0)
        } else {
            deviation(
                values,
                if second(env, "yaral:stdev_over"@) {
                    Over::Population
                } else {
                    Over::Sample
                },
                of_one(env),
            )
        }
    } else if name == "array"@ {
        is_picked(v, values, smaller(values.len(), cap(search)))
    } else if name == "array_distinct"@ {
        is_picked(v, different(values), smaller(different(values).len(), cap(search)))
    } else if name == "window.avg"@ {
        v == if left.len() == 0 {
            Value::Int(0)
        } else {
            mean(left)
        }
    } else if name == "window.median"@ {
        is_median(v, left)
    } else if name == "window.range"@ {
        v == Value::List(
            if left.len() == 0 {
                seq![Value::Int(0), Value::Int(0)]
            } else {
                seq![as_float(extreme(left, false)), as_float(extreme(left, true))]
            },
        )
    } else if name == "window.stddev"@ {
        v == if none {
            Value::Int(0)
        } else {
            // "The examples of `window.stddev` are a sample's" (profile).
            deviation(values, Over::Sample, of_one(env))
        }
    } else if name == "window.variance"@ {
        v == if none {
            Value::Int(0)
        } else {
            variance(values, Over::Sample, of_one(env))
        }
    } else {
        // `window.mode`, which is not translated: the vendor's.
        true
    }
}

/// Whether `v` may be the value of an aggregate over the rows of a group.
pub open spec fn is_total(ctx: Ctx, members: Seq<Member>, call: Call, v: Value) -> bool {
    let name = call.name@;
    if name == "window.first"@ || name == "window.last"@ {
        match (argument(call, 0), argument(call, 1)) {
            (Some(by), Some(of)) => {
                let rows = pairs(ctx, members, by, of);
                rows.len() > 0 ==> is_end(v, rows, name == "window.last"@)
            },
            _ => true,
        }
    } else {
        let ignore = argument(call, 1) matches Some(flag) && flag.is == Kind::Bool(true);
        is_of(
            ctx.base.env,
            ctx.base.search,
            name,
            column(ctx, members, argument(call, 0)),
            ignore,
            v,
        )
    }
}

/// Whether `totals` has a value that each aggregate may have over a group.
pub open spec fn totals_fit(ctx: Ctx, members: Seq<Member>, totals: Map<ByteSpan, Value>) -> bool {
    let calls = calls_of(ctx.query);
    forall|i: int|
        0 <= i < calls.len() ==> totals.contains_key((#[trigger] calls[i]).0) && is_total(
            ctx,
            members,
            calls[i].1,
            totals[calls[i].0],
        )
}

/// The outcome variable that a line assigns, and its expression.
pub open spec fn assignment(line: Line) -> Option<(Text, Part)> {
    match line.says {
        Says::Part(part) => match part.is {
            Kind::Compare(a, Sign::Eq, b, _) => match a.is {
                Kind::Variable(x) => Some((x@, *b)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// What the variables hold after these lines of `outcome`, each read with those before it.
pub open spec fn assign_all(q: Asked, lines: Seq<Line>) -> Map<Text, Value>
    decreases lines.len(),
{
    if lines.len() == 0 {
        q.held
    } else {
        let before = assign_all(q, lines.drop_last());
        match assignment(lines.last()) {
            Some((x, expr)) => before.insert(x, value(Asked { held: before, ..q }, expr, 0)),
            None => before,
        }
    }
}

} // verus!
