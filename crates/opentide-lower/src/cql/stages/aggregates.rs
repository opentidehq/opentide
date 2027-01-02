//! What the aggregate functions mean, and the stages that group events for them.
//!
//! **An aggregate function** is given the events of one group, in their order, and
//! gives rows of fields: none, one or several. A row is an [`Event`] again. So
//! each function and each stage here is a relation `(q, before, …, after)`, and
//! any of them, with its parameters filled in, is a [`Function`] that `groupBy()`,
//! `[f, g]`, `bucket()`, `partition()` and the others take. A pipeline written
//! where a function goes (`{n>1 | count()}`) is a [`Function`] too.
//!
//! Each parameter left out in a query has its default here, under its own name.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{mean, total, variance};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{extreme, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, RealFunction, arithmetic, down, fraction, real_call, real_value,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{OfOne, Over};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- functions
/// An aggregate function, or a pipeline that stands where one goes: the events of
/// a group, and the rows it may give for them.
pub type Function = spec_fn(Events, Events) -> bool;

/// A function gives these rows for these events.
pub open spec fn gives(of: Function, events: Events, rows: Events) -> bool {
    of(events, rows)
}

/// The names a function writes unless `as` says another, each from its page.
pub open spec fn count_as() -> Text {
    "_count"@
}

/// (functions-sum)
pub open spec fn sum_as() -> Text {
    "_sum"@
}

/// (functions-avg)
pub open spec fn avg_as() -> Text {
    "_avg"@
}

/// (functions-min)
pub open spec fn min_as() -> Text {
    "_min"@
}

/// (functions-max)
pub open spec fn max_as() -> Text {
    "_max"@
}

/// (functions-range)
pub open spec fn range_as() -> Text {
    "_range"@
}

/// (functions-stddev)
pub open spec fn std_dev_as() -> Text {
    "_stddev"@
}

/// (functions-percentage)
pub open spec fn percentage_as() -> Text {
    "_percentage"@
}

/// (functions-array-union)
pub open spec fn union_as() -> Text {
    "_union"@
}

/// (functions-array-intersection)
pub open spec fn intersection_as() -> Text {
    "_intersection"@
}

/// (functions-array-reducecolumn)
pub open spec fn reduce_column_as() -> Text {
    "_reduceColumn"@
}

/// A row without a field.
pub open spec fn nothing() -> Event {
    |name: Text| Value::Missing
}

/// A row with no field.
pub open spec fn bare(row: Event) -> bool {
    forall|name: Text| !there(#[trigger] row(name))
}

/// The row holds `x` under `name`, as a number or a text the same as it, and no
/// other field. A `Missing` x is no field.
pub open spec fn shows(row: Event, name: Text, x: Value) -> bool {
    &&& forall|n: Text| n != name ==> !there(#[trigger] row(n))
    &&& key(row(name)) == key(x)
}

/// "Zero or One Event": where there is nothing to give, no row or an empty one.
pub open spec fn none_given(after: Events) -> bool {
    after.len() == 0 || (after.len() == 1 && bare(after[0]))
}

/// The one row of a function that gives `x`. For no event at all, "Whether a count
/// of no events gives a row with 0 or no row is not stated" (profile,
/// `empty_aggregate`: a row, or none). A function that has no value gives none,
/// also of no events: "if no events have the field, the function returns nothing"
/// (functions-min).
pub open spec fn gives_one(q: Asked, before: Events, name: Text, x: Value, after: Events) -> bool {
    if before.len() == 0 && second(q.env, "cql:empty_aggregate"@) {
        after.len() == 0
    } else if x is Missing {
        none_given(after)
    } else {
        after.len() == 1 && shows(after[0], name, x)
    }
}

/// What each event has in a field.
pub open spec fn held_by(field: Text) -> spec_fn(Event) -> Value {
    |e: Event| e(field)
}

/// Whether there is a value.
pub open spec fn given_values() -> spec_fn(Value) -> bool {
    |v: Value| there(v)
}

/// The values of a field, of the events that have it.
pub open spec fn values(before: Events, field: Text) -> Seq<Value> {
    before.map_values(held_by(field)).filter(given_values())
}

/// "When a field doesn't exist on an event, or if the field on an event isn't a
/// number … the value will not be counted" (functions-avg).
pub open spec fn numbers_of(before: Events, field: Text) -> Seq<Value> {
    before.map_values(|e: Event| number_of(e(field))).filter(|v: Value| there(v))
}

/// Some event has this text in the field.
pub open spec fn held(before: Events, field: Text, t: Text) -> bool {
    exists|k: int|
        0 <= k < before.len() && there((#[trigger] before[k])(field)) && text_of(before[k](field))
            == t
}

/// The texts that some event has in the field.
pub open spec fn held_in(before: Events, field: Text) -> spec_fn(Text) -> bool {
    |t: Text| held(before, field, t)
}

/// These are the texts that `holds`, each once, in some order.
pub open spec fn listing(d: Seq<Text>, holds: spec_fn(Text) -> bool) -> bool {
    &&& d.no_duplicates()
    &&& forall|t: Text| d.contains(t) <==> #[trigger] holds(t)
}

/// "Counts the number of events" (functions-count): of all, or of those with the
/// field. "For distinct values, estimates may be given": no page bounds the error.
pub open spec fn count(
    q: Asked,
    before: Events,
    field: Option<Text>,
    distinct: bool,
    name: Text,
    after: Events,
) -> bool {
    exists|x: Value| #[trigger]
        counted(q, before, field, distinct, x) && gives_one(q, before, name, x, after)
}

/// What a count may say.
pub open spec fn counted(
    q: Asked,
    before: Events,
    field: Option<Text>,
    distinct: bool,
    x: Value,
) -> bool {
    match field {
        None => x == Value::Int(before.len() as int),
        Some(f) => if !distinct {
            x == Value::Int(values(before, f).len() as int)
        } else {
            exists|d: Seq<Text>| #[trigger]
                listing(d, held_in(before, f)) && estimated(q, d.len(), x)
        },
    }
}

/// The number, or what the search's estimate may make of it.
pub open spec fn estimated(q: Asked, n: nat, x: Value) -> bool {
    x == Value::Int(n as int) || exists|site: opentide_semantics::env::Site| #[trigger]
        (q.env.estimates)(site, Value::Int(n as int)) == x
}

/// 2^53: a double holds every whole number no larger than this, in size.
pub open spec fn exact_limit() -> int {
    9007199254740992
}

/// The whole numbers above zero among some values.
pub open spec fn above_zero(xs: Seq<Value>) -> Seq<Value> {
    xs.filter(|v: Value| v matches Value::Int(n) && n > 0)
}

/// The whole numbers below zero among some values.
pub open spec fn below_zero(xs: Seq<Value>) -> Seq<Value> {
    xs.filter(|v: Value| v matches Value::Int(n) && n < 0)
}

/// Whether every value is a whole number and every sum of some of them, added in any
/// order, stays within ±2^53: the sums of those above and below zero bound each one.
/// A double adds such numbers exactly.
pub open spec fn exact_sums(xs: Seq<Value>) -> bool {
    &&& forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Int
    &&& opentide_semantics::aggregate::sum(above_zero(xs)).0 <= exact_limit()
    &&& opentide_semantics::aggregate::sum(below_zero(xs)).0 >= -exact_limit()
}

/// What a sum of numbers may be. No page says how LogScale adds them, nor how it rounds
/// (decision 6 of #5245): where all are whole and every sum of them stays within ±2^53,
/// any way of adding them gives the exact sum, the one answer. Elsewhere the exact sum
/// rounded once, or another double that adding them one by one in some order makes. Where
/// the values are past 2^1022 in all, no value too: adding them in some order may leave
/// the range of a double, and no page says what is given then. Whole numbers whose sum is
/// past 64 bits have one too: the page names no limit (#6033).
pub open spec fn summed(xs: Seq<Value>, x: Value) -> bool {
    ||| x == total(xs) && !(x is Missing && whole_numbers(xs))
    ||| !exact_sums(xs) && (x is Real || (x is Missing && past_doubles(xs)))
}

/// Whether all of some values are whole numbers.
pub open spec fn whole_numbers(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Int
}

/// How far the numbers are from 0 in all, in units of 2^-1074.
pub open spec fn magnitude(xs: Seq<Value>) -> int
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        let units = match xs.last() {
            Value::Int(n) => n * two_to(1074),
            Value::Real(r) => scaled(r),
            _ => 0,
        };
        magnitude(xs.drop_last()) + if units < 0 {
            -units
        } else {
            units
        }
    }
}

/// Whether the numbers are past 2^1022 in all.
pub open spec fn past_doubles(xs: Seq<Value>) -> bool {
    magnitude(xs) >= two_to(2096)
}

/// What a mean of numbers may be: the exact sum divided once is the one answer where the
/// sum is exact ([`summed`]); elsewhere it, or another double.
pub open spec fn averaged(xs: Seq<Value>, x: Value) -> bool {
    x == mean(xs) || (!exact_sums(xs) && x is Real)
}

/// "Calculates the sum for a field" (functions-sum), as [`summed`] says. "The page
/// of sum() says nothing of events that all lack the field" (profile, `sum_empty`:
/// 0, or no value).
pub open spec fn sum(q: Asked, before: Events, field: Text, name: Text, after: Events) -> bool {
    let xs = numbers_of(before, field);
    if xs.len() > 0 {
        exists|x: Value| #[trigger] summed(xs, x) && gives_one(q, before, name, x, after)
    } else if second(q.env, "cql:sum_empty"@) {
        gives_one(q, before, name, Value::Missing, after)
    } else {
        gives_one(q, before, name, Value::Int(0), after)
    }
}

/// "Calculates the average for a field" (functions-avg), as [`averaged`] says.
pub open spec fn avg(q: Asked, before: Events, field: Text, name: Text, after: Events) -> bool {
    let xs = numbers_of(before, field);
    if xs.len() > 0 {
        exists|x: Value| #[trigger] averaged(xs, x) && gives_one(q, before, name, x, after)
    } else {
        gives_one(q, before, name, Value::Missing, after)
    }
}

/// "Finds the smallest number for the specified field" (functions-min).
pub open spec fn min(q: Asked, before: Events, field: Text, name: Text, after: Events) -> bool {
    gives_one(q, before, name, extreme(numbers_of(before, field), false), after)
}

/// "Finds the largest number for the specified field" (functions-max).
pub open spec fn max(q: Asked, before: Events, field: Text, name: Text, after: Events) -> bool {
    gives_one(q, before, name, extreme(numbers_of(before, field), true), after)
}

/// "The difference between maximum and minimum" (functions-range).
pub open spec fn range(q: Asked, before: Events, field: Text, name: Text, after: Events) -> bool {
    let xs = numbers_of(before, field);
    let x = if xs.len() > 0 {
        arithmetic(Operation::Subtract, extreme(xs, true), extreme(xs, false))
    } else {
        Value::Missing
    };
    gives_one(q, before, name, x, after)
}

/// "Calculates the standard deviation for a field" (functions-stddev).
/// Of a sample or of all (`stdev_over`), and what one value gives (`stdev_one`),
/// are open: the first candidate is `sample`, and no value.
pub open spec fn std_dev(q: Asked, before: Events, field: Text, name: Text, after: Events) -> bool {
    let xs = numbers_of(before, field);
    let over = if second(q.env, "cql:stdev_over"@) {
        Over::Population
    } else {
        Over::Sample
    };
    let one = if second(q.env, "cql:stdev_one"@) {
        OfOne::Zero
    } else {
        OfOne::Missing
    };
    let x = if xs.len() == 0 {
        Value::Missing
    } else {
        match variance(xs, over, one) {
            Value::Real(r) => real_call(RealFunction::Sqrt, Value::Real(r), Value::Real(r)),
            v => v,
        }
    };
    gives_one(q, before, name, x, after)
}

/// "accuracy … default 0.01", as a fraction (functions-percentile).
pub open spec fn accuracy_default() -> (int, int) {
    (1, 100)
}

/// "[50, 75, 99]": the percentiles when none are asked for (functions-percentile).
pub open spec fn percentiles_default() -> Seq<(Text, (int, int))> {
    seq![("50"@, (50, 1)), ("75"@, (75, 1)), ("99"@, (99, 1))]
}

/// "Fields are named like by prepending _ to the values specified"; `as` is a
/// "Prefix of output fields" (functions-percentile).
pub open spec fn percentile_name(prefix: Text, written: Text) -> Text {
    prefix + seq!['_'] + written
}

/// The order of values as numbers.
pub open spec fn by_size() -> spec_fn(Value, Value) -> Order {
    |a: Value, b: Value| keys(key(a), key(b))
}

/// `v` is within the relative error of the values at the rank `p` in a hundred:
/// "any value between 25 and 50" for the 50th of 12, 25, 50 and 99, and
/// "accuracy … intended as a relative error tolerance" (functions-percentile).
/// "The function only works on non-negative input values": with a negative one
/// nothing is said.
pub open spec fn near_rank(xs: Seq<Value>, p: (int, int), accuracy: (int, int), v: Value) -> bool {
    let s = sorted(xs, by_size());
    let (top, under) = (p.0 * (xs.len() - 1), p.1 * 100);
    let (a, b) = fraction(s[down(top, under)]);
    let (c, d) = fraction(s[down(top + under - 1, under)]);
    let (x, y) = fraction(v);
    let (e, f) = accuracy;
    &&& v is Int || v is Real
    &&& (exists|i: int| 0 <= i < xs.len() && fraction(#[trigger] xs[i]).0 < 0) || (x * b * f >= a
        * (f - e) * y && x * d * f <= c * (f + e) * y)
}

/// "Estimates percentiles over a given collection of numbers": "one event with a
/// field for each of the percentiles". Each is near its rank; which rank rule
/// (`percentile_method`) is inside that. `wanted` has each percentile as written
/// and as a fraction.
pub open spec fn percentile(
    q: Asked,
    before: Events,
    field: Text,
    wanted: Seq<(Text, (int, int))>,
    accuracy: (int, int),
    prefix: Text,
    after: Events,
) -> bool {
    let xs = numbers_of(before, field);
    if xs.len() == 0 {
        gives_one(q, before, prefix, Value::Missing, after)
    } else {
        &&& after.len() == 1
        &&& forall|i: int|
            0 <= i < wanted.len() ==> near_rank(
                xs,
                (#[trigger] wanted[i]).1,
                accuracy,
                after[0](percentile_name(prefix, wanted[i].0)),
            )
        &&& forall|n: Text| #[trigger]
            there(after[0](n)) ==> exists|i: int|
                0 <= i < wanted.len() && n == percentile_name(prefix, (#[trigger] wanted[i]).0)
    }
}

/// "limit … Minimum 1", 2000 by default (functions-collect).
pub open spec fn collect_limit_default() -> nat {
    2000
}

/// "Separator used when concatenating values", "\n" (functions-collect).
pub open spec fn separator_default() -> Text {
    seq!['\n']
}

/// "1 MiB for all other contexts": the values may be more than fit.
pub open spec fn over_memory(before: Events, field: Text) -> bool {
    exists|d: Seq<Text>| #[trigger]
        listing(d, held_in(before, field)) && d.flatten().len() > 1048576
}

/// What is kept of a field: different values, "in no specific order", as many as
/// `limit` allows; fewer only when "either limitation" (memory) is passed.
pub open spec fn collected(before: Events, field: Text, limit: nat, kept: Seq<Text>) -> bool {
    &&& kept.no_duplicates()
    &&& kept.len() <= limit
    &&& forall|i: int| 0 <= i < kept.len() ==> held(before, field, #[trigger] kept[i])
    &&& kept.len() < limit && !over_memory(before, field) ==> forall|t: Text| #[trigger]
        held(before, field, t) ==> kept.contains(t)
}

/// The texts with the separator between them.
pub open spec fn joined(parts: Seq<Text>, separator: Text) -> Text {
    Seq::new(
        parts.len(),
        |i: int|
            if i == 0 {
                parts[i]
            } else {
                separator + parts[i]
            },
    ).flatten()
}

/// A field of the one row: the values put together, or no field for none.
pub open spec fn together(kept: Seq<Text>, separator: Text) -> Value {
    if kept.len() == 0 {
        Value::Missing
    } else {
        Value::Str(joined(kept, separator))
    }
}

/// "Collects a set of values from one or more fields", each under its own name, as
/// "a concatenated string, or as multiple rows with individual values"
/// (functions-collect). With several fields no page says which values share a row.
pub open spec fn collect(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    limit: nat,
    separator: Text,
    multival: bool,
    after: Events,
) -> bool {
    exists|kept: Seq<Seq<Text>>| #[trigger]
        collect_kept(before, fields, limit, kept) && if multival {
            if forall|f: int| 0 <= f < kept.len() ==> (#[trigger] kept[f]).len() == 0 {
                gives_one(q, before, fields[0], Value::Missing, after)
            } else {
                &&& after.len() == 1
                &&& forall|f: int|
                    0 <= f < fields.len() ==> after[0](#[trigger] fields[f]) == together(
                        kept[f],
                        separator,
                    )
                &&& forall|n: Text| !fields.contains(n) ==> !there(#[trigger] after[0](n))
            }
        } else {
            single_values(fields, kept, after)
        }
}

/// The values kept, of each field.
pub open spec fn collect_kept(
    before: Events,
    fields: Seq<Text>,
    limit: nat,
    kept: Seq<Seq<Text>>,
) -> bool {
    &&& kept.len() == fields.len()
    &&& forall|f: int|
        0 <= f < fields.len() ==> collected(before, #[trigger] fields[f], limit, kept[f])
}

/// The rows of `multival=false`.
pub open spec fn single_values(fields: Seq<Text>, kept: Seq<Seq<Text>>, after: Events) -> bool {
    // every value is in a row
    &&& forall|f: int, i: int|
        0 <= f < fields.len() && 0 <= i < kept[f].len() ==> exists|r: int|
            0 <= r < after.len() && (#[trigger] after[r])(fields[f]) == Value::Str(
                #[trigger] kept[f][i],
            )
        // a row holds only values kept, and at least one
    &&& forall|r: int, n: Text|
        0 <= r < after.len() && there(#[trigger] after[r](n)) ==> exists|f: int, i: int|
            0 <= f < fields.len() && 0 <= i < kept[f].len() && n == #[trigger] fields[f]
                && after[r](n) == Value::Str(#[trigger] kept[f][i])
    &&& forall|r: int| 0 <= r < after.len() ==> !bare(#[trigger] after[r])
    &&& fields.len() == 1 ==> after.len() == kept[0].len()
}

/// The event's time in milliseconds: "`@timestamp` is the event's time" (profile).
pub open spec fn millis(e: Event, field: Text) -> int {
    let (n, d) = fraction(number_of(e(field)));
    down(n, d)
}

/// The event has that time.
pub open spec fn timed(e: Event, field: Text) -> bool {
    there(number_of(e(field)))
}

/// Whether `a` is the more recent.
pub open spec fn newer(a: Event, b: Event) -> bool {
    &&& timed(a, "@timestamp"@)
    &&& timed(b, "@timestamp"@)
    &&& millis(a, "@timestamp"@) > millis(b, "@timestamp"@)
}

/// The field of event `i` is that of the most recent event that has it.
pub open spec fn latest_has(before: Events, field: Text, i: int) -> bool {
    &&& 0 <= i < before.len()
    &&& there(before[i](field))
    &&& forall|j: int|
        0 <= j < before.len() && there((#[trigger] before[j])(field)) ==> !newer(
            before[j],
            before[i],
        )
}

/// "For each field it will keep the field value of the most recent event with that
/// field" (functions-selectlast).
pub open spec fn select_last(q: Asked, before: Events, fields: Seq<Text>, after: Events) -> bool {
    if forall|f: int, k: int|
        0 <= f < fields.len() && 0 <= k < before.len() ==> !there(
            (#[trigger] before[k])(#[trigger] fields[f]),
        ) {
        gives_one(q, before, fields[0], Value::Missing, after)
    } else {
        &&& after.len() == 1
        &&& forall|n: Text| last_value(before, fields, n, #[trigger] after[0](n))
    }
}

/// What the row of `selectLast()` has under `n`.
pub open spec fn last_value(before: Events, fields: Seq<Text>, n: Text, v: Value) -> bool {
    if fields.contains(n) && (exists|k: int|
        0 <= k < before.len() && there((#[trigger] before[k])(n))) {
        exists|i: int| #[trigger] latest_has(before, n, i) && v == before[i](n)
    } else {
        !there(v)
    }
}

/// An event that may be picked: its field is a number; and, where `narrow`, it has
/// every field asked for.
pub open spec fn picks(e: Event, field: Text, include: Seq<Text>, narrow: bool) -> bool {
    &&& there(number_of(e(field)))
    &&& narrow ==> forall|f: int| 0 <= f < include.len() ==> there(e(#[trigger] include[f]))
}

/// No event that may be picked has a greater (or lesser) number than event `i`.
pub open spec fn extreme_event(
    before: Events,
    field: Text,
    include: Seq<Text>,
    narrow: bool,
    greatest: bool,
    i: int,
) -> bool {
    &&& 0 <= i < before.len()
    &&& picks(before[i], field, include, narrow)
    &&& forall|j: int|
        0 <= j < before.len() && picks(#[trigger] before[j], field, include, narrow) ==> keys(
            key(number_of(before[j](field))),
            key(number_of(before[i](field))),
        ) != if greatest {
            Order::After
        } else {
            Order::Before
        }
}

/// `selectFromMax()` (`greatest`) and `selectFromMin()`: "returns selected fields
/// from that event"; with a tie "one of those events randomly". The page also says
/// of an example that the event "also contains the specified field" of `include`,
/// and nowhere else: both picks are allowed (`narrow`).
pub open spec fn select_from(
    q: Asked,
    before: Events,
    field: Text,
    include: Seq<Text>,
    greatest: bool,
    after: Events,
) -> bool {
    exists|narrow: bool| #[trigger] selected(q, before, field, include, narrow, greatest, after)
}

/// The same, by one of the two readings.
pub open spec fn selected(
    q: Asked,
    before: Events,
    field: Text,
    include: Seq<Text>,
    narrow: bool,
    greatest: bool,
    after: Events,
) -> bool {
    if forall|k: int|
        0 <= k < before.len() ==> !picks(#[trigger] before[k], field, include, narrow) {
        gives_one(q, before, field, Value::Missing, after)
    } else {
        &&& after.len() == 1
        &&& exists|i: int| #[trigger]
            extreme_event(before, field, include, narrow, greatest, i) && forall|n: Text|
             #[trigger]
                after[0](n) == if include.contains(n) {
                    before[i](n)
                } else {
                    Value::Missing
                }
    }
}

/// "If there is a gap in the array, the function assumes it is the end of the array"
/// (functions-array-length): the event has its elements below `n`.
pub open spec fn reaches(e: Event, array: Text, n: nat) -> bool {
    forall|j: nat| j < n ==> there(e(#[trigger] nth(array, j)))
}

/// The array of the event has `n` elements.
pub open spec fn ends_at(e: Event, array: Text, n: nat) -> bool {
    reaches(e, array, n) && !there(e(nth(array, n)))
}

/// How many elements the array of an event has.
pub open spec fn length_of(e: Event, array: Text) -> nat {
    choose|n: nat| ends_at(e, array, n)
}

/// The array of the event has an element of this text.
pub open spec fn array_holds(e: Event, array: Text, t: Text) -> bool {
    exists|i: nat| reaches(e, array, i + 1) && text_of(e(#[trigger] nth(array, i))) == t
}

/// The row is the array `name` with these elements, and nothing else.
pub open spec fn array_shows(row: Event, name: Text, elements: Seq<Value>) -> bool {
    &&& forall|i: int|
        0 <= i < elements.len() ==> row(#[trigger] nth(name, i as nat)) == elements[i]
    &&& forall|n: Text| #[trigger]
        there(row(n)) ==> exists|i: int|
            0 <= i < elements.len() && n == #[trigger] nth(name, i as nat)
}

/// The one row of an array of different texts, in any order.
pub open spec fn texts_given(
    q: Asked,
    before: Events,
    d: Seq<Text>,
    name: Text,
    after: Events,
) -> bool {
    if d.len() == 0 {
        gives_one(q, before, name, Value::Missing, after)
    } else {
        after.len() == 1 && array_shows(after[0], name, d.map_values(|t: Text| Value::Str(t)))
    }
}

/// "The values that occur in any of the events … The output order of the values is
/// not defined. If no arrays are found, the output is empty" (functions-array-union).
pub open spec fn array_union(
    q: Asked,
    before: Events,
    array: Text,
    name: Text,
    after: Events,
) -> bool {
    exists|d: Seq<Text>| #[trigger]
        listing(d, in_any(before, array)) && texts_given(q, before, d, name, after)
}

/// The texts that the array of some event has.
pub open spec fn in_any(before: Events, array: Text) -> spec_fn(Text) -> bool {
    |t: Text| exists|k: int| 0 <= k < before.len() && array_holds(#[trigger] before[k], array, t)
}

/// In the array of some event, and of each event that counts: "Empty arrays are
/// ignored", and whether an event without the array counts is open
/// (`intersection_missing`: it does not, or it does).
pub open spec fn in_every(q: Asked, before: Events, array: Text, t: Text) -> bool {
    &&& exists|k: int| 0 <= k < before.len() && array_holds(#[trigger] before[k], array, t)
    &&& forall|k: int|
        0 <= k < before.len() && (reaches(#[trigger] before[k], array, 1) || second(
            q.env,
            "cql:intersection_missing"@,
        )) ==> array_holds(before[k], array, t)
}

/// "The values that occur in all events" (functions-array-intersection).
pub open spec fn array_intersection(
    q: Asked,
    before: Events,
    array: Text,
    name: Text,
    after: Events,
) -> bool {
    exists|d: Seq<Text>| #[trigger]
        listing(d, in_all(q, before, array)) && texts_given(q, before, d, name, after)
}

/// The texts that are in every array that counts.
pub open spec fn in_all(q: Asked, before: Events, array: Text) -> spec_fn(Text) -> bool {
    |t: Text| in_every(q, before, array, t)
}

/// The events that have element `i`, with it in the field `var`.
pub open spec fn column(before: Events, array: Text, var: Text, i: nat) -> Events {
    before.filter(|e: Event| reaches(e, array, i + 1)).map_values(
        |e: Event| set(e, var, e(nth(array, i))),
    )
}

/// What the function gives for each column, up to the longest array.
pub open spec fn columns(
    before: Events,
    array: Text,
    var: Text,
    of: Function,
    given: Seq<Events>,
) -> bool {
    &&& forall|i: int|
        0 <= i < given.len() ==> (#[trigger] given[i]).len() <= 1 && column(
            before,
            array,
            var,
            i as nat,
        ).len() > 0 && gives(of, column(before, array, var, i as nat), given[i])
    &&& column(before, array, var, given.len()).len() == 0
}

/// "An aggregate value for each array element with the same index"
/// (functions-array-reducecolumn). `result` is the field that the function writes.
/// A function of several rows is not said here.
pub open spec fn array_reduce_column(
    q: Asked,
    before: Events,
    array: Text,
    var: Text,
    of: Function,
    result: Text,
    name: Text,
    after: Events,
) -> bool {
    exists|given: Seq<Events>| #[trigger]
        columns(before, array, var, of, given) && if given.len() == 0 {
            gives_one(q, before, name, Value::Missing, after)
        } else {
            after.len() == 1 && array_shows(
                after[0],
                name,
                Seq::new(
                    given.len(),
                    |i: int|
                        if given[i].len() == 1 {
                            given[i][0](result)
                        } else {
                            Value::Missing
                        },
                ),
            )
        }
}

/// One event for each element of an event's array, with it in the field `var`.
pub open spec fn elements_of(e: Event, array: Text, var: Text) -> Events {
    Seq::new(length_of(e, array), |i: int| set(e, var, e(nth(array, i as nat))))
}

/// "The function applies to all the values across multiple events", as
/// "split(array) | function(array)" (functions-array-reduceall).
pub open spec fn array_reduce_all(
    q: Asked,
    before: Events,
    array: Text,
    var: Text,
    of: Function,
    after: Events,
) -> bool {
    gives(of, before.map_values(|e: Event| elements_of(e, array, var)).flatten(), after)
}

/// "The proportion of events that match … a floating-point number between 0 and
/// 100" (functions-percentage): the share, then times 100, as the page's
/// 16.666666666666664 is. With no event, the open value `percentage_of_none`.
pub open spec fn percentage(
    q: Asked,
    before: Events,
    condition: spec_fn(Event) -> bool,
    name: Text,
    after: Events,
) -> bool {
    if before.len() > 0 {
        let share = real_value(before.filter(condition).len() as int, before.len() as int);
        after.len() == 1 && shows(
            after[0],
            name,
            arithmetic(Operation::Multiply, share, Value::Int(100)),
        )
    } else {
        let x = (q.env.opened)("cql:percentage_of_none"@).value;
        if x is Missing {
            none_given(after)
        } else {
            after.len() == 1 && shows(after[0], name, x)
        }
    }
}

// ------------------------------------------------------- several functions
/// Every field of the row comes from a part, and is one with that field of each
/// part that has it. No row can be so for parts that differ: "it is an error if a
/// field is present in multiple outputs with conflicting values"
/// (functions-stats).
pub open spec fn combined(parts: Seq<Event>, row: Event) -> bool {
    &&& forall|n: Text| #[trigger]
        there(row(n)) ==> exists|i: int| 0 <= i < parts.len() && row(n) == (#[trigger] parts[i])(n)
    &&& forall|i: int, n: Text|
        0 <= i < parts.len() && there(#[trigger] parts[i](n)) ==> same(row(n), parts[i](n))
}

/// "If any of the subaggregators outputs zero rows, it is taken as it is
/// outputting a single empty row" (functions-stats).
pub open spec fn filled(rows: Events) -> Events {
    if rows.len() == 0 {
        seq![nothing()]
    } else {
        rows
    }
}

/// A row chosen of each function's rows.
pub open spec fn choice(results: Seq<Events>, p: Seq<int>) -> bool {
    &&& p.len() == results.len()
    &&& forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] < filled(results[i]).len()
}

/// The rows chosen.
pub open spec fn chosen(results: Seq<Events>, p: Seq<int>) -> Seq<Event> {
    Seq::new(results.len(), |i: int| filled(results[i])[p[i]])
}

/// The Cartesian product: a row for each choice, in some order.
pub open spec fn product(results: Seq<Events>, choices: Seq<Seq<int>>, after: Events) -> bool {
    &&& choices.len() == after.len()
    &&& forall|r: int|
        0 <= r < after.len() ==> choice(results, #[trigger] choices[r]) && combined(
            chosen(results, choices[r]),
            after[r],
        )
    &&& choices.no_duplicates()
    &&& forall|p: Seq<int>| #[trigger] choice(results, p) ==> choices.contains(p)
}

/// `stats()` and `[f, g]`: "the total output is the Cartesian product of all of
/// the subaggregators' outputs" (functions-stats). Of one function the page also says
/// that "stats(function=count())" "is equivalent to just count()", which differs from
/// the product only where the function gives no row: both are allowed.
pub open spec fn stats(q: Asked, before: Events, of: Seq<Function>, after: Events) -> bool {
    ||| exists|results: Seq<Events>, choices: Seq<Seq<int>>| #[trigger]
        answered(before, of, results) && #[trigger] product(results, choices, after)
    ||| of.len() == 1 && gives(of[0], before, after)
}

/// What each function gave.
pub open spec fn answered(before: Events, of: Seq<Function>, results: Seq<Events>) -> bool {
    &&& results.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> gives(of[i], before, #[trigger] results[i])
}

// ------------------------------------------------------------------ groups
/// Places of events, in the order of the events.
pub open spec fn places(s: Seq<int>, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < n
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
}

/// The events at some places.
pub open spec fn at_places(events: Events, s: Seq<int>) -> Events {
    s.map_values(|i: int| events[i])
}

/// Groups of events: each of one kind, no two of the same kind.
pub open spec fn grouping(
    events: Events,
    alike: spec_fn(Event, Event) -> bool,
    groups: Seq<Seq<int>>,
) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g]).len() > 0 && places(
            groups[g],
            events.len(),
        )
    &&& forall|g: int, i: int|
        0 <= g < groups.len() && 0 <= i < groups[g].len() ==> alike(
            events[#[trigger] groups[g][i]],
            events[groups[g][0]],
        )
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> !alike(
            events[(#[trigger] groups[g])[0]],
            events[(#[trigger] groups[h])[0]],
        )
}

/// Every event is in a group.
pub open spec fn complete(events: Events, groups: Seq<Seq<int>>) -> bool {
    forall|k: int| 0 <= k < events.len() ==> #[trigger] in_a_group(groups, k)
}

/// The event at `k` is in a group.
pub open spec fn in_a_group(groups: Seq<Seq<int>>, k: int) -> bool {
    exists|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).contains(k)
}

/// "Keys of groups and joins compare exactly", by their text; "groupBy() makes a
/// group of the events that lack a field" (profile).
pub open spec fn same_keys(a: Event, b: Event, fields: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> same(a(#[trigger] fields[i]), b(fields[i]))
}

/// Events alike by some fields.
pub open spec fn by_fields(fields: Seq<Text>) -> spec_fn(Event, Event) -> bool {
    |a: Event, b: Event| same_keys(a, b, fields)
}

/// The fields of a group's key, as an event of the group has them.
pub open spec fn key_row(row: Event, e: Event, fields: Seq<Text>) -> bool {
    forall|n: Text|
        if fields.contains(n) {
            same(#[trigger] row(n), e(n))
        } else {
            !there(row(n))
        }
}

/// The events have no more kinds of key than `limit`.
pub open spec fn fits(events: Events, fields: Seq<Text>, limit: nat) -> bool {
    exists|kinds: Seq<Event>| kinds.len() <= limit && #[trigger] all_of_kinds(events, fields, kinds)
}

/// Every event's key is that of one of these.
pub open spec fn all_of_kinds(events: Events, fields: Seq<Text>, kinds: Seq<Event>) -> bool {
    forall|k: int| 0 <= k < events.len() ==> of_a_kind(#[trigger] events[k], fields, kinds)
}

/// The event's key is that of one of these.
pub open spec fn of_a_kind(e: Event, fields: Seq<Text>, kinds: Seq<Event>) -> bool {
    exists|r: int| 0 <= r < kinds.len() && same_keys(e, #[trigger] kinds[r], fields)
}

/// The rows of one group: those of the function, or one empty row where it gives
/// none, each with the group's own fields.
pub open spec fn labelled(label: Event, rows: Events, out: Events) -> bool {
    &&& out.len() == filled(rows).len()
    &&& forall|i: int|
        0 <= i < out.len() ==> combined(seq![label, filled(rows)[i]], #[trigger] out[i])
}

/// What the function gave for each group, and the rows that made.
pub open spec fn group_rows(
    inputs: Seq<Events>,
    labels: Seq<Event>,
    of: Function,
    given: Seq<Events>,
    parts: Seq<Events>,
) -> bool {
    &&& labels.len() == inputs.len() && given.len() == inputs.len() && parts.len() == inputs.len()
    &&& forall|g: int|
        0 <= g < inputs.len() ==> gives(of, inputs[g], #[trigger] given[g]) && labelled(
            labels[g],
            given[g],
            parts[g],
        )
}

/// The function within each group, the groups one after the other.
pub open spec fn per_group(
    inputs: Seq<Events>,
    labels: Seq<Event>,
    of: Function,
    after: Events,
) -> bool {
    exists|given: Seq<Events>, parts: Seq<Events>| #[trigger]
        group_rows(inputs, labels, of, given, parts) && after == parts.flatten()
}

/// No fields of their own for so many groups.
pub open spec fn unlabelled(n: nat) -> Seq<Event> {
    Seq::new(n, |i: int| nothing())
}

/// "default value … 20,000" (functions-groupby).
pub open spec fn group_limit_default() -> nat {
    20000
}

/// The groups of `groupBy()`, and their keys. "When groupBy() reaches its limit,
/// each group may not have processed all relevant events", and there are no more
/// groups than the limit.
pub open spec fn grouped(
    before: Events,
    fields: Seq<Text>,
    limit: nat,
    groups: Seq<Seq<int>>,
    labels: Seq<Event>,
) -> bool {
    &&& grouping(before, by_fields(fields), groups)
    &&& labels.len() == groups.len()
    &&& forall|g: int|
        0 <= g < groups.len() ==> key_row(#[trigger] labels[g], before[groups[g][0]], fields)
    &&& if fits(before, fields, limit) {
        complete(before, groups)
    } else {
        0 < groups.len() <= limit
    }
}

/// "Group together events by one or more specified fields", the function within
/// each group (functions-groupby). With no field, all events are one group; whether
/// there is that group where there is no event no page says: none, or one whose
/// function sees no events ([`no_group_of_none`]).
pub open spec fn group_by(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    of: Function,
    limit: nat,
    after: Events,
) -> bool {
    ||| exists|groups: Seq<Seq<int>>, labels: Seq<Event>| #[trigger]
        grouped(before, fields, limit, groups, labels) && per_group(
            groups.map_values(|s: Seq<int>| at_places(before, s)),
            labels,
            of,
            after,
        )
    ||| no_group_of_none(before, fields, of, after)
}

/// `groupBy([], …)` of no events as one group without a key: the function's rows for no
/// events, or one empty row where it gives none. The stats page says of a list of
/// functions that "the result will be one combined row"; groupBy's says nothing of an
/// empty `field`.
pub open spec fn no_group_of_none(
    before: Events,
    fields: Seq<Text>,
    of: Function,
    after: Events,
) -> bool {
    fields.len() == 0 && before.len() == 0 && per_group(seq![before], seq![nothing()], of, after)
}

/// "limit … Sets the number of results to find", 10 (functions-top).
pub open spec fn top_limit_default() -> nat {
    10
}

/// Exact "up to 0.75* maxMapSize items", 8192 "in live queries" (functions-top).
pub open spec fn top_exact() -> nat {
    6144
}

/// The event has all the fields: "An event is not counted if fields are not
/// present".
pub open spec fn has_all(e: Event, fields: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> there(e(#[trigger] fields[i]))
}

/// Greater, as numbers.
pub open spec fn more(a: Value, b: Value) -> bool {
    keys(key(a), key(b)) is After
}

/// The weight of group `g`.
pub open spec fn weight_of(
    present: Events,
    groups: Seq<Seq<int>>,
    weigh: spec_fn(Events) -> Value,
    g: int,
) -> Value {
    weigh(at_places(present, groups[g]))
}

/// The events `top()` counts: "An event is not counted if fields are not present".
pub open spec fn present_in(before: Events, fields: Seq<Text>) -> Events {
    before.filter(|e: Event| has_all(e, fields))
}

/// The groups of `top()` and the order of their first `shown`: by the number each
/// row has, the greatest first. Where `exact`, the number is the group's and no
/// group left out has more; else the number is an estimate and "top() only returns
/// events that are guaranteed to be in the top k".
pub open spec fn ranked(
    present: Events,
    groups: Seq<Seq<int>>,
    weigh: spec_fn(Events) -> Value,
    limit: nat,
    shown: Seq<int>,
    said: Seq<Value>,
    exact: bool,
) -> bool {
    &&& said.len() == shown.len()
    &&& shown.no_duplicates()
    &&& forall|i: int| 0 <= i < shown.len() ==> 0 <= #[trigger] shown[i] < groups.len()
    &&& forall|i: int, j: int|
        0 <= i < j < shown.len() ==> !more(#[trigger] said[j], #[trigger] said[i])
    &&& if exact {
        &&& shown.len() == if groups.len() < limit {
            groups.len()
        } else {
            limit
        }
        &&& forall|i: int|
            0 <= i < shown.len() ==> #[trigger] said[i] == weight_of(
                present,
                groups,
                weigh,
                shown[i],
            )
        &&& forall|g: int, i: int|
            0 <= g < groups.len() && !shown.contains(g) && 0 <= i < shown.len() ==> !more(
                #[trigger] weight_of(present, groups, weigh, g),
                #[trigger] said[i],
            )
    } else {
        &&& shown.len() <= limit
        &&& forall|i: int|
            0 <= i < shown.len() ==> Seq::new(groups.len(), |g: int| g).filter(
                |g: int|
                    more(
                        weight_of(present, groups, weigh, g),
                        weight_of(present, groups, weigh, #[trigger] shown[i]),
                    ),
            ).len() < limit
    }
}

/// The events of no group shown.
pub open spec fn rest_of(present: Events, fields: Seq<Text>, labels: Seq<Event>) -> Events {
    present.filter(|e: Event| !of_a_kind(e, fields, labels))
}

/// The row of `rest`: its label in one field, and the count of the others. With several
/// fields "no page says which" has the label (`top_rest_key`), and the others are left out.
pub open spec fn rest_row(
    row: Event,
    fields: Seq<Text>,
    label: Text,
    name: Text,
    n: Value,
) -> bool {
    &&& exists|i: int|
        0 <= i < fields.len() && row(#[trigger] fields[i]) == Value::Str(label) && forall|f: Text|
         #[trigger]
            there(row(f)) && f != name ==> f == fields[i]
    &&& key(row(name)) == key(n)
}

/// The rows of `top()`, for one ranking.
pub open spec fn top_rows(
    present: Events,
    fields: Seq<Text>,
    limit: nat,
    weigh: spec_fn(Events) -> Value,
    name: Text,
    rest: Option<Text>,
    groups: Seq<Seq<int>>,
    shown: Seq<int>,
    said: Seq<Value>,
    labels: Seq<Event>,
    after: Events,
) -> bool {
    let exact = fits(present, fields, top_exact());
    let n = shown.len() as int;
    &&& grouping(present, by_fields(fields), groups)
    &&& complete(present, groups)
    &&& ranked(present, groups, weigh, limit, shown, said, exact)
    &&& labels.len() == n
    &&& forall|i: int|
        0 <= i < n ==> key_row(#[trigger] labels[i], present[groups[shown[i]][0]], fields)
    &&& after.len() >= n
    &&& forall|i: int|
        0 <= i < n ==> combined(seq![labels[i], set(nothing(), name, said[i])], #[trigger] after[i])
    &&& match rest {
        // "Will add an extra row containing the count of all the other values"
        Some(label) if n < groups.len() => {
            &&& after.len() == n + 1
            &&& exists|others: Value|
                {
                    &&& exact ==> others == Value::Int(
                        rest_of(present, fields, labels).len() as int,
                    )
                    &&& #[trigger] rest_row(after[n], fields, label, name, others)
                }
        },
        _ => after.len() == n,
    }
}

/// "The most common values of a field": "groupBy … | sort(_count)", with `sum` or
/// `max` in place of the count, which `weigh` says. "An event is not counted if
/// fields are not present" (functions-top). `percent` is not said here.
pub open spec fn top(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    limit: nat,
    weigh: spec_fn(Events) -> Value,
    name: Text,
    rest: Option<Text>,
    after: Events,
) -> bool {
    exists|groups: Seq<Seq<int>>, shown: Seq<int>, said: Seq<Value>, labels: Seq<Event>| #[trigger]
        top_rows(
            present_in(before, fields),
            fields,
            limit,
            weigh,
            name,
            rest,
            groups,
            shown,
            said,
            labels,
            after,
        )
}

/// What `top()` weighs a group by: its events.
pub open spec fn weigh_count() -> spec_fn(Events) -> Value {
    |g: Events| Value::Int(g.len() as int)
}

/// `top(sum=f)`: "like … function=sum(*sum*)".
pub open spec fn weigh_sum(field: Text) -> spec_fn(Events) -> Value {
    |g: Events| total(numbers_of(g, field))
}

/// `top(max=f)`: "like … function=max(*max*)".
pub open spec fn weigh_max(field: Text) -> spec_fn(Events) -> Value {
    |g: Events| extreme(numbers_of(g, field), true)
}

/// `sankey()`'s groups and rows: "data compatible with the widget", the columns
/// `source`, `target` and `weight`.
pub open spec fn links(
    events: Events,
    source: Text,
    target: Text,
    weigh: spec_fn(Events) -> Value,
    groups: Seq<Seq<int>>,
    after: Events,
) -> bool {
    &&& grouping(events, by_fields(seq![source, target]), groups)
    &&& complete(events, groups)
    &&& after.len() == groups.len()
    &&& forall|g: int|
        0 <= g < groups.len() ==> link_row(
            #[trigger] after[g],
            events[groups[g][0]],
            source,
            target,
            weigh(at_places(events, groups[g])),
        )
}

/// One row of `sankey()`.
pub open spec fn link_row(row: Event, e: Event, source: Text, target: Text, weight: Value) -> bool {
    &&& same(row("source"@), e(source))
    &&& same(row("target"@), e(target))
    &&& key(row("weight"@)) == key(weight)
    &&& forall|n: Text|
        n != "source"@ && n != "target"@ && n != "weight"@ ==> !there(#[trigger] row(n))
}

/// The events `sankey()` groups.
pub open spec fn linked(q: Asked, before: Events, source: Text, target: Text) -> Events {
    if second(q.env, "cql:sankey_missing"@) {
        before.filter(|e: Event| has_all(e, seq![source, target]))
    } else {
        before
    }
}

/// `sankey()` (functions-sankey). `weigh` is its `weight`, a count unless said.
/// Whether an event without one of the two fields counts is open
/// (`sankey_missing`: it does, as in `groupBy()`, or it does not).
pub open spec fn sankey(
    q: Asked,
    before: Events,
    source: Text,
    target: Text,
    weigh: spec_fn(Events) -> Value,
    after: Events,
) -> bool {
    exists|groups: Seq<Seq<int>>| #[trigger]
        links(linked(q, before, source, target), source, target, weigh, groups, after)
}

// -------------------------------------------------------------------- time
/// "limit … Defines the maximum number of series", 10 (functions-bucket).
pub open spec fn series_limit_default() -> nat {
    10
}

/// The start of the span that holds the event.
pub open spec fn start_of(e: Event, origin: int, width: int) -> int {
    let t = millis(e, "@timestamp"@);
    t - (t - origin) % width
}

/// Where the spans may start. A span that divides a day starts at a boundary of
/// the zone ("An interval per hour across a day will start at 00:00"); `zone` is
/// its offset east of UTC in milliseconds. Without a zone it is the query's, taken
/// to be a whole number of quarter hours. Else no page says (`bucket_origin`).
pub open spec fn origin_allowed(zone: Option<int>, width: int, origin: int) -> bool {
    86400000int % width == 0 ==> match zone {
        Some(z) => (origin + z) % width == 0,
        None => origin % 900000 == 0,
    }
}

/// The events of the series shown: all, unless there are more series than `limit`,
/// and then those of at most so many ("limit … the maximum number of series").
pub open spec fn series_kept(
    before: Events,
    fields: Seq<Text>,
    limit: nat,
    kinds: Seq<Event>,
    kept: Events,
) -> bool {
    &&& kinds.len() <= limit
    &&& kept == before.filter(|e: Event| of_a_kind(e, fields, kinds))
    &&& fits(before, fields, limit) ==> kept == before
}

/// The event is in the cell: a span's start, and an event with the series' key.
pub open spec fn in_cell(
    e: Event,
    cell: (int, Event),
    fields: Seq<Text>,
    origin: int,
    width: int,
) -> bool {
    start_of(e, origin, width) == cell.0 && same_keys(e, cell.1, fields)
}

/// The events of a cell.
pub open spec fn cell_events(
    events: Events,
    cell: (int, Event),
    fields: Seq<Text>,
    origin: int,
    width: int,
) -> Events {
    events.filter(|e: Event| in_cell(e, cell, fields, origin, width))
}

/// Where the search's interval ends: at the window's end, or at the time the query was
/// issued where the run says none.
pub open spec fn until(q: Asked) -> int {
    match q.end {
        Some(end) => end,
        None => q.now,
    }
}

/// The span reaches into the search's interval. A run without a window has no interval,
/// so no span of it does.
pub open spec fn in_interval(q: Asked, start: int, width: int) -> bool {
    q.start matches Some(from) && (start + width) * 1000000 > from && start * 1000000 < until(q)
}

/// The rows of `bucket()`, one cell for a span and a series: those with events, and, where
/// the engine gives empty spans (`empty_bucket`: not, or so), those of the search's
/// interval too, every one of them.
///
/// That the empty spans are those of the interval is a reading of ours. The page says that
/// `bucket()` "Divides the search time interval into buckets" and says nothing of a span
/// without events. So a run with no window, which has no interval, gives no empty row, and
/// no span between two events is asked for beyond those of the interval.
pub open spec fn cells_of(
    q: Asked,
    events: Events,
    fields: Seq<Text>,
    origin: int,
    width: int,
    cells: Seq<(int, Event)>,
) -> bool {
    let empties = second(q.env, "cql:empty_bucket"@);
    &&& forall|c: int| 0 <= c < cells.len() ==> ((#[trigger] cells[c]).0 - origin) % width == 0
    &&& forall|c: int, d: int|
        0 <= c < d < cells.len() ==> !((#[trigger] cells[c]).0 == (#[trigger] cells[d]).0
            && same_keys(cells[c].1, cells[d].1, fields))
    &&& forall|k: int|
        0 <= k < events.len() ==> exists|c: int|
            0 <= c < cells.len() && in_cell(
                #[trigger] events[k],
                #[trigger] cells[c],
                fields,
                origin,
                width,
            )
    &&& forall|c: int|
        0 <= c < cells.len() ==> cell_events(
            events,
            #[trigger] cells[c],
            fields,
            origin,
            width,
        ).len() > 0 || (empties && in_interval(q, cells[c].0, width) && (fields.len() == 0
            || of_a_series(
            events,
            cells[c].1,
            fields,
        )))
        // With no field there is one series, also of no events.
    &&& empties && fields.len() == 0 ==> forall|start: int| #[trigger]
        asked_span(q, start, origin, width) ==> exists|c: int|
            0 <= c < cells.len() && (#[trigger] cells[c]).0 == start
    &&& empties ==> forall|start: int, m: int|
        #![trigger asked_span(q, start, origin, width), events[m]]
        asked_span(q, start, origin, width) && 0 <= m < events.len() ==> exists|c: int|
            0 <= c < cells.len() && (#[trigger] cells[c]).0 == start && same_keys(
                cells[c].1,
                events[m],
                fields,
            )
}

/// `start` is the start of a span of the search's interval.
pub open spec fn asked_span(q: Asked, start: int, origin: int, width: int) -> bool {
    (start - origin) % width == 0 && in_interval(q, start, width)
}

/// Some event has this series' key.
pub open spec fn of_a_series(events: Events, series: Event, fields: Seq<Text>) -> bool {
    exists|m: int| 0 <= m < events.len() && same_keys(#[trigger] events[m], series, fields)
}

/// "`_bucket` … the corresponding bucket's start time in milliseconds", and the
/// series' own fields.
pub open spec fn cell_label(cell: (int, Event), fields: Seq<Text>) -> Event {
    |n: Text|
        if n == "_bucket"@ {
            Value::Int(cell.0)
        } else if fields.contains(n) {
            cell.1(n)
        } else {
            Value::Missing
        }
}

/// The rows of `bucket()` for one choice of where spans start, how wide they are,
/// and which series are shown.
pub open spec fn bucketed(
    q: Asked,
    before: Events,
    span: Option<int>,
    zone: Option<int>,
    fields: Seq<Text>,
    of: Function,
    limit: nat,
    origin: int,
    width: int,
    kinds: Seq<Event>,
    kept: Events,
    cells: Seq<(int, Event)>,
    after: Events,
) -> bool {
    &&& width > 0
    &&& (span matches Some(s) ==> width == s)
    &&& origin_allowed(zone, width, origin)
    &&& series_kept(before, fields, limit, kinds, kept)
    &&& cells_of(q, kept, fields, origin, width, cells)
    &&& per_group(
        cells.map_values(|c: (int, Event)| cell_events(kept, c, fields, origin, width)),
        cells.map_values(|c: (int, Event)| cell_label(c, fields)),
        of,
        after,
    )
}

/// `bucket()`: "Extends the groupBy() function for grouping by time", each event in
/// a bucket by its timestamp (functions-bucket). `span` is in milliseconds; `None`
/// (`buckets`, or `auto`) is a width the engine picks. The function is a count,
/// and `limit` 10, unless said. `unit` is not said here, nor is anything of events
/// without a time.
pub open spec fn bucket(
    q: Asked,
    before: Events,
    span: Option<int>,
    zone: Option<int>,
    fields: Seq<Text>,
    of: Function,
    limit: nat,
    after: Events,
) -> bool {
    ||| exists|k: int| 0 <= k < before.len() && !timed(#[trigger] before[k], "@timestamp"@)
    ||| exists|origin: int, width: int, kinds: Seq<Event>, kept: Events, cells: Seq<(int, Event)>|
     #[trigger]
        bucketed(q, before, span, zone, fields, of, limit, origin, width, kinds, kept, cells, after)
}

/// `timeChart()`: a `bucket()` whose field is `series`: "Each value in the field
/// specified by this parameter becomes a series" (functions-timechart).
pub open spec fn time_chart(
    q: Asked,
    before: Events,
    series: Option<Text>,
    span: Option<int>,
    zone: Option<int>,
    of: Function,
    limit: nat,
    after: Events,
) -> bool {
    let fields = match series {
        Some(f) => seq![f],
        None => Seq::empty(),
    };
    bucket(q, before, span, zone, fields, of, limit, after)
}

// ---------------------------------------------------------------- sequences
/// The places where a sequence of `n` is cut: a piece runs from each to the next,
/// and there is a cut in front of each place that `cut` says, and nowhere else.
pub open spec fn cuts(n: nat, cut: spec_fn(int) -> bool, ends: Seq<int>) -> bool {
    &&& ends.len() > 0 && ends[0] == 0 && ends.last() == n
    &&& forall|i: int, j: int| 0 <= i < j < ends.len() ==> #[trigger] ends[i] < #[trigger] ends[j]
    &&& forall|k: int| 0 < k < n ==> (#[trigger] ends.contains(k) <==> cut(k))
}

/// The pieces.
pub open spec fn pieces(events: Events, ends: Seq<int>) -> Seq<Events> {
    Seq::new((ends.len() - 1) as nat, |i: int| events.subrange(ends[i], ends[i + 1]))
}

/// The function on each piece of a sequence, their rows one after the other.
pub open spec fn per_piece(
    events: Events,
    cut: spec_fn(int) -> bool,
    of: Function,
    after: Events,
) -> bool {
    exists|ends: Seq<int>| #[trigger]
        cuts(events.len(), cut, ends) && per_group(
            pieces(events, ends),
            unlabelled((ends.len() - 1) as nat),
            of,
            after,
        )
}

/// "Defines the maximum pause between sessions", 15m, in milliseconds
/// (functions-session).
pub open spec fn max_pause_default() -> int {
    900000
}

/// The events by time, in some order where times are one.
pub open spec fn by_time(events: Events, field: Text) -> bool {
    &&& forall|k: int| 0 <= k < events.len() ==> timed(#[trigger] events[k], field)
    &&& forall|i: int, j: int|
        0 <= i < j < events.len() ==> millis(#[trigger] events[i], field) <= millis(
            #[trigger] events[j],
            field,
        )
}

/// The places where a pause is too long.
pub open spec fn long_pause(ordered: Events, pause: int) -> spec_fn(int) -> bool {
    |k: int| millis(ordered[k], "@timestamp"@) - millis(ordered[k - 1], "@timestamp"@) > pause
}

/// The sessions: by time, "events more than this far apart will become separate
/// sessions", and the function on each.
pub open spec fn sessions(
    before: Events,
    pause: int,
    of: Function,
    ordered: Events,
    rows: Events,
    after: Events,
) -> bool {
    &&& in_any_order(before, ordered)
    &&& by_time(ordered, "@timestamp"@)
    &&& per_piece(ordered, long_pause(ordered, pause), of, rows)
    &&& in_any_order(rows, after)
}

/// `session()`: "series of events that are no further than maxpause apart … and
/// then performs an aggregate operation across the events that make up the
/// session" (functions-session). Nothing is said of events without a time.
pub open spec fn session(
    q: Asked,
    before: Events,
    pause: int,
    of: Function,
    after: Events,
) -> bool {
    ||| exists|k: int| 0 <= k < before.len() && !timed(#[trigger] before[k], "@timestamp"@)
    ||| exists|ordered: Events, rows: Events| #[trigger]
        sessions(before, pause, of, ordered, rows, after)
}

/// The places in front of, or behind, an event that meets the condition.
pub open spec fn where_met(
    before: Events,
    condition: spec_fn(Event) -> bool,
    split_after: bool,
) -> spec_fn(int) -> bool {
    |k: int|
        condition(
            before[if split_after {
                k - 1
            } else {
                k
            }],
        )
}

/// `partition()`: "splits a sequence of events into … subsequences based on a
/// condition", "before (default)" or after the event that meets it, "while keeping
/// the order" (functions-partition).
pub open spec fn partition(
    q: Asked,
    before: Events,
    condition: spec_fn(Event) -> bool,
    split_after: bool,
    of: Function,
    after: Events,
) -> bool {
    per_piece(before, where_met(before, condition, split_after), of, after)
}

/// `appendAggregation()`: "preserves the original events and adds the aggregation
/// output after them" (functions-appendaggregation).
pub open spec fn append_aggregation(q: Asked, before: Events, of: Function, after: Events) -> bool {
    exists|rows: Events| #[trigger] gives(of, before, rows) && after == before + rows
}

/// The event with the fields of the row written on it.
pub open spec fn written(e: Event, rows: Events) -> Event {
    |n: Text|
        if rows.len() > 0 && there(rows[0](n)) {
            rows[0](n)
        } else {
            e(n)
        }
}

/// Each event with what the function gives for the events `window` picks for it.
/// "It only accepts functions that output at most a single event."
pub open spec fn beside_each(
    before: Events,
    window: spec_fn(int) -> Events,
    of: Function,
    after: Events,
) -> bool {
    &&& after.len() == before.len()
    &&& forall|i: int|
        0 <= i < before.len() ==> beside(before[i], window(i), of, #[trigger] after[i])
}

/// `row` is the event with what the function gives for `events` written on it.
pub open spec fn beside(e: Event, events: Events, of: Function, row: Event) -> bool {
    exists|rows: Events| #[trigger]
        gives(of, events, rows) && rows.len() <= 1 && row == written(e, rows)
}

/// Where the events that event `i` sees end: with it, or before it (`current`:
/// "include" or "exclude").
pub open spec fn seen(i: int, current: bool) -> int {
    if current {
        i + 1
    } else {
        i
    }
}

/// `accumulate()`: "applies an aggregation function cumulatively to a sequence of
/// events" (functions-accumulate).
pub open spec fn accumulate(
    q: Asked,
    before: Events,
    of: Function,
    current: bool,
    after: Events,
) -> bool {
    beside_each(before, |i: int| before.take(seen(i, current)), of, after)
}

/// The last `n` of some events.
pub open spec fn last(events: Events, n: int) -> Events {
    events.skip(
        if events.len() > n {
            events.len() - n
        } else {
            0
        },
    )
}

/// `slidingWindow()`: "a moving window of a specified number of events … the
/// preceding events and includes the event"; without the current one, the `size`
/// before it (functions-slidingwindow).
pub open spec fn sliding_window(
    q: Asked,
    before: Events,
    of: Function,
    size: nat,
    current: bool,
    after: Events,
) -> bool {
    beside_each(before, |i: int| last(before.take(seen(i, current)), size as int), of, after)
}

/// The events less than `span` milliseconds before event `i`: one as old as the
/// span is out, as in the page's example. "The window can contain a maximum of
/// 10000 events."
pub open spec fn recent(before: Events, i: int, span: int, field: Text, current: bool) -> Events {
    last(
        before.take(seen(i, current)).filter(
            |e: Event| millis(before[i], field) - millis(e, field) < span,
        ),
        10000,
    )
}

/// `slidingTimeWindow()` (functions-slidingtimewindow). `span` is in
/// milliseconds; `field` is `@timestamp` unless said. "Events must be sorted in
/// order by timestamp. Unordered or missing timestamps will result in errors": then
/// there is no answer.
pub open spec fn sliding_time_window(
    q: Asked,
    before: Events,
    of: Function,
    span: int,
    field: Text,
    current: bool,
    after: Events,
) -> bool {
    &&& by_time(before, field)
    &&& beside_each(before, |i: int| recent(before, i, span, field, current), of, after)
}

/// "A prefix to add to the included field names", `_neighbor` (functions-neighbor).
pub open spec fn prefix_default() -> Text {
    "_neighbor"@
}

/// The name under which a neighbor's field is written: `prefix.field`.
pub open spec fn prefixed(prefix: Text, field: Text) -> Text {
    prefix + seq!['.'] + field
}

/// Event `i` with the fields of event `j`, where there is one.
pub open spec fn with_neighbor(
    before: Events,
    i: int,
    j: int,
    include: Seq<Text>,
    prefix: Text,
) -> Event {
    |n: Text|
        {
            let f = n.skip(prefix.len() + 1int);
            if include.contains(f) && n == prefixed(prefix, f) && 0 <= j < before.len() && there(
                before[j](f),
            ) {
                before[j](f)
            } else {
                before[i](n)
            }
        }
}

/// "The number of events to look ahead or behind", 1 (functions-neighbor).
pub open spec fn distance_default() -> int {
    1
}

/// `neighbor()`: "fields from either a preceding or succeeding event at a specified
/// distance" (functions-neighbor).
pub open spec fn neighbor(
    q: Asked,
    before: Events,
    include: Seq<Text>,
    prefix: Text,
    distance: int,
    succeeding: bool,
    after: Events,
) -> bool {
    &&& after.len() == before.len()
    &&& forall|i: int|
        0 <= i < before.len() ==> #[trigger] after[i] == with_neighbor(
            before,
            i,
            if succeeding {
                i + distance
            } else {
                i - distance
            },
            include,
            prefix,
        )
}

/// Each meaning on a small example: an answer it gives, and one it refuses.
#[cfg(verus_keep_ghost)]
mod sane {
    use super::*;
    use opentide_semantics::value::two_to;

    /// How the words of the examples read: an `int` as itself, a text as itself.
    pub open spec fn read() -> bool {
        &&& forall|n: int| #[trigger] number_of(Value::Int(n)) == Value::Int(n)
        &&& forall|t: Text| #[trigger] text_of(Value::Str(t)) == t
        &&& !there(number_of(Value::Missing))
    }

    spec fn field(name: Text, v: Value) -> Event {
        set(nothing(), name, v)
    }

    spec fn int(name: Text, n: int) -> Event {
        field(name, Value::Int(n))
    }

    spec fn str(name: Text, t: Text) -> Event {
        field(name, Value::Str(t))
    }

    proof fn two_to_positive(n: nat)
        ensures
            two_to(n) > 0,
        decreases n,
    {
        if n > 0 {
            two_to_positive((n - 1) as nat);
        }
    }

    /// Whole numbers compare as their keys do.
    proof fn int_keys(a: int, b: int)
        ensures
            (keys(key(Value::Int(a)), key(Value::Int(b))) is Before) == (a < b),
            (keys(key(Value::Int(a)), key(Value::Int(b))) is After) == (a > b),
            (key(Value::Int(a)) == key(Value::Int(b))) == (a == b),
    {
        two_to_positive(1074);
        let u = two_to(1074) as int;
        assert((a * u < b * u) == (a < b) && (a * u == b * u) == (a == b)) by (nonlinear_arith)
            requires
                u > 0,
        ;
    }

    proof fn flatten_one<A>(a: Seq<A>)
        ensures
            seq![a].flatten() == a,
    {
        reveal_with_fuel(Seq::flatten, 3);
        assert(seq![a].drop_first() =~= Seq::<Seq<A>>::empty());
        assert(seq![a].flatten() =~= a);
    }

    proof fn flatten_two<A>(a: Seq<A>, b: Seq<A>)
        ensures
            seq![a, b].flatten() == a + b,
    {
        flatten_one(b);
        assert(seq![a, b].drop_first() =~= seq![b]);
        reveal_with_fuel(Seq::flatten, 2);
    }

    /// Groups that each give a row give as many rows at least.
    proof fn flatten_at_least<A>(parts: Seq<Seq<A>>)
        requires
            forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).len() >= 1,
        ensures
            parts.flatten().len() >= parts.len(),
        decreases parts.len(),
    {
        reveal_with_fuel(Seq::flatten, 2);
        if parts.len() > 0 {
            let rest = parts.drop_first();
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).len() >= 1 by {
                assert(rest[i] == parts[i + 1]);
            }
            flatten_at_least(rest);
        }
    }

    /// Two groups or more give two rows or more.
    proof fn two_groups(inputs: Seq<Events>, labels: Seq<Event>, of: Function, after: Events)
        requires
            per_group(inputs, labels, of, after),
            inputs.len() >= 2,
        ensures
            after.len() >= 2,
    {
        let (given, parts) = choose|given: Seq<Events>, parts: Seq<Events>| #[trigger]
            group_rows(inputs, labels, of, given, parts) && after == parts.flatten();
        assert forall|g: int| 0 <= g < parts.len() implies (#[trigger] parts[g]).len() >= 1 by {
            assert(gives(of, inputs[g], given[g]));
        }
        flatten_at_least(parts);
    }

    /// Rows without fields of their own are the function's.
    proof fn unlabelled_rows(rows: Events)
        requires
            rows.len() > 0,
        ensures
            labelled(nothing(), rows, rows),
    {
        assert forall|i: int| 0 <= i < rows.len() implies combined(
            seq![nothing(), filled(rows)[i]],
            #[trigger] rows[i],
        ) by {
            let parts = seq![nothing(), filled(rows)[i]];
            assert forall|n: Text| #[trigger] there(rows[i](n)) implies exists|k: int|
                0 <= k < parts.len() && rows[i](n) == (#[trigger] parts[k])(n) by {
                assert(rows[i](n) == parts[1](n));
            }
        }
    }

    proof fn example_count(q: Asked, n: Text, c: Text)
        requires
            read(),
            n != c,
    {
        let before = seq![int(n, 1), int(n, 3), nothing()];
        reveal_with_fuel(Seq::filter, 4);
        let mapped = before.map_values(|e: Event| e(n));
        assert(mapped =~= seq![Value::Int(1), Value::Int(3), Value::Missing]);
        assert(mapped.drop_last() =~= seq![Value::Int(1), Value::Int(3)]);
        assert(mapped.drop_last().drop_last() =~= seq![Value::Int(1)]);
        assert(mapped.drop_last().drop_last().drop_last() =~= Seq::<Value>::empty());
        assert(values(before, n) =~= seq![Value::Int(1), Value::Int(3)]);
        let after = seq![int(c, 2)];
        assert(shows(after[0], c, Value::Int(2)));
        assert(counted(q, before, Some(n), false, Value::Int(2)));
        assert(count(q, before, Some(n), false, c, after));
        let wrong = seq![int(c, 3)];
        int_keys(3, 2);
        assert forall|x: Value| #[trigger] counted(q, before, Some(n), false, x) implies !gives_one(
            q,
            before,
            c,
            x,
            wrong,
        ) by {
            assert(wrong[0](c) == Value::Int(3));
        }
        assert(!count(q, before, Some(n), false, c, wrong));
    }

    /// The numbers of the events `n=1`, `n=3` and one without `n`.
    proof fn two_numbers(n: Text)
        requires
            read(),
        ensures
            numbers_of(seq![int(n, 1), int(n, 3), nothing()], n) == seq![
                Value::Int(1),
                Value::Int(3),
            ],
    {
        let before = seq![int(n, 1), int(n, 3), nothing()];
        reveal_with_fuel(Seq::filter, 4);
        let mapped = before.map_values(|e: Event| number_of(e(n)));
        assert(number_of(before[2](n)) == number_of(Value::Missing));
        assert(mapped.len() == 3 && mapped[0] == Value::Int(1) && mapped[1] == Value::Int(3));
        assert(!there(mapped[2]));
        assert(mapped.drop_last() =~= seq![Value::Int(1), Value::Int(3)]);
        assert(mapped.drop_last().drop_last() =~= seq![Value::Int(1)]);
        assert(mapped.drop_last().drop_last().drop_last() =~= Seq::<Value>::empty());
        assert(numbers_of(before, n) =~= seq![Value::Int(1), Value::Int(3)]);
    }

    /// 1 and 3 are whole and small: every way of adding them is exact.
    proof fn small_sums_exact()
        ensures
            exact_sums(seq![Value::Int(1), Value::Int(3)]),
    {
        let xs = seq![Value::Int(1), Value::Int(3)];
        reveal_with_fuel(Seq::filter, 3);
        reveal_with_fuel(opentide_semantics::aggregate::sum, 3);
        assert(xs.drop_last() =~= seq![Value::Int(1)]);
        assert(xs.drop_last().drop_last() =~= Seq::<Value>::empty());
        assert(above_zero(xs) =~= xs);
        assert(below_zero(xs) =~= Seq::<Value>::empty());
        assert(fraction(Value::Int(3)) == (3int, 1int));
        assert(fraction(Value::Int(1)) == (1int, 1int));
        assert(0int * 1 == 0 && 1int * 1 == 1 && 3int * 1 == 3) by (nonlinear_arith);
        assert(opentide_semantics::aggregate::sum(xs.drop_last()) == (1int, 1int));
        assert(opentide_semantics::aggregate::sum(xs) == (4int, 1int));
        assert(opentide_semantics::aggregate::sum(Seq::<Value>::empty()) == (0int, 1int));
    }

    /// 2^53 and 1 do not add exactly in a double: the sum may be another double, which
    /// adding them one by one gives (decision 6 of #5245).
    proof fn example_rounded_sum(x: Value)
        requires
            x is Real,
    {
        let xs = seq![Value::Int(exact_limit()), Value::Int(1)];
        reveal_with_fuel(Seq::filter, 3);
        reveal_with_fuel(opentide_semantics::aggregate::sum, 3);
        assert(xs.drop_last() =~= seq![Value::Int(exact_limit())]);
        assert(xs.drop_last().drop_last() =~= Seq::<Value>::empty());
        assert(above_zero(xs) =~= xs);
        assert(fraction(Value::Int(1)) == (1int, 1int));
        assert(fraction(Value::Int(exact_limit())) == (exact_limit(), 1int));
        assert(opentide_semantics::aggregate::sum(Seq::<Value>::empty()) == (0int, 1int));
        assert(0int * 1 + exact_limit() * 1 == exact_limit() && 1int * 1 == 1) by (nonlinear_arith);
        assert(opentide_semantics::aggregate::sum(xs.drop_last()).0 == exact_limit());
        assert(opentide_semantics::aggregate::sum(xs.drop_last()).1 == 1);
        assert(exact_limit() * 1 + 1int * 1 == exact_limit() + 1) by (nonlinear_arith);
        assert(opentide_semantics::aggregate::sum(xs).0 == exact_limit() + 1);
        assert(!exact_sums(xs));
        assert(summed(xs, x));
    }

    proof fn example_numbers(q: Asked, n: Text, c: Text)
        requires
            read(),
            n != c,
    {
        let before = seq![int(n, 1), int(n, 3), nothing()];
        two_numbers(n);
        let xs = seq![Value::Int(1), Value::Int(3)];
        assert(xs.drop_last() =~= seq![Value::Int(1)]);
        assert(xs.drop_last().drop_last() =~= Seq::<Value>::empty());
        // sum
        reveal_with_fuel(opentide_semantics::aggregate::sum, 3);
        assert(opentide_semantics::aggregate::sort_of(xs) is Ints);
        assert(0int * 1 == 0 && 1int * 1 == 1 && 3int * 1 == 3) by (nonlinear_arith);
        assert(fraction(xs.last()) == (3int, 1int));
        assert(fraction(xs.drop_last().last()) == (1int, 1int));
        assert(opentide_semantics::aggregate::sum(Seq::empty()) == (0int, 1int));
        assert(opentide_semantics::aggregate::sum(xs.drop_last()) == (1int, 1int));
        assert(opentide_semantics::aggregate::sum(xs) == (4int, 1int));
        assert(total(xs) == Value::Int(4));
        // 1 and 3 add exactly: the sum is 4 and nothing else
        small_sums_exact();
        assert(summed(xs, Value::Int(4)));
        assert(sum(q, before, n, c, seq![int(c, 4)])) by {
            assert(shows(int(c, 4), c, Value::Int(4)));
        }
        int_keys(5, 4);
        assert(!sum(q, before, n, c, seq![int(c, 5)])) by {
            assert(seq![int(c, 5)][0](c) == Value::Int(5));
        }
        // min, max
        int_keys(3, 1);
        reveal_with_fuel(extreme, 3);
        assert(extreme(xs, false) == Value::Int(1));
        assert(extreme(xs, true) == Value::Int(3));
        assert(min(q, before, n, c, seq![int(c, 1)])) by {
            assert(shows(int(c, 1), c, Value::Int(1)));
        }
        assert(!min(q, before, n, c, seq![int(c, 3)])) by {
            assert(seq![int(c, 3)][0](c) == Value::Int(3));
        }
        assert(max(q, before, n, c, seq![int(c, 3)])) by {
            assert(shows(int(c, 3), c, Value::Int(3)));
        }
        assert(!max(q, before, n, c, seq![int(c, 1)])) by {
            assert(seq![int(c, 1)][0](c) == Value::Int(1));
        }
        // range
        assert((-1int) * 1 == -1) by (nonlinear_arith);
        assert(arithmetic(Operation::Subtract, Value::Int(3), Value::Int(1)) == Value::Int(2));
        assert(range(q, before, n, c, seq![int(c, 2)])) by {
            assert(shows(int(c, 2), c, Value::Int(2)));
        }
        int_keys(3, 2);
        assert(!range(q, before, n, c, seq![int(c, 3)])) by {
            assert(seq![int(c, 3)][0](c) == Value::Int(3));
        }
        // avg: the mean, and never a text
        assert(averaged(xs, mean(xs)));
        assert(avg(q, before, n, c, seq![field(c, mean(xs))])) by {
            assert(shows(field(c, mean(xs)), c, mean(xs)));
        }
        assert(!avg(q, before, n, c, seq![str(c, c)])) by {
            assert(seq![str(c, c)][0](c) == Value::Str(c));
        }
        // stdDev: of a sample unless the environment says otherwise, and never a text
        let over = if second(q.env, "cql:stdev_over"@) {
            Over::Population
        } else {
            Over::Sample
        };
        let one = if second(q.env, "cql:stdev_one"@) {
            OfOne::Zero
        } else {
            OfOne::Missing
        };
        let root = match variance(xs, over, one) {
            Value::Real(r) => real_call(RealFunction::Sqrt, Value::Real(r), Value::Real(r)),
            v => v,
        };
        assert(std_dev(q, before, n, c, seq![field(c, root)])) by {
            assert(shows(field(c, root), c, root));
        }
        let spread = std_dev(q, before, n, c, seq![str(c, c)]);
        assert(!spread) by {
            assert(seq![str(c, c)][0](c) == Value::Str(c));
        }
    }

    /// Events that all lack the field: a sum is 0 or nothing, as the environment says.
    proof fn example_sum_of_nothing(q: Asked, n: Text, c: Text)
        requires
            read(),
            n != c,
            !second(q.env, "cql:sum_empty"@),
    {
        let before = seq![nothing()];
        reveal_with_fuel(Seq::filter, 2);
        let mapped = before.map_values(|e: Event| number_of(e(n)));
        assert(number_of(before[0](n)) == number_of(Value::Missing));
        assert(mapped.drop_last() =~= Seq::<Value>::empty());
        assert(numbers_of(before, n) =~= Seq::<Value>::empty());
        assert(sum(q, before, n, c, seq![int(c, 0)])) by {
            assert(shows(int(c, 0), c, Value::Int(0)));
        }
        assert(!sum(q, before, n, c, Seq::empty()));
    }

    /// The median of 1, 3 and 2 is 2 (the case "the median of three").
    proof fn example_percentile(q: Asked, n: Text, p: Text)
        requires
            read(),
            n != percentile_name(p, "50"@),
    {
        let c = percentile_name(p, "50"@);
        let before = seq![int(n, 1), int(n, 3), int(n, 2)];
        let xs = seq![Value::Int(1), Value::Int(3), Value::Int(2)];
        reveal_with_fuel(Seq::filter, 4);
        let mapped = before.map_values(|e: Event| number_of(e(n)));
        assert(mapped =~= xs);
        assert(xs.drop_last() =~= seq![Value::Int(1), Value::Int(3)]);
        assert(xs.drop_last().drop_last() =~= seq![Value::Int(1)]);
        assert(xs.drop_last().drop_last().drop_last() =~= Seq::<Value>::empty());
        assert(numbers_of(before, n) =~= xs);
        int_keys(1, 3);
        int_keys(3, 2);
        int_keys(1, 2);
        reveal_with_fuel(sorted, 4);
        reveal_with_fuel(opentide_semantics::function::placed, 4);
        let s = sorted(xs, by_size());
        let one = seq![Value::Int(1)];
        assert(sorted(xs.drop_last().drop_last(), by_size()) =~= one);
        let two = seq![Value::Int(1), Value::Int(3)];
        assert(sorted(xs.drop_last(), by_size()) =~= two);
        assert(two.drop_last() =~= one);
        assert(s =~= seq![Value::Int(1), Value::Int(2), Value::Int(3)]);
        let wanted = seq![("50"@, (50int, 1int))];
        let after = seq![int(c, 2)];
        assert(50int * 2 == 100 && 1int * 100 == 100) by (nonlinear_arith);
        assert(down(100, 100) == 1 && down(199, 100) == 1);
        assert(fraction(s[1]) == (2int, 1int));
        assert(2int * 1 * 100 == 200 && 2int * (100 - 1) * 1 == 198 && 2int * (100 + 1) * 1 == 202)
            by (nonlinear_arith);
        assert(near_rank(xs, (50, 1), accuracy_default(), Value::Int(2)));
        assert(percentile(q, before, n, wanted, accuracy_default(), p, after)) by {
            assert forall|m: Text| #[trigger] there(after[0](m)) implies exists|i: int|
                0 <= i < wanted.len() && m == percentile_name(p, (#[trigger] wanted[i]).0) by {
                assert(m == percentile_name(p, wanted[0].0));
            }
        }
        let wrong = seq![int(c, 3)];
        assert(!near_rank(xs, (50, 1), accuracy_default(), Value::Int(3))) by {
            assert forall|i: int| 0 <= i < xs.len() implies fraction(#[trigger] xs[i]).0 >= 0 by {}
        }
        assert(!percentile(q, before, n, wanted, accuracy_default(), p, wrong)) by {
            assert(wrong[0](percentile_name(p, wanted[0].0)) == Value::Int(3));
        }
    }

    /// Two events with `h=x` collect to one `x`.
    proof fn example_collect(q: Asked, h: Text, x: Text, y: Text)
        requires
            read(),
            x != y,
    {
        let before = seq![str(h, x), str(h, x), nothing()];
        let fields = seq![h];
        let kept = seq![seq![x]];
        assert(held(before, h, x)) by {
            assert(there(before[0](h)) && text_of(before[0](h)) == x);
        }
        assert(collected(before, h, 2000, kept[0])) by {
            assert forall|t: Text| #[trigger] held(before, h, t) implies kept[0].contains(t) by {
                assert(t == x);
                assert(kept[0][0] == t);
            }
        }
        assert(collect_kept(before, fields, 2000, kept));
        let after = seq![str(h, x)];
        reveal_with_fuel(Seq::flatten, 3);
        let sep = separator_default();
        let parts = Seq::new(
            1,
            |i: int|
                if i == 0 {
                    kept[0][i]
                } else {
                    sep + kept[0][i]
                },
        );
        assert(parts =~= seq![x]);
        flatten_one(x);
        assert(joined(kept[0], sep) == x);
        assert(collect(q, before, fields, 2000, sep, true, after)) by {
            assert(kept[0].len() == 1);
            assert(after[0](fields[0]) == together(kept[0], sep));
        }
        let wrong = seq![str(h, y)];
        assert(!collect(q, before, fields, 2000, sep, true, wrong)) by {
            assert forall|k: Seq<Seq<Text>>| #[trigger]
                collect_kept(before, fields, 2000, k) && (exists|f: int|
                    0 <= f < k.len() && (#[trigger] k[f]).len() != 0) implies wrong[0](h)
                != together(k[0], sep) by {
                assert(collected(before, fields[0], 2000, k[0]));
                assert forall|i: int| 0 <= i < k[0].len() implies #[trigger] k[0][i] == x by {
                    assert(held(before, h, k[0][i]));
                }
                if k[0].len() > 1 {
                    assert(k[0][0] == k[0][1]);
                }
                assert(k[0] =~= seq![x]);
                let parts = Seq::new(
                    1,
                    |i: int|
                        if i == 0 {
                            k[0][i]
                        } else {
                            sep + k[0][i]
                        },
                );
                assert(parts =~= seq![x]);
                assert(joined(k[0], sep) == x);
            }
            assert(wrong[0](h) == Value::Str(y));
            assert(!bare(wrong[0])) by {
                assert(there(wrong[0](h)));
            }
        }
    }

    /// The last value there is, field by field.
    proof fn example_select_last(q: Asked, h: Text, n: Text)
        requires
            read(),
            h != n,
            h != "@timestamp"@,
            n != "@timestamp"@,
    {
        let time = "@timestamp"@;
        let first = set(set(int(time, 1), h, Value::Int(7)), n, Value::Int(1));
        let then = set(int(time, 2), n, Value::Int(2));
        let before = seq![first, then];
        let fields = seq![h, n];
        let row = set(int(h, 7), n, Value::Int(2));
        assert(fields[0] == h && fields[1] == n);
        assert(number_of(first(time)) == Value::Int(1));
        assert(number_of(then(time)) == Value::Int(2));
        assert(newer(then, first) && !newer(first, then));
        assert(there(before[0](h)));
        assert(latest_has(before, h, 0));
        assert(latest_has(before, n, 1));
        assert(select_last(q, before, fields, seq![row])) by {
            assert forall|m: Text| last_value(before, fields, m, #[trigger] seq![row][0](m)) by {
                if m == h {
                    assert(there(before[0](m)));
                } else if m == n {
                    assert(there(before[0](m)));
                } else {
                    assert(!fields.contains(m));
                }
            }
        }
        let wrong = set(int(h, 7), n, Value::Int(1));
        assert(!select_last(q, before, fields, seq![wrong])) by {
            assert(there(before[0](fields[0])));
            if select_last(q, before, fields, seq![wrong]) {
                assert(last_value(before, fields, n, seq![wrong][0](n)));
                assert(fields.contains(n));
                assert(there(before[0](n)));
                let i = choose|i: int| #[trigger]
                    latest_has(before, n, i) && wrong(n) == before[i](n);
                assert(there(before[1](n)));
                assert(i != 0);
            }
        }
    }

    /// The event of the greatest number (the case "selectFromMax takes the fields
    /// of one event").
    #[verifier::spinoff_prover]
    proof fn example_select_from_max(q: Asked, n: Text, u: Text)
        requires
            read(),
            n != u,
    {
        let before = seq![set(int(n, 1), u, Value::Int(10)), set(int(n, 5), u, Value::Int(20))];
        let include = seq![u];
        int_keys(1, 5);
        assert(number_of(before[0](n)) == Value::Int(1));
        assert(number_of(before[1](n)) == Value::Int(5));
        assert(extreme_event(before, n, include, false, true, 1));
        let after = seq![int(u, 20)];
        assert(select_from(q, before, n, include, true, after)) by {
            assert(picks(before[1], n, include, false));
            assert forall|m: Text| #[trigger]
                after[0](m) == if include.contains(m) {
                    before[1](m)
                } else {
                    Value::Missing
                } by {
                assert(include[0] == u);
            }
            assert(selected(q, before, n, include, false, true, after));
        }
        // and `selectFromMin()` the other one
        let least = seq![int(u, 10)];
        assert(select_from(q, before, n, include, false, least)) by {
            assert(picks(before[0], n, include, false));
            assert(extreme_event(before, n, include, false, false, 0));
            assert forall|m: Text| #[trigger]
                least[0](m) == if include.contains(m) {
                    before[0](m)
                } else {
                    Value::Missing
                } by {
                assert(include[0] == u);
            }
            assert(selected(q, before, n, include, false, false, least));
        }
        let wrong = seq![int(u, 10)];
        assert(!select_from(q, before, n, include, true, wrong)) by {
            assert forall|narrow: bool|
                !#[trigger] selected(q, before, n, include, narrow, true, wrong) by {
                assert(picks(before[1], n, include, narrow)) by {
                    assert(include[0] == u);
                }
                assert forall|i: int| #[trigger]
                    extreme_event(before, n, include, narrow, true, i) implies wrong[0](u)
                    != before[i](u) by {
                    assert(picks(before[1], n, include, narrow));
                }
                assert(include.contains(u)) by {
                    assert(include[0] == u);
                }
                if selected(q, before, n, include, narrow, true, wrong) {
                    let i = choose|i: int| #[trigger]
                        extreme_event(before, n, include, narrow, true, i) && forall|m: Text|
                         #[trigger]
                            wrong[0](m) == if include.contains(m) {
                                before[i](m)
                            } else {
                                Value::Missing
                            };
                    assert(wrong[0](u) == before[i](u));
                }
            }
        }
    }

    /// A share of the events, and the open answer for none.
    proof fn example_percentage(q: Asked, a: Text, c: Text)
        requires
            read(),
            (q.env.opened)("cql:percentage_of_none"@).value == Value::Str(a),
    {
        let before = seq![int(a, 1), nothing()];
        let condition = |e: Event| there(e(a));
        let share = real_value(before.filter(condition).len() as int, 2);
        let p = arithmetic(Operation::Multiply, share, Value::Int(100));
        assert(percentage(q, before, condition, c, seq![field(c, p)])) by {
            assert(shows(field(c, p), c, p));
        }
        assert(!percentage(q, before, condition, c, seq![str(c, c)])) by {
            assert(seq![str(c, c)][0](c) == Value::Str(c));
        }
        assert(percentage(q, Seq::empty(), condition, c, seq![str(c, a)])) by {
            assert(shows(str(c, a), c, Value::Str(a)));
        }
        assert(!percentage(q, Seq::empty(), condition, c, Seq::empty()));
    }

    /// `v[0]` and `v[1]` are two names, and no other element is one of them.
    proof fn elements_apart(v: Text, i: nat, j: nat)
        requires
            i < 10,
            i != j,
        ensures
            nth(v, i) != nth(v, j),
    {
        reveal_with_fuel(digits, 2);
        let (a, b) = (nth(v, i), nth(v, j));
        let at = v.len() as int + 1;
        assert(digits(i).len() == 1);
        assert(a[at] == digits(i)[0]);
        if j < 10 {
            assert(b[at] == digits(j)[0]);
        } else {
            assert(digits(j) == digits(j / 10) + seq![(('0' as u32) + (j % 10)) as u32 as char]);
            assert(digits(j / 10).len() >= 1) by {
                reveal_with_fuel(digits, 2);
            }
            assert(b.len() > a.len());
        }
    }

    /// An event whose array `v` is `x`.
    spec fn array_one(v: Text, x: Text) -> Event {
        field(nth(v, 0), Value::Str(x))
    }

    /// An event whose array `v` is `x`, `y`.
    spec fn array_two(v: Text, x: Text, y: Text) -> Event {
        set(array_one(v, x), nth(v, 1), Value::Str(y))
    }

    proof fn one_element(v: Text, x: Text)
        ensures
            ends_at(array_one(v, x), v, 1),
            length_of(array_one(v, x), v) == 1,
            reaches(array_one(v, x), v, 1),
            forall|n: nat| n > 1 ==> !#[trigger] reaches(array_one(v, x), v, n),
    {
        let e = array_one(v, x);
        elements_apart(v, 0, 1);
        elements_apart(v, 1, 0);
        assert forall|j: nat| j < 1 implies there(e(#[trigger] nth(v, j))) by {
            assert(j == 0);
        }
        assert forall|n: nat| n > 1 implies !#[trigger] reaches(e, v, n) by {
            assert(!there(e(nth(v, 1))));
        }
        ends_once(e, v, 1);
    }

    proof fn two_elements(v: Text, x: Text, y: Text)
        ensures
            ends_at(array_two(v, x, y), v, 2),
            length_of(array_two(v, x, y), v) == 2,
            reaches(array_two(v, x, y), v, 1),
            reaches(array_two(v, x, y), v, 2),
            forall|n: nat| n > 2 ==> !#[trigger] reaches(array_two(v, x, y), v, n),
    {
        let e = array_two(v, x, y);
        elements_apart(v, 0, 1);
        elements_apart(v, 0, 2);
        elements_apart(v, 1, 2);
        assert forall|j: nat| j < 2 implies there(e(#[trigger] nth(v, j))) by {
            assert(j == 0 || j == 1);
        }
        assert forall|n: nat| n > 2 implies !#[trigger] reaches(e, v, n) by {
            assert(!there(e(nth(v, 2))));
        }
        ends_once(e, v, 2);
    }

    /// An array ends at one place.
    proof fn ends_once(e: Event, v: Text, n: nat)
        requires
            ends_at(e, v, n),
        ensures
            length_of(e, v) == n,
    {
        let m = length_of(e, v);
        assert(ends_at(e, v, m));
        if m < n {
            assert(there(e(nth(v, m))));
        }
        if n < m {
            assert(there(e(nth(v, n))));
        }
    }

    /// The union of `[x]` and `[y, x]` is `x` and `y`; no other text is in it.
    proof fn example_array_union(q: Asked, v: Text, name: Text, x: Text, y: Text, z: Text)
        requires
            read(),
            x != y,
            z != x,
            z != y,
    {
        let before = seq![array_one(v, x), array_two(v, y, x)];
        one_element(v, x);
        two_elements(v, y, x);
        elements_apart(v, 0, 1);
        let d = seq![x, y];
        assert forall|t: Text| d.contains(t) <==> #[trigger] in_any(before, v)(t) by {
            if d.contains(t) {
                if t == x {
                    assert(reaches(before[0], v, 0nat + 1) && text_of(before[0](nth(v, 0))) == x);
                    assert(array_holds(before[0], v, t));
                } else {
                    assert(t == y);
                    assert(reaches(before[1], v, 0nat + 1) && text_of(before[1](nth(v, 0))) == y);
                    assert(array_holds(before[1], v, t));
                }
            }
            if in_any(before, v)(t) {
                let k = choose|k: int|
                    0 <= k < before.len() && array_holds(#[trigger] before[k], v, t);
                let i = choose|i: nat|
                    reaches(before[k], v, i + 1) && text_of(before[k](#[trigger] nth(v, i))) == t;
                if k == 0 {
                    assert(i == 0);
                    assert(t == x);
                    assert(d[0] == t);
                } else {
                    assert(i == 0 || i == 1);
                    assert(d[0] == x && d[1] == y);
                }
            }
        }
        assert(listing(d, in_any(before, v)));
        let elements = d.map_values(|t: Text| Value::Str(t));
        let row = set(array_one(name, x), nth(name, 1), Value::Str(y));
        elements_apart(name, 0, 1);
        assert(array_shows(row, name, elements)) by {
            assert forall|i: int| 0 <= i < elements.len() implies row(
                #[trigger] nth(name, i as nat),
            ) == elements[i] by {
                assert(i == 0 || i == 1);
            }
            assert forall|n: Text| #[trigger] there(row(n)) implies exists|i: int|
                0 <= i < elements.len() && n == #[trigger] nth(name, i as nat) by {
                if n == nth(name, 1) {
                    assert(n == nth(name, 1int as nat));
                } else {
                    assert(n == nth(name, 0int as nat));
                }
            }
        }
        assert(array_union(q, before, v, name, seq![row]));
        let wrong = array_one(name, z);
        assert(!array_union(q, before, v, name, seq![wrong])) by {
            assert forall|other: Seq<Text>| #[trigger]
                listing(other, in_any(before, v)) implies !texts_given(
                q,
                before,
                other,
                name,
                seq![wrong],
            ) by {
                assert(in_any(before, v)(x)) by {
                    assert(d.contains(x)) by {
                        assert(d[0] == x);
                    }
                }
                assert(other.contains(x));
                if texts_given(q, before, other, name, seq![wrong]) {
                    let shown = other.map_values(|t: Text| Value::Str(t));
                    assert(array_shows(wrong, name, shown));
                    assert(wrong(nth(name, 0int as nat)) == shown[0]);
                    assert(other[0] == z);
                    assert(in_any(before, v)(other[0])) by {
                        assert(other.contains(other[0]));
                    }
                    assert(d.contains(z));
                }
            }
        }
    }

    /// Only the text of both arrays is in the intersection.
    proof fn example_array_intersection(q: Asked, v: Text, name: Text, x: Text, y: Text)
        requires
            read(),
            x != y,
    {
        let before = seq![array_one(v, x), array_two(v, y, x)];
        one_element(v, x);
        two_elements(v, y, x);
        elements_apart(v, 0, 1);
        let d = seq![x];
        assert(array_holds(before[0], v, x)) by {
            assert(reaches(before[0], v, 0nat + 1) && text_of(before[0](nth(v, 0))) == x);
        }
        assert(array_holds(before[1], v, x)) by {
            assert(reaches(before[1], v, 1nat + 1) && text_of(before[1](nth(v, 1))) == x);
        }
        assert forall|t: Text| #[trigger] in_every(q, before, v, t) implies t == x by {
            assert(reaches(before[0], v, 1));
            assert(array_holds(before[0], v, t));
            let i = choose|i: nat|
                reaches(before[0], v, i + 1) && text_of(before[0](#[trigger] nth(v, i))) == t;
            assert(i == 0);
        }
        assert forall|t: Text| d.contains(t) <==> #[trigger] in_all(q, before, v)(t) by {
            if d.contains(t) {
                assert(t == x);
                assert(in_every(q, before, v, t));
            }
            if in_all(q, before, v)(t) {
                assert(d[0] == t);
            }
        }
        assert(listing(d, in_all(q, before, v)));
        let elements = d.map_values(|t: Text| Value::Str(t));
        let row = array_one(name, x);
        assert(array_shows(row, name, elements)) by {
            assert forall|n: Text| #[trigger] there(row(n)) implies exists|i: int|
                0 <= i < elements.len() && n == #[trigger] nth(name, i as nat) by {
                assert(n == nth(name, 0int as nat));
            }
        }
        assert(array_intersection(q, before, v, name, seq![row]));
        let wrong = array_one(name, y);
        assert(!array_intersection(q, before, v, name, seq![wrong])) by {
            assert forall|other: Seq<Text>| #[trigger]
                listing(other, in_all(q, before, v)) implies !texts_given(
                q,
                before,
                other,
                name,
                seq![wrong],
            ) by {
                if texts_given(q, before, other, name, seq![wrong]) {
                    assert(in_all(q, before, v)(x)) by {
                        assert(d[0] == x);
                        assert(d.contains(x));
                    }
                    assert(other.contains(x));
                    let shown = other.map_values(|t: Text| Value::Str(t));
                    assert(array_shows(wrong, name, shown));
                    assert(wrong(nth(name, 0int as nat)) == shown[0]);
                    assert(other.contains(other[0]));
                    assert(in_all(q, before, v)(other[0]));
                    assert(other[0] == y);
                }
            }
        }
    }

    /// Every element of every event reaches the function; an event without the
    /// array gives none.
    proof fn example_array_reduce_all(q: Asked, v: Text, var: Text, x: Text, y: Text, c: Text)
        requires
            read(),
            var != c,
    {
        let before = seq![array_one(v, x), nothing()];
        one_element(v, x);
        ends_once(nothing(), v, 0);
        let of: Function = |events: Events, rows: Events| rows == seq![int(c, events.len() as int)];
        let first = elements_of(before[0], v, var);
        let second_ = elements_of(before[1], v, var);
        let all = before.map_values(|e: Event| elements_of(e, v, var));
        assert(all =~= seq![first, second_]);
        flatten_two(first, second_);
        assert((first + second_).len() == 1);
        assert(gives(of, all.flatten(), seq![int(c, 1)]));
        assert(array_reduce_all(q, before, v, var, of, seq![int(c, 1)]));
        assert(!array_reduce_all(q, before, v, var, of, seq![int(c, 2)])) by {
            assert(seq![int(c, 2)][0](c) != seq![int(c, 1)][0](c));
        }
    }

    /// A column for each place, up to the longest array.
    proof fn example_array_reduce_column(q: Asked, v: Text, var: Text, name: Text, c: Text)
        requires
            read(),
    {
        let before = seq![array_one(v, var), array_two(v, var, var)];
        one_element(v, var);
        two_elements(v, var, var);
        let of: Function = |events: Events, rows: Events| rows == seq![int(c, events.len() as int)];
        reveal_with_fuel(Seq::filter, 3);
        assert(before.drop_last() =~= seq![before[0]]);
        assert(seq![before[0]].drop_last() =~= Seq::<Event>::empty());
        assert forall|i: nat| i < 3 implies #[trigger] column(before, v, var, i).len() == 2 - i by {
            if i == 0 {
                assert(before.filter(|e: Event| reaches(e, v, i + 1)) =~= before);
            } else if i == 1 {
                assert(!reaches(before[0], v, i + 1));
                assert(before.filter(|e: Event| reaches(e, v, i + 1)) =~= seq![before[1]]);
            } else {
                assert(!reaches(before[0], v, i + 1));
                assert(!reaches(before[1], v, i + 1));
                assert(before.filter(|e: Event| reaches(e, v, i + 1)) =~= Seq::<Event>::empty());
            }
        }
        let given = seq![seq![int(c, 2)], seq![int(c, 1)]];
        assert(column(before, v, var, 0).len() == 2);
        assert(column(before, v, var, 1).len() == 1);
        assert(column(before, v, var, 2).len() == 0);
        assert(columns(before, v, var, of, given));
        let elements = seq![Value::Int(2), Value::Int(1)];
        let row = set(field(nth(name, 0), Value::Int(2)), nth(name, 1), Value::Int(1));
        elements_apart(name, 0, 1);
        let shown = Seq::new(
            given.len(),
            |i: int|
                if given[i].len() == 1 {
                    given[i][0](c)
                } else {
                    Value::Missing
                },
        );
        assert(shown =~= elements);
        assert(array_shows(row, name, elements)) by {
            assert forall|i: int| 0 <= i < elements.len() implies row(
                #[trigger] nth(name, i as nat),
            ) == elements[i] by {
                assert(i == 0 || i == 1);
            }
            assert forall|n: Text| #[trigger] there(row(n)) implies exists|i: int|
                0 <= i < elements.len() && n == #[trigger] nth(name, i as nat) by {
                if n == nth(name, 1) {
                    assert(n == nth(name, 1int as nat));
                } else {
                    assert(n == nth(name, 0int as nat));
                }
            }
        }
        assert(array_reduce_column(q, before, v, var, of, c, name, seq![row]));
        let wrong = field(nth(name, 0), Value::Int(2));
        assert(!array_reduce_column(q, before, v, var, of, c, name, seq![wrong])) by {
            assert forall|other: Seq<Events>| #[trigger]
                columns(before, v, var, of, other) implies other.len() == 2 by {
                if other.len() > 2 {
                    assert(other[2].len() <= 1);
                    assert(column(before, v, var, 2).len() > 0);
                }
                if other.len() < 2 {
                    assert(column(before, v, var, other.len()).len() == 0);
                }
            }
            assert forall|other: Seq<Events>| #[trigger]
                columns(before, v, var, of, other) && other.len() > 0 implies !array_shows(
                wrong,
                name,
                Seq::new(
                    other.len(),
                    |i: int|
                        if other[i].len() == 1 {
                            other[i][0](c)
                        } else {
                            Value::Missing
                        },
                ),
            ) by {
                let s = Seq::new(
                    other.len(),
                    |i: int|
                        if other[i].len() == 1 {
                            other[i][0](c)
                        } else {
                            Value::Missing
                        },
                );
                assert(gives(of, column(before, v, var, 1int as nat), other[1]));
                assert(s[1] == Value::Int(1));
                assert(!there(wrong(nth(name, 1int as nat))));
            }
        }
    }

    /// The events that lack `u` are a group of their own.
    proof fn example_group_by(q: Asked, u: Text, c: Text, a: Text)
        requires
            read(),
            u != c,
    {
        let before = seq![str(u, a), nothing()];
        let fields = seq![u];
        let of: Function = |events: Events, rows: Events| rows == seq![int(c, events.len() as int)];
        let groups = seq![seq![0int], seq![1int]];
        let labels = seq![str(u, a), nothing()];
        assert(fields[0] == u);
        assert(!same_keys(before[0], before[1], fields)) by {
            assert(!same(before[0](fields[0]), before[1](fields[0])));
        }
        assert(grouping(before, by_fields(fields), groups));
        assert(fits(before, fields, 20000)) by {
            let kinds = before;
            assert forall|k: int| 0 <= k < before.len() implies of_a_kind(
                #[trigger] before[k],
                fields,
                kinds,
            ) by {
                assert(same_keys(before[k], kinds[k], fields));
            }
            assert(all_of_kinds(before, fields, kinds));
        }
        assert(complete(before, groups)) by {
            assert forall|k: int| 0 <= k < before.len() implies #[trigger] in_a_group(
                groups,
                k,
            ) by {
                assert(groups[k][0] == k);
                assert(groups[k].contains(k));
            }
        }
        assert forall|g: int| 0 <= g < groups.len() implies key_row(
            #[trigger] labels[g],
            before[groups[g][0]],
            fields,
        ) by {
            assert forall|n: Text|
                if fields.contains(n) {
                    same(#[trigger] labels[g](n), before[groups[g][0]](n))
                } else {
                    !there(labels[g](n))
                } by {
                if n == u {
                    assert(fields.contains(n));
                }
            }
        }
        assert(grouped(before, fields, 20000, groups, labels));
        let inputs = groups.map_values(|s: Seq<int>| at_places(before, s));
        let given = seq![seq![int(c, 1)], seq![int(c, 1)]];
        let row0 = set(str(u, a), c, Value::Int(1));
        let row1 = int(c, 1);
        let parts = seq![seq![row0], seq![row1]];
        assert(inputs[0] =~= seq![before[0]]);
        assert(inputs[1] =~= seq![before[1]]);
        assert(labelled(labels[0], given[0], parts[0])) by {
            let two = seq![labels[0], filled(given[0])[0]];
            assert(combined(two, row0)) by {
                assert forall|n: Text| #[trigger] there(row0(n)) implies exists|i: int|
                    0 <= i < two.len() && row0(n) == (#[trigger] two[i])(n) by {
                    if n == c {
                        assert(row0(n) == two[1](n));
                    } else {
                        assert(row0(n) == two[0](n));
                    }
                }
            }
        }
        assert(labelled(labels[1], given[1], parts[1])) by {
            unlabelled_rows(given[1]);
        }
        assert(group_rows(inputs, labels, of, given, parts));
        flatten_two(parts[0], parts[1]);
        let after = seq![row0, row1];
        assert(parts.flatten() =~= after);
        assert(per_group(inputs, labels, of, after));
        assert(group_by(q, before, fields, of, 20000, after));
        // never one group for both
        let wrong = seq![set(str(u, a), c, Value::Int(2))];
        assert(!group_by(q, before, fields, of, 20000, wrong)) by {
            assert forall|gs: Seq<Seq<int>>, ls: Seq<Event>| #[trigger]
                grouped(before, fields, 20000, gs, ls) && per_group(
                    gs.map_values(|s: Seq<int>| at_places(before, s)),
                    ls,
                    of,
                    wrong,
                ) implies false by {
                assert(in_a_group(gs, 0));
                assert(in_a_group(gs, 1));
                let g = choose|g: int| 0 <= g < gs.len() && (#[trigger] gs[g]).contains(0);
                let h = choose|h: int| 0 <= h < gs.len() && (#[trigger] gs[h]).contains(1);
                if gs.len() < 2 {
                    assert(g == 0 && h == 0);
                    let i = choose|i: int| 0 <= i < gs[0].len() && gs[0][i] == 0;
                    let j = choose|j: int| 0 <= j < gs[0].len() && gs[0][j] == 1;
                    assert(same_keys(before[gs[0][i]], before[gs[0][0]], fields));
                    assert(same_keys(before[gs[0][j]], before[gs[0][0]], fields));
                    assert(same(before[0](fields[0]), before[1](fields[0])));
                }
                two_groups(gs.map_values(|s: Seq<int>| at_places(before, s)), ls, of, wrong);
            }
        }
    }

    /// Two functions of one row each give one row.
    proof fn example_stats(q: Asked, a: Text, b: Text)
        requires
            read(),
            a != b,
    {
        let before = seq![nothing()];
        let first: Function = |events: Events, rows: Events| rows == seq![int(a, 1)];
        let other: Function = |events: Events, rows: Events| rows == seq![int(b, 2)];
        let of = seq![first, other];
        let results = seq![seq![int(a, 1)], seq![int(b, 2)]];
        let row = set(int(a, 1), b, Value::Int(2));
        let choices = seq![seq![0int, 0int]];
        assert(of[0] == first && of[1] == other);
        assert(answered(before, of, results));
        assert(chosen(results, choices[0]) =~= seq![int(a, 1), int(b, 2)]);
        assert(combined(chosen(results, choices[0]), row)) by {
            let two = chosen(results, choices[0]);
            assert forall|n: Text| #[trigger] there(row(n)) implies exists|i: int|
                0 <= i < two.len() && row(n) == (#[trigger] two[i])(n) by {
                if n == b {
                    assert(row(n) == two[1](n));
                } else {
                    assert(row(n) == two[0](n));
                }
            }
        }
        assert forall|p: Seq<int>| #[trigger] choice(results, p) implies choices.contains(p) by {
            assert(filled(results[0]).len() == 1 && filled(results[1]).len() == 1);
            assert(p =~= choices[0]);
        }
        assert(choice(results, choices[0]));
        assert(product(results, choices, seq![row]));
        assert(stats(q, before, of, seq![row]));
        // never a row for each
        let wrong = seq![int(a, 1), int(b, 2)];
        assert(!stats(q, before, of, wrong)) by {
            assert forall|r: Seq<Events>, c: Seq<Seq<int>>| #[trigger]
                answered(before, of, r) && #[trigger] product(r, c, wrong) implies false by {
                assert(gives(of[0], before, r[0]));
                assert(gives(of[1], before, r[1]));
                assert(filled(r[0]).len() == 1 && filled(r[1]).len() == 1);
                assert(choice(r, c[0]));
                assert(choice(r, c[1]));
                assert(c[0] =~= seq![0int, 0int]);
                assert(c[1] =~= seq![0int, 0int]);
            }
        }
    }

    /// "If any of the subaggregators outputs zero rows, it is taken as it is outputting
    /// a single empty row" (functions-stats): `[min(n), max(n)]` of an event without `n`
    /// is one empty row, never none.
    proof fn example_stats_of_none(q: Asked, n: Text, a: Text, b: Text)
        requires
            read(),
    {
        let before = seq![nothing()];
        let low: Function = |events: Events, rows: Events| min(q, events, n, a, rows);
        let high: Function = |events: Events, rows: Events| max(q, events, n, b, rows);
        let of = seq![low, high];
        reveal_with_fuel(Seq::filter, 2);
        let mapped = before.map_values(|e: Event| number_of(e(n)));
        assert(number_of(before[0](n)) == number_of(Value::Missing));
        assert(mapped.drop_last() =~= Seq::<Value>::empty());
        assert(numbers_of(before, n) =~= Seq::<Value>::empty());
        assert(extreme(Seq::<Value>::empty(), false) == Value::Missing);
        assert(extreme(Seq::<Value>::empty(), true) == Value::Missing);
        let none = Seq::<Event>::empty();
        let results = seq![none, none];
        assert(of[0] == low && of[1] == high);
        assert(min(q, before, n, a, none));
        assert(max(q, before, n, b, none));
        assert(answered(before, of, results));
        let row = nothing();
        let choices = seq![seq![0int, 0int]];
        assert(chosen(results, choices[0]) =~= seq![nothing(), nothing()]);
        assert(combined(chosen(results, choices[0]), row));
        assert forall|p: Seq<int>| #[trigger] choice(results, p) implies choices.contains(p) by {
            assert(p =~= choices[0]);
        }
        assert(choice(results, choices[0]));
        assert(product(results, choices, seq![row]));
        assert(stats(q, before, of, seq![row]));
        // never no row: each function stands for one row at least
        assert(!stats(q, before, of, none)) by {
            assert forall|r: Seq<Events>, c: Seq<Seq<int>>| #[trigger]
                answered(before, of, r) && #[trigger] product(r, c, none) implies false by {
                assert(filled(r[0]).len() >= 1 && filled(r[1]).len() >= 1);
                assert(choice(r, seq![0int, 0int]));
            }
        }
    }

    /// `groupBy([], …)` of no events: no row, or the function's row for no events, as no
    /// page says which; with a field, no row.
    proof fn example_group_by_none(q: Asked, u: Text, c: Text)
        requires
            read(),
    {
        let before = Seq::<Event>::empty();
        let of: Function = |events: Events, rows: Events| rows == seq![int(c, events.len() as int)];
        let none = Seq::<Event>::empty();
        let groups = Seq::<Seq<int>>::empty();
        let labels = Seq::<Event>::empty();
        assert(fits(before, Seq::empty(), 20000)) by {
            assert(all_of_kinds(before, Seq::empty(), Seq::<Event>::empty()));
        }
        assert(grouped(before, Seq::empty(), 20000, groups, labels));
        let inputs = groups.map_values(|s: Seq<int>| at_places(before, s));
        assert(inputs =~= Seq::<Events>::empty());
        assert(group_rows(inputs, labels, of, Seq::empty(), Seq::empty()));
        assert(Seq::<Events>::empty().flatten() =~= none) by {
            reveal_with_fuel(Seq::flatten, 1);
        }
        assert(per_group(inputs, labels, of, none));
        assert(group_by(q, before, Seq::empty(), of, 20000, none));
        // one group of no events
        let row = int(c, 0);
        let given = seq![seq![row]];
        let parts = seq![seq![row]];
        assert(labelled(nothing(), given[0], parts[0])) by {
            let two = seq![nothing(), filled(given[0])[0]];
            assert(combined(two, row)) by {
                assert forall|m: Text| #[trigger] there(row(m)) implies exists|i: int|
                    0 <= i < two.len() && row(m) == (#[trigger] two[i])(m) by {
                    assert(row(m) == two[1](m));
                }
            }
        }
        assert(group_rows(seq![before], seq![nothing()], of, given, parts));
        flatten_one(parts[0]);
        assert(per_group(seq![before], seq![nothing()], of, seq![row]));
        assert(group_by(q, before, Seq::empty(), of, 20000, seq![row]));
        // by a field, no group of no events
        assert(!group_by(q, before, seq![u], of, 20000, seq![row])) by {
            assert forall|gs: Seq<Seq<int>>, ls: Seq<Event>| #[trigger]
                grouped(before, seq![u], 20000, gs, ls) && per_group(
                    gs.map_values(|s: Seq<int>| at_places(before, s)),
                    ls,
                    of,
                    seq![row],
                ) implies false by {
                if gs.len() > 0 {
                    let first = gs[0];
                    assert(first.len() > 0 && places(first, before.len()));
                    assert(0 <= first[0] < before.len());
                }
                let ins = gs.map_values(|s: Seq<int>| at_places(before, s));
                let (given, parts) = choose|given: Seq<Events>, parts: Seq<Events>| #[trigger]
                    group_rows(ins, ls, of, given, parts) && seq![row] == parts.flatten();
                assert(parts =~= Seq::<Events>::empty());
                reveal_with_fuel(Seq::flatten, 1);
            }
        }
    }

    /// `top(u, limit=1)` keeps the value of two events, not that of one.
    #[verifier::spinoff_prover]
    proof fn example_top(q: Asked, u: Text, c: Text, a: Text, b: Text)
        requires
            read(),
            u != c,
            a != b,
    {
        let before = seq![str(u, a), str(u, a), str(u, b)];
        let fields = seq![u];
        assert(fields[0] == u);
        assert(present_in(before, fields) =~= before) by {
            reveal_with_fuel(Seq::filter, 4);
            assert(has_all(str(u, a), fields));
            assert(has_all(str(u, b), fields));
            assert(before.drop_last() =~= seq![before[0], before[1]]);
            assert(before.drop_last().drop_last() =~= seq![before[0]]);
            assert(before.drop_last().drop_last().drop_last() =~= Seq::<Event>::empty());
        }
        assert(same_keys(before[1], before[0], fields));
        assert(!same_keys(before[0], before[2], fields)) by {
            assert(!same(before[0](fields[0]), before[2](fields[0])));
        }
        assert(fits(before, fields, top_exact())) by {
            let kinds = seq![before[0], before[2]];
            assert forall|k: int| 0 <= k < before.len() implies of_a_kind(
                #[trigger] before[k],
                fields,
                kinds,
            ) by {
                let r = if k < 2 {
                    0int
                } else {
                    1int
                };
                assert(same_keys(before[k], kinds[r], fields));
            }
            assert(all_of_kinds(before, fields, kinds));
        }
        let groups = seq![seq![0int, 1int], seq![2int]];
        assert(grouping(before, by_fields(fields), groups));
        assert(complete(before, groups)) by {
            assert forall|k: int| 0 <= k < before.len() implies #[trigger] in_a_group(
                groups,
                k,
            ) by {
                if k < 2 {
                    assert(groups[0][k] == k);
                    assert(groups[0].contains(k));
                } else {
                    assert(groups[1][0] == k);
                    assert(groups[1].contains(k));
                }
            }
        }
        let weigh = weigh_count();
        let shown = seq![0int];
        let said = seq![Value::Int(2)];
        int_keys(1, 2);
        assert(at_places(before, groups[0]).len() == 2);
        assert(ranked(before, groups, weigh, 1, shown, said, true)) by {
            assert forall|g: int, i: int|
                0 <= g < groups.len() && !shown.contains(g) && 0 <= i < shown.len() implies !more(
                #[trigger] weight_of(before, groups, weigh, g),
                #[trigger] said[i],
            ) by {
                assert(shown[0] == 0);
                assert(g == 1);
                assert(at_places(before, groups[1]).len() == 1);
            }
        }
        let labels = seq![str(u, a)];
        assert(key_row(labels[0], before[groups[shown[0]][0]], fields)) by {
            assert forall|n: Text|
                if fields.contains(n) {
                    same(#[trigger] labels[0](n), before[0](n))
                } else {
                    !there(labels[0](n))
                } by {
                if n == u {
                    assert(fields.contains(n));
                }
            }
        }
        let row = set(str(u, a), c, Value::Int(2));
        let parts = seq![labels[0], set(nothing(), c, said[0])];
        assert(combined(parts, row)) by {
            assert forall|n: Text| #[trigger] there(row(n)) implies exists|i: int|
                0 <= i < parts.len() && row(n) == (#[trigger] parts[i])(n) by {
                if n == c {
                    assert(row(n) == parts[1](n));
                } else {
                    assert(row(n) == parts[0](n));
                }
            }
        }
        assert(top_rows(before, fields, 1, weigh, c, None, groups, shown, said, labels, seq![row]));
        assert(top(q, before, fields, 1, weigh, c, None, seq![row]));
        // the value of one event is not on top
        let wrong = set(str(u, b), c, Value::Int(1));
        assert(!top(q, before, fields, 1, weigh, c, None, seq![wrong])) by {
            assert forall|gs: Seq<Seq<int>>, sh: Seq<int>, sd: Seq<Value>, ls: Seq<Event>|
                !#[trigger] top_rows(
                    before,
                    fields,
                    1,
                    weigh,
                    c,
                    None,
                    gs,
                    sh,
                    sd,
                    ls,
                    seq![wrong],
                ) by {
                if top_rows(before, fields, 1, weigh, c, None, gs, sh, sd, ls, seq![wrong]) {
                    // the group of the first event holds the second one too
                    assert(in_a_group(gs, 0));
                    assert(in_a_group(gs, 1));
                    let g = choose|g: int| 0 <= g < gs.len() && (#[trigger] gs[g]).contains(0);
                    let h = choose|h: int| 0 <= h < gs.len() && (#[trigger] gs[h]).contains(1);
                    let i = choose|i: int| 0 <= i < gs[g].len() && gs[g][i] == 0;
                    let j = choose|j: int| 0 <= j < gs[h].len() && gs[h][j] == 1;
                    assert(same_keys(before[gs[g][i]], before[gs[g][0]], fields));
                    assert(same_keys(before[gs[h][j]], before[gs[h][0]], fields));
                    let (eg, eh) = (before[gs[g][0]], before[gs[h][0]]);
                    assert(same(before[0](fields[0]), eg(fields[0])));
                    assert(same(before[1](fields[0]), eh(fields[0])));
                    if g != h {
                        assert(same_keys(eg, eh, fields));
                    }
                    assert(g == h);
                    assert(i != j);
                    assert(gs[g].len() >= 2);
                    // the row shown is that of the event with `b`
                    assert(combined(seq![ls[0], set(nothing(), c, sd[0])], seq![wrong][0]));
                    let two = seq![ls[0], set(nothing(), c, sd[0])];
                    let top_group = sh[0];
                    assert(key_row(ls[0], before[gs[sh[0]][0]], fields));
                    assert(fields.contains(u));
                    assert(same(ls[0](u), before[gs[top_group][0]](u)));
                    assert(there(two[0](u)));
                    assert(same(wrong(u), two[0](u)));
                    assert(wrong(u) == Value::Str(b));
                    assert(0 <= sh[0] < gs.len());
                    let first = gs[top_group][0];
                    assert(places(gs[top_group], before.len()));
                    assert(0 <= first < 3);
                    assert(text_of(before[first](u)) == b);
                    assert(first == 2) by {
                        assert(before[0](u) == Value::Str(a) && before[1](u) == Value::Str(a));
                    }
                    assert(g != top_group) by {
                        if g == top_group {
                            assert(same(before[0](fields[0]), before[2](fields[0])));
                        }
                    }
                    assert(!sh.contains(g));
                    // and it has one event
                    assert(gs[top_group] =~= seq![2int]) by {
                        assert forall|m: int| 0 <= m < gs[top_group].len() implies gs[top_group][m]
                            == 2 by {
                            assert(same_keys(before[gs[top_group][m]], before[first], fields));
                            assert(same(before[gs[top_group][m]](fields[0]), before[2](fields[0])));
                        }
                        if gs[top_group].len() > 1 {
                            assert(gs[top_group][0] < gs[top_group][1]);
                        }
                    }
                    assert(sd[0] == Value::Int(1));
                    int_keys(gs[g].len() as int, 1);
                    assert(more(weight_of(before, gs, weigh, g), sd[0]));
                }
            }
        }
    }

    /// An event at a time, in milliseconds.
    spec fn at_time(t: int) -> Event {
        int("@timestamp"@, t)
    }

    /// Events at 1, 2 and 11 are two spans of 10 ("bucket counts by span of time").
    #[verifier::spinoff_prover]
    proof fn example_bucket(q: Asked, c: Text)
        requires
            read(),
            c != "_bucket"@,
            !second(q.env, "cql:empty_bucket"@),
    {
        let time = "@timestamp"@;
        let before = seq![at_time(1), at_time(2), at_time(11)];
        let fields = Seq::<Text>::empty();
        let of: Function = |events: Events, rows: Events| rows == seq![int(c, events.len() as int)];
        assert forall|k: int| 0 <= k < before.len() implies timed(#[trigger] before[k], time) by {}
        let kinds = seq![before[0]];
        assert forall|e: Event| of_a_kind(e, fields, kinds) by {
            assert(same_keys(e, kinds[0], fields));
        }
        assert(millis(before[0], time) == 1 && millis(before[1], time) == 2);
        assert(millis(before[2], time) == 11);
        reveal_with_fuel(Seq::filter, 4);
        assert(before.drop_last() =~= seq![before[0], before[1]]);
        assert(before.drop_last().drop_last() =~= seq![before[0]]);
        assert(before.drop_last().drop_last().drop_last() =~= Seq::<Event>::empty());
        let cells = seq![(0int, before[0]), (10int, before[2])];
        assert(start_of(before[0], 0, 10) == 0 && start_of(before[1], 0, 10) == 0);
        assert(start_of(before[2], 0, 10) == 10);
        assert(in_cell(before[0], cells[0], fields, 0, 10));
        assert(in_cell(before[1], cells[0], fields, 0, 10));
        assert(in_cell(before[2], cells[1], fields, 0, 10));
        let first = cell_events(before, cells[0], fields, 0, 10);
        let then = cell_events(before, cells[1], fields, 0, 10);
        assert(first =~= seq![before[0], before[1]]);
        assert(then =~= seq![before[2]]);
        assert(series_kept(before, fields, 10, kinds, before)) by {
            assert(before.filter(|e: Event| of_a_kind(e, fields, kinds)) =~= before);
        }
        assert(cells_of(q, before, fields, 0, 10, cells)) by {
            assert forall|k: int| 0 <= k < before.len() implies exists|d: int|
                0 <= d < cells.len() && in_cell(
                    #[trigger] before[k],
                    #[trigger] cells[d],
                    fields,
                    0,
                    10,
                ) by {
                let d = if k < 2 {
                    0int
                } else {
                    1int
                };
                assert(in_cell(before[k], cells[d], fields, 0, 10));
            }
        }
        let inputs = cells.map_values(|d: (int, Event)| cell_events(before, d, fields, 0, 10));
        let labels = cells.map_values(|d: (int, Event)| cell_label(d, fields));
        assert(inputs =~= seq![first, then]);
        let given = seq![seq![int(c, 2)], seq![int(c, 1)]];
        let row0 = set(int("_bucket"@, 0), c, Value::Int(2));
        let row1 = set(int("_bucket"@, 10), c, Value::Int(1));
        let parts = seq![seq![row0], seq![row1]];
        let rows = seq![row0, row1];
        assert forall|g: int| 0 <= g < 2 implies labelled(
            #[trigger] labels[g],
            given[g],
            parts[g],
        ) by {
            let row = rows[g];
            let two = seq![labels[g], filled(given[g])[0]];
            assert(parts[g][0] == row);
            assert(combined(two, row)) by {
                assert forall|m: Text| #[trigger] there(row(m)) implies exists|i: int|
                    0 <= i < two.len() && row(m) == (#[trigger] two[i])(m) by {
                    if m == c {
                        assert(row(m) == two[1](m));
                    } else {
                        assert(row(m) == two[0](m));
                    }
                }
            }
        }
        assert(group_rows(inputs, labels, of, given, parts));
        flatten_two(parts[0], parts[1]);
        assert(parts.flatten() =~= rows);
        assert(per_group(inputs, labels, of, rows));
        assert(origin_allowed(Some(0), 10, 0));
        assert(bucketed(
            q,
            before,
            Some(10),
            Some(0),
            fields,
            of,
            10,
            0,
            10,
            kinds,
            before,
            cells,
            rows,
        ));
        assert(bucket(q, before, Some(10), Some(0), fields, of, 10, rows));
        assert(time_chart(q, before, None, Some(10), Some(0), of, 10, rows));
        example_bucket_refused(q, c);
    }

    /// The same events are never one span for all three.
    #[verifier::spinoff_prover]
    proof fn example_bucket_refused(q: Asked, c: Text)
        requires
            read(),
            c != "_bucket"@,
            !second(q.env, "cql:empty_bucket"@),
    {
        let time = "@timestamp"@;
        let before = seq![at_time(1), at_time(2), at_time(11)];
        let fields = Seq::<Text>::empty();
        let of: Function = |events: Events, rows: Events| rows == seq![int(c, events.len() as int)];
        assert forall|k: int| 0 <= k < before.len() implies timed(#[trigger] before[k], time) by {}
        let kinds = seq![before[0]];
        assert forall|e: Event| of_a_kind(e, fields, kinds) by {
            assert(same_keys(e, kinds[0], fields));
        }
        assert(millis(before[0], time) == 1 && millis(before[1], time) == 2);
        assert(millis(before[2], time) == 11);
        // never one span for all three
        let wrong = seq![set(int("_bucket"@, 0), c, Value::Int(3))];
        assert(!bucket(q, before, Some(10), Some(0), fields, of, 10, wrong)) by {
            assert forall|o: int, w: int, ks: Seq<Event>, kept: Events, cs: Seq<(int, Event)>|
             #[trigger]
                bucketed(
                    q,
                    before,
                    Some(10),
                    Some(0),
                    fields,
                    of,
                    10,
                    o,
                    w,
                    ks,
                    kept,
                    cs,
                    wrong,
                ) implies false by {
                assert(fits(before, fields, 10)) by {
                    assert(all_of_kinds(before, fields, kinds));
                }
                assert(kept == before);
                assert(w == 10 && o % 10 == 0);
                assert(start_of(before[0], o, 10) == 0);
                assert(start_of(before[2], o, 10) == 10);
                let d = choose|d: int|
                    0 <= d < cs.len() && in_cell(before[0], #[trigger] cs[d], fields, o, 10);
                let e = choose|e: int|
                    0 <= e < cs.len() && in_cell(before[2], #[trigger] cs[e], fields, o, 10);
                assert(exists|d: int|
                    0 <= d < cs.len() && in_cell(before[0], #[trigger] cs[d], fields, o, 10));
                assert(exists|e: int|
                    0 <= e < cs.len() && in_cell(before[2], #[trigger] cs[e], fields, o, 10));
                assert(d != e);
                two_groups(
                    cs.map_values(|x: (int, Event)| cell_events(kept, x, fields, o, w)),
                    cs.map_values(|x: (int, Event)| cell_label(x, fields)),
                    of,
                    wrong,
                );
            }
            assert(timed(before[0], time) && timed(before[1], time) && timed(before[2], time));
        }
        assert(!time_chart(q, before, None, Some(10), Some(0), of, 10, wrong));
    }

    /// A row for each pair of a source and a target.
    proof fn example_sankey(q: Asked, m: Text, p: Text, a: Text, b: Text, z: Text)
        requires
            read(),
            m != p,
            a != b,
            !second(q.env, "cql:sankey_missing"@),
    {
        let (source, target, weight) = ("source"@, "target"@, "weight"@);
        reveal_strlit("source");
        reveal_strlit("target");
        reveal_strlit("weight");
        assert(source != weight) by {
            assert(source[0] != weight[0]);
        }
        assert(target != weight) by {
            assert(target[0] != weight[0]);
        }
        assert(source != target) by {
            assert(source[0] != target[0]);
        }
        let before = seq![set(str(m, a), p, Value::Str(z)), set(str(m, b), p, Value::Str(z))];
        let fields = seq![m, p];
        assert(fields[0] == m && fields[1] == p);
        assert(!same_keys(before[0], before[1], fields)) by {
            assert(!same(before[0](fields[0]), before[1](fields[0])));
        }
        let groups = seq![seq![0int], seq![1int]];
        assert(grouping(before, by_fields(fields), groups));
        assert(complete(before, groups)) by {
            assert forall|k: int| 0 <= k < before.len() implies #[trigger] in_a_group(
                groups,
                k,
            ) by {
                assert(groups[k][0] == k);
                assert(groups[k].contains(k));
            }
        }
        let weigh = weigh_count();
        let row0 = set(set(str(source, a), target, Value::Str(z)), weight, Value::Int(1));
        let row1 = set(set(str(source, b), target, Value::Str(z)), weight, Value::Int(1));
        let after = seq![row0, row1];
        assert(links(before, m, p, weigh, groups, after)) by {
            assert forall|g: int| 0 <= g < groups.len() implies link_row(
                #[trigger] after[g],
                before[groups[g][0]],
                m,
                p,
                weigh(at_places(before, groups[g])),
            ) by {
                assert(at_places(before, groups[g]).len() == 1);
            }
        }
        assert(sankey(q, before, m, p, weigh, after)) by {
            assert(!second(q.env, "cql:sankey_missing"@));
            assert(linked(q, before, m, p) == before);
            assert(links(before, m, p, weigh, groups, after));
        }
        assert(!sankey(q, before, m, p, weigh, seq![row0])) by {
            assert forall|gs: Seq<Seq<int>>|
                !#[trigger] links(before, m, p, weigh, gs, seq![row0]) by {
                if links(before, m, p, weigh, gs, seq![row0]) {
                    assert(in_a_group(gs, 0));
                    assert(in_a_group(gs, 1));
                    let g = choose|g: int| 0 <= g < gs.len() && (#[trigger] gs[g]).contains(0);
                    let h = choose|h: int| 0 <= h < gs.len() && (#[trigger] gs[h]).contains(1);
                    let i = choose|i: int| 0 <= i < gs[0].len() && gs[0][i] == 0;
                    let j = choose|j: int| 0 <= j < gs[0].len() && gs[0][j] == 1;
                    assert(g == 0 && h == 0);
                    assert(same_keys(before[gs[0][i]], before[gs[0][0]], fields));
                    assert(same_keys(before[gs[0][j]], before[gs[0][0]], fields));
                    assert(same(before[0](fields[0]), before[1](fields[0])));
                }
            }
        }
    }

    /// A pause longer than `maxpause` starts a session, one as long does not ("session
    /// counts its events and keeps those as far apart as its pause").
    #[verifier::spinoff_prover]
    proof fn example_session(q: Asked, c: Text)
        requires
            read(),
    {
        let time = "@timestamp"@;
        let before = seq![at_time(0), at_time(5), at_time(11)];
        assert(millis(before[0], time) == 0 && millis(before[1], time) == 5);
        assert(millis(before[2], time) == 11);
        assert(by_time(before, time)) by {
            assert forall|k: int| 0 <= k < before.len() implies timed(
                #[trigger] before[k],
                time,
            ) by {}
        }
        let cut = long_pause(before, 5);
        assert forall|k: int| 0 < k < before.len() implies (#[trigger] cut(k) <==> k == 2) by {
            assert(k == 1 || k == 2);
        }
        counted_pieces(before, cut, 2, c);
        let rows = seq![int(c, 2), int(c, 1)];
        sessions_in_time(q, before, 5, counting(c), rows);
        // never one session for all three
        example_session_refused(q, c, before, counting(c));
    }

    /// Events 0, 5 and 11 are never one session with a pause of 5.
    #[verifier::spinoff_prover]
    proof fn example_session_refused(q: Asked, c: Text, before: Events, of: Function)
        requires
            read(),
            before == seq![at_time(0), at_time(5), at_time(11)],
            forall|events: Events, rows: Events| #[trigger]
                gives(of, events, rows) ==> rows.len() == 1,
        ensures
            !session(q, before, 5, of, seq![int(c, 3)]),
    {
        let time = "@timestamp"@;
        let wrong = seq![int(c, 3)];
        assert(millis(before[0], time) == 0 && millis(before[1], time) == 5);
        assert(millis(before[2], time) == 11);
        assert(timed(before[0], time) && timed(before[1], time) && timed(before[2], time));
        assert forall|ordered: Events, mid: Events|
            !#[trigger] sessions(before, 5, of, ordered, mid, wrong) by {
            if sessions(before, 5, of, ordered, mid, wrong) {
                let o = choose|o: Seq<int>|
                    #![trigger is_order(o, before.len())]
                    is_order(o, before.len()) && ordered =~= o.map_values(|i: int| before[i]);
                let (x, y, z) = (o[0], o[1], o[2]);
                assert(ordered[0] == before[x] && ordered[1] == before[y] && ordered[2]
                    == before[z]);
                assert(millis(ordered[0], time) <= millis(ordered[1], time));
                assert(millis(ordered[1], time) <= millis(ordered[2], time));
                assert(x != y && y != z && x != z);
                assert(x == 0 && y == 1 && z == 2);
                assert(ordered =~= before);
                let cut = long_pause(ordered, 5);
                assert(cut(2));
                assert(per_piece(ordered, cut, of, mid));
                let es = choose|es: Seq<int>| #[trigger]
                    cuts(ordered.len(), cut, es) && per_group(
                        pieces(ordered, es),
                        unlabelled((es.len() - 1) as nat),
                        of,
                        mid,
                    );
                assert(es.contains(2) <==> cut(2));
                let at = choose|at: int| 0 <= at < es.len() && es[at] == 2;
                assert(es.len() >= 3);
                two_groups(pieces(ordered, es), unlabelled((es.len() - 1) as nat), of, mid);
                let back = choose|b: Seq<int>|
                    #![trigger is_order(b, mid.len())]
                    is_order(b, mid.len()) && wrong =~= b.map_values(|i: int| mid[i]);
                assert(wrong.len() == mid.len());
            }
        }
    }

    /// Events are themselves in some order.
    #[verifier::spinoff_prover]
    proof fn as_they_stand(events: Events)
        ensures
            in_any_order(events, events),
    {
        let order = Seq::new(events.len(), |i: int| i);
        assert(is_order(order, events.len()));
        assert(events =~= order.map_values(|i: int| events[i]));
    }

    /// Events already in time order, cut at their long pauses, are their sessions.
    #[verifier::spinoff_prover]
    proof fn sessions_in_time(q: Asked, before: Events, pause: int, of: Function, rows: Events)
        requires
            by_time(before, "@timestamp"@),
            per_piece(before, long_pause(before, pause), of, rows),
        ensures
            session(q, before, pause, of, rows),
    {
        as_they_stand(before);
        as_they_stand(rows);
        assert(sessions(before, pause, of, before, rows, rows));
    }

    /// The function that counts its events into `c`.
    spec fn counting(c: Text) -> Function {
        |events: Events, rows: Events| rows == seq![int(c, events.len() as int)]
    }

    /// `partition()` cuts in front of the event that meets its condition, or behind it.
    proof fn example_partition(q: Asked, s: Text, c: Text)
        requires
            read(),
            s != c,
    {
        let before = seq![nothing(), nothing(), nothing(), int(s, 1), nothing()];
        let condition = |e: Event| there(e(s));
        let of = counting(c);
        counted_pieces(before, where_met(before, condition, false), 3, c);
        assert(partition(q, before, condition, false, of, seq![int(c, 3), int(c, 2)]));
        counted_pieces(before, where_met(before, condition, true), 4, c);
        assert(partition(q, before, condition, true, of, seq![int(c, 4), int(c, 1)]));
        assert(!partition(q, before, condition, false, of, seq![int(c, 5)])) by {
            let cut = where_met(before, condition, false);
            if per_piece(before, cut, of, seq![int(c, 5)]) {
                let es = choose|es: Seq<int>| #[trigger]
                    cuts(before.len(), cut, es) && per_group(
                        pieces(before, es),
                        unlabelled((es.len() - 1) as nat),
                        of,
                        seq![int(c, 5)],
                    );
                assert(es.contains(3) <==> cut(3));
                let at = choose|at: int| 0 <= at < es.len() && es[at] == 3;
                assert(es.len() >= 3);
                two_groups(
                    pieces(before, es),
                    unlabelled((es.len() - 1) as nat),
                    of,
                    seq![int(c, 5)],
                );
            }
        }
    }

    /// A count of each of the two pieces of a sequence cut at one place.
    proof fn counted_pieces(before: Events, cut: spec_fn(int) -> bool, at: int, c: Text)
        requires
            0 < at < before.len(),
            forall|k: int| 0 < k < before.len() ==> (#[trigger] cut(k) <==> k == at),
        ensures
            per_piece(before, cut, counting(c), seq![int(c, at), int(c, before.len() - at)]),
    {
        let of = counting(c);
        let ends = seq![0int, at, before.len() as int];
        assert(cuts(before.len(), cut, ends)) by {
            assert forall|k: int| 0 < k < before.len() implies (#[trigger] ends.contains(k)
                <==> cut(k)) by {
                if k == at {
                    assert(ends[1] == k);
                }
            }
        }
        let inputs = pieces(before, ends);
        assert(inputs[0].len() == at && inputs[1].len() == before.len() - at);
        let given = seq![seq![int(c, at)], seq![int(c, before.len() - at)]];
        let labels = unlabelled(2);
        assert forall|g: int| 0 <= g < 2 implies labelled(
            #[trigger] labels[g],
            given[g],
            given[g],
        ) by {
            unlabelled_rows(given[g]);
        }
        assert(group_rows(inputs, labels, of, given, given));
        flatten_two(given[0], given[1]);
        assert(given.flatten() =~= seq![int(c, at), int(c, before.len() - at)]);
        assert(per_group(inputs, labels, of, seq![int(c, at), int(c, before.len() - at)]));
    }

    /// `appendAggregation()` keeps the events and adds the function's rows.
    proof fn example_append_aggregation(q: Asked, c: Text) {
        let before = seq![nothing(), nothing()];
        let of: Function = |events: Events, rows: Events| rows == seq![int(c, events.len() as int)];
        let after = seq![nothing(), nothing(), int(c, 2)];
        assert(gives(of, before, seq![int(c, 2)]));
        assert(before + seq![int(c, 2)] =~= after);
        assert(append_aggregation(q, before, of, after));
        assert(!append_aggregation(q, before, of, before));
    }

    /// Running sums, sums over the last two, and over the last span ("accumulate",
    /// "slidingWindow", "slidingTimeWindow").
    proof fn example_windows(q: Asked, s: Text)
        requires
            read(),
            s != "@timestamp"@,
    {
        let time = "@timestamp"@;
        let before = seq![at_time(1000), at_time(2000), at_time(5000)];
        // a function that says how many events it sees
        let of: Function = |events: Events, rows: Events| rows == seq![int(s, events.len() as int)];
        let row = |i: int, n: int| set(before[i], s, Value::Int(n));
        assert forall|i: int, events: Events| 0 <= i < 3 implies #[trigger] beside(
            before[i],
            events,
            of,
            row(i, events.len() as int),
        ) by {
            let rows = seq![int(s, events.len() as int)];
            assert(gives(of, events, rows));
            assert(row(i, events.len() as int) =~= written(before[i], rows));
        }
        // accumulate: 1, 2, 3
        let running = seq![row(0, 1), row(1, 2), row(2, 3)];
        assert(accumulate(q, before, of, true, running)) by {
            let window = |i: int| before.take(seen(i, true));
            assert forall|i: int| 0 <= i < 3 implies beside(
                before[i],
                window(i),
                of,
                #[trigger] running[i],
            ) by {
                assert(window(i).len() == i + 1);
            }
        }
        // the last two: 1, 2, 2
        let two = seq![row(0, 1), row(1, 2), row(2, 2)];
        assert(sliding_window(q, before, of, 2, true, two)) by {
            let window = |i: int| last(before.take(seen(i, true)), 2);
            assert forall|i: int| 0 <= i < 3 implies beside(
                before[i],
                window(i),
                of,
                #[trigger] two[i],
            ) by {
                assert(window(i).len() == if i < 2 {
                    i + 1
                } else {
                    2
                });
            }
        }
        // the third sees the second no longer: it is as old as the span
        assert(millis(before[0], time) == 1000 && millis(before[1], time) == 2000);
        assert(millis(before[2], time) == 5000);
        assert(by_time(before, time)) by {
            assert forall|k: int| 0 <= k < before.len() implies timed(
                #[trigger] before[k],
                time,
            ) by {}
        }
        reveal_with_fuel(Seq::filter, 4);
        assert forall|i: int| 0 <= i < 3 implies #[trigger] recent(
            before,
            i,
            3000,
            time,
            true,
        ).len() == if i < 2 {
            i + 1
        } else {
            1
        } by {
            let p = |e: Event| millis(before[i], time) - millis(e, time) < 3000;
            let upto = before.take(i + 1);
            assert(p(before[i]));
            if i == 0 {
                assert(upto.drop_last() =~= Seq::<Event>::empty());
                assert(upto.filter(p) =~= seq![before[0]]);
            } else if i == 1 {
                assert(upto.drop_last() =~= seq![before[0]]);
                assert(upto.drop_last().drop_last() =~= Seq::<Event>::empty());
                assert(p(before[0]));
                assert(upto.filter(p) =~= seq![before[0], before[1]]);
            } else {
                assert(upto.drop_last() =~= seq![before[0], before[1]]);
                assert(upto.drop_last().drop_last() =~= seq![before[0]]);
                assert(upto.drop_last().drop_last().drop_last() =~= Seq::<Event>::empty());
                assert(!p(before[0]) && !p(before[1]));
                assert(upto.filter(p) =~= seq![before[2]]);
            }
        }
        let timed_rows = seq![row(0, 1), row(1, 2), row(2, 1)];
        assert(sliding_time_window(q, before, of, 3000, time, true, timed_rows)) by {
            let window = |i: int| recent(before, i, 3000, time, true);
            assert forall|i: int| 0 <= i < 3 implies beside(
                before[i],
                window(i),
                of,
                #[trigger] timed_rows[i],
            ) by {
                assert(window(i).len() == recent(before, i, 3000, time, true).len());
            }
        }
        // and each refuses another sum for the third
        assert(!accumulate(q, before, of, true, two)) by {
            let window = |i: int| before.take(seen(i, true));
            if beside_each(before, window, of, two) {
                assert(beside(before[2], window(2), of, two[2]));
                assert(window(2).len() == 3);
                assert(two[2](s) == Value::Int(3));
            }
        }
        assert(!sliding_window(q, before, of, 2, true, running)) by {
            let window = |i: int| last(before.take(seen(i, true)), 2);
            if beside_each(before, window, of, running) {
                assert(beside(before[2], window(2), of, running[2]));
                assert(window(2).len() == 2);
                assert(running[2](s) == Value::Int(2));
            }
        }
        assert(!sliding_time_window(q, before, of, 3000, time, true, running)) by {
            let window = |i: int| recent(before, i, 3000, time, true);
            if beside_each(before, window, of, running) {
                assert(beside(before[2], window(2), of, running[2]));
                assert(window(2).len() == recent(before, 2, 3000, time, true).len());
                assert(running[2](s) == Value::Int(1));
            }
        }
    }

    /// The field of the event before ("neighbor reads the event before").
    proof fn example_neighbor(q: Asked, k: Text, p: Text, a: Text, b: Text)
        requires
            a != b,
    {
        let before = seq![str(k, a), str(k, b)];
        let include = seq![k];
        let name = prefixed(p, k);
        assert(name.len() == p.len() + 1 + k.len());
        assert(name != k);
        assert(name.skip(p.len() + 1int) =~= k);
        assert(include[0] == k);
        let after = seq![str(k, a), set(str(k, b), name, Value::Str(a))];
        let first = with_neighbor(before, 0, -1, include, p);
        let then = with_neighbor(before, 1, 0, include, p);
        assert(first =~= after[0]);
        assert(then =~= after[1]) by {
            assert forall|n: Text| #[trigger] then(n) == after[1](n) by {
                let f = n.skip(p.len() + 1int);
                if include.contains(f) && n == prefixed(p, f) {
                    assert(f == k);
                }
            }
        }
        assert(neighbor(q, before, include, p, 1, false, after));
        assert(!neighbor(q, before, include, p, 1, false, before)) by {
            assert(after[1](name) != before[1](name));
            if neighbor(q, before, include, p, 1, false, before) {
                assert(before[1] == with_neighbor(before, 1, 0, include, p));
            }
        }
    }

}

} // verus!
