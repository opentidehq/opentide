//! What an aggregate gives for the values it read (specs/mir.md,
//! "Aggregates").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Site, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{aggregate_well, extends, is_percent};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, placed, present as formal_present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number as numbers;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{open_if, open_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;
use opentide_semantics::words::Method;

use crate::arithmetic::operand;
use crate::deviation::{percentile, variance};
use crate::given::{Ended, Given, Kernel, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, lacking, lemma_open_both};
#[cfg(verus_keep_ghost)]
use crate::held::own_opens;
use crate::keyed::again;
#[cfg(verus_keep_ghost)]
use crate::lists::by_key;
use crate::lists::{extreme, list_distinct, list_sort, present};
use crate::module::{Agg, Aggregate, Choice};
#[cfg(verus_keep_ghost)]
use crate::option::limit_of_if;
use crate::option::{limit, word};
#[cfg(verus_keep_ghost)]
use crate::sums::adds;
use crate::sums::summed;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{aggregate_of, chosen, limit_of};

verus! {

/// Whether this is what every environment at hand gives.
pub open(crate) spec fn is_given(
    g: Given,
    of: spec_fn(Env) -> Means,
    r: Result<Value, Ended>,
) -> bool {
    match r {
        Ok(v) => forall|e: Env| #[trigger] extends(e, given_by(g)) ==> of(e) == value_of(v),
        Err(Ended::Lacks(what)) => lacking(g, what),
        Err(_) => false,
    }
}

/// A value as what a sum is of.
pub open(crate) spec fn summand(v: Means) -> Means {
    match numbers::operand(v) {
        Some(v) => v,
        None => Means::Missing,
    }
}

/// What a sum is of.
pub open(crate) spec fn summands(read: Seq<Means>) -> Seq<Means> {
    formal_present(read.map_values(|v: Means| summand(v)))
}

/// A list of the first values, up to so many, or another value for none.
pub open(crate) spec fn listed_up_to(all: Seq<Means>, most: Option<nat>, none: Means) -> Means {
    let some = match most {
        Some(most) if most < all.len() => all.take(most as int),
        _ => all,
    };
    if some.len() == 0 {
        none
    } else {
        Means::List(some)
    }
}

/// Values in order are the same values.
proof fn lemma_still_adds(of: Vec<Value>, all: Vec<Value>)
    requires
        values_of(all) == sorted(values_of(of), by_key()),
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
    ensures
        all@.len() == of@.len(),
        forall|i: int| 0 <= i < all@.len() ==> adds(#[trigger] all@[i]),
{
    let is = |v: Means| v is Int || v is Real || v is Time || v is Duration;
    assert(values_of(of).len() == of@.len() && values_of(all).len() == all@.len());
    assert forall|i: int| 0 <= i < values_of(of).len() implies is(#[trigger] values_of(of)[i]) by {
        assert(adds(of@[i]));
    }
    lemma_all_still(values_of(of), is);
    assert forall|i: int| 0 <= i < all@.len() implies adds(#[trigger] all@[i]) by {
        assert(is(values_of(all)[i]));
    }
}

/// What is true of every value is true of them in order.
proof fn lemma_all_still(of: Seq<Means>, is: spec_fn(Means) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> is(#[trigger] of[i]),
    ensures
        sorted(of, by_key()).len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> is(#[trigger] sorted(of, by_key())[i]),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_all_still(of.drop_last(), is);
        lemma_one_still(sorted(of.drop_last(), by_key()), of.last(), is);
    }
}

/// Also with one more.
proof fn lemma_one_still(of: Seq<Means>, x: Means, is: spec_fn(Means) -> bool)
    requires
        is(x),
        forall|i: int| 0 <= i < of.len() ==> is(#[trigger] of[i]),
    ensures
        placed(of, x, by_key()).len() == of.len() + 1,
        forall|i: int| 0 <= i <= of.len() ==> is(#[trigger] placed(of, x, by_key())[i]),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_one_still(of.drop_last(), x, is);
    }
}

/// The most values it holds.
pub open(crate) spec fn most_of(e: Env, of: Option<Choice<u64>>) -> Option<nat> {
    match of {
        Some(c) => Some(taken(e, limit_of(c))),
        None => None,
    }
}

} // verus!

/// What a sum, a mean or a spread is of.
#[verus_spec(r =>
    ensures
        values_of(r) == summands(values_of(*read)),
        forall|i: int| 0 <= i < r@.len() ==> adds(#[trigger] r@[i]),
)]
fn to_add(read: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(read.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = values_of(*read);
        let ghost of = |v: Means| summand(v);
    }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0).map_values(of) =~= Seq::empty());
        assert(values_of(out) =~= summands(all.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= read@.len(),
            all == values_of(*read),
            all.len() == read@.len(),
            of == (|v: Means| summand(v)),
            values_of(out) == summands(all.take(i as int)),
            forall|i: int| 0 <= i < out@.len() ==> adds(#[trigger] out@[i]),
        decreases read@.len() - i,
    ))]
    while i < read.len() {
        proof_decl! { let ghost was = values_of(out); }
        proof! {
            reveal(Seq::filter);
            let next = all.take(i + 1).map_values(of);
            assert(next.drop_last() =~= all.take(i as int).map_values(of));
            assert(all[i as int] == value_of(read@[i as int]));
            assert(next.last() == summand(value_of(read@[i as int])));
        }
        if let Some(v) = operand(&read[i]) {
            out.push(v);
            proof! { assert(values_of(out) =~= was.push(value_of(v))); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// The value "with no value to read".
#[verus_spec(r =>
    ensures
        value_of(r) == formal::when_empty(aggregate_of(*a)),
)]
fn when_empty(a: &Aggregate) -> Value {
    match &a.empty {
        Some(v) => again(v),
        None => {
            let none: Vec<Value> = Vec::new();
            proof! { assert(values_of(none) =~= Seq::empty()); }
            Value::List(none)
        }
    }
}

/// How many, as a value.
#[verus_spec(r =>
    ensures
        match r {
            Ok(v) => value_of(v) == Means::Int(n as int),
            Err(why) => why == Ended::Lacks(Lacks::Range),
        },
)]
pub(crate) fn how_many(n: usize) -> Result<Value, Ended> {
    match i64::try_from(n) {
        Ok(n) => Ok(Value::Int(n)),
        Err(_) => Err(Ended::Lacks(Lacks::Range)),
    }
}

/// The first values, up to the most it holds, as a list.
#[verus_spec(r =>
    requires
        are_open(*g, open_if(limit_of_if(*max))),
    ensures
        is_given(
            *g,
            |e: Env| listed_up_to(values_of(all), most_of(e, *max), formal::when_empty(aggregate_of(*a))),
            r,
        ),
)]
fn some_listed(
    g: &Given<'_>,
    a: &Aggregate,
    max: &Option<Choice<u64>>,
    all: Vec<Value>,
) -> Result<Value, Ended> {
    let mut all = all;
    proof_decl! { let ghost every = values_of(all); }
    if let Some(c) = max {
        let most = limit(g, c)?;
        if most < all.len() as u64 {
            #[expect(clippy::cast_possible_truncation, reason = "it is below a length")]
            all.truncate(most as usize);
            proof! { assert(values_of(all) =~= every.take(most as int)); }
        }
    }
    if all.is_empty() {
        return Ok(when_empty(a));
    }
    Ok(Value::List(all))
}

/// A standard deviation from the variance: a number has no proved root yet.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => !(value_of(v) is Real) && r == v,
            Err(why) => why == Ended::Lacks(Lacks::Function(Kernel::RealFunction)),
        },
)]
fn root(v: Value) -> Result<Value, Ended> {
    match v {
        Value::Real(_) => Err(Ended::Lacks(Lacks::Function(Kernel::RealFunction))),
        v => Ok(v),
    }
}

/// An aggregate's value, of `read`, the values in order without `missing`, or
/// of `every`, with it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        are_open(*g, own_opens(aggregate_of(*a))),
        aggregate_well(aggregate_of(*a), true),
    ensures
        is_given(
            *g,
            |e: Env| formal::aggregated(
                e,
                aggregate_of(*a),
                values_of(*every),
                formal_present(values_of(*every)),
            ),
            r,
        ),
)]
pub(crate) fn aggregated(g: &Given<'_>, a: &Aggregate, every: &Vec<Value>) -> Result<Value, Ended> {
    proof! { broadcast use lemma_open_both; }
    let read = present(every);
    let sums = to_add(&read);
    proof! {
        assert(values_of(sums).len() == sums@.len());
        assert(values_of(read).len() == read@.len());
        assert(values_of(*every).len() == every@.len());
        assert(summands(values_of(read)) == formal_present(
            values_of(read).map_values(
                |v: Means|
                    match numbers::operand(v) {
                        Some(v) => v,
                        None => Means::Missing,
                    },
            ),
        )) by {
            assert(values_of(read).map_values(|v: Means| summand(v)) =~= values_of(read).map_values(
                |v: Means|
                    match numbers::operand(v) {
                        Some(v) => v,
                        None => Means::Missing,
                    },
            ));
        }
    }
    match &a.agg {
        Agg::Count => how_many(read.len()),
        Agg::Distinct => how_many(list_distinct(&read).len()),
        Agg::Sum | Agg::Avg => {
            if sums.is_empty() {
                Ok(when_empty(a))
            } else {
                Ok(summed(&sums, matches!(a.agg, Agg::Avg)))
            }
        }
        Agg::Min | Agg::Max => {
            if read.is_empty() {
                Ok(when_empty(a))
            } else {
                Ok(extreme(&read, matches!(a.agg, Agg::Max)))
            }
        }
        Agg::Variance(over, of_one) => {
            if sums.is_empty() {
                return Ok(Value::Missing);
            }
            Ok(variance(&sums, word(g, over)?, word(g, of_one)?))
        }
        Agg::Stdev(over, of_one) => {
            if sums.is_empty() {
                return Ok(Value::Missing);
            }
            root(variance(&sums, word(g, over)?, word(g, of_one)?))
        }
        Agg::Percentile(p, method) => {
            if sums.is_empty() {
                return Ok(Value::Missing);
            }
            in_hundred(g, &sums, p, method)
        }
        Agg::First | Agg::Last => {
            let from = if word(g, &a.skip_missing)? {
                &read
            } else {
                every
            };
            if from.is_empty() {
                return Ok(Value::Missing);
            }
            let at = if matches!(a.agg, Agg::First) {
                0
            } else {
                from.len() - 1
            };
            proof! { assert(values_of(*from)[at as int] == value_of(from@[at as int])); }
            Ok(again(&from[at]))
        }
        Agg::Any => {
            if read.is_empty() {
                return Ok(Value::Missing);
            }
            proof! { assert(values_of(read)[0] == value_of(read@[0])); }
            Ok(again(&read[0]))
        }
        Agg::List => some_listed(g, a, &a.max, read),
        Agg::Distincts => some_listed(g, a, &a.max, list_distinct(&read)),
        _ => Ok(Value::Missing),
    }
}

/// A percentile of values in any order.
#[verus_spec(r =>
    requires
        are_open(*g, open_in(chosen(*method))),
        of@.len() > 0,
        forall|i: int| 0 <= i < of@.len() ==> adds(#[trigger] of@[i]),
        is_percent(value_of(*p)),
    ensures
        is_given(
            *g,
            |e: Env| formal::percentile(
                sorted(values_of(*of), by_key()),
                value_of(*p),
                taken(e, chosen(*method)),
            ),
            r,
        ),
)]
fn in_hundred(
    g: &Given<'_>,
    of: &Vec<Value>,
    p: &Value,
    method: &Choice<Method>,
) -> Result<Value, Ended> {
    let method = word(g, method)?;
    let all = list_sort(of);
    proof! { lemma_still_adds(*of, all); }
    match percentile(&all, p, method) {
        Some(v) => Ok(v),
        None => Err(Ended::Lacks(Lacks::Module)),
    }
}

/// What an engine gives where an aggregate is an estimate: `many` values were
/// read.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => r == v && forall|e: Env, site: Site| #[trigger] extends(e, given_by(*g)) ==> (
                a.estimate is None || (a.estimate->Some_0.exact_up_to matches Some(n) && many <= n)
                || #[trigger] (e.estimates)(site, value_of(v)) == value_of(v)),
            Err(why) => why == Ended::Lacks(Lacks::Estimate) && lacking(*g, Lacks::Estimate),
        },
)]
pub(crate) fn estimated(
    g: &Given<'_>,
    a: &Aggregate,
    v: Value,
    many: usize,
) -> Result<Value, Ended> {
    let Some(said) = &a.estimate else {
        return Ok(v);
    };
    match said.exact_up_to {
        Some(n) if many as u64 <= n => return Ok(v),
        _ => {}
    }
    if g.env.exact {
        Ok(v)
    } else {
        Err(Ended::Lacks(Lacks::Estimate))
    }
}
