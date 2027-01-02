//! Aggregates that come to the same in whatever order they read a group (#5243): a count, a sum,
//! a mean and a spread always, the least, the greatest and a percentile where values that stand
//! alike are one value. So what a module gives, which reads the rows in an order that the engine
//! picks, is also what it gives of the rows as they stand.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::aggregate::{aggregated, summed};
use opentide_semantics::algebra::seqs::lemma_filter_permuted;
use opentide_semantics::env::{Env, is_order};
use opentide_semantics::function::present;
use opentide_semantics::module::{Agg, Aggregate};
use opentide_semantics::number::operand;
use opentide_semantics::value::Value;
use vstd::prelude::*;

use crate::told::pending::order::lemma_map_multiset;
use crate::yaral::medians::lemma_sorted_turned;
use crate::yaral::totals::{
    are_apart, lemma_different_turned, lemma_extreme_turned, lemma_sort_turned, lemma_sums_turned,
    lemma_turned, turned_to,
};

verus! {

/// Whether an aggregate comes to the same of these values in every order.
pub(in crate::kql) open spec fn comes_anyhow(agg: Agg, xs: Seq<Value>) -> bool {
    match agg {
        Agg::Count | Agg::Distinct | Agg::Sum | Agg::Avg => true,
        Agg::Variance(..) => true,
        Agg::Stdev(..) => true,
        Agg::Min | Agg::Max => are_apart(present(xs)),
        Agg::Percentile(..) => are_apart(summed(present(xs))),
        _ => false,
    }
}

/// The same values are there, each as often.
proof fn lemma_same_members(xs: Seq<Value>, ys: Seq<Value>)
    requires
        xs.to_multiset() == ys.to_multiset(),
    ensures
        xs.len() == ys.len(),
        forall|v: Value| ys.contains(v) <==> #[trigger] xs.contains(v),
{
    xs.to_multiset_ensures();
    ys.to_multiset_ensures();
    assert forall|v: Value| ys.contains(v) <==> #[trigger] xs.contains(v) by {
        vstd::seq_lib::to_multiset_contains(xs, v);
        vstd::seq_lib::to_multiset_contains(ys, v);
    }
}

/// What is there of them, and what a sum is of.
proof fn lemma_read_turned(xs: Seq<Value>, ys: Seq<Value>)
    requires
        xs.to_multiset() == ys.to_multiset(),
    ensures
        present(xs).to_multiset() == present(ys).to_multiset(),
        summed(present(xs)).to_multiset() == summed(present(ys)).to_multiset(),
{
    let there = |v: Value| !(v is Missing);
    let taken = |v: Value|
        match operand(v) {
            Some(v) => v,
            None => Value::Missing,
        };
    lemma_filter_permuted(xs, ys, there);
    lemma_map_multiset(present(xs), present(ys), taken);
    let (a, b) = (present(xs).map_values(taken), present(ys).map_values(taken));
    lemma_filter_permuted(a, b, there);
}

/// An aggregate of the values in an order is that of them as they stand.
pub(in crate::kql) proof fn lemma_comes_anyhow(
    e: Env,
    a: Aggregate,
    xs: Seq<Value>,
    order: Seq<int>,
)
    requires
        is_order(order, xs.len()),
        comes_anyhow(a.agg, xs),
    ensures
        aggregated(e, a, turned_to(xs, order), present(turned_to(xs, order))) == aggregated(
            e,
            a,
            xs,
            present(xs),
        ),
{
    let ys = turned_to(xs, order);
    lemma_turned(xs, order);
    lemma_read_turned(xs, ys);
    let (p, r) = (present(xs), present(ys));
    lemma_same_members(p, r);
    let (s, t) = (summed(p), summed(r));
    lemma_same_members(s, t);
    lemma_sums_turned(s, t);
    lemma_sort_turned(s, t);
    match a.agg {
        Agg::Distinct => lemma_different_turned(p, r),
        Agg::Min => {
            if p.len() > 0 {
                lemma_extreme_turned(p, r, false);
            }
        },
        Agg::Max => {
            if p.len() > 0 {
                lemma_extreme_turned(p, r, true);
            }
        },
        Agg::Percentile(..) => {
            if s.len() > 0 {
                lemma_sorted_turned(s, t);
            }
        },
        _ => {},
    }
}

} // verus!
