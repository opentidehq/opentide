//! What `stdev`, `stdevp`, `var` and `varp` say of the numbers that they read.
//!
//! What is proved: they are Splunk's of the same rows in any order ([`lemma_spread`],
//! [`lemma_same_spread`]). The spread is exact in both, and rounded once.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{
    deviation, exact_variance, sort_of, spread, squares, sum, variance,
};
use opentide_semantics::canonical::get;
use opentide_semantics::env::Env;
use opentide_semantics::function::present;
use opentide_semantics::json as formal;
use opentide_semantics::module as means;
use opentide_semantics::number::{fraction, operand};
use opentide_semantics::value::{Value, one};
use opentide_semantics::words::{OfOne, Over};
use vstd::prelude::*;

use super::counted_flow::is_ask;
use super::counted_gives::lemma_same_items;
use super::counted_sums::{
    are_bare, are_numbers, are_unclocked, is_bare, lemma_added_twice, lemma_numbers_bag,
    lemma_numbers_in, lemma_read, lemma_still, lemma_sum_bag, lemma_summed_are,
    lemma_summed_numbers,
};
use super::counted_tests::Source;
use super::meaning::stages::statistics::{Asked, Function, numbers_in, same_number};
use super::meaning::{Layout, column_of};
use crate::form::Value as _;
use crate::form::{Agg, Term};
use crate::made::nodes::{aggregate_json, lemma_agg, lemma_aggregate_says, says_aggregate};
use crate::made::{lemma_absent, lemma_there, put_in};
use crate::told::repeated::is_of;

/// The names, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// One more square of a sum of them.
spec fn squared() -> spec_fn((int, int), Value) -> (int, int) {
    |so: (int, int), x: Value|
        {
            let ((n, d), (m, e)) = (so, fraction(x));
            (n * (e * e) + m * m * d, d * (e * e))
        }
}

/// The sum of the squares is made one number after another.
proof fn lemma_squares_fold(items: Seq<Value>)
    ensures
        squares(items) == items.fold_left((0int, 1int), squared()),
    decreases items.len(),
{
    reveal(Seq::fold_left);
    if items.len() > 0 {
        lemma_squares_fold(items.drop_last());
    }
}

/// The same numbers in another order have the same squares.
#[verifier::spinoff_prover]
proof fn lemma_squares_bag(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        squares(a) == squares(b),
{
    let f = squared();
    assert(vstd::seq_lib::commutative_foldl(f)) by {
        assert forall|x: Value, y: Value, v: (int, int)| #[trigger]
            f(f(v, x), y) == f(f(v, y), x) by {
            let ((n, d), (m, e), (k, g)) = (v, fraction(x), fraction(y));
            lemma_added_twice(n, d, m * m, e * e, k * k, g * g);
        }
    }
    vstd::seq_lib::lemma_fold_left_permutation(a, b, f, (0int, 1int));
    lemma_squares_fold(a);
    lemma_squares_fold(b);
}

/// The same numbers in another order have the same spread.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_same_spread(a: Seq<Value>, b: Seq<Value>, over: Over)
    requires
        a.to_multiset() == b.to_multiset(),
        are_numbers(a),
    ensures
        deviation(a, over, OfOne::Zero) == deviation(b, over, OfOne::Zero),
        variance(a, over, OfOne::Zero) == variance(b, over, OfOne::Zero),
{
    lemma_sum_bag(a, b);
    lemma_squares_bag(a, b);
    lemma_same_items(a, b);
    lemma_still(a, b, |x: Value| x is Int || x is Real);
    assert(are_numbers(b));
    assert(sort_of(a) is Ints || sort_of(a) is Reals);
    assert(sort_of(b) is Ints || sort_of(b) is Reals);
    assert(exact_variance(a, over) == exact_variance(b, over));
}

/// Whether a function is one of the four.
pub(in crate::spl) open spec fn is_spread(f: Function) -> bool {
    f is Deviation || f is Variance
}

/// Whether an aggregate of the module is that function.
pub(in crate::spl) open spec fn as_spread(f: Function, a: means::Aggregate) -> bool {
    match f {
        Function::Deviation(over) => a.agg == means::Agg::Stdev(
            means::Choice::Set(over),
            means::Choice::Set(OfOne::Zero),
        ),
        Function::Variance(over) => a.agg == means::Agg::Variance(
            means::Choice::Set(over),
            means::Choice::Set(OfOne::Zero),
        ),
        _ => false,
    }
}

/// What it gives of some numbers.
pub(in crate::spl) open spec fn spread_of(f: Function, numbers: Seq<Value>) -> Value {
    match f {
        Function::Deviation(over) => deviation(numbers, over, OfOne::Zero),
        Function::Variance(over) => variance(numbers, over, OfOne::Zero),
        _ => Value::Missing,
    }
}

/// They are Splunk's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_spread(
    e: Env,
    a: means::Aggregate,
    f: Function,
    items: Seq<Value>,
    v: Value,
)
    requires
        as_spread(f, a),
        a.order is None,
        is_of(e, a, items, v),
        are_unclocked(present(items)),
    ensures
        are_bare(present(items)) ==> ({
            let numbers = numbers_in(present(items), false);
            if numbers.len() == 0 {
                v is Missing
            } else {
                same_number(v, spread_of(f, numbers))
            }
        }),
        v is Missing || v is Int || v is Real,
{
    hide(squares);
    hide(sum);
    let held = present(items);
    let read = lemma_read(e, a, items, v);
    lemma_still(held, read, |x: Value| !opentide_semantics::number::clocked(one(x)));
    assert(are_unclocked(read));
    lemma_summed_are(read);
    if !are_bare(held) {
        return;
    }
    lemma_still(held, read, |x: Value| is_bare(x));
    assert(are_bare(read));
    lemma_summed_numbers(read);
    lemma_numbers_bag(read, held);
    let (sums, numbers) = (numbers_in(read, false), numbers_in(held, false));
    lemma_same_items(sums, numbers);
    lemma_numbers_in(read);
    match f {
        Function::Deviation(over) => lemma_same_spread(sums, numbers, over),
        Function::Variance(over) => lemma_same_spread(sums, numbers, over),
        _ => {},
    }
}

/// Such an aggregate of a field is read as it is made.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_spread_read(
    cols: Layout,
    ask: Asked,
    agg: Agg,
    t: Term,
    j: formal::Json,
    a: means::Aggregate,
)
    requires
        ask.of is Field,
        match (ask.function, agg) {
            (Function::Deviation(over), Agg::Stdev(of, by, one)) => of == t && by == over
                && one is Zero,
            (Function::Variance(over), Agg::Variance(of, by, one)) => of == t && by == over
                && one is Zero,
            _ => false,
        },
        put_in(
            aggregate_json(column_of(ask.name), agg),
            "elements"@,
            formal::Json::Str("each"@),
            j,
        ),
        says_aggregate(j, a),
    ensures
        is_ask(cols, ask, Source::Of(t), a),
{
    letters!["name" "agg" "of" "where" "elements" "order" "over" "one" "estimate"];
    let one = aggregate_json(column_of(ask.name), agg);
    let all = one->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 2);
    assert(all[2] == ("of"@, t.formal()));
    lemma_aggregate_says(j, a);
    lemma_agg(column_of(ask.name), agg, j, a.agg);
    assert(get(one, "where"@) is None);
    assert(get(one, "order"@) is None);
    assert(get(one, "estimate"@) is None);
    assert(get(j, "name"@) == get(one, "name"@));
    assert(get(j, "of"@) == get(one, "of"@));
    assert(get(j, "where"@) == get(one, "where"@));
    assert(get(j, "order"@) == get(one, "order"@));
    assert(get(j, "estimate"@) == get(one, "estimate"@));
}

} // verus!
