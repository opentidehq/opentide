//! What the aggregates of the module give of the rows of a group, and what
//! `meaning::groups` says of the same rows.
//!
//! The meaning reads the values of the rows of a group in the ascending order of the rows
//! (`read`). The module reads them in an order that the engine picks (`turn`). Here it is
//! proved, for each kind of aggregate, that what [`aggregated`] gives of the values in any
//! order is what the meaning allows, and that the rows of a group that meet the conditions
//! are the meaning's `members`.
//!
//! Only ghost code: a normal build has none of it.
use vstd::arithmetic::mul::{
    lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_is_distributive_add_other_way,
};
use opentide_semantics::aggregate::{
    Sort, aggregated, deviation, mean, sort_of, squares, sum, summed, total, when_empty,
};
use opentide_semantics::env::{Env, is_order, taken};
use opentide_semantics::function::{different, extreme, present};
use opentide_semantics::module as means;
use opentide_semantics::number::{clocked, fraction, operand};
use opentide_semantics::stood::lemma_keys;
use opentide_semantics::test::has_key;
use opentide_semantics::value::{Key, Order, Record, Value, key, keys, one};
use opentide_semantics::words::{OfOne, Over};
use vstd::prelude::*;

use super::meaning::groups::{
    any_of, by_of, deviation_of, has_text, in_this_turn, list_of, mean_of, members, nan, numbers,
    outer_of, reads_row, sum_of,
};
use super::meaning::{Flow, Hunted, second};
use crate::told::pending::order::lemma_map_multiset;
use crate::told::rows::{lemma_key_chain, lemma_key_turn};
use crate::told::lemma_is_order;
use opentide_s1ql::hunt::Set as By;
use opentide_s1ql::reading::Part;

use super::super::kind::Kind;
use super::super::meaning::{kind_of, maybe_nan};

verus! {

// ---- Another order of the same values
/// An order of the values has each as often.
pub proof fn lemma_turn(read: Seq<Value>, turn: Seq<int>)
    requires
        is_order(turn, read.len()),
    ensures
        in_this_turn(read, turn).to_multiset() == read.to_multiset(),
        in_this_turn(read, turn).len() == read.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let n = read.len();
    let ids = Seq::new(n, |i: int| i);
    assert(is_order(ids, n));
    lemma_is_order(turn, n);
    lemma_is_order(ids, n);
    turn.lemma_multiset_has_no_duplicates();
    ids.lemma_multiset_has_no_duplicates();
    assert(turn.to_multiset() =~= ids.to_multiset()) by {
        assert forall|i: int| #[trigger]
            turn.to_multiset().count(i) == ids.to_multiset().count(i) by {
            vstd::seq_lib::to_multiset_contains(turn, i);
            vstd::seq_lib::to_multiset_contains(ids, i);
            assert(turn.contains(i) <==> ids.contains(i));
        }
    }
    let at = |i: int| read[i];
    lemma_map_multiset(turn, ids, at);
    assert(ids.map_values(at) =~= read);
    assert(in_this_turn(read, turn) =~= turn.map_values(at));
}

/// Two with each value as often have the same values.
pub proof fn lemma_same_values(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.len() == b.len(),
        forall|v: Value| a.contains(v) <==> b.contains(v),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(a.len() == a.to_multiset().len());
    assert forall|v: Value| a.contains(v) <==> b.contains(v) by {
        vstd::seq_lib::to_multiset_contains(a, v);
        vstd::seq_lib::to_multiset_contains(b, v);
    }
}

/// What `sum`, a mean or a spread reads of two with the same values are the same values.
pub proof fn lemma_numbers(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        present(a).to_multiset() == present(b).to_multiset(),
        numbers(a).to_multiset() == numbers(b).to_multiset(),
        summed(present(a)) == numbers(a),
{
    let there = |v: Value| !(v is Missing);
    let made = |v: Value|
        match operand(v) {
            Some(v) => v,
            None => Value::Missing,
        };
    opentide_semantics::algebra::seqs::lemma_filter_permuted(a, b, there);
    lemma_map_multiset(present(a), present(b), made);
    opentide_semantics::algebra::seqs::lemma_filter_permuted(
        present(a).map_values(made),
        present(b).map_values(made),
        there,
    );
}

// ---- Sums do not go by the order
/// Two fractions, added as a sum of the module adds them.
spec fn added(a: (int, int), b: (int, int)) -> (int, int) {
    (a.0 * b.1 + b.0 * a.1, a.1 * b.1)
}

/// A sum of what `of` makes of each value.
spec fn folded(items: Seq<Value>, of: spec_fn(Value) -> (int, int)) -> (int, int)
    decreases items.len(),
{
    if items.len() == 0 {
        (0, 1)
    } else {
        added(folded(items.drop_last(), of), of(items.last()))
    }
}

proof fn lemma_swap(a: (int, int), b: (int, int), c: (int, int))
    ensures
        added(added(a, b), c) == added(added(a, c), b),
{
    let ((an, ad), (bn, bd), (cn, cd)) = (a, b, c);
    lemma_mul_is_distributive_add_other_way(cd, an * bd, bn * ad);
    lemma_mul_is_distributive_add_other_way(bd, an * cd, cn * ad);
    lemma_last_two(an, bd, cd);
    lemma_last_two(ad, bd, cd);
    lemma_mul_is_associative(bn, ad, cd);
    lemma_mul_is_associative(cn, ad, bd);
}

/// The last two of three factors change places.
proof fn lemma_last_two(x: int, y: int, z: int)
    ensures
        (x * y) * z == (x * z) * y,
{
    lemma_mul_is_associative(x, y, z);
    lemma_mul_is_associative(x, z, y);
    lemma_mul_is_commutative(y, z);
}

/// A value can be added last.
proof fn lemma_folded_without(items: Seq<Value>, of: spec_fn(Value) -> (int, int), i: int)
    requires
        0 <= i < items.len(),
    ensures
        folded(items, of) == added(folded(items.remove(i), of), of(items[i])),
    decreases items.len(),
{
    if i == items.len() - 1 {
        assert(items.remove(i) =~= items.drop_last());
    } else {
        let less = items.drop_last();
        lemma_folded_without(less, of, i);
        let without = items.remove(i);
        assert(without.drop_last() =~= less.remove(i));
        assert(without.last() == items.last());
        lemma_swap(folded(less.remove(i), of), of(items[i]), of(items.last()));
    }
}

proof fn lemma_folded_turned(a: Seq<Value>, b: Seq<Value>, of: spec_fn(Value) -> (int, int))
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        folded(a, of) == folded(b, of),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;

    lemma_same_values(a, b);
    if a.len() > 0 {
        let x = a.last();
        assert(a.contains(x)) by {
            assert(a[a.len() - 1] == x);
        }
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        let less = a.drop_last();
        assert(less.push(x) =~= a);
        assert(less.to_multiset() =~= b.remove(j).to_multiset()) by {
            vstd::seq_lib::to_multiset_remove(b, j);
            assert(less.to_multiset().insert(x) =~= a.to_multiset());
            assert forall|v: Value| #[trigger]
                less.to_multiset().count(v) == b.remove(j).to_multiset().count(v) by {
                assert(a.to_multiset().count(v) == less.to_multiset().insert(x).count(v));
            }
        }
        lemma_folded_turned(less, b.remove(j), of);
        lemma_folded_without(b, of, j);
    }
}

proof fn lemma_sum_folded(items: Seq<Value>)
    ensures
        sum(items) == folded(items, |v: Value| fraction(v)),
    decreases items.len(),
{
    if items.len() > 0 {
        lemma_sum_folded(items.drop_last());
    }
}

proof fn lemma_squares_folded(items: Seq<Value>)
    ensures
        squares(items) == folded(
            items,
            |v: Value| (fraction(v).0 * fraction(v).0, fraction(v).1 * fraction(v).1),
        ),
    decreases items.len(),
{
    if items.len() > 0 {
        lemma_squares_folded(items.drop_last());
    }
}

/// The sum, the mean and the spread of the same values are the same.
pub proof fn lemma_totals(a: Seq<Value>, b: Seq<Value>, over: Over, of_one: OfOne)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.len() == b.len(),
        total(a) == total(b),
        mean(a) == mean(b),
        deviation(a, over, of_one) == deviation(b, over, of_one),
{
    lemma_same_values(a, b);
    lemma_sum_folded(a);
    lemma_sum_folded(b);
    lemma_folded_turned(a, b, |v: Value| fraction(v));
    lemma_squares_folded(a);
    lemma_squares_folded(b);
    lemma_folded_turned(
        a,
        b,
        |v: Value| (fraction(v).0 * fraction(v).0, fraction(v).1 * fraction(v).1),
    );
    lemma_sorts(a, b);
}

proof fn lemma_sorts(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        sort_of(a) == sort_of(b),
{
    lemma_same_values(a, b);
    lemma_every(a, b, |v: Value| v is Int);
    lemma_every(b, a, |v: Value| v is Int);
    lemma_every(a, b, |v: Value| !clocked(v));
    lemma_every(b, a, |v: Value| !clocked(v));
    lemma_every(a, b, |v: Value| v is Duration);
    lemma_every(b, a, |v: Value| v is Duration);
    lemma_every(a, b, |v: Value| v is Time);
    lemma_every(b, a, |v: Value| v is Time);
}

/// What holds of each of some values holds of each of no others.
proof fn lemma_every(a: Seq<Value>, b: Seq<Value>, f: spec_fn(Value) -> bool)
    requires
        forall|v: Value| a.contains(v) <==> b.contains(v),
    ensures
        (forall|i: int| 0 <= i < a.len() ==> f(#[trigger] a[i])) ==> (forall|i: int|
            0 <= i < b.len() ==> f(#[trigger] b[i])),
{
    if forall|i: int| 0 <= i < a.len() ==> f(#[trigger] a[i]) {
        assert forall|i: int| 0 <= i < b.len() implies f(#[trigger] b[i]) by {
            assert(b.contains(b[i]));
            assert(a.contains(b[i]));
        }
    }
}

// ---- The numbers
/// `sum`, where no value is a text: its column, which is 0 of no numbers.
pub proof fn lemma_sum(e: Env, a: means::Aggregate, read: Seq<Value>, turn: Seq<int>)
    requires
        is_order(turn, read.len()),
        !has_text(read),
        a.agg is Sum,
        a.empty == Some(Value::Int(0)),
    ensures
        ({
            let every = in_this_turn(read, turn);
            aggregated(e, a, every, present(every)) == sum_of(read)
        }),
{
    let every = in_this_turn(read, turn);
    lemma_turn(read, turn);
    lemma_numbers(every, read);
    lemma_totals(numbers(every), numbers(read), Over::Sample, OfOne::Missing);
}

/// `avg`, where no value is a text. A mean of numbers that are no numbers of one sort is
/// `missing` to the meaning, and `NaN` to the module: it is left out here.
pub proof fn lemma_mean(e: Env, a: means::Aggregate, read: Seq<Value>, turn: Seq<int>)
    requires
        is_order(turn, read.len()),
        !has_text(read),
        a.agg is Avg,
        when_empty(a) is Missing,
        numbers(read).len() > 0 ==> !(mean(numbers(read)) is Missing),
    ensures
        ({
            let every = in_this_turn(read, turn);
            or_nan(aggregated(e, a, every, present(every))) == mean_of(read)
        }),
{
    let every = in_this_turn(read, turn);
    lemma_turn(read, turn);
    lemma_numbers(every, read);
    lemma_totals(numbers(every), numbers(read), Over::Sample, OfOne::Missing);
}

/// `stddev`, where no value is a text, with the same reserve as [`lemma_mean`].
pub proof fn lemma_deviation(
    e: Env,
    s: Hunted,
    a: means::Aggregate,
    read: Seq<Value>,
    turn: Seq<int>,
)
    requires
        is_order(turn, read.len()),
        !has_text(read),
        a.agg matches means::Agg::Stdev(over, of_one) && taken(e, over) == Over::Sample && (taken(
            e,
            of_one,
        ) is Zero <==> second(s, "one-value-stdev"@)),
        numbers(read).len() > 1 ==> !(deviation(numbers(read), Over::Sample, OfOne::Missing)
            is Missing),
    ensures
        ({
            let every = in_this_turn(read, turn);
            or_nan(aggregated(e, a, every, present(every))) == deviation_of(s, read)
        }),
{
    let every = in_this_turn(read, turn);
    lemma_turn(read, turn);
    lemma_numbers(every, read);
    let of_one = taken(e, a.agg->Stdev_1);
    lemma_totals(numbers(every), numbers(read), Over::Sample, of_one);
    let of = numbers(read);
    if of.len() > 1 {
        assert(deviation(of, Over::Sample, of_one) == deviation(of, Over::Sample, OfOne::Missing));
    }
}

// ---- The least and the greatest
/// Whether none of the values is further than this one.
pub open spec fn none_further(of: Seq<Value>, greatest: bool, v: Value) -> bool {
    forall|j: int|
        0 <= j < of.len() ==> keys(key(#[trigger] of[j]), key(v)) != if greatest {
            Order::After
        } else {
            Order::Before
        }
}

/// The least or the greatest of some values is one of them, and none is further.
proof fn lemma_extreme(of: Seq<Value>, greatest: bool)
    requires
        of.len() > 0,
    ensures
        of.contains(extreme(of, greatest)),
        none_further(of, greatest, extreme(of, greatest)),
    decreases of.len(),
{
    reveal_with_fuel(extreme, 2);
    let r = extreme(of, greatest);
    if of.len() == 1 {
        assert(of[0] == r);
        lemma_keys(key(r), key(r));
    } else {
        let rest = of.drop_last();
        lemma_extreme(rest, greatest);
        let best = extreme(rest, greatest);
        let last = of[of.len() - 1];
        lemma_keys(key(r), key(r));
        if r == best {
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == best;
            assert(of[k] == best);
        }
        assert forall|i: int| 0 <= i < of.len() implies keys(key(#[trigger] of[i]), key(r))
            != if greatest {
            Order::After
        } else {
            Order::Before
        } by {
            if i < rest.len() {
                assert(rest[i] == of[i]);
                lemma_key_chain(key(of[i]), key(best), key(last));
                lemma_key_chain(key(best), key(last), key(of[i]));
                lemma_key_turn(key(of[i]), key(best));
                lemma_key_turn(key(of[i]), key(last));
                lemma_key_turn(key(best), key(last));
                lemma_keys(key(of[i]), key(best));
            }
        }
    }
}

/// `min` and `max`, where no value is a text.
pub proof fn lemma_outer(
    e: Env,
    a: means::Aggregate,
    read: Seq<Value>,
    turn: Seq<int>,
    greatest: bool,
)
    requires
        is_order(turn, read.len()),
        !has_text(read),
        if greatest {
            a.agg is Max
        } else {
            a.agg is Min
        },
        when_empty(a) is Missing,
    ensures
        ({
            let every = in_this_turn(read, turn);
            outer_of(read, greatest, or_nan(aggregated(e, a, every, present(every))))
        }),
{
    let every = in_this_turn(read, turn);
    lemma_turn(read, turn);
    lemma_numbers(every, read);
    let (here, of) = (present(every), present(read));
    lemma_same_values(here, of);
    if of.len() > 0 {
        lemma_extreme(here, greatest);
        let v = extreme(here, greatest);
        assert(of.contains(v));
        assert(!(v is Missing)) by {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
            read.lemma_filter_pred(|v: Value| !(v is Missing), i);
        }
        let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
        assert forall|j: int| 0 <= j < of.len() implies keys(key(#[trigger] of[j]), key(v))
            != if greatest {
            Order::After
        } else {
            Order::Before
        } by {
            assert(of.contains(of[j]));
            let k = choose|k: int| 0 <= k < here.len() && here[k] == of[j];
            assert(here[k] == of[j]);
        }
        assert(v == of[i]);
    }
}

// ---- The different values
/// The keys of some values.
spec fn keys_in(of: Seq<Value>) -> vstd::set::Set<Key> {
    of.map_values(|v: Value| key(v)).to_set()
}

/// `different` has one value of each key.
proof fn lemma_different(of: Seq<Value>)
    ensures
        different(of).len() == keys_in(of).len(),
        forall|k: Key| #[trigger]
            keys_in(of).contains(k) <==> keys_in(different(of)).contains(k),
        different(of).map_values(|v: Value| key(v)).no_duplicates(),
    decreases of.len(),
{
    let named = |v: Value| key(v);
    if of.len() == 0 {
        assert(of.map_values(named) =~= Seq::<Key>::empty());
    } else {
        let rest = of.drop_last();
        lemma_different(rest);
        let (before, last) = (different(rest), of.last());
        assert(of.map_values(named) =~= rest.map_values(named).push(key(last)));
        rest.map_values(named).lemma_push_to_set_commute(key(last));
        assert(has_key(before, last) <==> before.map_values(named).contains(key(last))) by {
            if has_key(before, last) {
                let i = choose|i: int|
                    0 <= i < before.len() && key(#[trigger] before[i]) == key(last);
                assert(before.map_values(named)[i] == key(last));
            }
            if before.map_values(named).contains(key(last)) {
                let i = choose|i: int|
                    0 <= i < before.len() && before.map_values(named)[i] == key(last);
                assert(key(before[i]) == key(last));
            }
        }
        assert(before.map_values(named).to_set().contains(key(last))
            <==> before.map_values(named).contains(key(last)));
        if !has_key(before, last) {
            assert(before.push(last).map_values(named) =~= before.map_values(named).push(
                key(last),
            ));
            before.map_values(named).lemma_push_to_set_commute(key(last));
        } else {
            assert(keys_in(of) =~= keys_in(rest));
        }
    }
    different(of).map_values(named).unique_seq_to_set();
    assert(keys_in(of) =~= keys_in(different(of)));
}

/// The same values have as many different ones, in any order.
pub proof fn lemma_distinct_turned(read: Seq<Value>, turn: Seq<int>)
    requires
        is_order(turn, read.len()),
    ensures
        different(present(in_this_turn(read, turn))).len() == different(present(read)).len(),
{
    let every = in_this_turn(read, turn);
    lemma_turn(read, turn);
    lemma_numbers(every, read);
    let (a, b) = (present(every), present(read));
    lemma_same_values(a, b);
    lemma_different(a);
    lemma_different(b);
    let named = |v: Value| key(v);
    assert(keys_in(a) =~= keys_in(b)) by {
        assert forall|k: Key| a.map_values(named).contains(k) <==> b.map_values(named).contains(
            k,
        ) by {
            if a.map_values(named).contains(k) {
                let i = choose|i: int| 0 <= i < a.len() && a.map_values(named)[i] == k;
                assert(a.contains(a[i]));
                let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
                assert(b.map_values(named)[j] == k);
            }
            if b.map_values(named).contains(k) {
                let i = choose|i: int| 0 <= i < b.len() && b.map_values(named)[i] == k;
                assert(b.contains(b[i]));
                let j = choose|j: int| 0 <= j < a.len() && a[j] == b[i];
                assert(a.map_values(named)[j] == k);
            }
        }
    }
}

// ---- The values that are picked
/// `any`: the first of the values in the order that the engine picks.
pub proof fn lemma_any(e: Env, a: means::Aggregate, read: Seq<Value>, turn: Seq<int>)
    requires
        is_order(turn, read.len()),
        a.agg is Any,
    ensures
        ({
            let every = in_this_turn(read, turn);
            any_of(read, aggregated(e, a, every, present(every)))
        }),
{
    let every = in_this_turn(read, turn);
    lemma_turn(read, turn);
    lemma_numbers(every, read);
    let (here, of) = (present(every), present(read));
    lemma_same_values(here, of);
    let there = |v: Value| !(v is Missing);
    if here.len() > 0 {
        let v = here[0];
        assert(here.contains(v));
        let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
        read.lemma_filter_pred(there, i);
        read.lemma_filter_contains_rev(there, v);
        let k = choose|k: int| 0 <= k < read.len() && read[k] == v;
        assert(read[k] == v);
    } else {
        assert forall|i: int| 0 <= i < read.len() implies (#[trigger] read[i]) is Missing by {
            if !(read[i] is Missing) {
                read.lemma_filter_contains(there, i);
            }
        }
    }
}

/// `array_agg` and `array_agg_distinct`: the values in the order that the engine picks.
pub proof fn lemma_list(
    e: Env,
    a: means::Aggregate,
    read: Seq<Value>,
    turn: Seq<int>,
    most: Option<u32>,
)
    requires
        is_order(turn, read.len()),
        a.agg is List || a.agg is Distincts,
        a.empty is None,
        match (a.max, most) {
            (None, None) => true,
            (Some(c), Some(n)) => taken(e, c) == n as nat,
            _ => false,
        },
    ensures
        ({
            let every = in_this_turn(read, turn);
            list_of(read, a.agg is Distincts, most, aggregated(e, a, every, present(every)))
        }),
{
    let every = in_this_turn(read, turn);
    let v = aggregated(e, a, every, present(every));
    let of = if a.agg is Distincts {
        different(present(every))
    } else {
        present(every)
    };
    let got = super::meaning::groups::at_most(of, most);
    assert(v == Value::List(got)) by {
        if got.len() == 0 {
            assert(got =~= Seq::<Value>::empty());
        }
    }
    assert(v == super::meaning::groups::list_in_turn(read, turn, a.agg is Distincts, most));
}

/// A value that the module picks in the order of a table, or by another column: `turn` is
/// the rows in that order, which `before` says of two of them.
pub proof fn lemma_first_counting(
    read: Seq<Value>,
    turn: Seq<int>,
    counts: spec_fn(Value) -> bool,
    before: spec_fn(int, int) -> bool,
) -> (i: int)
    requires
        is_order(turn, read.len()),
        forall|a: int, b: int|
            0 <= a < b < turn.len() ==> !#[trigger] before(turn[b], turn[a]),
        forall|i: int| !#[trigger] before(i, i),
        exists|i: int| 0 <= i < read.len() && counts(#[trigger] read[i]),
    ensures
        0 <= i < read.len(),
        counts(read[i]),
        in_this_turn(read, turn).filter(counts).len() > 0,
        in_this_turn(read, turn).filter(counts)[0] == read[i],
        forall|j: int|
            0 <= j < read.len() && counts(#[trigger] read[j]) ==> !before(j, i),
{
    let every = in_this_turn(read, turn);
    let some = choose|i: int| 0 <= i < read.len() && counts(#[trigger] read[i]);
    lemma_is_order(turn, read.len());
    assert(turn.contains(some));
    let at = choose|k: int| 0 <= k < turn.len() && turn[k] == some;
    assert(every[at] == read[some]);
    let k = lemma_first_of(every, counts, at);
    let i = turn[k];
    assert forall|j: int| 0 <= j < read.len() && counts(#[trigger] read[j]) implies !before(
        j,
        i,
    ) by {
        assert(turn.contains(j));
        let b = choose|b: int| 0 <= b < turn.len() && turn[b] == j;
        assert(every[b] == read[j]);
        assert(k <= b);
        if k < b {
            assert(!before(turn[b], turn[k]));
        }
    }
    i
}

/// The first that stays of a filter is the first of which the test holds.
proof fn lemma_first_of(of: Seq<Value>, f: spec_fn(Value) -> bool, some: int) -> (k: int)
    requires
        0 <= some < of.len(),
        f(of[some]),
    ensures
        0 <= k <= some,
        f(of[k]),
        of.filter(f).len() > 0,
        of.filter(f)[0] == of[k],
        forall|b: int| 0 <= b < of.len() && f(#[trigger] of[b]) ==> k <= b,
    decreases of.len(),
{
    reveal(Seq::filter);
    let rest = of.drop_last();
    if exists|b: int| 0 <= b < rest.len() && f(#[trigger] rest[b]) {
        let b = choose|b: int| 0 <= b < rest.len() && f(#[trigger] rest[b]);
        let k = lemma_first_of(rest, f, b);
        assert(of.filter(f)[0] == rest.filter(f)[0]);
        assert forall|b: int| 0 <= b < of.len() && f(#[trigger] of[b]) implies k <= b by {
            if b < rest.len() {
                assert(rest[b] == of[b]);
            }
        }
        if some < rest.len() {
            assert(rest[some] == of[some]);
        }
        k
    } else {
        assert forall|b: int| 0 <= b < rest.len() implies !f(#[trigger] rest[b]) by {}
        assert(rest.filter(f).len() == 0) by {
            if rest.filter(f).len() > 0 {
                let v = rest.filter(f)[0];
                rest.lemma_filter_pred(f, 0);
                rest.lemma_filter_contains_rev(f, v);
            }
        }
        assert(some == of.len() - 1) by {
            if some < rest.len() {
                assert(rest[some] == of[some]);
            }
        }
        assert forall|b: int| 0 <= b < of.len() && f(#[trigger] of[b]) implies some <= b by {
            if b < rest.len() {
                assert(rest[b] == of[b]);
            }
        }
        some
    }
}

// ---- The rows of a group that an aggregate reads
/// The rows of a group that meet a condition are the meaning's members: where the group is
/// the rows that are together with `rep`, and the condition holds of the rows that meet
/// those of the aggregate.
pub proof fn lemma_members_are(
    s: Hunted,
    by: Seq<By>,
    when: Seq<Part>,
    found: Seq<Value>,
    wide: Flow,
    rep: int,
    group: Seq<int>,
    says: spec_fn(int) -> bool,
)
    requires
        forall|j: int, k: int|
            0 <= j < k < group.len() ==> #[trigger] group[j] < #[trigger] group[k],
        forall|i: int| #[trigger]
            group.contains(i) <==> 0 <= i < wide.rows.len() && super::meaning::groups::together(
                s,
                by,
                found,
                wide,
                i,
                rep,
            ),
        forall|i: int|
            0 <= i < wide.rows.len() ==> (#[trigger] says(i) <==> super::meaning::groups::meets(
                s,
                when,
                found,
                wide.rows[i].cols,
            )),
    ensures
        members(s, by, when, found, wide, rep, group.filter(says)),
{
    let rows = group.filter(says);
    assert forall|k: int| 0 <= k < rows.len() implies 0 <= #[trigger] rows[k] < wide.rows.len()
        && reads_row(s, by, when, found, wide, rep, rows[k]) by {
        group.lemma_filter_pred(says, k);
        assert(rows.contains(rows[k]));
        group.lemma_filter_contains_rev(says, rows[k]);
    }
    lemma_rising(group, says);
    assert forall|i: int|
        0 <= i < wide.rows.len() && #[trigger] reads_row(
            s,
            by,
            when,
            found,
            wide,
            rep,
            i,
        ) implies rows.contains(i) by {
        assert(group.contains(i));
        let k = choose|k: int| 0 <= k < group.len() && group[k] == i;
        assert(says(i));
        group.lemma_filter_contains(says, k);
    }
}

/// A filter of numbers that go up leaves numbers that go up.
proof fn lemma_rising(of: Seq<int>, f: spec_fn(int) -> bool)
    requires
        forall|j: int, k: int| 0 <= j < k < of.len() ==> #[trigger] of[j] < #[trigger] of[k],
    ensures
        forall|j: int, k: int|
            0 <= j < k < of.filter(f).len() ==> #[trigger] of.filter(f)[j] < #[trigger] of.filter(
                f,
            )[k],
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|j: int, k: int| 0 <= j < k < rest.len() implies #[trigger] rest[j]
            < #[trigger] rest[k] by {
            assert(of[j] < of[k]);
        }
        lemma_rising(rest, f);
        assert forall|j: int| 0 <= j < rest.filter(f).len() implies #[trigger] rest.filter(f)[j]
            < of.last() by {
            let v = rest.filter(f)[j];
            assert(rest.filter(f).contains(v));
            rest.lemma_filter_contains_rev(f, v);
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == v;
            assert(of[i] < of[of.len() - 1]);
        }
    }
}

} // verus!
