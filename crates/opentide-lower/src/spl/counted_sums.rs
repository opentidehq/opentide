//! What an aggregate says of the numbers and the times that it reads, and what Splunk's gives
//! of them.
//!
//! What is proved: `sum`, `avg`, `min` and `max` of the values of some rows, in whatever order the
//! engine reads them, are Splunk's of the same rows in any order of theirs ([`lemma_summed`],
//! [`lemma_averaged`], [`lemma_outermost`]). A sum is exact in both, and rounded once; of two
//! times the one that is no later has no more seconds, also as doubles ([`lemma_seconds_grow`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{aggregated, mean, sum, summed, total};
use opentide_semantics::env::Env;
use opentide_semantics::function::{extreme, present};
use opentide_semantics::module as means;
use opentide_semantics::number::{
    clocked, doublings, fraction, nearest, nearest_size, number, operand, real_value, rounded,
};
use opentide_semantics::value::{Order, Text, Value, key, keys, one, scaled, texts, two_to};
use opentide_semantics::words::Half;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::counted_amounts::small_numbers;

use super::counted_gives::{lemma_present_bag, lemma_same_items};
use super::counted_rows::{flat, lemma_flat_bag};
use super::meaning::stages::statistics::{
    Asked, amount, is_number, is_outer, like, number_order, numbers_in, outer, outer_text,
    same_number, texts_in,
};
use super::meaning::{is_time, plain, seconds_of};
use crate::told::doubles::{
    SIGN, lemma_doublings, lemma_powers, lemma_scaled, lemma_size_grows, lemma_two_to_above,
    size_of,
};
use crate::told::repeated::is_of;

verus! {

// ---- The double of a greater number
/// A greater number is doubled no fewer times.
proof fn lemma_doublings_grow(a: nat, b: nat, d: nat)
    requires
        a <= b,
        d > 0,
    ensures
        doublings(a, d) <= doublings(b, d),
    decreases b - d,
{
    if !(d == 0 || b < two_to(53) * d || b < 2 * d) {
        if !(a < two_to(53) * d || a < 2 * d) {
            lemma_doublings_grow(a, b, 2 * d);
        }
    }
}

/// Rounding keeps the order.
proof fn lemma_rounded_grows(a: int, b: int, x: int)
    requires
        0 <= a <= b,
        x > 0,
    ensures
        rounded(a, x, Half::Even) <= rounded(b, x, Half::Even),
        rounded(a, x, Half::Even) >= 0,
{
    let (p, q) = (a / x, b / x);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(a, b, x);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a, x);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, x);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, x);
    vstd::arithmetic::div_mod::lemma_mod_bound(a, x);
    vstd::arithmetic::div_mod::lemma_mod_bound(b, x);
    assert(p <= q);
    if p == q {
        assert(a % x <= b % x);
    }
}

/// How a rounded number stands to the powers beside it.
pub(crate) proof fn lemma_rounded_within(a: int, x: int, low: int, high: int)
    requires
        0 <= low * x <= a < high * x,
        x > 0,
    ensures
        low <= rounded(a, x, Half::Even) <= high,
{
    let q = a / x;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, x);
    vstd::arithmetic::div_mod::lemma_mod_bound(a, x);
    assert(low <= q < high) by (nonlinear_arith)
        requires
            low * x <= a < high * x,
            a == x * q + a % x,
            0 <= a % x < x,
            x > 0,
    ;
}

/// The nearest double of a greater number is no smaller.
#[verifier::spinoff_prover]
proof fn lemma_nearest_grows(a: nat, b: nat, d: nat)
    requires
        a <= b,
        d > 0,
    ensures
        nearest_size(a, d) <= nearest_size(b, d),
{
    let unit = two_to(1074);
    lemma_two_to_above(1074);
    let (m, n) = (a * unit, b * unit);
    assert(m <= n) by (nonlinear_arith)
        requires
            m == a * unit,
            n == b * unit,
            a <= b,
    ;
    let (p, q) = (doublings(m, d), doublings(n, d));
    lemma_doublings_grow(m, n, d);
    lemma_doublings(m, d);
    lemma_doublings(n, d);
    lemma_two_to_above(p);
    lemma_two_to_above(q);
    let (x, y) = ((d * two_to(p)) as int, (d * two_to(q)) as int);
    assert(x > 0 && y > 0) by (nonlinear_arith)
        requires
            x == d * two_to(p),
            y == d * two_to(q),
            d > 0,
            two_to(p) > 0,
            two_to(q) > 0,
    ;
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    if p == q {
        lemma_rounded_grows(m as int, n as int, x);
    } else {
        assert(0 * x == 0);
        lemma_rounded_within(m as int, x, 0, two_to(53) as int);
        lemma_rounded_within(n as int, y, whole as int, two_to(53) as int);
        assert(p * whole + two_to(53) <= q * whole + whole) by (nonlinear_arith)
            requires
                p + 1 <= q,
                two_to(53) == 2 * whole,
        ;
    }
}

/// The seconds of a time are in units of 2^-1074 no fewer than those of an earlier one.
#[verifier::spinoff_prover]
proof fn lemma_seconds_place(a: int, b: int, d: int)
    requires
        a <= b,
        d > 0,
        nearest(a, d) is Some,
        nearest(b, d) is Some,
    ensures
        scaled(nearest(a, d)->0) <= scaled(nearest(b, d)->0),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let of = |n: int|
        nearest_size(
            (if n < 0 {
                -n
            } else {
                n
            }) as nat,
            d as nat,
        );
    let (s, t) = (of(a), of(b));
    assert(s < 2047 * whole && t < 2047 * whole);
    lemma_scaled(nearest(a, d)->0);
    lemma_scaled(nearest(b, d)->0);
    if a >= 0 {
        lemma_nearest_grows(a as nat, b as nat, d as nat);
        if s < t {
            lemma_size_grows(s, t);
        }
    } else if b < 0 {
        lemma_nearest_grows((-b) as nat, (-a) as nat, d as nat);
        if t < s {
            lemma_size_grows(t, s);
        }
    }
}

/// Of two times the earlier has no more seconds, as doubles too.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_seconds_grow(a: Value, b: Value)
    requires
        is_time(a),
        is_time(b),
        a->Time_0 <= b->Time_0,
    ensures
        plain(a) is Real && plain(b) is Real,
        !(number_order(plain(a), plain(b)) is After),
{
    super::compared::lemma_has_seconds(a);
    super::compared::lemma_has_seconds(b);
    let d = 1_000_000_000int;
    assert(one(a) == a && one(b) == b);
    assert(plain(a) == real_value(a->Time_0, d));
    assert(plain(b) == real_value(b->Time_0, d));
    lemma_seconds_place(a->Time_0, b->Time_0, d);
}

// ---- What is read
/// Whether each of some values is a number.
pub(in crate::spl) open spec fn are_numbers(items: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Int || items[i] is Real
}

/// Whether each of some values is a time.
pub(in crate::spl) open spec fn are_times(items: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < items.len() ==> is_time(#[trigger] items[i])
}

/// Whether each of some values is as much to the module as to Splunk: no time, and a text has no
/// blank around the number that it writes.
pub(in crate::spl) open spec fn are_bare(items: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < items.len() ==> is_bare(#[trigger] items[i])
}

/// Whether one is.
pub(in crate::spl) open spec fn is_bare(x: Value) -> bool {
    !(x is Missing) && amount(x) == operand(x)
}

/// What is so of the items of a list is so of those of its other orders.
pub(in crate::spl) proof fn lemma_still(a: Seq<Value>, b: Seq<Value>, so: spec_fn(Value) -> bool)
    requires
        a.to_multiset() == b.to_multiset(),
        forall|i: int| 0 <= i < a.len() ==> so(#[trigger] a[i]),
    ensures
        forall|i: int| 0 <= i < b.len() ==> so(#[trigger] b[i]),
{
    lemma_same_items(a, b);
    assert forall|i: int| 0 <= i < b.len() implies so(#[trigger] b[i]) by {
        assert(b.contains(b[i]));
        assert(a.contains(b[i]));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == b[i];
        assert(so(a[j]));
    }
}

/// The number that a value is, and nothing where it is none.
spec fn as_operand() -> spec_fn(Value) -> Value {
    |v: Value|
        match operand(v) {
            Some(v) => v,
            None => Value::Missing,
        }
}

/// The numbers that the module reads are Splunk's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_summed_numbers(items: Seq<Value>)
    requires
        are_bare(items),
    ensures
        summed(items) == numbers_in(items, false),
    decreases items.len(),
{
    hide(amount);
    hide(operand);
    let f = as_operand();
    let has = |x: Value| amount(x) is Some;
    let of = |x: Value| amount(x)->0;
    let there = |v: Value| !(v is Missing);
    let read = items.map_values(f);
    assert(summed(items) == read.filter(there)) by {
        super::cells::lemma_same_filter(read, there, |v: Value| !(v is Missing));
        assert(read =~= items.map_values(
            |v: Value|
                match operand(v) {
                    Some(v) => v,
                    None => Value::Missing,
                },
        ));
    }
    super::cells::lemma_same_filter(items, has, |x: Value| amount(x) is Some);
    assert(numbers_in(items, false) =~= items.filter(has).map_values(of));
    reveal(Seq::filter);
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert(are_bare(front)) by {
            assert forall|i: int| 0 <= i < front.len() implies is_bare(#[trigger] front[i]) by {
                assert(front[i] == items[i]);
            }
        }
        lemma_summed_numbers(front);
        let before = front.map_values(f);
        super::cells::lemma_same_filter(before, there, |v: Value| !(v is Missing));
        super::cells::lemma_same_filter(front, has, |x: Value| amount(x) is Some);
        assert(front.map_values(
            |v: Value|
                match operand(v) {
                    Some(v) => v,
                    None => Value::Missing,
                },
        ) =~= before);
        assert(numbers_in(front, false) =~= front.filter(has).map_values(of));
        assert(read.drop_last() =~= before);
        assert(is_bare(items[items.len() - 1]));
        lemma_operand_there(x);
        assert(read.last() == f(x));
        if has(x) {
            assert(front.filter(has).push(x).map_values(of) =~= front.filter(has).map_values(
                of,
            ).push(of(x)));
        }
    } else {
        assert(read.filter(there) =~= Seq::empty());
        assert(items.filter(has).map_values(of) =~= Seq::empty());
    }
}

/// A number is there.
proof fn lemma_operand_there(x: Value)
    ensures
        operand(x) is Some && amount(x) == operand(x) ==> !(operand(x)->0 is Missing) && (operand(
            x,
        )->0 is Int || operand(x)->0 is Real),
{
    lemma_amount_number(x);
}

/// What a value is to an aggregate is a number.
proof fn lemma_amount_number(x: Value)
    ensures
        amount(x) matches Some(n) ==> n is Int || n is Real,
{
    match x {
        Value::Str(t) => {},
        _ => {
            assert(number(plain(x)) matches Some(n) ==> n is Int || n is Real);
        },
    }
}

/// The numbers among some values are numbers.
pub(in crate::spl) proof fn lemma_numbers_in(items: Seq<Value>)
    ensures
        are_numbers(numbers_in(items, false)),
{
    hide(amount);
    let has = |x: Value| amount(x) is Some;
    assert forall|i: int| 0 <= i < numbers_in(items, false).len() implies {
        ||| (#[trigger] numbers_in(items, false)[i]) is Int
        ||| numbers_in(items, false)[i] is Real
    } by {
        let kept = items.filter(|x: Value| amount(x) is Some);
        super::cells::lemma_same_filter(items, has, |x: Value| amount(x) is Some);
        items.lemma_filter_pred(has, i);
        lemma_amount_number(kept[i]);
    }
}

/// A value alone where it is kept, else nothing.
spec fn its_kept(keep: spec_fn(Value) -> bool) -> spec_fn(Value) -> Seq<Value> {
    |x: Value|
        if keep(x) {
            seq![x]
        } else {
            Seq::empty()
        }
}

/// A filter is the values that are kept, each alone.
proof fn lemma_kept_flat(items: Seq<Value>, keep: spec_fn(Value) -> bool)
    ensures
        items.filter(keep) == flat(items, its_kept(keep)),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        lemma_kept_flat(front, keep);
        let before = front.filter(keep);
        if keep(x) {
            assert(before + seq![x] =~= before.push(x));
        } else {
            assert(before + Seq::<Value>::empty() =~= before);
        }
    }
}

/// What is kept of the values of another order is the same.
pub(in crate::spl) proof fn lemma_filter_bag(
    a: Seq<Value>,
    b: Seq<Value>,
    keep: spec_fn(Value) -> bool,
)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.filter(keep).to_multiset() == b.filter(keep).to_multiset(),
{
    lemma_kept_flat(a, keep);
    lemma_kept_flat(b, keep);
    lemma_flat_bag(a, b, its_kept(keep));
}

/// The number that a value is, alone.
spec fn its_number() -> spec_fn(Value) -> Seq<Value> {
    |x: Value|
        match amount(x) {
            Some(n) => seq![n],
            None => Seq::empty(),
        }
}

/// The numbers among some values are those of each.
proof fn lemma_numbers_flat(items: Seq<Value>)
    ensures
        numbers_in(items, false) == flat(items, its_number()),
    decreases items.len(),
{
    hide(amount);
    reveal(Seq::filter);
    let has = |x: Value| amount(x) is Some;
    let of = |x: Value| amount(x)->0;
    super::cells::lemma_same_filter(items, has, |x: Value| amount(x) is Some);
    assert(numbers_in(items, false) =~= items.filter(has).map_values(of));
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        lemma_numbers_flat(front);
        super::cells::lemma_same_filter(front, has, |x: Value| amount(x) is Some);
        assert(numbers_in(front, false) =~= front.filter(has).map_values(of));
        let before = numbers_in(front, false);
        if has(x) {
            assert(front.filter(has).push(x).map_values(of) =~= before.push(of(x)));
            assert(before + seq![of(x)] =~= before.push(of(x)));
        } else {
            assert(before + Seq::<Value>::empty() =~= before);
        }
    } else {
        assert(items.filter(has).map_values(of) =~= Seq::empty());
    }
}

/// The numbers among two lists.
pub(in crate::spl) proof fn lemma_numbers_add(a: Seq<Value>, b: Seq<Value>)
    ensures
        numbers_in(a + b, false) == numbers_in(a, false) + numbers_in(b, false),
{
    hide(amount);
    let has = |x: Value| amount(x) is Some;
    let of = |x: Value| amount(x)->0;
    Seq::filter_distributes_over_add(a, b, has);
    super::cells::lemma_same_filter(a + b, has, |x: Value| amount(x) is Some);
    super::cells::lemma_same_filter(a, has, |x: Value| amount(x) is Some);
    super::cells::lemma_same_filter(b, has, |x: Value| amount(x) is Some);
    assert((a.filter(has) + b.filter(has)).map_values(of) =~= a.filter(has).map_values(of)
        + b.filter(has).map_values(of));
}

/// The numbers among some values are, in another order, those in another order.
pub(in crate::spl) proof fn lemma_numbers_bag(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        numbers_in(a, false).to_multiset() == numbers_in(b, false).to_multiset(),
{
    lemma_numbers_flat(a);
    lemma_numbers_flat(b);
    lemma_flat_bag(a, b, its_number());
}

// ---- Sums
/// One more number of a sum.
spec fn added() -> spec_fn((int, int), Value) -> (int, int) {
    |so: (int, int), x: Value| (so.0 * fraction(x).1 + fraction(x).0 * so.1, so.1 * fraction(x).1)
}

/// A sum is made one number after another.
proof fn lemma_sum_folds(items: Seq<Value>)
    ensures
        sum(items) == items.fold_left((0int, 1int), added()),
    decreases items.len(),
{
    reveal(Seq::fold_left);
    if items.len() > 0 {
        lemma_sum_folds(items.drop_last());
    }
}

/// Two fractions are added in either order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_added_twice(n: int, d: int, m: int, e: int, k: int, g: int)
    ensures
        (n * e + m * d) * g + k * (d * e) == (n * g + k * d) * e + m * (d * g),
        (d * e) * g == (d * g) * e,
{
    let (x, y) = (n * e, m * d);
    assert((x + y) * g == x * g + y * g) by (nonlinear_arith);
    let (u, v) = (n * g, k * d);
    assert((u + v) * e == u * e + v * e) by (nonlinear_arith);
    assert((n * e) * g == (n * g) * e) by (nonlinear_arith);
    assert((m * d) * g == m * (d * g)) by (nonlinear_arith);
    assert((k * d) * e == k * (d * e)) by (nonlinear_arith);
    assert((d * e) * g == (d * g) * e) by (nonlinear_arith);
}

/// The same numbers in another order have the same sum.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_sum_bag(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        sum(a) == sum(b),
{
    let f = added();
    assert(vstd::seq_lib::commutative_foldl(f)) by {
        assert forall|x: Value, y: Value, v: (int, int)| #[trigger]
            f(f(v, x), y) == f(f(v, y), x) by {
            let ((n, d), (m, e), (k, g)) = (v, fraction(x), fraction(y));
            lemma_added_twice(n, d, m, e, k, g);
        }
    }
    vstd::seq_lib::lemma_fold_left_permutation(a, b, f, (0int, 1int));
    lemma_sum_folds(a);
    lemma_sum_folds(b);
}

/// A sum of whole numbers is one.
proof fn lemma_whole_sum(items: Seq<Value>)
    requires
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Int,
    ensures
        sum(items).1 == 1,
    decreases items.len(),
{
    if items.len() > 0 {
        let front = items.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies (#[trigger] front[i]) is Int by {
            assert(front[i] == items[i]);
        }
        lemma_whole_sum(front);
        assert(items[items.len() - 1] is Int);
    }
}

/// Whether the sum of some numbers has a value in a module: a whole one 64 bits, another a
/// double.
pub(in crate::spl) open spec fn sum_fits(items: Seq<Value>) -> bool {
    !(total(items) is Missing)
}

/// Whether an aggregate is proved of what it reads.
pub(in crate::spl) open spec fn is_ready(ask: Asked, items: Seq<Value>) -> bool {
    &&& ask.function is Sum ==> sum_fits(numbers_in(items, false))
    &&& ask.function is Percentile ==> super::counted_shares::few_enough(items)
    &&& ask.function is Range ==> super::counted_range::range_fits(numbers_in(items, false))
}

/// So it is of them in another order.
pub(in crate::spl) proof fn lemma_ready_items(ask: Asked, a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
        is_ready(ask, a),
    ensures
        is_ready(ask, b),
{
    lemma_numbers_bag(a, b);
    lemma_numbers_in(a);
    lemma_same_total(numbers_in(a, false), numbers_in(b, false));
    lemma_same_items(a, b);
    super::counted_range::lemma_range_bag(numbers_in(a, false), numbers_in(b, false));
    if ask.function is Percentile {
        lemma_small_bag(a, b);
    }
}

/// So are whole numbers that are small.
proof fn lemma_small_bag(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
        small_numbers(a),
    ensures
        small_numbers(b),
{
    hide(amount);
    let so = |x: Value|
        amount(x) matches Some(Value::Int(n)) ==> -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000;
    assert forall|i: int| 0 <= i < a.len() implies so(#[trigger] a[i]) by {}
    lemma_still(a, b, so);
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] amount(b[i]) matches Some(
        Value::Int(n),
    ) ==> -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000) by {
        assert(so(b[i]));
    }
}

/// Whether none of some values is a time or a duration.
pub(in crate::spl) open spec fn are_unclocked(items: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < items.len() ==> !clocked(one(#[trigger] items[i]))
}

/// What a sum reads of them is numbers.
pub(in crate::spl) proof fn lemma_summed_are(items: Seq<Value>)
    requires
        are_unclocked(items),
    ensures
        are_numbers(summed(items)),
{
    let read = items.map_values(as_operand());
    let there = |v: Value| !(v is Missing);
    super::cells::lemma_same_filter(read, there, |v: Value| !(v is Missing));
    assert(read =~= items.map_values(
        |v: Value|
            match operand(v) {
                Some(v) => v,
                None => Value::Missing,
            },
    ));
    assert(summed(items) == read.filter(there));
    assert forall|i: int| 0 <= i < read.filter(there).len() implies (#[trigger] read.filter(
        there,
    )[i]) is Int || read.filter(there)[i] is Real by {
        let x = read.filter(there)[i];
        read.lemma_filter_pred(there, i);
        assert(read.filter(there).contains(x));
        read.lemma_filter_contains_rev(there, x);
        let k = choose|k: int| 0 <= k < read.len() && read[k] == x;
        assert(!clocked(one(items[k])));
        assert(x == as_operand()(items[k]));
    }
}

/// What the aggregate read, in the engine's order.
pub(in crate::spl) proof fn lemma_read(
    e: Env,
    a: means::Aggregate,
    items: Seq<Value>,
    v: Value,
) -> (read: Seq<Value>)
    requires
        a.order is None,
        is_of(e, a, items, v),
    ensures
        read.to_multiset() == present(items).to_multiset(),
        exists|every: Seq<Value>| #[trigger]
            present(every) == read && v == aggregated(e, a, every, read),
{
    let every = choose|every: Seq<Value>|
        #![trigger present(every)]
        every.to_multiset() == items.to_multiset() && (a.order is Some
            ==> crate::told::repeated::goes_up(every)) && v == aggregated(
            e,
            a,
            every,
            present(every),
        );
    lemma_present_bag(every, items);
    present(every)
}

/// `sum` is Splunk's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_summed(e: Env, a: means::Aggregate, items: Seq<Value>, v: Value)
    requires
        a.agg is Sum,
        a.order is None,
        a.empty == Some(Value::Missing),
        is_of(e, a, items, v),
        are_unclocked(present(items)),
    ensures
        are_bare(present(items)) && sum_fits(numbers_in(present(items), false)) ==> ({
            let numbers = numbers_in(present(items), false);
            if numbers.len() == 0 {
                v is Missing
            } else {
                is_number(v, sum(numbers))
            }
        }),
        v is Missing || v is Int || v is Real,
{
    let held = present(items);
    let read = lemma_read(e, a, items, v);
    lemma_still(held, read, |x: Value| !clocked(one(x)));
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
    lemma_sum_bag(sums, numbers);
    lemma_numbers_in(read);
    lemma_numbers_in(held);
    lemma_same_total(sums, numbers);
    if numbers.len() > 0 {
        assert(v == total(sums));
        if forall|i: int| 0 <= i < sums.len() ==> (#[trigger] sums[i]) is Int {
            lemma_whole_sum(sums);
        }
    }
}

/// The same numbers in another order have the same total and mean.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_same_total(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
        are_numbers(a),
    ensures
        total(a) == total(b),
        mean(a) == mean(b),
{
    lemma_sum_bag(a, b);
    lemma_same_items(a, b);
    lemma_still(a, b, |x: Value| x is Int || x is Real);
    assert(are_numbers(b));
    if forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is Int {
        lemma_still(a, b, |x: Value| x is Int);
    }
    if forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]) is Int {
        lemma_still(b, a, |x: Value| x is Int);
    }
}

/// `avg` is Splunk's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_averaged(e: Env, a: means::Aggregate, items: Seq<Value>, v: Value)
    requires
        a.agg is Avg,
        a.order is None,
        a.empty == Some(Value::Missing),
        is_of(e, a, items, v),
        are_unclocked(present(items)),
    ensures
        are_bare(present(items)) ==> ({
            let numbers = numbers_in(present(items), false);
            if numbers.len() == 0 {
                v is Missing
            } else {
                same_number(v, mean(numbers))
            }
        }),
        v is Missing || v is Real,
{
    let held = present(items);
    let read = lemma_read(e, a, items, v);
    lemma_still(held, read, |x: Value| !clocked(one(x)));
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
    lemma_same_total(sums, numbers);
}

// ---- The least and the greatest
/// The least of some values is one of them, and none is before it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_extreme(items: Seq<Value>, greatest: bool)
    requires
        items.len() > 0,
        are_numbers(items) || are_times(items),
    ensures
        items.contains(extreme(items, greatest)),
        forall|j: int|
            0 <= j < items.len() ==> if greatest {
                !(keys(key(extreme(items, greatest)), key(#[trigger] items[j])) is Before)
            } else {
                !(keys(key(extreme(items, greatest)), key(#[trigger] items[j])) is After)
            },
    decreases items.len(),
{
    let (front, x) = (items.drop_last(), items.last());
    assert(items[items.len() - 1] == x);
    if items.len() > 1 {
        assert forall|i: int| 0 <= i < front.len() implies front[i] == #[trigger] items[i] by {}
        assert(are_numbers(items) ==> are_numbers(front));
        assert(are_times(items) ==> are_times(front));
        lemma_extreme(front, greatest);
        let best = extreme(front, greatest);
        let i = choose|i: int| 0 <= i < front.len() && front[i] == best;
        assert(items[i] == best);
        let r = extreme(items, greatest);
        assert forall|j: int| 0 <= j < items.len() implies if greatest {
            !(keys(key(r), key(#[trigger] items[j])) is Before)
        } else {
            !(keys(key(r), key(#[trigger] items[j])) is After)
        } by {
            if j < front.len() {
                assert(front[j] == items[j]);
                assert(is_time(items[j]) || items[j] is Int || items[j] is Real);
            }
        }
    }
}

/// How two values of a list stand is how the numbers that they are do, or those are the same.
proof fn lemma_amounts_stand(a: Value, b: Value)
    requires
        is_time(a) && is_time(b) || (a is Int || a is Real) && (b is Int || b is Real),
        !(keys(key(a), key(b)) is After),
    ensures
        amount(a) is Some && amount(b) is Some,
        !(number_order(amount(a)->0, amount(b)->0) is After),
        !(number_order(amount(b)->0, amount(a)->0) is Before),
        like(a, amount(a)->0) || a == amount(a)->0,
{
    if a is Time {
        lemma_seconds_grow(a, b);
        lemma_like_seconds(a);
    }
}

/// A time is like its seconds.
proof fn lemma_like_seconds(a: Value)
    requires
        is_time(a),
    ensures
        like(a, plain(a)),
        amount(a) == Some(plain(a)),
{
    super::compared::lemma_has_seconds(a);
    assert(one(plain(a)) == plain(a));
}

/// `min` and `max` of numbers or of times are Splunk's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_outermost(
    e: Env,
    a: means::Aggregate,
    items: Seq<Value>,
    greatest: bool,
    v: Value,
)
    requires
        if greatest {
            a.agg is Max
        } else {
            a.agg is Min
        },
        a.order is None,
        a.empty == Some(Value::Missing),
        is_of(e, a, items, v),
        are_numbers(present(items)) || are_times(present(items)),
    ensures
        outer(present(items), false, greatest, v),
        v is Missing || present(items).contains(v),
        present(items).len() > 0 ==> present(items).contains(v),
{
    hide(amount);
    let held = present(items);
    let read = lemma_read(e, a, items, v);
    lemma_same_items(read, held);
    if are_numbers(held) {
        lemma_still(held, read, |x: Value| x is Int || x is Real);
        assert(are_numbers(read));
    } else {
        lemma_still(held, read, |x: Value| is_time(x));
        assert(are_times(read));
    }
    let numbers = numbers_in(held, false);
    let has = |x: Value| amount(x) is Some;
    let of = |x: Value| amount(x)->0;
    assert forall|i: int| 0 <= i < held.len() implies has(#[trigger] held[i]) by {
        assert(!(keys(key(held[i]), key(held[i])) is After));
        lemma_amounts_stand(held[i], held[i]);
    }
    super::cells::lemma_same_filter(held, has, |x: Value| amount(x) is Some);
    super::counted_flow::lemma_all_kept(held, has);
    assert(numbers =~= held.map_values(of));
    if held.len() == 0 {
        assert(texts_in(held) =~= Seq::empty()) by {
            reveal(Seq::filter);
        }
    } else {
        lemma_extreme(read, greatest);
        assert(v == extreme(read, greatest));
        assert(held.contains(v));
        let i = choose|i: int| 0 <= i < held.len() && held[i] == v;
        assert(numbers[i] == of(held[i]));
        assert(is_outer(numbers, i, greatest)) by {
            assert forall|j: int| 0 <= j < numbers.len() implies if greatest {
                !(number_order(numbers[i], #[trigger] numbers[j]) is Before)
            } else {
                !(number_order(numbers[i], #[trigger] numbers[j]) is After)
            } by {
                assert(numbers[j] == of(held[j]));
                assert(read.contains(held[j]));
                let k = choose|k: int| 0 <= k < read.len() && read[k] == held[j];
                assert(is_time(held[j]) || held[j] is Int || held[j] is Real);
                assert(is_time(held[i]) || held[i] is Int || held[i] is Real);
                if greatest {
                    assert(!(keys(key(v), key(read[k])) is Before));
                    lemma_turned(v, held[j]);
                    lemma_amounts_stand(held[j], v);
                } else {
                    assert(!(keys(key(v), key(read[k])) is After));
                    lemma_amounts_stand(v, held[j]);
                }
            }
        }
        lemma_amounts_stand(v, v);
        assert(like(v, numbers[i]) || v == numbers[i]);
    }
}

/// The least of some values is that of them in another order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_outer_bag(a: Seq<Value>, b: Seq<Value>, greatest: bool, v: Value)
    requires
        a.to_multiset() == b.to_multiset(),
        texts_in(a).len() == texts_in(b).len(),
        forall|t: Text| #[trigger] texts_in(a).contains(t) <==> texts_in(b).contains(t),
        outer(a, false, greatest, v),
    ensures
        outer(b, false, greatest, v),
{
    hide(numbers_in);
    hide(texts_in);
    hide(is_outer);
    hide(outer_text);
    hide(like);
    hide(same_number);
    lemma_numbers_bag(a, b);
    let (m, n) = (numbers_in(a, false), numbers_in(b, false));
    lemma_same_items(m, n);
    if m.len() == 0 {
        lemma_outer_text_bag(texts_in(a), texts_in(b), greatest, v);
    } else {
        let i = choose|i: int|
            0 <= i < m.len() && #[trigger] is_outer(m, i, greatest) && (same_number(v, m[i])
                || like(v, m[i]));
        assert(m.contains(m[i]));
        let k = choose|k: int| 0 <= k < n.len() && n[k] == m[i];
        lemma_outer_place(m, n, i, k, greatest);
        assert(is_outer(n, k, greatest));
    }
}

/// The least of some numbers has none before it in another order of them.
proof fn lemma_outer_place(m: Seq<Value>, n: Seq<Value>, i: int, k: int, greatest: bool)
    requires
        forall|x: Value| #[trigger] m.contains(x) <==> n.contains(x),
        0 <= i < m.len(),
        0 <= k < n.len(),
        m[i] == n[k],
        is_outer(m, i, greatest),
    ensures
        is_outer(n, k, greatest),
{
    hide(number_order);
    assert forall|j: int| 0 <= j < n.len() implies if greatest {
        !(number_order(n[k], #[trigger] n[j]) is Before)
    } else {
        !(number_order(n[k], #[trigger] n[j]) is After)
    } by {
        assert(n.contains(n[j]));
        assert(m.contains(n[j]));
        let l = choose|l: int| 0 <= l < m.len() && m[l] == n[j];
        assert(m[l] == n[j]);
    }
}

/// So is the least of some texts.
proof fn lemma_outer_text_bag(a: Seq<Text>, b: Seq<Text>, greatest: bool, v: Value)
    requires
        a.len() == b.len(),
        forall|t: Text| #[trigger] a.contains(t) <==> b.contains(t),
        outer_text(a, greatest, v),
    ensures
        outer_text(b, greatest, v),
{
    hide(like);
    if a.len() > 0 {
        let i = choose|i: int|
            0 <= i < a.len() && like(v, Value::Str(#[trigger] a[i])) && forall|j: int|
                0 <= j < a.len() ==> !(texts(a[i], #[trigger] a[j]) is After && !greatest) && !(
                texts(a[i], a[j]) is Before && greatest);
        assert(a.contains(a[i]));
        let k = choose|k: int| 0 <= k < b.len() && b[k] == a[i];
        assert forall|j: int| 0 <= j < b.len() implies !(texts(b[k], #[trigger] b[j]) is After
            && !greatest) && !(texts(b[k], b[j]) is Before && greatest) by {
            assert(b.contains(b[j]));
            assert(a.contains(b[j]));
            let l = choose|l: int| 0 <= l < a.len() && a[l] == b[j];
            assert(a[l] == b[j]);
        }
    }
}

/// Two numbers, or two times, stand the other way round.
proof fn lemma_turned(a: Value, b: Value)
    requires
        is_time(a) && is_time(b) || (a is Int || a is Real) && (b is Int || b is Real),
        !(keys(key(a), key(b)) is Before),
    ensures
        !(keys(key(b), key(a)) is After),
{
}

} // verus!
