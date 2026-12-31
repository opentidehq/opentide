//! The commands of [`stages::statistics`](super::super::statistics) at measured cases,
//! each named by its search, saying what is allowed there and that a wrong answer is not.
//!
//! The answers are Splunk Enterprise 10.6.1's (#5244, T5b of the SPL plan, three rounds
//! on the GitHub runner), or the measured cases of `tests/cases/spl.json`. A lemma takes
//! of the rows only what its command reads, and of a value only the number or the text it
//! is: how a text is read as a number is the module's (`read_number`), and is taken as
//! given.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::super::table::{Clock, Column, Kind};
#[cfg(verus_keep_ghost)]
use super::super::super::terms::{nanos, text_of};
#[cfg(verus_keep_ghost)]
use super::super::super::values::typing::{checked, refused};
#[cfg(verus_keep_ghost)]
use super::super::super::values::{truth, value};
#[cfg(verus_keep_ghost)]
use super::super::super::{Layout, can_hold, column_of, place_of};
#[cfg(verus_keep_ghost)]
use super::super::rows::{at, row_key, shown};
#[cfg(verus_keep_ghost)]
use super::super::statistics::*;
#[cfg(verus_keep_ghost)]
use super::super::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{mean, percentile_at, sum};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{fraction, ten_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, digit, digits_value, last_digits, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, listed, one, texts, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Method;
use vstd::prelude::*;

verus! {

// ---- The frame of these checks
/// One value, which is no list.
pub open spec fn single(v: Value) -> bool {
    !(v is Missing) && !(v is List)
}

/// An aggregate of a function and what it reads.
pub(in crate::spl) open spec fn of_function(function: Function, of: Of) -> Asked {
    Asked { name: "x"@, function, of, text: "n"@ }
}

/// What an aggregate reads of three rows that each have one value.
proof fn lemma_held3(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    c: Record,
    x: Value,
    y: Value,
    z: Value,
)
    requires
        read_of(s, cols, a, of) == x,
        read_of(s, cols, b, of) == y,
        read_of(s, cols, c, of) == z,
        single(x),
        single(y),
        single(z),
    ensures
        held_in(s, cols, seq![a, b, c], of) == seq![x, y, z],
{
    hide(read_of);
    reveal_with_fuel(held_in, 4);
    let rows = seq![a, b, c];
    assert(rows.drop_last() =~= seq![a, b]);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Record>::empty());
    assert(values_of(x) =~= seq![x]);
    assert(values_of(y) =~= seq![y]);
    assert(values_of(z) =~= seq![z]);
    assert(held_in(s, cols, seq![a], of) =~= seq![x]);
    assert(held_in(s, cols, seq![a, b], of) =~= seq![x, y]);
    assert(held_in(s, cols, rows, of) =~= seq![x, y, z]);
}

/// Of three values, a filter that keeps the first two.
proof fn lemma_first_two(x: Value, y: Value, z: Value, keep: spec_fn(Value) -> bool)
    requires
        keep(x),
        keep(y),
        !keep(z),
    ensures
        seq![x, y, z].filter(keep) == seq![x, y],
{
    reveal_with_fuel(Seq::filter, 4);
    assert(seq![x, y, z].drop_last() =~= seq![x, y]);
    assert(seq![x, y].drop_last() =~= seq![x]);
    assert(seq![x].drop_last() =~= Seq::<Value>::empty());
    assert(seq![x].filter(keep) =~= seq![x]);
    assert(seq![x, y].filter(keep) =~= seq![x, y]);
}

/// The numbers among 3, 10 and a text that is none.
proof fn lemma_numbers3(x: Value, y: Value, z: Value)
    requires
        amount(x) == Some(Value::Int(3)),
        amount(y) == Some(Value::Int(10)),
        amount(z) is None,
    ensures
        numbers_in(seq![x, y, z], false) == seq![Value::Int(3), Value::Int(10)],
        numbers_in(seq![x, y, z], true) == Seq::<Value>::empty(),
{
    hide(amount);
    let keep = |x: Value| amount(x) is Some;
    lemma_first_two(x, y, z, keep);
    assert(numbers_in(seq![x, y, z], false) =~= seq![Value::Int(3), Value::Int(10)]);
    assert(amount(seq![x, y, z][2]) is None);
}

proof fn lemma_sizes(a: int, b: int)
    ensures
        a < b ==> number_order(Value::Int(a), Value::Int(b)) is Before,
        a == b ==> number_order(Value::Int(a), Value::Int(b)) is Tied,
        a > b ==> number_order(Value::Int(a), Value::Int(b)) is After,
        key(Value::Int(a)) == key(Value::Int(b)) ==> a == b,
{
    lemma_two_to(1074);
    let t = two_to(1074) as int;
    assert(a < b ==> a * t < b * t) by (nonlinear_arith)
        requires
            t > 0,
    ;
    assert(a > b ==> a * t > b * t) by (nonlinear_arith)
        requires
            t > 0,
    ;
}

proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    reveal(two_to);
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// A sum of whole numbers with one more.
proof fn lemma_sum_more(items: Seq<Value>, n: int, k: int)
    requires
        items.len() > 0,
        items.last() == Value::Int(k),
        sum(items.drop_last()) == (n, 1int),
    ensures
        sum(items) == (n + k, 1int),
{
    assert(fraction(items.last()) == (k, 1int));
    assert(n * 1 + k * 1 == n + k);
}

// ---- Aggregates
/// `stats sum(n) as x` over n of 3, 10 and bob: 13 ("`sum(u)` over 10, 9, …, bob → the
/// numbers' sum"), not 14 and not nothing. With `allnum=t` it is nothing.
pub(in crate::spl) proof fn check_sum(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        amount(read_of(s, cols, a, of)) == Some(Value::Int(3)),
        amount(read_of(s, cols, b, of)) == Some(Value::Int(10)),
        amount(read_of(s, cols, c, of)) is None,
        single(read_of(s, cols, a, of)),
        single(read_of(s, cols, b, of)),
        single(read_of(s, cols, c, of)),
    ensures
        gives(s, cols, seq![a, b, c], false, of_function(Function::Sum, of), Value::Int(13)),
        !gives(s, cols, seq![a, b, c], false, of_function(Function::Sum, of), Value::Int(14)),
        !gives(s, cols, seq![a, b, c], false, of_function(Function::Sum, of), Value::Missing),
        gives(s, cols, seq![a, b, c], true, of_function(Function::Sum, of), Value::Missing),
        !gives(s, cols, seq![a, b, c], true, of_function(Function::Sum, of), Value::Int(13)),
{
    hide(amount);
    hide(read_of);
    let (x, y, z) = (read_of(s, cols, a, of), read_of(s, cols, b, of), read_of(s, cols, c, of));
    lemma_held3(s, cols, of, a, b, c, x, y, z);
    lemma_numbers3(x, y, z);
    let two = seq![Value::Int(3), Value::Int(10)];
    assert(two.drop_last() =~= seq![Value::Int(3)]);
    assert(seq![Value::Int(3)].drop_last() =~= Seq::<Value>::empty());
    lemma_sum_more(seq![Value::Int(3)], 0, 3);
    lemma_sum_more(two, 3, 10);
}

/// `avg(n)` over the same: the mean of 3 and 10 alone, and never nothing.
pub(in crate::spl) proof fn check_avg(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    c: Record,
    v: Value,
)
    requires
        amount(read_of(s, cols, a, of)) == Some(Value::Int(3)),
        amount(read_of(s, cols, b, of)) == Some(Value::Int(10)),
        amount(read_of(s, cols, c, of)) is None,
        single(read_of(s, cols, a, of)),
        single(read_of(s, cols, b, of)),
        single(read_of(s, cols, c, of)),
    ensures
        gives(s, cols, seq![a, b, c], false, of_function(Function::Mean, of), v) <==> same_number(
            v,
            mean(seq![Value::Int(3), Value::Int(10)]),
        ),
{
    hide(amount);
    hide(read_of);
    hide(mean);
    let (x, y, z) = (read_of(s, cols, a, of), read_of(s, cols, b, of), read_of(s, cols, c, of));
    lemma_held3(s, cols, of, a, b, c, x, y, z);
    lemma_numbers3(x, y, z);
}

/// `min(n)`, `max(n)` and `range(n)` over the same: 3, 10 and 7, "of the numbers where
/// there is one"; `max` is not the text.
pub(in crate::spl) proof fn check_min_max_range(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        amount(read_of(s, cols, a, of)) == Some(Value::Int(3)),
        amount(read_of(s, cols, b, of)) == Some(Value::Int(10)),
        amount(read_of(s, cols, c, of)) is None,
        single(read_of(s, cols, a, of)),
        single(read_of(s, cols, b, of)),
        single(read_of(s, cols, c, of)),
    ensures
        gives(s, cols, seq![a, b, c], false, of_function(Function::Least, of), Value::Int(3)),
        gives(s, cols, seq![a, b, c], false, of_function(Function::Greatest, of), Value::Int(10)),
        gives(s, cols, seq![a, b, c], false, of_function(Function::Range, of), Value::Int(7)),
        !gives(s, cols, seq![a, b, c], false, of_function(Function::Range, of), Value::Int(8)),
        !gives(s, cols, seq![a, b, c], false, of_function(Function::Greatest, of), Value::Missing),
{
    hide(amount);
    hide(read_of);
    hide(text_of);
    hide(number_order);
    let (x, y, z) = (read_of(s, cols, a, of), read_of(s, cols, b, of), read_of(s, cols, c, of));
    lemma_held3(s, cols, of, a, b, c, x, y, z);
    lemma_numbers3(x, y, z);
    let two = seq![Value::Int(3), Value::Int(10)];
    lemma_sizes(3, 10);
    lemma_sizes(10, 3);
    lemma_sizes(3, 3);
    lemma_sizes(10, 10);
    assert(is_outer(two, 0, false));
    assert(is_outer(two, 1, true));
    assert(!is_outer(two, 0, true)) by {
        assert(number_order(two[0], two[1]) is Before);
    }
    assert(!is_outer(two, 1, false)) by {
        assert(number_order(two[1], two[0]) is After);
    }
    assert(spread_over(two, Value::Int(7)));
    assert(!spread_over(two, Value::Int(8)));
    assert(text_of(Value::Missing) is None) by {
        reveal(text_of);
    }
}

/// `max(u)` over bob and admin, without a number: bob, not admin.
pub proof fn check_max_of_texts(items: Seq<Text>, bob: Text, admin: Text)
    requires
        items == seq![bob, admin],
        texts(admin, bob) is Before,
        texts(bob, admin) is After,
        texts(bob, bob) is Tied,
        bob != admin,
    ensures
        outer_text(items, true, Value::Str(bob)),
        !outer_text(items, true, Value::Str(admin)),
{
    hide(texts);
    hide(text_of);
    lemma_text_of_text(bob);
    lemma_text_of_text(admin);
    assert(items[0] == bob && items[1] == admin);
    assert(like(Value::Str(bob), Value::Str(items[0])));
    assert(!like(Value::Str(admin), Value::Str(items[0])));
}

proof fn lemma_text_of_text(t: Text)
    ensures
        text_of(Value::Str(t)) == Some(t),
{
}

/// `count` counts the rows, and `count(n)` the values: of three rows of one value each 3,
/// of none 0, which is a value; never nothing.
pub(in crate::spl) proof fn check_count(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        single(read_of(s, cols, a, of)),
        single(read_of(s, cols, b, of)),
        single(read_of(s, cols, c, of)),
        !(of is Rows),
    ensures
        counts_rows(s, cols, seq![a, b, c], of, Value::Int(3)),
        !counts_rows(s, cols, seq![a, b, c], of, Value::Int(2)),
        counts_rows(s, cols, Seq::empty(), of, Value::Int(0)),
        !counts_rows(s, cols, Seq::empty(), of, Value::Missing),
        counts_rows(s, cols, seq![a, b], Of::Rows, Value::Int(2)),
{
    hide(read_of);
    reveal_with_fuel(held_in, 2);
    assert(held_in(s, cols, Seq::empty(), of).len() == 0);
    assert(is_number(Value::Int(0), (0int, 1int)));
    assert(counts_rows(s, cols, Seq::empty(), of, Value::Int(0)));
    lemma_held3(
        s,
        cols,
        of,
        a,
        b,
        c,
        read_of(s, cols, a, of),
        read_of(s, cols, b, of),
        read_of(s, cols, c, of),
    );
}

/// `count(l)` of a list of two values, `""` among them, is 2; of an empty list and of a
/// row without the field, 0 (Splunk: "count(u) counts `""`, and both values of a list").
pub proof fn check_values_of(x: Value)
    requires
        single(x),
    ensures
        values_of(Value::List(seq![x, Value::Str("web1"@)])).len() == 2,
        values_of(Value::Str(Seq::empty())).len() == 1,
        values_of(Value::List(Seq::empty())).len() == 0,
        values_of(Value::Missing).len() == 0,
{
}

/// `count(eval(id>3))`: a row for which the condition is not true gives nothing, one for
/// which it is gives 1.
pub(in crate::spl) proof fn check_condition(
    s: Searched,
    cols: Layout,
    e: plain::Expr,
    yes: Record,
    no: Record,
)
    requires
        checked(e).0 is Bool,
        truth(super::super::on_row(s, cols, yes), e),
        !truth(super::super::on_row(s, cols, no), e),
    ensures
        read_of(s, cols, yes, Of::Says(e)) == Value::Int(1),
        !has_value(s, cols, no, Of::Says(e)),
{
    hide(truth);
    hide(value);
    hide(checked);
}

/// `values(id)` of 2, 10, 2: 10 and 2, in the order of texts and each once; not 2, 10, and
/// not 2, 10, 2, which `list` gives.
pub proof fn check_values_and_list(two: Text, ten: Text)
    requires
        texts(ten, two) is Before,
        texts(two, ten) is After,
        texts(two, two) is Tied,
        two != ten,
    ensures
        ({
            let items = seq![Value::Str(two), Value::Str(ten), Value::Str(two)];
            let set = Value::List(seq![Value::Str(ten), Value::Str(two)]);
            let turned_set = Value::List(seq![Value::Str(two), Value::Str(ten)]);
            &&& is_set(items, set)
            &&& !is_set(items, turned_set)
            &&& !is_set(items, Value::List(items))
            &&& !is_set(items, Value::Missing)
            &&& is_list(items, Value::List(items))
            &&& !is_list(items, set)
        }),
{
    hide(texts);
    hide(text_of);
    let (x, y) = (Value::Str(two), Value::Str(ten));
    let items = seq![x, y, x];
    lemma_text_of_text(two);
    lemma_text_of_text(ten);
    let keep = |x: Value| text_of(x) is Some;
    assert(items.filter(keep) =~= items) by {
        reveal_with_fuel(Seq::filter, 4);
        assert(items.drop_last() =~= seq![x, y]);
        assert(seq![x, y].drop_last() =~= seq![x]);
        assert(seq![x].drop_last() =~= Seq::<Value>::empty());
    }
    assert(texts_in(items) =~= seq![two, ten, two]);
    let found = texts_in(items);
    let set = Value::List(seq![y, x]);
    let given = super::super::rows::texts_held(set);
    assert(given =~= seq![Some(ten), Some(two)]);
    assert(found[0] == two && found[1] == ten);
    assert forall|k: int| 0 <= k < found.len() implies given.contains(
        Some(#[trigger] found[k]),
    ) by {
        if k == 1 {
            assert(given[0] == Some(found[k]));
        } else {
            assert(given[1] == Some(found[k]));
        }
    }
    let wrong = super::super::rows::texts_held(Value::List(seq![x, y]));
    assert(wrong =~= seq![Some(two), Some(ten)]);
    assert(texts(wrong[0]->0, wrong[1]->0) is After);
    let all = super::super::rows::texts_held(Value::List(items));
    assert(all =~= seq![Some(two), Some(ten), Some(two)]);
    assert(texts(all[0]->0, all[1]->0) is After);
    assert(listed(one(Value::List(items))) =~= items);
    assert(listed(one(set)).len() == 2);
}

/// `first(l)` and `last(l)` of rows with x, y, z and with p, q: z and q, "of a list, its
/// last value"; `first` is not x.
pub(in crate::spl) proof fn check_first_last(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    x: Text,
    z: Text,
    q: Text,
)
    requires
        read_of(s, cols, a, of) == Value::List(seq![Value::Str(x), Value::Str(z)]),
        read_of(s, cols, b, of) == Value::List(seq![Value::Str(x), Value::Str(q)]),
        x != z,
        q != z,
    ensures
        at_end(s, cols, seq![a, b], of, false, Value::Str(z)),
        !at_end(s, cols, seq![a, b], of, false, Value::Str(x)),
        !at_end(s, cols, seq![a, b], of, false, Value::Str(q)),
        at_end(s, cols, seq![a, b], of, true, Value::Str(q)),
        !at_end(s, cols, seq![a, b], of, true, Value::Str(z)),
{
    hide(read_of);
    hide(text_of);
    lemma_text_of_text(x);
    lemma_text_of_text(z);
    lemma_text_of_text(q);
    let rows = seq![a, b];
    let (x_l, q_l) = (seq![Value::Str(x), Value::Str(z)], seq![Value::Str(x), Value::Str(q)]);
    assert(values_of(Value::List(x_l)) =~= x_l);
    assert(values_of(Value::List(q_l)) =~= q_l);
    assert(x_l.last() == Value::Str(z) && q_l.last() == Value::Str(q));
    assert(rows[0] == a && rows[1] == b);
    assert(has_value(s, cols, rows[0], of) && has_value(s, cols, rows[1], of));
    assert(end_row(s, cols, rows, of, false, 0));
    assert(!end_row(s, cols, rows, of, false, 1));
    assert(end_row(s, cols, rows, of, true, 1));
    assert(!end_row(s, cols, rows, of, true, 0));
}

/// `earliest(m)` of x, y newest first, y being the older: y, "by `_time`"; not x, the
/// first in the running order. `latest(m)` is x.
pub(in crate::spl) proof fn check_earliest(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    x: Text,
    y: Text,
)
    requires
        read_of(s, cols, a, of) == Value::Str(x),
        read_of(s, cols, b, of) == Value::Str(y),
        row_time(s, cols, a) == Some(2int),
        row_time(s, cols, b) == Some(1int),
        x != y,
    ensures
        at_time(s, cols, seq![a, b], of, false, false, Value::Str(y)),
        !at_time(s, cols, seq![a, b], of, false, false, Value::Str(x)),
        at_time(s, cols, seq![a, b], of, true, false, Value::Str(x)),
        !at_time(s, cols, seq![a, b], of, true, false, Value::Str(y)),
{
    hide(read_of);
    hide(row_time);
    hide(text_of);
    lemma_text_of_text(x);
    lemma_text_of_text(y);
    let rows = seq![a, b];
    assert(values_of(Value::Str(x)) =~= seq![Value::Str(x)]);
    assert(values_of(Value::Str(y)) =~= seq![Value::Str(y)]);
    assert(rows[0] == a && rows[1] == b);
    assert(has_value(s, cols, rows[0], of) && has_value(s, cols, rows[1], of));
    assert(timed_row(s, cols, rows, of, false, 1));
    assert(!timed_row(s, cols, rows, of, false, 0));
    assert(timed_row(s, cols, rows, of, true, 0));
    assert(!timed_row(s, cols, rows, of, true, 1));
    assert(!untimed(s, cols, rows, of));
}

/// Two numbers have one order.
proof fn lemma_sorted_two(a: int, b: int, sorted: Seq<Value>)
    requires
        a < b,
        in_size(seq![Value::Int(b), Value::Int(a)], sorted),
    ensures
        sorted == seq![Value::Int(a), Value::Int(b)],
{
    hide(number_order);
    let items = seq![Value::Int(b), Value::Int(a)];
    lemma_sizes(b, a);
    items.to_multiset_ensures();
    sorted.to_multiset_ensures();
    assert(sorted.len() == 2);
    assert(items[0] == Value::Int(b) && items[1] == Value::Int(a));
    assert(items.contains(Value::Int(a)) && items.contains(Value::Int(b)));
    assert(sorted.contains(sorted[0]) && sorted.contains(sorted[1]));
    assert(sorted.to_multiset().count(sorted[0]) > 0);
    assert(items.contains(sorted[0]));
    assert(sorted.to_multiset().count(sorted[1]) > 0);
    assert(items.contains(sorted[1]));
    assert(items.to_multiset().count(Value::Int(a)) > 0);
    assert(items.to_multiset().count(Value::Int(b)) > 0);
    assert(sorted.contains(Value::Int(a)) && sorted.contains(Value::Int(b)));
    assert(sorted =~= seq![Value::Int(a), Value::Int(b)]);
}

proof fn lemma_two_sorted(a: int, b: int)
    requires
        a < b,
    ensures
        in_size(seq![Value::Int(b), Value::Int(a)], seq![Value::Int(a), Value::Int(b)]),
{
    hide(number_order);
    lemma_sizes(a, b);
    let (x, y) = (Value::Int(a), Value::Int(b));
    assert(seq![y, x].to_multiset() =~= seq![x, y].to_multiset()) by {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;

        assert(seq![y, x] =~= Seq::empty().push(y).push(x));
        assert(seq![x, y] =~= Seq::empty().push(x).push(y));
    }
}

/// `exactperc50(id)` of 2 and 1: "the value at the place floor(n·p), from 0, of the
/// sorted ones", 2, not 1. `perc50` is what lies between them.
pub(in crate::spl) proof fn check_percentiles(
    s: Searched,
    cols: Layout,
    of: Of,
    a: Record,
    b: Record,
    c: Record,
    p: Value,
    v: Value,
)
    requires
        numbers_in(held_in(s, cols, seq![a, b, c], of), false) == seq![
            Value::Int(2),
            Value::Int(1),
        ],
        fraction(p) == (50int, 1int),
    ensures
        gives(s, cols, seq![a, b, c], false, of_function(Function::Exact(p), of), Value::Int(2)),
        !gives(s, cols, seq![a, b, c], false, of_function(Function::Exact(p), of), Value::Int(1)),
        gives(s, cols, seq![a, b, c], false, of_function(Function::Percentile(p), of), v)
            <==> same_number(
            v,
            percentile_at(seq![Value::Int(1), Value::Int(2)], (50, 1), Method::Linear),
        ),
{
    hide(held_in);
    hide(percentile_at);
    hide(fraction);
    lemma_two_sorted(1, 2);
    lemma_sizes(1, 2);
    let numbers = seq![Value::Int(2), Value::Int(1)];
    let sorted = seq![Value::Int(1), Value::Int(2)];
    assert forall|other: Seq<Value>| #[trigger] in_size(numbers, other) implies other == sorted by {
        lemma_sorted_two(1, 2, other);
    }
    assert(in_size(numbers, sorted));
    assert(50int * 2 / (100int * 1) == 1);
}

/// `median` of whole numbers is the middle, a half upwards, and not the half; with a
/// number that is not whole among them it is the middle itself (Splunk: of 1, 2 it is 2;
/// of 1, 4, 5, `100.0` it is 4.5).
pub proof fn check_median(x: Value, y: Value, sorted: Seq<Value>, half: Value, up: int)
    requires
        half == percentile_at(sorted, (50, 1), Method::Linear),
        half is Real,
        up == opentide_semantics::number::rounded(
            fraction(half).0,
            fraction(half).1,
            opentide_semantics::words::Half::Up,
        ),
        key(half) != key(Value::Int(up)),
        amount(x) is Some,
        amount(y) is Some,
        counts_whole(x) == Some(true),
    ensures
        counts_whole(y) == Some(true) ==> middle(seq![x, y], false, sorted, Value::Int(up))
            && !middle(seq![x, y], false, sorted, half),
        counts_whole(y) == Some(false) ==> middle(seq![x, y], false, sorted, half) && !middle(
            seq![x, y],
            false,
            sorted,
            Value::Int(up),
        ),
{
    hide(amount);
    hide(counts_whole);
    hide(percentile_at);
    hide(key);
    let items = seq![x, y];
    let keep = |x: Value| amount(x) is Some;
    assert(items.filter(keep) =~= items) by {
        reveal_with_fuel(Seq::filter, 3);
        assert(items.drop_last() =~= seq![x]);
        assert(seq![x].drop_last() =~= Seq::<Value>::empty());
    }
    assert(items[1] == y);
}

/// `stats avg(n) as b, mean(n) as c`: "The same function of the same text written twice …
/// has only the last column": c alone. With `perc50(n)` and `median(n)` both stay.
pub(in crate::spl) proof fn check_said_again(b: Asked, c: Asked)
    requires
        b.text == c.text,
    ensures
        b.function == c.function ==> lasting(seq![b, c]) == seq![c],
        b.function != c.function ==> lasting(seq![b, c]) == seq![b, c],
{
    let asks = seq![b, c];
    let all = Seq::new(asks.len(), |i: int| (i, asks[i]));
    let keep = |p: (int, Asked)| !said_again(asks, p.0);
    assert(asks[1] == c && asks[0] == b);
    assert(!said_again(asks, 1));
    assert(said_again(asks, 0) <==> b.function == c.function);
    assert(all =~= seq![(0int, b), (1int, c)]);
    reveal_with_fuel(Seq::filter, 3);
    assert(all.drop_last() =~= seq![(0int, b)]);
    assert(all.drop_last().drop_last() =~= Seq::<(int, Asked)>::empty());
    if b.function == c.function {
        assert(all.filter(keep) =~= seq![(1int, c)]);
        assert(lasting(asks) =~= seq![c]);
    } else {
        assert(all.filter(keep) =~= all);
        assert(lasting(asks) =~= seq![b, c]);
    }
}

/// Which of these each function is.
pub(in crate::spl) proof fn check_functions(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    v: Value,
)
    ensures
        gives(s, cols, rows, false, of_function(Function::Count, of), v) == counts_rows(
            s,
            cols,
            rows,
            of,
            v,
        ),
        gives(s, cols, rows, false, of_function(Function::First, of), v) == at_end(
            s,
            cols,
            rows,
            of,
            false,
            v,
        ),
        gives(s, cols, rows, false, of_function(Function::Latest, of), v) == at_time(
            s,
            cols,
            rows,
            of,
            true,
            false,
            v,
        ),
{
    hide(counts_rows);
    hide(at_end);
    hide(at_time);
    hide(held_in);
    hide(numbers_in);
}

// ---- stats and chart
/// The table of one count: a column `c` of numbers and no other.
pub open spec fn counted_cols(before: Layout) -> Layout {
    Layout {
        known: Map::empty().insert("c"@, Column { kind: Kind::Num, list: false, evaluated: false }),
        closed: true,
        clock: Clock::Gone,
        arrival: false,
        elements: before.elements,
    }
}

/// `stats count as c` without rows: a row with 0, and not no row ("without rows, `stats
/// count` → 0").
pub(in crate::spl) proof fn check_stats_count_of_none(
    s: Searched,
    cols: Layout,
    cells: spec_fn(Record) -> Seq<Value>,
    how: How,
    row: Record,
)
    requires
        !cols.elements.contains_key("c"@),
        shown(row) == seq![(column_of("c"@), Value::Int(0))],
        at(row, column_of("c"@)) == Value::Int(0),
        at(Seq::empty(), column_of("c"@)) is Missing,
    ensures
        ({
            let asks = seq![
                Asked { name: "c"@, function: Function::Count, of: Of::Rows, text: Seq::empty() },
            ];
            let after = counted_cols(cols);
            &&& grouped(
                s,
                cols,
                Seq::empty(),
                cells,
                Seq::empty(),
                asks,
                how,
                Flow { rows: seq![row], cols: after },
            )
            &&& !grouped(
                s,
                cols,
                Seq::empty(),
                cells,
                Seq::empty(),
                asks,
                how,
                Flow { rows: Seq::empty(), cols: after },
            )
        }),
{
    reveal_strlit("c");
    reveal_strlit("_time");
    let c = "c"@;
    assert(c.len() == 1 && "_time"@.len() == 5);
    let asks = seq![Asked { name: c, function: Function::Count, of: Of::Rows, text: Seq::empty() }];
    let after = counted_cols(cols);
    let names = Seq::<Text>::empty() + names_of(asks);
    assert(names =~= seq![c]);
    assert(names[0] == c);
    assert(names.to_set() =~= set![c]);
    assert(after.known.dom() =~= names.to_set().filter(
        |name: Text| !(name == "_time"@ && after.clock is Own),
    ));
    assert(place_of(after, c) == column_of(c));
    assert(!names.contains("_time"@));
    let flow = Flow { rows: seq![row], cols: after };
    assert(flow.rows[0] == row);
    assert(listed(Value::Int(0)) =~= seq![Value::Int(0)]);
    assert(can_hold(after.known[c], Value::Int(0)));
    assert(groups_layout(cols, Seq::empty(), names_of(asks), flow));
    assert(asks_honest(cols, asks, flow));
    assert(only_has(after, row, names)) by {
        assert(shown(row)[0].0 == place_of(after, names[0]));
    }
    assert(at(Seq::<(Text, Value)>::empty(), place_of(after, asks[0].name)) is Missing);
}

/// `stats count by u` with u of x, y, x: the row is twice under x and once under y; with
/// `dedup_splitvals=t` once under each; without u it is under none (`commands.toml`).
pub proof fn check_repeated_key(x: Text, y: Text)
    requires
        x != y,
    ensures
        ({
            let cells = seq![Value::List(seq![Value::Str(x), Value::Str(y), Value::Str(x)])];
            &&& times_in(cells, seq![x], false) == 2
            &&& times_in(cells, seq![y], false) == 1
            &&& times_in(cells, seq![x], true) == 1
            &&& times_in(seq![Value::Missing], seq![x], false) == 0
        }),
{
    hide(text_of);
    let (a, b) = (Value::Str(x), Value::Str(y));
    let v = Value::List(seq![a, b, a]);
    lemma_text_of_text(x);
    lemma_text_of_text(y);
    reveal_with_fuel(times_in, 2);
    reveal_with_fuel(Seq::filter, 4);
    let items = seq![a, b, a];
    assert(values_of(v) =~= items);
    assert(items.drop_last() =~= seq![a, b]);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Value>::empty());
    let of_x = |v: Value| text_of(v) == Some(x);
    let of_y = |v: Value| text_of(v) == Some(y);
    assert(seq![a].filter(of_x) =~= seq![a]);
    assert(seq![a, b].filter(of_x) =~= seq![a]);
    assert(items.filter(of_x) =~= seq![a, a]);
    assert(seq![a].filter(of_y) =~= Seq::<Value>::empty());
    assert(seq![a, b].filter(of_y) =~= seq![b]);
    assert(items.filter(of_y) =~= seq![b]);
    assert(seq![v].last() == v && seq![x].last() == x && seq![y].last() == y);
    assert(values_of(Value::Missing).filter(of_x).len() == 0);
}

/// A group has no row that lacks its key: of rows with u and without, `count by u` counts
/// the first alone ("a row without a key is dropped").
pub proof fn check_group_members(
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    a: Record,
    b: Record,
)
    requires
        times_in(cells(a), k, false) == 1,
        times_in(cells(b), k, false) == 0,
    ensures
        members(seq![a, b], cells, k, false) == seq![a],
{
    hide(times_in);
    reveal_with_fuel(members, 3);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Record>::empty());
    assert(members(seq![a], cells, k, false) =~= seq![a]);
    assert(members(seq![a, b], cells, k, false) =~= seq![a]);
}

/// `stats count by v` gives 10 before 9, by their texts, and `chart count by v` 9 before
/// 10, and the texts that begin with a letter behind (Splunk: `""`, -3, …, 9, 10, 100, B,
/// a).
pub proof fn check_chart_order(nine: Text, ten: Text, b: Text)
    requires
        amount(Value::Str(nine)) == Some(Value::Int(9)),
        amount(Value::Str(ten)) == Some(Value::Int(10)),
        amount(Value::Str(b)) is None,
        texts(ten, nine) is Before,
        b.len() > 0,
        b[0] == 'B',
    ensures
        groups_order(seq![ten], seq![nine], false) is Before,
        groups_order(seq![nine], seq![ten], true) is Before,
        groups_order(seq![ten], seq![nine], true) is After,
        groups_order(seq![ten], seq![b], true) is Before,
{
    hide(amount);
    hide(texts);
    hide(number_order);
    lemma_sizes(9, 10);
    lemma_sizes(10, 9);
    reveal_with_fuel(groups_order, 2);
    assert(seq![ten].last() == ten && seq![nine].last() == nine && seq![b].last() == b);
}

/// `| chart count` at the start of a search has no row, where `| stats count` has one.
pub(in crate::spl) proof fn check_chart_first(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    before: Flow,
    after: Flow,
    other: Flow,
)
    requires
        chart_command(s, of, counts, true, before, after),
        after.rows.len() == 1,
    ensures
        chart_command(s, of, counts, true, before, other),
{
    hide(items_said);
    hide(groups_layout);
    hide(lasting);
    hide(grouped);
}

// ---- eventstats and streamstats
/// `eventstats count as c by u`: the row without u stays as it was, "no count beside the
/// row without u"; one with a count there is not allowed.
pub(in crate::spl) proof fn check_eventstats_without_key(
    s: Searched,
    before: Flow,
    after: Flow,
    by: Seq<Text>,
    asks: Seq<Asked>,
    of: spec_fn(int) -> Seq<Record>,
    i: int,
)
    requires
        0 <= i < before.rows.len(),
        row_key(s, before.cols, by, before.rows[i]) is None,
        shown(after.rows[i]) != shown(before.rows[i]),
    ensures
        !beside(s, before, after, by, asks, false, of),
{
    hide(row_key);
    hide(shown);
    hide(row_with);
    hide(written_over);
}

/// Two rows of one key and one of another: what `eventstats … by u` reads beside the
/// first is the first two, and with `streamstats` it is the first alone.
pub proof fn check_rows_read(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        row_key(s, cols, by, a) == row_key(s, cols, by, c),
        row_key(s, cols, by, b) != row_key(s, cols, by, a),
    ensures
        of_key(s, cols, by, seq![a, b, c], a) == seq![a, c],
        up_to(s, cols, by, seq![a, b, c], 0, true, 0, true) == seq![a],
        up_to(s, cols, by, seq![a, b, c], 2, true, 0, true) == seq![a, c],
        up_to(s, cols, by, seq![a, b, c], 2, false, 0, true) == seq![a],
        // `window=2`: the row before has another key, so the last row stands alone; with
        // `global=f` it is the last two of its key.
        up_to(s, cols, by, seq![a, b, c], 2, true, 2, true) == seq![c],
        up_to(s, cols, by, seq![a, b, c], 2, true, 2, false) == seq![a, c],
        up_to(s, cols, by, seq![a, b, c], 0, false, 0, true) == Seq::<Record>::empty(),
{
    hide(row_key);
    reveal_with_fuel(Seq::filter, 4);
    let rows = seq![a, b, c];
    let same_a = |r: Record| row_key(s, cols, by, r) == row_key(s, cols, by, a);
    let same_c = |r: Record| row_key(s, cols, by, r) == row_key(s, cols, by, c);
    assert(rows.drop_last() =~= seq![a, b]);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![b, c].drop_last() =~= seq![b]);
    assert(seq![a].drop_last() =~= Seq::<Record>::empty());
    assert(seq![b].drop_last() =~= Seq::<Record>::empty());
    assert(seq![a].filter(same_a) =~= seq![a] && seq![a].filter(same_c) =~= seq![a]);
    assert(seq![a, b].filter(same_a) =~= seq![a] && seq![a, b].filter(same_c) =~= seq![a]);
    assert(rows.filter(same_a) =~= seq![a, c] && rows.filter(same_c) =~= seq![a, c]);
    assert(seq![b].filter(same_c) =~= Seq::<Record>::empty());
    assert(seq![b, c].filter(same_c) =~= seq![c]);
    assert(rows.take(1) =~= seq![a]);
    assert(rows.take(2) =~= seq![a, b]);
    assert(rows.take(3) =~= rows);
    assert(rows.take(0) =~= Seq::<Record>::empty());
    assert(rows.skip(1) =~= seq![b, c]);
    assert(rows[0] == a && rows[2] == c);
}

/// `streamstats sum(x) as y` where the row has no number to add: an old y stays, and
/// neither nothing nor another value is allowed in its place.
pub(in crate::spl) proof fn check_old_value_stays(
    s: Searched,
    cols: Layout,
    of: Seq<Record>,
    a: Asked,
    after: Layout,
    was: Record,
    row: Record,
)
    requires
        a.function is Sum,
        numbers_in(held_in(s, cols, of, a.of), false).len() == 0,
        at(row, column_of(a.name)) != at(was, column_of(a.name)),
    ensures
        !row_with(s, cols, of, false, seq![a], after, was, row),
{
    hide(held_in);
    hide(numbers_in);
    hide(super::super::rows::alike_but);
    assert(seq![a][0] == a);
}

// ---- top and rare
/// `top u`: "the greatest value first among equal counts": 2 of bob, then 1 of x, then 1
/// of admin. `rare u` turns both: admin, x, bob.
pub proof fn check_rank_order(admin: Text, x: Text, bob: Text)
    requires
        texts(admin, x) is Before,
        texts(x, admin) is After,
    ensures
        rank_order((2, seq![bob]), (1, seq![x]), false) is Before,
        rank_order((1, seq![x]), (1, seq![admin]), false) is Before,
        rank_order((1, seq![admin]), (1, seq![x]), false) is After,
        rank_order((1, seq![admin]), (1, seq![x]), true) is Before,
        rank_order((1, seq![x]), (2, seq![bob]), true) is Before,
{
    hide(texts);
    reveal_with_fuel(groups_order, 2);
    assert(seq![admin].last() == admin && seq![x].last() == x);
}

/// `top u` of 11 rows: bob 2 is 18.181818 of them and one is 9.090909; 1 of 512 is
/// 0.195313, a half upwards.
pub proof fn check_share()
    ensures
        share_of(2, 11) == (18181818int, 1000000int),
        share_of(1, 11) == (9090909int, 1000000int),
        share_of(1, 512) == (195313int, 1000000int),
        share_of(511, 512) == (99804688int, 1000000int),
{
    assert(ten_to(6) == 1000000) by (compute);
}

/// `top 1 u`: a value that is not there while the ones that are come after it is not
/// allowed: with bob 2 and x 1, x alone.
pub proof fn check_top_one(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    of: Ranked,
    bob: Text,
    x: Text,
)
    requires
        of.by.len() == 0,
        of.fields.len() == 1,
        of.most == 1,
        members(rows, cells, seq![bob], false).len() == 2,
        members(rows, cells, seq![x], false).len() == 1,
        bob != x,
    ensures
        !ranks(rows, cells, of, false, seq![seq![x]]),
{
    hide(members);
    let ks = seq![seq![x]];
    let k = seq![bob];
    assert(ks[0] == seq![x]);
    assert(seq![x][0] == x && k[0] == bob);
    assert(!ks.contains(k));
    assert(seq![x].take(0) =~= k.take(0));
    if ranks(rows, cells, of, false, ks) {
        assert(rank_order((1, ks[0].skip(0)), (2, k.skip(0)), false) is Before);
        assert(false);
    }
}

// ---- Spans and bin
/// `span=5` is a number, or five seconds of `_time`; `0` ("It must be > 0") is a box.
pub proof fn check_whole_spans()
    ensures
        span_of("5"@) == Some(Span::Number(5, 0)),
        time_span("5"@) == Some(Span::Fixed(5 * nanos())),
        span_of("0"@) is None,
{
    reveal_strlit("5");
    reveal_strlit("0");
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert("5"@.skip(1) =~= Seq::<char>::empty());
    assert("5"@.drop_last() =~= Seq::<char>::empty());
    assert("0"@.skip(1) =~= Seq::<char>::empty());
    assert("0"@.drop_last() =~= Seq::<char>::empty());
}

/// A digit, a point and a digit: `0.5` is a span, and no span of `_time`; `0.1` is no
/// double, and a box.
pub proof fn check_tenths(t: Text, c: char)
    requires
        t == seq!['0', '.', c],
        c == '5' || c == '1',
    ensures
        c == '5' ==> span_of(t) == Some(Span::Number(5, 1)),
        c == '1' ==> span_of(t) is None,
        time_span(t) is None,
{
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 3);
    reveal_with_fuel(fives, 2);
    let rest = t.skip(1);
    assert(rest =~= seq!['.', c]);
    assert(rest.skip(1) =~= seq![c]);
    assert(seq![c].skip(1) =~= Seq::<char>::empty());
    assert(leading(rest) == 0 && leading(t) == 1);
    assert(leading(seq![c]) == 1);
    let all = t.take(1) + seq![c];
    assert(all =~= seq!['0', c]);
    assert(all.drop_last() =~= seq!['0']);
    assert(seq!['0'].drop_last() =~= Seq::<char>::empty());
    assert(digits_value(seq!['0']) == 0);
    assert(digits_value(all) == c as nat - 48);
    let size = digits_value(all);
    assert(fives(1) == 5);
    assert(size % fives(1) == size % 5);
    assert(rest[0] == '.' && t.skip(leading(t) as int) == rest);
    assert(rest.skip(1).len() == 1);
    assert(size == 5 || size == 1);
    assert(size % 5 == 0 <==> size == 5);
}

/// `bin _time span=1h`: 3700 seconds are cut to 3600, and -3700 to -3600 (Splunk); not to
/// -7200.
pub proof fn check_hours(zone: Text)
    ensures
        cut(zone, Span::Fixed(3600 * nanos()), 3700 * nanos()) == Some(3600 * nanos()),
        cut(zone, Span::Fixed(3600 * nanos()), -3700 * nanos()) == Some(-3600 * nanos()),
{
    let (t, size) = (3_700_000_000_000int, 3_600_000_000_000int);
    assert(3700 * nanos() == t && 3600 * nanos() == size);
    assert(-3700 * nanos() == -t && -3600 * nanos() == -size);
    assert(3_700_000_000_000int % 3_600_000_000_000int == 100_000_000_000int) by (compute);
}

/// Numbers of units as texts.
proof fn lemma_fixed_texts()
    ensures
        fixed_text(5, 0) == seq!['5'],
        fixed_text(10, 0) == seq!['1', '0'],
        fixed_text(-5, 0) == seq!['-', '5'],
        fixed_text(0, 0) == seq!['0'],
        fixed_text(-40, 1) == seq!['-', '4', '.', '0'],
        fixed_text(-35, 1) == seq!['-', '3', '.', '5'],
{
    reveal_strlit("-");
    reveal_strlit(".");
    reveal_with_fuel(decimal, 3);
    reveal_with_fuel(last_digits, 2);
    assert(ten_to(0) == 1 && ten_to(1) == 10) by (compute);
    assert(fixed_text(5, 0) =~= seq!['5']);
    assert(fixed_text(10, 0) =~= seq!['1', '0']);
    assert(fixed_text(-5, 0) =~= seq!['-', '5']);
    assert(fixed_text(0, 0) =~= seq!['0']);
    assert(fixed_text(-40, 1) =~= seq!['-', '4', '.', '0']);
    assert(fixed_text(-35, 1) =~= seq!['-', '3', '.', '5']);
}

/// `bin v span=5` of 7 and -4: `5-10` and `-5-0`; `span=0.5` of -4: `-4.0--3.5`.
pub proof fn check_ranges()
    ensures
        range_text(Value::Int(7), 5, 0) == "5-10"@,
        range_text(Value::Int(-4), 5, 0) == "-5-0"@,
        range_text(Value::Int(-4), 5, 1) == "-4.0--3.5"@,
{
    hide(fixed_text);
    hide(ten_to);
    hide(opentide_semantics::number::down);
    reveal_strlit("5-10");
    reveal_strlit("-5-0");
    reveal_strlit("-4.0--3.5");
    reveal_strlit("-");
    lemma_fixed_texts();
    assert(ten_to(0) == 1 && ten_to(1) == 10) by (compute);
    assert(opentide_semantics::number::down(7, 5) == 1) by (compute);
    assert(opentide_semantics::number::down(-4, 5) == -1) by (compute);
    assert(opentide_semantics::number::down(-40, 5) == -8) by (compute);
    assert(range_text(Value::Int(7), 5, 0) =~= fixed_text(5, 0) + "-"@ + fixed_text(10, 0));
    assert(range_text(Value::Int(-4), 5, 0) =~= fixed_text(-5, 0) + "-"@ + fixed_text(0, 0));
    assert(range_text(Value::Int(-4), 5, 1) =~= fixed_text(-40, 1) + "-"@ + fixed_text(-35, 1));
    assert(range_text(Value::Int(7), 5, 0) =~= "5-10"@);
    assert(range_text(Value::Int(-4), 5, 0) =~= "-5-0"@);
    assert(range_text(Value::Int(-4), 5, 1) =~= "-4.0--3.5"@);
}

/// `bin` leaves a text, a list and a row without the field as they are.
pub proof fn check_bin_leaves(zone: Text, span: Span, t: Text, items: Seq<Value>)
    requires
        super::super::super::terms::written_number(t) is None,
    ensures
        bin_value(zone, span, Value::Str(t)) == Some(Value::Str(t)),
        bin_value(zone, span, Value::List(items)) == Some(Value::List(items)),
        bin_value(zone, span, Value::Missing) == Some(Value::Missing),
{
}

// ---- tstats
/// `tstats` further down is refused ("This command must be the first command of a
/// search"), and so is `list`: boxes, where the search may fail.
pub(in crate::spl) proof fn check_tstats_later(
    s: Searched,
    of: plain::Stage,
    tstats: plain::Tstats,
    before: Flow,
    after: Flow,
)
    ensures
        tstats_command(s, of, tstats, false, before, after),
        !tstats_has(of_function(Function::List, Of::Field("host"@))),
        !tstats_has(of_function(Function::Mean, Of::Field("_time"@))),
        tstats_has(of_function(Function::Greatest, Of::Field("_time"@))),
{
}

/// An event that a `tstats` does not count is not among those it reads, and one that it
/// counts is, but for `summariesonly=t`.
pub(in crate::spl) proof fn check_tstats_reads(
    s: Searched,
    of: plain::Tstats,
    rows: Seq<Record>,
    places: Seq<int>,
    k: int,
)
    requires
        0 <= k < s.events.len(),
        tstats_reads(s, of, false, rows, places),
    ensures
        places.contains(k) <==> tstats_counts(s, of, s.events[k]),
{
    hide(tstats_counts);
}

} // verus!
