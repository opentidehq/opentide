//! The mean of the numbers a field holds: `avg()`. The module's aggregate adds the values in an
//! order that the engine picks for it, and the meaning in the order of the node. It reads a
//! whole number as a whole number where the meaning may read a double. The exact sum is the
//! same in both, so the mean, the double nearest to that sum over their number, is the same.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregated, mean, own_scope, sum, summed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Site, Stop, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::those;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    doublings, fraction, nearest, nearest_size, operand, real_value, rounded,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::numbers_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::plain_in;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::plain;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, number_of};
#[cfg(verus_keep_ghost)]
use super::aggregates::members::{places_in, said_in, says_in};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, says_at, says_of};
#[cfg(verus_keep_ghost)]
use super::folds_extreme::{
    a_number, extreme_base, lemma_numbers_of_present, lemma_order_covers, lemma_present_keys,
    lemma_reads_gives, number_base, through,
};
#[cfg(verus_keep_ghost)]
use super::sort_page::{lemma_numbers, lemma_two_to_positive};
#[cfg(verus_keep_ghost)]
use super::sort_reads::reads_as;
#[cfg(verus_keep_ghost)]
use super::ways::number_key;
#[cfg(verus_keep_ghost)]
use super::{Shape, arranged, asked, events, fit};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::members::lemma_values_of_members;
#[cfg(verus_keep_ghost)]
use crate::told::folded::{
    every, group_at, group_own, lemma_exact_of_values, lemma_read_order, read_in, read_order,
};
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::lemma_is_order;
#[cfg(verus_keep_ghost)]
use crate::told::pending::order::lemma_map_multiset;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;

verus! {

/// A whole number or a double as a number of units of 2^-1074; nothing for no value.
pub open spec fn units(v: Value) -> int {
    match v {
        Value::Int(n) => n * (two_to(1074) as int),
        Value::Real(r) => scaled(r),
        _ => 0,
    }
}

/// One for a value, nothing for none.
pub open spec fn one_of(v: Value) -> int {
    if v is Missing {
        0
    } else {
        1
    }
}

/// What some values add up to, each read by `f`.
pub open spec fn added(xs: Seq<Value>, f: spec_fn(Value) -> int) -> int {
    xs.fold_left(0int, |so_far: int, v: Value| so_far + f(v))
}

/// Whether every value is a whole number or a double.
pub open spec fn plain_numbers(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Int || xs[i] is Real
}

proof fn lemma_added_last(xs: Seq<Value>, f: spec_fn(Value) -> int)
    requires
        xs.len() > 0,
    ensures
        added(xs, f) == added(xs.drop_last(), f) + f(xs.last()),
{
    reveal_with_fuel(Seq::fold_left, 2);
}

/// What the values of some places add up to does not depend on the order of the places.
pub proof fn lemma_added_orders(
    base: Seq<Value>,
    a: Seq<int>,
    b: Seq<int>,
    f: spec_fn(Value) -> int,
)
    requires
        is_order(a, base.len()),
        is_order(b, base.len()),
    ensures
        added(through(a, base), f) == added(through(b, base), f),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let n = base.len();
    lemma_is_order(a, n);
    lemma_is_order(b, n);
    a.lemma_multiset_has_no_duplicates();
    b.lemma_multiset_has_no_duplicates();
    assert(a.to_multiset() =~= b.to_multiset()) by {
        assert forall|i: int| #[trigger] a.to_multiset().count(i) == b.to_multiset().count(i) by {
            vstd::seq_lib::to_multiset_contains(a, i);
            vstd::seq_lib::to_multiset_contains(b, i);
            assert(a.contains(i) <==> b.contains(i));
        }
    }
    let at = |i: int| base[i];
    lemma_map_multiset(a, b, at);
    assert(through(a, base) =~= a.map_values(at));
    assert(through(b, base) =~= b.map_values(at));
    let g = |so_far: int, v: Value| so_far + f(v);
    assert(vstd::seq_lib::commutative_foldl(g)) by {
        assert forall|x: Value, y: Value, s: int| #[trigger] g(g(s, x), y) == g(g(s, y), x) by {}
    }
    vstd::seq_lib::lemma_fold_left_permutation(through(a, base), through(b, base), g, 0int);
}

/// What is present adds the same units, and there are as many of them as values.
pub proof fn lemma_added_present(xs: Seq<Value>)
    ensures
        added(present(xs), |v: Value| units(v)) == added(xs, |v: Value| units(v)),
        present(xs).len() == added(xs, |v: Value| one_of(v)),
    decreases xs.len(),
{
    reveal(Seq::filter);
    let (u, c) = (|v: Value| units(v), |v: Value| one_of(v));
    if xs.len() > 0 {
        lemma_added_present(xs.drop_last());
        lemma_added_last(xs, u);
        lemma_added_last(xs, c);
        let (all, less) = (present(xs), present(xs.drop_last()));
        if !(xs.last() is Missing) {
            assert(all =~= less.push(xs.last()));
            assert(all.drop_last() =~= less);
            lemma_added_last(all, u);
        } else {
            assert(all =~= less);
        }
    } else {
        assert(present(xs) =~= Seq::empty());
        reveal_with_fuel(Seq::fold_left, 2);
    }
}

/// The sum of numbers, as a fraction, is their units.
pub proof fn lemma_sum_units(xs: Seq<Value>)
    requires
        plain_numbers(xs),
    ensures
        sum(xs).1 > 0,
        sum(xs).0 * (two_to(1074) as int) == added(xs, |v: Value| units(v)) * sum(xs).1,
    decreases xs.len(),
{
    let u = |v: Value| units(v);
    let two = two_to(1074) as int;
    lemma_two_to_positive(1074);
    if xs.len() == 0 {
        reveal_with_fuel(Seq::fold_left, 2);
        reveal_with_fuel(sum, 2);
        assert(added(xs, u) == 0);
        assert(sum(xs) == (0int, 1int));
        assert(added(xs, |v: Value| units(v)) == 0);
        assert(0 * two == 0 * 1int) by (nonlinear_arith);
    } else {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]) is Int
            || less[i] is Real by {
            assert(less[i] == xs[i]);
        }
        lemma_sum_units(less);
        lemma_added_last(xs, u);
        reveal_with_fuel(sum, 2);
        let (n, d) = sum(less);
        let (m, e) = fraction(xs.last());
        let (k, w) = (added(less, u), units(xs.last()));
        assert(e > 0 && m * two == w * e) by {
            let v = xs[xs.len() - 1];
            assert(v is Int || v is Real);
            if let Value::Int(x) = v {
                assert(x * two * 1 == x * two) by (nonlinear_arith);
            }
        }
        assert(sum(xs) == (n * e + m * d, d * e));
        assert((n * e + m * d) * two == (k + w) * (d * e) && d * e > 0) by (nonlinear_arith)
            requires
                n * two == k * d,
                m * two == w * e,
                d > 0,
                e > 0,
        ;
    }
}

/// How often a divisor is doubled does not depend on what both are multiplied by.
proof fn lemma_doublings_scaled(n: nat, d: nat, k: nat)
    requires
        k > 0,
    ensures
        doublings(n * k, d * k) == doublings(n, d),
    decreases n - d,
{
    let two = two_to(53);
    assert((d * k == 0) == (d == 0)) by (nonlinear_arith)
        requires
            k > 0,
    ;
    assert((n * k < two * (d * k)) == (n < two * d)) by (nonlinear_arith)
        requires
            k > 0,
    ;
    assert((n * k < 2 * (d * k)) == (n < 2 * d)) by (nonlinear_arith)
        requires
            k > 0,
    ;
    if !(d == 0 || n < two * d || n < 2 * d) {
        lemma_doublings_scaled(n, 2 * d, k);
        assert(2 * (d * k) == (2 * d) * k) by (nonlinear_arith);
    }
}

/// Nor does the whole number nearest to a fraction.
proof fn lemma_rounded_scaled(n: int, d: int, k: int)
    requires
        d > 0,
        k > 0,
    ensures
        rounded(n * k, d * k, Half::Even) == rounded(n, d, Half::Even),
{
    assert(d * k > 0) by (nonlinear_arith)
        requires
            d > 0,
            k > 0,
    ;
    let low = n / d;
    let rest = n % d;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    assert(n * k == low * (d * k) + rest * k && 0 <= rest * k < d * k) by (nonlinear_arith)
        requires
            n == d * low + rest,
            0 <= rest < d,
            k > 0,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n * k, d * k, low, rest * k);
    let (small, big) = (2 * (n - low * d), 2 * (n * k - low * (d * k)));
    assert(big == small * k) by (nonlinear_arith)
        requires
            small == 2 * (n - low * d),
            big == 2 * (n * k - low * (d * k)),
    ;
    assert((big == d * k) == (small == d) && (big > d * k) == (small > d)) by (nonlinear_arith)
        requires
            big == small * k,
            k > 0,
    ;
}

/// The double nearest to a fraction over `many` is that of its units over as many.
pub(super) proof fn lemma_nearest_units(n: int, d: int, total: int, many: int)
    requires
        d > 0,
        many > 0,
        n * (two_to(1074) as int) == total * d,
    ensures
        nearest(n, d * many) == nearest(total * d, d * many * (two_to(1074) as int)),
        nearest(total * d, d * many * (two_to(1074) as int)) == nearest(
            total,
            many * (two_to(1074) as int),
        ),
{
    let two = two_to(1074) as int;
    lemma_two_to_positive(1074);
    let size = |x: int|
        if x < 0 {
            -x
        } else {
            x
        };
    assert((n * two < 0) == (n < 0) && (total * d < 0) == (total < 0) && size(n * two) == size(n)
        * two && size(total * d) == size(total) * d) by (nonlinear_arith)
        requires
            two > 0,
            d > 0,
            size(n * two) == (if n * two < 0 {
                -(n * two)
            } else {
                n * two
            }),
            size(n) == (if n < 0 {
                -n
            } else {
                n
            }),
            size(total * d) == (if total * d < 0 {
                -(total * d)
            } else {
                total * d
            }),
            size(total) == (if total < 0 {
                -total
            } else {
                total
            }),
    ;
    assert(d * many > 0 && many * two > 0 && d * many * two > 0) by (nonlinear_arith)
        requires
            d > 0,
            many > 0,
            two > 0,
    ;
    assert(d * many * two == (d * many) * two && d * many * two == (many * two) * d)
        by (nonlinear_arith);
    lemma_size_scaled(size(n) as nat, (d * many) as nat, two as nat);
    lemma_size_scaled(size(total) as nat, (many * two) as nat, d as nat);
}

/// So the same of the size of the double.
pub(super) proof fn lemma_size_scaled(n: nat, d: nat, k: nat)
    requires
        d > 0,
        k > 0,
    ensures
        nearest_size(n * k, d * k) == nearest_size(n, d),
{
    let two = two_to(1074);
    let units = n * two;
    assert(n * k * two == units * k) by (nonlinear_arith)
        requires
            units == n * two,
    ;
    lemma_doublings_scaled(units, d, k);
    let power = doublings(units, d);
    let p = two_to(power);
    lemma_two_to_positive(power);
    assert((d * k) * p == (d * p) * k && d * p > 0) by (nonlinear_arith)
        requires
            d > 0,
            p > 0,
    ;
    lemma_rounded_scaled(units as int, (d * p) as int, k as int);
}

/// Two series of numbers that add the same units, as many of them, have one mean.
pub proof fn lemma_means_alike(xs: Seq<Value>, ys: Seq<Value>)
    requires
        plain_numbers(xs),
        plain_numbers(ys),
        xs.len() == ys.len(),
        xs.len() > 0,
        added(xs, |v: Value| units(v)) == added(ys, |v: Value| units(v)),
    ensures
        mean(xs) == mean(ys),
{
    let total = added(xs, |v: Value| units(v));
    let many = xs.len() as int;
    lemma_one_mean(xs, total);
    lemma_one_mean(ys, total);
}

/// The mean of numbers is that of their units.
proof fn lemma_one_mean(xs: Seq<Value>, total: int)
    requires
        plain_numbers(xs),
        xs.len() > 0,
        total == added(xs, |v: Value| units(v)),
    ensures
        mean(xs) == real_value(total, xs.len() * (two_to(1074) as int)),
{
    lemma_sum_units(xs);
    let (n, d) = sum(xs);
    let many = xs.len() as int;
    lemma_nearest_units(n, d, total, many);
    assert forall|i: int| 0 <= i < xs.len() implies !opentide_semantics::number::clocked(
        #[trigger] xs[i],
    ) by {}
}

/// What an aggregate that is `avg()` is read as: its name, its word, the term it reads, and
/// nothing else is written.
proof fn lemma_mean_aggregate(j: formal::Json, column: Text, of: Term, a: means::Aggregate)
    requires
        says_aggregate(j, a),
        dressed(j, aggregate_json(column, Agg::Avg(of))),
    ensures
        a.name == column,
        a.agg is Avg,
        !a.each,
        a.order is None,
        a.condition is None,
        a.estimate is None,
        a.empty == Some(Value::Missing),
        a.of matches Some(x) && says_term(of.formal(), x),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("avg");
    reveal_strlit("estimate");
    reveal_strlit("empty");
    reveal_strlit("skip_missing");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let agg = Agg::Avg(of);
    let base = aggregate_json(column, agg);
    let word = "avg"@;
    let head = seq![("name"@, formal::Json::Str(column)), ("agg"@, formal::Json::Str(word))];
    let all = head.push(("of"@, of.formal()));
    assert(agg.says().1 =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(agg.reads() == Some(of));
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(base, "where"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(base, "order"@) is None);
    assert(get(base, "max"@) is None);
    assert(get(base, "estimate"@) is None);
    assert(get(base, "empty"@) is None);
    assert(get(base, "skip_missing"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "max"@) == get(base, "max"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    assert(get(j, "empty"@) == get(base, "empty"@));
    reveal(form::agg);
}

/// The mean of some numbers, or nothing of none.
pub open spec fn mean_or_none(xs: Seq<Value>) -> Value {
    if xs.len() == 0 {
        Value::Missing
    } else {
        mean(xs)
    }
}

/// What `avg()` says of the events it reads: a number or none, and, where the values are
/// plain, the mean of the numbers.
pub open spec fn says_mean(f: Text) -> Said {
    |e: Env, read: Events, v: Value|
        a_number(v) && (plain_in(read, f) ==> v == mean_or_none(numbers_of(read, f)))
}

/// A sum is of the numbers as they stand.
pub(super) proof fn lemma_summed_numbers(xs: Seq<Value>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> a_number(#[trigger] xs[i]),
    ensures
        summed(present(xs)) == present(xs),
        plain_numbers(present(xs)),
{
    let p = present(xs);
    assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]) is Int || p[i] is Real by {
        xs.lemma_filter_pred(|v: Value| !(v is Missing), i);
        assert(p.contains(p[i]));
        xs.lemma_filter_contains_rev(|v: Value| !(v is Missing), p[i]);
        let k = choose|k: int| 0 <= k < xs.len() && xs[k] == p[i];
        assert(a_number(xs[k]));
    }
    let read = p.map_values(
        |v: Value|
            match operand(v) {
                Some(v) => v,
                None => Value::Missing,
            },
    );
    assert(read =~= p) by {
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] read[i] == p[i] by {
            assert(p[i] is Int || p[i] is Real);
            reveal_with_fuel(one, 2);
        }
    }
    lemma_all_present(p);
}

/// What has no missing value is all present.
proof fn lemma_all_present(xs: Seq<Value>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Missing),
    ensures
        present(xs) == xs,
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies !((#[trigger] less[i]) is Missing) by {
            assert(less[i] == xs[i]);
        }
        lemma_all_present(less);
        assert(xs.last() == xs[xs.len() - 1]);
        assert(present(xs) =~= xs);
    } else {
        assert(present(xs) =~= xs);
    }
}

/// The number that a value reads as is a whole number, a double or none.
proof fn lemma_number_shape(v: Value)
    ensures
        a_number(number_of(v)),
{
    reveal_with_fuel(one, 2);
}

/// Numbers with the same keys have the same units.
proof fn lemma_units_by_keys(xs: Seq<Value>, ys: Seq<Value>)
    requires
        plain_numbers(xs),
        plain_numbers(ys),
        xs.len() == ys.len(),
        forall|k: int| 0 <= k < xs.len() ==> key(#[trigger] xs[k]) == key(ys[k]),
    ensures
        added(xs, |v: Value| units(v)) == added(ys, |v: Value| units(v)),
    decreases xs.len(),
{
    let u = |v: Value| units(v);
    if xs.len() > 0 {
        let (a, b) = (xs.drop_last(), ys.drop_last());
        assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) is Int || a[i] is Real)
            && key(a[i]) == key(b[i]) by {
            assert(a[i] == xs[i] && b[i] == ys[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]) is Int || b[i] is Real by {
            assert(b[i] == ys[i]);
        }
        lemma_units_by_keys(a, b);
        lemma_added_last(xs, u);
        lemma_added_last(ys, u);
        let at = xs.len() - 1;
        assert(key(xs[at]) == key(ys[at]));
        assert(xs[at] is Int || xs[at] is Real);
        assert(ys[at] is Int || ys[at] is Real);
        reveal_with_fuel(key, 2);
        assert(units(xs[at]) == units(ys[at]));
    } else {
        reveal_with_fuel(Seq::fold_left, 2);
        assert(added(xs, u) == 0 && added(ys, u) == 0);
    }
}

/// The mean that the module reads, in the order it picks, says what the meaning says of the
/// events, in any order.
proof fn lemma_mean_said(
    g0: Ground,
    s: Shape,
    rows: Table,
    f: Text,
    turn: Seq<int>,
    order: Seq<int>,
    env: Env,
    v: Value,
)
    requires
        f.len() > 0,
        is_order(turn, rows.len()),
        is_order(order, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> fit(g0, s, (#[trigger] rows[i]).row),
        v == mean_or_none(present(through(order, extreme_base(g0, s, rows, f)))),
    ensures
        says_mean(f)(env, arranged(events(g0, s, rows), turn), v),
{
    let n = rows.len();
    let base = extreme_base(g0, s, rows, f);
    let other = number_base(g0, s, rows, f);
    let read = arranged(events(g0, s, rows), turn);
    let mine = through(order, base);
    let xs = present(mine);
    let u = |v: Value| units(v);
    let c = |v: Value| one_of(v);
    assert forall|i: int| 0 <= i < n implies a_number(#[trigger] base[i]) by {
        let value = field(asked(g0, s.query, s.cols, rows[i].row), f);
        assert(a_number(number_key(value)) && one(number_key(value)) == number_key(value));
    }
    assert forall|i: int| 0 <= i < mine.len() implies a_number(#[trigger] mine[i]) by {
        assert(0 <= order[i] < base.len());
    }
    lemma_summed_numbers(mine);
    assert(a_number(v)) by {
        if xs.len() > 0 {
            lemma_one_mean(xs, added(xs, u));
        }
    }
    if plain_in(read, f) {
        assert forall|i: int| 0 <= i < n implies plain(
            field(asked(g0, s.query, s.cols, (#[trigger] rows[i]).row), f),
        ) by {
            lemma_order_covers(turn, n, i);
            let j = choose|j: int| 0 <= j < turn.len() && turn[j] == i;
            assert(read[j] == events(g0, s, rows)[turn[j]]);
            assert(read[j](f) == field(asked(g0, s.query, s.cols, rows[i].row), f));
        }
        assert forall|i: int| 0 <= i < n implies (base[i] is Missing) == (
        #[trigger] other[i] is Missing) && (!(base[i] is Missing) ==> key(base[i]) == key(
            other[i],
        )) by {
            let value = field(asked(g0, s.query, s.cols, rows[i].row), f);
            lemma_numbers(value);
            assert(one(number_key(value)) == number_key(value));
        }
        assert forall|j: int| 0 <= j < turn.len() implies 0 <= #[trigger] turn[j] < base.len() by {}
        let theirs = through(turn, base);
        lemma_present_keys(turn, base, other);
        let (ys, zs) = (present(theirs), present(through(turn, other)));
        assert forall|i: int| 0 <= i < theirs.len() implies a_number(#[trigger] theirs[i]) by {
            assert(0 <= turn[i] < base.len());
        }
        lemma_summed_numbers(theirs);
        let meant = through(turn, other);
        assert forall|i: int| 0 <= i < meant.len() implies a_number(#[trigger] meant[i]) by {
            assert(0 <= turn[i] < base.len());
            lemma_number_shape(field(asked(g0, s.query, s.cols, rows[turn[i]].row), f));
        }
        lemma_summed_numbers(meant);
        let mapped = read.map_values(|e: Event| number_of(e(f)));
        assert(mapped =~= meant) by {
            assert forall|j: int| 0 <= j < mapped.len() implies mapped[j] == meant[j] by {
                assert(read[j] == events(g0, s, rows)[turn[j]]);
            }
        }
        lemma_numbers_of_present(mapped);
        assert(numbers_of(read, f) == zs);
        lemma_added_orders(base, order, turn, u);
        lemma_added_orders(base, order, turn, c);
        lemma_added_present(mine);
        lemma_added_present(theirs);
        assert(xs.len() == ys.len());
        lemma_units_by_keys(ys, zs);
        if xs.len() > 0 {
            lemma_means_alike(xs, zs);
        }
    }
}

/// An aggregate that is `avg()` of the number of a field says what the meaning says.
#[verifier::spinoff_prover]
pub proof fn lemma_says_mean(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
)
    requires
        dressed(j, aggregate_json(column, Agg::Avg(term))),
        f.len() > 0,
        reads_as(
            names,
            s.query,
            s.cols,
            term,
            |q: Asked| field(q, f),
            |e: Env, v: Value| number_key(v),
        ),
    ensures
        says_of(names, s, j, column, says_mean(f)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, says_mean(f), w, a, rows, at) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) {
            let g0 = ground(w);
            lemma_mean_aggregate(j, column, term, a);
            reveal(opentide_semantics::meaning::agg);
            let value = |row: Record| number_key(field(asked(g0, s.query, s.cols, row), f));
            let good = |row: Record| fit(g0, s, row);
            let x = a.of->Some_0;
            assert forall|here: Scope|
                #![trigger within(here, group_at(at))]
                within(here, group_at(at)) && good(here.row) implies gives(
                w,
                x,
                here,
                value(here.row),
            ) by {
                lemma_reads_gives(names, s, term, f, w, x, here);
            }
            lemma_exact_of_values(w, a, rows, at, value, good);
            lemma_read_order(w.env, rows, at);
            let turn = read_order(w.env, rows, at);
            let own = own_scope(a, group_own(at));
            let made = opentide_semantics::meaning::agg(w, a);
            let found = opentide_semantics::aggregate::exact(
                w.env,
                made,
                rows,
                every(rows.len()),
                group_at(at).site,
                own,
            );
            let v = found->Ok_0.0;
            let order = choose|order: Seq<int>|
                #![trigger read_in(rows, value, order)]
                is_order(order, rows.len()) && v == aggregated(
                    w.env,
                    a,
                    read_in(rows, value, order),
                    present(read_in(rows, value, order)),
                );
            let base = extreme_base(g0, s, rows, f);
            assert(read_in(rows, value, order) =~= through(order, base));
            let xs = present(through(order, base));
            assert(v == mean_or_none(xs)) by {
                lemma_summed_numbers(through(order, base));
                reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
            }
            assert(is_order(turn, rows.len()));
            lemma_mean_said(g0, s, rows, f, turn, order, w.env, v);
            assert(opentide_semantics::aggregate::aggregate(
                w.env,
                made,
                rows,
                every(rows.len()),
                group_at(at).site,
                group_own(at),
            ) == Ok::<Value, Stop>(v));
        }
    }
}

/// An aggregate that is `avg()` of the number of a field says what the meaning says
/// of the events of a group.
#[verifier::spinoff_prover]
pub proof fn lemma_in_mean(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
)
    requires
        dressed(j, aggregate_json(column, Agg::Avg(term))),
        f.len() > 0,
        reads_as(
            names,
            s.query,
            s.cols,
            term,
            |q: crate::cql::meaning::Asked| field(q, f),
            |e: opentide_semantics::env::Env, v: Value| number_key(v),
        ),
    ensures
        says_in(names, s, j, column, says_mean(f)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, says_mean(f), w, a, rows, members, turn, at, order) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
            members,
            rows.len(),
        ) && is_order(order, members.len()) {
            let g0 = ground(w);
            lemma_mean_aggregate(j, column, term, a);
            reveal(opentide_semantics::meaning::agg);
            let value = |row: Record| number_key(field(asked(g0, s.query, s.cols, row), f));
            let good = |row: Record| fit(g0, s, row);
            let own = own_scope(a, at);
            let x = a.of->Some_0;
            assert forall|here: Scope|
                #![trigger within(here, own)]
                within(here, own) && good(here.row) implies crate::told::gives(
                w,
                x,
                here,
                value(here.row),
            ) by {
                lemma_reads_gives(names, s, term, f, w, x, here);
            }
            lemma_values_of_members(w, a, rows, members, turn, own, value, good);
            let sub = those(rows, members);
            let made = opentide_semantics::meaning::agg(w, a);
            let v = opentide_semantics::aggregate::exact(
                w.env,
                made,
                rows,
                members,
                turn,
                own,
            )->Ok_0.0;
            let picked = choose|o: Seq<int>|
                #![trigger read_in(sub, value, o)]
                is_order(o, members.len()) && v == aggregated(
                    w.env,
                    a,
                    read_in(sub, value, o),
                    present(read_in(sub, value, o)),
                );
            let base = extreme_base(g0, s, sub, f);
            assert(read_in(sub, value, picked) =~= through(picked, base));
            let xs = present(through(picked, base));
            assert(v == mean_or_none(xs)) by {
                lemma_summed_numbers(through(picked, base));
                reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
            }
            assert forall|i: int| 0 <= i < sub.len() implies fit(
                g0,
                s,
                (#[trigger] sub[i]).row,
            ) by {
                assert(0 <= members[i] < rows.len());
            }
            lemma_mean_said(g0, s, sub, f, order, picked, w.env, v);
        }
    }
}

} // verus!
