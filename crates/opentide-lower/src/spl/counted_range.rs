//! What `range` says of the numbers that it reads.
//!
//! What is proved: Splunk gives the greatest number less the least. A module has no aggregate for
//! that: it keeps both, each as a double ([`doubles`]), and takes one from the other in a `map`
//! after the groups ([`super::counted_ranges`]). That is Splunk's `range` ([`lemma_range`]).
//!
//! Left out, by name ([`range_fits`]): numbers that are no doubles, as 9007199254740993, and two
//! whose difference is past a double.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, fraction, operand, real_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Value, column as column_at, key, keys, listed, one, scaled, two_to,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted::asked_all;
use super::counted::{Ask, Word};
use super::counted_amounts::amounts;
#[cfg(verus_keep_ghost)]
use super::counted_amounts::amounts_of;
#[cfg(verus_keep_ghost)]
use super::counted_flow::{core, is_lowered, low_names, lowered, takes_low};
#[cfg(verus_keep_ghost)]
use super::counted_gives::lemma_same_items;
#[cfg(verus_keep_ghost)]
use super::counted_said::rows_at;
#[cfg(verus_keep_ghost)]
use super::counted_sums::{
    are_numbers, lemma_extreme, lemma_numbers_add, lemma_numbers_in, lemma_read,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Of, amount, held_in, is_number, is_outer, known_read, number_order, numbers_in, read_of,
    spread_over, values_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Layout};
#[cfg(verus_keep_ghost)]
use super::pins::is_held;
#[cfg(verus_keep_ghost)]
use super::table::Column;
use super::table::{Kind, number, own, read_column};
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_mapped_worth, over_each};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::doubles::lemma_two_to_above;
#[cfg(verus_keep_ghost)]
use crate::told::repeated::{all_in, pieces, read_of as read_by};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, work};

verus! {

// ---- What is asked
/// Whether an aggregate is the `range` of a field whose values are no times.
pub(in crate::spl) open spec fn is_ranged(cols: Layout, a: Asked) -> bool {
    a.function is Range && a.of is Field && !(known_read(cols, a.of).kind is Time)
}

/// The places of those, in their order.
pub(in crate::spl) open spec fn ranges(asks: Seq<Asked>) -> Seq<int>
    decreases asks.len(),
{
    if asks.len() == 0 {
        Seq::empty()
    } else if asks.last().function is Range {
        ranges(asks.drop_last()).push(asks.len() - 1)
    } else {
        ranges(asks.drop_last())
    }
}

/// They go up, and no other is one.
pub(in crate::spl) proof fn lemma_ranges(asks: Seq<Asked>)
    ensures
        forall|m: int|
            0 <= m < ranges(asks).len() ==> 0 <= #[trigger] ranges(asks)[m] < asks.len()
                && asks[ranges(asks)[m]].function is Range,
        forall|m: int, n: int|
            0 <= m < n < ranges(asks).len() ==> #[trigger] ranges(asks)[m] < #[trigger] ranges(
                asks,
            )[n],
        forall|j: int|
            0 <= j < asks.len() && (#[trigger] asks[j]).function is Range ==> ranges(asks).contains(
                j,
            ),
    decreases asks.len(),
{
    if asks.len() > 0 {
        let front = asks.drop_last();
        lemma_ranges(front);
        let (all, less) = (ranges(asks), ranges(front));
        assert forall|m: int| 0 <= m < all.len() implies 0 <= #[trigger] all[m] < asks.len()
            && asks[all[m]].function is Range by {
            if m < less.len() {
                assert(all[m] == less[m]);
                assert(front[less[m]] == asks[less[m]]);
            }
        }
        assert forall|m: int, n: int| 0 <= m < n < all.len() implies #[trigger] all[m]
            < #[trigger] all[n] by {
            assert(all[m] == less[m]);
            if n < less.len() {
                assert(all[n] == less[n]);
            }
        }
        assert forall|j: int|
            0 <= j < asks.len() && (#[trigger] asks[j]).function is Range implies all.contains(
            j,
        ) by {
            if j < front.len() {
                assert(front[j] == asks[j]);
                let m = choose|m: int| 0 <= m < less.len() && less[m] == j;
                assert(all[m] == j);
            } else {
                assert(all[all.len() - 1] == j);
            }
        }
    }
}

/// The column that has the least number of a `range` of this name, until the `map`.
pub(in crate::spl) open spec fn low_name(
    name: opentide_semantics::value::Text,
) -> opentide_semantics::value::Text {
    "$low:"@ + name
}

// ---- What is read
/// A value as a double, and nothing where it is no number.
pub(in crate::spl) open spec fn double() -> spec_fn(Value) -> Value {
    |x: Value| as_kind(x, crate::words::Kind::Real, None)
}

/// The numbers among a field's values, each as a double.
pub(in crate::spl) open spec fn doubles(kind: Kind, v: Value) -> Value {
    over_each(amounts_of(kind, v), double())
}

/// A number is a double or nothing, and it goes by what it is to Splunk.
#[verifier::spinoff_prover]
proof fn lemma_double(kind: Kind, x: Value, y: Value)
    requires
        !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration) && !(x is Bool),
        !(kind is Num) ==> y == super::counted_amounts::tidied()(x),
        kind is Num ==> y == x && (x is Int || x is Real),
    ensures
        double()(y) is Missing || double()(y) is Real,
        amount(x) matches Some(n) ==> double()(y) == double()(n),
        amount(x) is None ==> double()(y) is Missing,
{
}

/// The doubles of some numbers.
pub(in crate::spl) open spec fn doubled(numbers: Seq<Value>) -> Seq<Value> {
    present(numbers.map_values(double()))
}

/// Those of two lists, one after the other.
proof fn lemma_doubled_add(a: Seq<Value>, b: Seq<Value>)
    ensures
        doubled(a + b) == doubled(a) + doubled(b),
{
    let f = double();
    assert((a + b).map_values(f) =~= a.map_values(f) + b.map_values(f));
    let there = |v: Value| !(v is Missing);
    Seq::filter_distributes_over_add(a.map_values(f), b.map_values(f), there);
    super::cells::lemma_same_filter((a + b).map_values(f), there, |v: Value| !(v is Missing));
    super::cells::lemma_same_filter(a.map_values(f), there, |v: Value| !(v is Missing));
    super::cells::lemma_same_filter(b.map_values(f), there, |v: Value| !(v is Missing));
}

/// What is read of some values are the doubles of their numbers.
#[verifier::spinoff_prover]
proof fn lemma_items_doubled(items: Seq<Value>, made: Seq<Value>)
    requires
        made.len() == items.len(),
        forall|i: int|
            0 <= i < items.len() ==> {
                &&& amount(#[trigger] items[i]) matches Some(n) ==> made[i] == double()(n)
                &&& amount(items[i]) is None ==> made[i] is Missing
            },
    ensures
        present(made) == doubled(numbers_in(items, false)),
    decreases items.len(),
{
    hide(amount);
    reveal_with_fuel(Seq::filter, 2);
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert forall|i: int| 0 <= i < front.len() implies {
            &&& amount(#[trigger] front[i]) matches Some(n) ==> made.drop_last()[i] == double()(n)
            &&& amount(front[i]) is None ==> made.drop_last()[i] is Missing
        } by {
            assert(front[i] == items[i]);
        }
        lemma_items_doubled(front, made.drop_last());
        assert(items =~= front + seq![x]);
        assert(made =~= made.drop_last() + seq![made.last()]);
        lemma_numbers_add(front, seq![x]);
        lemma_doubled_add(numbers_in(front, false), numbers_in(seq![x], false));
        let there = |v: Value| !(v is Missing);
        Seq::filter_distributes_over_add(made.drop_last(), seq![made.last()], there);
        super::cells::lemma_same_filter(made, there, |v: Value| !(v is Missing));
        super::cells::lemma_same_filter(made.drop_last(), there, |v: Value| !(v is Missing));
        super::cells::lemma_same_filter(seq![made.last()], there, |v: Value| !(v is Missing));
        assert(items[items.len() - 1] == x);
        let has = |x: Value| amount(x) is Some;
        super::cells::lemma_same_filter(seq![x], has, |x: Value| amount(x) is Some);
        assert(seq![x].drop_last() =~= Seq::empty());
        assert(seq![made.last()].drop_last() =~= Seq::empty());
        if let Some(n) = amount(x) {
            assert(numbers_in(seq![x], false) =~= seq![n]);
            assert(seq![n].map_values(double()) =~= seq![double()(n)]);
            assert(seq![double()(n)].drop_last() =~= Seq::empty());
            assert(present(seq![made.last()]) =~= doubled(seq![n]));
        } else {
            assert(numbers_in(seq![x], false) =~= Seq::empty());
            assert(Seq::<Value>::empty().map_values(double()) =~= Seq::empty());
            assert(present(seq![made.last()]) =~= doubled(Seq::empty()));
        }
    } else {
        assert(numbers_in(items, false) =~= Seq::empty());
        assert(Seq::<Value>::empty().map_values(double()) =~= Seq::empty());
        assert(made =~= Seq::empty());
    }
}

/// What is left of a list stood in it.
proof fn lemma_came(all: Seq<Value>, i: int) -> (k: int)
    requires
        0 <= i < present(all).len(),
    ensures
        0 <= k < all.len() && all[k] == present(all)[i],
        !(present(all)[i] is Missing),
{
    let there = |v: Value| !(v is Missing);
    super::cells::lemma_same_filter(all, there, |v: Value| !(v is Missing));
    super::counted_rows::lemma_filtered_in(all, there, i);
    choose|k: int| 0 <= k < all.len() && all[k] == present(all)[i]
}

/// Of a field that is no time they are those of Splunk's numbers.
#[verifier::spinoff_prover]
proof fn lemma_doubles(known: Column, v: Value)
    requires
        !(known.kind is Time),
        is_held(known, v),
    ensures
        present(pieces(true, doubles(known.kind, v))) == doubled(numbers_in(values_of(v), false)),
{
    hide(amount);
    hide(numbers_in);
    let am = amounts_of(known.kind, v);
    let f = super::counted_amounts::tidied();
    let there = |x: Value| !(x is Missing);
    let items = values_of(v);
    if v is Missing {
        assert(am is Missing);
        reveal_with_fuel(Seq::filter, 2);
        reveal(numbers_in);
        assert(listed(Value::Missing).map_values(|v: Value| one(v)) =~= seq![Value::Missing]);
        assert(seq![Value::Missing].drop_last() =~= Seq::empty());
        assert(items =~= Seq::empty());
        lemma_items_doubled(items, items);
        assert(present(items) =~= Seq::empty());
        assert(present(pieces(true, doubles(known.kind, v))) =~= Seq::empty());
    } else {
        let read = amounts_list(known.kind, v);
        let made = read.map_values(double());
        assert forall|i: int| 0 <= i < items.len() implies {
            &&& amount(#[trigger] items[i]) matches Some(n) ==> made[i] == double()(n)
            &&& amount(items[i]) is None ==> made[i] is Missing
            &&& made[i] is Missing || made[i] is Real
        } by {
            let x = items[i];
            assert(meaning::is_of(known.kind, x));
            if v is List {
                assert(!(v->List_0[i] is Duration));
            }
            lemma_double(known.kind, x, read[i]);
        }
        lemma_items_doubled(items, made);
        let kept = present(made);
        super::cells::lemma_same_filter(made, there, |v: Value| !(v is Missing));
        assert forall|i: int| 0 <= i < kept.len() implies one(#[trigger] kept[i]) == kept[i]
            && there(kept[i]) by {
            let _ = lemma_came(made, i);
        }
        assert(kept.map_values(|v: Value| one(v)) =~= kept);
        super::counted_flow::lemma_all_kept(kept, there);
        super::cells::lemma_same_filter(kept, there, |v: Value| !(v is Missing));
        if known.kind is Text {
            assert forall|i: int| 0 <= i < read.len() implies there(#[trigger] read[i]) by {
                assert(meaning::is_of(known.kind, items[i]));
                assert(read[i] == f(items[i]));
            }
            super::counted_flow::lemma_all_kept(read, there);
            super::cells::lemma_same_filter(read, there, |v: Value| !(v is Missing));
        }
        assert(listed(am) =~= read);
        assert(doubles(known.kind, v) == Value::List(kept));
    }
}

/// What is read of a value that is there, one by one.
spec fn amounts_list(kind: Kind, v: Value) -> Seq<Value> {
    if kind is Num {
        listed(v)
    } else {
        listed(v).map_values(super::counted_amounts::tidied())
    }
}

/// What an aggregate reads of some rows are the doubles of Splunk's numbers.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_read_doubles(
    s: Searched,
    cols: Layout,
    of: Of,
    known: Column,
    table: opentide_semantics::env::Table,
    members: Seq<int>,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        !(known.kind is Time),
        all_in(table, members, good),
        forall|row: Record| #[trigger]
            good(row) ==> is_held(known, read_of(s, cols, row, of)) && value(row) == doubles(
                known.kind,
                read_of(s, cols, row, of),
            ),
    ensures
        present(read_by(table, members, true, value)) == doubled(
            numbers_in(held_in(s, cols, rows_at(table, members), of), false),
        ),
    decreases members.len(),
{
    hide(numbers_in);
    hide(amounts_of);
    hide(is_held);
    hide(read_of);
    hide(doubles);
    hide(doubled);
    hide(pieces);
    let rows = rows_at(table, members);
    if members.len() > 0 {
        let front = members.drop_last();
        assert(all_in(table, front, good)) by {
            assert forall|k: int| 0 <= k < front.len() implies 0 <= #[trigger] front[k]
                < table.len() by {
                assert(front[k] == members[k]);
            }
        }
        lemma_read_doubles(s, cols, of, known, table, front, good, value);
        assert(rows.drop_last() =~= rows_at(table, front));
        let row = table[members.last()].row;
        assert(rows.last() == row);
        assert(0 <= members[members.len() - 1] < table.len());
        assert(good(row));
        let v = read_of(s, cols, row, of);
        lemma_doubles(known, v);
        super::counted_said::lemma_present_add(
            read_by(table, front, true, value),
            pieces(true, value(row)),
        );
        let held = held_in(s, cols, rows_at(table, front), of);
        lemma_numbers_add(held, values_of(v));
        lemma_doubled_add(numbers_in(held, false), numbers_in(values_of(v), false));
    } else {
        reveal(doubled);
        reveal(numbers_in);
        reveal(Seq::filter);
        assert(rows =~= Seq::empty());
        assert(Seq::<Value>::empty().map_values(double()) =~= Seq::empty());
    }
}

// ---- What it gives
/// Two numbers, one less the other, as a double.
pub(in crate::spl) open spec fn gap(high: Value, low: Value) -> Value {
    let ((a, b), (c, d)) = (fraction(high), fraction(low));
    real_value(a * d - c * b, b * d)
}

/// Whether a number is a double.
pub(in crate::spl) open spec fn is_double(x: Value) -> bool {
    double()(x) is Real && key(double()(x)) == key(x)
}

/// Whether a module can take the least of some numbers from the greatest: each is a double, and so
/// is what lies between two.
pub(in crate::spl) open spec fn range_fits(numbers: Seq<Value>) -> bool {
    &&& forall|i: int| 0 <= i < numbers.len() ==> is_double(#[trigger] numbers[i])
    &&& forall|i: int, j: int|
        0 <= i < numbers.len() && 0 <= j < numbers.len() ==> !(#[trigger] gap(
            numbers[i],
            numbers[j],
        ) is Missing)
}

/// Whether a value is the greatest of some numbers, or the least, as a double.
pub(in crate::spl) open spec fn end_given(numbers: Seq<Value>, greatest: bool, v: Value) -> bool {
    &&& v is Missing || v is Real
    &&& numbers.len() == 0 ==> v is Missing
    &&& numbers.len() > 0 && range_fits(numbers) ==> exists|i: int|
        0 <= i < numbers.len() && #[trigger] is_outer(numbers, i, greatest) && v == double()(
            numbers[i],
        )
}

/// The greatest double that a module finds is that of Splunk's greatest number.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_end(
    e: opentide_semantics::env::Env,
    a: means::Aggregate,
    items: Seq<Value>,
    numbers: Seq<Value>,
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
        crate::told::repeated::is_of(e, a, items, v),
        present(items) == doubled(numbers),
        are_numbers(numbers),
    ensures
        end_given(numbers, greatest, v),
{
    let held = present(items);
    let read = lemma_read(e, a, items, v);
    lemma_same_items(read, held);
    let all = numbers.map_values(double());
    let there = |v: Value| !(v is Missing);
    super::cells::lemma_same_filter(all, there, |v: Value| !(v is Missing));
    assert forall|i: int| 0 <= i < read.len() implies (#[trigger] read[i]) is Real by {
        assert(read.contains(read[i]));
        assert(held.contains(read[i]));
        let j = choose|j: int| 0 <= j < held.len() && held[j] == read[i];
        let k = lemma_came(all, j);
        assert(all[k] == double()(numbers[k]));
    }
    assert(are_numbers(read));
    if numbers.len() == 0 {
        assert(all =~= Seq::empty());
        reveal(Seq::filter);
        assert(held.len() == 0);
    }
    if read.len() > 0 {
        lemma_extreme(read, greatest);
        let k = choose|k: int| 0 <= k < read.len() && read[k] == v;
        assert(read[k] is Real);
    }
    if numbers.len() > 0 && range_fits(numbers) {
        assert forall|i: int| 0 <= i < all.len() implies there(#[trigger] all[i]) by {
            assert(is_double(numbers[i]));
        }
        super::counted_flow::lemma_all_kept(all, there);
        assert(held == all);
        assert(held.contains(v));
        let i = choose|i: int| 0 <= i < held.len() && held[i] == v;
        assert(is_outer(numbers, i, greatest)) by {
            assert forall|j: int| 0 <= j < numbers.len() implies if greatest {
                !(number_order(numbers[i], #[trigger] numbers[j]) is Before)
            } else {
                !(number_order(numbers[i], #[trigger] numbers[j]) is After)
            } by {
                assert(is_double(numbers[i]) && is_double(numbers[j]));
                assert(read.contains(held[j]));
                let k = choose|k: int| 0 <= k < read.len() && read[k] == held[j];
                assert(held[j] == double()(numbers[j]));
                assert(key(read[k]) == key(numbers[j]));
            }
        }
    }
}

/// How a number is written as a fraction whose lower part is that of every double.
proof fn lemma_as_key(x: Value) -> (k: int)
    requires
        x is Int || x is Real,
    ensures
        k > 0,
        fraction(x).1 > 0,
        fraction(x).1 * k == two_to(1074),
        key(x) == opentide_semantics::value::Key::Number(fraction(x).0 * k),
{
    lemma_two_to_above(1074);
    if x is Int {
        two_to(1074) as int
    } else {
        1
    }
}

/// One double less another, as a fraction.
proof fn lemma_less(x: u64, y: u64)
    ensures
        arithmetic(Operation::Subtract, Value::Real(x), Value::Real(y)) == real_value(
            scaled(x) * (two_to(1074) as int) + -1 * scaled(y) * (two_to(1074) as int),
            (two_to(1074) as int) * (two_to(1074) as int),
        ),
{
    hide(real_value);
    hide(two_to);
    hide(scaled);
    assert(operand(Value::Real(x)) == Some(Value::Real(x)));
    assert(operand(Value::Real(y)) == Some(Value::Real(y)));
}

/// Two fractions over one unit, one less the other.
proof fn lemma_over_one(a: int, b: int, p: int, c: int, d: int, q: int, unit: int)
    by (nonlinear_arith)
    requires
        b > 0,
        d > 0,
        p > 0,
        q > 0,
        unit == b * p,
        unit == d * q,
    ensures
        p * q > 0,
        b * d > 0,
        (a * p) * unit + -1 * (c * q) * unit == (p * q) * (a * d - c * b),
        unit * unit == (p * q) * (b * d),
{
}

/// One double less another is the double nearest to what lies between the two numbers.
#[verifier::spinoff_prover]
proof fn lemma_gap(high: Value, low: Value)
    requires
        high is Int || high is Real,
        low is Int || low is Real,
        is_double(high),
        is_double(low),
    ensures
        arithmetic(Operation::Subtract, double()(high), double()(low)) == gap(high, low),
        fraction(high).1 * fraction(low).1 > 0,
{
    hide(opentide_semantics::number::nearest);
    hide(two_to);
    hide(scaled);
    hide(arithmetic);
    let (p, q) = (lemma_as_key(high), lemma_as_key(low));
    lemma_as_key(double()(high));
    lemma_as_key(double()(low));
    lemma_gap_of(high, low, double()(high)->Real_0, double()(low)->Real_0, p, q);
}

/// The same, of two doubles that are so many times the units of the numbers.
#[verifier::spinoff_prover]
proof fn lemma_gap_of(high: Value, low: Value, x: u64, y: u64, p: int, q: int)
    requires
        p > 0 && q > 0,
        fraction(high).1 > 0 && fraction(low).1 > 0,
        fraction(high).1 * p == two_to(1074),
        fraction(low).1 * q == two_to(1074),
        scaled(x) == fraction(high).0 * p,
        scaled(y) == fraction(low).0 * q,
    ensures
        arithmetic(Operation::Subtract, Value::Real(x), Value::Real(y)) == gap(high, low),
        fraction(high).1 * fraction(low).1 > 0,
{
    hide(opentide_semantics::number::nearest);
    hide(two_to);
    hide(scaled);
    hide(arithmetic);
    hide(fraction);
    let ((a, b), (c, d)) = (fraction(high), fraction(low));
    let unit = two_to(1074) as int;
    lemma_less(x, y);
    lemma_over_one(a, b, p, c, d, q, unit);
    super::expression::doubles::lemma_same_nearest(a * d - c * b, b * d, p * q);
}

/// The greatest double less the least is Splunk's `range`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_range(numbers: Seq<Value>, high: Value, low: Value)
    requires
        are_numbers(numbers),
        end_given(numbers, true, high),
        end_given(numbers, false, low),
    ensures
        ({
            let v = arithmetic(Operation::Subtract, high, low);
            &&& v is Missing || v is Real
            &&& one(v) == v
            &&& range_fits(numbers) ==> spread_over(numbers, v)
        }),
{
    hide(real_value);
    hide(two_to);
    hide(scaled);
    hide(range_fits);
    hide(is_outer);
    let v = arithmetic(Operation::Subtract, high, low);
    assert(v is Missing || v is Real) by {
        reveal(real_value);
    }
    if numbers.len() > 0 && range_fits(numbers) {
        let i = choose|i: int|
            0 <= i < numbers.len() && #[trigger] is_outer(numbers, i, true) && high == double()(
                numbers[i],
            );
        let j = choose|j: int|
            0 <= j < numbers.len() && #[trigger] is_outer(numbers, j, false) && low == double()(
                numbers[j],
            );
        reveal(range_fits);
        assert(is_double(numbers[i]) && is_double(numbers[j]));
        lemma_gap(numbers[i], numbers[j]);
        assert(!(gap(numbers[i], numbers[j]) is Missing));
        let ((a, b), (c, d)) = (fraction(numbers[i]), fraction(numbers[j]));
        assert(is_number(v, (a * d - c * b, b * d)));
    }
}

/// So is it of the same numbers in another order.
pub(in crate::spl) proof fn lemma_range_bag(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        range_fits(a) ==> range_fits(b),
        forall|v: Value| spread_over(a, v) ==> #[trigger] spread_over(b, v),
{
    hide(is_number);
    lemma_same_items(a, b);
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    if range_fits(a) {
        assert forall|i: int| 0 <= i < b.len() implies is_double(#[trigger] b[i]) by {
            let _ = lemma_found(a, b, i);
        }
        assert forall|i: int, j: int| 0 <= i < b.len() && 0 <= j < b.len() implies !(#[trigger] gap(
            b[i],
            b[j],
        ) is Missing) by {
            let (m, n) = (lemma_found(a, b, i), lemma_found(a, b, j));
            assert(!(gap(a[m], a[n]) is Missing));
        }
    }
    assert forall|v: Value| spread_over(a, v) implies #[trigger] spread_over(b, v) by {
        if a.len() > 0 {
            let (i, j) = choose|i: int, j: int|
                0 <= i < a.len() && 0 <= j < a.len() && #[trigger] is_outer(a, i, true)
                    && #[trigger] is_outer(a, j, false) && {
                    let ((x, y), (z, w)) = (fraction(a[i]), fraction(a[j]));
                    is_number(v, (x * w - z * y, y * w))
                };
            let (m, n) = (lemma_found(b, a, i), lemma_found(b, a, j));
            lemma_outer_found(a, b, i, m, true);
            lemma_outer_found(a, b, j, n, false);
        }
    }
}

/// Where an item of a list stands in another order of it.
proof fn lemma_found(a: Seq<Value>, b: Seq<Value>, i: int) -> (j: int)
    requires
        a.to_multiset() == b.to_multiset(),
        0 <= i < b.len(),
    ensures
        0 <= j < a.len() && a[j] == b[i],
{
    lemma_same_items(a, b);
    assert(b.contains(b[i]));
    assert(a.contains(b[i]));
    choose|j: int| 0 <= j < a.len() && a[j] == b[i]
}

/// The greatest of a list is that of its other orders.
proof fn lemma_outer_found(a: Seq<Value>, b: Seq<Value>, i: int, j: int, greatest: bool)
    requires
        a.to_multiset() == b.to_multiset(),
        0 <= i < a.len() && 0 <= j < b.len() && a[i] == b[j],
        is_outer(a, i, greatest),
    ensures
        is_outer(b, j, greatest),
{
    assert forall|k: int| 0 <= k < b.len() implies if greatest {
        !(number_order(b[j], #[trigger] b[k]) is Before)
    } else {
        !(number_order(b[j], #[trigger] b[k]) is After)
    } by {
        let n = lemma_found(a, b, k);
        assert(a[n] == b[k]);
    }
}

} // verus!

/// The numbers among the values of a field, each as a double.
#[verus_spec(r =>
    ensures
        forall|known: Column, w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v), is_held(known, v)]
            worth(w, of, at, v) && known.kind == kind && is_held(known, v) ==> worth(w, r, at, doubles(kind, v)),
)]
pub(super) fn all_doubles(of: Term, kind: Kind) -> Term {
    let read = amounts(of, kind);
    let it = Term::element("it");
    proof_decl! { let ghost (given, element) = (read, it); }
    let make = number(it);
    let r = mapped(read, "it", make);
    proof! {
        assert forall|known: Column, w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v), is_held(known, v)]
            worth(w, of, at, v) && known.kind == kind && is_held(known, v) implies worth(w, r, at, doubles(kind, v)) by {
            let u = amounts_of(kind, v);
            let f = double();
            assert(worth(w, given, at, u));
            assert forall|i: int| 0 <= i < listed(u).len() implies worth(w, make, at.element(0, "it"@, #[trigger] listed(u)[i]), f(listed(u)[i])) by {
                let x = listed(u)[i];
                let there = at.element(0, "it"@, x);
                assert(worth(w, element, there, x)) by {
                    assert forall|t: means::Term| #[trigger] says_term(element.formal(), t) implies gives(w, t, there, x) by {
                        lemma_plain_gives(w, t, there, x);
                    }
                }
            }
            lemma_mapped_worth(w, r, given, "it"@, make, at, u, f);
        }
    }
    r
}

verus! {

// ---- The `map` after the `group`
/// Whether these are the column that a `range` sets, its term, and the column that goes.
spec fn set_low(asks: Seq<Asked>, j: int, set: (String, Term), gone: String) -> bool {
    &&& set.0@ == meaning::column_of(asks[j].name)
    &&& gone@ == low_name(asks[j].name)
    &&& forall|x: means::Term| #[trigger]
        says_term(set.1.formal(), x) ==> takes_low(x, asks[j].name)
}

/// Whether a plan is a `group` with the `map` after it that its `range`s need.
pub(in crate::spl) open spec fn after_least(
    j: formal::Json,
    asks: Seq<Asked>,
    p: means::Plan,
) -> bool {
    says_plan(j, core(p)) && is_lowered(asks, p)
}

} // verus!

/// The column that has the least number of a `range` of this name, until the `map`.
#[verus_spec(r => ensures r@ == low_name(name@))]
pub(super) fn low_column(name: &str) -> String {
    let mut r = "$low:".to_owned();
    r.push_str(name);
    r
}

/// The greatest number less the least, as a term over the group's row.
#[verus_spec(r =>
    ensures
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> takes_low(x, name@),
)]
fn less(name: &str) -> Term {
    let (high, low) = (read_column(&own(name)), read_column(&low_column(name)));
    proof_decl! { let ghost (a, b) = (high, low); }
    let r = work(Work::Subtract, high, low);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies takes_low(x, name@) by {
            assert forall|w: World, here: Scope| #![trigger gives(w, x, here, lowered(here.row, name@))] gives(w, x, here, lowered(here.row, name@)) by {
                let (u, v) = (one(column_at(Value::Map(here.row), meaning::column_of(name@))), one(column_at(Value::Map(here.row), low_name(name@))));
                assert(two_worth(w, a, b, here, u, v));
                assert(worth(w, r, here, Work::Subtract.gives(u, v)));
            }
        }
    }
    r
}

/// The `group` with the `map` that makes each `range` of its greatest and its least number; the
/// `group` itself where none is asked.
#[verus_spec(r =>
    requires
        forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) ==> p is Group,
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> after_least(plan.formal(), asked_all(asks@), p),
)]
pub(super) fn less_the_least(plan: Plan, asks: &[Ask]) -> Plan {
    proof_decl! { let ghost all = asked_all(asks@); }
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut drop: Vec<String> = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            all == asked_all(asks@),
            set@.len() == ranges(all.take(j as int)).len(),
            drop@.len() == set@.len(),
            forall|m: int| 0 <= m < set@.len() ==> set_low(all, ranges(all.take(j as int))[m], #[trigger] set@[m], drop@[m]),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        proof! {
            assert(all.take(j + 1).drop_last() =~= all.take(j as int));
            assert(all.take(j + 1).last() == asks@[j as int].asked());
        }
        if matches!(asks[j].word, Word::Range) {
            set.push((own(&asks[j].name), less(&asks[j].name)));
            drop.push(low_column(&asks[j].name));
        }
        j += 1;
    }
    proof! { assert(all.take(j as int) =~= all); }
    if set.is_empty() {
        return plan;
    }
    proof_decl! { let ghost (given, first, gone) = (plan, set@, drop@); }
    let r = plan.replace(set, drop);
    proof! {
        super::mapped::lemma_maps_dropping(r.formal(), given.formal(), first, gone, Seq::empty());
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies after_least(given.formal(), all, p) by {
            lemma_ranges(all);
            assert(texts_of(gone) =~= low_names(all)) by {
                assert forall|m: int| 0 <= m < gone.len() implies gone[m]@ == #[trigger] low_names(all)[m] by {
                    assert(set_low(all, ranges(all)[m], first[m], gone[m]));
                }
            }
            let made = p->Map_set;
            assert forall|m: int| 0 <= m < made.len() implies (#[trigger] made[m]).0 == meaning::column_of(all[ranges(all)[m]].name)
                && takes_low(made[m].1, all[ranges(all)[m]].name) by {
                assert(set_low(all, ranges(all)[m], first[m], gone[m]));
                assert(says_term(super::mapped::sets(first)[m].1, made[m].1));
            }
        }
    }
    r
}
