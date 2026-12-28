//! The proof that the rows of the two windows have the numbers of their hits: what a row has in
//! the columns that are set, what each aggregate gives over its frame, and which rows a frame has.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Env;
use opentide_semantics::function::{different, present};
use opentide_semantics::module as means;
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
use opentide_semantics::value::{
    Order, Record, Text, Value, below, column, holds, in_order, key, keys, one, over, place, texts,
    value_at, with,
};
use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

use super::super::super::correlated::{
    Hit, Rules, alike, as_a_number, as_counted, as_key, between, choice, element, elements,
    fields_of, numbers, percent, under, value_below,
};
use super::super::says::seen;
use super::can_count;
use super::rows::{
    Count, How, Says, column_names, count_name, decimal, digit, fixed_name, plan_of, read_of,
};
use opentide_semantics::kept_columns::{lemma_listed, lemma_over, lemma_with};

/// The names of columns, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- the columns of a row ----
/// A column set in a row keeps its names in order.
pub proof fn lemma_in_order_with(r: Record, name: Text, v: Value)
    requires
        in_order(r),
    ensures
        in_order(with(r, name, v)),
    decreases r.len(),
{
    let out = with(r, name, v);
    if r.len() > 0 {
        let rest = r.drop_last();
        let last = r.last();
        lemma_texts(last.0, name);
        match texts(last.0, name) {
            Order::Before => {
                assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                    (#[trigger] out[i]).0,
                    (#[trigger] out[k]).0,
                ) is Before by {
                    if k == r.len() && i < r.len() - 1 {
                        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                        lemma_texts_go_on(r[i].0, last.0, name);
                    }
                }
            },
            Order::Tied => {
                assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                    (#[trigger] out[i]).0,
                    (#[trigger] out[k]).0,
                ) is Before by {
                    assert(out[i] == r[i]);
                    if k < rest.len() {
                        assert(out[k] == r[k]);
                    } else {
                        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                    }
                }
            },
            Order::After => {
                assert(in_order(rest)) by {
                    assert forall|i: int, k: int| 0 <= i < k < rest.len() implies texts(
                        (#[trigger] rest[i]).0,
                        (#[trigger] rest[k]).0,
                    ) is Before by {
                        assert(rest[i] == r[i] && rest[k] == r[k]);
                    }
                }
                lemma_in_order_with(rest, name, v);
                let inner = with(rest, name, v);
                assert(out == inner.push(last));
                assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                    (#[trigger] out[i]).0,
                    (#[trigger] out[k]).0,
                ) is Before by {
                    if k == inner.len() {
                        let c = inner[i].0;
                        assert(out[i] == inner[i]);
                        lemma_listed(inner, c);
                        lemma_with(rest, name, v, c);
                        if c != name {
                            lemma_listed(rest, c);
                            let q = choose|q: int|
                                0 <= q < rest.len() && (#[trigger] rest[q]).0 == c;
                            assert(rest[q] == r[q]);
                            assert(texts(r[q].0, r[r.len() - 1].0) is Before);
                        }
                    } else {
                        assert(out[i] == inner[i] && out[k] == inner[k]);
                    }
                }
            },
        }
    }
}

/// And so do several.
pub proof fn lemma_in_order_over(r: Record, cols: Record)
    requires
        in_order(r),
    ensures
        in_order(over(r, cols)),
    decreases cols.len(),
{
    if cols.len() > 0 {
        lemma_in_order_over(r, cols.drop_last());
        lemma_in_order_with(over(r, cols.drop_last()), cols.last().0, cols.last().1);
    }
}

/// Where a name is, there it stands.
proof fn lemma_place_in(r: Record, name: Text)
    ensures
        place(r, name) < r.len(),
        place(r, name) >= 0 ==> r[place(r, name)].0 == name,
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_place_in(r.drop_last(), name);
    }
}

/// Where no name stands twice, each is where it stands.
proof fn lemma_place_once(r: Record, k: int)
    requires
        0 <= k < r.len(),
        forall|i: int, n: int| 0 <= i < n < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[n]).0,
    ensures
        place(r, r[k].0) == k,
    decreases r.len(),
{
    if k < r.len() - 1 {
        assert(r[k].0 != r[r.len() - 1].0);
        let rest = r.drop_last();
        assert(rest[k] == r[k]);
        assert forall|i: int, n: int| 0 <= i < n < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[n]).0 by {
            assert(rest[i] == r[i] && rest[n] == r[n]);
        }
        lemma_place_once(rest, k);
    }
}

/// A column that is set is read as it was set.
pub proof fn lemma_seen_new(r: Record, cols: Record, k: int)
    requires
        0 <= k < cols.len(),
        forall|i: int, n: int|
            0 <= i < n < cols.len() ==> (#[trigger] cols[i]).0 != (#[trigger] cols[n]).0,
    ensures
        seen(over(r, cols), cols[k].0) == one(cols[k].1),
{
    let name = cols[k].0;
    lemma_listed(cols, name);
    lemma_over(r, cols, name);
    lemma_place_once(cols, k);
    assert(holds(cols, name));
    assert(value_at(cols, name) == cols[k].1);
    reveal(column);
}

/// Whether two rows have the same under every start of a name.
spec fn alike_under(a: Record, b: Record, name: Text) -> bool {
    forall|at: int|
        0 <= at <= name.len() ==> holds(a, #[trigger] name.take(at)) == holds(b, name.take(at))
            && value_at(a, name.take(at)) == value_at(b, name.take(at))
}

/// Then they have the same below the name.
proof fn lemma_below(a: Record, b: Record, name: Text, most: nat)
    requires
        alike_under(a, b, name),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    reveal(column);
    if most <= 1 || most > name.len() {
    } else {
        let at = most - 1;
        let start = name.take(at);
        assert(holds(a, start) == holds(b, start) && value_at(a, start) == value_at(b, start));
        lemma_place_in(a, start);
        lemma_place_in(b, start);
        lemma_below(a, b, name, at as nat);
    }
}

/// A column whose name none of the new ones starts is read as before.
pub proof fn lemma_seen_kept(r: Record, cols: Record, name: Text)
    requires
        forall|i: int| 0 <= i < cols.len() ==> !(#[trigger] cols[i]).0.is_prefix_of(name),
    ensures
        seen(over(r, cols), name) == seen(r, name),
{
    let all = over(r, cols);
    assert(alike_under(all, r, name)) by {
        assert forall|at: int| 0 <= at <= name.len() implies holds(all, #[trigger] name.take(at))
            == holds(r, name.take(at)) && value_at(all, name.take(at)) == value_at(
            r,
            name.take(at),
        ) by {
            let start = name.take(at);
            lemma_over(r, cols, start);
            lemma_listed(cols, start);
            if holds(cols, start) {
                let i = choose|i: int| 0 <= i < cols.len() && (#[trigger] cols[i]).0 == start;
                assert(start.is_prefix_of(name)) by {
                    assert(start =~= name.subrange(0, start.len() as int));
                }
                assert(cols[i].0.is_prefix_of(name));
            }
        }
    }
    assert(name.take(name.len() as int) =~= name);
    lemma_below(all, r, name, name.len());
    reveal(column);
}

// ---- the names of the columns ----
/// Whether a name is one that a node here gives a column of its own.
pub open spec fn fresh(name: Text) -> bool {
    &&& name.len() > 7
    &&& name.take(7) == "sigma::"@
    &&& name[7] == 'c' || name[7] == 'f' || name[7] == 'l'
}

/// Whether no such name is it or starts it.
pub open spec fn kept(name: Text) -> bool {
    forall|f: Text| #[trigger] fresh(f) ==> !f.is_prefix_of(name)
}

/// A name that does not look like one is kept.
pub proof fn lemma_kept(name: Text)
    requires
        name.len() <= 7 || name[0] != 's' || name[7] != 'c' && name[7] != 'f' && name[7] != 'l',
    ensures
        kept(name),
{
    assert forall|f: Text| #[trigger] fresh(f) implies !f.is_prefix_of(name) by {
        if f.is_prefix_of(name) {
            letters!["sigma::"];
            assert(f.take(7)[0] == 's');
            assert(f =~= name.subrange(0, f.len() as int));
            assert(f[0] == name[0]);
            assert(f[7] == name[7]);
        }
    }
}

/// So is a name of a field.
pub proof fn lemma_kept_field(name: Text)
    requires
        !"sigma::"@.is_prefix_of(name),
    ensures
        kept(name),
{
    assert forall|f: Text| #[trigger] fresh(f) implies !f.is_prefix_of(name) by {
        if f.is_prefix_of(name) {
            letters!["sigma::"];
            assert(f =~= name.subrange(0, f.len() as int));
            assert("sigma::"@ =~= name.subrange(0, 7)) by {
                assert forall|i: int| 0 <= i < 7 implies "sigma::"@[i] == #[trigger] name[i] by {
                    assert(f.take(7)[i] == f[i]);
                }
            }
        }
    }
}

/// The columns of the keys and of the values, of the rule and of the time, and those of an event.
pub proof fn lemma_kept_own(field: Text)
    ensures
        kept("sigma::by::"@ + field),
        kept("sigma::value::"@ + field),
        kept("sigma::rule"@),
        kept("sigma::time"@),
        kept("$time"@),
        kept("$id"@),
{
    letters!["sigma::by::" "sigma::value::" "sigma::rule" "sigma::time" "$time" "$id"];
    lemma_kept("sigma::by::"@ + field);
    lemma_kept("sigma::value::"@ + field);
    lemma_kept("sigma::rule"@);
    lemma_kept("sigma::time"@);
    lemma_kept("$time"@);
    lemma_kept("$id"@);
}

/// The new names look new.
pub proof fn lemma_fresh_names(n: int)
    ensures
        fresh(count_name(n)),
        fresh(fixed_name(n)),
        fresh("sigma::first"@),
        fresh("sigma::first::fixed"@),
        fresh("sigma::last"@),
{
    letters![
        "sigma::" "sigma::count::" "::fixed" "sigma::first" "sigma::first::fixed" "sigma::last"
    ];
    assert(count_name(n).take(7) =~= "sigma::"@);
    assert(fixed_name(n).take(7) =~= "sigma::"@);
    assert("sigma::first"@.take(7) =~= "sigma::"@);
    assert("sigma::first::fixed"@.take(7) =~= "sigma::"@);
    assert("sigma::last"@.take(7) =~= "sigma::"@);
}

/// A number is written in digits.
proof fn lemma_digits(n: nat)
    ensures
        decimal(n).len() > 0,
        forall|i: int| 0 <= i < decimal(n).len() ==> '0' <= #[trigger] decimal(n)[i] <= '9',
    decreases n,
{
    if n >= 10 {
        lemma_digits(n / 10);
        assert('0' <= digit(n % 10) <= '9');
    } else {
        assert('0' <= digit(n) <= '9');
    }
}

/// Two numbers are written differently.
proof fn lemma_decimal_once(a: nat, b: nat)
    requires
        decimal(a) == decimal(b),
    ensures
        a == b,
    decreases a,
{
    lemma_digits(a / 10);
    lemma_digits(b / 10);
    if a < 10 && b < 10 {
        assert(decimal(a)[0] == digit(a) && decimal(b)[0] == digit(b));
    } else if a >= 10 && b >= 10 {
        let n = decimal(a).len() - 1;
        assert(decimal(a)[n] == digit(a % 10) && decimal(b)[n] == digit(b % 10));
        assert(decimal(a / 10) =~= decimal(a).drop_last());
        assert(decimal(b / 10) =~= decimal(b).drop_last());
        lemma_decimal_once(a / 10, b / 10);
    } else if a < 10 {
        assert(decimal(a).len() == 1 && decimal(b).len() > 1);
    } else {
        assert(decimal(b).len() == 1 && decimal(a).len() > 1);
    }
}

/// No two of the columns of the counts have one name, and none of a grid starts one of them.
pub proof fn lemma_names_once(a: nat, b: nat)
    ensures
        count_name(a as int) == count_name(b as int) ==> a == b,
        fixed_name(a as int) == fixed_name(b as int) ==> a == b,
        !fixed_name(a as int).is_prefix_of(count_name(b as int)),
{
    letters!["sigma::count::" "::fixed"];
    let head = "sigma::count::"@;
    if count_name(a as int) == count_name(b as int) {
        assert(decimal(a) =~= count_name(a as int).skip(head.len() as int));
        assert(decimal(b) =~= count_name(b as int).skip(head.len() as int));
        lemma_decimal_once(a, b);
    }
    if fixed_name(a as int) == fixed_name(b as int) {
        assert(count_name(a as int) =~= fixed_name(a as int).take(fixed_name(a as int).len() - 7));
        assert(count_name(b as int) =~= fixed_name(b as int).take(fixed_name(b as int).len() - 7));
        assert(decimal(a) =~= count_name(a as int).skip(head.len() as int));
        assert(decimal(b) =~= count_name(b as int).skip(head.len() as int));
        lemma_decimal_once(a, b);
    }
    if fixed_name(a as int).is_prefix_of(count_name(b as int)) {
        let at = head.len() + decimal(a).len() as int;
        assert(fixed_name(a as int) =~= count_name(b as int).subrange(
            0,
            fixed_name(a as int).len() as int,
        ));
        assert(fixed_name(a as int)[at] == ':');
        assert(count_name(b as int)[at] == decimal(b)[at - head.len()]);
        lemma_digits(b);
    }
}

// ---- what an aggregate gives ----
/// What a count gives of the values that the rows of a frame have.
pub open spec fn counted_value(e: Env, how: How, every: Seq<Value>) -> Value {
    let v = opentide_semantics::function::present(every);
    match how {
        How::Distinct => Value::Int(opentide_semantics::function::different(v).len() as int),
        How::Sum => if v.len() == 0 {
            Value::Missing
        } else {
            opentide_semantics::aggregate::total(v)
        },
        How::Avg => if v.len() == 0 {
            Value::Missing
        } else {
            opentide_semantics::aggregate::mean(v)
        },
        How::Percentile(p) => if v.len() == 0 {
            Value::Missing
        } else {
            value_below(e, v, p)
        },
        How::Min => if v.len() == 0 {
            Value::Missing
        } else {
            opentide_semantics::function::extreme(v, false)
        },
    }
}

/// Whether an aggregate that is read is one that counts so.
pub open spec fn reads_as(e: Env, a: means::Aggregate, how: How) -> bool {
    &&& a.condition is None
    &&& !a.each
    &&& a.order is None
    &&& a.estimate is None
    &&& match how {
        How::Distinct => a.agg is Distinct,
        How::Sum => a.agg is Sum && a.empty == Some(Value::Missing),
        How::Avg => a.agg is Avg && a.empty == Some(Value::Missing),
        How::Percentile(p) => a.agg matches means::Agg::Percentile(n, m) && n == Value::Int(p)
            && opentide_semantics::env::taken(e, m) == between(e),
        How::Min => a.agg is Min && a.empty == Some(Value::Missing),
    }
}

/// Whether a value is a number or none.
pub open spec fn plain_number(v: Value) -> bool {
    v is Int || v is Real || v is Missing
}

/// Those of some values that are there are some of them.
proof fn lemma_present_of(of: Seq<Value>, p: spec_fn(Value) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> p(#[trigger] of[i]),
    ensures
        ({
            let there = opentide_semantics::function::present(of);
            forall|i: int| 0 <= i < there.len() ==> p(#[trigger] there[i]) && !(there[i] is Missing)
        }),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies p(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_present_of(rest, p);
        assert(p(of[of.len() - 1]));
    }
}

/// Where each is there, those that are there are all.
pub proof fn lemma_present_all(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is Missing),
    ensures
        opentide_semantics::function::present(of) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !((#[trigger] rest[i]) is Missing) by {
            assert(rest[i] == of[i]);
        }
        lemma_present_all(rest);
        assert(!(of[of.len() - 1] is Missing));
        assert(rest.push(of.last()) =~= of);
    } else {
        assert(opentide_semantics::function::present(of) =~= of);
    }
}

/// An aggregate gives of the rows what its count does.
pub proof fn lemma_aggregated(e: Env, a: means::Aggregate, how: How, every: Seq<Value>)
    requires
        reads_as(e, a, how),
        how is Sum || how is Avg || how is Percentile ==> forall|i: int|
            0 <= i < every.len() ==> plain_number(#[trigger] every[i]),
    ensures
        opentide_semantics::aggregate::aggregated(
            e,
            a,
            every,
            opentide_semantics::function::present(every),
        ) == counted_value(e, how, every),
{
    let read = opentide_semantics::function::present(every);
    if how is Sum || how is Avg || how is Percentile {
        lemma_present_of(every, |v: Value| plain_number(v));
        let mapped = read.map_values(
            |v: Value|
                match opentide_semantics::number::operand(v) {
                    Some(v) => v,
                    None => Value::Missing,
                },
        );
        assert(mapped =~= read);
        lemma_present_all(read);
    }
    if let How::Percentile(p) = how {
        let ours = |x: Value, y: Value| keys(key(x), key(y));
        assert(value_below(e, read, p) == opentide_semantics::aggregate::percentile(
            opentide_semantics::function::sorted(read, ours),
            Value::Int(p),
            between(e),
        ));
    }
}

/// One item put among others is one more.
proof fn lemma_placed(of: Seq<Value>, x: Value, by: spec_fn(Value, Value) -> Order)
    ensures
        opentide_semantics::function::placed(of, x, by).len() == of.len() + 1,
        (forall|i: int| 0 <= i < of.len() ==> plain_number(#[trigger] of[i])) && plain_number(x)
            ==> forall|i: int|
            0 <= i <= of.len() ==> plain_number(
                #[trigger] opentide_semantics::function::placed(of, x, by)[i],
            ),
    decreases of.len(),
{
    if of.len() > 0 && by(of.last(), x) is After {
        let rest = of.drop_last();
        lemma_placed(rest, x, by);
        if (forall|i: int| 0 <= i < of.len() ==> plain_number(#[trigger] of[i])) && plain_number(
            x,
        ) {
            assert forall|i: int| 0 <= i < rest.len() implies plain_number(#[trigger] rest[i]) by {
                assert(rest[i] == of[i]);
            }
            assert(plain_number(of[of.len() - 1]));
        }
    }
}

/// Sorted, numbers are as many numbers.
proof fn lemma_sorted(of: Seq<Value>, by: spec_fn(Value, Value) -> Order)
    requires
        forall|i: int| 0 <= i < of.len() ==> plain_number(#[trigger] of[i]),
    ensures
        opentide_semantics::function::sorted(of, by).len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> plain_number(
                #[trigger] opentide_semantics::function::sorted(of, by)[i],
            ),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies plain_number(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_sorted(rest, by);
        assert(plain_number(of[of.len() - 1]));
        lemma_placed(opentide_semantics::function::sorted(rest, by), of.last(), by);
    }
}

/// What is counted of numbers is a number, or none.
pub proof fn lemma_a_number(e: Env, how: How, every: Seq<Value>)
    requires
        !(how is Min),
        !(how is Distinct) ==> forall|i: int|
            0 <= i < every.len() ==> plain_number(#[trigger] every[i]),
    ensures
        plain_number(counted_value(e, how, every)),
{
    let v = opentide_semantics::function::present(every);
    if !(how is Distinct) && v.len() > 0 {
        lemma_present_of(every, |v: Value| plain_number(v));
        assert(opentide_semantics::aggregate::sort_of(v) is Ints
            || opentide_semantics::aggregate::sort_of(v) is Reals) by {
            assert forall|i: int| 0 <= i < v.len() implies !opentide_semantics::number::clocked(
                #[trigger] v[i],
            ) by {
                assert(plain_number(v[i]));
            }
        }
        if let How::Percentile(p) = how {
            let by = |x: Value, y: Value| keys(key(x), key(y));
            lemma_sorted(v, by);
            let items = opentide_semantics::function::sorted(v, by);
            assert forall|i: int| 0 <= i < items.len() implies !opentide_semantics::number::clocked(
                #[trigger] items[i],
            ) by {
                assert(plain_number(items[i]));
            }
            assert(opentide_semantics::aggregate::sort_of(items) is Ints
                || opentide_semantics::aggregate::sort_of(items) is Reals);
        }
    }
}

/// The least of some times is one of them, and no other is before it.
pub proof fn lemma_first_of(of: Seq<Value>)
    requires
        of.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Time,
    ensures
        ({
            let least = opentide_semantics::function::extreme(of, false);
            &&& exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == least
            &&& forall|i: int|
                0 <= i < of.len() ==> ((#[trigger] of[i]) matches Value::Time(t)
                    && least matches Value::Time(first) && first <= t)
        }),
    decreases of.len(),
{
    let least = opentide_semantics::function::extreme(of, false);
    if of.len() == 1 {
        assert(of[0] == least);
    } else {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]) is Time by {
            assert(rest[i] == of[i]);
        }
        lemma_first_of(rest);
        let best = opentide_semantics::function::extreme(rest, false);
        assert(of[of.len() - 1] is Time);
        let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == best;
        assert(of[i] == best);
        assert(least == of[i] || least == of[of.len() - 1]);
        assert forall|n: int| 0 <= n < of.len() implies ((#[trigger] of[n]) matches Value::Time(t)
            && least matches Value::Time(first) && first <= t) by {
            if n < rest.len() {
                assert(rest[n] == of[n]);
            }
        }
    }
}

// ---- the numbers of a hit ----
/// A value as a number is a number, or none.
pub proof fn lemma_as_a_number(e: Env, v: Value)
    ensures
        plain_number(as_a_number(e, v)),
{
}

/// The different ones of some values are among them.
proof fn lemma_different_among(items: Seq<Value>, k: int)
    requires
        0 <= k < different(items).len(),
    ensures
        items.contains(different(items)[k]),
    decreases items.len(),
{
    if items.len() > 0 {
        let less = items.drop_last();
        let before = different(less);
        if k < before.len() {
            lemma_different_among(less, k);
            let i = choose|i: int| 0 <= i < less.len() && less[i] == before[k];
            assert(items[i] == before[k]);
        } else {
            assert(items[items.len() - 1] == items.last());
        }
    }
}

/// A key or a counted value is a text, or none.
pub proof fn lemma_element_text(e: Env, v: Value, k: int)
    ensures
        element(elements(e, v), k) is Str || element(elements(e, v), k) is Missing,
        one(element(elements(e, v), k)) == element(elements(e, v), k),
{
    let all = elements(e, v);
    if 0 <= k < all.len() {
        let there = |x: Value| !(x is Missing);
        if let Value::List(items) = one(v) {
            let texts = items.map_values(|x: Value| alike(e, x));
            lemma_different_among(present(texts), k);
            let x = all[k];
            assert(present(texts).contains(x));
            texts.lemma_filter_contains_rev(there, x);
            let i = choose|i: int| 0 <= i < texts.len() && texts[i] == x;
            assert(texts[i] == alike(e, items[i]));
        } else {
            let texts = seq![alike(e, v)];
            assert(present(texts).contains(all[k]));
            texts.lemma_filter_contains_rev(there, all[k]);
        }
    }
}

/// So is what a hit has as a key.
pub proof fn lemma_key_text(e: Env, rules: Rules, of: Correlation, name: Word, hit: Hit)
    ensures
        as_key(e, rules, of, name, hit) is Str || as_key(e, rules, of, name, hit) is Missing,
        one(as_key(e, rules, of, name, hit)) == as_key(e, rules, of, name, hit),
{
    lemma_element_text(e, under(e, rules, of, name, hit), (hit.key)(name.text@));
}

/// And as a value that is counted.
pub proof fn lemma_counted_text(e: Env, rules: Rules, of: Correlation, name: Word, hit: Hit)
    ensures
        as_counted(e, rules, of, name, hit) is Str || as_counted(
            e,
            rules,
            of,
            name,
            hit,
        ) is Missing,
        one(as_counted(e, rules, of, name, hit)) == as_counted(e, rules, of, name, hit),
{
    lemma_element_text(e, under(e, rules, of, name, hit), (hit.counted)(name.text@));
}

} // verus!
