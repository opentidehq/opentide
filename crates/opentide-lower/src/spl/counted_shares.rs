//! What `perc50`, `p95` say of the numbers that they read.
//!
//! What is proved: a percentile of a whole number of percent, from 1 to 99, of at most 100 values
//! is Splunk's, which lies on the line between the two values around its place ([`lemma_share`]).
//! The module's word for it is an estimate past 100 values, and what an engine estimates of a
//! number is a number ([`estimates_numbers`]): that is a premise about the engine.
//!
//! Left out, by name: one of more than 100 values, or of values where a whole number is past 2^53
//! ([`few_enough`]), and one that is no whole number of percent, as `perc99.9`. A number with a
//! blank before or after it does not count, as on Splunk (`unblanked`).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{
    aggregate, aggregated, exact, own_scope, percentile, percentile_at, rows_in, sort_of, summed,
    values_in_turn,
};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope, Site, Table as Tuples};
use opentide_semantics::function::{present, sorted};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, agg as meant_agg};
use opentide_semantics::module as means;
use opentide_semantics::number::{down, fraction, nearest, nearest_size, real_value};
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, key, keys, one, scaled, turned, two_to,
};
use opentide_semantics::words::Method;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::counted_amounts::small_numbers;
use super::counted_flow::is_ask;
use super::counted_gives::{lemma_present_bag, lemma_same_items};
use super::counted_sums::{
    are_bare, are_numbers, are_unclocked, is_bare, lemma_numbers_bag, lemma_numbers_in,
    lemma_still, lemma_summed_are, lemma_summed_numbers,
};
use super::counted_tests::Source;
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::unblanked;
use super::meaning::stages::statistics::{
    Asked, Function, exact_until, in_size, known_read, numbers_in, same_number,
};
use crate::form::Value as _;
use crate::form::{Agg, Term};
use crate::made::nodes::{aggregate_json, lemma_agg, lemma_aggregate_says, says_aggregate};
use crate::made::{lemma_absent, lemma_there, put_in};
use crate::told::doubles::{lemma_scaled, lemma_small, lemma_two_to_above, size_of};
use crate::told::gives;
use crate::told::repeated::{all_in, lemma_sorted_bag, lemma_values_read, read_of as read_by};
use crate::told::rows::{lemma_key_chain, lemma_key_turn, within};

/// The names, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What is asked
/// Whether an aggregate is a percentile of a field whose values are no times.
pub(in crate::spl) open spec fn is_shared(cols: Layout, a: Asked) -> bool {
    a.function is Percentile && a.of is Field && !(known_read(cols, a.of).kind is Time)
}

/// Whether there are as few values as a percentile is exact of.
pub(in crate::spl) open spec fn few_enough(items: Seq<Value>) -> bool {
    items.len() <= exact_until() && small_numbers(items)
}

/// Whether what an engine estimates of a number is a number, and of nothing nothing.
pub(in crate::spl) open spec fn estimates_numbers(e: Env) -> bool {
    forall|at: Site, v: Value|
        {
            let given = #[trigger] (e.estimates)(at, v);
            &&& v is Int || v is Real ==> given is Int || given is Real
            &&& v is Missing ==> given is Missing
        }
}

/// Whether an aggregate of the module is that percentile.
pub(in crate::spl) open spec fn as_share(f: Function, a: means::Aggregate) -> bool {
    &&& f matches Function::Percentile(q) && a.agg matches means::Agg::Percentile(
        Value::Int(n),
        method,
    ) && 0 < n < 100 && q == real_value(n, 1) && method == means::Choice::Set(Method::Linear)
    &&& a.estimate == Some(
        means::Estimate { exact_up_to: Some(exact_until()), rank_within: None, low: None },
    )
    &&& a.order is None && a.condition is None
}

/// What a percentile may give of some values, of which there are few enough.
pub(in crate::spl) open spec fn share_given(f: Function, held: Seq<Value>, v: Value) -> bool {
    let numbers = numbers_in(held.filter(unblanked()), false);
    if numbers.len() == 0 {
        v is Missing
    } else {
        f matches Function::Percentile(p) && exists|sorted: Seq<Value>| #[trigger]
            in_size(numbers, sorted) && same_number(
                v,
                percentile_at(sorted, fraction(p), Method::Linear),
            )
    }
}

// ---- A whole number of percent
/// A small whole number is a double, which is that number.
#[verifier::spinoff_prover]
proof fn lemma_whole_share(n: int)
    requires
        0 < n < 100,
    ensures
        real_value(n, 1) is Real,
        fraction(real_value(n, 1)) == (two_to(1074) * n, two_to(1074) as int),
        two_to(1074) > 0,
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    lemma_two_to_above(1074);
    lemma_small(n as nat);
    let size = nearest_size(n as nat, 1);
    assert(nearest(n, 1) == Some(size as u64));
    lemma_scaled(size as u64);
    assert(n * two_to(1074) == two_to(1074) * n) by (nonlinear_arith);
}

/// Two shares are two numbers.
pub(in crate::spl) proof fn lemma_two_shares(n: int, m: int)
    requires
        0 < n < m < 100 || 0 < m < n < 100,
    ensures
        real_value(n, 1) != real_value(m, 1),
{
    lemma_whole_share(n);
    lemma_whole_share(m);
    let unit = two_to(1074);
    assert(unit * n != unit * m) by (nonlinear_arith)
        requires
            unit > 0,
            n != m,
    ;
}

/// The place of a percentile is the same where its share is written as an equal fraction.
#[verifier::spinoff_prover]
proof fn lemma_same_place(n: int, many: int, k: int)
    requires
        0 <= n,
        1 <= many,
        k > 0,
    ensures
        (k * n) * (many - 1) == k * (n * (many - 1)),
        100 * k == k * 100,
        down((k * n) * (many - 1), 100 * k) == down(n * (many - 1), 100),
{
    let x = n * (many - 1);
    assert(x >= 0) by (nonlinear_arith)
        requires
            x == n * (many - 1),
            0 <= n,
            1 <= many,
    ;
    assert((k * n) * (many - 1) == k * x) by (nonlinear_arith)
        requires
            x == n * (many - 1),
    ;
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_quotient(k, x, 100);
}

/// A percentile is the same where its share is written as an equal fraction.
#[verifier::spinoff_prover]
proof fn lemma_same_share(items: Seq<Value>, n: int, k: int)
    requires
        are_numbers(items),
        items.len() > 0,
        0 <= n,
        k > 0,
    ensures
        percentile_at(items, (k * n, k), Method::Linear) == percentile_at(
            items,
            (n, 1),
            Method::Linear,
        ),
{
    hide(real_value);
    hide(fraction);
    hide(down);
    let many = items.len() as int;
    lemma_same_place(n, many, k);
    assert(sort_of(items) is Ints || sort_of(items) is Reals);
    let (x, y) = (n * (many - 1), 100int);
    let low = down(x, y);
    let high = if low + 1 < many {
        low + 1
    } else {
        low
    };
    let ((a, b), (g, h)) = (fraction(items[low]), fraction(items[high]));
    let part = x - low * y;
    let (top, under) = (a * h * y + (g * b - a * h) * part, b * h * y);
    let (more, below) = (
        a * h * (k * y) + (g * b - a * h) * (k * x - low * (k * y)),
        b * h * (k * y),
    );
    assert(k * x - low * (k * y) == k * part) by (nonlinear_arith)
        requires
            part == x - low * y,
    ;
    assert(a * h * (k * y) == k * (a * h * y)) by (nonlinear_arith);
    assert((g * b - a * h) * (k * part) == k * ((g * b - a * h) * part)) by (nonlinear_arith);
    assert(more == k * top) by (nonlinear_arith)
        requires
            more == k * (a * h * y) + k * ((g * b - a * h) * part),
            top == a * h * y + (g * b - a * h) * part,
    ;
    assert(below == k * under) by (nonlinear_arith)
        requires
            below == b * h * (k * y),
            under == b * h * y,
    ;
    assert(real_value(more, below) == real_value(top, under)) by {
        reveal(real_value);
        assert(b > 0 && h > 0) by {
            reveal(fraction);
            lemma_two_to_above(1074);
        }
        assert(under > 0) by (nonlinear_arith)
            requires
                under == b * h * y,
                b > 0,
                h > 0,
                y == 100,
        ;
        super::expression::doubles::lemma_same_nearest(top, under, k);
    }
}

// ---- In order
/// How numbers stand.
spec fn by_size() -> spec_fn(Value, Value) -> Order {
    |x: Value, y: Value| keys(key(x), key(y))
}

/// The numbers that the module sorts are in order.
#[verifier::spinoff_prover]
proof fn lemma_in_size(sums: Seq<Value>, numbers: Seq<Value>)
    requires
        sums.to_multiset() == numbers.to_multiset(),
    ensures
        in_size(numbers, sorted(sums, by_size())),
        sorted(sums, by_size()).len() == sums.len(),
{
    hide(keys);
    let by = by_size();
    assert forall|a: Value, b: Value| #[trigger] by(b, a) == turned(by(a, b)) by {
        lemma_key_turn(key(a), key(b));
    }
    assert forall|a: Value, b: Value, c: Value|
        !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) implies !(by(
        a,
        c,
    ) is After) by {
        lemma_key_chain(key(a), key(b), key(c));
    }
    lemma_sorted_bag(sums, by);
    lemma_same_items(sorted(sums, by), sums);
    let out = sorted(sums, by);
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies !(
    super::meaning::stages::statistics::number_order(
        #[trigger] out[i],
        #[trigger] out[j],
    ) is After) by {
        assert(!(by(out[i], out[j]) is After));
    }
}

/// The percentile that the module has of what it read, in any order.
#[verifier::spinoff_prover]
proof fn lemma_exact_share(
    e: Env,
    a: means::Aggregate,
    f: Function,
    every: Seq<Value>,
    held: Seq<Value>,
)
    requires
        as_share(f, a),
        are_unclocked(present(every)),
    ensures
        ({
            let v = aggregated(e, a, every, present(every));
            &&& v is Missing || v is Real
            &&& are_bare(present(every)) && numbers_in(present(every), false).to_multiset()
                == numbers_in(held.filter(unblanked()), false).to_multiset() ==> share_given(
                f,
                held,
                v,
            )
        }),
{
    hide(percentile_at);
    hide(fraction);
    hide(real_value);
    hide(keys);
    let read = present(every);
    let sums = summed(read);
    lemma_summed_are(read);
    let n = a.agg->Percentile_0->Int_0;
    let by = by_size();
    assert(sorted(sums, |x: Value, y: Value| keys(key(x), key(y))) == sorted(sums, by)) by {
        assert((|x: Value, y: Value| keys(key(x), key(y))) =~= by);
    }
    let out = sorted(sums, by);
    lemma_in_size(sums, sums);
    lemma_same_items(out, sums);
    lemma_still(sums, out, |x: Value| x is Int || x is Real);
    assert(are_numbers(out));
    let v = aggregated(e, a, every, read);
    assert(fraction(Value::Int(n)) == (n, 1int)) by {
        reveal(fraction);
    }
    assert(sums.len() > 0 ==> v == percentile_at(out, (n, 1), Method::Linear));
    assert(v is Missing || v is Real) by {
        reveal(percentile_at);
        reveal(real_value);
        assert(sort_of(out) is Ints || sort_of(out) is Reals);
    }
    let numbers = numbers_in(held.filter(unblanked()), false);
    if are_bare(read) && numbers_in(read, false).to_multiset() == numbers.to_multiset() {
        lemma_summed_numbers(read);
        lemma_same_items(sums, numbers);
        if numbers.len() > 0 {
            lemma_in_size(sums, numbers);
            lemma_whole_share(n);
            lemma_same_share(out, n, two_to(1074) as int);
            assert(in_size(numbers, out));
        }
    }
}

// ---- The aggregate
/// A percentile of the module is Splunk's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_share(
    w: World,
    a: means::Aggregate,
    f: Function,
    table: Tuples,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
    held: Seq<Value>,
)
    requires
        as_share(f, a),
        estimates_numbers(w.env),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        all_in(table, members, good),
        ({
            let read = present(read_by(table, members, a.each, value));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& few_enough(held) ==> numbers_in(read, false) == numbers_in(
                held.filter(unblanked()),
                false,
            )
            &&& read.len() <= held.len()
        }),
    ensures
        aggregate(w.env, meant_agg(w, a), table, members, turn, here) matches Ok(v) && {
            &&& v is Missing || v is Int || v is Real
            &&& few_enough(held) ==> share_given(f, held, v)
        },
{
    hide(all_in);
    hide(read_by);
    hide(aggregated);
    hide(values_in_turn);
    hide(share_given);
    hide(is_bare);
    hide(opentide_semantics::number::clocked);
    let made = meant_agg(w, a);
    let own = own_scope(a, here);
    assert(made.agg == a && made.of is Some && made.condition is None) by {
        reveal(opentide_semantics::meaning::agg);
        reveal(opentide_semantics::meaning::says);
    }
    assert forall|there: Scope| #[trigger] within(there, own) implies within(there, here) by {}
    lemma_values_read(w, a, table, members, turn, own, value, good);
    let every = values_in_turn(w.env, made, table, members, turn, own)->Ok_0;
    let items = read_by(table, members, a.each, value);
    lemma_present_bag(every, items);
    let (read, whole) = (present(every), present(items));
    lemma_same_items(read, whole);
    lemma_still(whole, read, |x: Value| is_bare(x));
    lemma_still(whole, read, |x: Value| !opentide_semantics::number::clocked(one(x)));
    lemma_numbers_bag(read, whole);
    lemma_exact_share(w.env, a, f, every, held);
    let v = aggregated(w.env, a, every, read);
    assert(rows_in(made, table, members, own) == Ok::<Seq<int>, opentide_semantics::env::Stop>(
        members,
    ));
    assert(exact(w.env, made, table, members, turn, own) == Ok::<
        (Value, nat),
        opentide_semantics::env::Stop,
    >((v, read.len())));
    let given = (w.env.estimates)(own.site, v);
    assert(given is Int || given is Real || given is Missing);
}

/// Such an aggregate of a field is read as it is made.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_share_read(
    cols: Layout,
    ask: Asked,
    name: Text,
    agg: Agg,
    t: Term,
    n: int,
    j: formal::Json,
    r: formal::Json,
    a: means::Aggregate,
)
    requires
        ask.of is Field,
        0 < n < 100,
        ask.function == Function::Percentile(real_value(n, 1)),
        agg matches Agg::Percentile(of, p, method) && of == t && opentide_mir::json(p)
            == formal::Json::Int(n) && method.formal() == Method::Linear.formal(),
        put_in(aggregate_json(name, agg), "elements"@, formal::Json::Str("each"@), j),
        put_in(
            j,
            "estimate"@,
            formal::Json::Object(seq![("exact_up_to"@, formal::Json::Int(100))]),
            r,
        ),
        says_aggregate(r, a),
    ensures
        is_ask(cols, ask, name, Source::Of(t), a),
{
    letters!["name" "agg" "of" "where" "elements" "order" "p" "method" "estimate"];
    let one = aggregate_json(name, agg);
    let all = one->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 2);
    assert(all[2] == ("of"@, t.formal()));
    lemma_aggregate_says(r, a);
    assert forall|k: Seq<char>|
        k != "where"@ && k != "estimate"@ && k != "elements"@ implies #[trigger] get(r, k) == get(
        one,
        k,
    ) by {
        assert(get(j, k) == get(one, k));
    }
    lemma_agg(name, agg, r, a.agg);
    assert(get(one, "where"@) is None);
    assert(get(one, "order"@) is None);
    assert(get(j, "where"@) == get(one, "where"@));
    assert(get(r, "where"@) == get(j, "where"@));
    assert(get(r, "order"@) == get(one, "order"@));
    assert(get(r, "name"@) == get(one, "name"@));
    assert(get(r, "of"@) == get(one, "of"@));
    lemma_exact_up_to(get(r, "estimate"@)->0);
    lemma_linear(a.agg->Percentile_1);
}

/// What is said of the estimate.
proof fn lemma_exact_up_to(v: formal::Json)
    requires
        v == formal::Json::Object(seq![("exact_up_to"@, formal::Json::Int(100))]),
    ensures
        opentide_semantics::form::estimate(v) == Some(
            means::Estimate { exact_up_to: Some(exact_until()), rank_within: None, low: None },
        ),
{
    letters!["exact_up_to" "close_up_to" "rank_within" "side" "typical"];
    reveal(opentide_semantics::form::estimate);
    let all = v->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    assert(all[0].0 == "exact_up_to"@);
    let names = seq!["exact_up_to"@, "close_up_to"@, "rank_within"@, "side"@, "typical"@];
    assert(names[0] == "exact_up_to"@);
    assert(names.contains(all[0].0));
    assert(all.len() == 1);
    assert forall|i: int| 0 <= i < all.len() implies names.contains((#[trigger] all[i]).0) by {
        assert(i == 0);
    }
    assert(opentide_semantics::form::exactly(v, names)) by {
        reveal(opentide_semantics::form::exactly);
    }
    assert(get(v, "exact_up_to"@) == Some(formal::Json::Int(100)));
    assert("close_up_to"@[0] == 'c' && "rank_within"@[0] == 'r' && "side"@[0] == 's'
        && "typical"@[0] == 't' && "exact_up_to"@[0] == 'e');
    assert(all[0].0 != "close_up_to"@ && all[0].0 != "rank_within"@ && all[0].0 != "side"@
        && all[0].0 != "typical"@);
    assert(get(v, "close_up_to"@) is None);
    assert(get(v, "rank_within"@) is None);
    assert(get(v, "side"@) is None);
    assert(get(v, "typical"@) is None);
}

/// The method that is set.
proof fn lemma_linear(m: means::Choice<Method>)
    requires
        opentide_semantics::form::option::<Method>(Method::Linear.formal()) == Some(m),
    ensures
        m == means::Choice::Set(Method::Linear),
{
    use crate::made::Reads as _;

    Method::Linear.lemma_reads();
}

} // verus!
