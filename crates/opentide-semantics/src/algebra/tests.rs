//! What `test::test` gives, as the combination of its comparisons (`raw`) and
//! then its three options: `missing`, `both_missing` and `negated`.
//!
//! A test of n values is the same test over each one of them, put together:
//! `any` of the one-value tests when the test asks for one match, `all` when it
//! asks for every one. A negated test is the `not` of the test that is not
//! negated, with its two undecided answers turned. Each translation proof has so
//! far proved these facts again for its own comparison; `test` here is the one
//! of `crate::test`, so a proof cites them by path (`tests::lemma_negated(..)`)
//! and keeps only its own step, "one value meets one value".
//!
//! | Fact | Lemma |
//! | --- | --- |
//! | a test is what it combines, then its options | `raw`, `lemma_test_is` |
//! | a test reads only the options a comparison reads, not its term, its values nor its three answers | `plain_of`, `lemma_test_ignores` |
//! | a negated test, against the `not` of the test that is not | `lemma_negated` |
//! | a settled test, against a test whose answers are settled | `lemma_settled` |
//! | a test of n values, as `any` or `all` of n one-value tests | `lemma_some_value`, `lemma_every_value` |
//! | a missing tested value | `lemma_missing_tested` |
//! | a comparison with its sides swapped | `swap`, `lemma_swapped`, `lemma_converted_swapped`, `lemma_keys_turned` |
//!
//! Specifications and lemmas only. Every lemma is called by its path, never
//! glob-imported.

use vstd::prelude::*;

use crate::env::{Env, taken};
use crate::module::{Choice, Op, Term, Test};
use crate::test::{compare, compared_with, conversion, converted, folded, test, tested_as};
use crate::truth::{Truth, all, any, not, settle};
use crate::value::*;
use crate::words::{As, Elements};

verus! {

/// A test with only what a comparison reads of it.
pub open spec fn plain_of(p: Test) -> Test {
    Test {
        test: Term::Now,
        values: Seq::empty(),
        negated: Choice::Set(false),
        missing: Choice::Set(Truth::Unknown),
        both_missing: Choice::Set(Truth::Unknown),
        ..p
    }
}

/// What the test combines before `missing` and `negated` are taken: `None` when
/// both sides are missing.
pub open spec fn raw(
    e: Env,
    own: Map<Text, Text>,
    p: Test,
    tested: Value,
    values: Seq<Value>,
) -> Option<Truth> {
    let c = plain_of(p);
    let how = taken(e, c.elements);
    let tested = tested_as(tested, how);
    let against = compared_with(values, how);
    let matching = |t: Value|
        {
            let each = against.map_values(|v: Value| compare(e, own, c, t, v));
            if taken(e, c.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    if tested is Missing && exists|i: int|
        0 <= i < against.len() && (#[trigger] against[i]) is Missing {
        None
    } else {
        Some(
            match (tested, how) {
                _ if against.len() == 0 => matching(tested),
                (Value::List(items), Elements::Any) if items.len() > 0 => any(
                    items.map_values(matching),
                ),
                (Value::List(items), Elements::All) if items.len() > 0 => all(
                    items.map_values(matching),
                ),
                (Value::List(items), Elements::Any | Elements::All) => Truth::Unknown,
                _ => matching(tested),
            },
        )
    }
}

/// The answer of a test that combines to `raw`: both missing, the undecided
/// answer, or the combination, negated or not.
pub open spec fn answered(e: Env, p: Test, out: Option<Truth>) -> Truth {
    match out {
        None => taken(e, p.both_missing),
        Some(out) => if out is Unknown {
            taken(e, p.missing)
        } else if taken(e, p.negated) {
            not(out)
        } else {
            out
        },
    }
}

/// A test is what it combines, then its `missing`, `both_missing` and
/// `negated`.
#[verifier::spinoff_prover]
pub proof fn lemma_test_is(e: Env, own: Map<Text, Text>, p: Test, tested: Value, values: Seq<Value>)
    ensures
        test(e, own, p, tested, values) == answered(e, p, raw(e, own, p, tested, values)),
{
    reveal(test);
    let c = plain_of(p);
    assert forall|a: Value, b: Value| #[trigger]
        compare(e, own, p, a, b) == compare(e, own, c, a, b) by {}
    let how = taken(e, p.elements);
    let against = compared_with(values, how);
    let mp = |t: Value|
        {
            let each = against.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    let mc = |t: Value|
        {
            let each = against.map_values(|v: Value| compare(e, own, c, t, v));
            if taken(e, c.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert forall|t: Value| #[trigger] mp(t) == mc(t) by {
        assert(against.map_values(|v: Value| compare(e, own, p, t, v)) =~= against.map_values(
            |v: Value| compare(e, own, c, t, v),
        ));
    }
    assert forall|items: Seq<Value>| #[trigger] items.map_values(mp) =~= items.map_values(mc) by {}
}

/// A test reads of its own term, its values and its three answers nothing but
/// the answers: the same test with another term and other values gives the
/// same.
#[verifier::spinoff_prover]
pub proof fn lemma_test_ignores(
    e: Env,
    own: Map<Text, Text>,
    p: Test,
    x: Term,
    of: Seq<Term>,
    tested: Value,
    values: Seq<Value>,
)
    ensures
        test(e, own, Test { test: x, values: of, ..p }, tested, values) == test(
            e,
            own,
            p,
            tested,
            values,
        ),
{
    let q = Test { test: x, values: of, ..p };
    lemma_test_is(e, own, p, tested, values);
    lemma_test_is(e, own, q, tested, values);
    assert(plain_of(q) == plain_of(p));
    assert(raw(e, own, q, tested, values) == raw(e, own, p, tested, values));
}

/// A negated test is the `not` of the test that is not negated, whose two
/// undecided answers are turned.
#[verifier::spinoff_prover]
pub proof fn lemma_negated(
    e: Env,
    own: Map<Text, Text>,
    p: Test,
    q: Test,
    m: Truth,
    b: Truth,
    v: Value,
    values: Seq<Value>,
)
    requires
        p.negated == Choice::Set(true),
        p.missing == Choice::Set(m),
        p.both_missing == Choice::Set(b),
        q == (Test {
            negated: Choice::Set(false),
            missing: Choice::Set(not(m)),
            both_missing: Choice::Set(not(b)),
            ..p
        }),
    ensures
        test(e, own, p, v, values) == not(test(e, own, q, v, values)),
{
    lemma_test_is(e, own, p, v, values);
    lemma_test_is(e, own, q, v, values);
    assert(plain_of(p) == plain_of(q));
    crate::algebra::kleene::lemma_twice(m);
    crate::algebra::kleene::lemma_twice(b);
    if let Some(out) = raw(e, own, p, v, values) {
        crate::algebra::kleene::lemma_twice(out);
    }
}

/// A test whose undecided answers are settled is the test, settled, when the
/// test is not negated.
#[verifier::spinoff_prover]
pub proof fn lemma_settled(
    e: Env,
    own: Map<Text, Text>,
    p: Test,
    q: Test,
    m: Truth,
    b: Truth,
    v: Value,
    values: Seq<Value>,
)
    requires
        p.negated == Choice::Set(false),
        p.missing == Choice::Set(m),
        p.both_missing == Choice::Set(b),
        q == (Test { missing: Choice::Set(settle(m)), both_missing: Choice::Set(settle(b)), ..p }),
    ensures
        settle(test(e, own, p, v, values)) == test(e, own, q, v, values),
{
    lemma_test_is(e, own, p, v, values);
    lemma_test_is(e, own, q, v, values);
    assert(plain_of(p) == plain_of(q));
}

/// What a test is when its tested value is one, no list and not missing, and
/// the values it is compared with are no lists: the comparisons of that value
/// with each of them, put together as the test asks, and then the answer for
/// an undecided combination.
#[verifier::spinoff_prover]
proof fn lemma_by_value(e: Env, own: Map<Text, Text>, p: Test, v: Value, values: Seq<Value>)
    requires
        !taken(e, p.negated),
        !(one(v) is Missing),
        !(one(v) is List),
        forall|j: int| 0 <= j < values.len() ==> !((#[trigger] values[j]) is List),
    ensures
        test(e, own, p, v, values) == crate::algebra::kleene::decided(
            taken(e, p.missing),
            if taken(e, p.matches) is Any {
                any(values.map_values(|x: Value| compare(e, own, p, v, x)))
            } else {
                all(values.map_values(|x: Value| compare(e, own, p, v, x)))
            },
        ),
{
    lemma_test_is(e, own, p, v, values);
    let how = taken(e, p.elements);
    crate::test::lemma_compared_plain(values, how);
    lemma_one_is_settled(v);
    let c = plain_of(p);
    let against = compared_with(values, how);
    assert(against == values);
    assert(tested_as(v, how) == one(v));
    assert forall|x: Value| #[trigger]
        compare(e, own, c, one(v), x) == compare(e, own, p, v, x) by {}
    let with_c = against.map_values(|x: Value| compare(e, own, c, one(v), x));
    let with_p = values.map_values(|x: Value| compare(e, own, p, v, x));
    assert(with_c =~= with_p);
}

/// A test of some values, when it asks for one match and is not negated, is
/// `any` of the tests of each of them alone, and `any` of their comparisons
/// with the answer for an undecided one. The tested value is one, no list and
/// not missing, and no value is a list.
#[verifier::spinoff_prover]
pub proof fn lemma_some_value(e: Env, own: Map<Text, Text>, p: Test, v: Value, values: Seq<Value>)
    requires
        taken(e, p.matches) is Any,
        !taken(e, p.negated),
        !(one(v) is Missing),
        !(one(v) is List),
        forall|j: int| 0 <= j < values.len() ==> !((#[trigger] values[j]) is List),
    ensures
        test(e, own, p, v, values) == any(
            Seq::new(values.len(), |j: int| test(e, own, p, v, seq![values[j]])),
        ),
        test(e, own, p, v, values) == crate::algebra::kleene::decided(
            taken(e, p.missing),
            any(values.map_values(|x: Value| compare(e, own, p, v, x))),
        ),
{
    let m = taken(e, p.missing);
    lemma_by_value(e, own, p, v, values);
    let cs = values.map_values(|x: Value| compare(e, own, p, v, x));
    let alone = |j: int| test(e, own, p, v, seq![values[j]]);
    assert forall|j: int| 0 <= j < values.len() implies #[trigger] alone(j)
        == crate::algebra::kleene::decided(m, compare(e, own, p, v, values[j])) by {
        let one_value = seq![values[j]];
        assert forall|k: int| 0 <= k < one_value.len() implies !((
        #[trigger] one_value[k]) is List) by {}
        lemma_by_value(e, own, p, v, one_value);
        assert(one_value.map_values(|x: Value| compare(e, own, p, v, x)) =~= seq![
            compare(e, own, p, v, values[j]),
        ]);
        crate::algebra::kleene::lemma_one(compare(e, own, p, v, values[j]));
    }
    let each = values.map_values(
        |x: Value| crate::algebra::kleene::decided(m, compare(e, own, p, v, x)),
    );
    assert(Seq::new(values.len(), alone) =~= each);
    crate::algebra::kleene::lemma_decided(m, cs);
    assert(cs.map_values(|t: Truth| crate::algebra::kleene::decided(m, t)) =~= each);
}

/// A test of some values, when it asks for every match and is not negated, is
/// `all` of the tests of each of them alone, and `all` of their comparisons
/// with the answer for an undecided one. The tested value is one, no list and
/// not missing, and no value is a list.
#[verifier::spinoff_prover]
pub proof fn lemma_every_value(e: Env, own: Map<Text, Text>, p: Test, v: Value, values: Seq<Value>)
    requires
        taken(e, p.matches) is All,
        !taken(e, p.negated),
        !(one(v) is Missing),
        !(one(v) is List),
        forall|j: int| 0 <= j < values.len() ==> !((#[trigger] values[j]) is List),
    ensures
        test(e, own, p, v, values) == all(
            Seq::new(values.len(), |j: int| test(e, own, p, v, seq![values[j]])),
        ),
        test(e, own, p, v, values) == crate::algebra::kleene::decided(
            taken(e, p.missing),
            all(values.map_values(|x: Value| compare(e, own, p, v, x))),
        ),
{
    let m = taken(e, p.missing);
    lemma_by_value(e, own, p, v, values);
    let cs = values.map_values(|x: Value| compare(e, own, p, v, x));
    let alone = |j: int| test(e, own, p, v, seq![values[j]]);
    assert forall|j: int| 0 <= j < values.len() implies #[trigger] alone(j)
        == crate::algebra::kleene::decided(m, compare(e, own, p, v, values[j])) by {
        let one_value = seq![values[j]];
        assert forall|k: int| 0 <= k < one_value.len() implies !((
        #[trigger] one_value[k]) is List) by {}
        lemma_by_value(e, own, p, v, one_value);
        assert(one_value.map_values(|x: Value| compare(e, own, p, v, x)) =~= seq![
            compare(e, own, p, v, values[j]),
        ]);
        crate::algebra::kleene::lemma_one(compare(e, own, p, v, values[j]));
    }
    let each = values.map_values(
        |x: Value| crate::algebra::kleene::decided(m, compare(e, own, p, v, x)),
    );
    assert(Seq::new(values.len(), alone) =~= each);
    crate::algebra::kleene::lemma_decided(m, cs);
    assert(cs.map_values(|t: Truth| crate::algebra::kleene::decided(m, t)) =~= each);
}

/// A missing tested value, against values that are no lists: the answer for
/// both sides missing when one of the values is missing; else, when there is a
/// value, the answer for an undecided comparison.
#[verifier::spinoff_prover]
pub proof fn lemma_missing_tested(e: Env, own: Map<Text, Text>, p: Test, values: Seq<Value>)
    requires
        forall|j: int| 0 <= j < values.len() ==> !((#[trigger] values[j]) is List),
    ensures
        (exists|j: int| 0 <= j < values.len() && (#[trigger] values[j]) is Missing) ==> test(
            e,
            own,
            p,
            Value::Missing,
            values,
        ) == taken(e, p.both_missing),
        (values.len() > 0 && forall|j: int|
            0 <= j < values.len() ==> !((#[trigger] values[j]) is Missing)) ==> test(
            e,
            own,
            p,
            Value::Missing,
            values,
        ) == taken(e, p.missing),
{
    lemma_test_is(e, own, p, Value::Missing, values);
    let how = taken(e, p.elements);
    crate::test::lemma_compared_plain(values, how);
    let c = plain_of(p);
    assert(tested_as(Value::Missing, how) == Value::Missing);
    if values.len() > 0 && forall|j: int|
        0 <= j < values.len() ==> !((#[trigger] values[j]) is Missing) {
        let cs = values.map_values(|x: Value| compare(e, own, c, Value::Missing, x));
        assert forall|j: int| 0 <= j < cs.len() implies (#[trigger] cs[j]) is Unknown by {}
        assert(cs.len() > 0);
        assert(cs.contains(Truth::Unknown)) by {
            assert(cs[0] is Unknown);
        }
        assert(!cs.contains(Truth::True)) by {
            assert forall|j: int| 0 <= j < cs.len() implies !((#[trigger] cs[j]) is True) by {}
        }
        assert(!cs.contains(Truth::False)) by {
            assert forall|j: int| 0 <= j < cs.len() implies !((#[trigger] cs[j]) is False) by {}
        }
        assert(raw(e, own, p, Value::Missing, values) == Some(Truth::Unknown));
    }
}

/// The operator that holds of two values when it holds of them the other way
/// round: `Eq` stays, an order turns, and an operator on texts has none.
pub open spec fn swap(op: Op) -> Op {
    match op {
        Op::Lt => Op::Gt,
        Op::Le => Op::Ge,
        Op::Gt => Op::Lt,
        Op::Ge => Op::Le,
        _ => op,
    }
}

/// The two sides of a pair, swapped.
pub open spec fn swapped(pair: Option<(Value, Value)>) -> Option<(Value, Value)> {
    match pair {
        Some((x, y)) => Some((y, x)),
        None => None,
    }
}

/// Converting two values first reads each as the other would: the pair of the
/// swapped sides is the swapped pair.
#[verifier::spinoff_prover]
pub proof fn lemma_converted_swapped(to: Option<As>, a: Value, b: Value)
    ensures
        converted(to, b, a) == swapped(converted(to, a, b)),
{
}

/// The order of two keys the other way round is the order turned.
pub proof fn lemma_keys_turned(a: Key, b: Key)
    ensures
        keys(b, a) == turned(keys(a, b)),
    decreases a, 1nat, 0nat,
{
    match (a, b) {
        (Key::List(x), Key::List(y)) => {
            lemma_lists_turned(a, b, 0);
        },
        (Key::Map(x), Key::Map(y)) => {
            lemma_maps_turned(a, b, 0);
        },
        (Key::Str(x), Key::Str(y)) => {
            lemma_texts_turned(x, y);
        },
        _ => {},
    }
}

/// Texts the other way round are turned.
pub proof fn lemma_texts_turned(a: Text, b: Text)
    ensures
        texts(b, a) == turned(texts(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts_turned(a.skip(1), b.skip(1));
    }
}

/// Lists of keys, from an item on, the other way round are turned.
proof fn lemma_lists_turned(a: Key, b: Key, i: nat)
    requires
        a is List,
        b is List,
    ensures
        key_lists(b, a->List_0, i) == turned(key_lists(a, b->List_0, i)),
    decreases a, 0nat, (b->List_0).len() - i,
{
    let (x, y) = (a->List_0, b->List_0);
    if i < x.len() && i < y.len() {
        lemma_keys_turned(x[i as int], y[i as int]);
        lemma_lists_turned(a, b, i + 1);
    }
}

/// Maps of keys, from an item on, the other way round are turned.
proof fn lemma_maps_turned(a: Key, b: Key, i: nat)
    requires
        a is Map,
        b is Map,
    ensures
        key_maps(b, a->Map_0, i) == turned(key_maps(a, b->Map_0, i)),
    decreases a, 0nat, (b->Map_0).len() - i,
{
    let (x, y) = (a->Map_0, b->Map_0);
    if i < x.len() && i < y.len() {
        lemma_keys_turned(x[i as int].1, y[i as int].1);
        lemma_texts_turned(x[i as int].0, y[i as int].0);
        lemma_maps_turned(a, b, i + 1);
    }
}

/// A comparison of two values with an order, or with `Eq`, is the comparison
/// of the same two values the other way round with the operator swapped.
#[verifier::spinoff_prover]
pub proof fn lemma_swapped(e: Env, own: Map<Text, Text>, p: Test, q: Test, a: Value, b: Value)
    requires
        p.op is Eq || p.op is Lt || p.op is Le || p.op is Gt || p.op is Ge,
        q == (Test { op: swap(p.op), ..p }),
    ensures
        compare(e, own, q, b, a) == compare(e, own, p, a, b),
{
    let to = crate::env::taken_if(e, p.convert);
    assert(conversion(q.op, to) == conversion(p.op, to));
    lemma_converted_swapped(conversion(p.op, to), one(a), one(b));
    if let Some((x, y)) = converted(conversion(p.op, to), one(a), one(b)) {
        let case = taken(e, p.case);
        lemma_keys_turned(key(folded(case, x)), key(folded(case, y)));
    }
}

} // verus!
