//! `mv-expand … limit` (#5243): the test on the number of each element keeps those before the
//! limit, and no other.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Env, Fate, Scope, Stop, Tuple};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::test::test;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Text, Value, column, holds, value_at};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::cast::{lemma_held, lemma_values};
use crate::form::{Constant, Op, Predicate, Term, Value as _};
use crate::made::{compares, each, says, says_term};
use crate::told::exact::{
    comes_to, heard, lemma_filter_comes_on, lemma_sifted_filter, lemma_wider, may_be, settled,
};
use crate::told::expanded::{
    Opening, comes_from, count, from_one, keeps_before, lemma_row_is, lemma_spread_first,
    lemma_spread_whence, limited, row_at, spread,
};
use crate::told::outcomes::drafts::{
    lemma_constant_worth_any, lemma_usual_test_may_be, usual_test,
};
use crate::told::outcomes::{compared, drawn, in_order, just, tried, worth_any};
use crate::words::Truth as Said;

verus! {

/// A whole number beside another one: the test for less says whether it is.
proof fn lemma_less(e: Env, own: Map<Text, Text>, j: int, n: int)
    ensures
        test(
            e,
            own,
            usual_test(means_as::Op::Lt, Case::Exact, Truth::True),
            Value::Int(j),
            seq![Value::Int(n)],
        ) == (if j < n {
            Truth::True
        } else {
            Truth::False
        }),
{
    use opentide_semantics::test::{compare, compared_with, lemma_compared_plain};
    use opentide_semantics::words::Elements;
    let p = usual_test(means_as::Op::Lt, Case::Exact, Truth::True);
    let (a, values) = (Value::Int(j), seq![Value::Int(n)]);
    let t = opentide_semantics::value::two_to(1074);
    opentide_semantics::algebra::values::lemma_two_to(1074, 0);
    assert(j * t < n * t <==> j < n) by (nonlinear_arith)
        requires
            t > 0,
    ;
    assert(compare(e, own, p, a, values[0]) == if j < n {
        Truth::True
    } else {
        Truth::False
    });
    lemma_compared_plain(values, Elements::Any);
    let each = values.map_values(|v: Value| compare(e, own, p, a, v));
    assert(each[0] == compare(e, own, p, a, values[0]));
    assert(each =~= seq![compare(e, own, p, a, values[0])]);
    reveal(test);
}

/// Whether a predicate asks that the number in a column is before a limit.
pub(in crate::kql) open spec fn asks_before(of: Predicate, index: Text, n: i64) -> bool {
    exists|x: Term, c: Term|
        (forall|y: means_as::Term| #[trigger]
            says_term(x.formal(), y) ==> y == means_as::Term::Field(index, None)) && (forall|
            y: means_as::Term,
        | #[trigger]
            says_term(c.formal(), y) ==> (y matches means_as::Term::Const(v)
                && crate::made::constant_says(Constant::Int(n).says(), v))) && #[trigger] compares(
            of.formal(),
            x.formal(),
            Op::Lt,
            each(seq![c]),
            Said::True.formal(),
        )
}

/// It comes to whether the number that the row has there is.
pub(in crate::kql) proof fn lemma_before(
    w: World,
    of: Predicate,
    index: Text,
    n: i64,
    j: int,
    at: Scope,
)
    requires
        asks_before(of, index, n),
        column(Value::Map(at.row), index) == Value::Int(j),
    ensures
        may_be(w, of, at, settled(j < n)),
{
    let (x, c) = choose|x: Term, c: Term|
        (forall|y: means_as::Term| #[trigger]
            says_term(x.formal(), y) ==> y == means_as::Term::Field(index, None)) && (forall|
            y: means_as::Term,
        | #[trigger]
            says_term(c.formal(), y) ==> (y matches means_as::Term::Const(v)
                && crate::made::constant_says(Constant::Int(n).says(), v))) && #[trigger] compares(
            of.formal(),
            x.formal(),
            Op::Lt,
            each(seq![c]),
            Said::True.formal(),
        );
    let (a, b) = (just(Value::Int(j)), seq![just(Value::Int(n as int))]);
    let shape = usual_test(means_as::Op::Lt, Case::Exact, Truth::True);
    lemma_held(x, index, w, at, Value::Int(j));
    lemma_constant_worth_any(w, Constant::Int(n), c, at);
    lemma_usual_test_may_be(
        w,
        of,
        x,
        Op::Lt,
        seq![c],
        Said::True,
        means_as::Op::Lt,
        Case::Exact,
        at,
        a,
        b,
    );
    let (may, out) = (tried(w.env, w.module.tokenizers, shape, a, b), settled(j < n));
    lemma_less(w.env, w.module.tokenizers, j, n as int);
    assert forall|f: Fate<Truth>| #[trigger] may(f) implies out(f) by {
        let (v, fates) = choose|v: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger a(v), drawn(b, fates)]
            a(v) && drawn(b, fates) && f == compared(
                w.env,
                w.module.tokenizers,
                shape,
                v,
                in_order(fates),
            );
        assert(b[0](fates[0]));
        assert(fates =~= seq![Ok::<Value, Stop>(Value::Int(n as int))]);
        reveal_with_fuel(opentide_semantics::env::each, 3);
        lemma_values(fates);
        assert(in_order(fates) is Ok);
        assert(in_order(fates)->Ok_0 =~= seq![Value::Int(n as int)]);
    }
    assert forall|p: means_as::Predicate| #[trigger] says(of.formal(), p) implies comes_to(
        w,
        p,
        at,
        out,
    ) by {
        lemma_wider(w, p, at, may, out);
    }
}

/// Whether the number that stands at a place is before the limit.
spec fn is_before(index: Text, n: int) -> spec_fn(Tuple) -> bool {
    |t: Tuple| column(Value::Map(t.row), index) matches Value::Int(j) && j < n
}

/// The test over the rows of an `expand` that numbers its elements leaves the first of each row.
pub(in crate::kql) proof fn lemma_limit_tells(
    w: World,
    p: means_as::Plan,
    at: Scope,
    of: Predicate,
    o: Opening,
    rows: opentide_semantics::env::Table,
    index: Text,
    n: i64,
)
    requires
        n >= 0,
        o.most is None,
        asks_before(of, index, n),
        o.index == Some(index),
        p matches means_as::Plan::Filter { input, condition } && says(of.formal(), condition)
            && table(w, *input, at.part(0)) == Ok::<opentide_semantics::env::Table, Stop>(
            spread(rows, o),
        ),
    ensures
        table(w, p, at) == Ok::<opentide_semantics::env::Table, Stop>(
            spread(rows, limited(o, n as nat)),
        ),
{
    let keeps = is_before(index, n as int);
    let all = spread(rows, o);
    let may = |k: int| settled(keeps(all[k]));
    assert forall|t: Tuple, i: int| 0 <= i < count(t, o) implies column(
        Value::Map((#[trigger] row_at(t, o, i)).row),
        index,
    ) == Value::Int(i) by {
        lemma_row_is(t, o, i);
        let row = row_at(t, o, i).row;
        assert(value_at(row, index) == Value::Int(i));
        assert(holds(row, index));
        reveal_with_fuel(column, 2);
        assert(column(Value::Map(row), index) == value_at(row, index));
    }
    assert(keeps_before(keeps, o, n as nat));
    if let means_as::Plan::Filter { input, condition } = p {
        lemma_spread_whence(rows, o);
        assert forall|k: int| 0 <= k < all.len() implies comes_to(
            w,
            condition,
            at.part(9).on(k as nat, (#[trigger] all[k]).row),
            may(k),
        ) by {
            assert(from_one(rows, o, k));
            let (i, j) = choose|i: int, j: int| #[trigger]
                comes_from(rows, o, rows.len() as int, k, i, j) && all[k] == row_at(rows[i], o, j);
            let here = at.part(9).on(k as nat, all[k].row);
            lemma_before(w, of, index, n, j, here);
            assert(may_be(w, of, here, settled(j < n)));
        }
        lemma_filter_comes_on(w, p, at, may);
        let said = heard(w, condition, at.part(9), all);
        assert forall|k: int| 0 <= k < all.len() implies settled(keeps(#[trigger] all[k]))(
            said[k],
        ) by {
            assert(may(k)(said[k]));
        }
        lemma_sifted_filter(all, said, keeps);
        lemma_spread_first(rows, o, n as nat, keeps);
    }
}

} // verus!
