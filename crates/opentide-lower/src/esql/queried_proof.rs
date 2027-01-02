//! `x IN (FROM …)`: what the two plans of the query hold, and what is asked of them.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_esql::reading::{Compare, Expr, Pipeline, Says};
use opentide_semantics::env::{Env, Scope, Stop, Table, shuffled, taken};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, stands_for};
use opentide_semantics::truth::{Truth, all, any};
use opentide_semantics::value::{Record, Text, Value, column, key, one};
use opentide_semantics::words::{Case, Elements, Quantor};
use vstd::prelude::*;

use super::compared_proof::{alike_as_doubles, lemma_one_twice, plain_address};
use super::condition_proof::{lemma_stays_all, lemma_stays_any, lemma_stays_literal};
use super::expr::{Lower, Stands};
use super::fits::{
    covered, everywhere, finds_in, fits, gives_expr, keeps, proved, said_of, steady, steady_under,
    truth_of, worth_of, written_only,
};
use super::meaning::{self, Asked, in_column, meet, one_column};
use super::staged::events_seen;
use super::texts_proof::is_one;
use super::value::Val;
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, compares, each, each_says, lemma_read_term, lemma_usual, says, says_plan,
    says_term, terms_say,
};
use crate::told::exact::{as_known, comes_to, lemma_test_comes, only};
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
use crate::told::{alike, gives, plain, worth};

verus! {

/// The name of a plan of the query that is written here: that of its rows, or that of what is
/// found in them.
pub(super) uninterp spec fn found_under(at: ByteSpan, rows: bool) -> Text;

/// A value, and nothing for a list of several.
pub(super) open spec fn picked(one: bool, v: Value) -> Value {
    if one || is_one(one, v) {
        v
    } else {
        Value::Missing
    }
}

/// The one value that an `==` compares: a field of several equals nothing.
pub(super) open spec fn alone(v: Value) -> Value {
    match one(v) {
        Value::List(_) => Value::Missing,
        v => v,
    }
}

/// A column of a row.
pub(super) open spec fn cell(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// Whether the plan of this name has this table wherever a module reads it.
pub(super) open spec fn has_table(w: World, name: Text, rows: Table) -> bool {
    forall|p: means::Plan, at: Scope|
        p == (means::Plan::Ref { plan: name }) ==> #[trigger] table(w, p, at) == Ok::<Table, Stop>(
            rows,
        )
}

/// Whether some values are those of a column, each once: each is one of them, and each of them
/// that is there and alone is one of these.
#[verifier::opaque]
pub(super) open spec fn are_those(items: Seq<Value>, values: Seq<Value>) -> bool {
    &&& forall|j: int|
        0 <= j < items.len() ==> !((#[trigger] items[j]) is Missing) && !(items[j] is List)
            && exists|i: int| 0 <= i < values.len() && alone(#[trigger] values[i]) == items[j]
    &&& forall|i: int|
        0 <= i < values.len() && !(alone(#[trigger] values[i]) is Missing) ==> exists|j: int|
            0 <= j < items.len() && key(#[trigger] items[j]) == key(alone(values[i]))
}

/// Whether one of the values of a column is a null, or a list, which is one to an `==`.
#[verifier::opaque]
pub(super) open spec fn has_null(values: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < values.len() && alone(#[trigger] values[i]) is Missing
}

/// Whether one of the values of a column is there, and alone.
#[verifier::opaque]
pub(super) open spec fn has_some(values: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < values.len() && !(alone(#[trigger] values[i]) is Missing)
}

/// Whether a table has the one row that says what is found in these values.
pub(super) open spec fn is_found(rows: Table, values: Seq<Value>) -> bool {
    &&& rows.len() == 1
    &&& cell(rows[0].row, "rows"@) == Value::Int(values.len() as int)
    &&& cell(rows[0].row, "nulls"@) matches Value::Int(n) && (n > 0) == has_null(values) && (n
        < values.len()) == has_some(values)
    &&& exists|items: Seq<Value>| #[trigger]
        are_those(items, values) && cell(rows[0].row, "values"@) == one(Value::List(items))
}

/// Whether the run has the column of a query in parentheses: what its second plan gives is what
/// is found in the values that [`one_column`] says the query has.
pub(super) open spec fn reads_found(w: World, sub: Pipeline) -> bool {
    exists|rows: Table| #[trigger]
        has_table(w, found_under(sub.at, false), rows) && is_found(
            rows,
            one_column(w.env, w.run.now, events_seen(w.run), sub),
        )
}

/// Whether the plan that a `ref` names gives one row, with this value in a column.
pub(super) open spec fn reads(w: World, found: formal::Json, name: Text, v: Value) -> bool {
    forall|p: means::Plan, at: Scope|
        says_plan(found, p) ==> (#[trigger] table(w, p, at) matches Ok(rows) && rows.len() == 1
            && cell(rows[0].row, name) == v)
}

/// What is said of a count: whether it is more than none.
pub(super) open spec fn says_more(w: World, r: Predicate, at: Scope, size: Value) -> bool {
    size matches Value::Int(n) ==> stays_truth(w, r, at, as_known(n > 0))
}

/// What is said of two counts: whether the first is more than the second.
pub(super) open spec fn says_above(
    w: World,
    r: Predicate,
    at: Scope,
    size: Value,
    other: Value,
) -> bool {
    size is Int && other is Int ==> stays_truth(w, r, at, as_known(size->Int_0 > other->Int_0))
}

/// What is taken of `x IN (FROM …)`, as of an `==` with each value of its column
/// (`compared_proof::agrees_pair`): an address is one that Elasticsearch holds, a whole number
/// beside a fraction is one that a `double` holds, and no list is in a list.
pub(super) open spec fn agrees_queried(q: Asked, e: Expr) -> bool {
    e.says matches Says::InQuery(x, _, sub) ==> {
        let v = meaning::value(q, *x);
        let values = one_column(q.env, q.now, q.events, *sub);
        &&& !written_only(*x)
        &&& plain_address(v)
        &&& is_one(false, v) ==> !(one(v) is List)
        &&& forall|i: int|
            0 <= i < values.len() ==> plain_address(#[trigger] values[i]) && alike_as_doubles(
                v,
                values[i],
            )
    }
}

/// What a value compares as with each of some, of which none is a list. With none nothing is
/// decided.
#[verifier::opaque]
pub(super) open spec fn looked(w: World, a: Value, items: Seq<Value>) -> Truth {
    let p = plain(means::Op::Eq, Case::Exact);
    let against = if items.len() == 0 {
        seq![Value::List(Seq::empty())]
    } else {
        items
    };
    any(against.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, a, v)))
}

/// A column of the one row that a plan gives.
proof fn lemma_read_cell(w: World, of: Term, found: formal::Json, name: Text, v: Value, at: Scope)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Scalar(p, c, params) && says_plan(
                found,
                *p,
            ) && c == name && params.len() == 0),
        reads(w, found, name, v),
    ensures
        worth(w, of, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            if let means::Term::Scalar(p, c, params) = x {
                reveal(term);
                reveal(table);
                reveal(opentide_semantics::meaning::sets);
                assert(params =~= Seq::empty());
                let given = opentide_semantics::keys::set(
                    Seq::empty(),
                    opentide_semantics::meaning::sets(w, params),
                    here.part(0),
                );
                assert(given is Ok);
                let there = Scope { row: Seq::empty(), ..here.part(1).given(given->Ok_0) };
                let got = table(w, *p, there)->Ok_0;
                let site = here.site.at(opentide_semantics::env::Crumb::Part(2));
                let order = opentide_semantics::env::picked(w.env, site, 1);
                assert(opentide_semantics::env::is_order(order, 1)) by {
                    assert(opentide_semantics::env::is_order(Seq::new(1, |i: int| i), 1));
                }
                assert(order[0] == 0);
                assert(shuffled(w.env, site, got)[0] == got[0]);
            }
        }
    }
}

/// A count is more than none, or it is not.
pub(super) proof fn lemma_some(
    w: World,
    r: Predicate,
    counted: Term,
    zero: Term,
    found: formal::Json,
    name: Text,
    at: Scope,
    size: Value,
)
    requires
        compares(r.formal(), counted.formal(), Op::Gt, each(seq![zero]), Truth::False.formal()),
        forall|x: means::Term| #[trigger]
            says_term(counted.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(found, *p) && c == name && params.len() == 0),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
        reads(w, found, name, size),
    ensures
        says_more(w, r, at, size),
{
    if let Value::Int(n) = size {
        lemma_more(w, r, counted, zero, found, name, at, n, 0);
    }
}

/// One count is more than the other, or it is not.
pub(super) proof fn lemma_above(
    w: World,
    r: Predicate,
    counted: Term,
    other: Term,
    found: formal::Json,
    name: Text,
    least: Text,
    at: Scope,
    size: Value,
    than: Value,
)
    requires
        compares(r.formal(), counted.formal(), Op::Gt, each(seq![other]), Truth::False.formal()),
        forall|x: means::Term| #[trigger]
            says_term(counted.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(found, *p) && c == name && params.len() == 0),
        forall|x: means::Term| #[trigger]
            says_term(other.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(found, *p) && c == least && params.len() == 0),
        reads(w, found, name, size),
        reads(w, found, least, than),
    ensures
        says_above(w, r, at, size, than),
{
    if size is Int && than is Int {
        let (n, m) = (size->Int_0, than->Int_0);
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            other,
            here,
            Value::Int(m),
        ) by {
            lemma_read_cell(w, other, found, least, than, here);
        }
        lemma_more(w, r, counted, other, found, name, at, n, m);
    }
}

/// The counts of the row that says what is found in the column of a query.
pub(super) proof fn lemma_counts(w: World, node: formal::Json, sub: Pipeline) -> (counts: (
    int,
    int,
))
    requires
        reads_found(w, sub),
        crate::session::refers(node, found_under(sub.at, false)),
    ensures
        reads(w, node, "rows"@, Value::Int(counts.0)),
        reads(w, node, "nulls"@, Value::Int(counts.1)),
        counts.0 == one_column(w.env, w.run.now, events_seen(w.run), sub).len(),
        (counts.1 > 0) == has_null(one_column(w.env, w.run.now, events_seen(w.run), sub)),
        (counts.1 < counts.0) == has_some(one_column(w.env, w.run.now, events_seen(w.run), sub)),
{
    let under = found_under(sub.at, false);
    let values = one_column(w.env, w.run.now, events_seen(w.run), sub);
    let rows = choose|rows: Table| #[trigger] has_table(w, under, rows) && is_found(rows, values);
    lemma_reads(w, node, under, rows, "rows"@);
    lemma_reads(w, node, under, rows, "nulls"@);
    (values.len() as int, cell(rows[0].row, "nulls"@)->Int_0)
}

proof fn lemma_more(
    w: World,
    r: Predicate,
    counted: Term,
    limit: Term,
    found: formal::Json,
    name: Text,
    at: Scope,
    n: int,
    m: int,
)
    requires
        compares(r.formal(), counted.formal(), Op::Gt, each(seq![limit]), Truth::False.formal()),
        forall|x: means::Term| #[trigger]
            says_term(counted.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(found, *p) && c == name && params.len() == 0),
        forall|here: Scope| #[trigger] elsewhere(here, at) ==> worth(w, limit, here, Value::Int(m)),
        reads(w, found, name, Value::Int(n)),
    ensures
        stays_truth(w, r, at, as_known(n > m)),
{
    let size = Value::Int(n);
    let t = as_known(n > m);
    let values = each(seq![limit]);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        lemma_read_cell(w, counted, found, name, size, here);
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            lemma_usual(r.formal(), counted.formal(), Op::Gt, values, Truth::False.formal(), p);
            Truth::False.lemma_reads();
            let of = p->Test_0;
            assert(values->List_0.len() == 1);
            assert(values->List_0[0] == limit.formal());
            assert(says_term(values->List_0[0], of.values[0]));
            assert(worth(w, limit, here, Value::Int(m)));
            lemma_test_comes(w, of, here, size, seq![Value::Int(m)]);
            lemma_above_it(w, of, n, m);
        }
    }
}

/// What a test for more than another says of a count.
proof fn lemma_above_it(w: World, p: means::Test, n: int, m: int)
    requires
        p.op is Gt,
        p.convert is None,
        p.elements == means::Choice::Set(Elements::Any),
        p.matches == means::Choice::Set(Quantor::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Truth::False),
    ensures
        opentide_semantics::test::test(
            w.env,
            w.module.tokenizers,
            p,
            Value::Int(n),
            seq![Value::Int(m)],
        ) == as_known(n > m),
{
    reveal(opentide_semantics::test::test);
    let (a, b) = (Value::Int(n), Value::Int(m));
    lemma_compared_alone(b);
    assert(stands_for(b) == seq![b]);
    super::texts_proof::lemma_two_to(1074);
    let unit = opentide_semantics::value::two_to(1074) as int;
    assert((n * unit > m * unit) == (n > m)) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    let f = |v: Value| compare(w.env, w.module.tokenizers, p, a, v);
    assert(seq![b].map_values(f) =~= seq![as_known(n > m)]);
    lemma_any_one(as_known(n > m));
}

/// Of one truth value `any` is that one.
proof fn lemma_any_one(t: Truth)
    ensures
        any(seq![t]) == t,
{
    assert(seq![t][0] == t);
    assert(seq![t].contains(t));
}

/// What a test of a value for the values that are found says.
proof fn lemma_looked(w: World, p: means::Test, a: Value, items: Seq<Value>)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
        p.elements == means::Choice::Set(Elements::Any),
        p.matches == means::Choice::Set(Quantor::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Truth::Unknown),
        p.both_missing == p.missing,
        !(one(a) is List),
        forall|j: int|
            0 <= j < items.len() ==> !((#[trigger] items[j]) is Missing) && !(items[j] is List),
    ensures
        opentide_semantics::test::test(
            w.env,
            w.module.tokenizers,
            p,
            a,
            seq![one(Value::List(items))],
        ) == looked(w, a, items),
{
    reveal(opentide_semantics::test::test);
    reveal(looked);
    let v = one(Value::List(items));
    let against = compared_with(seq![v], Elements::Any);
    lemma_compared_alone(v);
    lemma_one_twice(Value::List(items));
    lemma_one_twice(a);
    let ours = if items.len() == 0 {
        seq![Value::List(Seq::empty())]
    } else {
        items
    };
    assert(stands_for(v) =~= ours) by {
        if items.len() == 0 {
            assert(items =~= Seq::empty());
        } else if items.len() == 1 {
            assert(one(items[0]) == items[0]);
            assert(v == items[0]);
        } else {
            assert(v == Value::List(items));
            assert forall|j: int| 0 <= j < items.len() implies one(#[trigger] items[j])
                == items[j] by {}
        }
    }
    let other = plain(means::Op::Eq, Case::Exact);
    let f = |x: Value| compare(w.env, w.module.tokenizers, p, one(a), x);
    let g = |x: Value| compare(w.env, w.module.tokenizers, other, a, x);
    assert(ours.map_values(f) =~= ours.map_values(g));
}

/// What the three counts and the values of a column come to is what `IN` says of the column.
proof fn lemma_in_column(
    q: Asked,
    w: World,
    v: Value,
    a: Value,
    items: Seq<Value>,
    values: Seq<Value>,
)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        one(a) == alone(v),
        are_those(items, values),
        plain_address(v),
        forall|i: int| 0 <= i < values.len() ==> plain_address(#[trigger] values[i]),
    ensures
        in_column(q, v, values) == all(
            seq![
                as_known(values.len() > 0),
                any(
                    seq![
                        looked(w, a, items),
                        all(seq![as_known(has_null(values)), Truth::Unknown]),
                    ],
                ),
            ],
        ),
{
    reveal(in_column);
    reveal(looked);
    reveal(are_those);
    reveal(has_null);
    let p = plain(means::Op::Eq, Case::Exact);
    let said = values.map_values(|x: Value| meet(q, Compare::Eq, v, x));
    let against = if items.len() == 0 {
        seq![Value::List(Seq::empty())]
    } else {
        items
    };
    let found = against.map_values(|x: Value| compare(w.env, w.module.tokenizers, p, a, x));
    let (x, y) = (looked(w, a, items), all(seq![as_known(has_null(values)), Truth::Unknown]));
    lemma_all_two(as_known(values.len() > 0), any(seq![x, y]));
    if values.len() == 0 {
        assert(said =~= Seq::empty());
        return;
    }
    assert forall|i: int| 0 <= i < said.len() implies (has_null(values) && #[trigger] said[i]
        == Truth::Unknown) || is_one_of(found, said[i]) by {
        if alone(values[i]) is Missing {
            lemma_meets_none(q, v, values[i]);
        } else {
            let j = choose|j: int|
                0 <= j < items.len() && key(#[trigger] items[j]) == key(alone(values[i]));
            lemma_meets(q, w, v, a, values[i], items[j]);
            assert(found[j] == said[i]);
        }
    }
    assert forall|j: int| 0 <= j < found.len() implies #[trigger] found[j] == Truth::Unknown
        || is_one_of(said, found[j]) by {
        if items.len() == 0 {
            lemma_none_found(w, a);
        } else {
            let i = choose|i: int| 0 <= i < values.len() && alone(#[trigger] values[i]) == items[j];
            lemma_meets(q, w, v, a, values[i], items[j]);
            assert(said[i] == found[j]);
        }
    }
    if has_null(values) {
        let i = choose|i: int| 0 <= i < values.len() && alone(#[trigger] values[i]) is Missing;
        lemma_meets_none(q, v, values[i]);
        assert(said[i] == Truth::Unknown);
    } else {
        assert(!(alone(values[0]) is Missing));
        assert(items.len() > 0);
        assert forall|j: int| 0 <= j < found.len() implies is_one_of(said, #[trigger] found[j]) by {
            let i = choose|i: int| 0 <= i < values.len() && alone(#[trigger] values[i]) == items[j];
            lemma_meets(q, w, v, a, values[i], items[j]);
            assert(said[i] == found[j]);
        }
    }
    lemma_gathered(said, found, has_null(values));
}

/// Whether a truth value is among some.
spec fn is_one_of(of: Seq<Truth>, t: Truth) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == t
}

/// `any` of the values of a column is `any` of each of them once, and unknown beside a null.
proof fn lemma_gathered(said: Seq<Truth>, found: Seq<Truth>, null: bool)
    requires
        forall|i: int|
            0 <= i < said.len() ==> (null && #[trigger] said[i] == Truth::Unknown) || is_one_of(
                found,
                said[i],
            ),
        forall|j: int|
            0 <= j < found.len() ==> #[trigger] found[j] == Truth::Unknown || is_one_of(
                said,
                found[j],
            ),
        null ==> is_one_of(said, Truth::Unknown),
        !null ==> forall|j: int| 0 <= j < found.len() ==> is_one_of(said, #[trigger] found[j]),
    ensures
        any(said) == any(seq![any(found), all(seq![as_known(null), Truth::Unknown])]),
{
    lemma_all_two(as_known(null), Truth::Unknown);
    lemma_any_two(any(found), all(seq![as_known(null), Truth::Unknown]));
    assert forall|t: Truth| said.contains(t) == #[trigger] is_one_of(said, t) by {}
    assert forall|t: Truth| found.contains(t) == #[trigger] is_one_of(found, t) by {}
    assert(is_one_of(said, Truth::True) == is_one_of(found, Truth::True));
    assert(is_one_of(said, Truth::Unknown) == (null || is_one_of(found, Truth::Unknown)));
}

/// A value meets no null, and no list, which is one.
proof fn lemma_meets_none(q: Asked, v: Value, of: Value)
    requires
        alone(of) is Missing,
    ensures
        meet(q, Compare::Eq, v, of) == Truth::Unknown,
{
}

/// Against an empty list nothing is decided.
proof fn lemma_none_found(w: World, a: Value)
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            plain(means::Op::Eq, Case::Exact),
            a,
            Value::List(Seq::empty()),
        ) == Truth::Unknown,
{
}

/// Two truth values.
pub(super) proof fn lemma_all_two(a: Truth, b: Truth)
    ensures
        all(seq![a, b]) == if a is False || b is False {
            Truth::False
        } else if a is Unknown || b is Unknown {
            Truth::Unknown
        } else {
            Truth::True
        },
{
    let of = seq![a, b];
    assert(of[0] == a && of[1] == b);
    assert(of.contains(a) && of.contains(b));
}

pub(super) proof fn lemma_any_two(a: Truth, b: Truth)
    ensures
        any(seq![a, b]) == if a is True || b is True {
            Truth::True
        } else if a is Unknown || b is Unknown {
            Truth::Unknown
        } else {
            Truth::False
        },
{
    let of = seq![a, b];
    assert(of[0] == a && of[1] == b);
    assert(of.contains(a) && of.contains(b));
}

/// A value meets one of a column as it compares with any that has the same key.
proof fn lemma_meets(q: Asked, w: World, v: Value, a: Value, of: Value, item: Value)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        one(a) == alone(v),
        !(alone(of) is Missing),
        !(item is Missing) && !(item is List),
        key(item) == key(alone(of)),
        plain_address(v),
        plain_address(of),
    ensures
        meet(q, Compare::Eq, v, of) == compare(
            w.env,
            w.module.tokenizers,
            plain(means::Op::Eq, Case::Exact),
            a,
            item,
        ),
{
    lemma_one_twice(v);
    lemma_one_twice(of);
}

/// What the plans hold of `x IN (FROM …)`, of one row.
#[verifier::spinoff_prover]
proof fn lemma_found_so(
    q: Asked,
    w: World,
    at: Scope,
    r: Predicate,
    whole: Predicate,
    every: Seq<Predicate>,
    any_of: Predicate,
    either: Seq<Predicate>,
    or_null: Predicate,
    both: Seq<Predicate>,
    asked: Term,
    those: Term,
    given: Val,
    node: formal::Json,
    under: Text,
    negated: bool,
    v: Value,
    values: Seq<Value>,
    rows: Table,
)
    requires
        every.len() == 2 && either.len() == 2 && both.len() == 2,
        every[1] == any_of,
        either[1] == or_null,
        crate::session::refers(node, under),
        // What each part says.
        forall|w: World, at: Scope, t: Truth| #[trigger]
            stays_truth(w, whole, at, t) ==> stays_truth(w, r, at, meaning::negate_if(negated, t)),
        forall|p: means::Predicate| #[trigger]
            says(whole.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                every,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(any_of.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                either,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(or_null.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                both,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(both[1].formal(), p) ==> p == means::Predicate::Lit(Truth::Unknown),
        forall|w: World, at: Scope, v: Value|
            reads(w, node, "rows"@, v) ==> #[trigger] says_more(w, every[0], at, v),
        forall|w: World, at: Scope, v: Value|
            reads(w, node, "nulls"@, v) ==> #[trigger] says_more(w, both[0], at, v),
        compares(
            either[0].formal(),
            asked.formal(),
            Op::Eq(None),
            each(seq![those]),
            Truth::Unknown.formal(),
        ),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, given.term, at, v)]
            worth(w, given.term, at, v) && (given.one ==> !(v is List)) ==> worth(
                w,
                asked,
                at,
                picked(given.one, v),
            ),
        forall|x: means::Term| #[trigger]
            says_term(those.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(node, *p) && c == "values"@ && params.len() == 0),
        // What is so of the run.
        q.env == w.env,
        q.own == w.module.tokenizers,
        stays_worth(w, given.term, at, v),
        given.one ==> !(v is List),
        is_one(false, v) ==> !(one(v) is List),
        plain_address(v),
        forall|i: int| 0 <= i < values.len() ==> plain_address(#[trigger] values[i]),
        has_table(w, under, rows),
        is_found(rows, values),
    ensures
        stays_truth(w, r, at, meaning::negate_if(negated, in_column(q, v, values))),
{
    let a = picked(given.one, v);
    lemma_picked(given.one, v);
    assert(stays_worth(w, asked, at, a)) by {
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            asked,
            here,
            a,
        ) by {
            assert(worth(w, given.term, here, v));
        }
    }
    let row = rows[0].row;
    lemma_reads(w, node, under, rows, "rows"@);
    lemma_reads(w, node, under, rows, "nulls"@);
    lemma_reads(w, node, under, rows, "values"@);
    let items = choose|items: Seq<Value>| #[trigger]
        are_those(items, values) && cell(row, "values"@) == one(Value::List(items));
    lemma_no_list(items, values);
    assert(says_more(w, every[0], at, cell(row, "rows"@)));
    assert(says_more(w, both[0], at, cell(row, "nulls"@)));
    lemma_stays_literal(w, both[1], at, Truth::Unknown);
    let ys = seq![as_known(has_null(values)), Truth::Unknown];
    lemma_stays_all(w, or_null, both, at, ys);
    lemma_stays_looked(w, either[0], asked, those, node, at, a, items);
    let xs = seq![looked(w, a, items), all(ys)];
    lemma_stays_any(w, any_of, either, at, xs);
    let ts = seq![as_known(values.len() > 0), any(xs)];
    lemma_stays_all(w, whole, every, at, ts);
    lemma_in_column(q, w, v, a, items, values);
}

/// What is found is there, and no list.
proof fn lemma_no_list(items: Seq<Value>, values: Seq<Value>)
    requires
        are_those(items, values),
    ensures
        forall|j: int|
            0 <= j < items.len() ==> !((#[trigger] items[j]) is Missing) && !(items[j] is List),
{
    reveal(are_those);
}

/// The value that is compared is the one of the field, and no list.
proof fn lemma_picked(is_alone: bool, v: Value)
    requires
        is_alone ==> !(v is List),
        is_one(false, v) ==> !(one(v) is List),
    ensures
        one(picked(is_alone, v)) == alone(v),
        !(one(picked(is_alone, v)) is List),
{
    lemma_one_twice(v);
}

/// The same of one row.
#[verifier::spinoff_prover]
proof fn lemma_truth_here(
    q: Asked,
    w: World,
    at: Scope,
    l: Lower<'_>,
    r: Predicate,
    whole: Predicate,
    every: Seq<Predicate>,
    any_of: Predicate,
    either: Seq<Predicate>,
    or_null: Predicate,
    both: Seq<Predicate>,
    asked: Term,
    those: Term,
    given: Val,
    node: formal::Json,
    of: Expr,
    left: Expr,
    negated: bool,
    sub: Pipeline,
    stands: Stands,
)
    requires
        of.says matches Says::InQuery(x, n, s) && *x == left && n == negated && *s == sub,
        proved(of),
        gives_expr(l, given, left, stands),
        every.len() == 2 && either.len() == 2 && both.len() == 2,
        every[1] == any_of,
        either[1] == or_null,
        crate::session::refers(node, found_under(sub.at, false)),
        // What each part says.
        forall|w: World, at: Scope, t: Truth| #[trigger]
            stays_truth(w, whole, at, t) ==> stays_truth(w, r, at, meaning::negate_if(negated, t)),
        forall|p: means::Predicate| #[trigger]
            says(whole.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                every,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(any_of.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                either,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(or_null.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                both,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(both[1].formal(), p) ==> p == means::Predicate::Lit(Truth::Unknown),
        forall|w: World, at: Scope, v: Value|
            reads(w, node, "rows"@, v) ==> #[trigger] says_more(w, every[0], at, v),
        forall|w: World, at: Scope, v: Value|
            reads(w, node, "nulls"@, v) ==> #[trigger] says_more(w, both[0], at, v),
        compares(
            either[0].formal(),
            asked.formal(),
            Op::Eq(None),
            each(seq![those]),
            Truth::Unknown.formal(),
        ),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, given.term, at, v)]
            worth(w, given.term, at, v) && (given.one ==> !(v is List)) ==> worth(
                w,
                asked,
                at,
                picked(given.one, v),
            ),
        forall|x: means::Term| #[trigger]
            says_term(those.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(node, *p) && c == "values"@ && params.len() == 0),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        finds_in(w, of),
    ensures
        stays_truth(w, r, at, said_of(q, of, stands)),
{
    hide(covered);
    hide(steady_under);
    hide(steady);
    hide(said_of);
    hide(gives_expr);
    hide(is_found);
    let v = meaning::value(q, left);
    let values = one_column(q.env, q.now, q.events, sub);
    lemma_left(l, q, w, at, of, left, sub, stands);
    lemma_left_worth(l, q, w, at, given, left, stands);
    let under = found_under(sub.at, false);
    let rows = choose|rows: Table| #[trigger] has_table(w, under, rows) && is_found(rows, values);
    lemma_found_so(
        q,
        w,
        at,
        r,
        whole,
        every,
        any_of,
        either,
        or_null,
        both,
        asked,
        those,
        given,
        node,
        under,
        negated,
        v,
        values,
        rows,
    );
    lemma_said_queried(q, of, stands);
}

/// The lowering of `x IN (FROM …)` says what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_truth_queried(
    l: Lower<'_>,
    r: Predicate,
    whole: Predicate,
    every: Seq<Predicate>,
    any_of: Predicate,
    either: Seq<Predicate>,
    or_null: Predicate,
    both: Seq<Predicate>,
    asked: Term,
    those: Term,
    given: Val,
    node: formal::Json,
    of: Expr,
    left: Expr,
    negated: bool,
    sub: Pipeline,
    stands: Stands,
)
    requires
        of.says matches Says::InQuery(x, n, s) && *x == left && n == negated && *s == sub,
        proved(of),
        gives_expr(l, given, left, stands),
        every.len() == 2 && either.len() == 2 && both.len() == 2,
        every[1] == any_of,
        either[1] == or_null,
        crate::session::refers(node, found_under(sub.at, false)),
        // What each part says.
        forall|w: World, at: Scope, t: Truth| #[trigger]
            stays_truth(w, whole, at, t) ==> stays_truth(w, r, at, meaning::negate_if(negated, t)),
        forall|p: means::Predicate| #[trigger]
            says(whole.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                every,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(any_of.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                either,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(or_null.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                both,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(both[1].formal(), p) ==> p == means::Predicate::Lit(Truth::Unknown),
        forall|w: World, at: Scope, v: Value|
            reads(w, node, "rows"@, v) ==> #[trigger] says_more(w, every[0], at, v),
        forall|w: World, at: Scope, v: Value|
            reads(w, node, "nulls"@, v) ==> #[trigger] says_more(w, both[0], at, v),
        compares(
            either[0].formal(),
            asked.formal(),
            Op::Eq(None),
            each(seq![those]),
            Truth::Unknown.formal(),
        ),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, given.term, at, v)]
            worth(w, given.term, at, v) && (given.one ==> !(v is List)) ==> worth(
                w,
                asked,
                at,
                picked(given.one, v),
            ),
        forall|x: means::Term| #[trigger]
            says_term(those.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(node, *p) && c == "values"@ && params.len() == 0),
    ensures
        truth_of(l, r, of, stands),
{
    hide(covered);
    hide(steady_under);
    hide(said_of);
    hide(fits);
    hide(finds_in);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, of, stands))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && finds_in(w, of) && !written_only(of) implies stays_truth(
        w,
        r,
        at,
        said_of(q, of, stands),
    ) by {
        lemma_truth_here(
            q,
            w,
            at,
            l,
            r,
            whole,
            every,
            any_of,
            either,
            or_null,
            both,
            asked,
            those,
            given,
            node,
            of,
            left,
            negated,
            sub,
            stands,
        );
    }
}

/// What a `ref` to the plan of this name reads.
proof fn lemma_reads(w: World, node: formal::Json, under: Text, rows: Table, name: Text)
    requires
        crate::session::refers(node, under),
        has_table(w, under, rows),
        rows.len() == 1,
    ensures
        reads(w, node, name, cell(rows[0].row, name)),
{
    assert forall|p: means::Plan, at: Scope| says_plan(node, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(got) && got.len() == 1 && cell(got[0].row, name) == cell(rows[0].row, name)) by {
        crate::told::plans::lemma_a_ref(node, under, p);
    }
}

/// The test of the left side for the values that are found.
proof fn lemma_stays_looked(
    w: World,
    r: Predicate,
    asked: Term,
    those: Term,
    node: formal::Json,
    at: Scope,
    a: Value,
    items: Seq<Value>,
)
    requires
        compares(
            r.formal(),
            asked.formal(),
            Op::Eq(None),
            each(seq![those]),
            Truth::Unknown.formal(),
        ),
        forall|x: means::Term| #[trigger]
            says_term(those.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(node, *p) && c == "values"@ && params.len() == 0),
        reads(w, node, "values"@, one(Value::List(items))),
        stays_worth(w, asked, at, a),
        !(one(a) is List),
        forall|j: int|
            0 <= j < items.len() ==> !((#[trigger] items[j]) is Missing) && !(items[j] is List),
    ensures
        stays_truth(w, r, at, looked(w, a, items)),
{
    let t = looked(w, a, items);
    let v = one(Value::List(items));
    let values = each(seq![those]);
    let missing = Truth::Unknown.formal();
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        lemma_read_cell(w, those, node, "values"@, v, here);
        assert(worth(w, asked, here, a));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            lemma_usual(r.formal(), asked.formal(), Op::Eq(None), values, missing, p);
            Truth::Unknown.lemma_reads();
            let of = p->Test_0;
            assert(values->List_0.len() == 1);
            assert(values->List_0[0] == those.formal());
            assert(says_term(values->List_0[0], of.values[0]));
            lemma_test_comes(w, of, here, a, seq![v]);
            lemma_looked(w, of, a, items);
        }
    }
}

/// What is asked of `x IN (FROM …)` is asked of `x`.
proof fn lemma_left(
    l: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    left: Expr,
    sub: Pipeline,
    stands: Stands,
)
    requires
        fits(l, q, w, at),
        of.says matches Says::InQuery(x, _, s) && *x == left && *s == sub,
        proved(of),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        finds_in(w, of),
    ensures
        proved(left),
        covered(q, stands.choosing, left),
        steady(q, stands, left),
        reads_found(w, sub),
        !written_only(left),
        plain_address(meaning::value(q, left)),
        is_one(false, meaning::value(q, left)) ==> !(one(meaning::value(q, left)) is List),
        forall|i: int|
            0 <= i < one_column(q.env, q.now, q.events, sub).len() ==> plain_address(
                #[trigger] one_column(q.env, q.now, q.events, sub)[i],
            ),
        q.env == w.env,
        q.own == w.module.tokenizers,
        q.now == w.run.now,
        q.events == events_seen(w.run),
{
    assert(agrees_queried(q, of)) by {
        reveal_with_fuel(everywhere, 2);
    }
}

/// What the left side of `x IN (FROM …)` is worth.
proof fn lemma_left_worth(
    l: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    given: Val,
    left: Expr,
    stands: Stands,
)
    requires
        fits(l, q, w, at),
        gives_expr(l, given, left, stands),
        proved(left),
        covered(q, stands.choosing, left),
        steady(q, stands, left),
        !written_only(left),
    ensures
        stays_worth(w, given.term, at, meaning::value(q, left)),
        given.one ==> !(meaning::value(q, left) is List),
{
}

/// What `x IN (FROM …)` says, wherever it stands.
proof fn lemma_said_queried(q: Asked, of: Expr, stands: Stands)
    requires
        of.says is InQuery,
    ensures
        of.says matches Says::InQuery(x, n, sub) ==> said_of(q, of, stands) == meaning::negate_if(
            n,
            in_column(q, meaning::value(q, *x), one_column(q.env, q.now, q.events, *sub)),
        ),
{
    if let Says::InQuery(x, n, sub) = of.says {
        let t = meaning::negate_if(
            n,
            in_column(q, meaning::value(q, *x), one_column(q.env, q.now, q.events, *sub)),
        );
        assert(meaning::value(q, of) == meaning::as_value(t));
        assert(meaning::as_truth(meaning::as_value(t)) == t);
        assert(meaning::holds(q, of) == t);
        assert(meaning::filtered(q, of) == t);
        assert(!meaning::lone_in(of));
        assert(meaning::one_test(q, of) is None) by {
            reveal(meaning::one_test);
        }
        assert(meaning::negation_truth(q, of) == opentide_semantics::truth::not(t));
    }
}

/// A value reads the same under a `NOT`.
pub(super) proof fn lemma_same_stands(l: Lower<'_>, r: Val, of: Expr, stands: Stands, whole: Stands)
    requires
        gives_expr(l, r, of, stands),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
    ensures
        gives_expr(l, r, of, whole),
{
    if !written_only(of) && !worth_of(l, r, of, whole) {
        let (q, w, at) = choose|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, whole.choosing, of) && steady(q, whole, of) && !(
            stays_worth(w, r.term, at, meaning::value(q, of)) && (r.one ==> !(meaning::value(
                q,
                of,
            ) is List)));
        assert(fits(l, q, w, at));
        super::condition_proof::lemma_steady(q, whole, stands, of);
        lemma_worth_there(l, r, of, stands, q, w, at);
    }
}

/// What a value is worth wherever its question may be asked, in one such place.
proof fn lemma_worth_there(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        worth_of(l, r, of, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        r.one ==> !(meaning::value(q, of) is List),
{
}

} // verus!
