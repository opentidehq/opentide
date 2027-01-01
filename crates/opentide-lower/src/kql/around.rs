//! What an expression around aggregates reads of the row that it is asked at (#5243): nothing,
//! where it is an aggregate's call alone.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::Fate;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::meaning::tables::grouped::{
    aggregate, aggregate_box, aggregated_of, estimated, first_type, is_bare, limit_of, member,
    of_group, of_outcomes, one_value, tests_at, values_at,
};
use super::meaning::tables::on_row;
use super::meaning::{Asked, Tabled, call, plain, test, type_of, value};
use super::tree::{Argument, Expr, Says};
use super::types::Type;

verus! {

/// A bare aggregate comes to what it does of its group, at whichever row it is asked.
pub(in crate::kql) proof fn lemma_bare_reads_no_row(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    r: Record,
    e: Expr,
)
    requires
        is_bare(e),
    ensures
        value(Asked { group: Some(rows), ..on_row(q, t, r) }, e) == value(of_group(q, t, rows), e),
{
    let a = Asked { group: Some(rows), ..on_row(q, t, r) };
    let b = of_group(q, t, rows);
    lemma_same_aggregate(a, b, e);
    assert(value(a, e) == plain(a, e));
    assert(value(b, e) == plain(b, e));
    assert(plain(a, e) == call(a, e));
    assert(plain(b, e) == call(b, e));
}

/// An aggregate reads of what it is asked of only its group and what its arguments are asked of.
proof fn lemma_same_aggregate(a: Asked, b: Asked, e: Expr)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        aggregate(a, e) == aggregate(b, e),
{
    assert forall|f: Fate<Value>| #[trigger] aggregate(a, e)(f) == aggregate(b, e)(f) by {
        lemma_same_env(a, b);
        assert forall|
            n: nat,
            reads: bool,
            tested: Option<int>,
            limit: Option<int>,
            p: Option<Value>,
            xs,
            ps,
        |
            #![trigger aggregated_of(a, e, n, reads, tested, limit, p, xs, ps, f)]
            #![trigger aggregated_of(b, e, n, reads, tested, limit, p, xs, ps, f)]
            aggregated_of(a, e, n, reads, tested, limit, p, xs, ps, f) == aggregated_of(
                b,
                e,
                n,
                reads,
                tested,
                limit,
                p,
                xs,
                ps,
                f,
            ) by {
            lemma_same_outcomes(a, b, e, n, reads, tested, limit, p, xs, ps, f);
        }
        if let (Some(rows), Says::Call(c)) = (a.group, e.says) {
            reveal(limit_of);
            assert(member(a, Seq::empty()) == member(b, Seq::empty()));
            assert(limit_of(a, c) == limit_of(b, c));
        }
    }
    assert(aggregate(a, e) =~= aggregate(b, e));
}

/// A box and an estimate are the environment's answers.
proof fn lemma_same_env(a: Asked, b: Asked)
    requires
        a.env == b.env,
    ensures
        forall|x: Value| #[trigger] estimated(a, x) == estimated(b, x),
        forall|name: Text| #[trigger] aggregate_box(a, name) == aggregate_box(b, name),
{
    assert forall|x: Value| #[trigger] estimated(a, x) == estimated(b, x) by {
        assert(estimated(a, x) =~= estimated(b, x));
    }
    assert forall|name: Text| #[trigger] aggregate_box(a, name) == aggregate_box(b, name) by {
        assert(aggregate_box(a, name) =~= aggregate_box(b, name));
    }
}

proof fn lemma_same_one_value(
    a: Asked,
    b: Asked,
    name: Text,
    n: nat,
    ty: Type,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    limit: Option<int>,
    p: Option<Value>,
)
    requires
        a.env == b.env,
    ensures
        one_value(a, name, n, ty, xs, ps, limit, p) == one_value(b, name, n, ty, xs, ps, limit, p),
{
    reveal(one_value);
    lemma_same_env(a, b);
}

/// The values of an argument at each row.
#[verifier::spinoff_prover]
proof fn lemma_same_values(a: Asked, b: Asked, e: Expr, k: int, xs: Seq<Fate<Value>>)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        values_at(a, e, k, xs) == values_at(b, e, k, xs),
{
    reveal(values_at);
    if let (Some(rows), Says::Call(c)) = (a.group, e.says) {
        if values_at(a, e, k, xs) {
            assert forall|i: int| 0 <= i < rows.len() implies match c.args@[k] {
                Argument::Of(x) => value(member(b, rows[i]), x)(#[trigger] xs[i]),
                Argument::Named(_, Some(x), _) => value(member(b, rows[i]), x)(xs[i]),
                _ => false,
            } by {
                assert(member(a, rows[i]) == member(b, rows[i]));
            }
        }
        if values_at(b, e, k, xs) {
            assert forall|i: int| 0 <= i < rows.len() implies match c.args@[k] {
                Argument::Of(x) => value(member(a, rows[i]), x)(#[trigger] xs[i]),
                Argument::Named(_, Some(x), _) => value(member(a, rows[i]), x)(xs[i]),
                _ => false,
            } by {
                assert(member(a, rows[i]) == member(b, rows[i]));
            }
        }
    }
}

/// The same of a test.
#[verifier::spinoff_prover]
proof fn lemma_same_tests(a: Asked, b: Asked, e: Expr, k: int, ps: Seq<Fate<Truth>>)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        tests_at(a, e, k, ps) == tests_at(b, e, k, ps),
{
    reveal(tests_at);
    if let (Some(rows), Says::Call(c)) = (a.group, e.says) {
        if tests_at(a, e, k, ps) {
            assert forall|i: int| 0 <= i < rows.len() implies match c.args@[k] {
                Argument::Of(x) => test(member(b, rows[i]), x)(#[trigger] ps[i]),
                _ => false,
            } by {
                assert(member(a, rows[i]) == member(b, rows[i]));
            }
        }
        if tests_at(b, e, k, ps) {
            assert forall|i: int| 0 <= i < rows.len() implies match c.args@[k] {
                Argument::Of(x) => test(member(a, rows[i]), x)(#[trigger] ps[i]),
                _ => false,
            } by {
                assert(member(a, rows[i]) == member(b, rows[i]));
            }
        }
    }
}

/// The type of the first argument.
proof fn lemma_same_first_type(a: Asked, b: Asked, e: Expr)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        first_type(a, e) == first_type(b, e),
{
    reveal(first_type);
    assert(member(a, Seq::empty()) == member(b, Seq::empty()));
}

proof fn lemma_same_outcomes(
    a: Asked,
    b: Asked,
    e: Expr,
    n: nat,
    reads: bool,
    tested: Option<int>,
    limit: Option<int>,
    p: Option<Value>,
    xs: Seq<Fate<Value>>,
    ps: Seq<Fate<Truth>>,
    f: Fate<Value>,
)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        aggregated_of(a, e, n, reads, tested, limit, p, xs, ps, f) == aggregated_of(
            b,
            e,
            n,
            reads,
            tested,
            limit,
            p,
            xs,
            ps,
            f,
        ),
{
    reveal_with_fuel(aggregated_of, 2);
    reveal(of_outcomes);
    lemma_same_values(a, b, e, 0, xs);
    if let Some(k) = tested {
        lemma_same_tests(a, b, e, k, ps);
    }
    lemma_same_first_type(a, b, e);
    let told = if tested is Some {
        Some(ps)
    } else {
        None
    };
    let name = match e.says {
        Says::Call(c) => c.name@,
        _ => Seq::empty(),
    };
    lemma_same_one_value(a, b, name, n, first_type(a, e), xs, told, limit, p);
    assert(of_outcomes(a, e, n, xs, told, limit, p) == of_outcomes(b, e, n, xs, told, limit, p));
}

} // verus!
