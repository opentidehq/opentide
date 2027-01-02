//! What an expression around aggregates reads of the row that it is asked at (#5243): nothing,
//! where it is an aggregate's call alone.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, is_order};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::meaning::tables::grouped::{
    aggregate, aggregate_box, aggregated_of, boxed_aggregate, estimated, first_type, in_some_order,
    is_bare, limit_of, member, of_each_row, of_group, of_members, of_outcomes, one_value, places,
    stop_of, test_place, tests_at, values_at,
};
use super::meaning::tables::rows::{any_order, in_order_of};
use super::meaning::{
    Asked, Members, Tabled, argument_type, argument_types, call, call_type, chain_type, constant,
    constant_argument, declared, outside, own_function, plain, test, type_of, value,
};
use super::tree::{Argument, Expr, Function, Says};
use super::types::Type;

pub(in crate::kql) mod given;
pub(in crate::kql) mod percentiles;
pub(in crate::kql) mod rounds;
pub(in crate::kql) mod staged;
pub(in crate::kql) mod taken;
pub(in crate::kql) mod walked;

verus! {

// ------------------------------------------------------------------ its type
/// The type of an expression, and what the query settles of it, read neither the row nor the
/// group.
pub(in crate::kql) proof fn lemma_type_alike(a: Asked, b: Asked, e: Expr)
    requires
        a == (Asked { row: a.row, group: a.group, ..b }),
        a.group is Some <==> b.group is Some,
    ensures
        type_of(a, e) == type_of(b, e),
    decreases e, 2nat, 0nat,
{
    assert(outside(a) == outside(b));
    lemma_constant_alike(a, b, e);
    match e.says {
        Says::Chain(first, rest) => {
            lemma_chain_alike(a, b, e, rest@.len());
        },
        Says::Minus(x) | Says::Plus(x) => {
            lemma_type_alike(a, b, *x);
            lemma_constant_alike(a, b, *x);
        },
        Says::Call(c) => {
            assert(type_of(a, e) == call_type(a, e));
            assert(type_of(b, e) == call_type(b, e));
            match own_function(c) {
                Some(f) => {
                    lemma_declared_alike(a, b, f, f.takes@.len());
                },
                None => {
                    assert(super::meaning::tables::grouped::first_type(a, e)
                        == super::meaning::tables::grouped::first_type(b, e)) by {
                        assert(member(a, Seq::empty()) == member(b, Seq::empty()));
                        if c.args@.len() > 0 {
                            if let Argument::Of(x) = c.args@[0] {
                                assert(super::meaning::tables::grouped::first_type(a, e) == type_of(
                                    member(a, Seq::empty()),
                                    x,
                                ));
                                assert(super::meaning::tables::grouped::first_type(b, e) == type_of(
                                    member(b, Seq::empty()),
                                    x,
                                ));
                            }
                        }
                    }
                    assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] argument_type(
                        a,
                        e,
                        i,
                    ) == argument_type(b, e, i) by {
                        if let Argument::Of(x) = c.args@[i] {
                            lemma_type_alike(a, b, x);
                        }
                    }
                    lemma_arguments_alike(a, b, e, c);
                    if c.args@.len() > 0 {
                        if let Argument::Of(x) = c.args@[0] {
                            lemma_constant_alike(a, b, x);
                        }
                    }
                    assert(constant_argument(a, c, 0) == constant_argument(b, c, 0));
                },
            }
        },
        _ => {},
    }
}

/// The same types of each argument are the same types of all.
proof fn lemma_arguments_alike(a: Asked, b: Asked, e: Expr, c: super::tree::Call)
    requires
        e.says == Says::Call(c),
        forall|i: int|
            0 <= i < c.args@.len() ==> #[trigger] argument_type(a, e, i) == argument_type(b, e, i),
    ensures
        argument_types(a, e) == argument_types(b, e),
{
    reveal_with_fuel(argument_types, 2);
    assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] argument_types(a, e)[i]
        == argument_types(b, e)[i] by {
        assert(argument_types(a, e)[i] == argument_type(a, e, i));
        assert(argument_types(b, e)[i] == argument_type(b, e, i));
    }
    assert(argument_types(a, e) =~= argument_types(b, e));
}

proof fn lemma_chain_alike(a: Asked, b: Asked, e: Expr, n: nat)
    requires
        a == (Asked { row: a.row, group: a.group, ..b }),
        a.group is Some <==> b.group is Some,
    ensures
        chain_type(a, e, n) == chain_type(b, e, n),
    decreases e, 1nat, n,
{
    if let Says::Chain(first, rest) = e.says {
        if 0 < n <= rest@.len() {
            lemma_chain_alike(a, b, e, (n - 1) as nat);
            lemma_type_alike(a, b, rest@[n - 1].1);
        } else {
            lemma_type_alike(a, b, *first);
        }
    }
}

proof fn lemma_constant_alike(a: Asked, b: Asked, e: Expr)
    requires
        a == (Asked { row: a.row, group: a.group, ..b }),
    ensures
        constant(a, e) == constant(b, e),
    decreases e,
{
    assert(outside(a) == outside(b));
    if let Says::Minus(x) = e.says {
        lemma_constant_alike(a, b, *x);
    }
}

proof fn lemma_declared_alike(a: Asked, b: Asked, f: Function, n: nat)
    requires
        a.given == b.given,
    ensures
        declared(a, f, n) == declared(b, f, n),
    decreases n,
{
    if 0 < n <= f.takes@.len() {
        lemma_declared_alike(a, b, f, (n - 1) as nat);
    }
}

/// An expression around aggregates has, at every row of every group, the type that it has of no
/// rows.
pub(in crate::kql) proof fn lemma_around_type(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    r: Record,
    e: Expr,
)
    ensures
        type_of(of_members(q, t, rows, r), e) == type_of(of_group(q, t, Seq::empty()), e),
{
    lemma_type_alike(of_members(q, t, rows, r), of_group(q, t, Seq::empty()), e);
}

// ------------------------------------------------------------------ its values
/// What a bare aggregate may give of its group, it may give within an expression at any row.
pub(in crate::kql) proof fn lemma_bare_within(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    r: Record,
    e: Expr,
    f: Fate<Value>,
)
    requires
        is_bare(e),
        in_some_order(q, t, rows, e)(f),
    ensures
        value(of_members(q, t, rows, r), e)(f),
{
    let b = of_members(q, t, rows, r);
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, rows.len()) && (any_order(t) || order == places(rows.len())) && value(
            of_group(q, t, in_order_of(rows, order)),
            e,
        )(f);
    let turned = in_order_of(rows, order);
    let a = of_group(q, t, turned);
    let c = Asked { group: Some(Members { of: turned, free: false }), ..b };
    assert(value(a, e) == plain(a, e));
    assert(plain(a, e) == call(a, e));
    assert(value(b, e) == plain(b, e));
    assert(plain(b, e) == call(b, e));
    lemma_same_aggregate(a, c, e);
    if !any_order(t) {
        assert(turned =~= rows);
        assert(c == b);
    }
}

/// What an aggregate may come to at one row it may at the other.
#[verifier::spinoff_prover]
proof fn lemma_aggregate_go(a: Asked, b: Asked, e: Expr, f: Fate<Value>)
    requires
        a == (Asked { row: a.row, ..b }),
        aggregate(a, e)(f),
    ensures
        aggregate(b, e)(f),
{
    lemma_same_env(a, b);
    if let (Some(Members { of: rows, .. }), Says::Call(c)) = (a.group, e.says) {
        let (name, args, n) = (c.name@, c.args@.len(), rows.len());
        assert(member(a, Seq::empty()) == member(b, Seq::empty()));
        assert(limit_of(a, c) == limit_of(b, c)) by {
            reveal(limit_of);
        }
        if !boxed_aggregate(name) && !(name == "count"@ && args == 0) {
            let tested = test_place(name, args);
            let p = if name == "percentile"@ && args == 2 {
                match c.args@[1] {
                    Argument::Of(x) => constant(member(a, Seq::empty()), x),
                    _ => None,
                }
            } else {
                None
            };
            let reads = name != "countif"@;
            let limit = limit_of(a, c);
            reveal(aggregated_of);
            let (xs, ps) = choose|xs: Seq<Fate<Value>>, ps: Seq<Fate<Truth>>| #[trigger]
                of_each_row(n, xs, ps) && aggregated_of(
                    a,
                    e,
                    n,
                    reads,
                    tested,
                    limit,
                    p,
                    xs,
                    ps,
                    f,
                );
            lemma_same_outcomes(a, b, e, n, reads, tested, limit, p, xs, ps, f);
            assert(of_each_row(n, xs, ps) && aggregated_of(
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
            ));
        }
    }
}

/// An aggregate reads of what it is asked of only its group and what its arguments are asked of.
proof fn lemma_same_aggregate(a: Asked, b: Asked, e: Expr)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        aggregate(a, e) == aggregate(b, e),
{
    assert forall|f: Fate<Value>| #[trigger] aggregate(a, e)(f) == aggregate(b, e)(f) by {
        if aggregate(a, e)(f) {
            lemma_aggregate_go(a, b, e, f);
        }
        if aggregate(b, e)(f) {
            lemma_aggregate_go(b, a, e, f);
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

/// The values of an argument at each row of one are those of the other.
proof fn lemma_same_values_go(a: Asked, b: Asked, e: Expr, k: int, xs: Seq<Fate<Value>>)
    requires
        a == (Asked { row: a.row, ..b }),
        values_at(a, e, k, xs),
    ensures
        values_at(b, e, k, xs),
{
    reveal(values_at);
    if let (Some(Members { of: rows, .. }), Says::Call(c)) = (a.group, e.says) {
        match c.args@[k] {
            Argument::Of(x) => {
                assert forall|i: int| 0 <= i < rows.len() implies value(member(b, rows[i]), x)(
                    #[trigger] xs[i],
                ) by {
                    assert(member(a, rows[i]) == member(b, rows[i]));
                    assert(value(member(a, rows[i]), x)(xs[i]));
                }
            },
            Argument::Named(_, Some(x), _) => {
                assert forall|i: int| 0 <= i < rows.len() implies value(member(b, rows[i]), x)(
                    #[trigger] xs[i],
                ) by {
                    assert(member(a, rows[i]) == member(b, rows[i]));
                    assert(value(member(a, rows[i]), x)(xs[i]));
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_same_values(a: Asked, b: Asked, e: Expr, k: int, xs: Seq<Fate<Value>>)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        values_at(a, e, k, xs) == values_at(b, e, k, xs),
{
    if values_at(a, e, k, xs) {
        lemma_same_values_go(a, b, e, k, xs);
    }
    if values_at(b, e, k, xs) {
        lemma_same_values_go(b, a, e, k, xs);
    }
}

/// The outcomes of a test at each row of one are those of the other.
proof fn lemma_same_tests_go(a: Asked, b: Asked, e: Expr, k: int, ps: Seq<Fate<Truth>>)
    requires
        a == (Asked { row: a.row, ..b }),
        tests_at(a, e, k, ps),
    ensures
        tests_at(b, e, k, ps),
{
    reveal(tests_at);
    if let (Some(Members { of: rows, .. }), Says::Call(c)) = (a.group, e.says) {
        match c.args@[k] {
            Argument::Of(x) => {
                assert forall|i: int| 0 <= i < rows.len() implies test(member(b, rows[i]), x)(
                    #[trigger] ps[i],
                ) by {
                    assert(member(a, rows[i]) == member(b, rows[i]));
                    assert(test(member(a, rows[i]), x)(ps[i]));
                }
            },
            _ => {
                if rows.len() > 0 {
                    let f = ps[0];
                    assert(ps.contains(f));
                }
            },
        }
        assert(b.group == a.group);
        assert(ps.len() == rows.len());
        assert(0 <= k < c.args@.len());
        assert(c.args@[k] is Of || rows.len() == 0);
        if let Argument::Of(x) = c.args@[k] {
            assert(forall|i: int|
                0 <= i < rows.len() ==> test(member(b, rows[i]), x)(#[trigger] ps[i]));
            assert(tests_at(b, e, k, ps));
        } else {
            assert(tests_at(b, e, k, ps));
        }
    }
}

proof fn lemma_same_tests(a: Asked, b: Asked, e: Expr, k: int, ps: Seq<Fate<Truth>>)
    requires
        a == (Asked { row: a.row, ..b }),
    ensures
        tests_at(a, e, k, ps) == tests_at(b, e, k, ps),
{
    if tests_at(a, e, k, ps) {
        lemma_same_tests_go(a, b, e, k, ps);
    }
    if tests_at(b, e, k, ps) {
        lemma_same_tests_go(b, a, e, k, ps);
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

/// What the outcomes of an aggregate are made of.
#[verifier::spinoff_prover]
proof fn lemma_outcomes_are(
    q: Asked,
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
    ensures
        aggregated_of(q, e, n, reads, tested, limit, p, xs, ps, f) == {
            &&& if reads {
                values_at(q, e, 0, xs)
            } else {
                xs == Seq::new(n, |i: int| Ok::<Value, Stop>(Value::Missing))
            }
            &&& match tested {
                Some(k) => tests_at(q, e, k, ps),
                None => ps.len() == n,
            }
            &&& match (stop_of(xs), stop_of(ps)) {
                (Some(stop), _) => f == Err::<Value, Stop>(stop),
                (None, Some(stop)) => f == Err::<Value, Stop>(stop),
                (None, None) => of_outcomes(
                    q,
                    e,
                    n,
                    xs,
                    if tested is Some {
                        Some(ps)
                    } else {
                        None
                    },
                    limit,
                    p,
                )(f),
            }
        },
{
    reveal(aggregated_of);
    reveal(values_at);
    reveal(tests_at);
    reveal(of_outcomes);
}

/// What such outcomes come to, by their type.
proof fn lemma_come_to(
    q: Asked,
    e: Expr,
    n: nat,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    limit: Option<int>,
    p: Option<Value>,
)
    ensures
        of_outcomes(q, e, n, xs, ps, limit, p) == one_value(
            q,
            match e.says {
                Says::Call(c) => c.name@,
                _ => Seq::empty(),
            },
            n,
            first_type(q, e),
            xs,
            ps,
            limit,
            p,
        ),
{
    reveal(of_outcomes);
    reveal(first_type);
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
    lemma_outcomes_are(a, e, n, reads, tested, limit, p, xs, ps, f);
    lemma_outcomes_are(b, e, n, reads, tested, limit, p, xs, ps, f);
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
    lemma_come_to(a, e, n, xs, told, limit, p);
    lemma_come_to(b, e, n, xs, told, limit, p);
    lemma_same_one_value(a, b, name, n, first_type(a, e), xs, told, limit, p);
    assert(of_outcomes(a, e, n, xs, told, limit, p) == of_outcomes(b, e, n, xs, told, limit, p));
}

} // verus!
