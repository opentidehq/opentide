//! `-x` (#5243): the product with -1 that the lowering makes is what KQL means by it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop, both};
use opentide_semantics::function::{call, function, some_list};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::number::{Operation, arithmetic, rounded};
use opentide_semantics::text::fits;
use opentide_semantics::value::{Value, one};
use opentide_semantics::words::Half;
use vstd::prelude::*;

use super::meaning::values::{mapped, negated};
use super::rows::no_constant;
use super::texts::reads::{
    lemma_comes_through, lemma_made_multiply, lemma_of_nothing, lemma_of_values, lemma_two,
};
use super::tree::{Expr, Says};
use super::types::Type;
use crate::called::{lemma_calls, lemma_one_again, made_call};
use crate::form::{Constant, Term, Value as _};
use crate::made::{call_json, each};
use crate::told::outcomes::{
    Comes, called, drawn, in_order, just, nothing_own, of_each, worth_any,
};

verus! {

/// Whether a type is one that KQL negates.
pub(in crate::kql) open spec fn has_minus(ty: Type) -> bool {
    super::meaning::number_type(ty) || ty == Type::Span
}

/// Whether an expression is a literal whole number or span whose minus 64 bits hold.
pub(in crate::kql) open spec fn writes_minus(of: Expr) -> bool {
    of.says matches Says::Literal(l) && match l.value {
        Some((Constant::Int(n), _)) => n != i64::MIN,
        Some((Constant::Duration(d), _)) => d.0 != i64::MIN,
        _ => false,
    }
}

/// Whether a constant of a type is the minus of a literal.
pub(in crate::kql) open spec fn is_minus_written(of: Expr, c: Constant, ty: Type) -> bool {
    writes_minus(of) && (of.says matches Says::Literal(l) && match (l.value, c) {
        (Some((Constant::Int(n), said)), Constant::Int(m)) => said == ty && m == -n,
        (Some((Constant::Duration(d), said)), Constant::Duration(m)) => said == ty && m.0 == -d.0,
        _ => false,
    })
}

/// What a constant comes to, negated, is the one value.
pub(in crate::kql) proof fn lemma_negated_constant(v: Value, minus: Value, ty: Type)
    requires
        has_minus(ty),
        match (v, minus) {
            (Value::Int(n), Value::Int(m)) => m == -n && fits(m),
            (Value::Duration(n), Value::Duration(m)) => m == -n && fits(m),
            _ => false,
        },
    ensures
        negated(just(v), ty) == just(minus),
{
    let f = |v: Value| arithmetic(Operation::Multiply, one(v), Value::Int(-1));
    if let Value::Duration(n) = v {
        assert(rounded(n * -1, 1, Half::Even) == -n);
    }
    assert(f(v) == minus);
    let made = mapped(just(v), f);
    assert forall|out: Fate<Value>| #[trigger] made(out) <==> just(minus)(out) by {
        assert(just(v)(Ok::<Value, Stop>(v)));
    }
    assert(made =~= just(minus));
}

/// What the lowering makes of `-x`, where the query does not write `x`: the product with -1.
pub(in crate::kql) open spec fn is_negated(x: Term, ty: Type, r: (Term, Type)) -> bool {
    get(x.formal(), "const"@) is None && has_minus(ty) ==> {
        &&& r.1 == (if ty == Type::Int {
            Type::Long
        } else {
            ty
        })
        &&& no_constant(r.0.formal())
        &&& forall|w: World, at: Scope, a: Comes| #[trigger]
            worth_any(w, x, at, a) ==> worth_any(w, r.0, at, negated(a, ty))
    }
}

/// The function that is the product of two values.
proof fn lemma_function(e: Env, of: Seq<Value>)
    requires
        of.len() == 2,
    ensures
        function(e, means::Function::Multiply, of, nothing_own()) == Ok::<Value, Stop>(
            arithmetic(Operation::Multiply, of[0], of[1]),
        ),
{
    hide(arithmetic);
    reveal(function);
}

/// Of a list there is no product.
proof fn lemma_of_a_list(e: Env, args: Seq<Value>)
    requires
        args.len() == 2,
        one(args[0]) is List,
        !(one(args[1]) is Missing),
    ensures
        call(e, means::Function::Multiply, args, false, nothing_own()) == Ok::<Value, Stop>(
            Value::Missing,
        ),
{
    reveal(call);
    let of = args.map_values(|v: Value| one(v));
    assert(of[0] is List);
    assert(some_list(of, 0));
}

/// A value multiplied by a whole number.
proof fn lemma_product(e: Env, a: Value, n: int)
    ensures
        called(e, means::Function::Multiply, false)(seq![a, Value::Int(n)]) == Ok::<Value, Stop>(
            arithmetic(Operation::Multiply, one(a), Value::Int(n)),
        ),
{
    let f = means::Function::Multiply;
    let args = seq![a, Value::Int(n)];
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= seq![one(a), Value::Int(n)]);
    assert(args[0] == a && args[1] == Value::Int(n));
    if one(a) is Missing {
        lemma_of_nothing(e, f, args, nothing_own(), 0);
    } else if one(a) is List {
        lemma_of_a_list(e, args);
        lemma_one_again(a);
    } else {
        assert forall|i: int| 0 <= i < args.len() implies !(one(#[trigger] args[i]) is Missing)
            && !(one(args[i]) is List) by {}
        lemma_of_values(e, f, args, nothing_own());
        lemma_function(e, own);
    }
}

/// A call of `multiply` is no constant.
pub(in crate::kql) proof fn lemma_product_made(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("multiply"@, each(args)),
    ensures
        made_call(r, means::Function::Multiply, args),
        no_constant(r.formal()),
{
    lemma_made_multiply(r, args);
    lemma_calls("multiply"@, each(args));
    reveal_strlit("row");
    reveal_strlit("call");
    reveal_strlit("args");
}

/// The product with -1 comes to the negated value.
pub(in crate::kql) proof fn lemma_minus_one(
    w: World,
    r: Term,
    x: Term,
    minus_one: Term,
    at: Scope,
    a: Comes,
    ty: Type,
)
    requires
        r.formal() == call_json("multiply"@, each(seq![x, minus_one])),
        worth_any(w, x, at, a),
        worth_any(w, minus_one, at, just(Value::Int(-1))),
        has_minus(ty),
    ensures
        worth_any(w, r, at, negated(a, ty)),
        no_constant(r.formal()),
{
    let args = seq![x, minus_one];
    let may = seq![a, just(Value::Int(-1))];
    let f = means::Function::Multiply;
    let more = negated(a, ty);
    lemma_product_made(r, args);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]) && may[1](fates[1]));
        lemma_two(fates);
        if let Ok(v) = fates[0] {
            lemma_product(w.env, v, -1);
            assert(a(Ok::<Value, Stop>(v)));
        } else {
            assert(a(fates[0]));
        }
    }
    lemma_comes_through(w, r, f, args, at, may, more);
}

} // verus!
