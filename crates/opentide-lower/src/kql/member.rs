//! `a.b` (#5243): what the lowering makes of a member is what KQL means by it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Env, Fate, Scope, Stop};
use opentide_semantics::function::{call, function, present, some_list, some_missing};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, gathered, listed, one};
use vstd::prelude::*;

use super::meaning::loose;
use super::meaning::values::{self, mapped, property, reading, readings};
use super::rows::no_constant;
use super::texts::reads::{
    lemma_comes_through, lemma_made_get, lemma_made_least, lemma_single, lemma_two,
};
use super::types::Type;
use crate::called::lemma_calls;
use crate::form::{Term, Value as _};
use crate::made::{call_json, each};
use crate::told::outcomes::{
    Comes, called, drawn, in_order, just, nothing_own, of_each, worth_any,
};

verus! {

/// What a value has under a name, where a list of one is its element.
pub(in crate::kql) open spec fn looked(a: Comes, name: Text) -> Comes {
    mapped(a, |v: Value| property(one(v), name))
}

/// What the lowering makes of `x.name`: what `x` has under the name, and nothing where it is
/// a list.
pub(in crate::kql) open spec fn is_member(x: Term, name: Term, r: Term) -> bool {
    &&& no_constant(r.formal())
    &&& forall|w: World, at: Scope, a: Comes, s: Text|
        #![trigger worth_any(w, x, at, a), just(Value::Str(s))]
        worth_any(w, x, at, a) && worth_any(w, name, at, just(Value::Str(s))) ==> worth_any(
            w,
            r,
            at,
            looked(a, s),
        )
}

/// A value itself, and nothing for a list of several.
spec fn single(v: Value) -> Value {
    if one(v) is List {
        Value::Missing
    } else {
        one(v)
    }
}

/// `least` of one value.
proof fn lemma_least(e: Env, v: Value)
    ensures
        call(e, means::Function::Least, seq![v], false, nothing_own()) == Ok::<Value, Stop>(
            single(v),
        ),
{
    reveal(call);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    let left = present(own);
    let keeps = |v: Value| !(v is Missing);
    assert(own =~= Seq::<Value>::empty().push(one(v)));
    reveal_with_fuel(Seq::filter, 2);
    assert(own.drop_last() =~= Seq::<Value>::empty());
    if one(v) is Missing {
        assert(left =~= Seq::<Value>::empty());
        assert(!some_list(left, 0));
    } else {
        assert(left =~= seq![one(v)]);
        assert(left[0] == one(v));
        assert(some_list(left, 0) == (one(v) is List));
    }
}

/// `get` of a name, from what is no list.
proof fn lemma_get(e: Env, v: Value, name: Text)
    requires
        !(v is List),
    ensures
        call(e, means::Function::Get, seq![v, Value::Str(name)], false, nothing_own()) == Ok::<
            Value,
            Stop,
        >(property(v, name)),
{
    reveal(call);
    reveal(function);
    let args = seq![v, Value::Str(name)];
    assert(args[0] == v && args[1] == Value::Str(name));
    if v is Missing {
        assert(some_missing(args));
    } else {
        assert(!some_missing(args));
        assert(one(args[1]) == Value::Str(name));
        if !(v is Map) {
            let look = |x: Value|
                if one(x) is Map {
                    opentide_semantics::value::value_at(one(x)->Map_0, name)
                } else {
                    Value::Missing
                };
            let found = listed(v).map_values(look);
            assert(found =~= seq![Value::Missing]);
            lemma_nothing_gathered();
        }
    }
}

/// Nothing found is nothing.
proof fn lemma_nothing_gathered()
    ensures
        gathered(seq![Value::Missing]) == Value::Missing,
{
    let parts = seq![Value::Missing].map_values(|v: Value| listed(v));
    assert(parts =~= seq![seq![Value::Missing]]);
    parts.lemma_flatten_one_element();
    let all = parts.flatten();
    assert(all =~= seq![Value::Missing]);
    let keeps = |v: Value| !(v is Missing);
    reveal_with_fuel(Seq::filter, 2);
    assert(all.drop_last() =~= Seq::<Value>::empty());
    assert(all.filter(keeps) =~= Seq::<Value>::empty());
}

/// The two calls come to what the value has under the name.
pub(in crate::kql) proof fn lemma_looked(
    w: World,
    x: Term,
    least: Term,
    name: Term,
    r: Term,
    at: Scope,
    a: Comes,
    s: Text,
)
    requires
        least.formal() == call_json("least"@, each(seq![x])),
        r.formal() == call_json("get"@, each(seq![least, name])),
        worth_any(w, x, at, a),
        worth_any(w, name, at, just(Value::Str(s))),
    ensures
        worth_any(w, r, at, looked(a, s)),
{
    let alone = mapped(a, |v: Value| single(v));
    let f = means::Function::Least;
    lemma_made_least(least, seq![x]);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(seq![a], called(w.env, f, false))(out) implies alone(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(seq![a], fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(seq![a][0](fates[0]));
        lemma_single(fates);
        assert(a(fates[0]));
        if let Ok(v) = fates[0] {
            lemma_least(w.env, v);
        }
    }
    lemma_comes_through(w, least, f, seq![x], at, seq![a], alone);
    let g = means::Function::Get;
    let may = seq![alone, just(Value::Str(s))];
    lemma_made_get(r, seq![least, name]);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called(w.env, g, false))(out) implies looked(a, s)(out) by {
        let module = called(w.env, g, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]) && may[1](fates[1]));
        lemma_two(fates);
        let first = choose|first: Fate<Value>| #[trigger]
            a(first) && match first {
                Ok(v) => just(single(v))(fates[0]),
                Err(stop) => fates[0] == Err::<Value, Stop>(stop),
            };
        assert(a(first));
        if let Ok(v) = first {
            lemma_get(w.env, single(v), s);
            assert(property(single(v), s) == property(one(v), s));
        }
    }
    lemma_comes_through(w, r, g, seq![least, name], at, may, looked(a, s));
}

/// A call of `get` is no constant.
pub(in crate::kql) proof fn lemma_get_made(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("get"@, each(args)),
    ensures
        no_constant(r.formal()),
{
    lemma_calls("get"@, each(args));
    reveal_strlit("row");
    reveal_strlit("const");
    reveal_strlit("call");
    reveal_strlit("args");
}

/// What a value of several types has under a name, where the query does not write it, is what
/// KQL means by the member.
pub(in crate::kql) proof fn lemma_looked_means(a: Comes, ty: Type, name: Text, out: Fate<Value>)
    requires
        loose(ty),
        looked(a, name)(out),
    ensures
        values::member(a, ty, false, name)(out),
{
    let first = choose|first: Fate<Value>| #[trigger]
        a(first) && match first {
            Ok(v) => just(property(one(v), name))(out),
            Err(stop) => out == Err::<Value, Stop>(stop),
        };
    let read = readings(a, ty, false, false);
    if let Ok(v) = first {
        assert(reading(v, false, one(v)));
        assert(read(Ok::<Value, Stop>(one(v))));
    } else {
        assert(read(first));
    }
}

/// The same of `a["name"]`.
pub(in crate::kql) proof fn lemma_named_means(a: Comes, ty: Type, name: Text, out: Fate<Value>)
    requires
        loose(ty),
        looked(a, name)(out),
    ensures
        values::indexed(a, ty, false, just(Value::Str(name)))(out),
{
    let first = choose|first: Fate<Value>| #[trigger]
        a(first) && match first {
            Ok(v) => just(property(one(v), name))(out),
            Err(stop) => out == Err::<Value, Stop>(stop),
        };
    if let Ok(v) = first {
        let alone = just(v);
        assert(alone(Ok::<Value, Stop>(v)));
        assert(looked(alone, name)(out));
        lemma_looked_means(alone, ty, name, out);
        let key = Ok::<Value, Stop>(Value::Str(name));
        assert(just(Value::Str(name))(key));
        assert(one(Value::Str(name)) == Value::Str(name));
    }
}

} // verus!
