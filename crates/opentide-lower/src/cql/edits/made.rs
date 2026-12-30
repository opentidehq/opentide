//! What the terms that [`super`] builds are worth: what the module's function gives for each
//! value its arguments may have.
#![cfg_attr(not(verus_keep_ghost), allow(unused_imports))]
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, group_text, length, reads_lists, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit as Unit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::of_calls;
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::words::TextUnit;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// A call of one string by a function that reads no list: no value for a missing one, else what the
/// function gives.
pub proof fn lemma_one_string(
    e: Env,
    f: means::Function,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one_string(v),
        !reads_lists(f),
        !(f is Concat),
        !(f is Bin),
    ensures
        call(e, f, seq![v], false, inner) == if v is Missing {
            Ok::<Value, Stop>(Value::Missing)
        } else {
            function(e, f, seq![v], inner)
        },
{
    hide(function);
    reveal(call);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![v]);
    if v is Missing {
        assert(own[0] is Missing);
        assert(some_missing(own));
    } else {
        assert(!some_missing(own));
        assert(!some_list(own, 0));
    }
}

/// `length` of a string.
pub proof fn lemma_length_out(e: Env, unit: Unit, v: Value)
    requires
        one_string(v),
    ensures
        comes_out(
            e,
            means::Function::Length { unit: means::Choice::Set(unit) },
            seq![v],
            if v is Missing {
                Value::Missing
            } else {
                int_value(length(as_text(v)->0, unit) as int)
            },
        ),
{
    let f = means::Function::Length { unit: means::Choice::Set(unit) };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, seq![v], false, inner) == Ok::<Value, Stop>(
            if v is Missing {
                Value::Missing
            } else {
                int_value(length(as_text(v)->0, unit) as int)
            },
        ) by {
        lemma_one_string(e, f, v, inner);
        if !(v is Missing) {
            reveal(function);
            assert(taken(e, means::Choice::Set(unit)) == unit);
            assert(as_text(v) is Some);
            assert(group_text(as_text(seq![v][0])) == as_text(v)->0);
        }
    }
}

/// A `length` call with its unit is that function of its arguments.
pub proof fn lemma_length_node(first: formal::Json, r: Term, args: Seq<Term>, unit: TextUnit)
    requires
        first == call_json("length"@, each(args)),
        put_in(first, "unit"@, unit.formal(), r.formal()),
    ensures
        made_call(r, means::Function::Length { unit: means::Choice::Set(unit) }, args),
{
    letters!["unit" "call" "args" "lists" "field" "const" "row" "length"];
    unit.lemma_reads();
    lemma_calls("length"@, each(args));
    lemma_option(first, "length"@, each(args), "unit"@, unit.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Length {
        unit: means::Choice::Set(unit),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "length"@, each(args), x);
        reveal(form::function_form);
        reveal(form::length_form);
    }
}

/// A `length` of one term is worth the length of its value.
pub proof fn lemma_length_worth(
    first: formal::Json,
    r: Term,
    arg: Term,
    unit: TextUnit,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        first == call_json("length"@, each(seq![arg])),
        put_in(first, "unit"@, unit.formal(), r.formal()),
        worth(w, arg, at, v),
        one_string(v),
    ensures
        worth(
            w,
            r,
            at,
            if v is Missing {
                Value::Missing
            } else {
                int_value(length(as_text(v)->0, unit) as int)
            },
        ),
{
    lemma_length_node(first, r, seq![arg], unit);
    lemma_length_out(w.env, unit, v);
    assert(seq![arg].len() == 1);
    assert forall|i: int| 0 <= i < seq![arg].len() implies worth(
        w,
        #[trigger] seq![arg][i],
        at,
        seq![v][i],
    ) by {}
    lemma_call_worth(
        w,
        r,
        means::Function::Length { unit: means::Choice::Set(unit) },
        seq![arg],
        at,
        seq![v],
        if v is Missing {
            Value::Missing
        } else {
            int_value(length(as_text(v)->0, unit) as int)
        },
    );
}

} // verus!
