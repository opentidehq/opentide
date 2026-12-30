//! What `coalesce` tells of a field that is filled in, and stages that set one field
//! after another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each as each_term, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::{Events, May, all_alike, behind, each_by};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! spelled {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether `coalesce` passes over a value, as one that is not there or is no text.
pub open spec fn passed_over(v: Value) -> bool {
    v is Missing || v == Value::Str(Seq::empty())
}

/// What a field holds once it has a default: `value` where it held nothing, or the
/// empty text where that is replaced too.
pub open spec fn filled(old: Value, value: Value, empty: bool) -> Value {
    if old is Missing || (empty && old == Value::Str(Seq::empty())) {
        value
    } else {
        old
    }
}

/// `coalesce` of one value or two, with `empty` set: the first that is there and is no
/// empty text.
pub open spec fn first_filled(values: Seq<Value>) -> Value {
    if !passed_over(values[0]) {
        values[0]
    } else if values.len() == 2 && !passed_over(values[1]) {
        values[1]
    } else {
        Value::Missing
    }
}

/// What such a `coalesce` gives.
proof fn lemma_first_of(e: Env, values: Seq<Value>)
    requires
        1 <= values.len() <= 2,
        forall|i: int| 0 <= i < values.len() ==> one(#[trigger] values[i]) == values[i],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(
                e,
                means::Function::Coalesce { empty: means::Choice::Set(true) },
                values,
                false,
                inner,
            ) == Ok::<Value, Stop>(first_filled(values)),
{
    reveal(call);
    reveal_with_fuel(Seq::filter, 3);
    assert(taken(e, means::Choice::Set(true)));
    assert(values.map_values(|v: Value| one(v)) =~= values);
    if values.len() == 2 {
        assert(values.drop_last() =~= seq![values[0]]);
        assert(values.drop_last().drop_last() =~= Seq::empty());
    } else {
        assert(values.drop_last() =~= Seq::empty());
    }
}

/// "The first value that is not `missing`, `""` being skipped too", of one value or
/// two, as a draft has it.
pub proof fn lemma_first_filled(w: World, r: Term, args: Seq<Term>, values: Seq<Value>, at: Scope)
    requires
        put_in(
            call_json("coalesce"@, each_term(args)),
            "empty"@,
            formal::Json::Bool(true),
            r.formal(),
        ),
        1 <= args.len() <= 2,
        values.len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> worth(w, #[trigger] args[i], at, values[i]),
        forall|i: int| 0 <= i < values.len() ==> one(#[trigger] values[i]) == values[i],
    ensures
        worth(w, r, at, first_filled(values)),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "call" "args" "empty" "lists" "field" "const"];
    let list = each_term(args);
    let first = call_json("coalesce"@, list);
    lemma_calls("coalesce"@, list);
    lemma_option(first, "coalesce"@, list, "empty"@, formal::Json::Bool(true), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        first_filled(values),
    ) by {
        let deep = lemma_called(r.formal(), "coalesce"@, list, x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
        if let means::Term::Call(f, xs, _) = x {
            assert(f == (means::Function::Coalesce { empty: means::Choice::Set(true) }));
            let all = list->List_0;
            assert forall|i: int| 0 <= i < xs.len() implies gives(
                w,
                #[trigger] xs[i],
                at,
                values[i],
            ) by {
                assert(all[i] == args[i].formal());
                assert(says_term(all[i], xs[i]));
                assert(worth(w, args[i], at, values[i]));
            }
            lemma_first_of(w.env, values);
            lemma_call_gives(w, f, xs, false, at, values, first_filled(values));
        }
    }
}

/// A stage that makes one event of each, which the run and the event give.
pub open spec fn made_by(to: spec_fn(super::Ground, Event) -> Event) -> spec_fn(
    super::Ground,
    Event,
    Event,
) -> bool {
    |g: super::Ground, x: Event, y: Event| y == to(g, x)
}

/// Two such stages behind each other are one that does what both do.
pub proof fn lemma_chain(
    may: May,
    first: spec_fn(super::Ground, Event) -> Event,
    then: spec_fn(super::Ground, Event) -> Event,
    both: spec_fn(super::Ground, Event) -> Event,
)
    requires
        forall|g: super::Ground, was: Event, x: Event|
            #![trigger first(g, was), then(g, x)]
            super::alike(first(g, was), x) ==> super::alike(both(g, was), then(g, x)),
    ensures
        forall|g: super::Ground, a: Events| #[trigger]
            behind(behind(may, each_by(made_by(first))), each_by(made_by(then)))(g, a) ==> behind(
                may,
                each_by(made_by(both)),
            )(g, a),
{
    let one = behind(may, each_by(made_by(first)));
    assert forall|g: super::Ground, a: Events| #[trigger]
        behind(one, each_by(made_by(then)))(g, a) implies behind(may, each_by(made_by(both)))(
        g,
        a,
    ) by {
        let (b1, m1) = choose|b1: Events, m1: Events| #[trigger]
            one(g, b1) && #[trigger] each_by(made_by(then))(g, b1, m1) && all_alike(m1, a);
        let (b0, m0) = choose|b0: Events, m0: Events| #[trigger]
            may(g, b0) && #[trigger] each_by(made_by(first))(g, b0, m0) && all_alike(m0, b1);
        let made = Seq::new(b0.len(), |i: int| both(g, b0[i]));
        assert forall|i: int| 0 <= i < b0.len() implies made_by(both)(g, b0[i], #[trigger] made[i])
            && super::alike(made[i], a[i]) by {
            assert(made_by(first)(g, b0[i], m0[i]));
            assert(super::alike(m0[i], b1[i]));
            assert(made_by(then)(g, b1[i], m1[i]));
            assert(super::alike(first(g, b0[i]), b1[i]));
            assert(super::alike(both(g, b0[i]), then(g, b1[i])));
            assert(super::alike(m1[i], a[i]));
            super::drops::lemma_alike_through(made[i], m1[i], a[i]);
        }
        assert(each_by(made_by(both))(g, b0, made));
        assert(all_alike(made, a));
    }
}

} // verus!
