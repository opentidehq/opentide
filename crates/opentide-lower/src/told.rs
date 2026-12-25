//! What a predicate of a module tells of a row: the shared part of each
//! language's proof, for its connectives and its tests.
//!
//! A language says what holds as a `bool`, and the proof shows that the module's
//! predicate is true exactly then (`tells`). One that is false and one that is
//! unknown are the same to a filter, so a language whose conditions have two
//! values says no more; one that has three states its own third.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get as canonical_get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Reply, RunId, Scope, Site, Stop, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{admits, must_agree};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, get, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, over_elements, pred, reply, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{
    lemma_arguments, lemma_box, lemma_call, lemma_const, lemma_element, lemma_field,
    lemma_open_pred, lemma_pred, nth_argument, nth_pred, nth_term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Depends, Elements, OnFailure, Quantor, Repeats};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, case_says, each_says, op_says, plainly, says, says_function, says_term,
};

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether the same can be read in two places of a module.
pub open spec fn alike(a: Scope, b: Scope) -> bool {
    a.row == b.row && a.of == b.of && a.params == b.params && a.elements == b.elements
}

/// Whether a predicate always gives a truth value, true exactly when `holds`,
/// wherever in the module it stands. One that stops its row or its run tells
/// nothing: a row lost that way would be a wrong translation nobody sees.
#[verifier::opaque]
pub open spec fn tells(w: World, p: means::Predicate, at: Scope, holds: bool) -> bool {
    forall|here: Scope| #[trigger]
        alike(here, at) ==> (pred(w, p, here) matches Ok(t) && (t is True <==> holds))
}

/// Whether a term always has this value, in the same way.
#[verifier::opaque]
pub open spec fn gives(w: World, x: means::Term, at: Scope, v: Value) -> bool {
    forall|here: Scope| #[trigger] alike(here, at) ==> (term(w, x, here) matches Ok(u) && u == v)
}

/// What each of some has, where none of them stops the run.
pub proof fn lemma_each<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        each(n, f) matches Ok(of) ==> of.len() == n && forall|i: int|
            0 <= i < n ==> f(i) == Ok::<T, _>(#[trigger] of[i]),
        (forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) is Ok) ==> each(n, f) is Ok,
    decreases n,
{
    if n > 0 {
        lemma_each((n - 1) as nat, f);
    }
}

/// `all` holds when each of its parts does.
pub proof fn lemma_all_tells(w: World, ps: Seq<means::Predicate>, at: Scope, hold: Seq<bool>)
    requires
        ps.len() == hold.len(),
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
    ensures
        tells(w, means::Predicate::All(ps), at, forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    reveal(tells);
    let holds = forall|i: int| 0 <= i < hold.len() ==> hold[i];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::All(ps),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::All(ps), here);
        lemma_parts(w, ps, at, here, hold);
        if let Ok(of) = each(ps.len(), nth_pred(w, ps, here)) {
            if holds {
                assert forall|t: Truth| of.contains(t) implies t is True by {
                    let i = choose|i: int| 0 <= i < of.len() && of[i] == t;
                    assert(hold[i]);
                }
            } else {
                let i = choose|i: int| 0 <= i < hold.len() && !hold[i];
                assert(of.contains(of[i]));
            }
        }
    }
}

/// `any` holds when one of its parts does.
pub proof fn lemma_any_tells(w: World, ps: Seq<means::Predicate>, at: Scope, hold: Seq<bool>)
    requires
        ps.len() == hold.len(),
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
    ensures
        tells(w, means::Predicate::Any(ps), at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    reveal(tells);
    let holds = exists|i: int| 0 <= i < hold.len() && hold[i];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Any(ps),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Any(ps), here);
        lemma_parts(w, ps, at, here, hold);
        if let Ok(of) = each(ps.len(), nth_pred(w, ps, here)) {
            if holds {
                let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                assert(of.contains(of[i]));
            } else if of.contains(Truth::True) {
                let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::True;
                assert(hold[i]);
            }
        }
    }
}

/// What each part of a connective says.
proof fn lemma_parts(w: World, ps: Seq<means::Predicate>, at: Scope, here: Scope, hold: Seq<bool>)
    requires
        alike(here, at),
        ps.len() == hold.len(),
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
    ensures
        each(ps.len(), nth_pred(w, ps, here)) matches Ok(of) && of.len() == ps.len() && forall|
            i: int,
        |
            0 <= i < of.len() ==> ((#[trigger] of[i]) is True <==> hold[i]),
{
    reveal(tells);
    let f = nth_pred(w, ps, here);
    lemma_each(ps.len(), f);
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] f(i)) is Ok by {
        assert(alike(here.part(i as nat), at));
        assert(tells(w, ps[i], at, hold[i]));
    }
    if let Ok(of) = each(ps.len(), f) {
        assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) is True
            <==> hold[i]) by {
            assert(alike(here.part(i as nat), at));
            assert(tells(w, ps[i], at, hold[i]));
            assert(f(i) == Ok::<Truth, opentide_semantics::env::Stop>(of[i]));
        }
    }
}

/// `not` of what is settled holds when its part does not.
pub proof fn lemma_not_tells(w: World, p: means::Predicate, at: Scope, holds: bool)
    requires
        tells(w, p, at, holds),
    ensures
        tells(
            w,
            means::Predicate::Not(Box::new(means::Predicate::Settle(Box::new(p)))),
            at,
            !holds,
        ),
{
    reveal(tells);
    let inner = means::Predicate::Settle(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Not(Box::new(inner)),
        here,
    ) matches Ok(t) && (t is True <==> !holds)) by {
        lemma_pred(w, inner, here);
        lemma_pred(w, means::Predicate::Not(Box::new(inner)), here);
    }
}

/// What is settled holds when its part does.
pub proof fn lemma_settle_tells(w: World, p: means::Predicate, at: Scope, holds: bool)
    requires
        tells(w, p, at, holds),
    ensures
        tells(w, means::Predicate::Settle(Box::new(p)), at, holds),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Settle(Box::new(p)),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Settle(Box::new(p)), here);
    }
}

/// `some` holds when an element of the value does; of no value it is unknown.
pub proof fn lemma_some_tells(
    w: World,
    x: means::Term,
    name: Text,
    p: means::Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        gives(w, x, at, v),
        forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) ==> tells(
                w,
                p,
                #[trigger] here.element(i as nat, name, listed(v)[i]),
                hold(listed(v)[i]),
            ),
    ensures
        tells(
            w,
            means::Predicate::Some(x, name, Box::new(p)),
            at,
            !(v is Missing) && exists|i: int|
                0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]),
        ),
{
    reveal(tells);
    reveal(gives);
    let holds = !(v is Missing) && exists|i: int|
        0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
    let whole = means::Predicate::Some(x, name, Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, whole, here) matches Ok(
        t,
    ) && (t is True <==> holds)) by {
        lemma_pred(w, whole, here);
        reveal(over_elements);
        assert(alike(here.part(0), at));
        let says = saying(w, p);
        let f = |i: int| says(here.part(1).element(i as nat, name, listed(v)[i]));
        lemma_each(listed(v).len(), f);
        assert forall|i: int| 0 <= i < listed(v).len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1), at));
            let there = here.part(1).element(i as nat, name, listed(v)[i]);
            assert(tells(w, p, there, hold(listed(v)[i])));
            assert(alike(there, there));
        }
        if term(w, x, here.part(0)) is Ok && !(v is Missing) {
            if let Ok(of) = each(listed(v).len(), f) {
                assert(over_elements(term(w, x, here.part(0)), name, says, here) == Ok::<
                    Option<Seq<Truth>>,
                    opentide_semantics::env::Stop,
                >(Some(of)));
                assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) is True
                    <==> hold(listed(v)[i])) by {
                    assert(alike(here.part(1), at));
                    let there = here.part(1).element(i as nat, name, listed(v)[i]);
                    assert(tells(w, p, there, hold(listed(v)[i])));
                    assert(alike(there, there));
                    assert(f(i) == Ok::<Truth, opentide_semantics::env::Stop>(of[i]));
                }
                if holds {
                    let i = choose|i: int|
                        0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
                    assert(of.contains(of[i]));
                } else if of.contains(Truth::True) {
                    let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::True;
                    assert(hold(listed(v)[i]));
                }
            }
        }
    }
}

/// What a value has under a key.
pub open spec fn child(v: Value, key: Text) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        get(v, Value::Str(key))
    }
}

/// The function `get` is read as itself.
pub proof fn lemma_get_named(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("get"@, args), f),
    ensures
        f is Get,
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args"];
    reveal(says_function);
    reveal(form::function_form);
    reveal_with_fuel(member, 3);
    let j = call_json("get"@, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(canonical_get(j, "call"@) == Some(formal::Json::Str("get"@)));
}

/// `get` of a value and a key gives what is under it.
pub proof fn lemma_get_gives(
    w: World,
    xs: Seq<means::Term>,
    each_element: bool,
    at: Scope,
    v: Value,
    key: Text,
)
    requires
        xs.len() == 2,
        gives(w, xs[0], at, v),
        gives(w, xs[1], at, Value::Str(key)),
    ensures
        gives(w, means::Term::Call(means::Function::Get, xs, each_element), at, child(v, key)),
{
    reveal(gives);
    let x = means::Term::Call(means::Function::Get, xs, each_element);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == child(v, key)) by {
        lemma_call(w, means::Function::Get, xs, each_element, here);
        let f = nth_term(w, xs, here);
        lemma_each(2, f);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        assert(f(0) is Ok && f(1) is Ok);
        if let Ok(of) = each(2, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(f(1) == Ok::<Value, Stop>(of[1]));
            assert(of =~= seq![v, Value::Str(key)]);
            reveal(call);
            reveal(function);
            if v is Missing {
                assert(some_missing(of)) by {
                    assert(of[0] is Missing);
                }
            } else {
                assert(!some_missing(of));
            }
        }
    }
}

/// A term that is a value of the row, a constant or the element.
pub proof fn lemma_plain_gives(w: World, x: means::Term, at: Scope, v: Value)
    requires
        match x {
            means::Term::Field(name, None) => v == one(column(Value::Map(at.row), name)),
            means::Term::Const(c) => v == c,
            means::Term::Element(name) => at.elements.contains_key(name) && v == at.elements[name],
            _ => false,
        },
    ensures
        gives(w, x, at, v),
{
    reveal(gives);
    broadcast use {lemma_field, lemma_const, lemma_element};

}

/// What a vendor's call answers for these values, one whose answer depends on
/// nothing else. A module's box of it is asked under its own place and terms,
/// and what `admits` says of an environment makes that no difference.
pub open spec fn answer(e: Env, name: Text, args: Seq<Value>) -> Value {
    let call = means::Opaque {
        name,
        args: Seq::empty(),
        reads: Depends::Args,
        repeats: Repeats::Always,
        on_failure: Some(OnFailure::Missing),
        holds: None,
    };
    let site = Site { run: RunId::Nth(0), way: Seq::empty() };
    match (e.boxes)(Ask { call, args, inputs: Seq::empty(), site }) {
        Reply::Gives(v) => v,
        Reply::Fails(_) => Value::Missing,
    }
}

/// A box that only its arguments decide has the vendor's answer for them.
pub proof fn lemma_box_gives(w: World, call: means::Opaque, at: Scope, args: Seq<Value>)
    requires
        admits(w.module, w.env),
        call.reads is Args,
        call.repeats is Always,
        call.on_failure == Some(OnFailure::Missing),
        call.holds is None,
        call.args.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> ((#[trigger] call.args[i]) matches means::Argument::Term(_, x)
                && gives(w, x, at, args[i])),
    ensures
        gives(w, means::Term::Opaque(call), at, answer(w.env, call.name, args)),
{
    reveal(gives);
    let x = means::Term::Opaque(call);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == answer(w.env, call.name, args)) by {
        let f = nth_argument(w, call.args, here);
        lemma_box(w, call, here);
        lemma_each(args.len(), f);
        reveal(term);
        reveal(reply);
        lemma_arguments(w, call.args, here);
        assert forall|i: int| 0 <= i < args.len() implies (#[trigger] f(i)) is Ok by {
            assert(call.args[i] is Term);
            assert(alike(here.part(i as nat), at));
        }
        if let Ok(of) = each(args.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == args[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(call.args[i] is Term);
                assert(alike(here.part(i as nat), at));
            }
            assert(of =~= args);
            let plain = means::Opaque { args: Seq::empty(), ..call };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert(must_agree(a, b));
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

/// Whether an environment takes the second of two candidates.
pub open spec fn second(e: Env, id: Text) -> bool {
    (e.opened)(id).nth == 1
}

/// One of two predicates tells what the one that is taken tells.
pub proof fn lemma_open_tells(
    w: World,
    open: means::Open<means::Predicate>,
    at: Scope,
    one: bool,
    other: bool,
)
    requires
        open.candidates matches Some(of) && of.len() == 2 && tells(w, of[0], at, one) && tells(
            w,
            of[1],
            at,
            other,
        ),
    ensures
        tells(
            w,
            means::Predicate::Open(open),
            at,
            if second(w.env, open.id) {
                other
            } else {
                one
            },
        ),
{
    reveal(tells);
    broadcast use lemma_open_pred;

}

/// What is always the same.
pub proof fn lemma_literal_tells(w: World, of: Truth, at: Scope)
    ensures
        tells(w, means::Predicate::Lit(of), at, of is True),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Lit(of),
        here,
    ) matches Ok(t) && (t is True <==> of is True)) by {
        lemma_pred(w, means::Predicate::Lit(of), here);
    }
}

/// Whether there is a value: an empty list is none.
pub open spec fn there(v: Value) -> bool {
    !(v is Missing) && v != Value::List(Seq::empty())
}

/// `present` holds when there is a value.
pub proof fn lemma_present_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(w, means::Predicate::Present(x, means::Choice::Set(false)), at, there(v)),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(false));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> there(v))) by {
        lemma_pred(w, p, here);
    }
}

/// `not` of `present` holds when there is no value: `present` is never unknown,
/// so it needs no `settle`.
pub proof fn lemma_not_present_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(
            w,
            means::Predicate::Not(
                Box::new(means::Predicate::Present(x, means::Choice::Set(false))),
            ),
            at,
            !there(v),
        ),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(false));
    let q = means::Predicate::Not(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, q, here) matches Ok(t)
        && (t is True <==> !there(v))) by {
        lemma_pred(w, p, here);
        lemma_pred(w, q, here);
    }
}

/// `truth` holds when the value is `true`.
pub proof fn lemma_truth_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(w, means::Predicate::Truth(x), at, one(v) == Value::Bool(true)),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Truth(x);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> one(v) == Value::Bool(true))) by {
        lemma_pred(w, p, here);
    }
}

/// Whether one value meets another under a test's operator, letter case and
/// conversion.
pub open spec fn meets(w: World, p: means::Test, a: Value, b: Value) -> bool {
    compare(w.env, w.module.tokenizers, p, a, b) is True
}

/// Whether a test asks what most do: one of the values of the one side against
/// one of the other, and nothing of what is missing.
pub open spec fn usual(p: means::Test) -> bool {
    &&& p.matches == means::Choice::Set(Quantor::Any)
    &&& p.elements == means::Choice::Set(Elements::Any)
    &&& p.negated == means::Choice::Set(false)
    &&& p.missing == means::Choice::Set(Truth::False)
    &&& p.both_missing == means::Choice::Set(Truth::False)
}

/// Values that are no lists stand for themselves.
proof fn lemma_compared(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        compared_with(values, Elements::Any) =~= values,
    decreases values.len(),
{
    let each = |v: Value|
        match one(v) {
            Value::List(items) => if items.len() == 0 {
                seq![Value::Missing]
            } else {
                items
            },
            v => seq![v],
        };
    if values.len() > 0 {
        let rest = values.drop_first();
        lemma_compared(rest);
        assert(!(values[0] is List));
        assert(values.map_values(each).drop_first() =~= rest.map_values(each));
        assert(values.map_values(each).first() == seq![values[0]]);
        assert(values =~= seq![values[0]] + rest);
    }
}

/// A test holds when one of the values meets one of those it is given, none of
/// which is a list.
pub proof fn lemma_test_tells(w: World, p: means::Test, at: Scope, v: Value, values: Seq<Value>)
    requires
        usual(p),
        gives(w, p.test, at, v),
        p.values.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> gives(w, #[trigger] p.values[i], at, values[i]) && !(
            values[i] is List),
    ensures
        tells(
            w,
            means::Predicate::Test(p),
            at,
            exists|i: int, j: int|
                0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] meets(
                    w,
                    p,
                    listed(one(v))[i],
                    values[j],
                ),
        ),
{
    reveal(tells);
    reveal(gives);
    let all = listed(one(v));
    let holds = exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(w, p, all[i], values[j]);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Test(p),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Test(p), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, p.values[i], at, values[i]));
        }
        if let Ok(of) = each(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, p.values[i], at, values[i]));
            }
            assert(of =~= values);
            lemma_test_holds(w, p, v, values);
        }
    }
}

/// What one value says beside those a test is given.
spec fn beside(w: World, p: means::Test, t: Value, values: Seq<Value>) -> Truth {
    any(values.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, t, v)))
}

/// It is true when the value meets one of them.
proof fn lemma_beside(w: World, p: means::Test, t: Value, values: Seq<Value>)
    ensures
        beside(w, p, t, values) is True == (exists|j: int|
            0 <= j < values.len() && #[trigger] meets(w, p, t, values[j])),
{
    hide(compare);
    let each = values.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, t, v));
    if each.contains(Truth::True) {
        let j = choose|j: int| 0 <= j < each.len() && each[j] == Truth::True;
        assert(meets(w, p, t, values[j]));
    }
    if exists|j: int| 0 <= j < values.len() && #[trigger] meets(w, p, t, values[j]) {
        let j = choose|j: int| 0 <= j < values.len() && #[trigger] meets(w, p, t, values[j]);
        assert(each.contains(each[j]));
    }
}

/// A test in those words.
proof fn lemma_test_spelled(w: World, p: means::Test, v: Value, values: Seq<Value>)
    requires
        usual(p),
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        test(w.env, w.module.tokenizers, p, v, values) is True ==> !(one(v) is Missing && exists|
            i: int,
        |
            0 <= i < values.len() && (#[trigger] values[i]) is Missing),
        !(one(v) is Missing && exists|i: int|
            0 <= i < values.len() && (#[trigger] values[i]) is Missing) ==> test(
            w.env,
            w.module.tokenizers,
            p,
            v,
            values,
        ) is True == match one(v) {
            Value::List(items) => any(items.map_values(|t: Value| beside(w, p, t, values))) is True,
            other => beside(w, p, other, values) is True,
        },
{
    hide(compare);
    hide(any);
    reveal(test);
    lemma_compared(values);
    let own = w.module.tokenizers;
    let matching = |t: Value|
        {
            let each = compared_with(values, Elements::Any).map_values(
                |v: Value| compare(w.env, own, p, t, v),
            );
            if taken(w.env, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert(matching =~= |t: Value| beside(w, p, t, values));
    if one(v) is List && one(v)->List_0.len() == 0 {
        reveal(any);
        assert(one(v)->List_0.map_values(|t: Value| beside(w, p, t, values)) =~= Seq::empty());
    }
}

/// Nothing meets what is missing.
proof fn lemma_nothing_meets(w: World, p: means::Test, b: Value)
    ensures
        !meets(w, p, Value::Missing, b),
{
}

/// The same of the values themselves.
proof fn lemma_test_holds(w: World, p: means::Test, v: Value, values: Seq<Value>)
    requires
        usual(p),
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        (test(w.env, w.module.tokenizers, p, v, values) is True) == (exists|i: int, j: int|
            0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] meets(
                w,
                p,
                listed(one(v))[i],
                values[j],
            )),
{
    hide(compare);
    hide(meets);
    lemma_test_spelled(w, p, v, values);
    let all = listed(one(v));
    let holds = exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(w, p, all[i], values[j]);
    let said = all.map_values(|t: Value| beside(w, p, t, values));
    assert(any(said) is True == holds) by {
        if any(said) is True {
            let i = choose|i: int| 0 <= i < said.len() && said[i] == Truth::True;
            lemma_beside(w, p, all[i], values);
            let j = choose|j: int|
                0 <= j < values.len() && #[trigger] meets(w, p, all[i], values[j]);
            assert(meets(w, p, all[i], values[j]));
        }
        if holds {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(
                    w,
                    p,
                    all[i],
                    values[j],
                );
            lemma_beside(w, p, all[i], values);
            assert(said.contains(said[i]));
        }
    }
    if !(one(v) is List) {
        assert(all =~= seq![one(v)]);
        assert(said =~= seq![beside(w, p, one(v), values)]);
        assert(said.contains(said[0]));
        if one(v) is Missing && holds {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(
                    w,
                    p,
                    all[i],
                    values[j],
                );
            lemma_nothing_meets(w, p, values[j]);
        }
    }
}

/// Whether a term asks a call, which nothing but its arguments decides, of
/// these terms. It says nothing of one that has not the shape of a term
/// (`plainly`), so who uses it shows that each has.
pub open spec fn asks(x: means::Term, name: Seq<char>, args: Seq<Term>) -> bool {
    &&& x matches means::Term::Opaque(call)
    &&& call.name == name
    &&& call.reads is Args
    &&& call.repeats is Always
    &&& call.on_failure == Some(OnFailure::Missing)
    &&& call.holds is None
    &&& call.args.len() == args.len()
    &&& forall|i: int|
        0 <= i < args.len() && plainly((#[trigger] args[i]).formal()) ==> (
        call.args[i] matches means::Argument::Term(None, t) && says_term(args[i].formal(), t))
}

/// Whether a predicate is the usual test of a term against these.
pub open spec fn tests(p: means::Predicate, of: Term, op: Op, values: Seq<Term>) -> bool {
    &&& p matches means::Predicate::Test(p)
    &&& usual(p)
    &&& p.convert is None
    &&& says_term(of.formal(), p.test)
    &&& op_says(op, p.op)
    &&& case_says(op, p.case)
    &&& p.values.len() == values.len()
    &&& forall|i: int|
        0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), p.values[i])
}

/// Whether a predicate is one of these, or that one itself.
pub open spec fn one_of(p: means::Predicate, of: Seq<Predicate>) -> bool {
    if of.len() == 0 {
        p == means::Predicate::Lit(Truth::False)
    } else if of.len() == 1 {
        says(of[0].formal(), p)
    } else {
        p matches means::Predicate::Any(ps) && each_says(of, ps)
    }
}

/// Whether a term of a draft has this value, if the definition reads it at all,
/// which `seal` checks.
pub open spec fn worth(w: World, of: Term, at: Scope, v: Value) -> bool {
    forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> gives(w, x, at, v)
}

/// Whether a predicate of a draft is true exactly when `holds`, if the
/// definition reads it at all, which `seal` checks.
pub open spec fn true_when(w: World, of: Predicate, at: Scope, holds: bool) -> bool {
    forall|p: means::Predicate| #[trigger] says(of.formal(), p) ==> tells(w, p, at, holds)
}

/// The box of a call has the vendor's answer for the values of its arguments.
pub proof fn lemma_asks_worth(
    w: World,
    x: means::Term,
    name: Text,
    args: Seq<Term>,
    at: Scope,
    values: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        asks(x, name, args),
        args.len() == values.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] args[i]).formal()) && worth(
                w,
                args[i],
                at,
                values[i],
            ),
    ensures
        gives(w, x, at, answer(w.env, name, values)),
{
    let call = x->Opaque_0;
    assert forall|i: int| 0 <= i < values.len() implies ((
    #[trigger] call.args[i]) matches means::Argument::Term(_, t) && gives(w, t, at, values[i])) by {
        assert(plainly(args[i].formal()));
        assert(worth(w, args[i], at, values[i]));
    }
    lemma_box_gives(w, call, at, values);
}

/// Whether a value is met by one of these under an operator: one of its values,
/// where it has several, as the profiles say under "lists".
pub open spec fn one_meets(
    w: World,
    op: means::Op,
    case: Case,
    v: Value,
    values: Seq<Value>,
) -> bool {
    exists|i: int, j: int|
        0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] compare(
            w.env,
            w.module.tokenizers,
            plain(op, case),
            listed(one(v))[i],
            values[j],
        ) is True
}

/// A test that has only an operator and a letter case.
pub open spec fn plain(op: means::Op, case: Case) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op,
        values: Seq::empty(),
        matches: means::Choice::Set(Quantor::Any),
        case: means::Choice::Set(case),
        convert: None,
        elements: means::Choice::Set(Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(Truth::False),
    }
}

/// The usual test of a value holds when one of its values meets one of those
/// it is given.
pub proof fn lemma_tests_tell(
    w: World,
    p: means::Predicate,
    of: Term,
    op: Op,
    given: Seq<Term>,
    at: Scope,
    v: Value,
    values: Seq<Value>,
)
    requires
        tests(p, of, op, given),
        worth(w, of, at, v),
        given.len() == values.len(),
        forall|i: int|
            0 <= i < given.len() ==> worth(w, #[trigger] given[i], at, values[i]) && !(
            values[i] is List),
    ensures
        p matches means::Predicate::Test(t) && tells(
            w,
            p,
            at,
            one_meets(w, t.op, taken(w.env, t.case), v, values),
        ),
{
    let t = p->Test_0;
    assert forall|i: int| 0 <= i < values.len() implies gives(
        w,
        #[trigger] t.values[i],
        at,
        values[i],
    ) && !(values[i] is List) by {
        assert(worth(w, given[i], at, values[i]));
    }
    lemma_test_tells(w, t, at, v, values);
    let same = plain(t.op, taken(w.env, t.case));
    assert forall|a: Value, b: Value| #[trigger]
        compare(w.env, w.module.tokenizers, same, a, b) == compare(
            w.env,
            w.module.tokenizers,
            t,
            a,
            b,
        ) by {}
    let all = listed(one(v));
    if exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(w, t, all[i], values[j]) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(
                w,
                t,
                all[i],
                values[j],
            );
        assert(compare(w.env, w.module.tokenizers, same, all[i], values[j]) is True);
    }
    if one_meets(w, t.op, taken(w.env, t.case), v, values) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < all.len() && 0 <= j < values.len() && #[trigger] compare(
                w.env,
                w.module.tokenizers,
                same,
                all[i],
                values[j],
            ) is True;
        assert(meets(w, t, all[i], values[j]));
    }
}

/// One of some holds when one of them does, and none where there are none.
pub proof fn lemma_one_of_tells(
    w: World,
    p: means::Predicate,
    of: Seq<Predicate>,
    at: Scope,
    hold: Seq<bool>,
)
    requires
        one_of(p, of),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        tells(w, p, at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    if of.len() == 0 {
        lemma_literal_tells(w, Truth::False, at);
    } else if of.len() == 1 {
        assert(true_when(w, of[0], at, hold[0]));
        assert(hold[0] == exists|i: int| 0 <= i < hold.len() && hold[i]);
    } else {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(true_when(w, of[i], at, hold[i]));
        }
        lemma_any_tells(w, ps, at, hold);
    }
}

} // verus!
