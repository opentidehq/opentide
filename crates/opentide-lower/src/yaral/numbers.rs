//! `math.round`, whose half is open, and `math.log`, of which no page says what a value
//! without a logarithm gives.
//!
//! What is proved: each term is worth what `meaning::functions` says, that of `math.round`
//! of a value that has a whole number nearest to it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{RealFunction, number, real_call, round};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::coded::lemma_same_worth;
use super::coded::or_else;
#[cfg(verus_keep_ghost)]
use super::coded::terms_of;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{argument, math_log};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_arguments_give, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, lemma_absent, lemma_there, open_json, plainly, put_in, says_term,
};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, second, worth};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a value has a whole number nearest to it, whichever way a half goes: a number
/// that is not too large.
pub(super) open spec fn rounds(v: Value) -> bool {
    !(round(v, Half::Away, 0) is Missing) && !(round(v, Half::Even, 0) is Missing)
}

/// The half that an environment picks.
pub(super) open spec fn half_in(e: Env) -> Half {
    if second(e, "yaral:round_half"@) {
        Half::Even
    } else {
        Half::Away
    }
}

/// The two ways a half may go, as they are written.
spec fn away_or_even() -> formal::Json {
    formal::Json::List(seq![formal::Json::Str("away"@), formal::Json::Str("even"@)])
}

/// What `round` gives, whatever the value is.
#[verifier::spinoff_prover]
proof fn lemma_rounds(
    e: Env,
    half: means::Choice<Half>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, means::Function::Round { half, digits: 0 }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(round(v, taken(e, half), 0)),
{
    reveal(call);
    reveal(function);
    lemma_one_is_settled(v);
    let x = one(v);
    assert(seq![v].map_values(|y: Value| one(y)) =~= seq![x]);
    assert(number(v) == number(x));
    if x is Missing {
        assert(number(x) is None);
        assert(seq![x][0] is Missing);
    } else if x is List {
        assert(number(x) is None);
        assert(seq![x][0] is List);
    }
}

/// The option of the two ways is read as the one that the environment picks.
#[verifier::spinoff_prover]
proof fn lemma_half_open(why: Unknown, c: means::Choice<Half>)
    requires
        form::option::<Half>(open_json(why, away_or_even())) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                Half::Even
            } else {
                Half::Away
            },
{
    letters!["open" "id" "reason" "up" "away" "even"];
    let (away, even) = (formal::Json::Str("away"@), formal::Json::Str("even"@));
    lemma_word(Half::Away, away);
    lemma_word(Half::Even, even);
    let j = open_json(why, away_or_even());
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert(!has_key(away, "open"@));
    assert(!has_key(even, "open"@));
    assert(form::word_of::<Half>(away) == Some(Half::Away));
    assert(form::word_of::<Half>(even) == Some(Half::Even));
}

/// What `log` without a base gives, whatever the value is.
#[verifier::spinoff_prover]
proof fn lemma_logs(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Log { base: None }, seq![v], false, inner) == Ok::<Value, Stop>(
            real_call(RealFunction::Ln, v, v),
        ),
{
    reveal(call);
    reveal(function);
    lemma_one_is_settled(v);
    let x = one(v);
    assert(seq![v].map_values(|y: Value| one(y)) =~= seq![x]);
    assert(number(v) == number(x));
    if x is Missing {
        assert(number(x) is None);
        assert(seq![x][0] is Missing);
    } else if x is List {
        assert(number(x) is None);
        assert(seq![x][0] is List);
    }
}

/// A call of `log` without a base is worth the natural logarithm.
#[verifier::spinoff_prover]
proof fn lemma_log_worth(r: Term, args: Seq<Term>, w: World, at: Scope, v: Value)
    requires
        r.formal() == call_json("log"@, each(args)),
        args.len() == 1,
        worth(w, args[0], at, v),
    ensures
        worth(w, r, at, real_call(RealFunction::Ln, v, v)),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "log" "base" "call" "args" "lists" "field" "const" "open"];
    let out = real_call(RealFunction::Ln, v, v);
    lemma_calls("log"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        out,
    ) by {
        let deep = lemma_called(r.formal(), "log"@, each(args), x);
        reveal(form::function_form);
        reveal(form::log_form);
        let f = x->Call_0;
        let values = seq![v];
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert(f == means::Function::Log { base: None });
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_logs(w.env, v, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, out);
    }
}

/// An open value of any kind is worth what the environment has for it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_open_worth(r: Term, why: Unknown, w: World, at: Scope)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && of.id == why.name()
                && of.candidates is None),
    ensures
        worth(w, r, at, (w.env.opened)(why.name()).value),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        (w.env.opened)(why.name()).value,
    ) by {
        lemma_any_value(w, x->Open_0, at);
    }
}

/// A call of `round` with the half open is worth the rounded value.
#[verifier::spinoff_prover]
proof fn lemma_round_worth(
    first: formal::Json,
    r: Term,
    why: Unknown,
    args: Seq<Term>,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        first == call_json("round"@, each(args)),
        why.name() == "yaral:round_half"@,
        put_in(first, "half"@, open_json(why, away_or_even()), r.formal()),
        args.len() == 1,
        worth(w, args[0], at, v),
    ensures
        worth(w, r, at, round(v, half_in(w.env), 0)),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "round" "half" "digits" "call" "args" "lists" "field" "const" "open"];
    let open = open_json(why, away_or_even());
    let out = round(v, half_in(w.env), 0);
    lemma_calls("round"@, each(args));
    lemma_option(first, "round"@, each(args), "half"@, open, r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        out,
    ) by {
        let deep = lemma_called(r.formal(), "round"@, each(args), x);
        reveal(form::function_form);
        reveal(form::round_form);
        let f = x->Call_0;
        let c = f->Round_half;
        lemma_half_open(why, c);
        let values = seq![v];
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert(f == means::Function::Round { half: c, digits: 0 });
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_rounds(w.env, c, v, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, out);
    }
}

} // verus!

/// The whole number nearest to a value; 0 where it is no number.
#[verus_spec(r =>
    requires
        given@.len() > 0,
    ensures
        plainly(r.formal()),
        why.name() == "yaral:round_half"@ ==> forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger all_worth(w, terms_of(given@), at, values), argument(values, 0)]
            all_worth(w, terms_of(given@), at, values) && rounds(argument(values, 0)) ==> worth(
                w,
                r,
                at,
                round(argument(values, 0), half_in(w.env), 0),
            ),
)]
pub(super) fn nearest(given: &[Given], why: &Unknown) -> Term {
    let of = given[0].term.again();
    proof_decl! { let ghost value = of; }
    let args = vec![of];
    proof_decl! { let ghost asked = args@; }
    let first = Term::call("round", args);
    proof_decl! { let ghost before = first.formal(); }
    let made = first.with("half", Choice::open(why, "away", "even"));
    proof_decl! { let ghost written = made; }
    let none = Term::constant(Constant::Int(0));
    proof_decl! { let ghost nothing = none; }
    let r = or_else(made, none);
    proof! {
        assert(asked =~= seq![value]);
        if why.name() == "yaral:round_half"@ {
            assert forall|w: World, at: Scope, values: Seq<Value>|
                #![trigger all_worth(w, terms_of(given@), at, values), argument(values, 0)]
                all_worth(w, terms_of(given@), at, values) && rounds(argument(values, 0)) implies worth(
                    w,
                    r,
                    at,
                    round(argument(values, 0), half_in(w.env), 0),
                ) by {
                let v = values[0];
                assert(terms_of(given@)[0] == given@[0].term);
                assert(worth(w, given@[0].term, at, v));
                lemma_same_worth(w, given@[0].term, value, at, v);
                lemma_one_is_settled(v);
                assert(number(v) == number(one(v)));
                assert(round(v, half_in(w.env), 0) == round(argument(values, 0), half_in(w.env), 0));
                lemma_round_worth(before, written, *why, asked, w, at, v);
                lemma_constant_worth(w, Constant::Int(0), nothing, at);
            }
        }
    }
    r
}

/// The natural logarithm of a value, and the open value where it has none.
#[verus_spec(r =>
    requires
        given@.len() > 0,
    ensures
        plainly(r.formal()),
        why.name() == "yaral:log_domain"@ ==> forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
            #![trigger all_worth(w, terms_of(given@), at, values), math_log(q, values)]
            q.env == w.env && all_worth(w, terms_of(given@), at, values) ==> worth(
                w,
                r,
                at,
                math_log(q, values),
            ),
)]
pub(super) fn logarithm(given: &[Given], why: &Unknown) -> Term {
    let of = given[0].term.again();
    proof_decl! { let ghost value = of; }
    let args = vec![of];
    proof_decl! { let ghost asked = args@; }
    let made = Term::call("log", args);
    proof_decl! { let ghost written = made; }
    let none = Term::any(why);
    proof_decl! { let ghost nothing = none; }
    let r = or_else(made, none);
    proof! {
        assert(asked =~= seq![value]);
        if why.name() == "yaral:log_domain"@ {
            assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
                #![trigger all_worth(w, terms_of(given@), at, values), math_log(q, values)]
                q.env == w.env && all_worth(w, terms_of(given@), at, values) implies worth(
                    w,
                    r,
                    at,
                    math_log(q, values),
                ) by {
                let v = values[0];
                assert(terms_of(given@)[0] == given@[0].term);
                assert(worth(w, given@[0].term, at, v));
                lemma_same_worth(w, given@[0].term, value, at, v);
                lemma_one_is_settled(v);
                assert(number(v) == number(one(v)));
                assert(real_call(RealFunction::Ln, v, v) == real_call(RealFunction::Ln, argument(values, 0), argument(values, 0)));
                lemma_log_worth(written, asked, w, at, v);
                lemma_open_worth(nothing, *why, w, at);
            }
        }
    }
    r
}
