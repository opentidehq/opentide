//! `math.round`, whose half is open, and `math.log`, of which no page says what a value
//! without a logarithm gives.
//!
//! What is proved: each term is worth what `meaning::functions` says, that of `math.round`
//! of a value that is a number and not too large.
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
use opentide_semantics::number::{
    RealFunction, clocked, fraction, int_value, number, operand, real_call, real_value, round,
    ten_to, towards_zero,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;
use opentide_yaral::reading::Operator;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::coded::lemma_same_worth;
use super::coded::or_else;
#[cfg(verus_keep_ghost)]
use super::coded::terms_of;
use super::math::operate;
#[cfg(verus_keep_ghost)]
use super::meaning::applied;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{argument, math_log, math_round, whole_places};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_arguments_give, lemma_called, lemma_calls, lemma_option};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, lemma_absent, lemma_there, open_json, plainly, put_in, says_term, term_opens,
};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::fields::{lemma_any_value, lemma_open_term_taken};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, second, worth};
use crate::words::Kind;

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

/// Whether a value has a number of so many decimal places, whether it is rounded or cut: a
/// number that is not too large, whose units of the last place are no more than the module
/// counts.
pub(super) open spec fn rounds_to(v: Value, places: int) -> bool {
    &&& !(round(v, Half::Away, places) is Missing) && !(round(v, Half::Even, places) is Missing)
    &&& number(v) matches Some(read) && if places == 0 {
        fits(towards_zero(fraction(read).0, fraction(read).1))
    } else {
        whole_places(read, ten_to(places as nat) as int) matches Some(whole) && fits(whole) && !(
        real_value(whole, ten_to(places as nat) as int) is Missing)
    }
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
    digits: int,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, means::Function::Round { half, digits }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(round(v, taken(e, half), digits)),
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

/// A call of `round` with the half open is worth the rounded value. A call without its
/// places rounds to a whole number.
#[verifier::spinoff_prover]
proof fn lemma_round_worth(
    first: formal::Json,
    halved: Term,
    r: Term,
    places: Option<int>,
    why: Unknown,
    args: Seq<Term>,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        first == call_json("round"@, each(args)),
        why.name() == "yaral:round_half"@,
        put_in(first, "half"@, open_json(why, away_or_even()), halved.formal()),
        match places {
            Some(places) => put_in(
                halved.formal(),
                "digits"@,
                formal::Json::Int(places),
                r.formal(),
            ),
            None => r == halved,
        },
        args.len() == 1,
        worth(w, args[0], at, v),
    ensures
        worth(
            w,
            r,
            at,
            round(
                v,
                half_in(w.env),
                match places {
                    Some(places) => places,
                    None => 0,
                },
            ),
        ),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "round" "half" "digits" "call" "args" "lists" "field" "const" "open"];
    let open = open_json(why, away_or_even());
    let digits = match places {
        Some(places) => places,
        None => 0,
    };
    let out = round(v, half_in(w.env), digits);
    lemma_calls("round"@, each(args));
    lemma_option(first, "round"@, each(args), "half"@, open, halved.formal());
    if places is Some {
        lemma_option(
            halved.formal(),
            "round"@,
            each(args),
            "digits"@,
            formal::Json::Int(digits),
            r.formal(),
        );
    }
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
        assert(f == means::Function::Round { half: c, digits });
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_rounds(w.env, c, digits, v, inner);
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
                lemma_round_worth(before, written, written, None, *why, asked, w, at, v);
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

verus! {

/// The number that a cut leaves.
spec fn cut_to(v: Value, places: int) -> Value {
    let read = number(v)->0;
    let scale = ten_to(places as nat) as int;
    if places == 0 {
        Value::Int(towards_zero(fraction(read).0, fraction(read).1))
    } else {
        real_value(whole_places(read, scale)->0, scale)
    }
}

/// A number cut to a whole one, as the module has it.
#[verifier::spinoff_prover]
proof fn lemma_cut_whole(v: Value)
    requires
        rounds_to(v, 0),
    ensures
        as_kind(v, Kind::Int, None) == cut_to(v, 0),
{
    lemma_one_is_settled(v);
    assert(number(v) == number(one(v)));
}

/// A number times a power of ten, as the module has it.
#[verifier::spinoff_prover]
proof fn lemma_product(v: Value, scale: int)
    requires
        number(v) is Some,
        fits(scale),
    ensures
        ({
            let made = applied(Operator::Multiply, v, Value::Int(scale));
            let (n, d) = fraction(number(v)->0);
            &&& number(v)->0 is Int ==> made == int_value(n * scale)
            &&& !(number(v)->0 is Int) ==> made == real_value(n * scale, d)
        }),
{
    hide(real_value);
    lemma_one_is_settled(v);
    let read = number(v)->0;
    assert(one(Value::Int(scale)) == Value::Int(scale));
    assert(!clocked(one(v)));
    assert(operand(v) == Some(read));
    assert(operand(Value::Int(scale)) == Some(Value::Int(scale)));
    assert(fraction(read).1 * 1 == fraction(read).1);
    assert(!clocked(read));
}

/// A whole number of parts, each one a so-and-so-manieth.
#[verifier::spinoff_prover]
proof fn lemma_parts(whole: int, scale: int)
    requires
        scale > 0,
    ensures
        applied(Operator::Divide, Value::Int(whole), Value::Int(scale)) == real_value(whole, scale),
{
    hide(real_value);
    assert(operand(Value::Int(whole)) == Some(Value::Int(whole)));
    assert(operand(Value::Int(scale)) == Some(Value::Int(scale)));
    assert(whole * 1 == whole && 1 * scale == scale);
}

/// What is cut off a number that has so many whole units of its last place.
#[verifier::spinoff_prover]
proof fn lemma_cut_product(read: Value, scale: int, made: Value)
    requires
        read is Int || read is Real,
        whole_places(read, scale) matches Some(whole) && fits(whole),
        read is Int ==> made == int_value(fraction(read).0 * scale),
        !(read is Int) ==> made == real_value(fraction(read).0 * scale, fraction(read).1),
    ensures
        as_kind(made, Kind::Int, None) == Value::Int(whole_places(read, scale)->0),
{
    hide(opentide_semantics::number::nearest);
    let whole = whole_places(read, scale)->0;
    if read is Int {
        assert(made == Value::Int(whole));
        assert(fraction(made) == (whole, 1int));
    } else {
        assert(made is Real);
        assert(number(made) == Some(made));
    }
    assert(one(made) == made);
}

/// The number that a cut leaves, step by step as the module has it.
#[verifier::spinoff_prover]
proof fn lemma_cut_steps(v: Value, places: int)
    requires
        1 <= places <= 15,
        rounds_to(v, places),
    ensures
        ({
            let scale = ten_to(places as nat) as int;
            let cut = as_kind(applied(Operator::Multiply, v, Value::Int(scale)), Kind::Int, None);
            applied(Operator::Divide, cut, Value::Int(scale)) == cut_to(v, places)
        }),
{
    hide(real_value);
    hide(applied);
    hide(as_kind);
    hide(whole_places);
    hide(round);
    hide(ten_to);
    let scale = ten_to(places as nat) as int;
    lemma_tens(places as nat);
    lemma_product(v, scale);
    let read = number(v)->0;
    assert(read is Int || read is Real) by {
        assert(number(v) == Some(read));
    }
    lemma_cut_product(read, scale, applied(Operator::Multiply, v, Value::Int(scale)));
    lemma_parts(whole_places(read, scale)->0, scale);
}

/// What the page says of a value that is asked for so many places.
#[verifier::spinoff_prover]
proof fn lemma_places(q: Asked, v: Value, places: int, unknown: Value, values: Seq<Value>)
    requires
        0 <= places <= 15,
        values.len() == 2,
        values[0] == v,
        argument(values, 1) == Value::Int(places),
        rounds_to(argument(values, 0), places),
    ensures
        rounds_to(v, places),
        math_round(q, values, unknown) == if second(q.env, "yaral:round_digits"@) {
            cut_to(v, places)
        } else {
            round(v, half_in(q.env), places)
        },
{
    lemma_one_is_settled(v);
    lemma_tens(places as nat);
    assert(number(v) == number(one(v)));
    if places == 0 {
        let n = fraction(number(v)->0).0;
        let d = fraction(number(v)->0).1;
        let scale = ten_to((-places) as nat) as int;
        let whole = towards_zero(n, d);
        assert(scale == 1);
        assert(d * scale == d) by (nonlinear_arith)
            requires
                scale == 1,
        ;
        assert(whole * scale == whole) by (nonlinear_arith)
            requires
                scale == 1,
        ;
    }
}

/// One of two terms is worth what the one that is taken is.
#[verifier::spinoff_prover]
proof fn lemma_either_worth(
    w: World,
    r: Term,
    why: Unknown,
    a: Term,
    b: Term,
    at: Scope,
    u: Value,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                a.formal(),
                b.formal(),
            )),
        worth(w, a, at, u),
        worth(w, b, at, v),
    ensures
        worth(
            w,
            r,
            at,
            if second(w.env, why.name()) {
                v
            } else {
                u
            },
        ),
{
    let out = if second(w.env, why.name()) {
        v
    } else {
        u
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        out,
    ) by {
        lemma_open_term_taken(w, x->Open_0, at, out);
    }
}

/// The term of [`nearest_to`] is worth what the page says.
#[verifier::spinoff_prover]
proof fn lemma_nearest_to(
    q: Asked,
    w: World,
    at: Scope,
    values: Seq<Value>,
    unknown: Value,
    places: int,
    how: Unknown,
    ways: (Term, Term),
    either: Term,
    nothing: Term,
    r: Term,
)
    requires
        q.env == w.env,
        how.name() == "yaral:round_digits"@,
        0 <= places <= 15,
        values.len() == 2,
        argument(values, 1) == Value::Int(places),
        rounds_to(argument(values, 0), places),
        worth(w, ways.0, at, round(values[0], half_in(w.env), places)),
        worth(w, ways.1, at, cut_to(values[0], places)),
        forall|x: means::Term| #[trigger]
            says_term(either.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                how,
                ways.0.formal(),
                ways.1.formal(),
            )),
        worth(w, nothing, at, Value::Int(0)),
        forall|v: Value, u: Value|
            #![trigger worth(w, either, at, v), worth(w, nothing, at, u)]
            worth(w, either, at, v) && worth(w, nothing, at, u) ==> worth(
                w,
                r,
                at,
                if v is Missing {
                    u
                } else {
                    v
                },
            ),
    ensures
        worth(w, r, at, math_round(q, values, unknown)),
{
    hide(math_round);
    hide(round);
    hide(ten_to);
    hide(whole_places);
    let v = values[0];
    lemma_places(q, v, places, unknown, values);
    lemma_either_worth(
        w,
        either,
        how,
        ways.0,
        ways.1,
        at,
        round(v, half_in(w.env), places),
        cut_to(v, places),
    );
}

/// The value of an argument is asked of the same as what is given.
proof fn lemma_asked_alike(v: Value, places: int)
    requires
        rounds_to(one(v), places),
    ensures
        rounds_to(v, places),
{
    lemma_one_is_settled(v);
    assert(number(v) == number(one(v)));
}

/// The first powers of ten.
proof fn lemma_tens(n: nat)
    requires
        n <= 15,
    ensures
        0 < ten_to(n) <= 1_000_000_000_000_000,
        ten_to(0) == 1,
        ten_to(1) == 10,
        ten_to(2) == 100,
        ten_to(3) == 1_000,
        ten_to(4) == 10_000,
        ten_to(5) == 100_000,
        ten_to(6) == 1_000_000,
        ten_to(7) == 10_000_000,
        ten_to(8) == 100_000_000,
        ten_to(9) == 1_000_000_000,
        ten_to(10) == 10_000_000_000,
        ten_to(11) == 100_000_000_000,
        ten_to(12) == 1_000_000_000_000,
        ten_to(13) == 10_000_000_000_000,
        ten_to(14) == 100_000_000_000_000,
        ten_to(15) == 1_000_000_000_000_000,
{
    reveal_with_fuel(ten_to, 17);
}

} // verus!

/// 10 to the power of a number of places.
#[verus_spec(r =>
    requires
        places <= 15,
    ensures
        r == ten_to(places as nat),
)]
fn tens(places: u32) -> i64 {
    proof! { lemma_tens(places as nat); }
    match places {
        0 => 1,
        1 => 10,
        2 => 100,
        3 => 1_000,
        4 => 10_000,
        5 => 100_000,
        6 => 1_000_000,
        7 => 10_000_000,
        8 => 100_000_000,
        9 => 1_000_000_000,
        10 => 10_000_000_000,
        11 => 100_000_000_000,
        12 => 1_000_000_000_000,
        13 => 10_000_000_000_000,
        14 => 100_000_000_000_000,
        _ => 1_000_000_000_000_000,
    }
}

/// A value rounded to so many decimal places, with the half open.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        half.name() == "yaral:round_half"@ ==> forall|w: World, at: Scope, v: Value|
            #[trigger] worth(w, *of, at, v) ==> worth(w, r, at, round(v, half_in(w.env), places as int)),
)]
fn rounded_to(of: &Term, places: u32, half: &Unknown) -> Term {
    let args = vec![of.again()];
    proof_decl! { let ghost asked = args@; }
    let first = Term::call("round", args);
    proof_decl! { let ghost before = first.formal(); }
    let halved = first.with("half", Choice::open(half, "away", "even"));
    proof_decl! { let ghost middle = halved; }
    let r = halved.with("digits", places);
    proof! {
        if half.name() == "yaral:round_half"@ {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies worth(
                w, r, at, round(v, half_in(w.env), places as int)) by {
                lemma_same_worth(w, *of, asked[0], at, v);
                lemma_round_worth(before, middle, r, Some(places as int), *half, asked, w, at, v);
            }
        }
    }
    r
}

/// A value cut to so many decimal places.
#[verus_spec(r =>
    requires
        places <= 15,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #[trigger] worth(w, *of, at, v) && rounds_to(v, places as int) ==> worth(w, r, at, cut_to(v, places as int)),
)]
fn cut_short(of: &Term, places: u32) -> Term {
    if places == 0 {
        let same = of.again();
        proof_decl! { let ghost value = same; }
        let r = as_a(same, Kind::Int, None);
        proof! {
            assert forall|w: World, at: Scope, v: Value|
                #[trigger] worth(w, *of, at, v) && rounds_to(v, 0) implies worth(w, r, at, cut_to(v, 0)) by {
                lemma_same_worth(w, *of, value, at, v);
                lemma_cut_whole(v);
            }
        }
        return r;
    }
    let value = of.again();
    proof_decl! { let ghost own = value; }
    let scale = tens(places);
    let by = Term::constant(Constant::Int(scale));
    proof_decl! { let ghost times = by; }
    let again = by.again();
    proof_decl! { let ghost more = again; }
    let product = operate(Operator::Multiply, value, again);
    proof_decl! { let ghost made = product; }
    let whole = as_a(product, Kind::Int, None);
    proof_decl! { let ghost kept = whole; }
    let r = operate(Operator::Divide, whole, by);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #[trigger] worth(w, *of, at, v) && rounds_to(v, places as int) implies worth(w, r, at, cut_to(v, places as int)) by {
            let ten = Value::Int(scale as int);
            lemma_same_worth(w, *of, own, at, v);
            lemma_constant_worth(w, Constant::Int(scale), times, at);
            lemma_same_worth(w, times, more, at, ten);
            let first = applied(Operator::Multiply, v, ten);
            assert(worth(w, made, at, first));
            assert(worth(w, kept, at, as_kind(first, Kind::Int, None)));
            lemma_cut_steps(v, places as int);
        }
    }
    r
}

/// A value rounded to so many decimal places, or cut there, as the page's example is: no page
/// says which; 0 where it is no number.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        places <= 15,
    ensures
        plainly(r.formal()),
        half.name() == "yaral:round_half"@ && how.name() == "yaral:round_digits"@ ==> forall|
            q: Asked,
            w: World,
            at: Scope,
            values: Seq<Value>,
            unknown: Value,
        |
            #![trigger all_worth(w, terms_of(given@), at, values), math_round(q, values, unknown)]
            q.env == w.env && all_worth(w, terms_of(given@), at, values) && values.len() == 2
                && argument(values, 1) == Value::Int(places as int) && rounds_to(argument(values, 0), places as int)
                ==> worth(w, r, at, math_round(q, values, unknown)),
)]
pub(super) fn nearest_to(given: &[Given], places: u32, half: &Unknown, how: &Unknown) -> Term {
    let of = &given[0].term;
    let rounded = rounded_to(of, places, half);
    let cut = cut_short(of, places);
    proof_decl! { let ghost ways = (rounded, cut); }
    let either = Term::open(how, rounded, cut);
    proof_decl! { let ghost both = either; }
    let none = Term::constant(Constant::Int(0));
    proof_decl! { let ghost nothing = none; }
    let r = or_else(either, none);
    proof! {
        if half.name() == "yaral:round_half"@ && how.name() == "yaral:round_digits"@ {
            assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>, unknown: Value|
                #![trigger all_worth(w, terms_of(given@), at, values), math_round(q, values, unknown)]
                q.env == w.env && all_worth(w, terms_of(given@), at, values) && values.len() == 2
                    && argument(values, 1) == Value::Int(places as int) && rounds_to(argument(values, 0), places as int)
                    implies worth(w, r, at, math_round(q, values, unknown)) by {
                assert(terms_of(given@)[0] == given@[0].term);
                assert(worth(w, *of, at, values[0]));
                lemma_asked_alike(values[0], places as int);
                lemma_constant_worth(w, Constant::Int(0), nothing, at);
                lemma_nearest_to(q, w, at, values, unknown, places as int, *how, ways, both, nothing, r);
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::tens;

    #[test]
    fn each_place_is_ten_times_the_one_before() {
        assert_eq!(tens(0), 1);
        for places in 1..=15 {
            assert_eq!(tens(places), 10 * tens(places - 1), "{places}");
        }
    }
}
