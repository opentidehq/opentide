//! The builders that the functions of every part share: a call of two terms, a quotient, a
//! remainder, a comparison and a whole number, each at its place.
//!
//! What is proved: each is the node it builds (`by_name`, `tests`), a whole number is worth
//! itself, and a quotient and a remainder are worth what the division of the definition gives
//! of the values of the two terms, whatever they are.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, reads_lists, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{divide, modulo, operand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_arguments_give, lemma_call_worth, lemma_called, lemma_calls, lemma_option,
    made_call,
};
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, lemma_absent, lemma_dressed_term, lemma_there, open_json, put_in, says,
    says_function, says_term, terms_say,
};
use crate::placed::{plain_term, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, second, tests, worth};

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, other};

use super::Lowerer;

/// The names of functions and options, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => {
        letters![
            "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
            "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
            "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
            "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
            "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
            "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
        ]
    };
}

verus! {

/// Whether a term is a call of a core function by this name, as `Term::call` makes one.
pub open spec fn by_name(r: Term, name: Seq<char>, args: Seq<Term>) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
            each(args),
            xs,
        ) && says_function(call_json(name, each(args)), f))
}

/// Whether a function is a division, or what one leaves.
spec fn of_division(f: means::Function) -> bool {
    f is Divide || f is Modulo
}

/// What it gives of two values.
spec fn division_of(e: Env, f: means::Function, a: Value, b: Value) -> Value {
    match f {
        means::Function::Divide { result } => divide(a, b, taken(e, result)),
        means::Function::Modulo { result } => modulo(a, b, taken(e, result)),
        _ => Value::Missing,
    }
}

/// It reads of each no more than the operand it is.
proof fn lemma_division_alike(e: Env, f: means::Function, a: Value, b: Value)
    requires
        of_division(f),
    ensures
        division_of(e, f, a, b) == division_of(e, f, one(a), one(b)),
{
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    assert(operand(a) == operand(one(a)));
    assert(operand(b) == operand(one(b)));
}

proof fn lemma_divide_of(
    e: Env,
    f: means::Function,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Divide,
        of.len() == 2,
    ensures
        function(e, f, of, inner) == Ok::<Value, Stop>(division_of(e, f, of[0], of[1])),
{
    reveal(function);
}

proof fn lemma_modulo_of(
    e: Env,
    f: means::Function,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Modulo,
        of.len() == 2,
    ensures
        function(e, f, of, inner) == Ok::<Value, Stop>(division_of(e, f, of[0], of[1])),
{
    reveal(function);
}

/// A call of it is its function of the two values, each a value of its own, or nothing
/// where one is not there or is a list.
proof fn lemma_division_asked(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of_division(f),
    ensures
        call(e, f, seq![a, b], false, inner) == (if some_missing(seq![one(a), one(b)]) || some_list(
            seq![one(a), one(b)],
            0,
        ) {
            Ok::<Value, Stop>(Value::Missing)
        } else {
            function(e, f, seq![one(a), one(b)], inner)
        }),
{
    reveal(call);
    assert(!reads_lists(f));
    assert(seq![a, b].map_values(|v: Value| one(v)) =~= seq![one(a), one(b)]);
}

/// A call of it gives that, of any two values.
#[verifier::spinoff_prover]
proof fn lemma_division_called(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of_division(f),
    ensures
        call(e, f, seq![a, b], false, inner) == Ok::<Value, Stop>(division_of(e, f, a, b)),
{
    let own = seq![one(a), one(b)];
    lemma_division_asked(e, f, a, b, inner);
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    lemma_division_alike(e, f, a, b);
    assert(own[0] == one(a) && own[1] == one(b));
    if some_missing(own) {
        assert(one(a) is Missing || one(b) is Missing);
        assert(operand(one(a)) is None || operand(one(b)) is None);
    } else if some_list(own, 0) {
        assert(one(a) is List || one(b) is List);
        assert(operand(one(a)) is None || operand(one(b)) is None);
    } else {
        if f is Divide {
            lemma_divide_of(e, f, own, inner);
        } else {
            lemma_modulo_of(e, f, own, inner);
        }
    }
}

/// The values of a division, that the function of the call gives.
proof fn lemma_division(e: Env, f: means::Function, a: Value, b: Value)
    requires
        of_division(f),
    ensures
        comes_out(e, f, seq![a, b], division_of(e, f, a, b)),
{
    let values = seq![a, b];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(division_of(e, f, a, b)) by {
        lemma_division_called(e, f, a, b, inner);
    }
}

/// A call with an option is read as its name says.
pub(crate) proof fn lemma_with_option(
    first: Term,
    r: Term,
    name: Seq<char>,
    args: Seq<Term>,
    key: Seq<char>,
    v: formal::Json,
    x: means::Term,
) -> (deep: nat)
    requires
        first.formal() == call_json(name, each(args)),
        put_in(first.formal(), key, v, r.formal()),
        key == "result"@,
        says_term(r.formal(), x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(each(args), xs)
            && form::function_form(form::readers(deep), r.formal()) == Some(f),
        opentide_semantics::canonical::get(r.formal(), "call"@) == Some(formal::Json::Str(name)),
        opentide_semantics::canonical::get(r.formal(), key) == Some(v),
{
    letters!["result" "call" "args" "lists" "field" "const"];
    lemma_calls(name, each(args));
    lemma_option(first.formal(), name, each(args), key, v, r.formal());
    lemma_called(r.formal(), name, each(args), x)
}

/// The two ways that the quotient of a remainder may be rounded.
spec fn cut_or_floor() -> formal::Json {
    formal::Json::List(seq![formal::Json::Str("truncate"@), formal::Json::Str("floor"@)])
}

/// The option of the two is read as the one that the environment picks.
#[verifier::spinoff_prover]
proof fn lemma_sign_open(why: Unknown, c: means::Choice<Whole>)
    requires
        form::option::<Whole>(open_json(why, cut_or_floor())) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                Whole::Floor
            } else {
                Whole::Truncate
            },
{
    letters!["open" "id" "reason" "truncate" "floor"];
    let (cut, down) = (formal::Json::Str("truncate"@), formal::Json::Str("floor"@));
    lemma_word(Whole::Truncate, cut);
    lemma_word(Whole::Floor, down);
    let j = open_json(why, cut_or_floor());
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert(!has_key(cut, "open"@));
    assert(!has_key(down, "open"@));
    assert(form::word_of::<Whole>(cut) == Some(Whole::Truncate));
    assert(form::word_of::<Whole>(down) == Some(Whole::Floor));
}

/// A call of `multiply`, `add` or `subtract` is one.
pub(super) proof fn lemma_operation_named(name: Seq<char>, args: Seq<Term>, x: means::Term)
    requires
        name == "add"@ || name == "subtract"@ || name == "multiply"@,
        says_term(call_json(name, each(args)), x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(each(args), xs) && f == (if name
            == "add"@ {
            means::Function::Add
        } else if name == "subtract"@ {
            means::Function::Subtract
        } else {
            means::Function::Multiply
        }),
{
    names!();
    lemma_calls(name, each(args));
    let deep = lemma_called(call_json(name, each(args)), name, each(args), x);
    reveal(form::function_form);
}

/// Which way the quotient of a remainder is rounded, which nobody says.
pub(super) open spec fn sign_of(q: Asked) -> Whole {
    if other(q, "remainder_sign"@) {
        Whole::Floor
    } else {
        Whole::Truncate
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lowerer<'_> {
    /// A whole number.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Int(of as int)),
    )]
    pub(super) fn whole(&self, of: i64, at: ByteSpan) -> Term {
        let made = Term::constant(Constant::Int(of));
        proof_decl! { let ghost constant = made; }
        let r = plain_term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Int(of as int)) by {
                lemma_constant_worth(w, Constant::Int(of), constant, s);
            }
        }
        r
    }

    /// A call of two terms at one place.
    #[verus_spec(r =>
        ensures
            by_name(r, function@, seq![a, b]),
    )]
    pub(super) fn two(&self, function: &str, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        let made = Term::call(function, args);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(asked =~= seq![x, y]);
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
            t matches means::Term::Call(f, xs, false) && terms_say(each(asked), xs)
                && says_function(call_json(function@, each(asked)), f)) by {
                assert(says_term(first.formal(), t));
            }
        }
        r
    }

    /// `a / b`, rounded down.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) ==> worth(
                    w,
                    r,
                    s,
                    divide(u, v, Quotient::Floor),
                ),
    )]
    pub(super) fn quotient(&self, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("divide", args);
        let made = call.with("result", "floor");
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            let f = means::Function::Divide { result: means::Choice::Set(Quotient::Floor) };
            assert(asked =~= seq![x, y]);
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
            t matches means::Term::Call(g, xs, false) && g == f && terms_say(each(asked), xs)) by {
                assert(says_term(first.formal(), t));
                names!();
                letters!["result" "real" "truncate" "floor"];
                let deep = lemma_with_option(call, made, "divide"@, asked, "result"@, "floor".formal(), t);
                reveal(form::function_form);
                reveal(form::divide_form);
                assert("floor"@.len() != "real"@.len() && "floor"@.len() != "truncate"@.len());
                lemma_word(Quotient::Floor, formal::Json::Str("floor"@));
            }
            assert(made_call(r, f, asked));
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) implies worth(w, r, s, divide(u, v, Quotient::Floor)) by {
                lemma_division(w.env, f, u, v);
                lemma_call_worth(w, r, f, asked, s, seq![u, v], divide(u, v, Quotient::Floor));
            }
        }
        r
    }

    /// `a / b`, which is not cut to a whole number, with the sign that the query writes.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) ==> worth(w, r, s, divide(u, v, Quotient::Real)),
    )]
    pub(super) fn divided(&self, a: Term, b: Term, written: &str, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("divide", args);
        let first = call.with("result", "real");
        proof_decl! { let ghost optioned = first; }
        let made = first.written(written);
        proof_decl! { let ghost second = made; }
        let r = term(&self.s, made, at);
        proof! {
            let f = means::Function::Divide { result: means::Choice::Set(Quotient::Real) };
            assert(asked =~= seq![x, y]);
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
            t matches means::Term::Call(g, xs, false) && g == f && terms_say(each(asked), xs)) by {
                assert(says_term(second.formal(), t));
                lemma_dressed_term(second.formal(), optioned.formal(), t);
                names!();
                letters!["result" "real" "truncate" "floor"];
                let deep = lemma_with_option(call, optioned, "divide"@, asked, "result"@, "real".formal(), t);
                reveal(form::function_form);
                reveal(form::divide_form);
                assert("floor"@.len() != "real"@.len() && "real"@.len() != "truncate"@.len());
                lemma_word(Quotient::Real, formal::Json::Str("real"@));
            }
            assert(made_call(r, f, asked));
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) implies worth(w, r, s, divide(u, v, Quotient::Real)) by {
                lemma_division(w.env, f, u, v);
                lemma_call_worth(w, r, f, asked, s, seq![u, v], divide(u, v, Quotient::Real));
            }
        }
        r
    }

    /// `a % b`, with the quotient cut or rounded down: no page says which.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, u: Value, v: Value|
                #![trigger q.env, worth(w, a, s, u), worth(w, b, s, v)]
                q.env == w.env && worth(w, a, s, u) && worth(w, b, s, v) ==> worth(w, r, s, modulo(u, v, sign_of(q))),
    )]
    pub(super) fn left_over(&self, a: Term, b: Term, written: &str, at: ByteSpan) -> Term {
        let why = self.unknown("remainder_sign");
        proof_decl! { let ghost (x, y, named) = (a, b, why); }
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("modulo", args);
        let first = call.with("result", Choice::open(&why, "truncate", "floor"));
        proof_decl! { let ghost optioned = first; }
        let made = first.written(written);
        proof_decl! { let ghost second = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(asked =~= seq![x, y]);
            let open = open_json(named, cut_or_floor());
            assert forall|q: Asked, w: World, s: Scope, u: Value, v: Value|
                #![trigger q.env, worth(w, x, s, u), worth(w, y, s, v)]
                q.env == w.env && worth(w, x, s, u) && worth(w, y, s, v)
                    implies worth(w, r, s, modulo(u, v, sign_of(q))) by {
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(w, t, s, modulo(u, v, sign_of(q))) by {
                    assert(says_term(second.formal(), t));
                    lemma_dressed_term(second.formal(), optioned.formal(), t);
                    names!();
                    letters!["result"];
                    let deep = lemma_with_option(call, optioned, "modulo"@, asked, "result"@, open, t);
                    reveal(form::function_form);
                    reveal(form::modulo_form);
                    let f = t->Call_0;
                    lemma_sign_open(named, f->Modulo_result);
                    lemma_division(w.env, f, u, v);
                    let values = seq![u, v];
                    lemma_arguments_give(w, asked, t->Call_1, s, values);
                    lemma_call_gives(w, f, t->Call_1, false, s, values, modulo(u, v, sign_of(q)));
                }
            }
        }
        r
    }

    /// `a` modulo a whole number, with the quotient rounded down.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, a, s, u)]
                worth(w, a, s, u) ==> worth(
                    w,
                    r,
                    s,
                    modulo(u, Value::Int(b as int), Whole::Floor),
                ),
    )]
    pub(super) fn remainder(&self, a: Term, b: i64, at: ByteSpan) -> Term {
        let whole = self.whole(b, at);
        proof_decl! { let ghost (x, y) = (a, whole); }
        let r = self.remainder_of(a, whole, at);
        proof! {
            assert forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, x, s, u)]
                worth(w, x, s, u) implies worth(w, r, s, modulo(u, Value::Int(b as int), Whole::Floor)) by {
                assert(worth(w, y, s, Value::Int(b as int)));
            }
        }
        r
    }

    /// `a` modulo `b`, with the quotient rounded down.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, a, s, u), worth(w, b, s, v)]
                worth(w, a, s, u) && worth(w, b, s, v) ==> worth(w, r, s, modulo(u, v, Whole::Floor)),
    )]
    pub(super) fn remainder_of(&self, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("modulo", args);
        let made = call.with("result", "floor");
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            let f = means::Function::Modulo { result: means::Choice::Set(Whole::Floor) };
            assert(asked =~= seq![x, y]);
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
            t matches means::Term::Call(g, xs, false) && g == f && terms_say(each(asked), xs)) by {
                assert(says_term(first.formal(), t));
                names!();
                letters!["result" "real" "truncate" "floor"];
                let deep = lemma_with_option(call, made, "modulo"@, asked, "result"@, "floor".formal(), t);
                reveal(form::function_form);
                reveal(form::modulo_form);
                assert("floor"@.len() != "truncate"@.len());
                lemma_word(Whole::Floor, formal::Json::Str("floor"@));
            }
            assert(made_call(r, f, asked));
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, x, s, u), worth(w, y, s, v)]
                worth(w, x, s, u) && worth(w, y, s, v) implies worth(w, r, s, modulo(u, v, Whole::Floor)) by {
                lemma_division(w.env, f, u, v);
                lemma_call_worth(w, r, f, asked, s, seq![u, v], modulo(u, v, Whole::Floor));
            }
        }
        r
    }

    /// A comparison of two values that are there.
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> tests(p, a, op, seq![b]),
    )]
    pub(super) fn holds(&self, a: Term, op: Op, b: Term, at: ByteSpan) -> Predicate {
        let made = test(a, op, vec![b]);
        put(&self.s, made, at)
    }
}
