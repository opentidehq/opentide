//! What the terms that [`super`] builds are worth.
#![cfg_attr(not(verus_keep_ghost), allow(unused_imports))]
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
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
    RealFunction, absolute, clocked, number, operand, real_call, round,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Half, Kind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_arguments_give, lemma_call_worth, lemma_called, lemma_calls, lemma_option,
    made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, lemma_absent, lemma_there, open_json, put_in, says_function, says_term,
    terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::has_key;

#[cfg(verus_keep_ghost)]
use super::super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{
    ceil_of, double, floor_of, half_of, is_math, math_given, math_of, no_bool, round_given,
    round_of, unless_past, written_or,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::open_name;
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::named_value;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{field, field_of};
#[cfg(verus_keep_ghost)]
use crate::told::there;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;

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

/// The functions of one number that a call without options names.
pub open spec fn plain_one(name: Text) -> Option<means::Function> {
    if name == "abs"@ {
        Some(means::Function::Abs)
    } else if name == "floor"@ {
        Some(means::Function::Floor)
    } else if name == "ceil"@ {
        Some(means::Function::Ceil)
    } else if name == "sqrt"@ {
        Some(means::Function::Sqrt)
    } else if name == "exp"@ {
        Some(means::Function::Exp)
    } else if name == "sin"@ {
        Some(means::Function::Sin)
    } else if name == "cos"@ {
        Some(means::Function::Cos)
    } else if name == "tan"@ {
        Some(means::Function::Tan)
    } else if name == "asin"@ {
        Some(means::Function::Asin)
    } else if name == "acos"@ {
        Some(means::Function::Acos)
    } else if name == "atan"@ {
        Some(means::Function::Atan)
    } else {
        None
    }
}

/// Whether a function is one of one number, with the base of a logarithm as its option.
pub open spec fn of_one_number(f: means::Function) -> bool {
    f is Abs || f is Floor || f is Ceil || f is Sqrt || f is Exp || f is Sin || f is Cos || f is Tan
        || f is Asin || f is Acos || f is Atan || f is Log
}

/// What such a function gives of a value that is a number as it is.
pub open spec fn one_gives(f: means::Function, v: Value) -> Value {
    match f {
        means::Function::Abs => absolute(v),
        means::Function::Floor => floor_of(v),
        means::Function::Ceil => ceil_of(v),
        means::Function::Sqrt => real_call(RealFunction::Sqrt, v, v),
        means::Function::Exp => real_call(RealFunction::Exp, v, v),
        means::Function::Sin => real_call(RealFunction::Sin, v, v),
        means::Function::Cos => real_call(RealFunction::Cos, v, v),
        means::Function::Tan => real_call(RealFunction::Tan, v, v),
        means::Function::Asin => real_call(RealFunction::Asin, v, v),
        means::Function::Acos => real_call(RealFunction::Acos, v, v),
        means::Function::Atan => real_call(RealFunction::Atan, v, v),
        means::Function::Log { base: None } => real_call(RealFunction::Ln, v, v),
        means::Function::Log { base: Some(base) } => real_call(RealFunction::Log, v, base),
        _ => Value::Missing,
    }
}

/// A call of one of them is one.
pub proof fn lemma_plain_one(name: Text, args: formal::Json, f: means::Function)
    requires
        plain_one(name) is Some,
        says_function(call_json(name, args), f),
    ensures
        Some(f) == plain_one(name),
{
    names!();
    reveal(says_function);
    reveal(form::function_form);
    lemma_calls(name, args);
}

/// A function of one number reads a value as its one value.
proof fn lemma_one_alike(f: means::Function, v: Value)
    requires
        of_one_number(f),
    ensures
        one_gives(f, v) == one_gives(f, one(v)),
{
    lemma_one_is_settled(v);
    assert(number(v) == number(one(v)));
    assert(operand(v) == operand(one(v)));
    assert(clocked(one(v)) == clocked(one(one(v))));
}

/// And gives nothing of what is missing, or a list of several.
proof fn lemma_one_none(f: means::Function, x: Value)
    requires
        of_one_number(f),
        x is Missing || x is List,
        one(x) == x,
    ensures
        one_gives(f, x) == Value::Missing,
{
    assert(number(x) is None);
    assert(operand(x) is None);
}

/// A call of such a function is what it gives, whatever the value is.
#[verifier::spinoff_prover]
pub proof fn lemma_one_called(
    e: Env,
    f: means::Function,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of_one_number(f),
    ensures
        call(e, f, seq![v], false, inner) == Ok::<Value, Stop>(one_gives(f, v)),
{
    reveal(call);
    reveal(function);
    lemma_one_is_settled(v);
    lemma_one_alike(f, v);
    let x = one(v);
    assert(seq![v].map_values(|y: Value| one(y)) =~= seq![x]);
    if x is Missing {
        lemma_one_none(f, x);
        assert(seq![x][0] is Missing);
    } else if x is List {
        lemma_one_none(f, x);
        assert(seq![x][0] is List);
    }
}

/// A call of one of them is worth what it gives of the value of its argument.
pub proof fn lemma_one_worth(w: World, r: Term, f: means::Function, a: Term, at: Scope, v: Value)
    requires
        of_one_number(f),
        made_call(r, f, seq![a]),
        worth(w, a, at, v),
    ensures
        worth(w, r, at, one_gives(f, v)),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, seq![v], false, inner) == Ok::<Value, Stop>(one_gives(f, v)) by {
        lemma_one_called(w.env, f, v, inner);
    }
    assert(comes_out(w.env, f, seq![v], one_gives(f, v)));
    lemma_call_worth(w, r, f, seq![a], at, seq![v], one_gives(f, v));
}

/// The function of a `math:` name of one number; `math:arctan` for any other.
pub open spec fn math_one_function(name: Text) -> means::Function {
    if name == "math:abs"@ {
        means::Function::Abs
    } else if name == "math:floor"@ {
        means::Function::Floor
    } else if name == "math:ceil"@ {
        means::Function::Ceil
    } else if name == "math:sqrt"@ {
        means::Function::Sqrt
    } else if name == "math:log"@ {
        means::Function::Log { base: None }
    } else if name == "math:log10"@ {
        means::Function::Log { base: Some(Value::Int(10)) }
    } else if name == "math:log2"@ {
        means::Function::Log { base: Some(Value::Int(2)) }
    } else if name == "math:exp"@ {
        means::Function::Exp
    } else if name == "math:sin"@ {
        means::Function::Sin
    } else if name == "math:cos"@ {
        means::Function::Cos
    } else if name == "math:tan"@ {
        means::Function::Tan
    } else if name == "math:arcsin"@ {
        means::Function::Asin
    } else if name == "math:arccos"@ {
        means::Function::Acos
    } else {
        means::Function::Atan
    }
}

/// The function that a name and the base of a logarithm are: no base is 0.
pub open spec fn named_function(name: Text, base: u32) -> means::Function {
    if name == "log"@ {
        means::Function::Log {
            base: if base == 0 {
                None
            } else {
                Some(Value::Int(base as int))
            },
        }
    } else {
        match plain_one(name) {
            Some(f) => f,
            None => means::Function::Atan,
        }
    }
}

/// A `math:` function of one number gives what its function gives of the number as a double.
pub proof fn lemma_math_of(name: Text, v: Value)
    ensures
        math_of(name, v) == one_gives(math_one_function(name), double(v)),
{
}

/// A call of `log` with a base is read as that.
pub proof fn lemma_log_made(first: Term, r: Term, base: u32, args: Seq<Term>, x: means::Term)
    requires
        first.formal() == call_json("log"@, each(args)),
        put_in(first.formal(), "base"@, formal::Json::Int(base as int), r.formal()),
        says_term(r.formal(), x),
    ensures
        x matches means::Term::Call(f, xs, false) && f == (means::Function::Log {
            base: Some(Value::Int(base as int)),
        }) && terms_say(each(args), xs),
{
    names!();
    letters!["base" "call" "args" "lists" "field" "const"];
    lemma_calls("log"@, each(args));
    lemma_option(
        first.formal(),
        "log"@,
        each(args),
        "base"@,
        formal::Json::Int(base as int),
        r.formal(),
    );
    let deep = lemma_called(r.formal(), "log"@, each(args), x);
    reveal(form::function_form);
    reveal(form::log_form);
}

/// A call of `round` with the half that the environment picks.
pub open spec fn rounding(half: means::Choice<Half>) -> means::Function {
    means::Function::Round { half, digits: 0 }
}

/// A call of it is what it gives, whatever the value is.
#[verifier::spinoff_prover]
proof fn lemma_round_called(
    e: Env,
    half: means::Choice<Half>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, rounding(half), seq![v], false, inner) == Ok::<Value, Stop>(
            round(v, taken(e, half), 0),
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

/// The two halves a number may be rounded by, as they are written: up, or away from zero.
pub open spec fn up_or_away() -> formal::Json {
    formal::Json::List(seq![formal::Json::Str("up"@), formal::Json::Str("away"@)])
}

/// The option of the two halves is read as the one that the environment picks.
#[verifier::spinoff_prover]
proof fn lemma_half_open(why: Unknown, c: means::Choice<Half>)
    requires
        form::option::<Half>(open_json(why, up_or_away())) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                Half::Away
            } else {
                Half::Up
            },
{
    letters!["open" "id" "reason" "up" "away" "even"];
    let (up, away) = (formal::Json::Str("up"@), formal::Json::Str("away"@));
    lemma_word(Half::Up, up);
    lemma_word(Half::Away, away);
    let j = open_json(why, up_or_away());
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert(!has_key(up, "open"@));
    assert(!has_key(away, "open"@));
    assert(form::word_of::<Half>(up) == Some(Half::Up));
    assert(form::word_of::<Half>(away) == Some(Half::Away));
}

/// A call of `round` with the half open is worth the rounded value.
pub proof fn lemma_round_worth(
    first: formal::Json,
    r: Term,
    why: Unknown,
    args: Seq<Term>,
    w: World,
    at: Scope,
    v: Value,
    q: Asked,
)
    requires
        first == call_json("round"@, each(args)),
        why.name() == open_name("round_half"@),
        put_in(first, "half"@, open_json(why, up_or_away()), r.formal()),
        args.len() == 1,
        worth(w, args[0], at, v),
        q.env == w.env,
    ensures
        worth(w, r, at, round(v, half_of(q), 0)),
{
    names!();
    letters!["half" "digits" "up" "away" "call" "args" "lists" "field" "const"];
    let open = open_json(why, up_or_away());
    lemma_calls("round"@, each(args));
    lemma_option(first, "round"@, each(args), "half"@, open, r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        round(v, half_of(q), 0),
    ) by {
        let deep = lemma_called(r.formal(), "round"@, each(args), x);
        reveal(form::function_form);
        reveal(form::round_form);
        let f = x->Call_0;
        let c = f->Round_half;
        lemma_half_open(why, c);
        let values = seq![v];
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert(f == rounding(c));
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(round(v, half_of(q), 0)) by {
            lemma_round_called(w.env, c, v, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, round(v, half_of(q), 0));
    }
}

/// A call of `log` with no base is read as that.
pub proof fn lemma_log_plain(first: Term, args: Seq<Term>, x: means::Term)
    requires
        first.formal() == call_json("log"@, each(args)),
        says_term(first.formal(), x),
    ensures
        x matches means::Term::Call(f, xs, false) && f == (means::Function::Log { base: None })
            && terms_say(each(args), xs),
{
    names!();
    letters!["base" "call" "args" "lists" "field" "const"];
    lemma_calls("log"@, each(args));
    let deep = lemma_called(first.formal(), "log"@, each(args), x);
    reveal(form::function_form);
    reveal(form::log_form);
}

/// Each `math:` function of one number is one.
pub proof fn lemma_math_function_one(name: Text)
    ensures
        of_one_number(math_one_function(name)),
{
}

/// What such a function gives is no list.
pub proof fn lemma_one_gives_no_list(f: means::Function, v: Value)
    requires
        of_one_number(f),
    ensures
        !(one_gives(f, v) is List),
{
}

/// A value as a double is one, or has none.
pub proof fn lemma_double_is_real(v: Value)
    ensures
        double(v) is Real || double(v) is Missing,
{
}

/// What a function of `round()` gives of a number: by the word `how` as a number says.
pub open spec fn how_gives(q: Asked, how: u8, c: Value) -> Value {
    if how == 0 {
        round(c, half_of(q), 0)
    } else if how == 1 {
        floor_of(c)
    } else {
        ceil_of(c)
    }
}

/// A term that only says what another says is worth what that is.
pub proof fn lemma_placed_worth(w: World, r: Term, of: Term, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(of.formal(), x),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, v),
{
}

/// What `round()` gives of a double is no list.
pub proof fn lemma_how_not_list(q: Asked, how: u8, c: Value)
    ensures
        !(how_gives(q, how, c) is List),
{
}

/// A value as a double is the cast of the number it is, whatever is cut off a whole one:
/// of what is left without the booleans.
#[verifier::spinoff_prover]
pub proof fn lemma_double_kind(v: Value)
    ensures
        as_kind(no_bool(v), Kind::Real, None) == double(v),
{
}

/// The guarded answer of a `math:` function of one number is what `math_given` says.
#[verifier::spinoff_prover]
pub proof fn lemma_math_one_worth(
    q: Asked,
    w: World,
    s: Scope,
    name: Text,
    args: Seq<(Text, Arg)>,
    at: Text,
    built: Term,
    v0: Value,
)
    requires
        is_math(name),
        name != "math:mod"@ && name != "math:pow"@ && name != "math:arctan2"@,
        field_of(q, args, "field"@) == Some(at),
        worth(
            w,
            built,
            s,
            if there(double(field(q, at))) && !there(
                one_gives(math_one_function(name), double(field(q, at))),
            ) {
                v0
            } else {
                one_gives(math_one_function(name), double(field(q, at)))
            },
        ),
    ensures
        worth(
            w,
            built,
            s,
            match math_given(q, name, args) {
                Some(v) => v,
                None => v0,
            },
        ),
{
    let v = field(q, at);
    let d = double(v);
    let f = math_one_function(name);
    lemma_math_of(name, v);
    lemma_math_function_one(name);
    lemma_one_gives_no_list(f, d);
    lemma_double_is_real(v);
    let y = one_gives(f, d);
    assert(named_value(q, args, "field"@) == Some(v));
    assert(math_given(q, name, args) == unless_past(seq![d], math_of(name, v)));
    assert(seq![d][0] == d);
    assert(there(d) == !(d is Missing));
    assert(there(y) == !(y is Missing));
    assert(math_of(name, v) == y);
    assert(unless_past(seq![d], y) == (if !(d is Missing) && y is Missing {
        None
    } else {
        Some(y)
    }));
}

/// A call with no field that it names has no answer.
pub proof fn lemma_math_none(q: Asked, name: Text, args: Seq<(Text, Arg)>)
    requires
        is_math(name),
        name != "math:mod"@ && name != "math:pow"@ && name != "math:arctan2"@,
        field_of(q, args, "field"@) is None,
    ensures
        math_given(q, name, args) is None,
{
}

/// The guarded answer of `round()` is what `round_given` says.
#[verifier::spinoff_prover]
pub proof fn lemma_round_one_worth(
    q: Asked,
    w: World,
    s: Scope,
    args: Seq<(Text, Arg)>,
    how: u8,
    at: Text,
    built: Term,
    v0: Value,
)
    requires
        how <= 2,
        field_of(q, args, "field"@) == Some(at),
        written_or(args, "how"@, "round"@) == Some(
            if how == 0 {
                "round"@
            } else if how == 1 {
                "floor"@
            } else {
                "ceil"@
            },
        ),
        worth(
            w,
            built,
            s,
            if there(double(field(q, at))) && !there(how_gives(q, how, double(field(q, at)))) {
                v0
            } else {
                how_gives(q, how, double(field(q, at)))
            },
        ),
    ensures
        worth(
            w,
            built,
            s,
            match round_given(q, args) {
                Some(v) => v,
                None => v0,
            },
        ),
{
    letters!["round" "floor" "ceil"];
    assert("round"@[0] == 'r' && "floor"@[0] == 'f' && "ceil"@[0] == 'c');
    let v = field(q, at);
    let d = double(v);
    lemma_how_not_list(q, how, d);
    lemma_double_is_real(v);
    let y = how_gives(q, how, d);
    assert(named_value(q, args, "field"@) == Some(v));
    assert(round_of(q, "round"@, v) == unless_past(seq![d], how_gives(q, 0, d)));
    assert(round_of(q, "floor"@, v) == unless_past(seq![d], how_gives(q, 1, d)));
    assert(round_of(q, "ceil"@, v) == unless_past(seq![d], how_gives(q, 2, d)));
    assert(seq![d][0] == d);
    assert(there(d) == !(d is Missing));
    assert(there(y) == !(y is Missing));
    assert(round_given(q, args) == unless_past(seq![d], y));
}

} // verus!
