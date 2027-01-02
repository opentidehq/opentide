//! Arithmetic, which gives `NaN` where a side is no number, `+` of texts, and the truth
//! of a value.
//!
//! What is proved: each gives what `meaning` says of the values it is given, in every
//! world a module is read in. A value that is read twice has a name in the module, so
//! `math` asks its two sides to have their value wherever the row is read
//! (`throughout`). Arithmetic reads `NaN` and nothing alike, so a side that it takes for
//! a number need only be that number (`numbered`).
use opentide_core::ByteSpan;
use opentide_s1ql::reading::Math;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    all_texts, call, function, reads_lists, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, first_case, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide, modulo, number, operand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_choose, lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{joined as texts_joined, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, all as all_said, any as any_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Text, Value, key, lemma_one_is_settled, listed, one, scaled, two_to,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};
use vstd::prelude::*;

use super::kind::{Kind, Side};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, open_name, other};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::{hidden, lemma_same_named, same_named};
#[cfg(verus_keep_ghost)]
use super::shared::Shared;
#[cfg(verus_keep_ghost)]
use super::shared::inner;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls,
    lemma_option, made_call,
};
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, cases_say, compares, each, lemma_absent, lemma_plain_options,
    lemma_test, lemma_there, lemma_usual, open_json, put_in, put_later, says, says_function,
    says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{any, both, literal, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, child, gives, lemma_constant_worth, lemma_each, lemma_get_gives, lemma_get_named,
    lemma_settled_gives, lemma_tests_tell, lemma_text_worth, lemma_type_gives, one_meets, second,
    tells, tests, there, true_when, type_said, value_in, worth,
};
use crate::words::{As, Elements, Truth};

/// The names of all functions.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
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

/// What arithmetic gives where there is no number. A module has no such number, and a
/// null is something else: `NaN` is there.
const NAN: &str = "NaN";

/// What dividing by zero gives.
const INFINITY: &str = "Infinity";

/// Whether arithmetic reads two values alike: `NaN` as nothing, since what is made of
/// either is `NaN`.
pub open spec fn same_number(a: Value, b: Value) -> bool {
    opentide_semantics::number::operand(opentide_semantics::value::one(a))
        == opentide_semantics::number::operand(opentide_semantics::value::one(b))
}

/// The first of some values that is there.
pub open spec fn first_there(of: Seq<Value>) -> Value
    decreases of.len(),
{
    if of.len() == 0 {
        Value::Missing
    } else if !(of[0] is Missing) {
        of[0]
    } else {
        first_there(of.skip(1))
    }
}

/// Whether a term has this value wherever this row is read, also where more values have
/// a name than here.
pub open spec fn throughout(w: World, of: Term, here: Scope, v: Value) -> bool {
    forall|s: Scope|
        s.row == here.row && same_named(here.elements, s.elements) ==> #[trigger] worth(w, of, s, v)
}

/// Whether a term has, wherever this row is read, some value that arithmetic reads as
/// this one.
pub open spec fn numbered(w: World, of: Term, here: Scope, v: Value) -> bool {
    exists|u: Value| #[trigger] throughout(w, of, here, u) && same_number(u, v)
}

/// Whether arithmetic of this kind reads the two alike: where it is a number what counts
/// is the number, and else the value itself.
spec fn alike_to(kind: Option<Kind>, a: Value, b: Value) -> bool {
    if meaning::plain(kind) == Some(Kind::Number) {
        same_number(a, b)
    } else {
        a == b
    }
}

/// The function that an operator is, `+` being the sum.
pub open spec fn function_of(q: Asked, op: Math) -> means::Function {
    match op {
        Math::Plus => means::Function::Add,
        Math::Minus => means::Function::Subtract,
        Math::Times => means::Function::Multiply,
        Math::Over => means::Function::Divide { result: means::Choice::Set(Quotient::Real) },
        Math::Rest => means::Function::Modulo {
            result: means::Choice::Set(
                if other(q, "remainder-sign"@) {
                    Whole::Floor
                } else {
                    Whole::Truncate
                },
            ),
        },
    }
}

/// What that function gives of two operands.
pub open spec fn applied(q: Asked, a: Value, op: Math, b: Value) -> Value {
    meaning::core(q.env, function_of(q, op), seq![a, b])
}

/// Whether a value is there and is none of 0, false, and where asked for an empty text
/// and `NaN`.
spec fn none_of_these(empty: bool, nan: bool, v: Value) -> bool {
    &&& there(one(v))
    &&& empty ==> key(v) != key(Value::Str(Seq::empty()))
    &&& key(v) != key(Value::Int(0))
    &&& key(v) != key(Value::Bool(false))
    &&& !(nan && key(v) == key(Value::Str("NaN"@)))
}

/// Whether a value is there and is none of these.
spec fn unmet(v: Value, values: Seq<Value>) -> bool {
    &&& there(one(v))
    &&& forall|i: int| 0 <= i < values.len() ==> key(v) != key(#[trigger] values[i])
}

/// Whether a value is one that stands for itself in a test.
spec fn scalar(v: Value) -> bool {
    !(v is Missing) && !(v is List)
}

/// Whether a term is a call of a core function by this name, as `Term::call` makes one.
spec fn by_name(r: Term, name: Seq<char>, args: Seq<Term>) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
            each(args),
            xs,
        ) && says_function(call_json(name, each(args)), f))
}

/// The function that a call without options is read as here.
spec fn named(name: Seq<char>) -> Option<means::Function> {
    if name == "type_of"@ {
        Some(means::Function::TypeOf)
    } else if name == "add"@ {
        Some(means::Function::Add)
    } else if name == "subtract"@ {
        Some(means::Function::Subtract)
    } else if name == "multiply"@ {
        Some(means::Function::Multiply)
    } else if name == "coalesce"@ {
        Some(means::Function::Coalesce { empty: means::Choice::Set(false) })
    } else {
        None
    }
}

// ---- What a lowering is told
/// What a term that a lowering gives has for one event, it has wherever that row is
/// read: it is `throughout`, and so `numbered`.
pub proof fn lemma_gives_throughout(
    lower: Lower<'_, '_>,
    q: Asked,
    w: World,
    here: Scope,
    r: Term,
    v: spec_fn(Asked) -> Value,
)
    requires
        lower.gives(r, v),
        lower.fits(q, w, here),
    ensures
        throughout(w, r, here, v(q)),
        numbered(w, r, here, v(q)),
{
    assert forall|s: Scope|
        s.row == here.row && same_named(here.elements, s.elements) implies #[trigger] worth(
        w,
        r,
        s,
        v(q),
    ) by {
        lemma_same_named(q.elements, here.elements, s.elements);
        assert(lower.fits(q, w, s));
    }
    assert(throughout(w, r, here, v(q)) && same_number(v(q), v(q)));
}

/// What a term is `numbered` with, in the terms of the kind that reads it.
proof fn lemma_witness(w: World, of: Term, here: Scope, kind: Option<Kind>, v: Value) -> (u: Value)
    requires
        numbered(w, of, here, v),
        meaning::plain(kind) != Some(Kind::Number) ==> throughout(w, of, here, v),
    ensures
        throughout(w, of, here, u),
        worth(w, of, here, u),
        alike_to(kind, u, v),
{
    let u = if meaning::plain(kind) == Some(Kind::Number) {
        choose|u: Value| #[trigger] throughout(w, of, here, u) && same_number(u, v)
    } else {
        v
    };
    assert(worth(w, of, here, u));
    u
}

// ---- Calls
/// A call without options of one of these functions is that function.
proof fn lemma_named(r: Term, name: Seq<char>, args: Seq<Term>)
    requires
        by_name(r, name, args),
        named(name) is Some,
    ensures
        made_call(r, named(name)->0, args),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == named(name)->0 && terms_say(
        each(args),
        xs,
    )) by {
        let f = x->Call_0;
        names!();
        letters!["empty" "call" "args"];
        lemma_calls(name, each(args));
        reveal(says_function);
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
}

/// What a call of `add` is read as.
pub(super) proof fn lemma_add_named(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("add"@, args), f),
    ensures
        f == means::Function::Add,
{
    names!();
    letters!["empty" "call" "args"];
    lemma_calls("add"@, args);
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::coalesce_form);
}

/// A call with an option is read as its name says.
proof fn lemma_with_option(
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
        key == "result"@ || key == "missing"@,
        says_term(r.formal(), x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(each(args), xs)
            && form::function_form(form::readers(deep), r.formal()) == Some(f),
        opentide_semantics::canonical::get(r.formal(), "call"@) == Some(formal::Json::Str(name)),
        opentide_semantics::canonical::get(r.formal(), key) == Some(v),
{
    letters!["result" "missing" "call" "args" "lists" "field" "const"];
    lemma_calls(name, each(args));
    lemma_option(first.formal(), name, each(args), key, v, r.formal());
    lemma_called(r.formal(), name, each(args), x)
}

/// Such a call is worth what its function gives.
proof fn lemma_call_worth(
    w: World,
    r: Term,
    f: means::Function,
    args: Seq<Term>,
    at: Scope,
    values: Seq<Value>,
    v: Value,
)
    requires
        made_call(r, f, args),
        args.len() == values.len(),
        forall|i: int| 0 <= i < args.len() ==> worth(w, #[trigger] args[i], at, values[i]),
        comes_out(w.env, f, values, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_arguments_give(w, args, x->Call_1, at, values);
        lemma_call_gives(w, f, x->Call_1, at, values, v);
    }
}

// ---- Arithmetic of two values
/// Whether a function is one of the arithmetic of two.
spec fn of_two(f: means::Function) -> bool {
    f is Add || f is Subtract || f is Multiply || f is Divide || f is Modulo
}

/// What it gives.
spec fn two_of(e: Env, f: means::Function, a: Value, b: Value) -> Value {
    match f {
        means::Function::Add => arithmetic(Operation::Add, a, b),
        means::Function::Subtract => arithmetic(Operation::Subtract, a, b),
        means::Function::Multiply => arithmetic(Operation::Multiply, a, b),
        means::Function::Divide { result } => divide(a, b, taken(e, result)),
        means::Function::Modulo { result } => modulo(a, b, taken(e, result)),
        _ => Value::Missing,
    }
}

/// It reads of each no more than the operand it is.
proof fn lemma_two_alike(e: Env, f: means::Function, a: Value, b: Value, c: Value, d: Value)
    requires
        of_two(f),
        same_number(a, c),
        same_number(b, d),
    ensures
        two_of(e, f, a, b) == two_of(e, f, c, d),
{
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    lemma_one_is_settled(c);
    lemma_one_is_settled(d);
    assert(operand(a) == operand(one(a)));
    assert(operand(b) == operand(one(b)));
    assert(operand(c) == operand(one(c)));
    assert(operand(d) == operand(one(d)));
}

proof fn lemma_add_of(
    e: Env,
    f: means::Function,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f == means::Function::Add,
        of.len() == 2,
    ensures
        function(e, f, of, inner) == Ok::<Value, Stop>(two_of(e, f, of[0], of[1])),
{
    reveal(function);
}

proof fn lemma_subtract_of(
    e: Env,
    f: means::Function,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f == means::Function::Subtract,
        of.len() == 2,
    ensures
        function(e, f, of, inner) == Ok::<Value, Stop>(two_of(e, f, of[0], of[1])),
{
    reveal(function);
}

proof fn lemma_multiply_of(
    e: Env,
    f: means::Function,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f == means::Function::Multiply,
        of.len() == 2,
    ensures
        function(e, f, of, inner) == Ok::<Value, Stop>(two_of(e, f, of[0], of[1])),
{
    reveal(function);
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
        function(e, f, of, inner) == Ok::<Value, Stop>(two_of(e, f, of[0], of[1])),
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
        function(e, f, of, inner) == Ok::<Value, Stop>(two_of(e, f, of[0], of[1])),
{
    reveal(function);
}

/// A call of it is its function of the two values, each a value of its own, or nothing
/// where one is not there or is a list.
proof fn lemma_two_asked(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of_two(f),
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
proof fn lemma_two_called(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of_two(f),
    ensures
        call(e, f, seq![a, b], false, inner) == Ok::<Value, Stop>(two_of(e, f, a, b)),
{
    let own = seq![one(a), one(b)];
    lemma_two_asked(e, f, a, b, inner);
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    lemma_two_alike(e, f, a, b, one(a), one(b));
    assert(own[0] == one(a) && own[1] == one(b));
    if some_missing(own) {
        assert(one(a) is Missing || one(b) is Missing);
        assert(operand(one(a)) is None || operand(one(b)) is None);
    } else if some_list(own, 0) {
        assert(one(a) is List || one(b) is List);
        assert(operand(one(a)) is None || operand(one(b)) is None);
    } else {
        if f is Add {
            lemma_add_of(e, f, own, inner);
        } else if f is Subtract {
            lemma_subtract_of(e, f, own, inner);
        } else if f is Multiply {
            lemma_multiply_of(e, f, own, inner);
        } else if f is Divide {
            lemma_divide_of(e, f, own, inner);
        } else {
            lemma_modulo_of(e, f, own, inner);
        }
    }
}

proof fn lemma_two(e: Env, f: means::Function, a: Value, b: Value)
    requires
        of_two(f),
    ensures
        comes_out(e, f, seq![a, b], two_of(e, f, a, b)),
        meaning::core(e, f, seq![a, b]) == two_of(e, f, a, b),
{
    let values = seq![a, b];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(two_of(e, f, a, b)) by {
        lemma_two_called(e, f, a, b, inner);
    }
}

/// The same of the meaning's.
proof fn lemma_applied_alike(q: Asked, a: Value, op: Math, b: Value, c: Value, d: Value)
    requires
        same_number(a, c),
        same_number(b, d),
    ensures
        applied(q, a, op, b) == applied(q, c, op, d),
{
    let f = function_of(q, op);
    lemma_two(q.env, f, a, b);
    lemma_two(q.env, f, c, d);
    lemma_two_alike(q.env, f, a, b, c, d);
}

/// The operand of what arithmetic reads alike is alike.
proof fn lemma_operand_alike(kind: Option<Kind>, a: Value, b: Value)
    requires
        alike_to(kind, a, b),
    ensures
        same_number(meaning::operand(kind, a), meaning::operand(kind, b)),
{
}

/// Values that are alike are numbers together, and zero together.
proof fn lemma_number_alike(a: Value, b: Value)
    requires
        same_number(a, b),
    ensures
        number(a) is Some <==> number(b) is Some,
        meaning::is_zero(a) == meaning::is_zero(b),
{
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    assert(number(a) == number(one(a)));
    assert(number(b) == number(one(b)));
}

/// What `math` says of two values it says of any that are alike.
proof fn lemma_math_alike(
    q: Asked,
    ka: Side,
    a: Value,
    op: Math,
    kb: Side,
    b: Value,
    c: Value,
    d: Value,
)
    requires
        alike_to(ka.kind, c, a),
        alike_to(kb.kind, d, b),
        op is Plus ==> ka.kind == Some(Kind::Number) && kb.kind == Some(Kind::Number),
    ensures
        meaning::math(q, ka, c, op, kb, d) == meaning::math(q, ka, a, op, kb, b),
{
    let (x, y) = (meaning::operand(ka.kind, a), meaning::operand(kb.kind, b));
    let (u, v) = (meaning::operand(ka.kind, c), meaning::operand(kb.kind, d));
    lemma_operand_alike(ka.kind, c, a);
    lemma_operand_alike(kb.kind, d, b);
    lemma_number_alike(u, x);
    lemma_number_alike(v, y);
    lemma_applied_alike(q, u, op, v, x, y);
}

/// Neither `NaN` nor `Infinity` is a number that a text writes.
proof fn lemma_no_number()
    ensures
        operand(Value::Str("NaN"@)) is None,
        operand(Value::Str("Infinity"@)) is None,
        operand(Value::Missing) is None,
{
    letters!["NaN" "Infinity"];
    reveal_with_fuel(opentide_semantics::text::leading, 2);
    assert(opentide_semantics::text::unsigned("NaN"@) == "NaN"@);
    assert(opentide_semantics::text::unsigned("Infinity"@) == "Infinity"@);
    assert(opentide_semantics::text::leading("NaN"@) == 0);
    assert(opentide_semantics::text::leading("Infinity"@) == 0);
    assert("NaN"@.skip(0) =~= "NaN"@);
    assert("Infinity"@.skip(0) =~= "Infinity"@);
}

/// `NaN` is alike what is missing, and `Infinity` too.
proof fn lemma_or_nan_alike(v: Value)
    ensures
        same_number(v, meaning::or_nan(v)),
        v is Missing ==> same_number(v, Value::Str("Infinity"@)),
{
    lemma_no_number();
}

// ---- What is there
/// The first of what is left where the missing are taken out is the first there.
proof fn lemma_first_there(of: Seq<Value>, p: spec_fn(Value) -> bool)
    requires
        forall|v: Value| #[trigger] p(v) == !(v is Missing),
    ensures
        of.filter(p).len() == 0 ==> first_there(of) == Value::Missing,
        of.filter(p).len() > 0 ==> of.filter(p)[0] == first_there(of),
    decreases of.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    if of.len() > 0 {
        let head = seq![of[0]];
        let rest = of.skip(1);
        lemma_first_there(rest, p);
        assert(of =~= head + rest);
        Seq::filter_distributes_over_add(head, rest, p);
        assert(head.drop_last() =~= Seq::empty());
        assert(head.filter(p) =~= if p(of[0]) {
            head
        } else {
            Seq::empty()
        });
    }
}

/// `coalesce` gives it.
proof fn lemma_coalesce(e: Env, values: Seq<Value>)
    ensures
        comes_out(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            values,
            first_there(values),
        ),
{
    let f = means::Function::Coalesce { empty: means::Choice::Set(false) };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(first_there(values)) by {
        reveal(call);
        assert forall|p: spec_fn(Value) -> bool|
            (forall|v: Value| #[trigger] p(v) == !(v is Missing)) implies {
            let left = #[trigger] values.filter(p);
            &&& left.len() == 0 ==> first_there(values) == Value::Missing
            &&& left.len() > 0 ==> left[0] == first_there(values)
        } by {
            lemma_first_there(values, p);
        }
    }
}

// ---- The texts of `+`
/// What `concat` gives of two values, a missing one being printed as this.
spec fn put_together(printed: Text, a: Value, b: Value) -> Value {
    let print = |v: Value|
        if one(v) is Missing && printed != "spread"@ {
            Value::Str(printed)
        } else {
            one(v)
        };
    match (as_text(print(a)), as_text(print(b))) {
        (Some(x), Some(y)) => Value::Str(texts_joined(seq![x, y], Seq::empty())),
        _ => Value::Missing,
    }
}

proof fn lemma_two_texts()
    ensures
        forall|of: Seq<Value>|
            of.len() == 2 ==> #[trigger] all_texts(of) == match (as_text(of[0]), as_text(of[1])) {
                (Some(a), Some(b)) => Some(seq![a, b]),
                _ => None,
            },
{
    assert forall|of: Seq<Value>| of.len() == 2 implies #[trigger] all_texts(of) == match (
        as_text(of[0]),
        as_text(of[1]),
    ) {
        (Some(a), Some(b)) => Some(seq![a, b]),
        _ => None,
    } by {
        reveal_with_fuel(all_texts, 3);
        assert(of.drop_last().drop_last() =~= Seq::empty());
        assert(of.drop_last().last() == of[0]);
        if let (Some(a), Some(b)) = (as_text(of[0]), as_text(of[1])) {
            assert(Seq::<Text>::empty().push(a).push(b) =~= seq![a, b]);
        }
    }
}

proof fn lemma_concat_of(
    e: Env,
    f: means::Function,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Concat,
        of.len() == 2,
    ensures
        function(e, f, of, inner) == Ok::<Value, Stop>(
            match (as_text(of[0]), as_text(of[1])) {
                (Some(x), Some(y)) => Value::Str(texts_joined(seq![x, y], Seq::empty())),
                _ => Value::Missing,
            },
        ),
{
    lemma_two_texts();
    reveal(function);
}

proof fn lemma_concat_called(
    e: Env,
    missing: means::Choice<Text>,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, means::Function::Concat { missing }, seq![a, b], false, inner) == Ok::<Value, Stop>(
            put_together(taken(e, missing), a, b),
        ),
{
    let f = means::Function::Concat { missing };
    let values = seq![a, b];
    let printed = taken(e, missing);
    let print = |v: Value|
        if v is Missing && printed != "spread"@ {
            Value::Str(printed)
        } else {
            v
        };
    let own = seq![print(one(a)), print(one(b))];
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    assert(!reads_lists(f));
    assert(as_text(print(one(a))) is Some ==> !(print(one(a)) is Missing) && !(print(
        one(a),
    ) is List));
    assert(as_text(print(one(b))) is Some ==> !(print(one(b)) is Missing) && !(print(
        one(b),
    ) is List));
    assert(own[0] == print(one(a)) && own[1] == print(one(b)));
    if !some_missing(own) && !some_list(own, 0) {
        lemma_concat_of(e, f, own, inner);
    } else {
        assert(own[0] is Missing || own[1] is Missing || own[0] is List || own[1] is List);
    }
    reveal(call);
    let once = values.map_values(|v: Value| one(v));
    assert(once =~= seq![one(a), one(b)]);
    if printed != "spread"@ {
        let filled = once.map_values(
            |v: Value|
                if v is Missing {
                    Value::Str(printed)
                } else {
                    v
                },
        );
        assert(filled =~= own);
    } else {
        assert(once =~= own);
    }
}

proof fn lemma_concat_two(e: Env, missing: means::Choice<Text>, a: Value, b: Value)
    ensures
        comes_out(
            e,
            means::Function::Concat { missing },
            seq![a, b],
            put_together(taken(e, missing), a, b),
        ),
{
    let f = means::Function::Concat { missing };
    let values = seq![a, b];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(
            put_together(taken(e, missing), a, b),
        ) by {
        lemma_concat_called(e, missing, a, b, inner);
    }
}

/// An option that is one of two texts is read as that.
proof fn lemma_open_text(why: Unknown, a: Text, b: Text, c: means::Choice<Text>)
    requires
        form::text_option(
            open_json(why, formal::Json::List(seq![formal::Json::Str(a), formal::Json::Str(b)])),
        ) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                b
            } else {
                a
            },
{
    letters!["open" "id" "reason"];
    let of = formal::Json::List(seq![formal::Json::Str(a), formal::Json::Str(b)]);
    let j = open_json(why, of);
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    let read = form::all_of(of, |v: formal::Json| form::a_text(v));
    assert(read matches Some(s) && s =~= seq![a, b]);
}

/// The same of the two whole divisions.
proof fn lemma_open_whole(why: Unknown, c: means::Choice<Whole>)
    requires
        form::option::<Whole>(
            open_json(
                why,
                formal::Json::List(
                    seq![formal::Json::Str("truncate"@), formal::Json::Str("floor"@)],
                ),
            ),
        ) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                Whole::Floor
            } else {
                Whole::Truncate
            },
{
    letters!["open" "id" "reason" "truncate" "floor" "any"];
    let a = formal::Json::Str("truncate"@);
    let b = formal::Json::Str("floor"@);
    let j = open_json(why, formal::Json::List(seq![a, b]));
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert("truncate"@.len() != "floor"@.len());
    lemma_word(Whole::Truncate, a);
    lemma_word(Whole::Floor, b);
    let read = form::all_of(
        formal::Json::List(seq![a, b]),
        |v: formal::Json| form::word_of::<Whole>(v),
    );
    assert(read matches Some(s) && s =~= seq![Whole::Truncate, Whole::Floor]);
}

// ---- The truth of a value
/// A value has the key of the value that it is, as a list of one; one whose key is a
/// text is that text.
proof fn lemma_key_one(v: Value)
    ensures
        key(one(v)) == key(v),
        key(v) is Str ==> one(v) == Value::Str(key(v)->Str_0),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_key_one(items[0]);
        }
    }
}

/// A test of the whole value for none of some values that stand for themselves.
proof fn lemma_unmet_tells(w: World, p: means::Test, at: Scope, v: Value, values: Seq<Value>)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert is None,
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.elements == means::Choice::Set(Elements::Whole),
        p.negated == means::Choice::Set(true),
        p.missing == means::Choice::Set(Said::False),
        values.len() > 0,
        forall|i: int| 0 <= i < values.len() ==> scalar(#[trigger] values[i]),
        gives(w, p.test, at, v),
        p.values.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> gives(w, #[trigger] p.values[i], at, values[i]),
    ensures
        tells(w, means::Predicate::Test(p), at, unmet(v, values)),
{
    lemma_test_says(w, p, at, v, values);
    lemma_unmet_holds(w, p, v, values);
}

/// The same of the test's value.
proof fn lemma_unmet_holds(w: World, p: means::Test, v: Value, values: Seq<Value>)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert is None,
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.elements == means::Choice::Set(Elements::Whole),
        p.negated == means::Choice::Set(true),
        p.missing == means::Choice::Set(Said::False),
        values.len() > 0,
        forall|i: int| 0 <= i < values.len() ==> scalar(#[trigger] values[i]),
    ensures
        (test(w.env, w.module.tokenizers, p, v, values) is True) == unmet(v, values),
{
    reveal(test);
    let (e, own) = (w.env, w.module.tokenizers);
    let t = one(v);
    lemma_one_is_settled(v);
    lemma_key_one(v);
    let against = compared_with(values, Elements::Whole);
    assert(against == values);
    assert(!(t is Missing && exists|i: int|
        0 <= i < against.len() && (#[trigger] against[i]) is Missing)) by {
        assert forall|i: int| 0 <= i < against.len() implies !((
        #[trigger] against[i]) is Missing) by {
            assert(scalar(values[i]));
        }
    }
    let said = values.map_values(|x: Value| compare(e, own, p, t, x));
    let out = any_of(said);
    let gone = t is Missing || t == Value::List(Seq::empty());
    assert forall|i: int| 0 <= i < values.len() implies #[trigger] said[i] == if gone {
        Said::Unknown
    } else if key(v) == key(values[i]) {
        Said::True
    } else {
        Said::False
    } by {
        reveal(compare);
        assert(scalar(values[i]));
        assert(one(values[i]) == values[i]);
    }
    if gone {
        assert(said[0] == Said::Unknown);
        assert(said.contains(said[0]));
        assert(!said.contains(Said::True));
    } else {
        assert(!said.contains(Said::Unknown));
        if exists|i: int| 0 <= i < values.len() && key(v) == key(#[trigger] values[i]) {
            let i = choose|i: int| 0 <= i < values.len() && key(v) == key(#[trigger] values[i]);
            assert(said[i] == Said::True);
            assert(said.contains(said[i]));
        }
        if said.contains(Said::True) {
            let i = choose|i: int| 0 <= i < said.len() && said[i] == Said::True;
            assert(key(v) == key(values[i]));
        }
    }
}

/// A text is equal to a text that it is, letter case and all.
proof fn lemma_same_text(w: World, p: means::Test, a: Value, b: Value)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert is None,
        a is Missing || a is Str,
        b is Str,
    ensures
        (compare(w.env, w.module.tokenizers, p, a, b) is True) == (a == b),
{
    reveal(compare);
}

/// What meets one of some texts is one of them.
proof fn lemma_texts_meet(w: World, op: means::Op, v: Value, values: Seq<Value>)
    requires
        op is Eq,
        v is Missing || v is Str,
        forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Str,
    ensures
        one_meets(w.env, w.module.tokenizers, op, opentide_semantics::words::Case::Exact, v, values)
            == among(v, values),
{
    let same = crate::told::plain(op, opentide_semantics::words::Case::Exact);
    assert(one(v) == v && listed(v) =~= seq![v]);
    assert(listed(one(v))[0] == v);
    assert forall|j: int| 0 <= j < values.len() implies (#[trigger] compare(
        w.env,
        w.module.tokenizers,
        same,
        v,
        values[j],
    ) is True) == (!(v is Missing) && v == values[j]) by {
        lemma_same_text(w, same, v, values[j]);
    }
    if one_meets(
        w.env,
        w.module.tokenizers,
        op,
        opentide_semantics::words::Case::Exact,
        v,
        values,
    ) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] compare(
                w.env,
                w.module.tokenizers,
                same,
                listed(one(v))[i],
                values[j],
            ) is True;
        assert(listed(one(v))[i] == v);
        assert(v == values[j]);
    }
    if among(v, values) {
        let j = choose|j: int| 0 <= j < values.len() && v == #[trigger] values[j];
        assert(compare(w.env, w.module.tokenizers, same, listed(one(v))[0], values[j]) is True);
    }
}

/// A test of whether a text is one of some texts.
proof fn lemma_is_one_of(
    w: World,
    test: Predicate,
    of: Term,
    given: Seq<Term>,
    at: Scope,
    v: Value,
    values: Seq<Value>,
)
    requires
        compares(test.formal(), of.formal(), Op::Eq(None), each(given), Truth::False.formal()),
        v is Missing || v is Str,
        worth(w, of, at, v),
        given.len() == values.len(),
        forall|i: int|
            0 <= i < given.len() ==> worth(w, #[trigger] given[i], at, values[i])
                && values[i] is Str,
    ensures
        true_when(w, test, at, among(v, values)),
{
    let holds = among(v, values);
    assert forall|i: int| 0 <= i < values.len() implies (#[trigger] values[i]) is Str by {
        assert(worth(w, given[i], at, values[i]));
    }
    assert(all_worth(w, given, at, values));
    assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        lemma_usual_tells(w, test, of, given, at, v, values, p);
        lemma_texts_meet(w, p->Test_0.op, v, values);
    }
}

// ---- What a value is as a number
/// Whether a value is one of some, and there at all.
spec fn among(v: Value, values: Seq<Value>) -> bool {
    !(v is Missing) && exists|i: int| 0 <= i < values.len() && v == #[trigger] values[i]
}

/// The types of the numbers are those of an `int` and a `real`.
proof fn lemma_typed_number(v: Value)
    ensures
        among(type_said(v), seq![Value::Str("int"@), Value::Str("real"@)]) == (v is Int
            || v is Real),
{
    letters!["missing" "bool" "int" "real" "string" "time" "duration" "ip" "list" "map"];
    assert("int"@[0] == 'i' && "map"@[0] == 'm' && "int"@.len() == 3 && "real"@.len() == 4);
    assert("bool"@[0] != "real"@[0] && "time"@[0] != "real"@[0] && "list"@[0] != "real"@[0]);
    assert("ip"@.len() == 2);
    let values = seq![Value::Str("int"@), Value::Str("real"@)];
    assert(values[0] == Value::Str("int"@) && values[1] == Value::Str("real"@));
}

/// And the type of a text is that of a text.
proof fn lemma_typed_text(v: Value)
    ensures
        among(type_said(v), seq![Value::Str("string"@)]) == (v is Str),
{
    letters!["missing" "bool" "int" "real" "string" "time" "duration" "ip" "list" "map"];
    assert("string"@[0] == 's' && "string"@.len() == 6 && "int"@.len() == 3 && "real"@.len() == 4);
    assert("missing"@.len() == 7 && "bool"@.len() == 4 && "time"@.len() == 4);
    assert("duration"@.len() == 8 && "ip"@.len() == 2 && "list"@.len() == 4 && "map"@.len() == 3);
    let values = seq![Value::Str("string"@)];
    assert(values[0] == Value::Str("string"@));
}

/// The call `type_of` says the type of its argument.
proof fn lemma_type_of(w: World, r: Term, args: Seq<Term>, at: Scope, v: Value)
    requires
        by_name(r, "type_of"@, args),
        args.len() == 1,
        worth(w, args[0], at, v),
    ensures
        worth(w, r, at, type_said(v)),
{
    letters!["type_of" "add" "subtract" "multiply" "coalesce"];
    lemma_named(r, "type_of"@, args);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        type_said(v),
    ) by {
        let values = seq![v];
        assert(values[0] == v);
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert(x->Call_1[0] == x->Call_1[0]);
        lemma_type_gives(w, x->Call_1, at, v);
    }
}

proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    reveal_with_fuel(two_to, 2);
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// 0 is the double nearest to 0.
proof fn lemma_nought_real(d: int)
    requires
        d > 0,
    ensures
        opentide_semantics::number::real_value(0, d) == Value::Real(0),
        scaled(0) == 0,
{
    reveal_with_fuel(two_to, 2);
    lemma_two_to_positive(52);
    lemma_two_to_positive(53);
    lemma_two_to_positive(63);
    lemma_two_to_positive(1074);
    let units = 0nat * two_to(1074);
    assert(units == 0) by (nonlinear_arith)
        requires
            units == 0nat * two_to(1074),
    ;
    assert(two_to(53) * (d as nat) > 0) by (nonlinear_arith)
        requires
            two_to(53) > 0,
            d > 0,
    ;
    assert(opentide_semantics::number::doublings(0, d as nat) == 0);
    assert(two_to(0) == 1);
    assert((d * two_to(0)) == d) by (nonlinear_arith)
        requires
            two_to(0) == 1,
    ;
    vstd::arithmetic::div_mod::lemma_div_of0(d);
    assert(opentide_semantics::number::rounded(0, d, opentide_semantics::words::Half::Even) == 0)
        by (nonlinear_arith)
        requires
            d > 0,
            0int / d == 0,
    ;
    assert(0 * two_to(52) == 0);
    assert(opentide_semantics::number::nearest_size(0, d as nat) == 0);
    assert(2047 * two_to(52) > 0);
    vstd::arithmetic::div_mod::lemma_basic_div(0, two_to(63) as int);
    vstd::arithmetic::div_mod::lemma_basic_div(0, two_to(52) as int);
    vstd::arithmetic::div_mod::lemma_small_mod(0, two_to(52));
}

/// 0 times a value has the key of 0 just where the value is a number.
#[verifier::spinoff_prover]
proof fn lemma_times_zero(v: Value)
    ensures
        !(arithmetic(Operation::Multiply, v, Value::Int(0)) is List),
        (key(arithmetic(Operation::Multiply, v, Value::Int(0))) == key(Value::Int(0))) == (number(
            v,
        ) is Some),
{
    let zero = Value::Int(0);
    let product = arithmetic(Operation::Multiply, v, zero);
    assert(one(zero) == zero);
    assert(operand(zero) == Some(zero));
    lemma_one_is_settled(v);
    lemma_two_to_positive(1074);
    let t = two_to(1074) as int;
    assert(0 * t == 0);
    assert(key(zero) == Key::Number(0));
    if let Value::Str(s) = one(v) {
        assert(number(v) == opentide_semantics::text::read_number(s));
    }
    match operand(v) {
        Some(a) => {
            let (n, d) = opentide_semantics::number::fraction(a);
            assert(n * 0 == 0 && d * 1 == d);
            match a {
                Value::Int(x) => {
                    assert(x * 0 == 0);
                    assert(product == zero);
                },
                Value::Real(bits) => {
                    assert(d == t);
                    lemma_nought_real(d);
                    assert(product == Value::Real(0));
                    assert(key(product) == Key::Number(0));
                    assert(number(v) is Some);
                },
                Value::Duration(x) => {
                    assert(opentide_semantics::number::rounded(
                        x * 0,
                        1,
                        opentide_semantics::words::Half::Even,
                    ) == 0) by {
                        assert(x * 0 == 0);
                    }
                    assert(product == Value::Duration(0));
                    assert(key(product) == Key::Duration(0));
                    assert(number(v) is None);
                },
                Value::Time(_) => {
                    assert(product is Missing);
                    assert(number(v) is None);
                },
                _ => {
                    assert(false);
                },
            }
        },
        None => {
            assert(product is Missing);
            assert(number(v) is None);
        },
    }
}

/// The usual test of a value that is no list holds where one of those it is given
/// meets it.
proof fn lemma_usual_tells(
    w: World,
    test: Predicate,
    of: Term,
    given: Seq<Term>,
    at: Scope,
    v: Value,
    values: Seq<Value>,
    p: means::Predicate,
)
    requires
        compares(test.formal(), of.formal(), Op::Eq(None), each(given), Truth::False.formal()),
        says(test.formal(), p),
        worth(w, of, at, v),
        all_worth(w, given, at, values),
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        p matches means::Predicate::Test(t) && t.op is Eq && tells(
            w,
            p,
            at,
            one_meets(
                w.env,
                w.module.tokenizers,
                t.op,
                opentide_semantics::words::Case::Exact,
                v,
                values,
            ),
        ),
{
    lemma_usual(test.formal(), of.formal(), Op::Eq(None), each(given), Truth::False.formal(), p);
    Truth::False.lemma_reads();
    let all = each(given)->List_0;
    let t = p->Test_0;
    assert forall|i: int| 0 <= i < given.len() implies says_term(
        (#[trigger] given[i]).formal(),
        t.values[i],
    ) by {
        assert(all[i] == given[i].formal());
    }
    assert(tests(p, of, Op::Eq(None), given));
    assert(t.case == means::Choice::Set(opentide_semantics::words::Case::Exact));
    assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, values[i])
        && !(values[i] is List) by {}
    lemma_tests_tell(w, p, of, Op::Eq(None), given, at, v, values);
}

/// A test of whether a value is 0.
proof fn lemma_zero_tells(
    w: World,
    test: Predicate,
    of: Term,
    given: Seq<Term>,
    at: Scope,
    v: Value,
    p: means::Predicate,
)
    requires
        compares(test.formal(), of.formal(), Op::Eq(None), each(given), Truth::False.formal()),
        says(test.formal(), p),
        worth(w, of, at, v),
        given.len() == 1,
        worth(w, given[0], at, Value::Int(0)),
        !(v is List),
    ensures
        tells(w, p, at, key(v) == key(Value::Int(0))),
{
    let values = seq![Value::Int(0)];
    assert(values[0] == Value::Int(0));
    assert(all_worth(w, given, at, values));
    lemma_usual_tells(w, test, of, given, at, v, values, p);
    let op = p->Test_0.op;
    let same = crate::told::plain(op, opentide_semantics::words::Case::Exact);
    assert(one(v) == v && listed(v) =~= seq![v]);
    assert(listed(one(v))[0] == v);
    let is = key(v) == key(Value::Int(0));
    assert((compare(w.env, w.module.tokenizers, same, v, Value::Int(0)) is True) == is) by {
        reveal(compare);
        assert(one(Value::Int(0)) == Value::Int(0));
    }
    let met = one_meets(
        w.env,
        w.module.tokenizers,
        op,
        opentide_semantics::words::Case::Exact,
        v,
        values,
    );
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] compare(
                w.env,
                w.module.tokenizers,
                same,
                listed(one(v))[i],
                values[j],
            ) is True;
        assert(listed(one(v))[i] == v && values[j] == Value::Int(0));
    }
    if is {
        assert(compare(w.env, w.module.tokenizers, same, listed(one(v))[0], values[0]) is True);
    }
    assert(met == is);
}

/// Whether one element is equal to 0 once both are converted to a number.
spec fn hits_nought(v: Value) -> bool {
    opentide_semantics::test::as_number(v) matches Some(n) && key(n) == key(Value::Int(0))
}

/// What that test gives: a boolean is converted too, and one element of a list is enough.
spec fn as_nought(v: Value) -> bool {
    exists|i: int| 0 <= i < listed(one(v)).len() && hits_nought(#[trigger] listed(one(v))[i])
}

/// Of a number it is whether it is 0.
proof fn lemma_is_zero(v: Value)
    requires
        number(v) is Some,
    ensures
        as_nought(v) == meaning::is_zero(v),
{
    lemma_one_is_settled(v);
    let x = one(v);
    assert(listed(x) =~= seq![x]);
    assert(listed(x)[0] == x);
    assert(number(x) == number(v));
    assert(opentide_semantics::test::as_number(x) == number(v));
}

/// A test says what its value is, of the values of its terms.
proof fn lemma_test_says(w: World, p: means::Test, at: Scope, v: Value, values: Seq<Value>)
    requires
        gives(w, p.test, at, v),
        p.values.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> gives(w, #[trigger] p.values[i], at, values[i]),
    ensures
        tells(
            w,
            means::Predicate::Test(p),
            at,
            test(w.env, w.module.tokenizers, p, v, values) is True,
        ),
{
    reveal(tells);
    reveal(gives);
    let holds = test(w.env, w.module.tokenizers, p, v, values) is True;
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
        if let Ok(of) = each_fate(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, p.values[i], at, values[i]));
            }
            assert(of =~= values);
        }
    }
}

/// The test of a value against 0 as numbers.
proof fn lemma_converted_tells(
    w: World,
    first: Predicate,
    converted: Predicate,
    of: Term,
    given: Seq<Term>,
    at: Scope,
    v: Value,
    p: means::Predicate,
)
    requires
        compares(first.formal(), of.formal(), Op::Eq(None), each(given), Truth::False.formal()),
        put_in(first.formal(), "as"@, As::Number.formal(), converted.formal()),
        says(converted.formal(), p),
        worth(w, of, at, v),
        given.len() == 1,
        worth(w, given[0], at, Value::Int(0)),
    ensures
        tells(w, p, at, as_nought(v)),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written"];
    let values_as = each(given);
    let missing = Truth::False.formal();
    lemma_plain_options(first.formal(), of.formal(), Op::Eq(None), values_as, missing);
    assert forall|k: Seq<char>| !put_later(k) implies #[trigger] opentide_semantics::canonical::get(
        converted.formal(),
        k,
    ) == opentide_semantics::canonical::get(first.formal(), k) by {
        assert(k != "as"@);
    }
    assert("as"@.len() == 2 && "match"@.len() == 5 && "elements"@.len() == 8 && "negated"@.len()
        == 7 && "both_missing"@.len() == 12);
    lemma_test(
        first.formal(),
        converted.formal(),
        of.formal(),
        Op::Eq(None),
        values_as,
        missing,
        p,
    );
    Truth::False.lemma_reads();
    As::Number.lemma_reads();
    let t = p->Test_0;
    assert(t.convert == Some(means::Choice::Set(As::Number)));
    let all = values_as->List_0;
    assert(all[0] == given[0].formal());
    let values = seq![Value::Int(0)];
    assert(values[0] == Value::Int(0));
    assert(gives(w, t.values[0], at, Value::Int(0)));
    assert(gives(w, t.test, at, v));
    lemma_test_says(w, t, at, v, values);
    lemma_nought_holds(w, t, v);
}

/// An element is equal to 0 where it converts to that number.
proof fn lemma_hits(w: World, p: means::Test, x: Value)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert == Some(means::Choice::Set(As::Number)),
    ensures
        (compare(w.env, w.module.tokenizers, p, x, Value::Int(0)) is True) == hits_nought(x),
{
    let zero = Value::Int(0);
    let a = one(x);
    lemma_one_is_settled(x);
    assert(one(zero) == zero);
    assert(opentide_semantics::test::as_number(a) == opentide_semantics::test::as_number(x));
    assert(opentide_semantics::test::as_number(zero) == Some(zero));
    assert(opentide_semantics::test::folded(opentide_semantics::words::Case::Exact, zero) == zero);
    if let Some(n) = opentide_semantics::test::as_number(x) {
        lemma_key_one(n);
        assert(key(opentide_semantics::test::folded(opentide_semantics::words::Case::Exact, n))
            == key(n));
    }
    reveal(compare);
}

proof fn lemma_any_one(of: Seq<Said>)
    requires
        of.len() == 1,
    ensures
        (any_of(of) is True) == (of[0] is True),
{
    if of.contains(Said::True) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == Said::True;
        assert(of[i] == of[0]);
    }
    if of[0] == Said::True {
        assert(of.contains(of[0]));
    }
}

/// What one value of the row gives against 0.
spec fn met_nought(w: World, p: means::Test, x: Value) -> Said {
    any_of(
        compared_with(seq![Value::Int(0)], Elements::Any).map_values(
            |v: Value| compare(w.env, w.module.tokenizers, p, x, v),
        ),
    )
}

proof fn lemma_met_nought(w: World, p: means::Test, x: Value)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert == Some(means::Choice::Set(As::Number)),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.elements == means::Choice::Set(Elements::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Said::False),
    ensures
        compared_with(seq![Value::Int(0)], Elements::Any) =~= seq![Value::Int(0)],
        (met_nought(w, p, x) is True) == hits_nought(x),
{
    let zero = Value::Int(0);
    let values = seq![zero];
    lemma_compared_alone(zero);
    let against = compared_with(values, Elements::Any);
    let said = against.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, x, v));
    assert(said =~= seq![compare(w.env, w.module.tokenizers, p, x, zero)]);
    lemma_hits(w, p, x);
    lemma_any_one(said);
}

/// What the test does with each value is that.
proof fn lemma_nought_matching(w: World, p: means::Test)
    requires
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
    ensures
        (|x: Value|
            {
                let each = compared_with(seq![Value::Int(0)], Elements::Any).map_values(
                    |v: Value| compare(w.env, w.module.tokenizers, p, x, v),
                );
                if taken(w.env, p.matches) is Any {
                    any_of(each)
                } else {
                    all_said(each)
                }
            }) =~= |x: Value| met_nought(w, p, x),
{
    hide(compare);
    hide(any_of);
}

/// The test of a list is that of its elements.
proof fn lemma_nought_list(w: World, p: means::Test, v: Value, items: Seq<Value>)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert == Some(means::Choice::Set(As::Number)),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.elements == means::Choice::Set(Elements::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Said::False),
        one(v) == Value::List(items),
        items.len() > 0,
    ensures
        (test(w.env, w.module.tokenizers, p, v, seq![Value::Int(0)]) is True) == exists|i: int|
            0 <= i < items.len() && hits_nought(#[trigger] items[i]),
{
    hide(compare);
    let values = seq![Value::Int(0)];
    let said = items.map_values(|x: Value| met_nought(w, p, x));
    assert(test(w.env, w.module.tokenizers, p, v, values) == if any_of(said) is Unknown {
        Said::False
    } else {
        any_of(said)
    }) by {
        lemma_nought_matching(w, p);
        reveal(test);
    }
    assert forall|i: int| 0 <= i < items.len() implies (#[trigger] said[i] == Said::True)
        == hits_nought(items[i]) by {
        lemma_met_nought(w, p, items[i]);
    }
    if said.contains(Said::True) {
        let i = choose|i: int| 0 <= i < said.len() && said[i] == Said::True;
        assert(hits_nought(items[i]));
    }
    if exists|i: int| 0 <= i < items.len() && hits_nought(#[trigger] items[i]) {
        let i = choose|i: int| 0 <= i < items.len() && hits_nought(#[trigger] items[i]);
        assert(said[i] == Said::True);
        assert(said.contains(said[i]));
    }
}

/// The test of a value that is no list.
proof fn lemma_nought_single(w: World, p: means::Test, v: Value)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert == Some(means::Choice::Set(As::Number)),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.elements == means::Choice::Set(Elements::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Said::False),
        !(one(v) is List),
    ensures
        (test(w.env, w.module.tokenizers, p, v, seq![Value::Int(0)]) is True) == hits_nought(
            one(v),
        ),
{
    hide(compare);
    let values = seq![Value::Int(0)];
    let t = one(v);
    let out = met_nought(w, p, t);
    lemma_met_nought(w, p, t);
    assert(test(w.env, w.module.tokenizers, p, v, values) == if out is Unknown {
        Said::False
    } else {
        out
    }) by {
        lemma_nought_matching(w, p);
        reveal(test);
    }
}

/// What that test gives.
proof fn lemma_nought_holds(w: World, p: means::Test, v: Value)
    requires
        p.op is Eq,
        p.case == means::Choice::Set(opentide_semantics::words::Case::Exact),
        p.convert == Some(means::Choice::Set(As::Number)),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.elements == means::Choice::Set(Elements::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Said::False),
    ensures
        (test(w.env, w.module.tokenizers, p, v, seq![Value::Int(0)]) is True) == as_nought(v),
{
    hide(compare);
    let t = one(v);
    lemma_one_is_settled(v);
    match t {
        Value::List(items) => {
            assert(listed(t) =~= items);
            if items.len() > 0 {
                lemma_nought_list(w, p, v, items);
            } else {
                lemma_met_nought(w, p, Value::Missing);
                assert(!(test(w.env, w.module.tokenizers, p, v, seq![Value::Int(0)]) is True)) by {
                    lemma_nought_matching(w, p);
                    assert(Seq::<Value>::empty().map_values(|x: Value| met_nought(w, p, x))
                        =~= Seq::<Said>::empty());
                    reveal(test);
                }
            }
        },
        _ => {
            assert(listed(t) =~= seq![t]);
            assert(listed(t)[0] == t);
            lemma_nought_single(w, p, v);
        },
    }
}

// ---- What is none of some values
/// The values that are not true, as they are listed, are what a value is none of.
proof fn lemma_none_of(empty: bool, nan: bool, v: Value, values: Seq<Value>)
    requires
        values =~= (if empty {
            seq![Value::Str(Seq::empty())]
        } else {
            Seq::empty()
        }) + seq![Value::Int(0), Value::Bool(false)] + (if nan {
            seq![Value::Str("NaN"@)]
        } else {
            Seq::empty()
        }),
    ensures
        unmet(v, values) == none_of_these(empty, nan, v),
{
    let k: int = if empty {
        1
    } else {
        0
    };
    assert(empty ==> values[0] == Value::Str(Seq::empty()));
    assert(values[k] == Value::Int(0));
    assert(values[k + 1] == Value::Bool(false));
    assert(nan ==> values[k + 2] == Value::Str("NaN"@));
    if none_of_these(empty, nan, v) {
        assert forall|i: int| 0 <= i < values.len() implies key(v) != key(
            #[trigger] values[i],
        ) by {}
    }
}

/// An empty text is all that `bool` may add.
proof fn lemma_empty_truth(nan: bool, v: Value)
    ensures
        none_of_these(true, nan, v) == meaning::truthy(nan, v),
        none_of_these(false, nan, v) == (meaning::truthy(nan, v) || key(v) == key(
            Value::Str(Seq::empty()),
        )),
{
    reveal_strlit("NaN");
    lemma_key_one(v);
    lemma_one_is_settled(v);
    let empty = Value::Str(Seq::empty());
    assert(key(empty) == opentide_semantics::value::Key::Str(Seq::empty()));
    assert("NaN"@.len() == 3);
}

// ---- Choices
/// A choice of one case, else nothing.
proof fn lemma_choose_one(
    w: World,
    when: Predicate,
    value: Term,
    made: Term,
    at: Scope,
    so: bool,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(when, value)],
                ps,
            ) && other is None),
        true_when(w, when, at, so),
        worth(w, value, at, v),
    ensures
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> gives(
                w,
                x,
                at,
                if so {
                    v
                } else {
                    Value::Missing
                },
            ),
{
    reveal(tells);
    reveal(gives);
    let u = if so {
        v
    } else {
        Value::Missing
    };
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        let ps = x->Choose_0;
        let other = x->Choose_1;
        let cases = seq![(when, value)];
        assert(cases[0] == (when, value));
        assert(tells(w, ps[0].0, at, so));
        assert(gives(w, ps[0].1, at, v));
        assert forall|here: Scope| #[trigger] alike(here, at) implies (
        opentide_semantics::meaning::term(w, x, here) matches Ok(y) && y == u) by {
            lemma_choose(w, ps, other, here);
            assert(alike(here.part(0), at));
            reveal_with_fuel(first_case, 2);
        }
    }
}

/// A choice of one case, else another value.
proof fn lemma_choose_else_one(
    w: World,
    when: Predicate,
    value: Term,
    otherwise: Term,
    made: Term,
    at: Scope,
    so: bool,
    u: Value,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(when, value)],
                ps,
            ) && (other matches Some(y) && says_term(otherwise.formal(), *y))),
        true_when(w, when, at, so),
        worth(w, value, at, u),
        worth(w, otherwise, at, v),
    ensures
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> gives(
                w,
                x,
                at,
                if so {
                    u
                } else {
                    v
                },
            ),
{
    reveal(tells);
    reveal(gives);
    let answer = if so {
        u
    } else {
        v
    };
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        answer,
    ) by {
        let ps = x->Choose_0;
        let other = x->Choose_1;
        let cases = seq![(when, value)];
        assert(cases[0] == (when, value));
        assert(tells(w, ps[0].0, at, so));
        assert(gives(w, ps[0].1, at, u));
        assert(gives(w, *other->0, at, v));
        assert forall|here: Scope| #[trigger] alike(here, at) implies (
        opentide_semantics::meaning::term(w, x, here) matches Ok(y) && y == answer) by {
            lemma_choose(w, ps, other, here);
            assert(alike(here.part(0), at));
            assert(alike(here.part(1), at));
            reveal_with_fuel(first_case, 2);
        }
    }
}

// ---- What a key holds
proof fn lemma_get_of(e: Env, v: Value, name: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Get, seq![v, Value::Str(name)], inner) == Ok::<Value, Stop>(
            opentide_semantics::function::get(v, Value::Str(name)),
        ),
{
    let args = seq![v, Value::Str(name)];
    assert(args[1] == Value::Str(name) && args[0] == v);
    reveal(function);
}

/// `get` under a key is the value's child.
proof fn lemma_child(e: Env, v: Value, name: Text)
    ensures
        meaning::core(e, means::Function::Get, seq![v, Value::Str(name)]) == child(v, name),
{
    let args = seq![v, Value::Str(name)];
    let inner = |i: int, v: Value| Fate::Ok(Value::Missing);
    assert(call(e, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(child(v, name)))
        by {
        assert(args[0] == v && args[1] == Value::Str(name));
        assert(reads_lists(means::Function::Get));
        lemma_get_of(e, v, name, inner);
        if v is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
        }
        reveal(call);
    }
}

// ---- Two values read by name
/// Whether a shared value stands for a term.
spec fn shares(w: World, of: Shared, term: Term) -> bool {
    forall|here: Scope, v: Value| #[trigger]
        worth(w, term, here, v) ==> worth(w, of.whole(), here, v) && worth(
            w,
            of.read,
            inner(of, here, v),
            v,
        )
}

/// Both of two are read where both have their names, one around the other.
proof fn lemma_two_shared(
    w: World,
    left: Shared,
    right: Shared,
    a: Term,
    b: Term,
    here: Scope,
    u: Value,
    v: Value,
)
    requires
        left.name@ != right.name@,
        hidden(left.name@),
        hidden(right.name@),
        shares(w, left, a),
        shares(w, right, b),
        throughout(w, a, here, u),
        throughout(w, b, here, v),
    ensures
        ({
            let outer = inner(left, here, u);
            let inside = inner(right, outer, v);
            &&& inside.row == here.row
            &&& worth(w, left.whole(), here, u)
            &&& worth(w, right.whole(), outer, v)
            &&& worth(w, left.read, inside, u)
            &&& worth(w, right.read, inside, v)
        }),
{
    let outer = inner(left, here, u);
    let inside = inner(right, outer, v);
    let other = inner(right, here, v);
    assert(outer.row == here.row && other.row == here.row);
    assert(same_named(here.elements, outer.elements));
    assert(same_named(here.elements, other.elements));
    assert(worth(w, a, here, u));
    assert(worth(w, b, outer, v));
    assert(worth(w, a, other, u));
    assert(inner(left, other, u).elements =~= inside.elements);
    assert(inner(left, other, u) == inside);
}

// ---- What the meaning says of arithmetic
/// What arithmetic other than a join and a division by 0 gives.
proof fn lemma_math_rest(q: Asked, ka: Side, u: Value, op: Math, kb: Side, v: Value)
    requires
        op is Plus ==> !meaning::is_text(ka, u) && !meaning::is_text(kb, v),
        op is Over ==> !meaning::is_zero(v),
    ensures
        meaning::math(q, ka, u, op, kb, v) == meaning::or_nan(
            applied(q, meaning::operand(ka.kind, u), op, meaning::operand(kb.kind, v)),
        ),
{
    lemma_no_number();
    let n = meaning::operand(kb.kind, v);
    if op is Over {
        assert(n == v || n is Missing);
        assert(number(Value::Missing) is None);
        assert(!meaning::is_zero(n));
    }
}

/// What a division gives.
proof fn lemma_math_over(q: Asked, ka: Side, u: Value, kb: Side, v: Value)
    ensures
        ({
            let m = meaning::operand(ka.kind, u);
            let n = meaning::operand(kb.kind, v);
            meaning::math(q, ka, u, Math::Over, kb, v) == meaning::or_nan(
                if meaning::is_zero(n) {
                    if number(m) is Some {
                        Value::Str("Infinity"@)
                    } else {
                        Value::Missing
                    }
                } else {
                    applied(q, m, Math::Over, n)
                },
            )
        }),
{
    let m = meaning::operand(ka.kind, u);
    let n = meaning::operand(kb.kind, v);
    if meaning::is_zero(n) {
        lemma_by_zero(q, m, n);
    }
}

/// Dividing by 0 is missing.
proof fn lemma_by_zero(q: Asked, a: Value, b: Value)
    requires
        meaning::is_zero(b),
    ensures
        applied(q, a, Math::Over, b) == Value::Missing,
{
    let f = function_of(q, Math::Over);
    lemma_two(q.env, f, a, b);
    lemma_one_is_settled(b);
    lemma_two_to_positive(1074);
    let n = number(b)->0;
    let t = two_to(1074) as int;
    assert(key(Value::Int(0)) == opentide_semantics::value::Key::Number(0 * t));
    assert(0 * t == 0) by (nonlinear_arith);
    if let Value::Str(s) = one(b) {
        assert(number(b) == opentide_semantics::text::read_number(s));
    }
    assert(number(b) == Some(n));
    assert(operand(b) == Some(n));
    lemma_key_one(n);
    assert(opentide_semantics::number::fraction(n).0 == 0) by {
        if let Value::Int(x) = n {
            assert(x == 0) by (nonlinear_arith)
                requires
                    x * t == 0,
                    t > 0,
            ;
        }
    }
}

/// The function of an operator gives what arithmetic reads as the meaning's value: where
/// that is `NaN` or `Infinity`, the function gives nothing.
proof fn lemma_math_sum(q: Asked, ka: Side, u: Value, op: Math, kb: Side, v: Value)
    requires
        op is Plus ==> !meaning::is_text(ka, u) && !meaning::is_text(kb, v),
    ensures
        same_number(
            applied(q, meaning::operand(ka.kind, u), op, meaning::operand(kb.kind, v)),
            meaning::math(q, ka, u, op, kb, v),
        ),
{
    let m = meaning::operand(ka.kind, u);
    let n = meaning::operand(kb.kind, v);
    let made = applied(q, m, op, n);
    if op is Over && meaning::is_zero(n) {
        lemma_by_zero(q, m, n);
        lemma_math_over(q, ka, u, kb, v);
        lemma_or_nan_alike(made);
    } else {
        if op is Over {
            lemma_math_over(q, ka, u, kb, v);
        } else {
            lemma_math_rest(q, ka, u, op, kb, v);
        }
        lemma_or_nan_alike(made);
    }
}

} // verus!

#[verus_verify]
impl Lower<'_, '_> {
    /// A text, which is that in every world.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope| #[trigger] worth(w, r, here, Value::Str(of@)),
    )]
    pub(super) fn plain_text(&self, of: &str, at: ByteSpan) -> Term {
        let made = Term::text(of);
        proof_decl! { let ghost first = made; }
        let r = term(self.s, made, at);
        proof! {
            assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, Value::Str(of@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
                    == means::Term::Const(Value::Str(of@)) by {
                    assert(says_term(first.formal(), x));
                }
                lemma_text_worth(w, r, here, of@);
            }
        }
        r
    }

    /// The same of another constant.
    #[verus_spec(r =>
        ensures
            value_in(of) matches Some(v) ==> forall|w: World, here: Scope| #[trigger] worth(w, r, here, v),
    )]
    fn fixed(&self, of: Constant, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of; }
        let made = Term::constant(of);
        proof_decl! { let ghost first = made; }
        let r = term(self.s, made, at);
        proof! {
            if let Some(v) = value_in(given) {
                assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, v) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                    x matches means::Term::Const(c) && crate::made::constant_says(given.says(), c)) by {
                        assert(says_term(first.formal(), x));
                    }
                    lemma_constant_worth(w, given, r, here);
                }
            }
        }
        r
    }

    /// An operand of arithmetic: missing where it is not known to be a number and is
    /// none.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::operand(kind, v)),
    )]
    fn operand(&self, kind: Option<Kind>, of: Term, at: ByteSpan) -> Term {
        if matches!(kind, Some(Kind::Number | Kind::Time)) {
            return of;
        }
        proof_decl! { let ghost given = of; }
        let shared = self.share(of, "$number", at);
        let again = shared.read.again();
        let args = vec![again];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("type_of", args);
        proof_decl! { let ghost made_as = call; }
        let read = term(self.s, call, at);
        proof! {
            assert(by_name(read, "type_of"@, asked)) by {
                assert forall|x: means::Term| #[trigger] says_term(read.formal(), x) implies says_term(made_as.formal(), x) by {}
            }
        }
        let kinds = vec![self.plain_text("int", at), self.plain_text("real", at)];
        proof_decl! { let ghost words = kinds@; }
        let test = Predicate::test(read.again(), Op::Eq(None), kinds, Truth::False);
        proof_decl! { let ghost tested = test; }
        let is = put(self.s, test, at);
        proof_decl! { let ghost holds = is; }
        let value = shared.read.again();
        let made = Term::choose(vec![(is, value)], None);
        proof_decl! { let ghost first = made; }
        let made = term(self.s, made, at);
        proof_decl! {
            let ghost around = shared;
            let ghost chosen = made;
        }
        let r = self.unshare(shared, made, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies worth(w, r, here, meaning::operand(kind, v)) by {
                let inside = inner(around, here, v);
                let u = meaning::operand(kind, v);
                assert(worth(w, around.whole(), here, v));
                assert(worth(w, around.read, inside, v));
                lemma_type_of(w, read, asked, inside, v);
                let words_are = seq![Value::Str("int"@), Value::Str("real"@)];
                lemma_is_one_of(w, tested, read, words, inside, type_said(v), words_are);
                let so = v is Int || v is Real;
                lemma_typed_number(v);
                assert(true_when(w, holds, inside, so)) by {
                    assert forall|p: means::Predicate| #[trigger] says(holds.formal(), p) implies tells(w, p, inside, so) by {
                        assert(says(tested.formal(), p));
                    }
                }
                lemma_choose_one(w, holds, value, first, inside, so, v);
                assert(worth(w, chosen, inside, u)) by {
                    assert forall|x: means::Term| #[trigger] says_term(chosen.formal(), x) implies gives(w, x, inside, u) by {
                        assert(says_term(first.formal(), x));
                    }
                }
            }
        }
        r
    }

    /// Whether the type of a value is `int` or `real`.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, v is Int || v is Real),
    )]
    pub(super) fn typed_number(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of; }
        let args = vec![of];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("type_of", args);
        proof_decl! { let ghost made_as = call; }
        let read = term(self.s, call, at);
        proof! {
            assert(by_name(read, "type_of"@, asked)) by {
                assert forall|x: means::Term| #[trigger] says_term(read.formal(), x) implies says_term(made_as.formal(), x) by {}
            }
        }
        let kinds = vec![self.plain_text("int", at), self.plain_text("real", at)];
        proof_decl! { let ghost words = kinds@; }
        let test = Predicate::test(read, Op::Eq(None), kinds, Truth::False);
        proof_decl! { let ghost tested = test; }
        let r = put(self.s, test, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies true_when(w, r, here, v is Int || v is Real) by {
                lemma_type_of(w, read, asked, here, v);
                let words_are = seq![Value::Str("int"@), Value::Str("real"@)];
                lemma_is_one_of(w, tested, read, words, here, type_said(v), words_are);
                lemma_typed_number(v);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, v is Int || v is Real) by {
                    assert(says(tested.formal(), p));
                }
            }
        }
        r
    }

    /// `NaN` where there is nothing.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::or_nan(v)),
    )]
    pub fn or_nan(&self, of: Term, at: ByteSpan) -> Term {
        self.or_word(of, NAN, at)
    }

    /// A word where there is nothing.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v)
                ==> worth(w, r, here, if v is Missing { Value::Str(word@) } else { v }),
    )]
    pub fn or_word(&self, of: Term, word: &str, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of; }
        let text = self.plain_text(word, at);
        proof_decl! { let ghost other = text; }
        let r = self.or_value(of, text, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v)
                implies worth(w, r, here, if v is Missing { Value::Str(word@) } else { v }) by {
                assert(worth(w, other, here, Value::Str(word@)));
            }
        }
        r
    }

    /// Another value where there is nothing.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, u: Value|
                #![trigger worth(w, of, here, v), worth(w, text, here, u)]
                worth(w, of, here, v) && worth(w, text, here, u) && !(u is Missing)
                    ==> worth(w, r, here, if v is Missing { u } else { v }),
    )]
    pub(super) fn or_value(&self, of: Term, text: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (given, other) = (of, text); }
        let args = vec![of, text];
        proof_decl! { let ghost asked = args@; }
        let made = Term::call("coalesce", args);
        proof_decl! { let ghost first = made; }
        let r = term(self.s, made, at);
        proof! {
            letters!["coalesce" "add" "subtract" "multiply" "type_of"];
            assert(by_name(r, "coalesce"@, asked)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(first.formal(), x) by {}
            }
            lemma_named(r, "coalesce"@, asked);
            assert forall|w: World, here: Scope, v: Value, u: Value|
                #![trigger worth(w, given, here, v), worth(w, other, here, u)]
                worth(w, given, here, v) && worth(w, other, here, u) && !(u is Missing)
                implies worth(w, r, here, if v is Missing { u } else { v }) by {
                let values = seq![v, u];
                let gets = if v is Missing { u } else { v };
                lemma_coalesce(w.env, values);
                reveal_with_fuel(first_there, 3);
                assert(values.skip(1) =~= seq![u]);
                assert(first_there(values) == gets);
                assert(asked =~= seq![given, other]);
                lemma_call_worth(w, r, means::Function::Coalesce { empty: means::Choice::Set(false) }, asked, here, values, gets);
            }
        }
        r
    }

    /// Whether a value is there and is none of these, each a text or a constant.
    #[verus_spec(r =>
        requires
            values@.len() > 0,
        ensures
            forall|w: World, here: Scope, v: Value, vs: Seq<Value>|
                #![trigger worth(w, of, here, v), all_worth(w, values@, here, vs)]
                worth(w, of, here, v) && all_worth(w, values@, here, vs) && (forall|i: int| 0 <= i < vs.len() ==> scalar(#[trigger] vs[i]))
                    ==> true_when(w, r, here, unmet(v, vs)),
    )]
    fn lacks(&self, of: Term, values: Vec<Term>, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (tested, given) = (of, values@); }
        let test = Predicate::test(of, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost first = test; }
        let test = test.elements(Elements::Whole);
        proof_decl! { let ghost second = test; }
        let test = test.negated();
        proof_decl! { let ghost third = test; }
        let r = put(self.s, test, at);
        proof! {
            letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written"];
            assert forall|w: World, here: Scope, v: Value, vs: Seq<Value>|
                #![trigger worth(w, tested, here, v), all_worth(w, given, here, vs)]
                worth(w, tested, here, v) && all_worth(w, given, here, vs) && (forall|i: int| 0 <= i < vs.len() ==> scalar(#[trigger] vs[i]))
                    implies true_when(w, r, here, unmet(v, vs)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, unmet(v, vs)) by {
                    assert(says(third.formal(), p));
                    let (j, values_as) = (third.formal(), each(given));
                    let missing = Truth::False.formal();
                    lemma_plain_options(first.formal(), tested.formal(), Op::Eq(None), values_as, missing);
                    assert forall|k: Seq<char>| !put_later(k) implies #[trigger] opentide_semantics::canonical::get(j, k)
                        == opentide_semantics::canonical::get(first.formal(), k) by {
                        assert(k != "elements"@ && k != "negated"@);
                    }
                    lemma_test(first.formal(), j, tested.formal(), Op::Eq(None), values_as, missing, p);
                    Truth::False.lemma_reads();
                    Elements::Whole.lemma_reads();
                    lemma_word(true, formal::Json::Bool(true));
                    let t = p->Test_0;
                    assert(t.elements == means::Choice::Set(Elements::Whole));
                    assert(t.negated == means::Choice::Set(true));
                    let all = values_as->List_0;
                    assert forall|i: int| 0 <= i < vs.len() implies gives(w, #[trigger] t.values[i], here, vs[i]) by {
                        assert(all[i] == given[i].formal());
                        assert(worth(w, given[i], here, vs[i]));
                    }
                    lemma_unmet_tells(w, t, here, v, vs);
                }
            }
        }
        r
    }

    /// Whether the type of a value is `string`.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, v is Str),
    )]
    pub(super) fn typed_text(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of; }
        let args = vec![of];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("type_of", args);
        proof_decl! { let ghost made_as = call; }
        let read = term(self.s, call, at);
        proof! {
            assert(by_name(read, "type_of"@, asked)) by {
                assert forall|x: means::Term| #[trigger] says_term(read.formal(), x) implies says_term(made_as.formal(), x) by {}
            }
        }
        let string = vec![self.plain_text("string", at)];
        proof_decl! { let ghost words = string@; }
        let test = Predicate::test(read, Op::Eq(None), string, Truth::False);
        proof_decl! { let ghost tested = test; }
        let is = put(self.s, test, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies true_when(w, is, here, v is Str) by {
                lemma_type_of(w, read, asked, here, v);
                let words_are = seq![Value::Str("string"@)];
                lemma_is_one_of(w, tested, read, words, here, type_said(v), words_are);
                lemma_typed_text(v);
                assert(words_are[0] == Value::Str("string"@));
                assert forall|p: means::Predicate| #[trigger] says(is.formal(), p) implies tells(w, p, here, v is Str) by {
                    assert(says(tested.formal(), p));
                }
            }
        }
        is
    }

    /// Whether an operand of `+` is a text. `None` where it is known not to be one.
    #[verus_spec(r =>
        requires
            side.kind != Some(Kind::Text),
        ensures
            r is None ==> forall|v: Value| !#[trigger] meaning::is_text(side, v),
            r matches Some(is) ==> forall|w: World, here: Scope, v: Value| #[trigger] worth(w, *of, here, v) ==> true_when(w, is, here, meaning::is_text(side, v)),
    )]
    fn is_text(&self, side: Side, of: &Term, at: ByteSpan) -> Option<Predicate> {
        if side.kind.is_some() {
            return None;
        }
        let typed = of.again();
        proof_decl! { let ghost given = typed; }
        let is = self.typed_text(typed, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, *of, here, v) implies true_when(w, is, here, v is Str) by {
                assert(worth(w, given, here, v));
            }
        }
        if !side.nan {
            return Some(is);
        }
        let none = vec![self.plain_text(NAN, at), self.plain_text(INFINITY, at)];
        proof_decl! { let ghost others = none@; }
        let again = of.again();
        proof_decl! { let ghost tested_again = again; }
        let word = self.lacks(again, none, at);
        let r = both(self.s, is, word, at);
        proof! {
            letters!["NaN" "Infinity"];
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, *of, here, v) implies true_when(w, r, here, meaning::is_text(side, v)) by {
                let values = seq![Value::Str("NaN"@), Value::Str("Infinity"@)];
                assert(worth(w, tested_again, here, v));
                assert(all_worth(w, others, here, values));
                assert(forall|i: int| 0 <= i < values.len() ==> scalar(#[trigger] values[i]));
                assert(true_when(w, is, here, v is Str));
                assert(true_when(w, word, here, unmet(v, values)));
                lemma_key_one(v);
                assert(values[0] == Value::Str("NaN"@));
                assert(values[1] == Value::Str("Infinity"@));
                assert((v is Str && unmet(v, values)) == meaning::is_text(side, v));
            }
        }
        Some(r)
    }

    /// Two texts put together.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, a, here, u), worth(w, b, here, v)]
                self.fits(q, w, here) && worth(w, a, here, u) && worth(w, b, here, v) ==> worth(w, r, here, meaning::joined(q, u, v)),
    )]
    fn joined(&self, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let why = self.unknown("null-in-text");
        proof_decl! { let ghost named_as = why; }
        let missing = Choice::open(&why, "", "null");
        proof_decl! { let ghost either = missing; }
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("concat", args);
        proof_decl! { let ghost first = call; }
        let made = call.with("missing", missing);
        proof_decl! { let ghost second = made; }
        let r = term(self.s, made, at);
        proof! {
            names!();
            letters!["missing" "spread" "null" ""];
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, x, here, u), worth(w, y, here, v)]
                self.fits(q, w, here) && worth(w, x, here, u) && worth(w, y, here, v) implies worth(w, r, here, meaning::joined(q, u, v)) by {
                let answer = meaning::joined(q, u, v);
                let printed = if other(q, "null-in-text"@) { "null"@ } else { ""@ };
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(w, t, here, answer) by {
                    assert(says_term(second.formal(), t));
                    let deep = lemma_with_option(first, second, "concat"@, asked, "missing"@, either.formal(), t);
                    reveal(form::function_form);
                    reveal(form::concat_form);
                    let f = t->Call_0;
                    let chosen = f->Concat_missing;
                    assert(form::text_option(either.formal()) == Some(chosen));
                    assert(either.formal() == open_json(named_as, formal::Json::List(seq![formal::Json::Str(""@), formal::Json::Str("null"@)])));
                    lemma_open_text(named_as, ""@, "null"@, chosen);
                    assert(named_as.name() == open_name(q, "null-in-text"@));
                    assert(taken(w.env, chosen) == printed);
                    lemma_concat_two(w.env, chosen, u, v);
                    let set = means::Choice::Set(printed);
                    lemma_concat_two(w.env, set, u, v);
                    assert(taken(w.env, set) == printed);
                    let values = seq![u, v];
                    assert(comes_out(w.env, means::Function::Concat { missing: set }, values, put_together(printed, u, v)));
                    assert(meaning::core(w.env, means::Function::Concat { missing: set }, values) == put_together(printed, u, v));
                    assert(asked =~= seq![x, y]);
                    lemma_arguments_give(w, asked, t->Call_1, here, values);
                    lemma_call_gives(w, f, t->Call_1, here, values, answer);
                }
            }
        }
        r
    }

    /// The function of an operator, of what two values are as numbers: missing where it is
    /// none, and where it divides by 0. Arithmetic reads either way alike, so an operand
    /// that is itself arithmetic is this.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, a, here, u), numbered(w, b, here, v)]
                self.fits(q, w, here) && numbered(w, a, here, u) && numbered(w, b, here, v)
                    && (meaning::plain(ka.kind) != Some(Kind::Number) ==> throughout(w, a, here, u))
                    && (meaning::plain(kb.kind) != Some(Kind::Number) ==> throughout(w, b, here, v))
                    && (op is Plus ==> !meaning::is_text(ka, u) && !meaning::is_text(kb, v))
                    ==> numbered(w, r, here, meaning::math(q, ka, u, op, kb, v)),
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, a, here, u), worth(w, b, here, v)]
                self.fits(q, w, here) && worth(w, a, here, u) && worth(w, b, here, v)
                    ==> worth(w, r, here, applied(q, meaning::operand(ka.kind, u), op, meaning::operand(kb.kind, v))),
    )]
    pub fn computed_by(
        &self,
        ka: Side,
        a: Term,
        op: Math,
        kb: Side,
        b: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let (a, b) = (self.operand(ka.kind, a, at), self.operand(kb.kind, b, at));
        proof_decl! { let ghost (c, d) = (a, b); }
        let r = self.raw(a, op, b, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, x, here, u), worth(w, y, here, v)]
                self.fits(q, w, here) && worth(w, x, here, u) && worth(w, y, here, v)
                    implies worth(w, r, here, applied(q, meaning::operand(ka.kind, u), op, meaning::operand(kb.kind, v))) by {
                assert(worth(w, c, here, meaning::operand(ka.kind, u)));
                assert(worth(w, d, here, meaning::operand(kb.kind, v)));
            }
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, x, here, u), numbered(w, y, here, v)]
                self.fits(q, w, here) && numbered(w, x, here, u) && numbered(w, y, here, v)
                    && (meaning::plain(ka.kind) != Some(Kind::Number) ==> throughout(w, x, here, u))
                    && (meaning::plain(kb.kind) != Some(Kind::Number) ==> throughout(w, y, here, v))
                    && (op is Plus ==> !meaning::is_text(ka, u) && !meaning::is_text(kb, v))
                    implies numbered(w, r, here, meaning::math(q, ka, u, op, kb, v)) by {
                let ua = lemma_witness(w, x, here, ka.kind, u);
                let vb = lemma_witness(w, y, here, kb.kind, v);
                let (m, n) = (meaning::operand(ka.kind, u), meaning::operand(kb.kind, v));
                let (j, k) = (meaning::operand(ka.kind, ua), meaning::operand(kb.kind, vb));
                lemma_operand_alike(ka.kind, ua, u);
                lemma_operand_alike(kb.kind, vb, v);
                lemma_applied_alike(q, j, op, k, m, n);
                let made = applied(q, m, op, n);
                assert forall|s: Scope| s.row == here.row && same_named(here.elements, s.elements) implies #[trigger] worth(w, r, s, made) by {
                    lemma_same_named(q.elements, here.elements, s.elements);
                    assert(self.fits(q, w, s));
                    assert(worth(w, x, s, ua));
                    assert(worth(w, y, s, vb));
                    assert(worth(w, c, s, j));
                    assert(worth(w, d, s, k));
                }
                lemma_math_sum(q, ka, u, op, kb, v);
                assert(throughout(w, r, here, made));
            }
        }
        r
    }

    /// The function of an operator, of two operands.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, a, here, u), worth(w, b, here, v)]
                self.fits(q, w, here) && worth(w, a, here, u) && worth(w, b, here, v) ==> worth(w, r, here, applied(q, u, op, v)),
    )]
    fn raw(&self, a: Term, op: Math, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let args = vec![a, b];
        proof_decl! { let ghost asked = args@; }
        proof! { assert(asked =~= seq![x, y]); }
        let made = match op {
            Math::Plus => {
                let made = Term::call("add", args);
                proof! {
                    letters!["type_of" "add" "subtract" "multiply" "coalesce"];
                    lemma_named(made, "add"@, asked);
                }
                made
            }
            Math::Minus => {
                let made = Term::call("subtract", args);
                proof! {
                    letters!["type_of" "add" "subtract" "multiply" "coalesce"];
                    lemma_named(made, "subtract"@, asked);
                }
                made
            }
            Math::Times => {
                let made = Term::call("multiply", args);
                proof! {
                    letters!["type_of" "add" "subtract" "multiply" "coalesce"];
                    lemma_named(made, "multiply"@, asked);
                }
                made
            }
            Math::Over => {
                let call = Term::call("divide", args);
                let made = call.with("result", "real");
                proof! {
                    assert forall|t: means::Term| #[trigger] says_term(made.formal(), t) implies (
                    t matches means::Term::Call(g, xs, false) && g == means::Function::Divide { result: means::Choice::Set(Quotient::Real) }
                        && terms_say(each(asked), xs)) by {
                        names!();
                        letters!["result" "real" "truncate" "floor"];
                        let deep = lemma_with_option(call, made, "divide"@, asked, "result"@, "real".formal(), t);
                        reveal(form::function_form);
                        reveal(form::divide_form);
                        assert("real"@.len() != "truncate"@.len() && "real"@.len() != "floor"@.len());
                        lemma_word(Quotient::Real, formal::Json::Str("real"@));
                    }
                }
                made
            }
            Math::Rest => {
                // No page says which way a negative number divides.
                let why = self.unknown("remainder-sign");
                let result = Choice::open(&why, "truncate", "floor");
                proof_decl! { let ghost either = result; }
                let call = Term::call("modulo", args);
                let made = call.with("result", result);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope, t: means::Term|
                        #![trigger self.fits(q, w, here), says_term(made.formal(), t)]
                        self.fits(q, w, here) && says_term(made.formal(), t) implies (
                    t matches means::Term::Call(g, xs, false) && g is Modulo && taken(w.env, g->Modulo_result) == taken(w.env, function_of(q, op)->Modulo_result)
                        && terms_say(each(asked), xs)) by {
                        names!();
                        letters!["result" "truncate" "floor"];
                        let deep = lemma_with_option(call, made, "modulo"@, asked, "result"@, either.formal(), t);
                        reveal(form::function_form);
                        reveal(form::modulo_form);
                        let chosen = t->Call_0->Modulo_result;
                        assert(either.formal() == open_json(why, formal::Json::List(seq![formal::Json::Str("truncate"@), formal::Json::Str("floor"@)])));
                        lemma_open_whole(why, chosen);
                        assert(why.name() == open_name(q, "remainder-sign"@));
                    }
                }
                made
            }
        };
        proof_decl! { let ghost first = made; }
        let r = term(self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, x, here, u), worth(w, y, here, v)]
                self.fits(q, w, here) && worth(w, x, here, u) && worth(w, y, here, v) implies worth(w, r, here, applied(q, u, op, v)) by {
                let values = seq![u, v];
                let answer = applied(q, u, op, v);
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(w, t, here, answer) by {
                    assert(says_term(first.formal(), t));
                    letters!["type_of" "add" "subtract" "multiply" "coalesce"];
                    let f = t->Call_0;
                    let own = function_of(q, op);
                    lemma_two(w.env, own, u, v);
                    lemma_two(w.env, f, u, v);
                    assert(two_of(w.env, f, u, v) == two_of(w.env, own, u, v));
                    lemma_arguments_give(w, asked, t->Call_1, here, values);
                    lemma_call_gives(w, f, t->Call_1, here, values, answer);
                }
            }
        }
        r
    }

    /// `a op b`. `nonzero` says that `b` is known not to be 0.
    #[verus_spec(r =>
        ensures
            // `+` of what may be a text reads just that, and the rest reads what is the same
            // number.
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, a, here, u), numbered(w, b, here, v)]
                self.fits(q, w, here) && numbered(w, a, here, u) && numbered(w, b, here, v) && (nonzero ==> !meaning::is_zero(v))
                    && (meaning::plain(ka.kind) != Some(Kind::Number) ==> throughout(w, a, here, u))
                    && (meaning::plain(kb.kind) != Some(Kind::Number) ==> throughout(w, b, here, v))
                    && (op is Plus ==> ka.kind == Some(Kind::Number) && kb.kind == Some(Kind::Number)) ==> worth(w, r, here, meaning::math(q, ka, u, op, kb, v)),
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), throughout(w, a, here, u), throughout(w, b, here, v)]
                self.fits(q, w, here) && throughout(w, a, here, u) && throughout(w, b, here, v) && (nonzero ==> !meaning::is_zero(v)) ==> worth(w, r, here, meaning::math(q, ka, u, op, kb, v)),
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "two operands, each with what its text says of it"
    )]
    pub fn math(
        &self,
        ka: Side,
        a: Term,
        op: Math,
        kb: Side,
        b: Term,
        nonzero: bool,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let r = match op {
            Math::Plus => self.plus(ka, a, kb, b, at),
            Math::Over if !nonzero => self.over(ka, a, kb, b, at),
            _ => {
                let made = self.computed_by(ka, a, op, kb, b, at);
                proof_decl! { let ghost computed = made; }
                let r = self.or_nan(made, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                        #![trigger self.fits(q, w, here), throughout(w, x, here, u), throughout(w, y, here, v)]
                        self.fits(q, w, here) && throughout(w, x, here, u) && throughout(w, y, here, v) && (nonzero ==> !meaning::is_zero(v))
                            implies worth(w, r, here, meaning::math(q, ka, u, op, kb, v)) by {
                        assert(worth(w, x, here, u));
                        assert(worth(w, y, here, v));
                        let (m, n) = (meaning::operand(ka.kind, u), meaning::operand(kb.kind, v));
                        assert(worth(w, computed, here, applied(q, m, op, n)));
                        lemma_math_rest(q, ka, u, op, kb, v);
                    }
                }
                r
            }
        };
        proof! {
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, x, here, u), numbered(w, y, here, v)]
                self.fits(q, w, here) && numbered(w, x, here, u) && numbered(w, y, here, v) && (nonzero ==> !meaning::is_zero(v))
                    && (meaning::plain(ka.kind) != Some(Kind::Number) ==> throughout(w, x, here, u))
                    && (meaning::plain(kb.kind) != Some(Kind::Number) ==> throughout(w, y, here, v))
                    && (op is Plus ==> ka.kind == Some(Kind::Number) && kb.kind == Some(Kind::Number))
                    implies worth(w, r, here, meaning::math(q, ka, u, op, kb, v)) by {
                let ua = lemma_witness(w, x, here, ka.kind, u);
                let vb = lemma_witness(w, y, here, kb.kind, v);
                if meaning::plain(kb.kind) == Some(Kind::Number) {
                    lemma_number_alike(vb, v);
                }
                assert(throughout(w, x, here, ua) && throughout(w, y, here, vb));
                lemma_math_alike(q, ka, u, op, kb, v, ua, vb);
            }
        }
        r
    }

    /// `a + b`: the two put together where one is a text, else their sum.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), throughout(w, a, here, u), throughout(w, b, here, v)]
                self.fits(q, w, here) && throughout(w, a, here, u) && throughout(w, b, here, v) ==> worth(w, r, here, meaning::math(q, ka, u, Math::Plus, kb, v)),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn plus(&self, ka: Side, a: Term, kb: Side, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        if matches!(ka.kind, Some(Kind::Text)) || matches!(kb.kind, Some(Kind::Text)) {
            let r = self.joined(a, b, at);
            proof! {
                assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                    #![trigger self.fits(q, w, here), throughout(w, x, here, u), throughout(w, y, here, v)]
                    self.fits(q, w, here) && throughout(w, x, here, u) && throughout(w, y, here, v)
                        implies worth(w, r, here, meaning::math(q, ka, u, Math::Plus, kb, v)) by {
                    assert(worth(w, x, here, u));
                    assert(worth(w, y, here, v));
                    assert(meaning::is_text(ka, u) || meaning::is_text(kb, v));
                }
            }
            return r;
        }
        if ka.kind.is_some() && kb.kind.is_some() {
            let made = self.computed_by(ka, a, Math::Plus, kb, b, at);
            proof_decl! { let ghost computed = made; }
            let r = self.or_nan(made, at);
            proof! {
                assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                    #![trigger self.fits(q, w, here), throughout(w, x, here, u), throughout(w, y, here, v)]
                    self.fits(q, w, here) && throughout(w, x, here, u) && throughout(w, y, here, v)
                        implies worth(w, r, here, meaning::math(q, ka, u, Math::Plus, kb, v)) by {
                    assert(worth(w, x, here, u));
                    assert(worth(w, y, here, v));
                    let (m, n) = (meaning::operand(ka.kind, u), meaning::operand(kb.kind, v));
                    assert(worth(w, computed, here, applied(q, m, Math::Plus, n)));
                    assert(!meaning::is_text(ka, u) && !meaning::is_text(kb, v));
                    lemma_math_sum(q, ka, u, Math::Plus, kb, v);
                }
            }
            return r;
        }
        let a = self.share(a, "$left", at);
        let b = self.share(b, "$right", at);
        proof_decl! {
            let ghost left = a;
            let ghost right = b;
        }
        proof! {
            letters!["$left" "$right"];
            assert("$left"@.len() != "$right"@.len());
        }
        let one = self.is_text(ka, &a.read, at);
        let other = self.is_text(kb, &b.read, at);
        proof_decl! {
            let ghost first_is = one;
            let ghost second_is = other;
        }
        let text = match (one, other) {
            (Some(one), Some(other)) => {
                let both = vec![one, other];
                proof_decl! { let ghost listed_as = both@; }
                let text = any(self.s, both, at);
                proof! {
                    assert forall|w: World, s: Scope, m: bool, n: bool|
                        #![trigger true_when(w, first_is->0, s, m), true_when(w, second_is->0, s, n)]
                        true_when(w, first_is->0, s, m) && true_when(w, second_is->0, s, n) implies true_when(w, text, s, m || n) by {
                        let hold = seq![m, n];
                        assert(each_when(w, listed_as, s, hold));
                        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (m || n)) by {
                            assert(hold[0] == m && hold[1] == n);
                        }
                    }
                }
                text
            }
            (Some(one), None) | (None, Some(one)) => one,
            (None, None) => literal(self.s, false, at),
        };
        proof! {
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, left.read, s, u), worth(w, right.read, s, v)]
                worth(w, left.read, s, u) && worth(w, right.read, s, v)
                    implies true_when(w, text, s, meaning::is_text(ka, u) || meaning::is_text(kb, v)) by {
                if first_is is Some {
                    assert(true_when(w, first_is->0, s, meaning::is_text(ka, u)));
                } else {
                    assert(!meaning::is_text(ka, u));
                }
                if second_is is Some {
                    assert(true_when(w, second_is->0, s, meaning::is_text(kb, v)));
                } else {
                    assert(!meaning::is_text(kb, v));
                }
            }
        }
        let of_left = a.read.again();
        let of_right = b.read.again();
        proof_decl! {
            let ghost joined_of_a = of_left;
            let ghost joined_of_b = of_right;
        }
        let joined = self.joined(of_left, of_right, at);
        let from_left = a.read.again();
        let from_right = b.read.again();
        proof_decl! {
            let ghost summed_of_a = from_left;
            let ghost summed_of_b = from_right;
        }
        let sum = self.computed_by(ka, from_left, Math::Plus, kb, from_right, at);
        proof_decl! { let ghost computed = sum; }
        let sum = self.or_nan(sum, at);
        proof_decl! {
            let ghost test = text;
            let ghost yes = joined;
            let ghost no = sum;
        }
        let made = Term::choose(vec![(text, joined)], Some(sum));
        proof_decl! { let ghost chosen = made; }
        let made = term(self.s, made, at);
        proof_decl! { let ghost all = made; }
        let made = self.unshare(b, made, at);
        proof_decl! { let ghost around = made; }
        let r = self.unshare(a, made, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), throughout(w, x, here, u), throughout(w, y, here, v)]
                self.fits(q, w, here) && throughout(w, x, here, u) && throughout(w, y, here, v)
                    implies worth(w, r, here, meaning::math(q, ka, u, Math::Plus, kb, v)) by {
                assert(shares(w, left, x));
                assert(shares(w, right, y));
                lemma_two_shared(w, left, right, x, y, here, u, v);
                let outer = inner(left, here, u);
                let inside = inner(right, outer, v);
                let answer = meaning::math(q, ka, u, Math::Plus, kb, v);
                let so = meaning::is_text(ka, u) || meaning::is_text(kb, v);
                let (m, n) = (meaning::operand(ka.kind, u), meaning::operand(kb.kind, v));
                let total = meaning::or_nan(applied(q, m, Math::Plus, n));
                assert(self.fits(q, w, inside));
                assert(true_when(w, test, inside, so));
                assert(worth(w, joined_of_a, inside, u) && worth(w, joined_of_b, inside, v));
                assert(worth(w, summed_of_a, inside, u) && worth(w, summed_of_b, inside, v));
                assert(worth(w, yes, inside, meaning::joined(q, u, v)));
                assert(worth(w, computed, inside, applied(q, m, Math::Plus, n)));
                assert(worth(w, no, inside, total));
                lemma_choose_else_one(w, test, yes, no, chosen, inside, so, meaning::joined(q, u, v), total);
                assert(answer == if so { meaning::joined(q, u, v) } else { total });
                assert(worth(w, all, inside, answer)) by {
                    assert forall|t: means::Term| #[trigger] says_term(all.formal(), t) implies gives(w, t, inside, answer) by {
                        assert(says_term(chosen.formal(), t));
                    }
                }
                assert(worth(w, around, outer, answer));
            }
        }
        r
    }

    /// Whether a value is a number, as arithmetic reads one: 0 times it is 0 just then.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, number(v) is Some),
    )]
    fn is_number(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of; }
        let zero = self.fixed(Constant::Int(0), at);
        let args = vec![of, zero];
        proof_decl! { let ghost asked = args@; }
        let call = Term::call("multiply", args);
        proof! {
            letters!["type_of" "add" "subtract" "multiply" "coalesce"];
            lemma_named(call, "multiply"@, asked);
        }
        let made = term(self.s, call, at);
        let zeros = vec![self.fixed(Constant::Int(0), at)];
        proof_decl! { let ghost words = zeros@; }
        let test = Predicate::test(made.again(), Op::Eq(None), zeros, Truth::False);
        proof_decl! { let ghost tested = test; }
        let r = put(self.s, test, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies true_when(w, r, here, number(v) is Some) by {
                let values = seq![v, Value::Int(0)];
                let f = means::Function::Multiply;
                lemma_two(w.env, f, v, Value::Int(0));
                let product = two_of(w.env, f, v, Value::Int(0));
                assert(asked =~= seq![given, zero]);
                assert(worth(w, made, here, product)) by {
                    assert forall|t: means::Term| #[trigger] says_term(made.formal(), t) implies gives(w, t, here, product) by {
                        assert(says_term(call.formal(), t));
                        lemma_arguments_give(w, asked, t->Call_1, here, values);
                        lemma_call_gives(w, f, t->Call_1, here, values, product);
                    }
                }
                lemma_times_zero(v);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, number(v) is Some) by {
                    assert(says(tested.formal(), p));
                    lemma_zero_tells(w, tested, made, words, here, product, p);
                }
            }
        }
        r
    }

    /// `a / b`: the text `Infinity` where `b` is 0 and `a` a number.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), throughout(w, a, here, u), throughout(w, b, here, v)]
                self.fits(q, w, here) && throughout(w, a, here, u) && throughout(w, b, here, v) ==> worth(w, r, here, meaning::math(q, ka, u, Math::Over, kb, v)),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn over(&self, ka: Side, a: Term, kb: Side, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x, y) = (a, b); }
        let a = self.operand(ka.kind, a, at);
        let b = self.operand(kb.kind, b, at);
        proof_decl! { let ghost (c, d) = (a, b); }
        let a = self.share(a, "$left", at);
        let b = self.share(b, "$right", at);
        proof_decl! {
            let ghost left = a;
            let ghost right = b;
        }
        proof! {
            letters!["$left" "$right"];
            assert("$left"@.len() != "$right"@.len());
        }
        let zero = vec![self.fixed(Constant::Int(0), at)];
        proof_decl! { let ghost words = zero@; }
        let test = Predicate::test(b.read.again(), Op::Eq(None), zero, Truth::False);
        proof_decl! { let ghost plain_test = test; }
        let test = test.converted(As::Number);
        proof_decl! { let ghost converted = test; }
        let zero = put(self.s, test, at);
        proof_decl! { let ghost equal = zero; }
        // The comparison reads a boolean as a number too, and arithmetic does not.
        let again = b.read.again();
        proof_decl! { let ghost divisor_read = again; }
        let divisor = self.is_number(again, at);
        let zero = both(self.s, zero, divisor, at);
        proof_decl! { let ghost whole_test = zero; }
        let again = a.read.again();
        proof_decl! { let ghost dividend_read = again; }
        let counts = self.is_number(again, at);
        let endless = self.plain_text(INFINITY, at);
        proof_decl! {
            let ghost nought = zero;
            let ghost dividend = counts;
            let ghost word = endless;
        }
        let infinity = Term::choose(vec![(counts, endless)], None);
        proof_decl! { let ghost first = infinity; }
        let infinity = term(self.s, infinity, at);
        proof_decl! { let ghost endless = infinity; }
        let from_left = a.read.again();
        let from_right = b.read.again();
        proof_decl! {
            let ghost over_a = from_left;
            let ghost over_b = from_right;
        }
        let quotient = self.raw(from_left, Math::Over, from_right, at);
        proof_decl! { let ghost divided = quotient; }
        let made = Term::choose(vec![(zero, infinity)], Some(quotient));
        proof_decl! { let ghost chosen = made; }
        let made = term(self.s, made, at);
        proof_decl! { let ghost either = made; }
        let made = self.or_nan(made, at);
        proof_decl! { let ghost all = made; }
        let made = self.unshare(b, made, at);
        proof_decl! { let ghost around = made; }
        let r = self.unshare(a, made, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), throughout(w, x, here, u), throughout(w, y, here, v)]
                self.fits(q, w, here) && throughout(w, x, here, u) && throughout(w, y, here, v)
                    implies worth(w, r, here, meaning::math(q, ka, u, Math::Over, kb, v)) by {
                let (m, n) = (meaning::operand(ka.kind, u), meaning::operand(kb.kind, v));
                assert forall|s: Scope| s.row == here.row && same_named(here.elements, s.elements) implies #[trigger] worth(w, c, s, m) by {
                    assert(worth(w, x, s, u));
                }
                assert forall|s: Scope| s.row == here.row && same_named(here.elements, s.elements) implies #[trigger] worth(w, d, s, n) by {
                    assert(worth(w, y, s, v));
                }
                assert(throughout(w, c, here, m));
                assert(throughout(w, d, here, n));
                assert(shares(w, left, c));
                assert(shares(w, right, d));
                lemma_two_shared(w, left, right, c, d, here, m, n);
                let outer = inner(left, here, m);
                let inside = inner(right, outer, n);
                let answer = meaning::math(q, ka, u, Math::Over, kb, v);
                assert(self.fits(q, w, inside));
                // The divisor is 0.
                assert(worth(w, right.read, inside, n));
                assert(true_when(w, equal, inside, as_nought(n))) by {
                    assert forall|p: means::Predicate| #[trigger] says(equal.formal(), p) implies tells(w, p, inside, as_nought(n)) by {
                        assert(says(converted.formal(), p));
                        lemma_converted_tells(w, plain_test, converted, right.read, words, inside, n, p);
                    }
                }
                if number(n) is Some {
                    lemma_is_zero(n);
                }
                assert(worth(w, divisor_read, inside, n));
                assert(true_when(w, nought, inside, meaning::is_zero(n)));
                let is = number(m) is Some;
                assert(worth(w, left.read, inside, m));
                assert(worth(w, dividend_read, inside, m));
                assert(true_when(w, dividend, inside, is));
                let endless_is = if is { Value::Str("Infinity"@) } else { Value::Missing };
                lemma_choose_one(w, dividend, word, first, inside, is, Value::Str("Infinity"@));
                assert(worth(w, endless, inside, endless_is)) by {
                    assert forall|t: means::Term| #[trigger] says_term(endless.formal(), t) implies gives(w, t, inside, endless_is) by {
                        assert(says_term(first.formal(), t));
                    }
                }
                let ratio = applied(q, m, Math::Over, n);
                assert(worth(w, over_a, inside, m) && worth(w, over_b, inside, n));
                assert(worth(w, divided, inside, ratio));
                let gets = if meaning::is_zero(n) { endless_is } else { ratio };
                lemma_choose_else_one(w, nought, endless, divided, chosen, inside, meaning::is_zero(n), endless_is, ratio);
                assert(worth(w, either, inside, gets)) by {
                    assert forall|t: means::Term| #[trigger] says_term(either.formal(), t) implies gives(w, t, inside, gets) by {
                        assert(says_term(chosen.formal(), t));
                    }
                }
                lemma_math_over(q, ka, u, kb, v);
                assert(meaning::or_nan(gets) == answer);
                assert(worth(w, all, inside, answer));
                assert(worth(w, around, outer, answer));
            }
        }
        r
    }

    /// `-x`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, of, here, v)]
                self.fits(q, w, here) && numbered(w, of, here, v)
                    && (meaning::plain(kind) != Some(Kind::Number) ==> throughout(w, of, here, v))
                    ==> worth(w, r, here, meaning::negative(q, kind, v)),
    )]
    pub fn negative(&self, kind: Option<Kind>, of: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of; }
        let zero = self.fixed(Constant::Int(0), at);
        let of = self.operand(kind, of, at);
        proof_decl! { let ghost (c, d) = (zero, of); }
        let made = self.raw(zero, Math::Minus, of, at);
        proof_decl! { let ghost computed = made; }
        let r = self.or_nan(made, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, given, here, v)]
                self.fits(q, w, here) && numbered(w, given, here, v)
                    && (meaning::plain(kind) != Some(Kind::Number) ==> throughout(w, given, here, v))
                    implies worth(w, r, here, meaning::negative(q, kind, v)) by {
                let u = lemma_witness(w, given, here, kind, v);
                let (m, n) = (meaning::operand(kind, u), meaning::operand(kind, v));
                assert(worth(w, c, here, Value::Int(0)));
                assert(worth(w, d, here, m));
                assert(worth(w, computed, here, applied(q, Value::Int(0), Math::Minus, m)));
                lemma_operand_alike(kind, u, v);
                lemma_applied_alike(q, Value::Int(0), Math::Minus, m, Value::Int(0), n);
            }
        }
        r
    }

    /// Whether a value is true: null, false, 0, an empty text and, where it may be one,
    /// `NaN` are not. A list of several values is none of these.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, meaning::truthy(nan, v)),
    )]
    pub fn truthy(&self, nan: bool, of: Term, at: ByteSpan) -> Predicate {
        let r = self.none_of(true, nan, of, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) implies true_when(w, r, here, meaning::truthy(nan, v)) by {
                assert(none_of_these(true, nan, v) == meaning::truthy(nan, v));
            }
        }
        r
    }

    /// Whether a value is there and is none of these: 0, false, and where asked for an
    /// empty text and `NaN`.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, none_of_these(empty, nan, v)),
    )]
    fn none_of(&self, empty: bool, nan: bool, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested = of; }
        let mut falsy = Vec::new();
        proof_decl! { let ghost mut values = Seq::<Value>::empty(); }
        if empty {
            falsy.push(self.plain_text("", at));
            proof! {
                reveal_strlit("");
                assert(""@ =~= Seq::<char>::empty());
                values = values.push(Value::Str(Seq::empty()));
            }
        }
        falsy.push(self.fixed(Constant::Int(0), at));
        proof! { values = values.push(Value::Int(0)); }
        falsy.push(self.fixed(Constant::Bool(false), at));
        proof! { values = values.push(Value::Bool(false)); }
        if nan {
            falsy.push(self.plain_text(NAN, at));
            proof! {
                reveal_strlit("NaN");
                values = values.push(Value::Str("NaN"@));
            }
        }
        proof_decl! { let ghost given = falsy@; }
        let r = self.lacks(of, falsy, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, tested, here, v) implies true_when(w, r, here, none_of_these(empty, nan, v)) by {
                assert(all_worth(w, given, here, values));
                assert(forall|i: int| 0 <= i < values.len() ==> scalar(#[trigger] values[i]));
                assert(true_when(w, r, here, unmet(v, values)));
                lemma_none_of(empty, nan, v, values);
            }
        }
        r
    }

    /// Whether a value is there and is not `NaN`, which is equal to nothing.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, meaning::compares(true, v)),
    )]
    pub fn is_no_nan(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested = of; }
        let word = vec![self.plain_text(NAN, at)];
        proof_decl! { let ghost given = word@; }
        let r = self.lacks(of, word, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, tested, here, v) implies true_when(w, r, here, meaning::compares(true, v)) by {
                let values = seq![Value::Str("NaN"@)];
                assert(worth(w, given[0], here, values[0]));
                assert(all_worth(w, given, here, values));
                assert(forall|i: int| 0 <= i < values.len() ==> scalar(#[trigger] values[i]));
                assert(true_when(w, r, here, unmet(v, values)));
                assert(unmet(v, values) == meaning::compares(true, v)) by {
                    assert(values[0] == Value::Str("NaN"@));
                }
            }
        }
        r
    }

    /// `bool(x)`: whether an empty text is true the references differ on.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of, here, v)]
                self.fits(q, w, here) && worth(w, of, here, v) ==> true_when(w, r, here, meaning::truthy_bool(q, v)),
    )]
    pub fn truthy_bool(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested = of; }
        let again = of.again();
        proof_decl! { let ghost tested_again = again; }
        let strict = self.none_of(true, false, again, at);
        let loose = self.none_of(false, false, of, at);
        proof_decl! { let ghost (one_is, other_is) = (strict, loose); }
        let r = self.either("empty-text-truth", strict, loose, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, tested, here, v)]
                self.fits(q, w, here) && worth(w, tested, here, v) implies true_when(w, r, here, meaning::truthy_bool(q, v)) by {
                assert(worth(w, tested_again, here, v));
                assert(true_when(w, one_is, here, none_of_these(true, false, v)));
                assert(true_when(w, other_is, here, none_of_these(false, false, v)));
                lemma_empty_truth(false, v);
                assert(none_of_these(true, false, v) == meaning::truthy(false, v));
            }
        }
        r
    }

    /// A value where it is true, else nothing.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, if meaning::truthy(nan, v) { v } else { Value::Missing }),
    )]
    pub fn if_true(&self, nan: bool, of: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of; }
        let shared = self.share(of, "$value", at);
        let again = shared.read.again();
        proof_decl! { let ghost tested = again; }
        let is = self.truthy(nan, again, at);
        let value = shared.read.again();
        proof_decl! {
            let ghost test = is;
            let ghost read = value;
        }
        let made = Term::choose(vec![(is, value)], None);
        proof_decl! { let ghost first = made; }
        let made = term(self.s, made, at);
        proof_decl! {
            let ghost around = shared;
            let ghost chosen = made;
        }
        let r = self.unshare(shared, made, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies worth(w, r, here, if meaning::truthy(nan, v) { v } else { Value::Missing }) by {
                let inside = inner(around, here, v);
                let so = meaning::truthy(nan, v);
                let u = if so { v } else { Value::Missing };
                assert(worth(w, around.whole(), here, v));
                assert(worth(w, around.read, inside, v));
                assert(worth(w, tested, inside, v));
                assert(true_when(w, test, inside, so));
                lemma_choose_one(w, test, read, first, inside, so, v);
                assert(worth(w, chosen, inside, u)) by {
                    assert forall|t: means::Term| #[trigger] says_term(chosen.formal(), t) implies gives(w, t, inside, u) by {
                        assert(says_term(first.formal(), t));
                    }
                }
            }
        }
        r
    }

    /// A condition as a value: `true` or `false`, also where a box in it does not say.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, so: bool| #[trigger] true_when(w, of, here, so) ==> worth(w, r, here, Value::Bool(so)),
    )]
    pub fn bool(&self, of: Predicate, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of; }
        let settled = Predicate::settle(of);
        proof_decl! { let ghost first = settled; }
        let settled = put(self.s, settled, at);
        proof_decl! { let ghost second = settled; }
        let made = Term::bool(settled);
        proof_decl! { let ghost third = made; }
        let r = term(self.s, made, at);
        proof! {
            assert forall|w: World, here: Scope, so: bool| #[trigger] true_when(w, given, here, so) implies worth(w, r, here, Value::Bool(so)) by {
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(w, t, here, Value::Bool(so)) by {
                    assert(says_term(third.formal(), t));
                    let p = *t->Bool_0;
                    assert(says(second.formal(), p));
                    assert(says(first.formal(), p));
                    let q = *p->Settle_0;
                    assert(says(given.formal(), q));
                    lemma_settled_gives(w, q, here, so);
                }
            }
        }
        r
    }

    /// The first of some that is there.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, of@, here, vs) ==> worth(w, r, here, first_there(vs)),
    )]
    pub fn first(&self, of: Vec<Term>, at: ByteSpan) -> Term {
        proof_decl! { let ghost asked = of@; }
        let made = Term::call("coalesce", of);
        proof_decl! { let ghost first = made; }
        let r = term(self.s, made, at);
        proof! {
            letters!["coalesce" "add" "subtract" "multiply" "type_of"];
            assert(by_name(r, "coalesce"@, asked)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(first.formal(), x) by {}
            }
            lemma_named(r, "coalesce"@, asked);
            assert forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, asked, here, vs) implies worth(w, r, here, first_there(vs)) by {
                lemma_coalesce(w.env, vs);
                lemma_call_worth(w, r, means::Function::Coalesce { empty: means::Choice::Set(false) }, asked, here, vs, first_there(vs));
            }
        }
        r
    }

    /// One value where a condition holds, else another.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, so: bool, u: Value, v: Value|
                #![trigger true_when(w, when, here, so), worth(w, a, here, u), worth(w, b, here, v)]
                true_when(w, when, here, so) && worth(w, a, here, u) && worth(w, b, here, v) ==> worth(w, r, here, if so { u } else { v }),
    )]
    pub fn choose(&self, when: Predicate, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! {
            let ghost test = when;
            let ghost x = a;
            let ghost y = b;
        }
        let made = Term::choose(vec![(when, a)], Some(b));
        proof_decl! { let ghost first = made; }
        let r = term(self.s, made, at);
        proof! {
            assert forall|w: World, here: Scope, so: bool, u: Value, v: Value|
                #![trigger true_when(w, test, here, so), worth(w, x, here, u), worth(w, y, here, v)]
                true_when(w, test, here, so) && worth(w, x, here, u) && worth(w, y, here, v) implies worth(w, r, here, if so { u } else { v }) by {
                lemma_choose_else_one(w, test, x, y, first, here, so, u, v);
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(w, t, here, if so { u } else { v }) by {
                    assert(says_term(first.formal(), t));
                }
            }
        }
        r
    }

    /// What a value has under some keys, one after another.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::under(w.env, v, keys@.map_values(|k: String| k@))),
    )]
    pub fn under(&self, of: Term, keys: &[String], at: ByteSpan) -> Term {
        proof_decl! {
            let ghost given = of;
            let ghost names = keys@.map_values(|k: String| k@);
        }
        let mut made = of;
        let mut i = 0;
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies worth(w, made, here, meaning::under(w.env, v, names.take(0))) by {
                assert(names.take(0) =~= Seq::empty());
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                names == keys@.map_values(|k: String| k@),
                forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) ==> worth(w, made, here, meaning::under(w.env, v, names.take(i as int))),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let key = self.plain_text(&keys[i], at);
            proof_decl! { let ghost (below, named_by) = (made, key); }
            let args = vec![made, key];
            proof_decl! { let ghost asked = args@; }
            let call = Term::call("get", args);
            proof_decl! { let ghost first = call; }
            made = term(self.s, call, at);
            proof! {
                assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies worth(w, made, here, meaning::under(w.env, v, names.take(i + 1))) by {
                    let so_far = meaning::under(w.env, v, names.take(i as int));
                    let name = names[i as int];
                    assert(names.take(i + 1).drop_last() =~= names.take(i as int));
                    assert(names.take(i + 1).last() == name);
                    assert(worth(w, below, here, so_far));
                    assert(worth(w, named_by, here, Value::Str(name)));
                    lemma_child(w.env, so_far, name);
                    assert forall|t: means::Term| #[trigger] says_term(made.formal(), t) implies gives(w, t, here, child(so_far, name)) by {
                        assert(says_term(first.formal(), t));
                        lemma_get_named(each(asked), t->Call_0);
                        let all = each(asked)->List_0;
                        let xs = t->Call_1;
                        assert(all[0] == below.formal() && all[1] == named_by.formal());
                        assert(says_term(all[0], xs[0]) && says_term(all[1], xs[1]));
                        lemma_get_gives(w, xs, false, here, so_far, name);
                    }
                }
            }
            i += 1;
        }
        proof! { assert(names.take(keys@.len() as int) =~= names); }
        made
    }
}
