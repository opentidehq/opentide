//! Arithmetic on two values, and their comparisons, as expressions lower to
//! them.
//!
//! What is proved: each term is worth, and each test holds, what the module
//! language says of the values its parts are worth, in every world and row. The
//! lemmas beside them say what that is for two values that are no lists.
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{function, reads_lists};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide, modulo, number, operand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_bool, lemma_pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, any as any_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quantor, Quotient, Whole};
use vstd::prelude::*;

use opentide_core::ByteSpan;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, compares, each, lemma_test, open_json, put_in, says, says_term,
};
use crate::placed::{put, term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_constant_worth, second, tells, there, true_when, worth};
use crate::words::{As, Elements, Truth};

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{ordered, same_number, same_text};
#[cfg(verus_keep_ghost)]
use super::{gives_out, lemma_one_one, lemma_read_call, lemma_two_values, read_as, single};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Sign;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions, and of the keys a call or a test has.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => { letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "call" "args" "lists" "field" "const" "missing" "result" "written" "at" "via"] };
}

verus! {

// ---- Arithmetic
/// The five operators.
#[derive(Clone, Copy)]
pub(in crate::cql) enum Sum {
    Add,
    Subtract,
    Multiply,
    Divide,
    Rest,
}

/// What an operator gives of two values, `floor` saying which way the remainder
/// of a negative number goes.
pub(in crate::cql) open spec fn worked(op: Sum, floor: bool, a: Value, b: Value) -> Value {
    match op {
        Sum::Add => arithmetic(Operation::Add, a, b),
        Sum::Subtract => arithmetic(Operation::Subtract, a, b),
        Sum::Multiply => arithmetic(Operation::Multiply, a, b),
        Sum::Divide => divide(a, b, Quotient::Real),
        Sum::Rest => modulo(
            a,
            b,
            if floor {
                Whole::Floor
            } else {
                Whole::Truncate
            },
        ),
    }
}

/// The function a call of one of them is read as, but for the remainder, whose
/// way is open.
spec fn function_of(op: Sum) -> means::Function {
    match op {
        Sum::Add => means::Function::Add,
        Sum::Subtract => means::Function::Subtract,
        Sum::Multiply => means::Function::Multiply,
        _ => means::Function::Divide { result: means::Choice::Set(Quotient::Real) },
    }
}

/// An operand with one element is that element.
proof fn lemma_worked_one(op: Sum, floor: bool, a: Value, b: Value)
    ensures
        worked(op, floor, one(a), one(b)) == worked(op, floor, a, b),
        !(single(a) && single(b)) ==> worked(op, floor, a, b) is Missing,
{
    lemma_one_one(a);
    lemma_one_one(b);
    assert(operand(one(a)) == operand(a));
    assert(operand(one(b)) == operand(b));
    assert(!single(a) ==> operand(a) is None);
    assert(!single(b) ==> operand(b) is None);
    match op {
        Sum::Add | Sum::Subtract | Sum::Multiply => {
            reveal(arithmetic);
        },
        Sum::Divide => {
            reveal(divide);
        },
        Sum::Rest => {
            reveal(modulo);
        },
    }
}

/// A call of the function of an operator gives what the operator does.
proof fn lemma_worked_value(e: Env, f: means::Function, op: Sum, floor: bool, a: Value, b: Value)
    requires
        op is Rest ==> (f matches means::Function::Modulo { result } && taken(e, result) == (
        if floor {
            Whole::Floor
        } else {
            Whole::Truncate
        })),
        !(op is Rest) ==> f == function_of(op),
    ensures
        gives_out(e, f, seq![a, b], worked(op, floor, a, b)),
{
    hide(arithmetic);
    hide(divide);
    hide(modulo);
    lemma_worked_one(op, floor, a, b);
    let out = worked(op, floor, a, b);
    assert forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        single(a) && single(b) && args == seq![one(a), one(b)] implies #[trigger] function(
        e,
        f,
        args,
        inner,
    ) == Ok::<Value, Stop>(out) by {
        reveal(function);
    }
    lemma_two_values(e, f, a, b, out);
}

/// Whether a draft is read as the function of an operator on these two, the
/// remainder going the way the open value says.
spec fn operates(
    j: formal::Json,
    op: Sum,
    x: formal::Json,
    y: formal::Json,
    why: Seq<char>,
) -> bool {
    forall|t: means::Term| #[trigger]
        says_term(j, t) ==> (t matches means::Term::Call(f, xs, false) && xs.len() == 2
            && says_term(x, xs[0]) && says_term(y, xs[1]) && (if op is Rest {
            f matches means::Function::Modulo { result } && forall|e: Env| #[trigger]
                taken(e, result) == if second(e, why) {
                    Whole::Floor
                } else {
                    Whole::Truncate
                }
        } else {
            f == function_of(op)
        }))
}

/// What such a draft is worth.
proof fn lemma_operated(
    w: World,
    j: formal::Json,
    op: Sum,
    x: formal::Json,
    y: formal::Json,
    why: Seq<char>,
    at: Scope,
    a: Value,
    b: Value,
)
    requires
        operates(j, op, x, y, why),
        read_as(w, x, at, a),
        read_as(w, y, at, b),
    ensures
        read_as(w, j, at, worked(op, second(w.env, why), a, b)),
{
    let out = worked(op, second(w.env, why), a, b);
    assert forall|t: means::Term| #[trigger] says_term(j, t) implies gives(w, t, at, out) by {
        let f = t->Call_0;
        let xs = t->Call_1;
        assert(gives(w, xs[0], at, a));
        assert(gives(w, xs[1], at, b));
        if op is Rest {
            let result = f->Modulo_result;
            assert(taken(w.env, result) == if second(w.env, why) {
                Whole::Floor
            } else {
                Whole::Truncate
            });
        }
        lemma_worked_value(w.env, f, op, second(w.env, why), a, b);
        let values = seq![a, b];
        assert forall|i: int| 0 <= i < xs.len() implies gives(
            w,
            #[trigger] xs[i],
            at,
            values[i],
        ) by {}
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            opentide_semantics::function::call(w.env, f, values, false, inner) == Ok::<Value, Stop>(
                out,
            ) by {}
        crate::called::lemma_call_gives(w, f, xs, at, values, out);
    }
}

/// What a call written by the name of an operator is read as, whatever else is
/// written of it that says nothing of its value.
proof fn lemma_operates(
    first: formal::Json,
    r: formal::Json,
    name: Seq<char>,
    op: Sum,
    x: formal::Json,
    y: formal::Json,
)
    requires
        !(op is Rest),
        name == match op {
            Sum::Add => "add"@,
            Sum::Subtract => "subtract"@,
            Sum::Multiply => "multiply"@,
            _ => "divide"@,
        },
        first == call_json(name, formal::Json::List(seq![x, y])),
        crate::called::calls(r, name, formal::Json::List(seq![x, y])),
        op is Divide ==> get(r, "result"@) == Some(formal::Json::Str("real"@)),
    ensures
        operates(r, op, x, y, Seq::empty()),
{
    let args = formal::Json::List(seq![x, y]);
    assert forall|t: means::Term| #[trigger] says_term(r, t) implies (t matches means::Term::Call(
        f,
        xs,
        false,
    ) && xs.len() == 2 && says_term(x, xs[0]) && says_term(y, xs[1]) && f == function_of(op)) by {
        names!();
        let deep = crate::called::lemma_called(r, name, args, t);
        reveal(form::function_form);
        if op is Divide {
            reveal(form::divide_form);
            letters!["real" "floor" "truncate"];
            assert("real"@.len() != "floor"@.len() && "real"@.len() != "truncate"@.len());
            lemma_word(Quotient::Real, formal::Json::Str("real"@));
        }
        assert(says_term(seq![x, y][0], t->Call_1[0]));
        assert(says_term(seq![x, y][1], t->Call_1[1]));
    }
}

/// The same of the remainder, with its way open.
proof fn lemma_rest_operates(
    first: formal::Json,
    r: formal::Json,
    x: formal::Json,
    y: formal::Json,
    why: Unknown,
)
    requires
        first == call_json("modulo"@, formal::Json::List(seq![x, y])),
        crate::called::calls(r, "modulo"@, formal::Json::List(seq![x, y])),
        get(r, "result"@) == Some(
            open_json(
                why,
                formal::Json::List(
                    seq![formal::Json::Str("truncate"@), formal::Json::Str("floor"@)],
                ),
            ),
        ),
    ensures
        operates(r, Sum::Rest, x, y, why.name()),
{
    let args = formal::Json::List(seq![x, y]);
    let option = open_json(
        why,
        formal::Json::List(seq![formal::Json::Str("truncate"@), formal::Json::Str("floor"@)]),
    );
    assert forall|t: means::Term| #[trigger] says_term(r, t) implies (t matches means::Term::Call(
        f,
        xs,
        false,
    ) && xs.len() == 2 && says_term(x, xs[0]) && says_term(y, xs[1]) && (
    f matches means::Function::Modulo { result } && forall|e: Env| #[trigger]
        taken(e, result) == if second(e, why.name()) {
            Whole::Floor
        } else {
            Whole::Truncate
        })) by {
        names!();
        let deep = crate::called::lemma_called(r, "modulo"@, args, t);
        reveal(form::function_form);
        reveal(form::modulo_form);
        lemma_open_whole(why, t->Call_0->Modulo_result);
        assert(says_term(seq![x, y][0], t->Call_1[0]));
        assert(says_term(seq![x, y][1], t->Call_1[1]));
    }
}

/// An option that is one of truncating and flooring is read as that.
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
    letters!["open" "id" "reason" "floor" "truncate" "any"];
    let a = formal::Json::Str("truncate"@);
    let b = formal::Json::Str("floor"@);
    let j = open_json(why, formal::Json::List(seq![a, b]));
    let all = j->Object_0;
    crate::made::lemma_absent(all);
    crate::made::lemma_there(all, 0);
    crate::made::lemma_there(all, 1);
    assert("truncate"@.len() != "floor"@.len());
    lemma_word(Whole::Truncate, a);
    lemma_word(Whole::Floor, b);
    let read = form::all_of(
        formal::Json::List(seq![a, b]),
        |v: formal::Json| form::word_of::<Whole>(v),
    );
    assert(read matches Some(s) && s =~= seq![Whole::Truncate, Whole::Floor]);
}

} // verus!
/// A call of an operator that has no open option, written as the query writes
/// it.
#[verus_spec(r =>
    requires
        !(op is Rest),
    ensures
        operates(r.formal(), op, a.formal(), b.formal(), Seq::empty()),
)]
fn operation(s: &Session<'_>, op: Sum, a: Term, b: Term, written: &str, at: ByteSpan) -> Term {
    proof_decl! { let ghost (x, y) = (a.formal(), b.formal()); }
    let name = match op {
        Sum::Add => "add",
        Sum::Subtract => "subtract",
        Sum::Multiply => "multiply",
        _ => "divide",
    };
    let args = vec![a, b];
    proof_decl! { let ghost of = args@; }
    let call = Term::call(name, args);
    proof_decl! { let ghost first = call.formal(); }
    let call = call.written(written);
    proof_decl! { let ghost second = call.formal(); }
    let call = if matches!(op, Sum::Divide) {
        call.with("result", "real")
    } else {
        call
    };
    proof_decl! { let ghost third = call.formal(); }
    let r = term(s, call, at);
    proof! {
        names!();
        assert(each(of)->List_0 =~= seq![x, y]);
        let args = formal::Json::List(seq![x, y]);
        assert(first == call_json(name@, args));
        crate::called::lemma_calls(name@, args);
        assert(crate::called::calls(second, name@, args));
        if op is Divide {
            crate::called::lemma_option(second, name@, args, "result"@, formal::Json::Str("real"@), third);
        }
        assert(crate::called::calls(third, name@, args));
        lemma_operates(first, third, name@, op, x, y);
        assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies says_term(third, t) by {}
    }
    r
}

/// `a + b`, `a - b`, `a * b` or `a / b`: the operator on what the two are
/// worth, as they are. It is missing where one is no number.
#[verus_spec(r =>
    requires
        !(op is Rest),
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u)
                ==> worth(w, r, here, worked(op, false, v, u)),
)]
pub(in crate::cql) fn calculated(
    s: &Session<'_>,
    op: Sum,
    a: Term,
    b: Term,
    written: &str,
    at: ByteSpan,
) -> Term {
    proof_decl! { let ghost (left, right) = (a, b); }
    let r = operation(s, op, a, b, written, at);
    proof! {
        assert forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, left, here, v), worth(w, right, here, u)]
            worth(w, left, here, v) && worth(w, right, here, u)
                implies worth(w, r, here, worked(op, false, v, u)) by {
            assert(read_as(w, left.formal(), here, v));
            assert(read_as(w, right.formal(), here, u));
            lemma_operated(w, r.formal(), op, left.formal(), right.formal(), Seq::empty(), here, v, u);
            assert(worked(op, second(w.env, Seq::empty()), v, u) == worked(op, false, v, u));
        }
    }
    r
}

/// `a % b`, the sign of a negative one going the way `why` says.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u)
                ==> worth(w, r, here, worked(Sum::Rest, second(w.env, why.name()), v, u)),
)]
pub(in crate::cql) fn remainder(
    s: &Session<'_>,
    a: Term,
    b: Term,
    why: &Unknown,
    written: &str,
    at: ByteSpan,
) -> Term {
    proof_decl! { let ghost (left, right) = (a, b); }
    proof_decl! { let ghost (x, y) = (a.formal(), b.formal()); }
    let args = vec![a, b];
    proof_decl! { let ghost of = args@; }
    let call = Term::call("modulo", args);
    proof_decl! { let ghost first = call.formal(); }
    let call = call.written(written);
    proof_decl! { let ghost second_ = call.formal(); }
    let either = Choice::open(why, "truncate", "floor");
    proof_decl! { let ghost option = either.formal(); }
    let call = call.with("result", either);
    proof_decl! { let ghost third = call.formal(); }
    let r = term(s, call, at);
    proof! {
        names!();
        assert(each(of)->List_0 =~= seq![x, y]);
        let args = formal::Json::List(seq![x, y]);
        assert(first == call_json("modulo"@, args));
        crate::called::lemma_calls("modulo"@, args);
        assert(crate::called::calls(second_, "modulo"@, args));
        crate::called::lemma_option(second_, "modulo"@, args, "result"@, option, third);
        assert(option == open_json(
            *why,
            formal::Json::List(seq![formal::Json::Str("truncate"@), formal::Json::Str("floor"@)]),
        ));
        lemma_rest_operates(first, third, x, y, *why);
        assert forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, left, here, v), worth(w, right, here, u)]
            worth(w, left, here, v) && worth(w, right, here, u)
                implies worth(w, r, here, worked(Sum::Rest, second(w.env, why.name()), v, u)) by {
            assert(read_as(w, x, here, v));
            assert(read_as(w, y, here, u));
            lemma_operated(w, third, Sum::Rest, x, y, why.name(), here, v, u);
            assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(
                w,
                t,
                here,
                worked(Sum::Rest, second(w.env, why.name()), v, u),
            ) by {
                assert(says_term(third, t));
            }
        }
    }
    r
}

/// `-a`: nothing less the value.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, value, here, v)
                ==> worth(w, r, here, worked(Sum::Subtract, false, Value::Int(0), v)),
)]
pub(in crate::cql) fn negated(s: &Session<'_>, value: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost (given, x) = (value, value.formal()); }
    let zero = Term::constant(Constant::Int(0));
    proof_decl! { let ghost constant = zero; }
    let zero = term(s, zero, at);
    proof_decl! { let ghost (placed, z) = (zero, zero.formal()); }
    let args = vec![zero, value];
    proof_decl! { let ghost of = args@; }
    let r = Term::call("subtract", args);
    proof! {
        names!();
        assert(each(of)->List_0 =~= seq![z, x]);
        let args = formal::Json::List(seq![z, x]);
        assert(r.formal() == call_json("subtract"@, args));
        crate::called::lemma_calls("subtract"@, args);
        lemma_operates(r.formal(), r.formal(), "subtract"@, Sum::Subtract, z, x);
        assert forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, given, here, v)
                implies worth(w, r, here, worked(Sum::Subtract, false, Value::Int(0), v)) by {
            lemma_constant_worth(w, Constant::Int(0), constant, here);
            assert(worth(w, placed, here, Value::Int(0)));
            assert(read_as(w, z, here, Value::Int(0)));
            assert(read_as(w, x, here, v));
            lemma_operated(w, r.formal(), Sum::Subtract, z, x, Seq::empty(), here, Value::Int(0), v);
        }
    }
    r
}

verus! {

// ---- Comparisons
/// The test of the module language that a comparison of two numbers is, with
/// what it gives when it is undecided: of one value with one other, a list of
/// several being none. [`compare`] reads neither `test` nor `values`.
pub(in crate::cql) open spec fn number_test(
    op: means::Op,
    convert: As,
    negated: bool,
    missing: Said,
) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op,
        values: Seq::empty(),
        matches: means::Choice::Set(Quantor::Any),
        case: means::Choice::Set(opentide_semantics::words::Case::Exact),
        convert: Some(means::Choice::Set(convert)),
        elements: means::Choice::Set(opentide_semantics::words::Elements::Single),
        negated: means::Choice::Set(negated),
        missing: means::Choice::Set(missing),
        both_missing: means::Choice::Set(missing),
    }
}

/// A value as such a test reads it: a list of several is no value.
pub(in crate::cql) open spec fn single_of(v: Value) -> Value {
    if one(v) is List {
        Value::Missing
    } else {
        one(v)
    }
}

/// What such a test says of two values.
pub(in crate::cql) open spec fn two_compared(w: World, p: means::Test, a: Value, b: Value) -> Said {
    let out = compare(w.env, w.module.tokenizers, p, single_of(a), single_of(b));
    if out is Unknown {
        taken(w.env, p.missing)
    } else if taken(w.env, p.negated) {
        opentide_semantics::truth::not(out)
    } else {
        out
    }
}

/// The value of a truth value: missing where it is unknown.
pub(in crate::cql) open spec fn said_value(of: Said) -> Value {
    match of {
        Said::True => Value::Bool(true),
        Said::False => Value::Bool(false),
        Said::Unknown => Value::Missing,
    }
}

/// The operator of an order.
pub(in crate::cql) open spec fn order_op(sign: Sign) -> means::Op {
    match sign {
        Sign::Lt => means::Op::Lt,
        Sign::Le => means::Op::Le,
        Sign::Gt => means::Op::Gt,
        _ => means::Op::Ge,
    }
}

/// A value as an order reads it: a boolean is 1 or 0.
pub(in crate::cql) open spec fn counted_bool(v: Value) -> Value {
    match one(v) {
        Value::Bool(b) => Value::Int(
            if b {
                1
            } else {
                0
            },
        ),
        _ => v,
    }
}

/// Whether two values are numbers that are equal, or, where one reads as none,
/// texts that are.
pub(in crate::cql) open spec fn number_or_text(a: Value, b: Value) -> bool {
    if number(a) is Some && number(b) is Some {
        same_number(a, b)
    } else {
        same_text(a, b)
    }
}

/// A test of one value with one other says what [`two_compared`] does.
proof fn lemma_single(w: World, p: means::Test, a: Value, b: Value)
    requires
        p.matches == means::Choice::Set(Quantor::Any),
        p.elements == means::Choice::Set(opentide_semantics::words::Elements::Single),
        p.both_missing == p.missing,
    ensures
        test(w.env, w.module.tokenizers, p, a, seq![b]) == two_compared(w, p, a, b),
{
    let values = seq![b];
    let against = compared_with(values, opentide_semantics::words::Elements::Single);
    let other = if one(b) is List {
        Value::Missing
    } else {
        b
    };
    assert(against =~= seq![other]);
    lemma_one_one(a);
    lemma_one_one(b);
    let t = single_of(a);
    let each = against.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, t, v));
    assert(compare(w.env, w.module.tokenizers, p, t, other) == compare(
        w.env,
        w.module.tokenizers,
        p,
        t,
        single_of(b),
    )) by {
        lemma_compare_one(w, p, t, b);
    }
    assert(each =~= seq![compare(w.env, w.module.tokenizers, p, t, other)]);
    lemma_any_of_one(compare(w.env, w.module.tokenizers, p, t, other));
    assert(against[0] == other);
    assert(one(a) is Missing && (exists|i: int|
        0 <= i < against.len() && (#[trigger] against[i]) is Missing) ==> single_of(a) is Missing);
    if single_of(a) is Missing {
        assert(compare(w.env, w.module.tokenizers, p, t, other) is Unknown) by {
            reveal(compare);
        }
    }
    reveal(test);
}

proof fn lemma_compare_one(w: World, p: means::Test, a: Value, b: Value)
    ensures
        compare(w.env, w.module.tokenizers, p, a, one(b)) == compare(
            w.env,
            w.module.tokenizers,
            p,
            a,
            b,
        ),
{
    lemma_one_one(b);
}

proof fn lemma_any_of_one(t: Said)
    ensures
        any_of(seq![t]) == t,
{
    let of = seq![t];
    assert(of[0] == t);
}

/// An order of two values says what [`ordered`] does, a boolean being 1 or 0:
/// true or false of two numbers, else undecided.
pub(in crate::cql) proof fn lemma_order_of_two(
    w: World,
    sign: Sign,
    missing: Said,
    a: Value,
    b: Value,
)
    requires
        sign is Lt || sign is Le || sign is Gt || sign is Ge,
    ensures
        ({
            let said = two_compared(
                w,
                number_test(order_op(sign), As::Number, false, missing),
                a,
                b,
            );
            let meant = ordered(sign, counted_bool(a), counted_bool(b));
            &&& meant is Bool ==> said == opentide_semantics::test::said(meant == Value::Bool(true))
            &&& meant is Missing ==> said == missing
        }),
{
    lemma_one_one(a);
    lemma_one_one(b);
    reveal(compare);
}

/// An equality of two values: numbers where both read as numbers, else texts.
/// Where a side is missing or a list it is undecided.
pub(in crate::cql) proof fn lemma_equality_of_two(
    w: World,
    negated: bool,
    missing: Said,
    a: Value,
    b: Value,
)
    ensures
        two_compared(w, number_test(means::Op::Eq, As::Auto, negated, missing), a, b) == if there(
            single_of(a),
        ) && there(single_of(b)) {
            opentide_semantics::test::said(number_or_text(a, b) != negated)
        } else {
            missing
        },
{
    hide(number);
    hide(as_text);
    let p = number_test(means::Op::Eq, As::Auto, negated, missing);
    let (x, y) = (single_of(a), single_of(b));
    lemma_one_one(a);
    lemma_one_one(b);
    assert(one(x) == x && one(y) == y);
    lemma_read_as_one(a, x);
    lemma_read_as_one(b, y);
    reveal(compare);
    if there(x) && there(y) {
        let (m, n) = (number(x), number(y));
        if m is Some && n is Some {
            assert(compare(w.env, w.module.tokenizers, p, x, y) == opentide_semantics::test::said(
                opentide_semantics::value::key(m->0) == opentide_semantics::value::key(n->0),
            ));
        } else {
            assert(as_text(x) is Some && as_text(y) is Some);
            assert(compare(w.env, w.module.tokenizers, p, x, y) == opentide_semantics::test::said(
                as_text(x)->0 == as_text(y)->0,
            )) by {
                lemma_text_keys(as_text(x)->0, as_text(y)->0);
            }
        }
    }
}

/// What a value of one reads as, and that a number is one.
proof fn lemma_read_as_one(a: Value, x: Value)
    requires
        x == single_of(a),
        one(x) == x,
    ensures
        there(x) ==> number(x) == number(a) && as_text(x) == as_text(a) && as_text(x) is Some,
        number(x) matches Some(n) ==> n is Int || n is Real,
{
    reveal(number);
    reveal(as_text);
}

/// Two texts have one key exactly when they are one text.
proof fn lemma_text_keys(s: opentide_semantics::value::Text, t: opentide_semantics::value::Text)
    ensures
        (opentide_semantics::value::key(
            opentide_semantics::test::folded(opentide_semantics::words::Case::Exact, Value::Str(s)),
        ) == opentide_semantics::value::key(
            opentide_semantics::test::folded(opentide_semantics::words::Case::Exact, Value::Str(t)),
        )) == (s == t),
{
}

/// Whether a predicate is read as this test of the two.
spec fn tests_two(j: formal::Json, x: formal::Json, y: formal::Json, p: means::Test) -> bool {
    forall|q: means::Predicate| #[trigger]
        says(j, q) ==> (q matches means::Predicate::Test(t) && says_term(x, t.test)
            && t.values.len() == 1 && says_term(y, t.values[0]) && (forall|
            w: World,
            a: Value,
            b: Value,
        | #[trigger]
            test(w.env, w.module.tokenizers, t, a, seq![b]) == two_compared(w, p, a, b)))
}

/// What such a test tells.
proof fn lemma_tested(
    w: World,
    q: means::Predicate,
    x: formal::Json,
    y: formal::Json,
    p: means::Test,
    at: Scope,
    a: Value,
    b: Value,
)
    requires
        q matches means::Predicate::Test(t) && says_term(x, t.test) && t.values.len() == 1
            && says_term(y, t.values[0]) && test(w.env, w.module.tokenizers, t, a, seq![b])
            == two_compared(w, p, a, b),
        read_as(w, x, at, a),
        read_as(w, y, at, b),
    ensures
        forall|here: Scope| #[trigger]
            alike(here, at) ==> opentide_semantics::meaning::pred(w, q, here) == Ok::<Said, Stop>(
                two_compared(w, p, a, b),
            ),
{
    let t = q->Test_0;
    reveal(gives);
    assert(gives(w, t.test, at, a));
    assert(gives(w, t.values[0], at, b));
    assert forall|here: Scope| #[trigger] alike(here, at) implies opentide_semantics::meaning::pred(
        w,
        q,
        here,
    ) == Ok::<Said, Stop>(two_compared(w, p, a, b)) by {
        lemma_pred(w, q, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1).part(0), at));
        let values = opentide_semantics::env::each(
            t.values.len(),
            opentide_semantics::spelled::nth_term(w, t.values, here.part(1)),
        );
        crate::told::lemma_each(
            t.values.len(),
            opentide_semantics::spelled::nth_term(w, t.values, here.part(1)),
        );
        assert(values is Ok);
        assert(values->Ok_0 =~= seq![b]);
    }
}

} // verus!
/// The test of an order of two numbers, or of their equality, undecided
/// being what `missing` says.
#[verus_spec(r =>
    requires
        op is Lt || op is Le || op is Gt || op is Ge || op == Op::Eq(None),
        negated ==> op == Op::Eq(None),
    ensures
        tests_two(r.formal(), a.formal(), b.formal(), number_test(
            meant_op(op),
            if op == Op::Eq(None) { As::Auto } else { As::Number },
            negated,
            said_of(missing),
        )),
)]
fn comparison(
    s: &Session<'_>,
    op: Op,
    a: Term,
    b: Term,
    negated: bool,
    missing: Truth,
    written: &str,
    at: ByteSpan,
) -> Predicate {
    proof_decl! { let ghost (x, y) = (a.formal(), b.formal()); }
    let convert = if matches!(op, Op::Eq(_)) {
        As::Auto
    } else {
        As::Number
    };
    let values = vec![b];
    proof_decl! { let ghost of = values@; }
    let tested = Predicate::test(a, op, values, missing);
    proof_decl! { let ghost first = tested.formal(); }
    let tested = tested.converted(convert);
    proof_decl! { let ghost second = tested.formal(); }
    let tested = tested.elements(Elements::Single);
    proof_decl! { let ghost mid = tested.formal(); }
    let tested = if negated { tested.negated() } else { tested };
    proof_decl! { let ghost third = tested.formal(); }
    let tested = tested.written(written);
    proof_decl! { let ghost fourth = tested.formal(); }
    let r = put(s, tested, at);
    proof! {
        assert(each(of)->List_0 =~= seq![y]);
        assert(compares(first, x, op, formal::Json::List(seq![y]), missing.formal()));
        assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies (q matches means::Predicate::Test(t)
            && says_term(x, t.test) && t.values.len() == 1 && says_term(y, t.values[0]) && (forall|w: World, a: Value, b: Value|
            #[trigger] test(w.env, w.module.tokenizers, t, a, seq![b]) == two_compared(w, number_test(
                meant_op(op),
                if op == Op::Eq(None) { As::Auto } else { As::Number },
                negated,
                said_of(missing),
            ), a, b))) by {
            assert(says(fourth, q));
            lemma_read_comparison(first, second, mid, third, fourth, x, y, op, convert, negated, missing, q);
        }
    }
    r
}

verus! {

/// The operator of the module language that `op` is written as.
pub(in crate::cql) open spec fn meant_op(op: Op) -> means::Op {
    match op {
        Op::Lt => means::Op::Lt,
        Op::Le => means::Op::Le,
        Op::Gt => means::Op::Gt,
        Op::Ge => means::Op::Ge,
        _ => means::Op::Eq,
    }
}

pub(in crate::cql) open spec fn said_of(t: Truth) -> Said {
    match t {
        Truth::True => Said::True,
        Truth::False => Said::False,
        Truth::Unknown => Said::Unknown,
    }
}

/// What a draft of such a test is read as.
proof fn lemma_read_comparison(
    first: formal::Json,
    second: formal::Json,
    mid: formal::Json,
    third: formal::Json,
    fourth: formal::Json,
    x: formal::Json,
    y: formal::Json,
    op: Op,
    convert: As,
    negated: bool,
    missing: Truth,
    q: means::Predicate,
)
    requires
        op is Lt || op is Le || op is Gt || op is Ge || op == Op::Eq(None),
        convert == if op == Op::Eq(None) {
            As::Auto
        } else {
            As::Number
        },
        compares(first, x, op, formal::Json::List(seq![y]), missing.formal()),
        put_in(first, "as"@, convert.formal(), second),
        put_in(second, "elements"@, opentide_semantics::words::Elements::Single.formal(), mid),
        negated ==> put_in(mid, "negated"@, formal::Json::Bool(true), third),
        !negated ==> third == mid,
        crate::made::dressed(fourth, third),
        says(fourth, q),
    ensures
        q matches means::Predicate::Test(t) && says_term(x, t.test) && t.values.len() == 1
            && says_term(y, t.values[0]) && (forall|w: World, a: Value, b: Value| #[trigger]
            test(w.env, w.module.tokenizers, t, a, seq![b]) == two_compared(
                w,
                number_test(meant_op(op), convert, negated, said_of(missing)),
                a,
                b,
            )),
{
    letters!["as" "negated" "match" "elements" "both_missing" "at" "via" "written" "from" "test" "op"
        "values" "missing" "case" "single"];
    crate::made::lemma_dressed(fourth, third, q);
    crate::made::lemma_plain_options(first, x, op, formal::Json::List(seq![y]), missing.formal());
    lemma_test(first, third, x, op, formal::Json::List(seq![y]), missing.formal(), q);
    let t = q->Test_0;
    let p = number_test(meant_op(op), convert, negated, said_of(missing));
    convert.lemma_reads();
    missing.lemma_reads();
    opentide_semantics::words::Elements::Single.lemma_reads();
    assert(t.convert == Some(means::Choice::Set(convert)));
    assert(t.negated == means::Choice::Set(negated));
    assert(t.missing == means::Choice::Set(said_of(missing)));
    assert(t.both_missing == t.missing);
    assert(t.matches == p.matches);
    assert(t.elements == p.elements);
    assert(t.case == p.case);
    assert(t.op == p.op);
    assert(t.values.len() == 1);
    assert(says_term(seq![y][0], t.values[0]));
    assert forall|w: World, a: Value, b: Value| #[trigger]
        test(w.env, w.module.tokenizers, t, a, seq![b]) == two_compared(w, p, a, b) by {
        lemma_single(w, t, a, b);
        assert(compare(w.env, w.module.tokenizers, t, single_of(a), single_of(b)) == compare(
            w.env,
            w.module.tokenizers,
            p,
            single_of(a),
            single_of(b),
        )) by {
            reveal(compare);
        }
    }
}

} // verus!
/// `a < b`, `a <= b`, `a > b` or `a >= b` as a condition: it does not hold
/// where a side is missing or no number. See [`lemma_order_of_scalars`].
#[verus_spec(r =>
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u) ==> true_when(
                w,
                r,
                here,
                two_compared(w, number_test(meant_op(op), As::Number, false, Said::False), v, u)
                    is True,
            ),
)]
pub(in crate::cql) fn order_test(
    s: &Session<'_>,
    op: Op,
    a: Term,
    b: Term,
    written: &str,
    at: ByteSpan,
) -> Predicate {
    proof_decl! { let ghost (left, right) = (a, b); }
    let r = comparison(s, op, a, b, false, Truth::False, written, at);
    proof! {
        lemma_told(r, left, right, number_test(meant_op(op), As::Number, false, Said::False));
    }
    r
}

/// `a == b`, or `a != b` when `negated`, of two numbers, as a condition: it
/// does not hold where a side is missing. See [`lemma_equality_of_scalars`].
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u) ==> true_when(
                w,
                r,
                here,
                two_compared(w, number_test(means::Op::Eq, As::Auto, negated, Said::False), v, u)
                    is True,
            ),
)]
pub(in crate::cql) fn equality_test(
    s: &Session<'_>,
    a: Term,
    b: Term,
    negated: bool,
    written: &str,
    at: ByteSpan,
) -> Predicate {
    proof_decl! { let ghost (left, right) = (a, b); }
    let r = comparison(s, Op::Eq(None), a, b, negated, Truth::False, written, at);
    proof! {
        lemma_told(r, left, right, number_test(means::Op::Eq, As::Auto, negated, Said::False));
    }
    r
}

/// The same order as a value: missing where a side is missing or no number.
#[verus_spec(r =>
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u) ==> worth(
                w,
                r,
                here,
                said_value(
                    two_compared(
                        w,
                        number_test(meant_op(op), As::Number, false, Said::Unknown),
                        v,
                        u,
                    ),
                ),
            ),
)]
pub(in crate::cql) fn order_value(
    s: &Session<'_>,
    op: Op,
    a: Term,
    b: Term,
    written: &str,
    at: ByteSpan,
) -> Term {
    proof_decl! { let ghost (left, right) = (a, b); }
    let test = comparison(s, op, a, b, false, Truth::Unknown, written, at);
    proof_decl! { let ghost of = test; }
    let r = Term::bool(test);
    proof! {
        lemma_valued(r, of, left, right, number_test(meant_op(op), As::Number, false, Said::Unknown));
    }
    r
}

/// The same equality as a value: missing where a side is missing.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u) ==> worth(
                w,
                r,
                here,
                said_value(
                    two_compared(
                        w,
                        number_test(means::Op::Eq, As::Auto, negated, Said::Unknown),
                        v,
                        u,
                    ),
                ),
            ),
)]
pub(in crate::cql) fn equality_value(
    s: &Session<'_>,
    a: Term,
    b: Term,
    negated: bool,
    written: &str,
    at: ByteSpan,
) -> Term {
    proof_decl! { let ghost (left, right) = (a, b); }
    let test = comparison(s, Op::Eq(None), a, b, negated, Truth::Unknown, written, at);
    proof_decl! { let ghost of = test; }
    let r = Term::bool(test);
    proof! {
        let p = number_test(means::Op::Eq, As::Auto, negated, Said::Unknown);
        assert(meant_op(Op::Eq(None)) == means::Op::Eq && said_of(Truth::Unknown) == Said::Unknown);
        assert(tests_two(of.formal(), left.formal(), right.formal(), p));
        lemma_valued(r, of, left, right, p);
    }
    r
}

verus! {

/// A test of two that says nothing of where it stands holds as the values say.
proof fn lemma_told(r: Predicate, a: Term, b: Term, p: means::Test)
    requires
        tests_two(r.formal(), a.formal(), b.formal(), p),
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u) ==> true_when(
                w,
                r,
                here,
                two_compared(w, p, v, u) is True,
            ),
{
    assert forall|w: World, here: Scope, v: Value, u: Value|
        #![trigger worth(w, a, here, v), worth(w, b, here, u)]
        worth(w, a, here, v) && worth(w, b, here, u) implies true_when(
        w,
        r,
        here,
        two_compared(w, p, v, u) is True,
    ) by {
        assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies tells(
            w,
            q,
            here,
            two_compared(w, p, v, u) is True,
        ) by {
            assert(read_as(w, a.formal(), here, v));
            assert(read_as(w, b.formal(), here, u));
            lemma_tested(w, q, a.formal(), b.formal(), p, here, v, u);
            reveal(tells);
        }
    }
}

/// And as a value.
proof fn lemma_valued(r: Term, of: Predicate, a: Term, b: Term, p: means::Test)
    requires
        tests_two(of.formal(), a.formal(), b.formal(), p),
        forall|t: means::Term| #[trigger]
            says_term(r.formal(), t) ==> (t matches means::Term::Bool(q) && says(of.formal(), *q)),
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, a, here, v), worth(w, b, here, u)]
            worth(w, a, here, v) && worth(w, b, here, u) ==> worth(
                w,
                r,
                here,
                said_value(two_compared(w, p, v, u)),
            ),
{
    assert forall|w: World, here: Scope, v: Value, u: Value|
        #![trigger worth(w, a, here, v), worth(w, b, here, u)]
        worth(w, a, here, v) && worth(w, b, here, u) implies worth(
        w,
        r,
        here,
        said_value(two_compared(w, p, v, u)),
    ) by {
        let out = said_value(two_compared(w, p, v, u));
        assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(
            w,
            t,
            here,
            out,
        ) by {
            let q = *t->Bool_0;
            assert(read_as(w, a.formal(), here, v));
            assert(read_as(w, b.formal(), here, u));
            lemma_tested(w, q, a.formal(), b.formal(), p, here, v, u);
            reveal(gives);
            assert forall|s: Scope| #[trigger] alike(s, here) implies (
            opentide_semantics::meaning::term(w, t, s) matches Ok(x) && x == out) by {
                lemma_bool(w, t->Bool_0, s);
            }
        }
    }
}

} // verus!
