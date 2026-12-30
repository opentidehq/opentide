//! What a script computes of texts: `substring`, `indexOf` and `between`.
//!
//! What the group of a pattern made of a query's texts holds is the engine's
//! (`captured`), and so is the lower case of such a text (`lower_of`).

#[cfg(verus_keep_ghost)]
use super::script::{
    lemma_length_out, lemma_operator_made, lemma_operator_out, lemma_plain_with,
    lemma_two_to_positive, length_value, operated, sides_sought, sought, text_written,
    utf16_length,
};
use super::script::{place, utf16, whole};
use super::scripted::in_lower_case;
#[cfg(verus_keep_ghost)]
use super::scripted::lemma_lowered_worth;
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    compared_in_script, counted, first_at, found_between, from_end, last_at, lowered_where,
    placed_at, slice_value, sliced, units,
};
use crate::eql::value::{Literal, literally};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, put_in, says_function, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{Case, Dialect};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{coalesce_form, function_form, substring_form};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{between, length};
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
use opentide_semantics::text::{find, fits, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit;
use vstd::prelude::*;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// What the meaning says ------------------------------------------------------
/// `substring` of a value.
pub(super) open spec fn sliced_value(v: Value, from: int, to: Option<int>) -> Value {
    match as_text(v) {
        Some(s) => slice_value(s, from, to),
        None => Value::Missing,
    }
}

/// `indexOf` of a value.
pub(super) open spec fn found_value(v: Value, what: Seq<char>, from: int, folded: bool) -> Value {
    match as_text(v) {
        Some(s) => placed_at(lowered_where(folded, s), lowered_where(folded, what), from),
        None => Value::Missing,
    }
}

/// `between` of a value.
pub(super) open spec fn between_value(
    v: Value,
    sides: (Seq<char>, Seq<char>, bool),
    folded: bool,
) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(found_between(s, sides.0, sides.1, sides.2, folded)),
        None => Value::Missing,
    }
}

// What the module computes ----------------------------------------------------
/// The `substring` of a module: from a place, counted in UTF-16 units.
spec fn substring_utf16() -> means::Function {
    means::Function::Substring { unit: means::Choice::Set(TextUnit::Utf16) }
}

/// What it gives from a place for so many units.
spec fn run_of(v: Value, start: int, count: Value) -> Value {
    match (as_text(v), count) {
        (Some(s), Value::Int(n)) => Value::Str(between(s, TextUnit::Utf16, start, start + n)),
        _ => Value::Missing,
    }
}

/// A number as a module holds one: there may be none.
spec fn counts(n: Value) -> bool {
    n is Missing || (n matches Value::Int(x) && fits(x))
}

proof fn lemma_number(n: int)
    requires
        fits(n),
    ensures
        opentide_semantics::number::whole(Value::Int(n)) == Some(n),
{
    reveal_with_fuel(one, 2);
}

#[verifier::rlimit(20)]
proof fn lemma_substring_function(
    e: Env,
    v: Value,
    start: int,
    n: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        fits(start),
        fits(n),
        !(v is Missing),
        !(v is List),
    ensures
        opentide_semantics::function::function(
            e,
            substring_utf16(),
            seq![v, Value::Int(start), Value::Int(n)],
            inner,
        ) == Ok::<Value, Stop>(run_of(v, start, Value::Int(n))),
{
    hide(one);
    hide(between);
    hide(length);
    lemma_number(start);
    lemma_number(n);
    assert(as_text(v) is Some) by {
        reveal(one);
    }
    reveal(opentide_semantics::function::function);
}

proof fn lemma_substring_out(e: Env, v: Value, start: int, count: Value)
    requires
        fits(start),
        counts(count),
    ensures
        comes_out(e, substring_utf16(), seq![v, Value::Int(start), count], run_of(v, start, count)),
{
    hide(run_of);
    reveal_with_fuel(one, 2);
    lemma_one_is_settled(v);
    let given = seq![v, Value::Int(start), count];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![one(v), Value::Int(start), count]);
    assert(one(v) is Missing || one(v) is List || count is Missing ==> run_of(v, start, count)
        == Value::Missing) by {
        reveal(run_of);
    }
    assert(run_of(one(v), start, count) == run_of(v, start, count)) by {
        reveal(run_of);
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(e, substring_utf16(), given, false, inner) == Ok::<
            Value,
            Stop,
        >(run_of(v, start, count)) by {
        reveal(opentide_semantics::function::call);
        if opentide_semantics::function::some_missing(args) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing;
            assert(i == 0 || i == 2);
        } else {
            assert(args[0] == one(v) && args[2] == count);
            if opentide_semantics::function::some_list(args, 0) {
                let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is List;
                assert(i == 0);
            } else {
                lemma_substring_function(e, one(v), start, count->Int_0, inner);
                assert(args =~= seq![one(v), Value::Int(start), Value::Int(count->Int_0)]);
            }
        }
    }
}

/// `greatest` of a number that may be none, and one that is there.
proof fn lemma_greatest_out(e: Env, a: Value, n: int)
    requires
        counts(a),
        fits(n),
    ensures
        comes_out(
            e,
            means::Function::Greatest,
            seq![a, Value::Int(n)],
            Value::Int(
                match a {
                    Value::Int(x) => if x >= n {
                        x
                    } else {
                        n
                    },
                    _ => n,
                },
            ),
        ),
{
    let out = Value::Int(
        match a {
            Value::Int(x) => if x >= n {
                x
            } else {
                n
            },
            _ => n,
        },
    );
    lemma_one_is_settled(a);
    lemma_one_is_settled(Value::Int(n));
    let given = seq![a, Value::Int(n)];
    let ones = given.map_values(|v: Value| one(v));
    assert(ones =~= given);
    let left = opentide_semantics::function::present(given);
    reveal_with_fuel(Seq::filter, 3);
    assert(given.drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Value>::empty());
    if a is Missing {
        assert(left =~= seq![Value::Int(n)]);
    } else {
        assert(left =~= given);
        assert(left.drop_last() =~= seq![a]);
        reveal_with_fuel(opentide_semantics::function::extreme, 3);
        let x = a->Int_0;
        let scale = opentide_semantics::value::two_to(1074);
        lemma_scaled_order(n, x);
    }
    assert(opentide_semantics::function::extreme(left, true) == out);
    assert(!opentide_semantics::function::some_list(left, 0));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(e, means::Function::Greatest, given, false, inner)
            == Ok::<Value, Stop>(out) by {
        reveal(opentide_semantics::function::call);
    }
}

/// Two whole numbers stand as their keys do.
proof fn lemma_scaled_order(a: int, b: int)
    ensures
        opentide_semantics::value::keys(
            opentide_semantics::value::key(Value::Int(a)),
            opentide_semantics::value::key(Value::Int(b)),
        ) is After <==> a > b,
{
    let scale = opentide_semantics::value::two_to(1074);
    lemma_two_to_positive(1074);
    assert(a * scale > b * scale <==> a > b) by (nonlinear_arith)
        requires
            scale > 0,
    ;
    assert(a * scale == b * scale <==> a == b) by (nonlinear_arith)
        requires
            scale > 0,
    ;
}

/// Nothing lies between a place and one that is not past it.
proof fn lemma_between_empty(s: Seq<char>, from: int, to: int)
    requires
        to <= from,
    ensures
        between(s, TextUnit::Utf16, from, to) == Seq::<char>::empty(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_between_empty(s.drop_last(), from, to);
    } else {
        assert(s =~= Seq::<char>::empty());
    }
}

/// Nothing lies after a text.
proof fn lemma_between_after(s: Seq<char>, from: int, to: int)
    requires
        from >= length(s, TextUnit::Utf16),
    ensures
        between(s, TextUnit::Utf16, from, to) == Seq::<char>::empty(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(length(s, TextUnit::Utf16) == length(s.drop_last(), TextUnit::Utf16)
            + opentide_semantics::function::unit_len(s.last(), TextUnit::Utf16));
        lemma_between_after(s.drop_last(), from, to);
    } else {
        assert(s =~= Seq::<char>::empty());
    }
}

/// An end past the text is its end.
proof fn lemma_between_past(s: Seq<char>, from: int, a: int, b: int)
    requires
        a >= length(s, TextUnit::Utf16),
        b >= length(s, TextUnit::Utf16),
    ensures
        between(s, TextUnit::Utf16, from, a) == between(s, TextUnit::Utf16, from, b),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(length(s, TextUnit::Utf16) == length(s.drop_last(), TextUnit::Utf16)
            + opentide_semantics::function::unit_len(s.last(), TextUnit::Utf16));
        lemma_between_past(s.drop_last(), from, a, b);
    }
}

/// `substring` with its unit.
proof fn lemma_substring_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("substring"@, each(args)),
        put_in(first.formal(), "unit"@, formal::Json::Str("utf16"@), r.formal()),
    ensures
        made_call(r, substring_utf16(), args),
        plainly(r.formal()),
{
    letters!["unit" "utf16" "field" "const" "call" "args" "lists" "row" "substring"];
    let v = formal::Json::Str("utf16"@);
    lemma_calls("substring"@, each(args));
    lemma_option(first.formal(), "substring"@, each(args), "unit"@, v, r.formal());
    lemma_plain_with(first.formal(), "substring"@, each(args), "unit"@, v, r.formal());
    lemma_word(TextUnit::Utf16, v);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == substring_utf16() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "substring"@, each(args), x);
        reveal(function_form);
        reveal(substring_form);
    }
}

/// A call of `greatest` is that function.
proof fn lemma_greatest_made(args: Seq<Term>, r: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("greatest"@, each(args)), f)),
    ensures
        made_call(r, means::Function::Greatest, args),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Greatest && terms_say(
        each(args),
        xs,
    )) by {
        letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args"];
        lemma_calls("greatest"@, each(args));
        reveal(says_function);
        reveal(function_form);
    }
}

} // verus!

/// The `substring` of a module.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        plainly(from.formal()),
        plainly(count.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, start: int, n: Value|
            #![trigger worth(w, *of, at, v), worth(w, from, at, Value::Int(start)), worth(w, count, at, n)]
            worth(w, *of, at, v) && worth(w, from, at, Value::Int(start)) && fits(start)
                && worth(w, count, at, n) && counts(n) ==> worth(w, r, at, run_of(v, start, n)),
)]
fn part(of: &Term, from: Term, count: Term) -> Term {
    proof_decl! { let ghost (was_from, was_count) = (from, count); }
    let args = vec![of.again(), from, count];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("substring", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("unit", "utf16");
    proof! {
        lemma_substring_made(before, r, given);
        assert forall|w: World, at: Scope, v: Value, start: int, n: Value|
            #![trigger worth(w, *of, at, v), worth(w, was_from, at, Value::Int(start)), worth(w, was_count, at, n)]
            worth(w, *of, at, v) && worth(w, was_from, at, Value::Int(start)) && fits(start)
                && worth(w, was_count, at, n) && counts(n) implies worth(w, r, at, run_of(v, start, n)) by {
            let values = seq![v, Value::Int(start), n];
            assert(given.len() == 3 && given[1] == was_from && given[2] == was_count);
            assert(worth(w, given[0], at, v));
            lemma_substring_out(w.env, v, start, n);
            lemma_call_worth(w, r, substring_utf16(), given, at, values, run_of(v, start, n));
        }
    }
    r
}

/// `length` of the text, in the units a script counts in.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) ==> worth(w, r, at, length_value(v)),
)]
fn length_of(of: &Term) -> Term {
    let given = of.again();
    proof_decl! { let ghost said = given; }
    let r = utf16(given);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) implies worth(w, r, at, length_value(v)) by {
            assert(worth(w, said, at, v));
            lemma_length_out(w.env, v);
            lemma_call_worth(w, r, utf16_length(), seq![said], at, seq![v], length_value(v));
        }
    }
    r
}

/// The larger of a number and 0, and 0 where there is none.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Value|
            #![trigger worth(w, of, at, a)]
            worth(w, of, at, a) && counts(a) ==> worth(
                w,
                r,
                at,
                Value::Int(
                    match a {
                        Value::Int(x) => if x >= 0 {
                            x
                        } else {
                            0
                        },
                        _ => 0,
                    },
                ),
            ),
)]
fn no_less_than_nought(of: Term) -> Term {
    let nought = whole(0);
    proof_decl! { let ghost (said, zero) = (of, nought); }
    let args = vec![of, nought];
    proof_decl! { let ghost given = args@; }
    let r = Term::call("greatest", args);
    proof! {
        lemma_greatest_made(given, r);
        assert forall|w: World, at: Scope, a: Value|
            #![trigger worth(w, said, at, a)]
            worth(w, said, at, a) && counts(a) implies worth(
            w,
            r,
            at,
            Value::Int(
                match a {
                    Value::Int(x) => if x >= 0 {
                        x
                    } else {
                        0
                    },
                    _ => 0,
                },
            ),
        ) by {
            assert(given.len() == 2 && given[0] == said && given[1] == zero);
            assert(worth(w, zero, at, Value::Int(0)));
            let out = Value::Int(
                match a {
                    Value::Int(x) => if x >= 0 {
                        x
                    } else {
                        0
                    },
                    _ => 0,
                },
            );
            lemma_greatest_out(w.env, a, 0);
            lemma_call_worth(w, r, means::Function::Greatest, given, at, seq![a, Value::Int(0)], out);
        }
    }
    r
}

/// A place a query writes, one before 0 counted from the end of the text.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        -0x8000_0000 <= n <= 0x7fff_ffff,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                r,
                at,
                Value::Int(from_end(n as int, counted_or_nought(v))),
            ),
)]
fn place_from(of: &Term, n: i64) -> Term {
    if n >= 0 {
        return whole(n);
    }
    let long = length_of(of);
    let back = whole(n);
    proof_decl! { let ghost (first, second) = (long, back); }
    let args = vec![long, back];
    proof_decl! { let ghost given = args@; }
    let from_the_end = Term::call("add", args);
    proof_decl! { let ghost sum = from_the_end; }
    let r = no_less_than_nought(from_the_end);
    proof! {
        reveal_strlit("add");
        lemma_operator_made("add"@, given, sum);
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            Value::Int(from_end(n as int, counted_or_nought(v))),
        ) by {
            let a = length_value(v);
            let b = Value::Int(n as int);
            assert(worth(w, first, at, a));
            assert(worth(w, second, at, b));
            let out = operated(w.env, means::Function::Add, a, b);
            lemma_sum(w.env, a, n as int);
            lemma_operator_out(w.env, means::Function::Add, a, b);
            assert(given.len() == 2 && given[0] == first && given[1] == second);
            lemma_call_worth(w, sum, means::Function::Add, given, at, seq![a, b], out);
            assert(worth(w, sum, at, out));
        }
    }
    r
}

verus! {

/// A sum of a number that may be none and one before 0.
proof fn lemma_sum(e: Env, a: Value, n: int)
    requires
        counts(a),
        a matches Value::Int(x) ==> x >= 0,
        -0x8000_0000 <= n < 0,
    ensures
        operated(e, means::Function::Add, a, Value::Int(n)) == match a {
            Value::Int(x) => Value::Int(x + n),
            _ => Value::Missing,
        },
{
}

/// The difference of two places.
proof fn lemma_difference(e: Env, a: Value, b: int)
    requires
        counts(a),
        a matches Value::Int(x) ==> x >= 0,
        0 <= b && fits(b),
    ensures
        operated(e, means::Function::Subtract, a, Value::Int(b)) == match a {
            Value::Int(x) => Value::Int(x - b),
            _ => Value::Missing,
        },
{
    assert((-1int) * b == -b);
}

/// What a substring of a module comes to is what the meaning cuts, from a place
/// to one before the end it has or to its end.
proof fn lemma_run_is_slice(v: Value, from: int, to: int, stop: Option<int>)
    requires
        as_text(v) is Some,
        0 <= from,
        stop matches Some(stop) ==> to == from_end(stop, counted_or_nought(v)),
        stop is None ==> to == counted_or_nought(v),
    ensures
        ({
            let s = as_text(v)->0;
            let count = if to - from >= 0 {
                to - from
            } else {
                0
            };
            between(s, TextUnit::Utf16, from, from + count) == if from >= to {
                Seq::empty()
            } else {
                between(s, TextUnit::Utf16, from, to)
            }
        }),
{
    let s = as_text(v)->0;
    if from >= to {
        lemma_between_empty(s, from, from);
    }
}

} // verus!

/// `substring`: a place before 0 counts from the end, and both are cut at the
/// ends.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        -0x8000_0000 <= from <= 0x7fff_ffff,
        to matches Some(to) ==> -0x8000_0000 <= to <= 0x7fff_ffff,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                r,
                at,
                sliced_value(
                    v,
                    from as int,
                    match to {
                        Some(to) => Some(to as int),
                        None => None,
                    },
                ),
            ),
)]
pub(super) fn cut(of: &Term, from: i64, to: Option<i64>) -> Term {
    if from >= 0 {
        match to {
            None => return rest_of(of, from),
            Some(to) if to >= 0 => return run(of, from, to),
            Some(_) => {}
        }
    }
    counted_cut(of, from, to)
}

/// From a place that is not before 0 to the end.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        0 <= from <= 0x7fff_ffff,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                r,
                at,
                sliced_value(v, from as int, None),
            ),
)]
fn rest_of(of: &Term, from: i64) -> Term {
    let start = whole(from);
    let long = length_of(of);
    proof_decl! { let ghost (first, second) = (start, long); }
    let r = part(of, start, long);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            sliced_value(v, from as int, None),
        ) by {
            let n = length_value(v);
            assert(worth(w, first, at, Value::Int(from as int)));
            assert(worth(w, second, at, n));
            lemma_length_counts(v);
            assert(worth(w, r, at, run_of(v, from as int, n)));
            lemma_rest(v, from as int);
        }
    }
    r
}

/// Between two places that are not before 0, which no length is counted for.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        0 <= from <= 0x7fff_ffff,
        0 <= to <= 0x7fff_ffff,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                r,
                at,
                sliced_value(v, from as int, Some(to as int)),
            ),
)]
fn run(of: &Term, from: i64, to: i64) -> Term {
    let start = whole(from);
    let many = if to > from { to - from } else { 0 };
    let count = whole(many);
    proof_decl! { let ghost (first, second) = (start, count); }
    let r = part(of, start, count);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            sliced_value(v, from as int, Some(to as int)),
        ) by {
            let n = Value::Int(many as int);
            assert(worth(w, first, at, Value::Int(from as int)));
            assert(worth(w, second, at, n));
            assert(worth(w, r, at, run_of(v, from as int, n)));
            if as_text(v) is Some {
                if from >= to {
                    lemma_between_empty(as_text(v)->0, from as int, from as int);
                } else {
                    assert(from + many == to);
                }
            }
        }
    }
    r
}

/// Where a place is before 0, or there is no end beside one that is: each place
/// is counted from the length.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        -0x8000_0000 <= from <= 0x7fff_ffff,
        to matches Some(to) ==> -0x8000_0000 <= to <= 0x7fff_ffff,
        from < 0 || (to matches Some(to) && to < 0),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                r,
                at,
                sliced_value(
                    v,
                    from as int,
                    match to {
                        Some(to) => Some(to as int),
                        None => None,
                    },
                ),
            ),
)]
fn counted_cut(of: &Term, from: i64, to: Option<i64>) -> Term {
    let end = match to {
        Some(to) => place_from(of, to),
        None => length_of(of),
    };
    let back = place_from(of, from);
    proof_decl! { let ghost (first, second) = (end, back); }
    let args = vec![end, back];
    proof_decl! { let ghost given = args@; }
    let difference = Term::call("subtract", args);
    proof_decl! { let ghost left = difference; }
    let many = no_less_than_nought(difference);
    let start = place_from(of, from);
    proof_decl! { let ghost (third, fourth) = (start, many); }
    let r = part(of, start, many);
    proof! {
        reveal_strlit("add");
        reveal_strlit("subtract");
        assert("subtract"@.len() == 8 && "add"@.len() == 3);
        lemma_operator_made("subtract"@, given, left);
        let stop = match to {
            Some(to) => Some(to as int),
            None => None,
        };
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            sliced_value(v, from as int, stop),
        ) by {
            let start_at = from_end(from as int, counted_or_nought(v));
            let a = match to {
                Some(to) => Value::Int(from_end(to as int, counted_or_nought(v))),
                None => length_value(v),
            };
            let b = Value::Int(start_at);
            assert(worth(w, first, at, a));
            assert(worth(w, second, at, b));
            lemma_length_counts(v);
            lemma_difference(w.env, a, start_at);
            let out = operated(w.env, means::Function::Subtract, a, b);
            lemma_operator_out(w.env, means::Function::Subtract, a, b);
            assert(given.len() == 2 && given[0] == first && given[1] == second);
            lemma_call_worth(w, left, means::Function::Subtract, given, at, seq![a, b], out);
            let n = Value::Int(
                match out {
                    Value::Int(x) => if x >= 0 {
                        x
                    } else {
                        0
                    },
                    _ => 0,
                },
            );
            assert(worth(w, left, at, out));
            assert(counts(out));
            assert(worth(w, fourth, at, n));
            assert(worth(w, third, at, b));
            assert(worth(w, r, at, run_of(v, start_at, n)));
            lemma_counted_cut(v, from as int, stop);
        }
    }
    r
}

verus! {

proof fn lemma_length_counts(v: Value)
    ensures
        counts(length_value(v)),
        length_value(v) matches Value::Int(x) ==> x == counted_or_nought(v) && x >= 0,
        as_text(v) is Some && length_value(v) is Missing ==> counted_or_nought(v) == 0 && !fits(
            length(as_text(v)->0, TextUnit::Utf16) as int,
        ),
        as_text(v) is Some && length_value(v) is Int ==> fits(
            length(as_text(v)->0, TextUnit::Utf16) as int,
        ),
        0 <= counted_or_nought(v) && fits(counted_or_nought(v)),
{
}

/// The rest of a text as a module takes it: from the place, so many units as the
/// whole text has.
proof fn lemma_rest(v: Value, from: int)
    requires
        0 <= from <= 0x7fff_ffff,
    ensures
        run_of(v, from, length_value(v)) == sliced_value(v, from, None),
{
    lemma_length_counts(v);
    if as_text(v) is Some {
        let s = as_text(v)->0;
        let long = length(s, TextUnit::Utf16) as int;
        if fits(long) {
            if from >= long {
                lemma_between_after(s, from, from + long);
            } else {
                lemma_between_past(s, from, from + long, long);
            }
        }
    }
}

/// What a module takes between two counted places is what the meaning cuts.
proof fn lemma_counted_cut(v: Value, from: int, stop: Option<int>)
    requires
        -0x8000_0000 <= from <= 0x7fff_ffff,
        stop matches Some(stop) ==> -0x8000_0000 <= stop <= 0x7fff_ffff,
        from < 0 || (stop matches Some(stop) && stop < 0),
    ensures
        ({
            let start = from_end(from, counted_or_nought(v));
            let end = match stop {
                Some(stop) => Value::Int(from_end(stop, counted_or_nought(v))),
                None => length_value(v),
            };
            let many = match end {
                Value::Int(e) => if e - start >= 0 {
                    e - start
                } else {
                    0
                },
                _ => 0,
            };
            run_of(v, start, Value::Int(many)) == sliced_value(v, from, stop)
        }),
{
    lemma_length_counts(v);
    if as_text(v) is Some {
        let s = as_text(v)->0;
        let start = from_end(from, counted_or_nought(v));
        let to = match stop {
            Some(stop) => from_end(stop, counted_or_nought(v)),
            None => counted_or_nought(v),
        };
        if start >= to {
            lemma_between_empty(s, start, start);
        }
        if stop is None && length_value(v) is Missing {
            lemma_between_empty(s, start, start);
        }
    }
}

} // verus!

verus! {

// What a group of a made pattern holds ----------------------------------------
/// The pattern made of a query's texts, and what its group is to hold.
pub(super) enum Held<'a> {
    /// What stands before the first of a text.
    Before(&'a str),
    /// The same, with that text.
    Through(&'a str),
    /// What stands between a first text and the next one, or with `true` the
    /// last.
    Between(&'a str, &'a str, bool),
}

/// What it holds of a text; none where the pattern is not found.
pub(super) open spec fn held_in(of: Held<'_>, s: Seq<char>) -> Option<Seq<char>> {
    match of {
        Held::Before(what) => match find(s, what@, 0) {
            Some(at) => Some(s.take(at as int)),
            None => None,
        },
        Held::Through(left) => match find(s, left@, 0) {
            Some(at) => Some(s.take((at + left@.len()) as int)),
            None => None,
        },
        Held::Between(left, right, greedy) => match find(s, left@, 0) {
            Some(at) => {
                let start = at + left@.len();
                let stop = if greedy {
                    last_at(s, right@, s.len())
                } else {
                    find(s, right@, start)
                };
                match stop {
                    Some(stop) if stop >= start => Some(s.subrange(start as int, stop as int)),
                    _ => None,
                }
            },
            None => None,
        },
    }
}

/// The value of its capture: with `empty`, the empty text where the pattern is
/// not found.
pub(super) open spec fn group_value(of: Held<'_>, empty: bool, v: Value) -> Value {
    match as_text(v) {
        Some(s) => match held_in(of, s) {
            Some(t) => Value::Str(t),
            None => if empty {
                Value::Str(Seq::empty())
            } else {
                Value::Missing
            },
        },
        None => Value::Missing,
    }
}

} // verus!

/// A capture of a pattern that the texts of a query are written into.
// unproved(library): which text the group of such a pattern holds is what the
// engine of regular expressions finds; `literally` writes each text so that it
// matches itself alone.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v)]
            admits(w.module, w.env) && worth(w, of, at, v) ==> worth(
                w,
                r,
                at,
                group_value(*held, empty, v),
            ),
)]
fn captured(of: Term, held: &Held<'_>, empty: bool) -> Term {
    let pattern = match held {
        Held::Before(what) => format!("^(.*?){}", literally(what)),
        Held::Through(left) => format!("^(.*?{})", literally(left)),
        Held::Between(left, right, greedy) => {
            let run = if *greedy { ".*" } else { ".*?" };
            format!("{}({run}){}", literally(left), literally(right))
        }
    };
    let of = Term::call("capture", vec![of])
        .with("pattern", pattern.as_str())
        .with("dialect", Dialect::Re2)
        .with("flags", "s")
        .with("case", Case::Exact)
        .with("group", crate::form::int(1));
    if empty {
        of.with("no_match", "empty")
    } else {
        of
    }
}

/// A text of a query in lower case, as Java writes it.
// unproved(library): Rust's tables of letter case give Unicode's full lower
// case, and no text has an empty one
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == unicode_lower(of@, true),
        of@.len() > 0 ==> r@.len() > 0,
)]
fn lower_of(of: &str) -> String {
    of.to_lowercase()
}

// Where a text is -------------------------------------------------------------
verus! {

/// The units of two texts together are those of each.
proof fn lemma_units_add(a: Seq<char>, b: Seq<char>)
    ensures
        length(a + b, TextUnit::Utf16) == length(a, TextUnit::Utf16) + length(b, TextUnit::Utf16),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_units_add(a, b.drop_last());
    }
}

/// The units before a place, and those of what follows.
proof fn lemma_units_split(s: Seq<char>, at: int)
    requires
        0 <= at <= s.len(),
    ensures
        units(s, at) + length(s.skip(at), TextUnit::Utf16) == length(s, TextUnit::Utf16),
        0 <= units(s, at) <= length(s, TextUnit::Utf16),
{
    assert(s.take(at) + s.skip(at) =~= s);
    lemma_units_add(s.take(at), s.skip(at));
}

/// What a module takes from a place to the end is what follows the first place
/// that many units in.
proof fn lemma_rest_from(s: Seq<char>, from: int, to: int) -> (m: int)
    requires
        0 <= from,
        to >= length(s, TextUnit::Utf16),
    ensures
        0 <= m <= s.len(),
        between(s, TextUnit::Utf16, from, to) == s.skip(m),
        forall|i: int| 0 <= i < m ==> #[trigger] units(s, i) < from,
        m < s.len() ==> units(s, m) >= from,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= s.skip(0));
        0
    } else {
        let t = s.drop_last();
        assert(length(s, TextUnit::Utf16) == length(t, TextUnit::Utf16)
            + opentide_semantics::function::unit_len(s.last(), TextUnit::Utf16));
        let n = lemma_rest_from(t, from, to);
        assert forall|i: int| 0 <= i <= t.len() implies #[trigger] units(s, i) == units(t, i) by {
            assert(s.take(i) =~= t.take(i));
        }
        assert(t.take(t.len() as int) =~= t);
        if from <= length(t, TextUnit::Utf16) {
            assert(t.skip(n).push(s.last()) =~= s.skip(n));
            assert(units(s, t.len() as int) == length(t, TextUnit::Utf16));
            n
        } else {
            if n < t.len() {
                lemma_units_split(t, n);
                assert(false);
            }
            assert(between(s, TextUnit::Utf16, from, to) =~= s.skip(s.len() as int));
            assert forall|i: int| 0 <= i < s.len() implies #[trigger] units(s, i) < from by {
                assert(units(s, i) == units(t, i));
                lemma_units_split(t, i);
            }
            s.len() as int
        }
    }
}

/// Where no place before `m` is far enough in, the search goes on to `m`.
proof fn lemma_first_at_skips(s: Seq<char>, v: Seq<char>, from: int, k: nat, m: int)
    requires
        k <= m <= s.len(),
        forall|i: int| 0 <= i < m ==> #[trigger] units(s, i) < from,
    ensures
        first_at(s, v, from, k) == first_at(s, v, from, m as nat),
    decreases m - k,
{
    if k < m {
        assert(units(s, k as int) < from);
        lemma_first_at_skips(s, v, from, k + 1, m);
    }
}

/// From a place that is far enough in, the search is that of the rest.
proof fn lemma_first_at_rest(s: Seq<char>, v: Seq<char>, from: int, m: int, j: nat)
    requires
        0 <= m <= s.len(),
        j <= s.len() - m,
        units(s, m) >= from,
    ensures
        first_at(s, v, from, (m + j) as nat) == match find(s.skip(m), v, j) {
            Some(a) => int_value(units(s, m + a)),
            None => Value::Missing,
        },
    decreases s.len() - m - j,
{
    let rest = s.skip(m);
    assert(rest.skip(j as int) =~= s.skip(m + j));
    assert(units(s, m + j) >= from) by {
        assert(s.take(m) + s.subrange(m, m + j) =~= s.take(m + j));
        lemma_units_add(s.take(m), s.subrange(m, m + j));
    }
    if !starts(s.skip(m + j), v) {
        if j < s.len() - m {
            lemma_first_at_rest(s, v, from, m, j + 1);
        } else {
            assert(first_at(s, v, from, (m + j + 1) as nat) is Missing);
            assert(find(rest, v, j + 1) is None);
        }
    }
}

/// Where a text is from the start, as a search finds it.
proof fn lemma_first_at_start(s: Seq<char>, v: Seq<char>, from: int)
    requires
        from <= 0,
    ensures
        first_at(s, v, from, 0) == match find(s, v, 0) {
            Some(a) => int_value(units(s, a as int)),
            None => Value::Missing,
        },
{
    assert(s.take(0) =~= Seq::<char>::empty());
    assert(s.skip(0) =~= s);
    lemma_first_at_rest(s, v, from, 0, 0);
}

/// What a search finds is a place with the text.
proof fn lemma_found(s: Seq<char>, v: Seq<char>, from: nat)
    requires
        from <= s.len(),
    ensures
        find(s, v, from) matches Some(a) ==> from <= a && a + v.len() <= s.len(),
    decreases s.len() - from,
{
    if !starts(s.skip(from as int), v) && from < s.len() {
        lemma_found(s, v, from + 1);
    } else if !starts(s.skip(from as int), v) {
        assert(find(s, v, from + 1) is None);
    }
}

/// The first place of a text past a place, told from the whole: that of the rest
/// after it, and the units skipped.
proof fn lemma_found_past(s: Seq<char>, v: Seq<char>, from: int)
    requires
        0 < from,
        fits(length(s, TextUnit::Utf16) as int),
        v.len() > 0,
    ensures
        ({
            let rest = sliced(s, from, None);
            let skipped = length(s, TextUnit::Utf16) - length(rest, TextUnit::Utf16);
            &&& 0 <= skipped <= length(s, TextUnit::Utf16)
            &&& fits(length(rest, TextUnit::Utf16) as int)
            &&& first_at(s, v, from, 0) == match find(rest, v, 0) {
                Some(a) => int_value(units(rest, a as int) + skipped),
                None => Value::Missing,
            }
            &&& find(rest, v, 0) matches Some(a) ==> 0 <= units(rest, a as int) + skipped <= length(
                s,
                TextUnit::Utf16,
            ) && fits(units(rest, a as int))
        }),
{
    let long = length(s, TextUnit::Utf16) as int;
    let m = lemma_rest_from(s, from, long);
    let rest = sliced(s, from, None);
    assert(rest == s.skip(m)) by {
        if from >= long {
            lemma_between_after(s, from, long);
        }
    }
    lemma_units_split(s, m);
    lemma_first_at_skips(s, v, from, 0, m);
    if m < s.len() {
        lemma_first_at_rest(s, v, from, m, 0);
        lemma_found(rest, v, 0);
        if find(rest, v, 0) is Some {
            let a = find(rest, v, 0)->0 as int;
            lemma_units_split(rest, a);
            assert(s.take(m) + rest.take(a) =~= s.take(m + a));
            lemma_units_add(s.take(m), rest.take(a));
        }
    } else {
        assert(rest.len() == 0);
        assert(!starts(rest.skip(0), v));
        assert(find(rest, v, 1) is None);
        assert(!starts(s.skip(m), v));
        assert(first_at(s, v, from, (m + 1) as nat) is Missing);
    }
}

/// Two places of a text cut what lies between them.
proof fn lemma_between_places(s: Seq<char>, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
    ensures
        between(s, TextUnit::Utf16, units(s, a), units(s, b)) == s.subrange(a, b),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= s.subrange(a, b));
    } else {
        let t = s.drop_last();
        assert(length(s, TextUnit::Utf16) == length(t, TextUnit::Utf16)
            + opentide_semantics::function::unit_len(s.last(), TextUnit::Utf16));
        assert(s.take(s.len() as int) =~= s);
        assert(t.take(t.len() as int) =~= t);
        lemma_units_split(s, a);
        if b < s.len() {
            assert(t.take(a) =~= s.take(a));
            assert(t.take(b) =~= s.take(b));
            assert(t.subrange(a, b) =~= s.subrange(a, b));
            lemma_between_places(t, a, b);
            lemma_units_split(t, b);
        } else if a < s.len() {
            assert(t.take(a) =~= s.take(a));
            lemma_between_places(t, a, t.len() as int);
            lemma_units_split(t, a);
            assert(between(t, TextUnit::Utf16, units(s, a), units(s, b)) == between(
                t,
                TextUnit::Utf16,
                units(t, a),
                units(t, t.len() as int),
            )) by {
                lemma_between_past(t, units(s, a), units(s, b), units(t, t.len() as int));
            }
            assert(t.subrange(a, t.len() as int).push(s.last()) =~= s.subrange(a, b));
        } else {
            lemma_between_after(s, units(s, a), units(s, b));
            assert(s.subrange(a, b) =~= Seq::<char>::empty());
        }
    }
}

} // verus!

/// Where a text is in another, from 0; missing where it is not.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v)]
            admits(w.module, w.env) && worth(w, of, at, v) ==> worth(
                w,
                r,
                at,
                match as_text(v) {
                    Some(s) => match find(s, what@, 0) {
                        Some(a) => int_value(units(s, a as int)),
                        None => Value::Missing,
                    },
                    None => Value::Missing,
                },
            ),
)]
fn place_of(of: Term, what: &str) -> Term {
    proof_decl! { let ghost said = of; }
    let held = Held::Before(what);
    let before = captured(of, &held, false);
    proof_decl! { let ghost group = before; }
    let r = length_of(&before);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, said, at, v)]
            admits(w.module, w.env) && worth(w, said, at, v) implies worth(
            w,
            r,
            at,
            match as_text(v) {
                Some(s) => match find(s, what@, 0) {
                    Some(a) => int_value(units(s, a as int)),
                    None => Value::Missing,
                },
                None => Value::Missing,
            },
        ) by {
            let g = group_value(held, false, v);
            assert(worth(w, group, at, g));
            assert(as_text(Value::Missing) is None) by {
                reveal_with_fuel(one, 2);
            }
            if g is Str {
                assert(as_text(g) == Some(g->Str_0)) by {
                    reveal_with_fuel(one, 2);
                }
            }
            assert(worth(w, r, at, length_value(g)));
        }
    }
    r
}

/// `indexOf`, from the start or from a place.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        r is Some <==> sought(literals@) is Some,
        r matches Some(t) ==> plainly(t.formal()) && forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                t,
                at,
                found_value(v, (sought(literals@)->0).0, (sought(literals@)->0).1, case == Case::Simple),
            ),
)]
pub(super) fn found_at(of: &Term, literals: &[Option<Literal>], case: Case) -> Option<Term> {
    if literals.len() != 2 && literals.len() != 3 {
        return None;
    }
    let Some(Literal::Text(what)) = &literals[1] else {
        return None;
    };
    proof! { reveal_strlit(""); }
    if what.as_str() == "" {
        return None;
    }
    proof! {
        assert(what@.len() == 0 ==> what@ =~= ""@);
        assert(text_written(literals@[1]) == Some(what@));
    }
    let from = if literals.len() == 3 {
        place(&literals[2])?
    } else {
        0
    };
    // With `~` a script looks in the lower case of both texts, as Java writes it,
    // and counts the place there.
    let folded = matches!(case, Case::Simple);
    let copy = of.again();
    proof_decl! { let ghost before = copy; }
    let source = if folded { in_lower_case(copy) } else { copy };
    let part = if folded { lower_of(what) } else { what.clone() };
    proof_decl! { let ghost said = source; }
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) implies worth(w, said, at, compared_in_script(folded, v)) by {
            assert(worth(w, before, at, v));
            if folded {
                lemma_lowered_worth(w, before, said, at, v);
            }
        }
    }
    let r = if from <= 0 {
        found_from_start(source, part.as_str())
    } else {
        found_past(source, part.as_str(), from)
    };
    proof! {
        assert(sought(literals@) == Some((what@, from as int)));
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            found_value(v, what@, from as int, case == Case::Simple),
        ) by {
            let c = compared_in_script(folded, v);
            assert(worth(w, said, at, c));
            assert(folded == (case == Case::Simple));
            lemma_found_value(v, what@, part@, from as int, folded);
        }
    }
    Some(r)
}

/// From the start of the text.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v)]
            admits(w.module, w.env) && worth(w, of, at, v) ==> worth(
                w,
                r,
                at,
                match as_text(v) {
                    Some(s) => first_at(s, what@, 0, 0),
                    None => Value::Missing,
                },
            ),
)]
fn found_from_start(of: Term, what: &str) -> Term {
    proof_decl! { let ghost said = of; }
    let r = place_of(of, what);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, said, at, v)]
            admits(w.module, w.env) && worth(w, said, at, v) implies worth(
            w,
            r,
            at,
            match as_text(v) {
                Some(s) => first_at(s, what@, 0, 0),
                None => Value::Missing,
            },
        ) by {
            if as_text(v) is Some {
                lemma_first_at_start(as_text(v)->0, what@, 0);
            }
        }
    }
    r
}

/// From a place past the start: where the text is in the rest, and the units
/// skipped. Where the place is in the middle of a character, the rest begins
/// after it: what is skipped is what the rest does not have.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        0 < from <= 0x7fff_ffff,
        what@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v)]
            admits(w.module, w.env) && worth(w, of, at, v) ==> worth(
                w,
                r,
                at,
                match as_text(v) {
                    Some(s) => placed_at(s, what@, from as int),
                    None => Value::Missing,
                },
            ),
)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
fn found_past(of: Term, what: &str, from: i64) -> Term {
    proof_decl! { let ghost said = of; }
    let rest = cut(&of, from, None);
    proof_decl! { let ghost left = rest; }
    let whole_long = utf16(of);
    let rest_long = length_of(&rest);
    proof_decl! { let ghost (long, short) = (whole_long, rest_long); }
    let args = vec![whole_long, rest_long];
    proof_decl! { let ghost given = args@; }
    let skipped = Term::call("subtract", args);
    let found = place_of(rest, what);
    proof_decl! { let ghost (before, after) = (skipped, found); }
    let args = vec![found, skipped];
    proof_decl! { let ghost both = args@; }
    let r = Term::call("add", args);
    proof! {
        reveal_strlit("add");
        reveal_strlit("subtract");
        assert("subtract"@.len() == 8 && "add"@.len() == 3);
        lemma_operator_made("subtract"@, given, before);
        lemma_operator_made("add"@, both, r);
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, said, at, v)]
            admits(w.module, w.env) && worth(w, said, at, v) implies worth(
            w,
            r,
            at,
            match as_text(v) {
                Some(s) => placed_at(s, what@, from as int),
                None => Value::Missing,
            },
        ) by {
            let cut_is = sliced_value(v, from as int, None);
            assert(worth(w, left, at, cut_is));
            lemma_length_out(w.env, v);
            assert(worth(w, long, at, length_value(v))) by {
                lemma_call_worth(w, long, utf16_length(), seq![said], at, seq![v], length_value(v));
            }
            assert(worth(w, short, at, length_value(cut_is)));
            let a = length_value(v);
            let b = length_value(cut_is);
            let d = operated(w.env, means::Function::Subtract, a, b);
            lemma_operator_out(w.env, means::Function::Subtract, a, b);
            assert(given.len() == 2 && given[0] == long && given[1] == short);
            lemma_call_worth(w, before, means::Function::Subtract, given, at, seq![a, b], d);
            let f = match as_text(cut_is) {
                Some(s) => match find(s, what@, 0) {
                    Some(k) => int_value(units(s, k as int)),
                    None => Value::Missing,
                },
                None => Value::Missing,
            };
            assert(worth(w, after, at, f));
            let sum = operated(w.env, means::Function::Add, f, d);
            lemma_operator_out(w.env, means::Function::Add, f, d);
            assert(both.len() == 2 && both[0] == after && both[1] == before);
            lemma_call_worth(w, r, means::Function::Add, both, at, seq![f, d], sum);
            lemma_past_sum(w.env, v, what@, from as int);
        }
    }
    r
}

/// `between`: what stands between two texts.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        r is Some <==> sides_sought(literals@) is Some,
        r matches Some(t) ==> plainly(t.formal()) && forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                t,
                at,
                between_value(v, sides_sought(literals@)->0, case == Case::Simple),
            ),
)]
pub(super) fn taken_between(of: &Term, literals: &[Option<Literal>], case: Case) -> Option<Term> {
    if literals.len() != 3 && literals.len() != 4 {
        return None;
    }
    let (Some(Literal::Text(left)), Some(Literal::Text(right))) = (&literals[1], &literals[2])
    else {
        return None;
    };
    proof! { reveal_strlit(""); }
    if left.as_str() == "" || right.as_str() == "" {
        return None;
    }
    proof! {
        assert(left@.len() == 0 ==> left@ =~= ""@);
        assert(right@.len() == 0 ==> right@ =~= ""@);
        assert(text_written(literals@[1]) == Some(left@) && text_written(literals@[2]) == Some(right@));
    }
    let greedy = if literals.len() == 4 {
        match &literals[3] {
            Some(Literal::Bool(greedy)) => *greedy,
            _ => return None,
        }
    } else {
        false
    };
    proof! { assert(sides_sought(literals@) == Some((left@, right@, greedy))); }
    if matches!(case, Case::Simple) {
        return Some(taken_in_lower_case(of, left, right, greedy));
    }
    let held = Held::Between(left.as_str(), right.as_str(), greedy);
    let source = of.again();
    proof_decl! { let ghost said = source; }
    let r = captured(source, &held, true);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            between_value(v, (left@, right@, greedy), false),
        ) by {
            assert(worth(w, said, at, v));
            if as_text(v) is Some {
                lemma_held_between(held, as_text(v)->0, left, right, greedy);
            }
        }
    }
    Some(r)
}

/// The same with `~`: the places are those in the lower case of the three, as
/// Java writes it, and what stands between them is cut from the text as it is.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                r,
                at,
                between_value(v, (left@, right@, greedy), true),
            ),
)]
fn taken_in_lower_case(of: &Term, left: &str, right: &str, greedy: bool) -> Term {
    let source = of.again();
    proof_decl! { let ghost said = source; }
    let lowered = in_lower_case(source);
    let left_low = lower_of(left);
    let right_low = lower_of(right);
    let first = Held::Through(left_low.as_str());
    let second = Held::Between(left_low.as_str(), right_low.as_str(), greedy);
    let again = lowered.again();
    proof_decl! { let ghost (one_low, two_low) = (again, lowered); }
    let before = captured(again, &first, false);
    let run = captured(lowered, &second, false);
    proof_decl! { let ghost (head, body) = (before, run); }
    // Where there is none, nothing is taken.
    let start = or_nought(&before);
    let count = or_nought(&run);
    proof_decl! { let ghost (from, many) = (start, count); }
    let r = part(of, start, count);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) implies worth(
            w,
            r,
            at,
            between_value(v, (left@, right@, greedy), true),
        ) by {
            assert(worth(w, said, at, v));
            let c = compared_in_script(true, v);
            lemma_lowered_worth(w, said, two_low, at, v);
            assert(worth(w, one_low, at, c));
            let a = group_value(first, false, c);
            let b = group_value(second, false, c);
            assert(worth(w, head, at, a));
            assert(worth(w, body, at, b));
            let x = counted_or_nought(a);
            let y = counted_or_nought(b);
            assert(worth(w, from, at, Value::Int(x)));
            assert(worth(w, many, at, Value::Int(y)));
            lemma_counted_fits(a);
            lemma_counted_fits(b);
            assert(worth(w, r, at, run_of(v, x, Value::Int(y))));
            lemma_lowered_between(v, left@, right@, greedy, first, second);
        }
    }
    r
}

/// The length of a text, and 0 where there is none.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) ==> worth(w, r, at, Value::Int(counted_or_nought(v))),
)]
fn or_nought(of: &Term) -> Term {
    let long = length_of(of);
    let nought = whole(0);
    proof_decl! { let ghost (said, zero) = (long, nought); }
    let args = vec![long, nought];
    proof_decl! { let ghost given = args@; }
    let r = Term::call("coalesce", args);
    proof! {
        lemma_coalesce_made(given, r);
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) implies worth(w, r, at, Value::Int(counted_or_nought(v))) by {
            let a = length_value(v);
            assert(worth(w, said, at, a));
            assert(worth(w, zero, at, Value::Int(0)));
            assert(given.len() == 2 && given[0] == said && given[1] == zero);
            lemma_length_counts(v);
            lemma_coalesce_out(w.env, a);
            lemma_call_worth(w, r, coalesce(), given, at, seq![a, Value::Int(0)], Value::Int(counted_or_nought(v)));
        }
    }
    r
}

verus! {

/// What [`found_value`] says, of the texts a script looks in and looks for.
proof fn lemma_found_value(v: Value, what: Seq<char>, part: Seq<char>, from: int, folded: bool)
    requires
        part == lowered_where(folded, what),
    ensures
        ({
            let c = compared_in_script(folded, v);
            found_value(v, what, from, folded) == match as_text(c) {
                Some(s) => placed_at(s, part, from),
                None => Value::Missing,
            }
        }),
        from <= 0 ==> ({
            let c = compared_in_script(folded, v);
            found_value(v, what, from, folded) == match as_text(c) {
                Some(s) => first_at(s, part, 0, 0),
                None => Value::Missing,
            }
        }),
{
    lemma_lowered_text(v, folded);
    if from <= 0 && as_text(v) is Some {
        let s = lowered_where(folded, as_text(v)->0);
        lemma_first_at_start(s, part, from);
        lemma_first_at_start(s, part, 0);
    }
}

/// The text of what a script compares is its text, in the case it compares.
proof fn lemma_lowered_text(v: Value, folded: bool)
    ensures
        as_text(compared_in_script(folded, v)) == match as_text(v) {
            Some(s) => Some(lowered_where(folded, s)),
            None => None,
        },
{
    reveal_with_fuel(one, 2);
    lemma_one_is_settled(v);
}

/// The place in the rest and the units skipped are the place in the whole.
proof fn lemma_past_sum(e: Env, v: Value, what: Seq<char>, from: int)
    requires
        0 < from <= 0x7fff_ffff,
        what.len() > 0,
    ensures
        ({
            let cut_is = sliced_value(v, from, None);
            let d = operated(e, means::Function::Subtract, length_value(v), length_value(cut_is));
            let f = match as_text(cut_is) {
                Some(s) => match find(s, what, 0) {
                    Some(k) => int_value(units(s, k as int)),
                    None => Value::Missing,
                },
                None => Value::Missing,
            };
            operated(e, means::Function::Add, f, d) == match as_text(v) {
                Some(s) => placed_at(s, what, from),
                None => Value::Missing,
            }
        }),
{
    let cut_is = sliced_value(v, from, None);
    reveal_with_fuel(one, 2);
    assert(as_text(Value::Missing) is None);
    if as_text(v) is Some {
        let s = as_text(v)->0;
        let long = length(s, TextUnit::Utf16) as int;
        if fits(long) {
            let rest = sliced(s, from, None);
            assert(cut_is == Value::Str(rest));
            assert(as_text(cut_is) == Some(rest));
            lemma_found_past(s, what, from);
            let short = length(rest, TextUnit::Utf16) as int;
            assert(length_value(v) == Value::Int(long));
            assert(length_value(cut_is) == Value::Int(short));
            lemma_difference(e, Value::Int(long), short);
            if find(rest, what, 0) is Some {
                let k = find(rest, what, 0)->0 as int;
                let p = units(rest, k);
                lemma_added_up(e, p, long - short);
            }
        }
    }
}

/// The sum of two counts.
proof fn lemma_added_up(e: Env, a: int, b: int)
    requires
        0 <= a,
        0 <= b,
        fits(a),
        fits(b),
        fits(a + b),
    ensures
        operated(e, means::Function::Add, int_value(a), Value::Int(b)) == int_value(a + b),
{
}

/// What the capture holds is what stands between, as it is written.
proof fn lemma_held_between(
    held: Held<'_>,
    s: Seq<char>,
    left: &String,
    right: &String,
    greedy: bool,
)
    requires
        held matches Held::Between(a, b, g) && a@ == left@ && b@ == right@ && g == greedy,
    ensures
        found_between(s, left@, right@, greedy, false) == match held_in(held, s) {
            Some(t) => t,
            None => Seq::empty(),
        },
{
}

/// The length of the text of a value, and 0 where it has none.
spec fn counted_or_nought(v: Value) -> int {
    match as_text(v) {
        Some(s) => counted(s),
        None => 0,
    }
}

proof fn lemma_counted_fits(v: Value)
    ensures
        0 <= counted_or_nought(v) && fits(counted_or_nought(v)),
{
}

/// The two captures in the lower case are the places the text is cut at.
proof fn lemma_lowered_between(
    v: Value,
    left: Seq<char>,
    right: Seq<char>,
    greedy: bool,
    first: Held<'_>,
    second: Held<'_>,
)
    requires
        first matches Held::Through(a) && a@ == lowered_where(true, left),
        second matches Held::Between(a, b, g) && a@ == lowered_where(true, left) && b@
            == lowered_where(true, right) && g == greedy,
    ensures
        ({
            let c = compared_in_script(true, v);
            run_of(
                v,
                counted_or_nought(group_value(first, false, c)),
                Value::Int(counted_or_nought(group_value(second, false, c))),
            ) == between_value(v, (left, right, greedy), true)
        }),
{
    let c = compared_in_script(true, v);
    lemma_lowered_text(v, true);
    reveal_with_fuel(one, 2);
    assert(as_text(Value::Missing) is None);
    if as_text(v) is Some {
        let s = as_text(v)->0;
        let all = lowered_where(true, s);
        let (l, r) = (lowered_where(true, left), lowered_where(true, right));
        let a = group_value(first, false, c);
        let b = group_value(second, false, c);
        assert(as_text(c) == Some(all));
        if find(all, l, 0) is Some {
            let at = find(all, l, 0)->0;
            let start = at + l.len();
            lemma_found(all, l, 0);
            assert(a == Value::Str(all.take(start as int)));
            assert(as_text(a) == Some(all.take(start as int)));
            let stop = if greedy {
                last_at(all, r, all.len())
            } else {
                find(all, r, start)
            };
            if stop is Some && stop->0 >= start {
                let t = all.subrange(start as int, stop->0 as int);
                assert(as_text(b) == Some(t));
            } else {
                assert(b is Missing);
                lemma_between_empty(
                    s,
                    counted(all.take(start as int)),
                    counted(all.take(start as int)),
                );
            }
        } else {
            assert(a is Missing && b is Missing);
            lemma_between_empty(s, 0, 0);
        }
    }
}

/// The `coalesce` of a module.
spec fn coalesce() -> means::Function {
    means::Function::Coalesce { empty: means::Choice::Set(false) }
}

/// The first that is there: a count, or 0.
proof fn lemma_coalesce_out(e: Env, a: Value)
    requires
        counts(a),
    ensures
        comes_out(
            e,
            coalesce(),
            seq![a, Value::Int(0)],
            match a {
                Value::Int(x) => Value::Int(x),
                _ => Value::Int(0),
            },
        ),
{
    let out = match a {
        Value::Int(x) => Value::Int(x),
        _ => Value::Int(0),
    };
    let given = seq![a, Value::Int(0)];
    let f = |v: Value| !(v is Missing) && !(false && v == Value::Str(Seq::empty()));
    reveal_with_fuel(Seq::filter, 3);
    assert(given.drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Value>::empty());
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(e, coalesce(), given, false, inner) == Ok::<Value, Stop>(
            out,
        ) by {
        reveal(opentide_semantics::function::call);
        let left = given.filter(
            |v: Value|
                !(v is Missing) && !(taken(e, means::Choice::<bool>::Set(false)) && v == Value::Str(
                    Seq::empty(),
                )),
        );
        reveal_with_fuel(Seq::filter, 3);
        if a is Missing {
            assert(left =~= seq![Value::Int(0)]);
        } else {
            assert(left =~= given);
        }
    }
}

/// `coalesce` without options.
proof fn lemma_coalesce_made(args: Seq<Term>, r: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("coalesce"@, each(args)), f)),
    ensures
        made_call(r, coalesce(), args),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == coalesce() && terms_say(each(args), xs)) by {
        letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args" "empty"];
        lemma_calls("coalesce"@, each(args));
        reveal(says_function);
        reveal(function_form);
        reveal(coalesce_form);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::{Constant, Op, Predicate};
    use crate::words::Truth;
    use opentide_mir::{Environment, Event, Json, Kind as Is, Trace, evaluate, read};

    /// A draft as the text of a module.
    fn json(of: &Json) -> String {
        match &of.kind {
            Is::Object(all) => {
                let one = |(k, v): &(String, Json)| format!("{k:?}:{}", json(v));
                format!("{{{}}}", all.iter().map(one).collect::<Vec<_>>().join(","))
            }
            Is::List(all) => format!("[{}]", all.iter().map(json).collect::<Vec<_>>().join(",")),
            Is::Str(of) => format!("\"{}\"", escaped(of)),
            Is::Int(n) => n.to_string(),
            Is::Bool(is) => is.to_string(),
            _ => "null".to_owned(),
        }
    }

    /// A text as JSON writes it.
    fn escaped(of: &str) -> String {
        of.chars()
            .map(|c| match c {
                '"' => "\\\"".to_owned(),
                '\\' => "\\\\".to_owned(),
                c if u32::from(c) < 0x20 => format!("\\u{:04x}", u32::from(c)),
                c => c.to_string(),
            })
            .collect()
    }

    /// Whether the evaluator keeps an event with a predicate.
    fn holds(test: &Predicate) -> bool {
        let module = format!(
            r#"{{"mir":"1.0","language":"test","profile":"test/1","alert":null,"plans":{{"main":
            {{"node":"filter","input":{{"node":"source","name":"events"}},"where":{}}}}}}}"#,
            json(test.draft())
        );
        let module = read(&module).unwrap();
        let event = Event {
            id: "e".to_owned(),
            source: "events".to_owned(),
            time: 0,
            arrived: 0,
            fields: Vec::new(),
        };
        let trace = Trace {
            times: vec![1],
            events: vec![event],
        };
        let given = Environment {
            references: Vec::new(),
            boxes: Vec::new(),
            open: Vec::new(),
            pick: None,
            exact: true,
            budget: None,
        };
        let alerts = evaluate(&module, &trace, &given).map_err(|_| "no answer");
        alerts.unwrap().iter().any(|alert| !alert.rows.is_empty())
    }

    /// Whether a term has this text, or with `None` no value.
    fn gives(term: Term, want: Option<&str>) -> bool {
        match want {
            Some(want) => {
                let want = Term::constant(Constant::Text(want.to_owned()));
                holds(&Predicate::test(
                    term,
                    Op::Eq(None),
                    vec![want],
                    Truth::False,
                ))
            }
            None => !holds(&Predicate::present(term)),
        }
    }

    #[test]
    fn a_group_holds_the_text_before_through_and_between() {
        let check = |of: &str, held: Held<'_>, want: Option<&str>| {
            let term = captured(Term::text(of), &held, false);
            assert!(gives(term, want), "{of:?} {want:?}");
        };
        // Every character a pattern reads stands for itself.
        let odd = r"\.+*?()|[]{}^$<>/#&-~";
        let text = format!("x{odd}y{odd}z");
        check(&text, Held::Before(odd), Some("x"));
        check(&text, Held::Through(odd), Some(&format!("x{odd}")));
        check(&text, Held::Between(odd, odd, false), Some("y"));
        check("xa.bya.b", Held::Before("a.b"), Some("x"));
        check("xaXb", Held::Before("a.b"), None);
        check("a\nb|c", Held::Before("b|"), Some("a\n"));
        check("𝔸ß𝔸", Held::Before("ß"), Some("𝔸"));
        check("ABC", Held::Before("b"), None);
        check("a[b]c]", Held::Between("[", "]", false), Some("b"));
        check("a[b]c]", Held::Between("[", "]", true), Some("b]c"));
        check("a[\nb[\n]", Held::Between("[", "]", false), Some("\nb[\n"));
        check("a]b[c", Held::Between("[", "]", false), None);
        check("aaaa", Held::Between("aa", "a", false), Some(""));
    }

    #[test]
    fn a_group_that_finds_nothing_is_empty_where_it_is_asked_to_be() {
        let held = Held::Between("[", "]", false);
        assert!(gives(captured(Term::text("abc"), &held, true), Some("")));
    }

    #[test]
    fn the_lower_case_of_a_text_is_the_evaluators() {
        for of in ["ABC", "İX", "ΣΟΦΟΣ Σ", "ẞǅ𝔸Ⅷ", "K\u{212a}"] {
            let lowered = in_lower_case(Term::text(of));
            assert!(gives(lowered, Some(&lower_of(of))), "{of:?}");
            assert!(!lower_of(of).is_empty());
        }
    }
}
