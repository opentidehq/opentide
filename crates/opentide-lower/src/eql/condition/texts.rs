//! What a script computes of texts: `substring`, `indexOf` and `between`.
//!
//! Verus: pending #5241 (`found_at`, `taken_between`)

#[cfg(verus_keep_ghost)]
use super::script::{
    lemma_length_out, lemma_operator_made, lemma_operator_out, lemma_plain_with,
    lemma_two_to_positive, length_value, operated, sides_sought, sought, utf16_length,
};
use super::script::{place, utf16, whole};
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{first_at, found_between, from_end, lowered_where, slice_value};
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
use opentide_semantics::form::{function_form, substring_form};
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
use opentide_semantics::text::fits;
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
        Some(s) => first_at(lowered_where(folded, s), lowered_where(folded, what), from, 0),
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

/// How long the text of a value is, and 0 where it has no length.
spec fn counted(v: Value) -> int {
    match as_text(v) {
        Some(s) => if fits(length(s, TextUnit::Utf16) as int) {
            length(s, TextUnit::Utf16) as int
        } else {
            0
        },
        None => 0,
    }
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
                Value::Int(from_end(n as int, counted(v))),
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
            Value::Int(from_end(n as int, counted(v))),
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
        stop matches Some(stop) ==> to == from_end(stop, counted(v)),
        stop is None ==> to == counted(v),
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
            let start_at = from_end(from as int, counted(v));
            let a = match to {
                Some(to) => Value::Int(from_end(to as int, counted(v))),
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
        length_value(v) matches Value::Int(x) ==> x == counted(v) && x >= 0,
        as_text(v) is Some && length_value(v) is Missing ==> counted(v) == 0 && !fits(
            length(as_text(v)->0, TextUnit::Utf16) as int,
        ),
        as_text(v) is Some && length_value(v) is Int ==> fits(
            length(as_text(v)->0, TextUnit::Utf16) as int,
        ),
        0 <= counted(v) && fits(counted(v)),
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
            let start = from_end(from, counted(v));
            let end = match stop {
                Some(stop) => Value::Int(from_end(stop, counted(v))),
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
        let start = from_end(from, counted(v));
        let to = match stop {
            Some(stop) => from_end(stop, counted(v)),
            None => counted(v),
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

// unproved(pending #5241)
#[verus_verify(external_body)]
fn captured(of: Term, pattern: &str, case: Case) -> Term {
    Term::call("capture", vec![of])
        .with("pattern", pattern)
        .with("dialect", Dialect::Re2)
        .with("flags", "s")
        .with("case", case)
        .with("group", crate::form::int(1))
}

/// Where a text is in another, from 0; missing where it is not.
// unproved(pending #5241)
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
                found_value(v, what@, 0, case == Case::Simple),
            ),
)]
fn place_of(of: Term, what: &str, case: Case) -> Term {
    let pattern = format!("^(.*?){}", literally(what));
    utf16(captured(of, &pattern, case))
}

/// `indexOf`, from the start or from a place.
// unproved(pending #5241)
#[verus_verify(external_body)]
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
    let [_, Some(Literal::Text(what)), rest @ ..] = literals else {
        return None;
    };
    if what.is_empty() {
        return None;
    }
    let from = match rest {
        [] => 0,
        [from] => place(from)?,
        _ => return None,
    };
    // With `~` a script looks in the lower case of both texts, as Java writes it,
    // and counts the place there.
    let (of, what, case) = if matches!(case, Case::Simple) {
        let of = Term::call("lower", vec![of.again()]).with("case", Case::Full);
        (of, what.to_lowercase(), Case::Exact)
    } else {
        (of.again(), what.clone(), case)
    };
    if from <= 0 {
        return Some(place_of(of, &what, case));
    }
    let rest = cut(&of, from, None);
    // Where `from` is in the middle of a character, the rest begins after it:
    // what is skipped is what the rest does not have.
    let skipped = Term::call("subtract", vec![utf16(of), utf16(rest.again())]);
    let found = place_of(rest, &what, case);
    Some(Term::call("add", vec![found, skipped]))
}

/// `between`: what stands between two texts.
// unproved(pending #5241)
#[verus_verify(external_body)]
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
    let [
        _,
        Some(Literal::Text(left)),
        Some(Literal::Text(right)),
        rest @ ..,
    ] = literals
    else {
        return None;
    };
    if left.is_empty() || right.is_empty() {
        return None;
    }
    let greedy = match rest {
        [] => false,
        [Some(Literal::Bool(greedy))] => *greedy,
        _ => return None,
    };
    let run = if greedy { ".*" } else { ".*?" };
    if matches!(case, Case::Simple) {
        return Some(taken_in_lower_case(of, left, right, run));
    }
    let (left, right) = (literally(left), literally(right));
    let of = captured(of.again(), &format!("{left}({run}){right}"), case);
    Some(of.with("no_match", "empty"))
}

/// The same with `~`: the places are those in the lower case of the three, as
/// Java writes it, and what stands between them is cut from the text as it is.
// unproved(pending #5241)
#[verus_verify(external_body)]
fn taken_in_lower_case(of: &Term, left: &str, right: &str, run: &str) -> Term {
    let lowered = Term::call("lower", vec![of.again()]).with("case", Case::Full);
    let left = literally(&left.to_lowercase());
    let right = literally(&right.to_lowercase());
    let before = captured(lowered.again(), &format!("^(.*?{left})"), Case::Exact);
    let between = captured(lowered, &format!("{left}({run}){right}"), Case::Exact);
    // Where there is none, nothing is taken.
    let start = Term::call("coalesce", vec![utf16(before), whole(0)]);
    let count = Term::call("coalesce", vec![utf16(between), whole(0)]);
    Term::call("substring", vec![of.again(), start, count]).with("unit", "utf16")
}
