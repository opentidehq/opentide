//! A part of a list, `array_slice(list, from, to)` (#5243).
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, worth};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_compared, lemma_test_holds, meets, usual};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{self, call, function, present, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{json_text, shown};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept::lemma_lacks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, listed, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folds;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Elements;
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::arithmetic::{all_worth, constants_in, types_in};
use super::convert::converted;
#[cfg(verus_keep_ghost)]
use super::element::{bracketed, lemma_begins, lemma_list_is_bracketed, lemma_read_as_constant};
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::sliced;
#[cfg(verus_keep_ghost)]
use super::meaning::loose;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{asks, mapped, reading, readings};
#[cfg(verus_keep_ghost)]
use super::own::{constant_in, constant_int, is_counted};
#[cfg(verus_keep_ghost)]
use super::rows::no_constant;
use super::texts;
#[cfg(verus_keep_ghost)]
use super::texts::reads::{each_reveal, lemma_comes_through, lemma_single, lemma_three, lemma_two};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use super::worded::{are_read, are_settled, fits_word, is_the_word, the_number, word_value};
use super::wording::Worded;
#[cfg(verus_keep_ghost)]
use super::wording::{Wording, lemma_written_number};
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_called, lemma_calls, made_call};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, cases_say, compares, each, lemma_read_term, plainly, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::made::{case_says, op_says};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, may_be};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_choose_worth_any, lemma_plain_worth_any, lemma_usual_test_may_be, lemma_wider_may_be,
    lemma_wider_worth_any, usual_test,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, called, chooses, chosen, comes, compared, drawn, in_order, just, no_own, nothing_own,
    of_each, tried, worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::plain;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Truth};

verus! {

/// Whether a value comes to one list alone, or stops in one way: a list of one and its element
/// are the same list to a module. What it reads twice of such a value is the same twice, and it
/// counts the elements by 32 bits.
pub(in crate::kql) open spec fn one_list(may: Comes) -> bool {
    &&& forall|f: Fate<Value>, g: Fate<Value>| #[trigger]
        may(f) && #[trigger] may(g) ==> match (f, g) {
            (Ok(u), Ok(v)) => listed(u) == listed(v) && (u is Missing) == (v is Missing),
            _ => f == g,
        }
    &&& forall|v: Value| #[trigger] may(Ok::<Value, Stop>(v)) ==> listed(v).len() <= i32::MAX
}

/// Whether two places are the ends of a slice that the code writes: both count from one side, the
/// first no later than the last, or the last is the list's own.
pub(in crate::kql) open spec fn is_a_slice(from: int, to: int) -> bool {
    to == -1 || ((from < 0) == (to < 0) && from <= to && fits(to - from + 1))
}

/// Whether a constant is one whose JSON says whether it is a list: how a number with a fraction
/// is written is not said.
pub(in crate::kql) open spec fn told_apart(c: Option<Value>) -> bool {
    c matches Some(v) && !(v is Real)
}

/// What the slice of a list comes to, as KQL means it.
pub(in crate::kql) open spec fn list_cut(
    may: Comes,
    ty: Type,
    written: bool,
    from: int,
    to: int,
) -> Comes {
    mapped(readings(may, ty, written, true), |v: Value| sliced(v, from, to))
}

// ------------------------------------------------------------------ the count that is made
/// The count that the made `slice` is given, of a list of `n`.
pub(in crate::kql) open spec fn count_of(n: int, a: int, b: int) -> int {
    let c = if b == -1 {
        i32::MAX as int
    } else {
        b - a + 1
    };
    if a < 0 && b < -1 {
        let short = if n + a < 0 {
            n + a
        } else {
            0
        };
        if short + c < 0 {
            0
        } else {
            short + c
        }
    } else {
        c
    }
}

/// The core `slice` of these is what KQL means by the slice.
proof fn lemma_cut_is_sliced(items: Seq<Value>, a: int, b: int)
    requires
        is_a_slice(a, b),
        items.len() <= i32::MAX,
    ensures
        Value::List(function::slice(items, a, Some(count_of(items.len() as int, a, b)))) == sliced(
            Value::List(items),
            a,
            b,
        ),
{
    let n = items.len() as int;
    let k = count_of(n, a, b);
    let from = if a < 0 {
        a + n
    } else {
        a
    };
    let from = if from < 0 {
        0
    } else if from > n {
        n
    } else {
        from
    };
    let end = if b < 0 {
        b + n + 1
    } else {
        b + 1
    };
    let end = if end < from {
        from
    } else if end > n {
        n
    } else {
        end
    };
    let to = if from + k < n {
        if k < 0 {
            from
        } else {
            from + k
        }
    } else {
        n
    };
    assert(to == end);
    assert(function::slice(items, a, Some(k)) =~= items.subrange(from, end));
}

/// What comes where each value gives `out`, and a stop stays.
spec fn instead(seen: Comes, out: Value) -> Comes {
    |f: Fate<Value>|
        exists|g: Fate<Value>| #[trigger]
            seen(g) && f == match g {
                Ok(_) => Ok::<Value, Stop>(out),
                Err(stop) => Err(stop),
            }
}

/// What a count may come to: the count of each list that is drawn, or the one stop. Of
/// nothing there is no slice, so there any count does.
pub(in crate::kql) open spec fn counted(seen: Comes, a: int, b: int) -> Comes {
    |f: Fate<Value>|
        match f {
            Ok(t) => forall|u: Value| #[trigger]
                seen(Ok::<Value, Stop>(u)) && !(u is Missing) ==> t == Value::Int(
                    count_of(listed(u).len() as int, a, b),
                ),
            Err(_) => forall|g: Fate<Value>| #[trigger] seen(g) ==> g == f,
        }
}

/// A call of `size`.
pub(in crate::kql) proof fn lemma_made_size(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("size"@, each(args)),
    ensures
        made_call(r, means::Function::Size, args),
{
    each_reveal!();
    lemma_calls("size"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Size
        && crate::made::terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "size"@, each(args), x);
        reveal(form::function_form);
    }
}

/// `size` of a value that is there, and nothing of none.
#[verifier::spinoff_prover]
proof fn lemma_size_gives(e: Env, u: Value)
    requires
        listed(u).len() <= i32::MAX,
    ensures
        called(e, means::Function::Size, false)(seq![u]) == Ok::<Value, Stop>(
            if u is Missing {
                u
            } else {
                Value::Int(listed(u).len() as int)
            },
        ),
{
    let f = means::Function::Size;
    let args = seq![u];
    assert(args[0] == u);
    if u is Missing {
        assert(some_missing(args));
        reveal(call);
    } else {
        assert(!some_missing(args));
        assert(function(e, f, args, nothing_own()) == Ok::<Value, Stop>(
            Value::Int(listed(u).len() as int),
        )) by {
            reveal(function);
        }
        reveal(call);
    }
}

/// `size` of the list.
proof fn lemma_size(w: World, r: Term, of: Term, at: Scope, seen: Comes, size: Value)
    requires
        made_call(r, means::Function::Size, seq![of]),
        worth_any(w, of, at, seen),
        forall|u: Value| #[trigger]
            seen(Ok::<Value, Stop>(u)) ==> listed(u).len() <= i32::MAX && size == (if u is Missing {
                u
            } else {
                Value::Int(listed(u).len() as int)
            }),
    ensures
        worth_any(w, r, at, instead(seen, size)),
{
    let f = means::Function::Size;
    let may = seq![seen];
    let more = instead(seen, size);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]));
        lemma_single(fates);
        assert(seen(fates[0]));
        if let Ok(u) = fates[0] {
            lemma_size_gives(w.env, u);
        }
    }
    lemma_comes_through(w, r, f, seq![of], at, may, more);
}

/// A call of two numbers, of which the first comes with each value or stops.
proof fn lemma_with(
    w: World,
    r: Term,
    f: means::Function,
    x: Term,
    y: Term,
    at: Scope,
    seen: Comes,
    p: Value,
    q: int,
    out: Value,
)
    requires
        no_own(f),
        made_call(r, f, seq![x, y]),
        worth_any(w, x, at, instead(seen, p)),
        worth_any(w, y, at, just(Value::Int(q))),
        comes_out(w.env, f, seq![p, Value::Int(q)], out),
    ensures
        worth_any(w, r, at, instead(seen, out)),
{
    let may = seq![instead(seen, p), just(Value::Int(q))];
    let more = instead(seen, out);
    assert forall|o: Fate<Value>| #[trigger] of_each(may, called(w.env, f, false))(o) implies more(
        o,
    ) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && o == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]) && may[1](fates[1]));
        lemma_two(fates);
        let g = choose|g: Fate<Value>| #[trigger]
            seen(g) && fates[0] == match g {
                Ok(_) => Ok::<Value, Stop>(p),
                Err(stop) => Err(stop),
            };
        assert(seen(g));
    }
    lemma_comes_through(w, r, f, seq![x, y], at, may, more);
}

/// `add` of two whole numbers.
#[verifier::spinoff_prover]
proof fn lemma_adds(e: Env, p: int, q: int)
    requires
        fits(p + q),
    ensures
        comes_out(e, means::Function::Add, seq![Value::Int(p), Value::Int(q)], Value::Int(p + q)),
{
    let f = means::Function::Add;
    let args = seq![Value::Int(p), Value::Int(q)];
    assert(args[0] == Value::Int(p) && args[1] == Value::Int(q));
    assert(!some_missing(args));
    assert(args.map_values(|v: Value| one(v)) =~= args);
    assert(!some_list(args, 0));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(Value::Int(p + q)) by {
        assert(function(e, f, args, inner) == Ok::<Value, Stop>(Value::Int(p + q))) by {
            reveal(function);
        }
        reveal(call);
    }
}

/// `add` to nothing is nothing.
#[verifier::spinoff_prover]
proof fn lemma_adds_nothing(e: Env, q: int)
    ensures
        comes_out(e, means::Function::Add, seq![Value::Missing, Value::Int(q)], Value::Missing),
{
    let f = means::Function::Add;
    let args = seq![Value::Missing, Value::Int(q)];
    assert(args[0] is Missing);
    assert(some_missing(args));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(Value::Missing) by {
        reveal(call);
    }
}

/// The lesser of nothing and a number is the number.
#[verifier::spinoff_prover]
proof fn lemma_least_of_nothing(e: Env, q: int)
    ensures
        comes_out(e, means::Function::Least, seq![Value::Missing, Value::Int(q)], Value::Int(q)),
{
    let args = seq![Value::Missing, Value::Int(q)];
    assert(args.map_values(|v: Value| one(v)) =~= args);
    assert(args.map_values(|v: Value| one(v)).map_values(|v: Value| one(v)) =~= args);
    reveal_with_fuel(Seq::filter, 3);
    let left = seq![Value::Int(q)];
    assert(present(args) =~= left);
    reveal_with_fuel(function::extreme, 3);
    assert(!some_list(left, 0));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Least, args, false, inner) == Ok::<Value, Stop>(Value::Int(q)) by {
        reveal(call);
    }
}

/// A power of two is positive.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// The lesser and the greater of two whole numbers.
#[verifier::spinoff_prover]
proof fn lemma_extremes(e: Env, p: int, q: int)
    ensures
        comes_out(
            e,
            means::Function::Least,
            seq![Value::Int(p), Value::Int(q)],
            Value::Int(
                if q < p {
                    q
                } else {
                    p
                },
            ),
        ),
        comes_out(
            e,
            means::Function::Greatest,
            seq![Value::Int(p), Value::Int(q)],
            Value::Int(
                if q > p {
                    q
                } else {
                    p
                },
            ),
        ),
{
    let args = seq![Value::Int(p), Value::Int(q)];
    assert(args[0] == Value::Int(p) && args[1] == Value::Int(q));
    assert(args.map_values(|v: Value| one(v)) =~= args);
    assert(args.map_values(|v: Value| one(v)).map_values(|v: Value| one(v)) =~= args);
    reveal_with_fuel(Seq::filter, 3);
    assert(present(args) =~= args);
    assert(args.drop_last() =~= seq![Value::Int(p)]);
    reveal_with_fuel(function::extreme, 3);
    reveal_with_fuel(keys, 2);
    reveal_with_fuel(key, 2);
    lemma_two_to(1074);
    let unit = two_to(1074) as int;
    assert((p * unit < q * unit) == (p < q) && (p * unit > q * unit) == (p > q))
        by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert((q * unit < p * unit) == (q < p) && (q * unit > p * unit) == (q > p))
        by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(!some_list(args, 0));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Least, args, false, inner) == Ok::<Value, Stop>(
            Value::Int(
                if q < p {
                    q
                } else {
                    p
                },
            ),
        ) by {
        reveal(call);
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Greatest, args, false, inner) == Ok::<Value, Stop>(
            Value::Int(
                if q > p {
                    q
                } else {
                    p
                },
            ),
        ) by {
        reveal(call);
    }
}

/// The count of a slice that starts before the list's start.
pub(in crate::kql) proof fn lemma_count(
    w: World,
    of: Term,
    from: Term,
    size: Term,
    past: Term,
    zero: Term,
    short: Term,
    taken: Term,
    left: Term,
    none: Term,
    r: Term,
    at: Scope,
    seen: Comes,
    a: int,
    b: int,
)
    requires
        a < 0 && b < -1,
        is_a_slice(a, b),
        i64::MIN <= a,
        i64::MIN <= b,
        made_call(size, means::Function::Size, seq![of]),
        made_call(past, means::Function::Add, seq![size, from]),
        made_call(short, means::Function::Least, seq![past, zero]),
        made_call(left, means::Function::Add, seq![short, taken]),
        made_call(r, means::Function::Greatest, seq![left, none]),
        worth_any(w, of, at, seen),
        one_list(seen),
        worth_any(w, from, at, just(Value::Int(a))),
        worth_any(w, zero, at, just(Value::Int(0))),
        worth_any(w, taken, at, just(Value::Int(b - a + 1))),
        worth_any(w, none, at, just(Value::Int(0))),
    ensures
        worth_any(w, r, at, counted(seen, a, b)),
{
    // All that is drawn is nothing, or none of it is.
    let gone = exists|u: Value| #[trigger] seen(Ok::<Value, Stop>(u)) && u is Missing;
    let n: int = if exists|u: Value| #[trigger] seen(Ok::<Value, Stop>(u)) {
        listed(choose|u: Value| #[trigger] seen(Ok::<Value, Stop>(u))).len() as int
    } else {
        0
    };
    assert forall|u: Value| #[trigger] seen(Ok::<Value, Stop>(u)) implies listed(u).len() == n && (
    u is Missing) == gone by {
        let v = choose|u: Value| #[trigger] seen(Ok::<Value, Stop>(u));
        assert(seen(Ok::<Value, Stop>(v)));
    }
    let c = b - a + 1;
    let s = if !gone && n + a < 0 {
        n + a
    } else {
        0
    };
    let k = if s + c < 0 {
        0
    } else {
        s + c
    };
    let size_of = if gone {
        Value::Missing
    } else {
        Value::Int(n)
    };
    let past_of = if gone {
        Value::Missing
    } else {
        Value::Int(n + a)
    };
    lemma_size(w, size, of, at, seen, size_of);
    if gone {
        lemma_adds_nothing(w.env, a);
        lemma_least_of_nothing(w.env, 0);
    } else {
        lemma_adds(w.env, n, a);
        lemma_extremes(w.env, n + a, 0);
    }
    lemma_with(w, past, means::Function::Add, size, from, at, seen, size_of, a, past_of);
    lemma_with(w, short, means::Function::Least, past, zero, at, seen, past_of, 0, Value::Int(s));
    lemma_adds(w.env, s, c);
    lemma_with(
        w,
        left,
        means::Function::Add,
        short,
        taken,
        at,
        seen,
        Value::Int(s),
        c,
        Value::Int(s + c),
    );
    lemma_extremes(w.env, s + c, 0);
    lemma_with(
        w,
        r,
        means::Function::Greatest,
        left,
        none,
        at,
        seen,
        Value::Int(s + c),
        0,
        Value::Int(k),
    );
    assert forall|f: Fate<Value>| #[trigger] instead(seen, Value::Int(k))(f) implies counted(
        seen,
        a,
        b,
    )(f) by {
        let g = choose|g: Fate<Value>| #[trigger]
            seen(g) && f == match g {
                Ok(_) => Ok::<Value, Stop>(Value::Int(k)),
                Err(stop) => Err(stop),
            };
        assert(seen(g));
        assert forall|u: Value| #[trigger] seen(Ok::<Value, Stop>(u)) && !(u is Missing) implies k
            == count_of(listed(u).len() as int, a, b) by {
            assert(!gone);
        }
    }
    lemma_wider_worth_any(w, r, at, instead(seen, Value::Int(k)), counted(seen, a, b));
}

// ------------------------------------------------------------------ what is drawn
/// The outcomes of a term: of a constant, the constant alone.
pub(in crate::kql) open spec fn drawn_of(of: Term, may: Comes) -> Comes {
    |f: Fate<Value>|
        may(f) && (constant_in(of) matches Some(c) ==> f == Ok::<Value, Stop>(c) && exists|
            y: means::Term,
        | #[trigger]
            says_term(of.formal(), y))
}

/// A term comes to those.
pub(in crate::kql) proof fn lemma_drawn_of(w: World, of: Term, at: Scope, may: Comes)
    requires
        worth_any(w, of, at, may),
    ensures
        worth_any(w, of, at, drawn_of(of, may)),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        drawn_of(of, may),
    ) by {
        if let Some(c) = constant_in(of) {
            assert forall|y: means::Term| #[trigger] says_term(of.formal(), y) implies y
                == means::Term::Const(c) by {
                lemma_read_as_constant(of.formal(), y);
            }
            lemma_plain_worth_any(w, of, means::Term::Const(c), at);
            assert(comes(w, x, at, just(c)));
        }
        assert(comes(w, x, at, may));
        reveal(comes);
        assert forall|here: Scope| #[trigger] alike(here, at) implies drawn_of(of, may)(
            term(w, x, here),
        ) by {
            assert(may(term(w, x, here)));
            if let Some(c) = constant_in(of) {
                assert(just(c)(term(w, x, here)));
                assert(says_term(of.formal(), x));
            }
        }
    }
}

/// What has a constant and can be read is no call.
pub(in crate::kql) proof fn lemma_constant_is_no_call(of: Term, y: means::Term)
    requires
        constant_in(of) is Some,
        says_term(of.formal(), y),
    ensures
        get(of.formal(), "call"@) is None,
{
    let j = of.formal();
    lemma_read_as_constant(j, y);
    let deep = lemma_read_term(j, y);
    reveal(form::term_form);
    let keys = seq!["const"@, "type"@, "from"@];
    reveal_strlit("const");
    reveal_strlit("type");
    reveal_strlit("from");
    reveal_strlit("call");
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] != "call"@ by {
        assert(keys[i].len() != 4 || keys[i][0] != 'c');
    }
    if form::only(j, keys) {
        lemma_lacks(j, keys, "call"@);
    }
}

// ------------------------------------------------------------------ what comes of it
/// The slice of what is read for a value is one of the outcomes that KQL allows.
proof fn lemma_in_cut(may: Comes, ty: Type, written: bool, a: int, b: int, g: Fate<Value>, u: Value)
    requires
        loose(ty),
        may(g),
        g matches Ok(v) ==> (u == v || (!written && reading(v, true, u))),
    ensures
        list_cut(may, ty, written, a, b)(
            match g {
                Ok(_) => Ok::<Value, Stop>(sliced(u, a, b)),
                Err(stop) => Err(stop),
            },
        ),
{
    let read = readings(may, ty, written, true);
    let h = match g {
        Ok(_) => Ok::<Value, Stop>(u),
        Err(stop) => Err(stop),
    };
    assert(read(h)) by {
        assert(may(g));
    }
}

/// What the made `slice` gives for a value that is drawn.
spec fn cut_at(u: Value, a: int, b: int) -> Value {
    if u is Missing {
        u
    } else {
        Value::List(function::slice(listed(u), a, Some(count_of(listed(u).len() as int, a, b))))
    }
}

/// It is allowed: of a list, of nothing, and of a value that the query does not write.
proof fn lemma_cut_allowed(may: Comes, ty: Type, written: bool, a: int, b: int, u: Value)
    requires
        loose(ty),
        is_a_slice(a, b),
        may(Ok::<Value, Stop>(u)),
        listed(u).len() <= i32::MAX,
        u is List || u is Missing || !written,
    ensures
        list_cut(may, ty, written, a, b)(Ok::<Value, Stop>(cut_at(u, a, b))),
{
    let g = Ok::<Value, Stop>(u);
    if u is Missing {
        lemma_in_cut(may, ty, written, a, b, g, u);
    } else {
        lemma_cut_is_sliced(listed(u), a, b);
        if u is List {
            lemma_in_cut(may, ty, written, a, b, g, u);
        } else {
            assert(one(u) == u);
            assert(listed(u) =~= seq![u]);
            lemma_in_cut(may, ty, written, a, b, g, Value::List(seq![u]));
        }
    }
}

/// The made `slice` of one drawing of the value, whatever the drawing is.
proof fn lemma_one_slice(
    e: Env,
    seen: Comes,
    may: Comes,
    ty: Type,
    written: bool,
    a: int,
    b: int,
    fates: Seq<Fate<Value>>,
    out: Fate<Value>,
)
    requires
        fits(a),
        loose(ty),
        is_a_slice(a, b),
        one_list(seen),
        forall|f: Fate<Value>| #[trigger] seen(f) ==> may(f),
        fates.len() == 3,
        seen(fates[0]),
        fates[1] == Ok::<Value, Stop>(Value::Int(a)),
        counted(seen, a, b)(fates[2]),
        fates[0] matches Ok(u) ==> (u is List || u is Missing || !written),
        out == match in_order(fates) {
            Ok(values) => called(e, means::Function::Slice, false)(values),
            Err(stop) => Err(stop),
        },
    ensures
        list_cut(may, ty, written, a, b)(out),
{
    lemma_three(fates);
    assert(may(fates[0]));
    match fates[0] {
        Ok(u) => {
            if u is Missing {
                if let Err(other) = fates[2] {
                    assert(seen(fates[0]));
                }
                lemma_slice_of_nothing(e, seq![u, Value::Int(a), fates[2]->Ok_0]);
                assert(in_order(fates) == Ok::<Seq<Value>, Stop>(
                    seq![u, Value::Int(a), fates[2]->Ok_0],
                ));
            } else {
                let k = count_of(listed(u).len() as int, a, b);
                assert(fates[2] == Ok::<Value, Stop>(Value::Int(k)));
                assert(fits(k));
                lemma_slice_gives(e, u, a, k);
            }
            lemma_cut_allowed(may, ty, written, a, b, u);
        },
        Err(stop) => {
            if let Err(other) = fates[2] {
                assert(seen(fates[0]));
            }
            assert(out == fates[0]);
            lemma_in_cut(may, ty, written, a, b, fates[0], Value::Missing);
        },
    }
}

/// `slice` of nothing is nothing, whatever the count.
#[verifier::spinoff_prover]
proof fn lemma_slice_of_nothing(e: Env, args: Seq<Value>)
    requires
        args.len() == 3,
        args[0] is Missing,
    ensures
        called(e, means::Function::Slice, false)(args) == Ok::<Value, Stop>(Value::Missing),
{
    assert(some_missing(args));
    reveal(call);
}

/// `slice` of a value from a place, so many.
#[verifier::spinoff_prover]
proof fn lemma_slice_gives(e: Env, u: Value, a: int, k: int)
    requires
        fits(a),
        fits(k),
    ensures
        called(e, means::Function::Slice, false)(seq![u, Value::Int(a), Value::Int(k)]) == Ok::<
            Value,
            Stop,
        >(
            if u is Missing {
                u
            } else {
                Value::List(function::slice(listed(u), a, Some(k)))
            },
        ),
{
    let args = seq![u, Value::Int(a), Value::Int(k)];
    assert(args[0] == u && args[1] == Value::Int(a) && args[2] == Value::Int(k));
    if u is Missing {
        assert(some_missing(args));
        reveal(call);
    } else {
        assert(!some_missing(args));
        assert(function(e, means::Function::Slice, args, nothing_own()) == Ok::<Value, Stop>(
            Value::List(function::slice(listed(u), a, Some(k))),
        )) by {
            reveal(function);
        }
        reveal(call);
    }
}

/// `slice` of the value itself: of a list, or of what the query does not write.
pub(in crate::kql) proof fn lemma_sliced_itself(
    w: World,
    r: Term,
    of: Term,
    from: Term,
    count: Term,
    at: Scope,
    seen: Comes,
    may: Comes,
    ty: Type,
    written: bool,
    a: int,
    b: int,
)
    requires
        fits(a),
        loose(ty),
        is_a_slice(a, b),
        one_list(seen),
        forall|f: Fate<Value>| #[trigger] seen(f) ==> may(f),
        forall|u: Value| #[trigger]
            seen(Ok::<Value, Stop>(u)) ==> u is List || u is Missing || !written,
        made_call(r, means::Function::Slice, seq![of, from, count]),
        worth_any(w, of, at, seen),
        worth_any(w, from, at, just(Value::Int(a))),
        worth_any(w, count, at, counted(seen, a, b)),
    ensures
        worth_any(w, r, at, list_cut(may, ty, written, a, b)),
{
    let f = means::Function::Slice;
    let all = seq![seen, just(Value::Int(a)), counted(seen, a, b)];
    let more = list_cut(may, ty, written, a, b);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(all, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(all, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(all[0](fates[0]) && all[1](fates[1]) && all[2](fates[2]));
        lemma_one_slice(w.env, seen, may, ty, written, a, b, fates, out);
    }
    lemma_comes_through(w, r, f, seq![of, from, count], at, all, more);
}

// ------------------------------------------------------------------ the test
/// The JSON of a value that is no list and no `real` does not begin as a list's does.
proof fn lemma_not_bracketed(v: Value)
    requires
        !(v is List),
        !(v is Missing),
        !(v is Real),
    ensures
        !bracketed(v),
{
    reveal_strlit("[");
    reveal_strlit("true");
    reveal_strlit("false");
    let s = json_text(shown(v));
    match v {
        Value::Bool(x) => {
            assert(s[0] == 't' || s[0] == 'f');
        },
        Value::Int(n) => {
            if n < 0 {
                assert(s[0] == '-');
            } else {
                lemma_decimal(n as nat);
                assert(s[0] != '[');
            }
        },
        Value::Map(_) => {
            assert(s[0] == '{');
        },
        Value::Real(_) => {},
        _ => {
            assert(s[0] == '"');
        },
    }
    if bracketed(v) {
        assert(s.take(1)[0] == '[');
    }
}

/// The text that `to_json` gives of each outcome.
spec fn as_json(seen: Comes) -> Comes {
    |f: Fate<Value>|
        exists|g: Fate<Value>| #[trigger]
            seen(g) && f == match g {
                Ok(u) => Ok::<Value, Stop>(
                    if u is Missing {
                        u
                    } else {
                        Value::Str(json_text(shown(u)))
                    },
                ),
                Err(stop) => Err(stop),
            }
}

/// What the test of a list may give: it holds of a list, and of no other value that is there.
spec fn asked(seen: Comes) -> May {
    |t: Fate<Truth>|
        exists|g: Fate<Value>| #[trigger]
            seen(g) && match g {
                Ok(u) => t matches Ok(x) && (u is List ==> x is True) && (!(u is List) && !(
                u is Missing) && !(u is Real) ==> !(x is True)),
                Err(stop) => t == Err::<Truth, Stop>(stop),
            }
}

proof fn lemma_as_json(w: World, r: Term, of: Term, at: Scope, seen: Comes)
    requires
        made_call(r, means::Function::ToJson, seq![of]),
        worth_any(w, of, at, seen),
    ensures
        worth_any(w, r, at, as_json(seen)),
{
    let f = means::Function::ToJson;
    let may = seq![seen];
    let more = as_json(seen);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]));
        lemma_single(fates);
        if let Ok(u) = fates[0] {
            let args = seq![u];
            assert(args[0] == u);
            reveal(call);
            reveal(function);
            if u is Missing {
                assert(some_missing(args));
            } else {
                assert(!some_missing(args));
            }
        }
        assert(seen(fates[0]));
    }
    lemma_comes_through(w, r, f, seq![of], at, may, more);
}

/// The test of one text against the bracket.
proof fn lemma_begins_test(w: World, v: Value)
    requires
        !(v is Missing),
    ensures
        (test(
            w.env,
            w.module.tokenizers,
            usual_test(means::Op::Prefix, Folds::Exact, Truth::False),
            Value::Str(json_text(shown(v))),
            seq![Value::Str("["@)],
        ) is True) == bracketed(v),
{
    let text = Value::Str(json_text(shown(v)));
    let bracket = Value::Str("["@);
    let p = usual_test(means::Op::Prefix, Folds::Exact, Truth::False);
    let q = plain(means::Op::Prefix, Folds::Exact);
    let tokenizers = w.module.tokenizers;
    assert(compare(w.env, tokenizers, q, text, bracket) == compare(
        w.env,
        tokenizers,
        p,
        text,
        bracket,
    ));
    lemma_begins(w, means::Op::Prefix, json_text(shown(v)));
    assert(one(text) == text);
    assert(listed(one(text)) =~= seq![text]);
    assert(seq![bracket][0] == bracket);
    assert((compare(w.env, tokenizers, q, text, bracket) is True) == bracketed(v)) by {
        assert(listed(one(text))[0] == text);
    }
    lemma_test_of_one(w, p, text, bracket);
}

/// A usual test of one text against one is its comparison.
#[verifier::spinoff_prover]
proof fn lemma_test_of_one(w: World, p: means::Test, v: Value, x: Value)
    requires
        usual(p),
        v is Str,
        x is Str,
    ensures
        (test(w.env, w.module.tokenizers, p, v, seq![x]) is True) == (compare(
            w.env,
            w.module.tokenizers,
            p,
            v,
            x,
        ) is True),
{
    let values = seq![x];
    assert(values[0] == x);
    lemma_compared(values);
    lemma_test_holds(w, p, v, values);
    assert(one(v) == v);
    assert(listed(one(v)) =~= seq![v]);
    assert(listed(one(v))[0] == v);
    if compare(w.env, w.module.tokenizers, p, v, x) is True {
        assert(meets(w, p, listed(one(v))[0], compared_with(values, Elements::Any)[0]));
    }
}

/// The choice between the slice of a list and nothing.
pub(in crate::kql) proof fn lemma_asked_and_sliced(
    w: World,
    r: Term,
    of: Term,
    from: Term,
    count: Term,
    shown_as: Term,
    bracket: Term,
    op: Op,
    is_list: Predicate,
    cut: Term,
    at: Scope,
    seen: Comes,
    may: Comes,
    ty: Type,
    written: bool,
    a: int,
    b: int,
)
    requires
        fits(a),
        loose(ty),
        is_a_slice(a, b),
        one_list(seen),
        forall|f: Fate<Value>| #[trigger] seen(f) ==> may(f),
        // What the query writes is no `real`.
        written ==> forall|u: Value| #[trigger] seen(Ok::<Value, Stop>(u)) ==> !(u is Real),
        // What the query writes is the one value that is drawn.
        written ==> forall|u: Value, v: Value| #[trigger]
            seen(Ok::<Value, Stop>(u)) && #[trigger] seen(Ok::<Value, Stop>(v)) ==> u == v,
        made_call(shown_as, means::Function::ToJson, seq![of]),
        made_call(cut, means::Function::Slice, seq![of, from, count]),
        op matches Op::Prefix(case) && case.formal() == Case::Exact.formal(),
        compares(
            is_list.formal(),
            shown_as.formal(),
            op,
            each(seq![bracket]),
            Truth::False.formal(),
        ),
        forall|x: means::Term| #[trigger]
            says_term(bracket.formal(), x) ==> x == means::Term::Const(Value::Str("["@)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(is_list, cut)],
                ps,
            ) && other is None),
        worth_any(w, of, at, seen),
        worth_any(w, from, at, just(Value::Int(a))),
        worth_any(w, count, at, counted(seen, a, b)),
    ensures
        worth_any(w, r, at, list_cut(may, ty, written, a, b)),
{
    let cut_may = |f: Fate<Value>| cut_of_drawn(seen, may, ty, written, a, b, f);
    lemma_cut_of_drawn(w, cut, of, from, count, at, seen, may, ty, written, a, b);
    lemma_asked(w, is_list, shown_as, of, bracket, op, at, seen);
    let cases = seq![(is_list, cut)];
    let both = seq![(asked(seen), cut_may)];
    assert(cases[0] == (is_list, cut) && both[0] == (asked(seen), cut_may));
    lemma_choose_worth_any(w, r, cases, None, at, both, None);
    let more = list_cut(may, ty, written, a, b);
    assert forall|out: Fate<Value>| #[trigger] chosen(both, None)(out) implies more(out) by {
        reveal_with_fuel(chooses, 2);
        assert(both.drop_first().len() == 0);
        lemma_chosen_cut(seen, may, ty, written, a, b, out);
    }
    lemma_wider_worth_any(w, r, at, chosen(both, None), more);
}

/// The test gives nothing of one value that is no list. The text of a `real` that is no number
/// is not said, so this says nothing of a `real`.
pub(in crate::kql) proof fn lemma_tells_none(
    w: World,
    r: Term,
    of: Term,
    from: Term,
    count: Term,
    shown_as: Term,
    bracket: Term,
    op: Op,
    is_list: Predicate,
    cut: Term,
    at: Scope,
    v: Value,
)
    requires
        !(v is List),
        !(v is Missing),
        !(v is Real),
        made_call(shown_as, means::Function::ToJson, seq![of]),
        made_call(cut, means::Function::Slice, seq![of, from, count]),
        op matches Op::Prefix(case) && case.formal() == Case::Exact.formal(),
        compares(
            is_list.formal(),
            shown_as.formal(),
            op,
            each(seq![bracket]),
            Truth::False.formal(),
        ),
        forall|x: means::Term| #[trigger]
            says_term(bracket.formal(), x) ==> x == means::Term::Const(Value::Str("["@)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(is_list, cut)],
                ps,
            ) && other is None),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, Value::Missing),
{
    let seen = just(v);
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        seen,
    ) by {
        assert(gives(w, x, at, v));
        reveal(gives);
        reveal(comes);
        assert forall|here: Scope| #[trigger] alike(here, at) implies seen(term(w, x, here)) by {
            assert(term(w, x, here) == Ok::<Value, Stop>(v));
        }
    }
    let any = |f: Fate<Value>| true;
    assert forall|x: means::Term| #[trigger] says_term(cut.formal(), x) implies comes(
        w,
        x,
        at,
        any,
    ) by {
        reveal(comes);
    }
    lemma_asked(w, is_list, shown_as, of, bracket, op, at, seen);
    let cases = seq![(is_list, cut)];
    let both = seq![(asked(seen), any)];
    assert(cases[0] == (is_list, cut) && both[0] == (asked(seen), any));
    lemma_choose_worth_any(w, r, cases, None, at, both, None);
    let none = just(Value::Missing);
    assert forall|out: Fate<Value>| #[trigger] chosen(both, None)(out) implies none(out) by {
        reveal_with_fuel(chooses, 2);
        assert(both.drop_first().len() == 0);
    }
    lemma_wider_worth_any(w, r, at, chosen(both, None), none);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Missing,
    ) by {
        assert(comes(w, x, at, none));
        reveal(gives);
        reveal(comes);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == Value::Missing) by {
            assert(none(term(w, x, here)));
        }
    }
}

/// What the `slice` under the test comes to: where the drawing is a list, nothing or not written,
/// an allowed outcome; else the slice of the list of the one written value.
spec fn cut_of_drawn(
    seen: Comes,
    may: Comes,
    ty: Type,
    written: bool,
    a: int,
    b: int,
    f: Fate<Value>,
) -> bool {
    ||| list_cut(may, ty, written, a, b)(f)
    ||| written && exists|u: Value| #[trigger]
        seen(Ok::<Value, Stop>(u)) && !(u is List) && !(u is Missing)
}

proof fn lemma_cut_of_drawn(
    w: World,
    cut: Term,
    of: Term,
    from: Term,
    count: Term,
    at: Scope,
    seen: Comes,
    may: Comes,
    ty: Type,
    written: bool,
    a: int,
    b: int,
)
    requires
        fits(a),
        loose(ty),
        is_a_slice(a, b),
        one_list(seen),
        forall|f: Fate<Value>| #[trigger] seen(f) ==> may(f),
        made_call(cut, means::Function::Slice, seq![of, from, count]),
        worth_any(w, of, at, seen),
        worth_any(w, from, at, just(Value::Int(a))),
        worth_any(w, count, at, counted(seen, a, b)),
    ensures
        worth_any(w, cut, at, |f: Fate<Value>| cut_of_drawn(seen, may, ty, written, a, b, f)),
{
    let f = means::Function::Slice;
    let all = seq![seen, just(Value::Int(a)), counted(seen, a, b)];
    let more = |f: Fate<Value>| cut_of_drawn(seen, may, ty, written, a, b, f);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(all, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(all, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(all[0](fates[0]) && all[1](fates[1]) && all[2](fates[2]));
        if fates[0] matches Ok(u) && !(u is List) && !(u is Missing) && written {
            assert(seen(Ok::<Value, Stop>(fates[0]->Ok_0)));
        } else {
            lemma_one_slice(w.env, seen, may, ty, written, a, b, fates, out);
        }
    }
    lemma_comes_through(w, cut, f, seq![of, from, count], at, all, more);
}

/// Each outcome of the test is one of those.
#[verifier::spinoff_prover]
proof fn lemma_tried_is_asked(w: World, seen: Comes, t: Fate<Truth>)
    requires
        tried(
            w.env,
            w.module.tokenizers,
            usual_test(means::Op::Prefix, Folds::Exact, Truth::False),
            as_json(seen),
            seq![just(Value::Str("["@))],
        )(t),
    ensures
        asked(seen)(t),
{
    let text = Value::Str("["@);
    let given = seq![just(text)];
    let p = usual_test(means::Op::Prefix, Folds::Exact, Truth::False);
    let (h, fates) = choose|h: Fate<Value>, fates: Seq<Fate<Value>>|
        #![trigger as_json(seen)(h), drawn(given, fates)]
        as_json(seen)(h) && drawn(given, fates) && t == compared(
            w.env,
            w.module.tokenizers,
            p,
            h,
            in_order(fates),
        );
    assert(given[0](fates[0]));
    lemma_single(fates);
    assert(in_order(fates) == Ok::<Seq<Value>, Stop>(seq![text]));
    let g = choose|g: Fate<Value>| #[trigger]
        seen(g) && h == match g {
            Ok(u) => Ok::<Value, Stop>(
                if u is Missing {
                    u
                } else {
                    Value::Str(json_text(shown(u)))
                },
            ),
            Err(stop) => Err(stop),
        };
    if let Ok(u) = g {
        if !(u is Missing) {
            lemma_begins_test(w, u);
            if u is List {
                lemma_list_is_bracketed(u);
            } else if !(u is Real) {
                lemma_not_bracketed(u);
            }
        }
    }
    assert(seen(g));
}

#[verifier::spinoff_prover]
proof fn lemma_asked(
    w: World,
    is_list: Predicate,
    shown_as: Term,
    of: Term,
    bracket: Term,
    op: Op,
    at: Scope,
    seen: Comes,
)
    requires
        made_call(shown_as, means::Function::ToJson, seq![of]),
        op matches Op::Prefix(case) && case.formal() == Case::Exact.formal(),
        compares(
            is_list.formal(),
            shown_as.formal(),
            op,
            each(seq![bracket]),
            Truth::False.formal(),
        ),
        forall|x: means::Term| #[trigger]
            says_term(bracket.formal(), x) ==> x == means::Term::Const(Value::Str("["@)),
        worth_any(w, of, at, seen),
    ensures
        may_be(w, is_list, at, asked(seen)),
{
    let values = seq![bracket];
    let text = Value::Str("["@);
    let given = seq![just(text)];
    let how = means::Op::Prefix;
    let p = usual_test(how, Folds::Exact, Truth::False);
    lemma_as_json(w, shown_as, of, at, seen);
    lemma_plain_worth_any(w, bracket, means::Term::Const(text), at);
    Case::Exact.lemma_reads();
    assert(op_says(op, how) && case_says(op, means::Choice::Set(Folds::Exact)));
    assert(values[0] == bracket && given[0] == just(text));
    lemma_usual_test_may_be(
        w,
        is_list,
        shown_as,
        op,
        values,
        Truth::False,
        how,
        Folds::Exact,
        at,
        as_json(seen),
        given,
    );
    let out = tried(w.env, w.module.tokenizers, p, as_json(seen), given);
    assert forall|t: Fate<Truth>| #[trigger] out(t) implies asked(seen)(t) by {
        lemma_tried_is_asked(w, seen, t);
    }
    lemma_wider_may_be(w, is_list, at, out, asked(seen));
}

proof fn lemma_chosen_cut(
    seen: Comes,
    may: Comes,
    ty: Type,
    written: bool,
    a: int,
    b: int,
    out: Fate<Value>,
)
    requires
        loose(ty),
        one_list(seen),
        forall|f: Fate<Value>| #[trigger] seen(f) ==> may(f),
        written ==> forall|u: Value| #[trigger] seen(Ok::<Value, Stop>(u)) ==> !(u is Real),
        written ==> forall|u: Value, v: Value| #[trigger]
            seen(Ok::<Value, Stop>(u)) && #[trigger] seen(Ok::<Value, Stop>(v)) ==> u == v,
        (out matches Err(stop) && asked(seen)(Err::<Truth, Stop>(stop))) || (asked(seen)(
            Ok::<Truth, Stop>(Truth::True),
        ) && cut_of_drawn(seen, may, ty, written, a, b, out)) || ((asked(seen)(
            Ok::<Truth, Stop>(Truth::False),
        ) || asked(seen)(Ok::<Truth, Stop>(Truth::Unknown))) && out == Ok::<Value, Stop>(
            Value::Missing,
        )),
    ensures
        list_cut(may, ty, written, a, b)(out),
{
    let more = list_cut(may, ty, written, a, b);
    if out matches Err(stop) && asked(seen)(Err::<Truth, Stop>(out->Err_0)) {
        let g = choose|g: Fate<Value>| #[trigger]
            seen(g) && match g {
                Ok(u) => false,
                Err(stop) => stop == out->Err_0,
            };
        assert(may(g));
        lemma_in_cut(may, ty, written, a, b, g, Value::Missing);
    } else if asked(seen)(Ok::<Truth, Stop>(Truth::True)) && cut_of_drawn(
        seen,
        may,
        ty,
        written,
        a,
        b,
        out,
    ) {
        if !more(out) {
            let u = choose|u: Value| #[trigger]
                seen(Ok::<Value, Stop>(u)) && !(u is List) && !(u is Missing);
            let g = choose|g: Fate<Value>| #[trigger]
                seen(g) && match g {
                    Ok(v) => !(v is List) && v is Missing || v is List,
                    Err(stop) => false,
                };
            let v = g->Ok_0;
            assert(seen(Ok::<Value, Stop>(v)));
            assert(u == v);
        }
    } else {
        let t = if asked(seen)(Ok::<Truth, Stop>(Truth::False)) {
            Truth::False
        } else {
            Truth::Unknown
        };
        assert(asked(seen)(Ok::<Truth, Stop>(t)));
        let g = choose|g: Fate<Value>| #[trigger]
            seen(g) && match g {
                Ok(v) => !(v is List),
                Err(stop) => false,
            };
        let v = g->Ok_0;
        assert(seen(g) && g is Ok && !(v is List));
        assert(sliced(v, a, b) == Value::Missing);
        assert(may(g));
        lemma_in_cut(may, ty, written, a, b, g, v);
    }
}

/// What `array_slice` of the converted values gives is the word.
proof fn lemma_a_slice(
    rows: RowsSay,
    of: (Term, Type),
    from: (Term, Type),
    to: (Term, Type),
    list: Term,
    first: Term,
    last: Term,
    r: Worded,
)
    requires
        list == of.0,
        the_number(from.1, constant_in(from.0)) is Some ==> first == from.0,
        the_number(to.1, constant_in(to.0)) is Some ==> last == to.0,
        match r {
            Worded::Is(x) => {
                &&& plainly(x.formal())
                &&& no_constant(x.formal())
                &&& constant_int(first) matches Some(a) && (constant_int(last) matches Some(b)
                    ==> is_a_slice(a, b) ==> forall|
                    w: World,
                    at: Scope,
                    v: Comes,
                    ty: Type,
                    wr: bool,
                |
                    loose(ty) && one_list(v) && (wr ==> told_apart(constant_in(list)))
                        && #[trigger] worth_any(w, list, at, v) ==> worth_any(
                        w,
                        x,
                        at,
                        #[trigger] list_cut(v, ty, wr, a, b),
                    ))
            },
            Worded::Not => !(constant_int(first) matches Some(a) && (constant_int(
                last,
            ) matches Some(b) && is_a_slice(a, b))),
            _ => false,
        },
    ensures
        is_the_word(rows, Wording::Slice, seq![of, from, to], r),
{
    let word = Wording::Slice;
    let whole = seq![of, from, to];
    let (types, consts) = (types_in(whole), constants_in(whole));
    assert(whole[0] == of && whole[1] == from && whole[2] == to);
    assert(types[0] == of.1 && types[1] == from.1 && types[2] == to.1);
    assert(consts[0] == constant_in(of.0) && consts[1] == constant_in(from.0) && consts[2]
        == constant_in(to.0));
    // Where the proof covers the call, the two places are read as written.
    assert forall|q: Asked, vs: Seq<Comes>|
        are_read(whole) && #[trigger] fits_word(q, word, vs, types, consts) implies {
        &&& constant_int(first) == Some(the_number(types[1], consts[1])->0)
        &&& constant_int(last) == Some(the_number(types[2], consts[2])->0)
        &&& is_a_slice(the_number(types[1], consts[1])->0, the_number(types[2], consts[2])->0)
    } by {
        assert(is_counted(whole[1].0) && is_counted(whole[2].0));
        lemma_written_number(from.0, the_number(types[1], consts[1])->0);
        lemma_written_number(to.0, the_number(types[2], consts[2])->0);
    }
    match r {
        Worded::Is(x) => {
            assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                #![trigger asks(q, w, at), all_worth(w, at, whole, vs)]
                q.rows == rows && asks(q, w, at) && all_worth(w, at, whole, vs) && fits_word(
                    q,
                    word,
                    vs,
                    types,
                    consts,
                ) && are_settled(vs, consts) && are_read(whole) implies worth_any(
                w,
                x,
                at,
                word_value(q, word, vs, types, consts),
            ) by {
                assert(worth_any(w, whole[0].0, at, vs[0]));
                let (a, b) = (
                    the_number(types[1], consts[1])->0,
                    the_number(types[2], consts[2])->0,
                );
                let wr = consts[0] is Some;
                assert(wr ==> told_apart(constant_in(list)));
                assert(worth_any(w, x, at, list_cut(vs[0], types[0], wr, a, b)));
            }
        },
        _ => {},
    }
}

} // verus!
/// `array_slice(of, from, to)`.
#[verus_spec(r =>
    requires
        plainly(of.0.formal()),
        plainly(from.0.formal()),
        plainly(to.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Slice, seq![of, from, to], r),
)]
pub(super) fn cut_of(
    profile: &Profile,
    of: (Term, Type),
    from: (Term, Type),
    to: (Term, Type),
) -> Worded {
    proof_decl! { let ghost whole = seq![of, from, to]; }
    let held = converted(profile, of.0, of.1, Type::Dyn);
    let first = converted(profile, from.0, from.1, Type::Long);
    let last = converted(profile, to.0, to.1, Type::Long);
    proof_decl! { let ghost (held_was, first_was, last_was) = (held, first, last); }
    proof! {
        // A place that is a number is written as it was, and read as it.
        if let Some(n) = the_number(from.1, constant_in(from.0)) {
            lemma_written_number(from.0, n);
        }
        if let Some(n) = the_number(to.1, constant_in(to.0)) {
            lemma_written_number(to.0, n);
        }
    }
    let r = match texts::array_slice(held, first, &last) {
        Some(x) => Worded::Is(x),
        None => Worded::Not,
    };
    proof! {
        lemma_a_slice(profile.says().rows, of, from, to, held_was, first_was, last_was, r);
        assert(whole == seq![of, from, to]);
    }
    r
}
