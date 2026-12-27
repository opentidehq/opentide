//! What the proofs of the functions of texts, lists and dates share, and the
//! proofs of those of texts.
//!
//! Only ghost code but for a few small functions that build a term.

#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Expr, Kind, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{between, call, extreme, function, length, present, unit_len};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, TextUnit as Unit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_functions, agrees_text_functions, calls, cols_of, has_code, column_in, const_of, covered, fits, fits_64, gives_expr, int_of, keeps, shaped,
    steady, textual, typed, whole_literal,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::once::{held_as, holding, lemma_held, premises};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::{
    calls as is_call, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option,
    made_call, of_calls,
};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, each, plainly, put_in, says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

/// The names of functions and of the keys of their options, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! function_names {
    () => {
        verus_proof_expr! {{
            reveal_strlit("abs"); reveal_strlit("acos"); reveal_strlit("acosh");
            reveal_strlit("asin"); reveal_strlit("asinh"); reveal_strlit("atan");
            reveal_strlit("atan2"); reveal_strlit("atanh"); reveal_strlit("bit_length");
            reveal_strlit("bucket"); reveal_strlit("byte_length"); reveal_strlit("case");
            reveal_strlit("cbrt"); reveal_strlit("ceil"); reveal_strlit("chunk");
            reveal_strlit("cidr_match"); reveal_strlit("clamp"); reveal_strlit("clamp_max");
            reveal_strlit("clamp_min"); reveal_strlit("coalesce"); reveal_strlit("concat");
            reveal_strlit("contains"); reveal_strlit("copy_sign"); reveal_strlit("cos");
            reveal_strlit("cosh"); reveal_strlit("date_diff"); reveal_strlit("date_extract");
            reveal_strlit("date_format"); reveal_strlit("date_parse");
            reveal_strlit("date_trunc"); reveal_strlit("day_name"); reveal_strlit("e");
            reveal_strlit("ends_with"); reveal_strlit("exp"); reveal_strlit("field_extract");
            reveal_strlit("floor"); reveal_strlit("from_base64"); reveal_strlit("greatest");
            reveal_strlit("hash"); reveal_strlit("hypot"); reveal_strlit("json_extract");
            reveal_strlit("kql"); reveal_strlit("least"); reveal_strlit("left");
            reveal_strlit("length"); reveal_strlit("locate"); reveal_strlit("log");
            reveal_strlit("log10"); reveal_strlit("ltrim"); reveal_strlit("match");
            reveal_strlit("match_phrase"); reveal_strlit("md5"); reveal_strlit("month_name");
            reveal_strlit("mv_append"); reveal_strlit("mv_avg"); reveal_strlit("mv_concat");
            reveal_strlit("mv_contains"); reveal_strlit("mv_count");
            reveal_strlit("mv_dedupe"); reveal_strlit("mv_difference");
            reveal_strlit("mv_first"); reveal_strlit("mv_intersection");
            reveal_strlit("mv_intersects"); reveal_strlit("mv_last"); reveal_strlit("mv_max");
            reveal_strlit("mv_min"); reveal_strlit("mv_slice"); reveal_strlit("mv_sort");
            reveal_strlit("mv_sum"); reveal_strlit("mv_union"); reveal_strlit("now");
            reveal_strlit("pi"); reveal_strlit("pow"); reveal_strlit("qstr");
            reveal_strlit("repeat"); reveal_strlit("replace"); reveal_strlit("reverse");
            reveal_strlit("right"); reveal_strlit("round"); reveal_strlit("round_to");
            reveal_strlit("rtrim"); reveal_strlit("scalb"); reveal_strlit("sha1");
            reveal_strlit("sha256"); reveal_strlit("signum"); reveal_strlit("sin");
            reveal_strlit("sinh"); reveal_strlit("space"); reveal_strlit("split");
            reveal_strlit("sqrt"); reveal_strlit("starts_with"); reveal_strlit("substring");
            reveal_strlit("tan"); reveal_strlit("tanh"); reveal_strlit("tau");
            reveal_strlit("tbucket"); reveal_strlit("to_aggregate_metric_double");
            reveal_strlit("to_base64"); reveal_strlit("to_boolean");
            reveal_strlit("to_counter"); reveal_strlit("to_date_nanos");
            reveal_strlit("to_dateperiod"); reveal_strlit("to_datetime");
            reveal_strlit("to_degrees"); reveal_strlit("to_dense_vector");
            reveal_strlit("to_double"); reveal_strlit("to_exponential_histogram");
            reveal_strlit("to_gauge"); reveal_strlit("to_integer"); reveal_strlit("to_ip");
            reveal_strlit("to_long"); reveal_strlit("to_lower"); reveal_strlit("to_radians");
            reveal_strlit("to_string"); reveal_strlit("to_tdigest"); reveal_strlit("to_text");
            reveal_strlit("to_timeduration"); reveal_strlit("to_unsigned_long");
            reveal_strlit("to_upper"); reveal_strlit("to_version"); reveal_strlit("trim");
            reveal_strlit("url_decode"); reveal_strlit("url_encode");
            reveal_strlit("url_encode_component");
        }}
    };
}

#[cfg(verus_keep_ghost)]
pub(super) use function_names;

verus! {

// A call of the query ----------------------------------------------------------------
/// A call that neither is `CASE` nor reads text for words has what [`meaning::called`]
/// gives for the values of its arguments.
pub(super) proof fn lemma_call_value(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ != "case"@,
        !meaning::is_full_text(c.name@),
        c.name@.len() > 0,
        c.name@[0] != '?',
    ensures
        meaning::value(q, of) == meaning::called(
            q,
            c,
            meaning::values_to(q, of, c.args@.len()),
            meaning::argument_types(q, c),
            meaning::argument_ids(q, c),
        ),
        meaning::values_to(q, of, c.args@.len()).len() == c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> #[trigger] meaning::values_to(q, of, c.args@.len())[i]
                == meaning::value(q, c.args@[i]),
{
    meaning::lemma_values_to(q, of, c.args@.len());
    assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] meaning::values_to(
        q,
        of,
        c.args@.len(),
    )[i] == meaning::value(q, c.args@[i]) by {
        assert(meaning::value_at(q, of, i) == meaning::value(q, c.args@[i]));
    }
}

/// What an argument of a call is worth where the call is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_argument(
    before: Lower<'_>,
    l: Lower<'_>,
    r: Val,
    of: Expr,
    c: Call,
    i: int,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says == Says::Call(c),
        0 <= i < c.args@.len(),
        keeps(before, l),
        gives_expr(l, r, c.args@[i], stands),
        fits(before, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        crate::made::plainly(r.term.formal()),
        stays_worth(w, r.term, at, meaning::value(q, c.args@[i])),
        r.one ==> !(meaning::value(q, c.args@[i]) is List),
        typed(q.cols, c.args@[i]),
        shaped(q.cols, r, c.args@[i]),
{
    hide(meaning::value);
    lemma_part(q, of, c, i, stands);
    assert(fits(l, q, w, at));
    assert(stays_worth(w, r.term, at, meaning::value(q, c.args@[i])));
}

/// What holds of a call that is covered holds of each argument.
pub(super) proof fn lemma_part(q: Asked, of: Expr, c: Call, i: int, stands: Stands)
    requires
        of.says == Says::Call(c),
        0 <= i < c.args@.len(),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        covered(q, stands.choosing, c.args@[i]),
        steady(q, stands, c.args@[i]),
        typed(q.cols, c.args@[i]),
{
    let a = c.args@[i];
}

/// What is known of a call beside its term, where the lowering gives it this
/// type and no constant and no column.
pub(super) proof fn lemma_shaped_call(cols: meaning::Columns, r: Val, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        r.ty == meaning::type_of(cols, of),
        r.one ==> meaning::single(cols, of),
        const_of(r.term) is None,
        column_in(r.term) is None,
    ensures
        shaped(cols, r, of),
{
}

// Calls that a module writes ---------------------------------------------------------
/// A call without options has no constant and no column.
pub(super) proof fn lemma_no_column(j: formal::Json, name: Text, args: formal::Json)
    requires
        j == call_json(name, args),
    ensures
        opentide_semantics::canonical::get(j, "const"@) is None,
        opentide_semantics::canonical::get(j, "field"@) is None,
{
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls(name, args);
}

/// A call with one option is read with its arguments, and has the option.
pub(super) proof fn lemma_one_option(
    first: formal::Json,
    name: Text,
    args: formal::Json,
    key: Text,
    v: formal::Json,
    r: formal::Json,
)
    requires
        first == call_json(name, args),
        put_in(first, key, v, r),
        !of_calls(key),
        key != "row"@,
    ensures
        is_call(r, name, args),
        opentide_semantics::canonical::get(r, key) == Some(v),
        opentide_semantics::canonical::get(r, "const"@) is None,
        opentide_semantics::canonical::get(r, "field"@) is None,
        crate::made::plainly(first) ==> crate::made::plainly(r),
{
    reveal_strlit("row");
    lemma_calls(name, args);
    lemma_option(first, name, args, key, v, r);
}

// Counting code points ---------------------------------------------------------------
/// In code points a text is as long as it has characters.
pub(super) proof fn lemma_chars(s: Text)
    ensures
        length(s, Unit::Char) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_chars(s.drop_last());
        assert(unit_len(s.last(), Unit::Char) == 1);
    }
}

/// Where a place is within a text.
pub(super) open spec fn within(at: int, len: int) -> int {
    if at < 0 {
        0
    } else if at > len {
        len
    } else {
        at
    }
}

/// The characters between two places.
pub(super) proof fn lemma_between(s: Text, start: int, stop: int)
    ensures
        between(s, Unit::Char, start, stop) == s.subrange(
            within(start, s.len() as int),
            if within(stop, s.len() as int) < within(start, s.len() as int) {
                within(start, s.len() as int)
            } else {
                within(stop, s.len() as int)
            },
        ),
    decreases s.len(),
{
    let lo = within(start, s.len() as int);
    let hi = if within(stop, s.len() as int) < lo {
        lo
    } else {
        within(stop, s.len() as int)
    };
    if s.len() == 0 {
        assert(s =~= s.subrange(lo, hi));
    } else {
        let head = s.drop_last();
        lemma_between(head, start, stop);
        lemma_chars(head);
        lemma_chars(s);
        let low = within(start, head.len() as int);
        let high = if within(stop, head.len() as int) < low {
            low
        } else {
            within(stop, head.len() as int)
        };
        let before = between(head, Unit::Char, start, stop);
        assert(before == head.subrange(low, high));
        if start <= head.len() && s.len() <= stop {
            assert(before.push(s.last()) =~= s.subrange(lo, hi));
        } else {
            assert(before =~= s.subrange(lo, hi));
        }
    }
}


/// Nothing is held of one argument that is written as it is.
pub(super) proof fn lemma_held_nothing(of: Val)
    ensures
        held_as(seq![of], seq![of], Seq::empty()),
{
}

/// `length` and `substring` in code points are read as such.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_by_chars(first: Term, r: Term, name: Text, args: Seq<Term>)
    requires
        first.formal() == call_json(name, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "unit"@, formal::Json::Str("char"@), r.formal()),
    ensures
        plainly(r.formal()),
        opentide_semantics::canonical::get(r.formal(), "const"@) is None,
        opentide_semantics::canonical::get(r.formal(), "field"@) is None,
        name == "substring"@ ==> made_call(
            r,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            args,
        ),
        name == "length"@ ==> made_call(
            r,
            means::Function::Length { unit: means::Choice::Set(Unit::Char) },
            args,
        ),
{
    function_names!();
    reveal_strlit("unit");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_one_option(
        first.formal(),
        name,
        each(args),
        "unit"@,
        formal::Json::Str("char"@),
        r.formal(),
    );
    if name == "substring"@ {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == (means::Function::Substring {
            unit: means::Choice::Set(Unit::Char),
        }) && terms_say(each(args), xs)) by {
            let deep = lemma_called(r.formal(), name, each(args), x);
            Unit::Char.lemma_reads();
            reveal(form::function_form);
            reveal(form::substring_form);
        }
    }
    if name == "length"@ {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == (means::Function::Length {
            unit: means::Choice::Set(Unit::Char),
        }) && terms_say(each(args), xs)) by {
            let deep = lemma_called(r.formal(), name, each(args), x);
            Unit::Char.lemma_reads();
            reveal(form::function_form);
            reveal(form::length_form);
        }
    }
}

/// A call of `add` without options is `add`.
pub(super) proof fn lemma_add_call(r: Term, args: Seq<Term>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("add"@, each(args)), f)),
    ensures
        made_call(r, means::Function::Add, args),
{
    function_names!();
    reveal_strlit("add");
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("capture");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls("add"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Add && terms_say(
        each(args),
        xs,
    )) by {
        reveal(says_function);
        reveal(form::function_form);
    }
}

/// A call of `greatest` without options is `greatest`.
pub(super) proof fn lemma_greatest_call(r: Term, args: Seq<Term>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("greatest"@, each(args)), f)),
    ensures
        made_call(r, means::Function::Greatest, args),
{
    function_names!();
    reveal_strlit("add");
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("capture");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls("greatest"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Greatest && terms_say(
        each(args),
        xs,
    )) by {
        reveal(says_function);
        reveal(form::function_form);
    }
}

// `SUBSTRING` ------------------------------------------------------------------------
/// Where a `SUBSTRING` with a written start begins.
pub(super) open spec fn begins(v: Value, start: int) -> int {
    if start >= 0 {
        if start > 1 {
            start - 1
        } else {
            0
        }
    } else {
        match one(v) {
            Value::Str(s) => if s.len() + start > 0 {
                s.len() + start
            } else {
                0
            },
            _ => 0,
        }
    }
}

/// What `substring` of a module gives of a text, from a place, for so many.
pub(super) open spec fn cut(v: Value, from: int, count: Option<Value>) -> Value {
    match one(v) {
        Value::Str(s) => match count {
            None => Value::Str(between(s, Unit::Char, from, s.len() as int)),
            Some(n) => match one(n) {
                Value::Int(n) => Value::Str(between(s, Unit::Char, from, from + n)),
                _ => Value::Missing,
            },
        },
        _ => Value::Missing,
    }
}

/// The values that a `substring` of a module is called on.
pub(super) open spec fn cut_of(v: Value, from: int, count: Option<Value>) -> Seq<Value> {
    match count {
        None => seq![v, Value::Int(from)],
        Some(n) => seq![v, Value::Int(from), n],
    }
}

/// `substring` of a module, from a start and to the end.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_substring_rest(
    e: Env,
    v: Value,
    from: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        textual(v),
        fits_64(from),
    ensures
        call(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            seq![v, Value::Int(from)],
            false,
            inner,
        ) == Ok::<Value, Stop>(cut(v, from, None)),
{
    reveal(call);
    reveal(function);
    let values = seq![v, Value::Int(from)];
    let ones = values.map_values(|x: Value| one(x));
    assert(ones =~= seq![one(v), Value::Int(from)]);
    assert(ones[0] == one(v));
    assert(ones[1] == Value::Int(from));
    if one(v) is Str {
        lemma_chars(one(v)->Str_0);
    }
}

/// `substring` of a module, from a start and for so many.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_substring_counted(
    e: Env,
    v: Value,
    from: int,
    n: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        textual(v),
        fits_64(from),
        one(n) matches Value::Int(n) ==> fits_64(n),
        one(n) is Int || one(n) is Missing || one(n) is List,
    ensures
        call(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            seq![v, Value::Int(from), n],
            false,
            inner,
        ) == Ok::<Value, Stop>(cut(v, from, Some(n))),
{
    reveal(call);
    reveal(function);
    let values = seq![v, Value::Int(from), n];
    let ones = values.map_values(|x: Value| one(x));
    assert(ones =~= seq![one(v), Value::Int(from), one(n)]);
    assert(ones[0] == one(v));
    assert(ones[1] == Value::Int(from));
    assert(ones[2] == one(n));
    if one(v) is Str {
        lemma_chars(one(v)->Str_0);
    }
}

/// `substring` cuts so.
pub(super) proof fn lemma_substring_out(e: Env, v: Value, from: int, count: Option<Value>)
    requires
        textual(v),
        fits_64(from),
        count matches Some(n) ==> (one(n) matches Value::Int(n) ==> fits_64(n)) && (one(n) is Int
            || one(n) is Missing || one(n) is List),
    ensures
        comes_out(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            cut_of(v, from, count),
            cut(v, from, count),
        ),
{
    let f = means::Function::Substring { unit: means::Choice::Set(Unit::Char) };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, cut_of(v, from, count), false, inner) == Ok::<Value, Stop>(
        cut(v, from, count),
    ) by {
        match count {
            None => lemma_substring_rest(e, v, from, inner),
            Some(n) => lemma_substring_counted(e, v, from, n, inner),
        }
    }
}

/// The place that the lowering writes for a start that counts from the end.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_from_the_end(
    w: World,
    here: Scope,
    of: Term,
    length_of: Term,
    moved: Term,
    start_term: Term,
    zero: Term,
    from: Term,
    start: int,
    v: Value,
)
    requires
        start < 0,
        fits_64(start),
        textual(v),
        worth(w, of, here, v),
        worth(w, start_term, here, Value::Int(start)),
        worth(w, zero, here, Value::Int(0)),
        made_call(
            length_of,
            means::Function::Length { unit: means::Choice::Set(Unit::Char) },
            seq![of],
        ),
        made_call(moved, means::Function::Add, seq![length_of, start_term]),
        made_call(from, means::Function::Greatest, seq![zero, moved]),
    ensures
        worth(w, from, here, Value::Int(begins(v, start))),
{
    let size = match one(v) {
        Value::Str(s) => Value::Int(s.len() as int),
        _ => Value::Missing,
    };
    let length = means::Function::Length { unit: means::Choice::Set(Unit::Char) };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, length, seq![v], false, inner) == Ok::<Value, Stop>(size) by {
        lemma_length_of(w.env, v, inner);
    }
    lemma_call_worth(w, length_of, length, seq![of], here, seq![v], size);
    let sum = match size {
        Value::Int(n) => Value::Int(n + start),
        _ => Value::Missing,
    };
    let by = seq![size, Value::Int(start)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::Add, by, false, inner) == Ok::<Value, Stop>(sum) by {
        lemma_sum_of(w.env, size, start, inner);
    }
    lemma_call_worth(w, moved, means::Function::Add, seq![length_of, start_term], here, by, sum);
    let both = seq![Value::Int(0), sum];
    let most = Value::Int(begins(v, start));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::Greatest, both, false, inner) == Ok::<Value, Stop>(most) by {
        lemma_greatest(w.env, sum, inner);
    }
    lemma_call_worth(w, from, means::Function::Greatest, seq![zero, moved], here, both, most);
}

/// How long a text is, in code points.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_length_of(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        textual(v),
    ensures
        call(
            e,
            means::Function::Length { unit: means::Choice::Set(Unit::Char) },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            match one(v) {
                Value::Str(s) => Value::Int(s.len() as int),
                _ => Value::Missing,
            },
        ),
{
    reveal(call);
    reveal(function);
    let ones = seq![v].map_values(|x: Value| one(x));
    assert(ones =~= seq![one(v)]);
    assert(ones[0] == one(v));
    if one(v) is Str {
        lemma_chars(one(v)->Str_0);
    }
}

/// A length, or nothing, with a whole number added.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sum_of(
    e: Env,
    size: Value,
    by: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        size is Int || size is Missing,
        size matches Value::Int(n) ==> 0 <= n && fits_64(n),
        fits_64(by),
        by < 0,
    ensures
        call(e, means::Function::Add, seq![size, Value::Int(by)], false, inner) == Ok::<Value, Stop>(
            match size {
                Value::Int(n) => Value::Int(n + by),
                _ => Value::Missing,
            },
        ),
{
    reveal(call);
    reveal(function);
    let values = seq![size, Value::Int(by)];
    let ones = values.map_values(|x: Value| one(x));
    assert(ones =~= values);
    assert(values[0] == size);
    assert(values[1] == Value::Int(by));
}

/// A power of two is positive.
pub(super) proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// The greatest of 0 and a whole number or nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_greatest(e: Env, x: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        x is Int || x is Missing,
    ensures
        call(e, means::Function::Greatest, seq![Value::Int(0), x], false, inner) == Ok::<
            Value,
            Stop,
        >(
            match x {
                Value::Int(n) => Value::Int(
                    if n > 0 {
                        n
                    } else {
                        0
                    },
                ),
                _ => Value::Int(0),
            },
        ),
{
    reveal(call);
    reveal_with_fuel(Seq::filter, 3);
    reveal_with_fuel(extreme, 3);
    reveal_with_fuel(keys, 2);
    reveal_with_fuel(key, 2);
    lemma_two_to(1074);
    let both = seq![Value::Int(0), x];
    let ones = both.map_values(|v: Value| one(v)).map_values(|v: Value| one(v));
    assert(ones =~= both);
    assert(both.drop_last() =~= seq![Value::Int(0)]);
    assert(seq![Value::Int(0)].drop_last() =~= Seq::<Value>::empty());
    match x {
        Value::Int(n) => {
            assert(present(both) =~= both);
            let unit = two_to(1074) as int;
            assert(unit > 0);
            assert((n * unit > 0) == (n > 0)) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
        },
        _ => {
            assert(present(both) =~= seq![Value::Int(0)]);
        },
    }
}

/// `SUBSTRING` with a start that the query writes is the text from there.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_substring(
    l: Lower<'_>,
    second: Lower<'_>,
    third: Lower<'_>,
    args: Seq<Expr>,
    of: Val,
    at_start: Val,
    count: Option<Val>,
    cut_from: Val,
    held: Seq<(String, Term)>,
    from: Term,
    start: int,
    inside: Term,
    r: Val,
    stands: Stands,
)
    requires
        2 <= args.len() <= 3,
        gives_expr(l, of, args[0], stands),
        keeps(l, second),
        gives_expr(second, at_start, args[1], stands),
        int_of(at_start) == Some(start),
        fits_64(start),
        count matches Some(n) ==> args.len() == 3 && keeps(l, third) && gives_expr(
            third,
            n,
            args[2],
            stands,
        ),
        count is None ==> args.len() == 2,
        held_as(seq![of], seq![cut_from], held),
        forall|w: World, here: Scope, v: Value|
            #![trigger worth(w, cut_from.term, here, v)]
            textual(v) && worth(w, cut_from.term, here, v) ==> worth(
                w,
                from,
                here,
                Value::Int(begins(v, start)),
            ),
        made_call(
            inside,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            match count {
                Some(n) => seq![cut_from.term, from, n.term],
                None => seq![cut_from.term, from],
            },
        ),
        r.ty == Ty::Text,
        r.one,
        plainly(r.term.formal()),
        const_of(r.term) is None,
        column_in(r.term) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value|
            #[trigger] premises(w, inside, held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        forall|e: Expr| #[trigger] calls(e, "substring"@, args) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "substring"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if typed(cols, e) {
            lemma_substring_typed(cols, e, c);
            lemma_shaped_call(cols, r, e, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, e))
            &&& r.one ==> !(meaning::value(q, e) is List)
        } by {
            lemma_substring_at(
                l, second, third, args, of, at_start, count, cut_from, held, from, start, inside, r, stands, e, c,
                q, w, at,
            );
        }
    }
}

/// [`lemma_substring`] where the call is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_substring_at(
    l: Lower<'_>,
    second: Lower<'_>,
    third: Lower<'_>,
    args: Seq<Expr>,
    of: Val,
    at_start: Val,
    count: Option<Val>,
    cut_from: Val,
    held: Seq<(String, Term)>,
    from: Term,
    start: int,
    inside: Term,
    r: Val,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        2 <= args.len() <= 3,
        gives_expr(l, of, args[0], stands),
        keeps(l, second),
        gives_expr(second, at_start, args[1], stands),
        int_of(at_start) == Some(start),
        fits_64(start),
        count matches Some(n) ==> args.len() == 3 && keeps(l, third) && gives_expr(
            third,
            n,
            args[2],
            stands,
        ),
        count is None ==> args.len() == 2,
        held_as(seq![of], seq![cut_from], held),
        forall|w: World, here: Scope, v: Value|
            #![trigger worth(w, cut_from.term, here, v)]
            textual(v) && worth(w, cut_from.term, here, v) ==> worth(
                w,
                from,
                here,
                Value::Int(begins(v, start)),
            ),
        made_call(
            inside,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            match count {
                Some(n) => seq![cut_from.term, from, n.term],
                None => seq![cut_from.term, from],
            },
        ),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value|
            #[trigger] premises(w, inside, held, at, kept, v) ==> stays_worth(w, r.term, at, v),
        e.says == Says::Call(c),
        calls(e, "substring"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(covered);
    hide(steady);
    hide(typed);
    hide(shaped);
    hide(stays_worth);
    hide(meaning::value);
    lemma_argument(l, l, of, e, c, 0, stands, q, w, at);
    lemma_argument(l, second, at_start, e, c, 1, stands, q, w, at);
    let v0 = meaning::value(q, args[0]);
    let v2 = match count {
        Some(n) => {
            lemma_argument(l, third, n, e, c, 2, stands, q, w, at);
            Some(meaning::value(q, args[2]))
        },
        None => None,
    };
    assert(int_of(at_start) == whole_literal(args[1])) by {
        reveal(shaped);
    }
    lemma_substring_covered(q, stands.choosing, e, c);
    lemma_substring_value(q, e, c, start);
    let kept = lemma_held(w, at, seq![of], seq![cut_from], held, seq![v0]);
    let out = cut(v0, begins(v0, start), v2);
    assert forall|here: Scope|
        elsewhere(here, at) && holding(here, held, kept) implies #[trigger] worth(
        w,
        inside,
        here,
        out,
    ) by {
        assert(worth(w, seq![cut_from][0].term, here, seq![v0][0]));
        let b = begins(v0, start);
        assert(worth(w, from, here, Value::Int(b)));
        let values = cut_of(v0, b, v2);
        lemma_substring_out(w.env, v0, b, v2);
        let given = match count {
            Some(n) => seq![cut_from.term, from, n.term],
            None => seq![cut_from.term, from],
        };
        if let Some(n) = count {
            assert(worth(w, n.term, here, v2->Some_0)) by {
                reveal(stays_worth);
            }
        }
        lemma_call_worth(
            w,
            inside,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            given,
            here,
            values,
            out,
        );
    }
    assert(premises(w, inside, held, at, kept, out));
    lemma_substring_cut(q, c, v0, v2, start);
}

/// What a covered `SUBSTRING` is called on.
pub(super) proof fn lemma_substring_covered(q: Asked, choosing: bool, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        c.name@ == "substring"@,
        2 <= c.args@.len() <= 3,
        covered(q, choosing, e),
    ensures
        !(c.kind is Aggregate),
        textual(meaning::value(q, c.args@[0])),
        c.args@.len() == 3 ==> {
            let n = meaning::value(q, c.args@[2]);
            (one(n) matches Value::Int(n) ==> 0 <= n && fits_64(n)) && (one(n) is Int || one(
                n,
            ) is Missing || one(n) is List)
        },
{
    hide(meaning::value);
    function_names!();
    assert(agrees_functions(q, e));
}

/// What [`meaning::substring`] gives is what the module's `substring` cuts.
pub(super) proof fn lemma_substring_cut(
    q: Asked,
    c: Call,
    v0: Value,
    v2: Option<Value>,
    start: int,
)
    requires
        textual(v0),
        meaning::written_whole(c, 1) == Some(start),
        v2 is None <==> c.args@.len() == 2,
        2 <= c.args@.len() <= 3,
        v2 matches Some(n) ==> (one(n) matches Value::Int(n) ==> 0 <= n) && (one(n) is Int || one(
            n,
        ) is Missing || one(n) is List),
    ensures
        forall|values: Seq<Value>|
            #![trigger meaning::substring(q, c, values)]
            values.len() == c.args@.len() && values[0] == v0 && (v2 matches Some(n) ==> values[2]
                == n) ==> meaning::substring(q, c, values) == cut(v0, begins(v0, start), v2),
        !(cut(v0, begins(v0, start), v2) is List),
{
    assert forall|values: Seq<Value>|
        #![trigger meaning::substring(q, c, values)]
        values.len() == c.args@.len() && values[0] == v0 && (v2 matches Some(n) ==> values[2]
            == n) implies meaning::substring(q, c, values) == cut(v0, begins(v0, start), v2) by {
        match one(v0) {
            Value::Str(s) => {
                let b = begins(v0, start);
                let m = meaning::between_ends(
                    if start > 0 {
                        start - 1
                    } else if start == 0 {
                        0
                    } else {
                        s.len() + start
                    },
                    s.len() as int,
                );
                assert(within(b, s.len() as int) == m);
                lemma_between(s, b, s.len() as int);
                assert(s.subrange(m, s.len() as int) =~= s.skip(m));
                if let Some(n) = v2 {
                    if let Value::Int(n) = one(n) {
                        lemma_between(s, b, b + n);
                    }
                }
            },
            _ => {},
        }
    }
}

/// The type of a `SUBSTRING`.
pub(super) proof fn lemma_substring_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "substring"@,
    ensures
        meaning::type_of(cols, of) == Ty::Text,
        meaning::single(cols, of),
{
    function_names!();
}

/// What `meaning` says of a `SUBSTRING` with a written start.
pub(super) proof fn lemma_substring_value(q: Asked, of: Expr, c: Call, start: int)
    requires
        of.says == Says::Call(c),
        c.name@ == "substring"@,
        c.args@.len() >= 2,
        whole_literal(c.args@[1]) == Some(start),
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::substring(
            q,
            c,
            meaning::values_to(q, of, c.args@.len()),
        ),
        meaning::values_to(q, of, c.args@.len()).len() == c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> #[trigger] meaning::values_to(q, of, c.args@.len())[i]
                == meaning::value(q, c.args@[i]),
        meaning::written_whole(c, 1) == Some(start),
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
    assert(meaning::is_value_argument(c.args@[1]));
}

// `HASH` -----------------------------------------------------------------------------
/// The algorithm that a module writes so.
pub(super) open spec fn algorithm_of(name: Text) -> Option<Algorithm> {
    if name == "md5"@ {
        Some(Algorithm::Md5)
    } else if name == "sha1"@ {
        Some(Algorithm::Sha1)
    } else if name == "sha256"@ {
        Some(Algorithm::Sha256)
    } else if name == "sha512"@ {
        Some(Algorithm::Sha512)
    } else {
        None
    }
}

/// The word of an algorithm is read as that algorithm.
pub(super) proof fn lemma_algorithm_word(name: Text, a: Algorithm)
    requires
        algorithm_of(name) == Some(a),
    ensures
        form::word_of::<Algorithm>(formal::Json::Str(name)) == Some(a),
{
    reveal_strlit("md5");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("sha512");
    lemma_word(a, formal::Json::Str(name));
}

/// What `HASH` gives of a value.
pub(super) open spec fn digest(a: Algorithm, v: Value) -> Value {
    match one(v) {
        Value::Str(s) => Value::Str(hash(a, s)),
        _ => Value::Missing,
    }
}

/// `hash` of a module digests a text.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_hash_call(
    e: Env,
    a: Algorithm,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        textual(v),
    ensures
        call(e, means::Function::Hash { algorithm: a }, seq![v], false, inner) == Ok::<Value, Stop>(
            digest(a, v),
        ),
{
    reveal(call);
    reveal(function);
    let ones = seq![v].map_values(|x: Value| one(x));
    assert(ones =~= seq![one(v)]);
    assert(ones[0] == one(v));
}

/// A call of `hash` with its algorithm is read as such.
pub(super) proof fn lemma_hash_made(
    first: Term,
    r: Term,
    args: Seq<Term>,
    word: Text,
    a: Algorithm,
)
    requires
        first.formal() == call_json("hash"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "algorithm"@, formal::Json::Str(word), r.formal()),
        algorithm_of(word) == Some(a),
    ensures
        plainly(r.formal()),
        opentide_semantics::canonical::get(r.formal(), "const"@) is None,
        opentide_semantics::canonical::get(r.formal(), "field"@) is None,
        made_call(r, means::Function::Hash { algorithm: a }, args),
{
    function_names!();
    reveal_strlit("algorithm");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_one_option(
        first.formal(),
        "hash"@,
        each(args),
        "algorithm"@,
        formal::Json::Str(word),
        r.formal(),
    );
    lemma_algorithm_word(word, a);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Hash { algorithm: a })
        && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "hash"@, each(args), x);
        reveal(form::function_form);
        reveal(form::hash_form);
    }
}

/// What holds of a covered call of a function that has code.
pub(super) proof fn lemma_covered_call(q: Asked, choosing: bool, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        has_code(c.name@),
        covered(q, choosing, e),
    ensures
        !(c.kind is Aggregate),
        agrees_text_functions(q, c),
{
    hide(meaning::value);
    assert(agrees_functions(q, e));
}

/// What `meaning` says of a `HASH` by an algorithm the query writes.
pub(super) proof fn lemma_hash_value(q: Asked, of: Expr, c: Call, name: Text, a: Algorithm)
    requires
        of.says == Says::Call(c),
        c.name@ == "hash"@,
        c.args@.len() == 2,
        !(c.kind is Aggregate),
        meaning::text_literal(c.args@[0]) == Some(name),
        meaning::algorithm(name) == Some(a),
    ensures
        meaning::value(q, of) == digest(a, meaning::value(q, c.args@[1])),
        meaning::type_of(q.cols, of) == Ty::Text,
        meaning::single(q.cols, of),
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// The type of a `HASH`.
pub(super) proof fn lemma_hash_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "hash"@,
    ensures
        meaning::type_of(cols, of) == Ty::Text,
        meaning::single(cols, of),
{
    function_names!();
}

/// `HASH` by an algorithm the query writes is the digest of the text.
pub(super) proof fn lemma_hash(
    l: Lower<'_>,
    args: Seq<Expr>,
    name: Text,
    a: Algorithm,
    of: Val,
    made: Term,
    r: Val,
    stands: Stands,
)
    requires
        args.len() == 2,
        meaning::text_literal(args[0]) == Some(name),
        meaning::algorithm(name) == Some(a),
        gives_expr(l, of, args[1], stands),
        made_call(made, means::Function::Hash { algorithm: a }, seq![of.term]),
        r.term == made,
        r.ty == Ty::Text,
        r.one,
        plainly(made.formal()),
        const_of(made) is None,
        column_in(made) is None,
    ensures
        forall|e: Expr| #[trigger] calls(e, "hash"@, args) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "hash"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if typed(cols, e) {
            lemma_hash_typed(cols, e, c);
            lemma_shaped_call(cols, r, e, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, e))
            &&& r.one ==> !(meaning::value(q, e) is List)
        } by {
            lemma_hash_at(l, args, name, a, of, made, stands, e, c, q, w, at);
        }
    }
}

/// [`lemma_hash`] where the call is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_hash_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    name: Text,
    a: Algorithm,
    of: Val,
    made: Term,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 2,
        meaning::text_literal(args[0]) == Some(name),
        meaning::algorithm(name) == Some(a),
        gives_expr(l, of, args[1], stands),
        made_call(made, means::Function::Hash { algorithm: a }, seq![of.term]),
        e.says == Says::Call(c),
        calls(e, "hash"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, made, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(covered);
    hide(steady);
    hide(typed);
    hide(shaped);
    hide(meaning::value);
    function_names!();
    lemma_argument(l, l, of, e, c, 1, stands, q, w, at);
    let v = meaning::value(q, args[1]);
    lemma_covered_call(q, stands.choosing, e, c);
    assert(textual(v));
    lemma_hash_value(q, e, c, name, a);
    let out = digest(a, v);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, made, here, out) by {
        assert(worth(w, of.term, here, v));
        let f = means::Function::Hash { algorithm: a };
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, seq![v], false, inner) == Ok::<Value, Stop>(out) by {
            lemma_hash_call(w.env, a, v, inner);
        }
        lemma_call_worth(w, made, f, seq![of.term], here, seq![v], out);
    }
}

} // verus!
