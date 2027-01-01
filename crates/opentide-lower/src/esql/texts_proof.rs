//! What the proofs of the functions of texts, lists and dates share, and the
//! proofs of those of texts.
//!
//! Only ghost code but for a few small functions that build a term.

#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Expr, Kind, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::rewritten;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    between, call, extreme, function, get, group_text, length, present, some_list, some_missing,
    unit_len,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Case, Dialect, TextUnit as Unit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_functions, agrees_substring, agrees_text_functions, calls, cols_of, column_in, const_of,
    covered, fits, fits_64, gives_expr, has_code, int_of, keeps, pattern_is_read, shaped, steady,
    text_in_list, text_of, text_where_typed, textual, typed, whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::once::{held_as, holding, lemma_held, premises};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::how_many;
#[cfg(verus_keep_ghost)]
use crate::called::{
    calls as is_call, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again,
    lemma_option, made_call, of_calls,
};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::cases_say;
#[cfg(verus_keep_ghost)]
use crate::made::each_says;
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, each, plainly, put_in, says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::made::{compares, lemma_usual};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_all_tells, tells, there};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_tests_tell, one_meets, plain, tests};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::listed;

/// The names of functions and of the keys of their options, letter by letter.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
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
        has_code(c.name@),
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
    assert(!written_only(c.args@[i])) by {
        assert(agrees_functions(q, of));
    }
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
        opentide_semantics::canonical::get(j, "bool"@) is None,
{
    reveal_strlit("const");
    reveal_strlit("bool");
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
        key != "bool"@ ==> opentide_semantics::canonical::get(r, "bool"@) is None,
        crate::made::plainly(first) ==> crate::made::plainly(r),
{
    reveal_strlit("bool");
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

/// Nothing is held of arguments that are written as they are.
pub(super) proof fn lemma_held_nothing(of: Seq<Val>)
    ensures
        held_as(of, of, Seq::empty()),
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
        opentide_semantics::canonical::get(r.formal(), "bool"@) is None,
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
    reveal_strlit("bool");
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

// What a text is read of ---------------------------------------------------------------
/// The text that a value is read as, by `meaning` and by a module's functions
/// of texts alike; none of a null or a list.
pub(super) open spec fn read(v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(s),
        None => Value::Missing,
    }
}

/// What is read of a value that is [`textual`].
pub(super) proof fn lemma_read(v: Value)
    requires
        textual(v),
    ensures
        meaning::text_of(v) == read(v),
        as_text(v) matches Some(s) ==> fits_64(s.len() as int),
        as_text(v) is None <==> one(v) is Missing || one(v) is List,
{
    reveal_strlit("true");
    reveal_strlit("false");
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
        match as_text(v) {
            Some(s) => if s.len() + start > 0 {
                s.len() + start
            } else {
                0
            },
            None => 0,
        }
    }
}

/// What `substring` of a module gives of a text, from a place, for so many.
pub(super) open spec fn cut(v: Value, from: int, count: Option<Value>) -> Value {
    match as_text(v) {
        Some(s) => match count {
            None => Value::Str(between(s, Unit::Char, from, s.len() as int)),
            Some(n) => match one(n) {
                Value::Int(n) => Value::Str(between(s, Unit::Char, from, from + n)),
                _ => Value::Missing,
            },
        },
        None => Value::Missing,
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
    let values = seq![v, Value::Int(from)];
    let ones = values.map_values(|x: Value| one(x));
    lemma_call_of_ones(
        e,
        means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
        values,
        ones,
        inner,
    );
    assert(ones =~= seq![one(v), Value::Int(from)]);
    assert(ones[0] == one(v));
    assert(ones[1] == Value::Int(from));
    lemma_read(v);
    lemma_function_rest(e, ones, inner);
    if as_text(v) is Some {
        lemma_chars(as_text(v)->0);
    }
}

// A call, apart from the function it is of -----------------------------------------
/// What `get` of a module is as a function, and nothing else in sight.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_function_get(
    e: Env,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        function(e, means::Function::Get, args, inner) == Ok::<Value, Stop>(get(args[0], args[1])),
{
    reveal(function);
}

/// What `substring` of a module is as a function, from a start to the end.
#[verifier::spinoff_prover]
proof fn lemma_function_rest(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        args.len() == 2,
    ensures
        function(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            args,
            inner,
        ) == Ok::<Value, Stop>(
            match whole(args[1]) {
                None => Value::Missing,
                Some(start) => {
                    let text = group_text(as_text(args[0]));
                    Value::Str(between(text, Unit::Char, start, length(text, Unit::Char) as int))
                },
            },
        ),
{
    reveal(function);
}

/// What `substring` of a module is as a function, from a start and for so many.
#[verifier::spinoff_prover]
proof fn lemma_function_substring(
    e: Env,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args.len() == 3,
    ensures
        function(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            args,
            inner,
        ) == Ok::<Value, Stop>(
            match whole(args[1]) {
                None => Value::Missing,
                Some(start) => match whole(args[2]) {
                    None => Value::Missing,
                    Some(count) => Value::Str(
                        between(group_text(as_text(args[0])), Unit::Char, start, start + count),
                    ),
                },
            },
        ),
{
    reveal(function);
}

/// What `replace` of a module is as a function, by a pattern in Java's dialect.
#[verifier::spinoff_prover]
proof fn lemma_function_replace(
    e: Env,
    case: Case,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        function(e, swapping(case), args, inner) == Ok::<Value, Stop>(
            match regex_matches(
                Dialect::Java,
                group_text(as_text(args[1])),
                Seq::empty(),
                case,
                Asks::Groups,
                group_text(as_text(args[0])),
            ) {
                None => Value::Missing,
                Some(found) => Value::Str(
                    rewritten(
                        group_text(as_text(args[0])),
                        found,
                        group_text(as_text(args[2])),
                        0,
                        false,
                    ),
                ),
            },
        ),
{
    reveal(function);
}

/// What `index_of` of a module is as a function, in a text for a text.
#[verifier::spinoff_prover]
proof fn lemma_function_index(
    e: Env,
    args: Seq<Value>,
    what: Text,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args[0] is Str,
        as_text(args[1]) == Some(what),
    ensures
        function(e, means::Function::IndexOf, args, inner) == Ok::<Value, Stop>(
            match find(args[0]->Str_0, what, 0) {
                Some(at) => int_value(at as int),
                None => Value::Missing,
            },
        ),
{
    reveal(function);
}

/// A call of a function that reads lists as they are is the function of its
/// arguments, where none is missing. The function stays hidden.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_call_as_read(
    e: Env,
    f: means::Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is IndexOf || f is Get,
        !some_missing(args),
    ensures
        call(e, f, args, false, inner) == function(e, f, args, inner),
{
    reveal(call);
}

/// A call of a function of one value each is the function of its arguments, a
/// list of one being its value, where none is missing or a list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_call_of_ones(
    e: Env,
    f: means::Function,
    args: Seq<Value>,
    ones: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Substring || f is Replace || f is Divide,
        ones == args.map_values(|x: Value| one(x)),
    ensures
        call(e, f, args, false, inner) == if some_missing(ones) {
            Ok::<Value, Stop>(Value::Missing)
        } else if some_list(ones, 0) {
            Ok::<Value, Stop>(Value::Missing)
        } else {
            function(e, f, ones, inner)
        },
{
    reveal(call);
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
    let values = seq![v, Value::Int(from), n];
    let ones = values.map_values(|x: Value| one(x));
    lemma_call_of_ones(
        e,
        means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
        values,
        ones,
        inner,
    );
    assert(ones =~= seq![one(v), Value::Int(from), one(n)]);
    assert(ones[0] == one(v));
    assert(ones[1] == Value::Int(from));
    assert(ones[2] == one(n));
    lemma_read(v);
    lemma_function_substring(e, ones, inner);
    if as_text(v) is Some {
        lemma_chars(as_text(v)->0);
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
    lemma_read(v);
    let size = match as_text(v) {
        Some(s) => Value::Int(s.len() as int),
        None => Value::Missing,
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
            match as_text(v) {
                Some(s) => Value::Int(s.len() as int),
                None => Value::Missing,
            },
        ),
{
    reveal(call);
    reveal(function);
    let ones = seq![v].map_values(|x: Value| one(x));
    assert(ones =~= seq![one(v)]);
    assert(ones[0] == one(v));
    lemma_read(v);
    if as_text(v) is Some {
        lemma_chars(as_text(v)->0);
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
        call(e, means::Function::Add, seq![size, Value::Int(by)], false, inner) == Ok::<
            Value,
            Stop,
        >(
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

/// The arguments of a `SUBSTRING` that it writes more than once, where it holds
/// them: the text and the length.
pub(super) open spec fn cut_args(of: Val, count: Option<Val>) -> Seq<Val> {
    match count {
        Some(n) => seq![of, n],
        None => seq![of],
    }
}

/// A length that a covered `SUBSTRING` has: a whole number, a null or several.
pub(super) open spec fn counted_ok(n: Value) -> bool {
    &&& one(n) matches Value::Int(n) ==> fits_64(n)
    &&& one(n) is Int || one(n) is Missing || one(n) is List
}

/// What `SUBSTRING` gives: the module's cut, and nothing of a negative length.
pub(super) open spec fn cut_kept(v: Value, from: int, count: Option<Value>) -> Value {
    if count matches Some(n) && one(n) matches Value::Int(n) && n < 0 {
        Value::Missing
    } else {
        cut(v, from, count)
    }
}

/// The length that a `SUBSTRING` with one has.
pub(super) open spec fn length_given(counted: bool, n: Value) -> Option<Value> {
    if counted {
        Some(n)
    } else {
        None
    }
}

/// Whether the result over the arguments, as `held` gives them, is what
/// `SUBSTRING` gives of their values. `written` is the length that the query
/// writes out, `counted` whether it has a length.
pub(super) open spec fn cuts_so(
    body: Term,
    now: Seq<Val>,
    start: int,
    counted: bool,
    written: Option<int>,
) -> bool {
    forall|w: World, here: Scope, v: Value, n: Value|
        #![trigger worth(w, body, here, cut_kept(v, begins(v, start), length_given(counted, n)))]
        {
            &&& textual(v)
            &&& counted ==> counted_ok(n) && worth(w, now[1].term, here, n)
            &&& written matches Some(k) ==> n == Value::Int(k)
            &&& worth(w, now[0].term, here, v)
        } ==> worth(w, body, here, cut_kept(v, begins(v, start), length_given(counted, n)))
}

/// Without a guard: the length is one that the query writes, or there is none.
pub(super) proof fn lemma_substring_plain(
    body: Term,
    now: Seq<Val>,
    from: Term,
    start: int,
    counted: bool,
    written: Option<int>,
)
    requires
        fits_64(start),
        counted <==> written is Some,
        written matches Some(k) ==> 0 <= k,
        forall|w: World, here: Scope, v: Value|
            #![trigger worth(w, now[0].term, here, v)]
            textual(v) && worth(w, now[0].term, here, v) ==> worth(
                w,
                from,
                here,
                Value::Int(begins(v, start)),
            ),
        made_call(
            body,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            if counted {
                seq![now[0].term, from, now[1].term]
            } else {
                seq![now[0].term, from]
            },
        ),
    ensures
        cuts_so(body, now, start, counted, written),
{
    assert forall|w: World, here: Scope, v: Value, n: Value|
        #![trigger worth(w, body, here, cut_kept(v, begins(v, start), length_given(counted, n)))]
        {
            &&& textual(v)
            &&& counted ==> counted_ok(n) && worth(w, now[1].term, here, n)
            &&& written matches Some(k) ==> n == Value::Int(k)
            &&& worth(w, now[0].term, here, v)
        } implies worth(w, body, here, cut_kept(v, begins(v, start), length_given(counted, n))) by {
        let count = length_given(counted, n);
        lemma_substring_call(w, here, body, now, from, start, v, count);
        assert(cut_kept(v, begins(v, start), count) == cut(v, begins(v, start), count));
    }
}

/// The module's `substring` of the arguments has its cut.
pub(super) proof fn lemma_substring_call(
    w: World,
    here: Scope,
    r: Term,
    now: Seq<Val>,
    from: Term,
    start: int,
    v: Value,
    count: Option<Value>,
)
    requires
        fits_64(start),
        textual(v),
        count matches Some(n) ==> counted_ok(n) && worth(w, now[1].term, here, n),
        worth(w, now[0].term, here, v),
        worth(w, from, here, Value::Int(begins(v, start))),
        made_call(
            r,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            if count is Some {
                seq![now[0].term, from, now[1].term]
            } else {
                seq![now[0].term, from]
            },
        ),
    ensures
        worth(w, r, here, cut(v, begins(v, start), count)),
{
    lemma_read(v);
    let b = begins(v, start);
    assert(fits_64(b));
    let values = cut_of(v, b, count);
    lemma_substring_out(w.env, v, b, count);
    let given = if count is Some {
        seq![now[0].term, from, now[1].term]
    } else {
        seq![now[0].term, from]
    };
    lemma_call_worth(
        w,
        r,
        means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
        given,
        here,
        values,
        cut(v, b, count),
    );
}

/// With a guard: the length is asked whether it is negative.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_substring_guarded(
    body: Term,
    fits: Predicate,
    inside: Term,
    now: Seq<Val>,
    from: Term,
    zero: Term,
    start: int,
)
    requires
        fits_64(start),
        forall|w: World, here: Scope, v: Value|
            #![trigger worth(w, now[0].term, here, v)]
            textual(v) && worth(w, now[0].term, here, v) ==> worth(
                w,
                from,
                here,
                Value::Int(begins(v, start)),
            ),
        made_call(
            inside,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            seq![now[0].term, from, now[1].term],
        ),
        compares(
            fits.formal(),
            now[1].term.formal(),
            Op::Ge,
            each(seq![zero]),
            Truth::False.formal(),
        ),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
        forall|x: means::Term| #[trigger]
            says_term(body.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(fits, inside)],
                ps,
            ) && other is None),
    ensures
        cuts_so(body, now, start, true, None),
{
    assert forall|w: World, here: Scope, v: Value, n: Value|
        #![trigger worth(w, body, here, cut_kept(v, begins(v, start), Some(n)))]
        textual(v) && counted_ok(n) && worth(w, now[1].term, here, n) && worth(
            w,
            now[0].term,
            here,
            v,
        ) implies worth(w, body, here, cut_kept(v, begins(v, start), Some(n))) by {
        lemma_substring_guarded_at(w, here, body, fits, inside, now, from, zero, start, v, n);
    }
}

/// [`lemma_substring_guarded`] of one reading.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_substring_guarded_at(
    w: World,
    here: Scope,
    body: Term,
    fits: Predicate,
    inside: Term,
    now: Seq<Val>,
    from: Term,
    zero: Term,
    start: int,
    v: Value,
    n: Value,
)
    requires
        fits_64(start),
        textual(v),
        counted_ok(n),
        worth(w, now[0].term, here, v),
        worth(w, now[1].term, here, n),
        worth(w, from, here, Value::Int(begins(v, start))),
        made_call(
            inside,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            seq![now[0].term, from, now[1].term],
        ),
        compares(
            fits.formal(),
            now[1].term.formal(),
            Op::Ge,
            each(seq![zero]),
            Truth::False.formal(),
        ),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
        forall|x: means::Term| #[trigger]
            says_term(body.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(fits, inside)],
                ps,
            ) && other is None),
    ensures
        worth(w, body, here, cut_kept(v, begins(v, start), Some(n))),
{
    let holds = one_meets(
        w.env,
        w.module.tokenizers,
        means::Op::Ge,
        Case::Exact,
        n,
        seq![Value::Int(0)],
    );
    assert forall|p: means::Predicate| #[trigger] says(fits.formal(), p) implies tells(
        w,
        p,
        here,
        holds,
    ) by {
        lemma_not_negative(w, here, fits, now[1].term, zero, n, p);
    }
    let found = cut(v, begins(v, start), Some(n));
    lemma_substring_call(w, here, inside, now, from, start, v, Some(n));
    lemma_choose_one(w, body, fits, inside, here, holds, found);
    assert(cut_kept(v, begins(v, start), Some(n)) == if holds {
        found
    } else {
        Value::Missing
    }) by {
        lemma_holds_of(w.env, w.module.tokenizers, n);
    }
}

/// The test that a length is not negative tells whether a value of it meets 0.
pub(super) proof fn lemma_not_negative(
    w: World,
    at: Scope,
    r: Predicate,
    of: Term,
    zero: Term,
    v: Value,
    p: means::Predicate,
)
    requires
        compares(r.formal(), of.formal(), Op::Ge, each(seq![zero]), Truth::False.formal()),
        says(r.formal(), p),
        worth(w, of, at, v),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
    ensures
        tells(
            w,
            p,
            at,
            one_meets(
                w.env,
                w.module.tokenizers,
                means::Op::Ge,
                Case::Exact,
                v,
                seq![Value::Int(0)],
            ),
        ),
{
    let values = each(seq![zero]);
    lemma_usual(r.formal(), of.formal(), Op::Ge, values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    assert(values->List_0.len() == 1);
    assert(values->List_0[0] == zero.formal());
    assert(tests(p, of, Op::Ge, seq![zero]));
    lemma_tests_tell(w, p, of, Op::Ge, seq![zero], at, v, seq![Value::Int(0)]);
    let t = p->Test_0;
    assert(t.op == means::Op::Ge);
    assert(taken(w.env, t.case) == Case::Exact);
}

/// A whole number is at least 0 where it is not negative, and a null is not.
pub(super) proof fn lemma_holds_of(e: Env, own: Map<Text, Text>, n: Value)
    requires
        counted_ok(n),
    ensures
        one(n) matches Value::Int(k) ==> (one_meets(
            e,
            own,
            means::Op::Ge,
            Case::Exact,
            n,
            seq![Value::Int(0)],
        ) == (0 <= k)),
{
    if let Value::Int(k) = one(n) {
        let same = plain(means::Op::Ge, Case::Exact);
        assert(listed(one(n)) =~= seq![Value::Int(k)]);
        lemma_two_to(1074);
        let unit = two_to(1074) as int;
        assert((k * unit >= 0 * unit) == (k >= 0)) by (nonlinear_arith)
            requires
                unit > 0,
        ;
        assert(compare(e, own, same, Value::Int(k), Value::Int(0)) is True == (0 <= k));
        if 0 <= k {
            assert(compare(e, own, same, listed(one(n))[0], seq![Value::Int(0)][0]) is True);
        }
    }
}

/// A negative length that the query writes: the lowering gives a `null` of no
/// type, so the call is not `typed`, and nothing is said of it.
pub(super) proof fn lemma_substring_refused(
    before: Lower<'_>,
    third: Lower<'_>,
    args: Seq<Expr>,
    n: Val,
    k: int,
    r: Val,
    stands: Stands,
)
    requires
        args.len() == 3,
        keeps(before, third),
        gives_expr(third, n, args[2], stands),
        int_of(n) == Some(k),
        k < 0,
        plainly(r.term.formal()),
    ensures
        forall|e: Expr| #[trigger]
            calls(e, "substring"@, args) ==> gives_expr(before, r, e, stands) && (
            opentide_semantics::canonical::get(r.term.formal(), "bool"@) is None
                ==> super::fits::bare(before, r, e, stands)),
{
    reveal(super::fits::bare);
    assert forall|e: Expr| #[trigger] calls(e, "substring"@, args) implies gives_expr(
        before,
        r,
        e,
        stands,
    ) && (opentide_semantics::canonical::get(r.term.formal(), "bool"@) is None
        ==> super::fits::bare(before, r, e, stands)) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if before.aggs is None && typed(cols_of(before.env), e) {
            lemma_substring_length(before, third, n, k, e, c, stands);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(before, q, w, at) && covered(q, stands.choosing, e) && steady(
                q,
                stands,
                e,
            ) implies false by {
            assert(typed(cols_of(before.env), e));
            lemma_substring_length(before, third, n, k, e, c, stands);
        }
    }
}

/// A `SUBSTRING` of a length that the lowering reads as negative is not `typed`.
pub(super) proof fn lemma_substring_length(
    before: Lower<'_>,
    third: Lower<'_>,
    n: Val,
    k: int,
    e: Expr,
    c: Call,
    stands: Stands,
)
    requires
        e.says == Says::Call(c),
        c.name@ == "substring"@,
        c.args@.len() == 3,
        keeps(before, third),
        gives_expr(third, n, c.args@[2], stands),
        int_of(n) == Some(k),
        k < 0,
        before.aggs is None,
        typed(cols_of(before.env), e),
    ensures
        false,
{
    let cols = cols_of(before.env);
    assert(agrees_substring(e));
    assert(typed(cols, c.args@[2]));
    assert(shaped(cols, n, c.args@[2]));
}

/// A whole number that the query writes out is the value of what writes it.
pub(super) proof fn lemma_whole_value(q: Asked, of: Expr, k: int)
    requires
        whole_literal(of) == Some(k),
    ensures
        meaning::value(q, of) == Value::Int(k),
{
    reveal_with_fuel(meaning::value, 2);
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
    length_written: Option<int>,
    now: Seq<Val>,
    held: Seq<(String, Term)>,
    start: int,
    body: Term,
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
        length_written matches Some(k) ==> count is Some && int_of(count->0) == Some(k) && 0 <= k,
        count is None ==> args.len() == 2,
        held_as(cut_args(of, count), now, held),
        cuts_so(body, now, start, count is Some, length_written),
        r.ty == Ty::Text,
        r.one,
        plainly(r.term.formal()),
        const_of(r.term) is None,
        column_in(r.term) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, held, at, kept, v) ==> stays_worth(w, r.term, at, v),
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
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_substring_at(
                    l,
                    second,
                    third,
                    args,
                    of,
                    at_start,
                    count,
                    length_written,
                    now,
                    held,
                    start,
                    body,
                    r,
                    stands,
                    e,
                    c,
                    q,
                    w,
                    at,
                );
            }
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
    length_written: Option<int>,
    now: Seq<Val>,
    held: Seq<(String, Term)>,
    start: int,
    body: Term,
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
        length_written matches Some(k) ==> count is Some && int_of(count->0) == Some(k) && 0 <= k,
        count is None ==> args.len() == 2,
        held_as(cut_args(of, count), now, held),
        cuts_so(body, now, start, count is Some, length_written),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, held, at, kept, v) ==> stays_worth(w, r.term, at, v),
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
            if let Some(k) = int_of(n) {
                assert(int_of(n) == whole_literal(args[2])) by {
                    reveal(shaped);
                }
                lemma_whole_value(q, args[2], k);
            }
            Some(meaning::value(q, args[2]))
        },
        None => None,
    };
    assert(int_of(at_start) == whole_literal(args[1])) by {
        reveal(shaped);
    }
    lemma_substring_covered(q, stands.choosing, e, c);
    lemma_substring_value(q, e, c, start);
    let all = cut_args(of, count);
    let values = match v2 {
        Some(n) => seq![v0, n],
        None => seq![v0],
    };
    assert forall|i: int| 0 <= i < all.len() implies plainly((#[trigger] all[i]).term.formal())
        && stays_worth(w, all[i].term, at, values[i]) by {}
    let kept = lemma_held(w, at, all, now, held, values);
    let out = cut_kept(v0, begins(v0, start), v2);
    assert forall|here: Scope|
        elsewhere(here, at) && holding(here, held, kept) implies #[trigger] worth(
        w,
        body,
        here,
        out,
    ) by {
        assert(worth(w, now[0].term, here, values[0]));
        let n = match v2 {
            Some(n) => {
                assert(worth(w, now[1].term, here, values[1]));
                n
            },
            None => Value::Missing,
        };
        assert(out == cut_kept(v0, begins(v0, start), length_given(count is Some, n)));
    }
    assert(premises(w, body, held, at, kept, out));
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
            (one(n) matches Value::Int(n) ==> fits_64(n)) && (one(n) is Int || one(n) is Missing
                || one(n) is List)
        },
{
    hide(meaning::value);
    reveal(agrees_text_functions);
    function_names!();
    assert(agrees_functions(q, e));
}

/// What [`meaning::substring`] gives is what the module's `substring` cuts.
pub(super) proof fn lemma_substring_cut(q: Asked, c: Call, v0: Value, v2: Option<Value>, start: int)
    requires
        textual(v0),
        meaning::written_whole(c, 1) == Some(start),
        v2 is None <==> c.args@.len() == 2,
        2 <= c.args@.len() <= 3,
        v2 matches Some(n) ==> one(n) is Int || one(n) is Missing || one(n) is List,
    ensures
        forall|values: Seq<Value>|
            #![trigger meaning::substring(q, c, values)]
            values.len() == c.args@.len() && values[0] == v0 && (v2 matches Some(n) ==> values[2]
                == n) ==> meaning::substring(q, c, values) == cut_kept(v0, begins(v0, start), v2),
        !(cut_kept(v0, begins(v0, start), v2) is List),
{
    assert forall|values: Seq<Value>|
        #![trigger meaning::substring(q, c, values)]
        values.len() == c.args@.len() && values[0] == v0 && (v2 matches Some(n) ==> values[2]
            == n) implies meaning::substring(q, c, values) == cut_kept(
        v0,
        begins(v0, start),
        v2,
    ) by {
        lemma_read(v0);
        match as_text(v0) {
            Some(s) => {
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
            None => {},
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
        meaning::value(q, of) == meaning::substring(q, c, meaning::values_to(q, of, c.args@.len())),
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
    match as_text(v) {
        Some(s) => Value::Str(hash(a, s)),
        None => Value::Missing,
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
pub(super) proof fn lemma_hash_made(first: Term, r: Term, args: Seq<Term>, word: Text, a: Algorithm)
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
        textual(meaning::value(q, c.args@[1])),
    ensures
        meaning::value(q, of) == digest(a, meaning::value(q, c.args@[1])),
        meaning::type_of(q.cols, of) == Ty::Text,
        meaning::single(q.cols, of),
{
    function_names!();
    lemma_read(meaning::value(q, c.args@[1]));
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
#[verifier::spinoff_prover]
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
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_hash_at(l, args, name, a, of, made, stands, e, c, q, w, at);
            }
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
    reveal(agrees_text_functions);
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

// `LOCATE` ---------------------------------------------------------------------------
/// Whether a value is there and is one, as `single` asks it.
pub(super) open spec fn is_one(one: bool, v: Value) -> bool {
    if one {
        there(v)
    } else {
        !(v is Missing) && listed(v).len() == 1
    }
}

/// A call of `index_of` without options is `index_of`.
pub(super) proof fn lemma_index_call(r: Term, args: Seq<Term>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("index_of"@, each(args)), f)),
    ensures
        made_call(r, means::Function::IndexOf, args),
{
    function_names!();
    reveal_strlit("index_of");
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
    reveal_strlit("greatest");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls("index_of"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::IndexOf && terms_say(
        each(args),
        xs,
    )) by {
        reveal(says_function);
        reveal(form::function_form);
    }
}

/// A call of `coalesce` without options keeps a text of nothing.
pub(super) proof fn lemma_coalesce_call(r: Term, args: Seq<Term>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("coalesce"@, each(args)), f)),
    ensures
        made_call(r, means::Function::Coalesce { empty: means::Choice::Set(false) }, args),
{
    function_names!();
    reveal_strlit("coalesce");
    reveal_strlit("empty");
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
    lemma_calls("coalesce"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Coalesce {
        empty: means::Choice::Set(false),
    }) && terms_say(each(args), xs)) by {
        reveal(says_function);
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
}

/// `CASE` of one branch and no other value.
pub(super) proof fn lemma_choose_one(
    w: World,
    r: Term,
    there: Predicate,
    found: Term,
    at: Scope,
    holds: bool,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(there, found)],
                ps,
            ) && other is None),
        forall|p: means::Predicate| #[trigger] says(there.formal(), p) ==> tells(w, p, at, holds),
        holds ==> worth(w, found, at, v),
    ensures
        worth(
            w,
            r,
            at,
            if holds {
                v
            } else {
                Value::Missing
            },
        ),
{
    let out = if holds {
        v
    } else {
        Value::Missing
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        out,
    ) by {
        let ps = x->Choose_0;
        assert(seq![(there, found)][0] == (there, found));
        assert(says(there.formal(), ps[0].0));
        assert(says_term(found.formal(), ps[0].1));
        assert(tells(w, ps[0].0, at, holds));
        if holds {
            assert(gives(w, ps[0].1, at, v));
        }
        reveal(tells);
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == out) by {
            let first = here.part(0);
            assert(alike(first, at));
            assert(pred(w, ps[0].0, first) matches Ok(t) && (t is True <==> holds));
            assert(ps.len() == 1);
            opentide_semantics::spelled::lemma_case(w, ps, here, 1);
            opentide_semantics::spelled::lemma_case(w, ps, here, 0);
            opentide_semantics::spelled::lemma_choose(w, ps, None, here);
        }
    }
}

/// `index_of` in a text.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_index_in(
    e: Env,
    v: Value,
    what: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        v is Str,
        what is Str,
    ensures
        call(e, means::Function::IndexOf, seq![v, what], false, inner) == Ok::<Value, Stop>(
            match find(v->Str_0, what->Str_0, 0) {
                Some(at) => int_value(at as int),
                None => Value::Missing,
            },
        ),
{
    let values = seq![v, what];
    assert(values[0] == v);
    assert(values[1] == what);
    assert(as_text(what) == Some(what->Str_0));
    assert(!some_missing(values));
    lemma_call_as_read(e, means::Function::IndexOf, values, inner);
    lemma_function_index(e, values, what->Str_0, inner);
}

/// `add` of a place, or of nothing, and 1.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_next_place(e: Env, x: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        x is Int || x is Missing,
        x matches Value::Int(n) ==> 0 <= n && fits_64(n + 1),
    ensures
        call(e, means::Function::Add, seq![x, Value::Int(1)], false, inner) == Ok::<Value, Stop>(
            match x {
                Value::Int(n) => Value::Int(n + 1),
                _ => Value::Missing,
            },
        ),
{
    reveal(call);
    let values = seq![x, Value::Int(1)];
    let ones = values.map_values(|y: Value| one(y));
    assert(ones =~= values);
    assert(values[0] == x);
    assert(values[1] == Value::Int(1));
    if x is Int {
        assert(!opentide_semantics::function::some_missing(values));
        assert(!opentide_semantics::function::some_list(values, 0));
        lemma_next_own(e, x->Int_0, inner);
    } else {
        assert(opentide_semantics::function::some_missing(values));
    }
}

/// The sum itself, of a place and 1.
#[verifier::spinoff_prover]
proof fn lemma_next_own(e: Env, n: int, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        0 <= n,
        fits_64(n + 1),
    ensures
        function(e, means::Function::Add, seq![Value::Int(n), Value::Int(1)], inner) == Ok::<
            Value,
            Stop,
        >(Value::Int(n + 1)),
{
    let args = seq![Value::Int(n), Value::Int(1)];
    assert(args[0] == Value::Int(n) && args[1] == Value::Int(1));
    reveal(function);
    lemma_next_sum(n);
}

/// What the arithmetic of numbers gives for it.
proof fn lemma_next_sum(n: int)
    requires
        0 <= n,
        fits_64(n + 1),
    ensures
        opentide_semantics::number::arithmetic(
            opentide_semantics::number::Operation::Add,
            Value::Int(n),
            Value::Int(1),
        ) == Value::Int(n + 1),
{
}

/// `coalesce` of a place, or of nothing, and 0.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_or_zero(e: Env, x: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        x is Int || x is Missing,
    ensures
        call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![x, Value::Int(0)],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            if x is Missing {
                Value::Int(0)
            } else {
                x
            },
        ),
{
    reveal(call);
    reveal_with_fuel(Seq::filter, 3);
    let values = seq![x, Value::Int(0)];
    let kept = |v: Value| !(v is Missing) && !(false && one(v) == Value::Str(Seq::empty()));
    assert(values.drop_last() =~= seq![x]);
    assert(seq![x].drop_last() =~= Seq::<Value>::empty());
    let left = values.filter(kept);
    if x is Missing {
        assert(left =~= seq![Value::Int(0)]);
    } else {
        assert(left =~= values);
    }
    let taken_left = values.filter(
        |v: Value|
            !(v is Missing) && !(taken(e, means::Choice::Set(false)) && one(v) == Value::Str(
                Seq::empty(),
            )),
    );
    assert(taken_left =~= left);
}

/// A text is found so that it fits where it is found.
pub(super) proof fn lemma_find_fits(s: Text, v: Text, from: nat)
    ensures
        find(s, v, from) matches Some(at) ==> from <= at && (v.len() == 0 ==> at == from) && (
        v.len() > 0 ==> at + v.len() <= s.len()),
    decreases s.len() + 1 - from,
{
    if from > s.len() {
    } else if starts(s.skip(from as int), v) {
    } else {
        assert(v.len() > 0) by {
            if v.len() == 0 {
                assert(s.skip(from as int).take(0) =~= v);
            }
        }
        lemma_find_fits(s, v, from + 1);
    }
}

/// What `meaning` says of a `LOCATE` without a start.
pub(super) proof fn lemma_locate_value(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "locate"@,
        c.args@.len() == 2,
        !(c.kind is Aggregate),
        textual(meaning::value(q, c.args@[0])),
        textual(meaning::value(q, c.args@[1])),
    ensures
        meaning::value(q, of) == placed(
            meaning::value(q, c.args@[0]),
            meaning::value(q, c.args@[1]),
        ),
{
    function_names!();
    lemma_read(meaning::value(q, c.args@[0]));
    lemma_read(meaning::value(q, c.args@[1]));
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// The type of a `LOCATE`.
pub(super) proof fn lemma_locate_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "locate"@,
    ensures
        meaning::type_of(cols, of) == Ty::Int,
        meaning::single(cols, of),
{
    function_names!();
}

/// A test of a size for 1.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sized_one(
    w: World,
    at: Scope,
    r: Predicate,
    counted: Term,
    by_one: Term,
    v: Value,
    p: means::Predicate,
)
    requires
        compares(
            r.formal(),
            counted.formal(),
            Op::Eq(None),
            each(seq![by_one]),
            Truth::False.formal(),
        ),
        says(r.formal(), p),
        worth(w, counted, at, how_many(v)),
        forall|w: World, at: Scope| #[trigger] worth(w, by_one, at, Value::Int(1)),
    ensures
        tells(w, p, at, !(v is Missing) && listed(v).len() == 1),
{
    let values = each(seq![by_one]);
    lemma_usual(r.formal(), counted.formal(), Op::Eq(None), values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    assert(values->List_0.len() == 1);
    assert(values->List_0[0] == by_one.formal());
    assert(tests(p, counted, Op::Eq(None), seq![by_one]));
    let size = how_many(v);
    lemma_tests_tell(w, p, counted, Op::Eq(None), seq![by_one], at, size, seq![Value::Int(1)]);
    let t = p->Test_0;
    let case = taken(w.env, t.case);
    let one_of = one_meets(w.env, w.module.tokenizers, t.op, case, size, seq![Value::Int(1)]);
    let same = plain(t.op, case);
    lemma_two_to(1074);
    if v is Missing {
        assert(listed(one(size)) =~= seq![Value::Missing]);
        assert(!one_of);
    } else {
        let n = listed(v).len() as int;
        if fits_64(n) {
            assert(size == Value::Int(n));
            assert(listed(one(size)) =~= seq![size]);
            let unit = two_to(1074) as int;
            assert((n * unit == 1 * unit) == (n == 1)) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
            assert(compare(w.env, w.module.tokenizers, same, size, Value::Int(1)) is True == (n
                == 1));
            if n == 1 {
                assert(compare(
                    w.env,
                    w.module.tokenizers,
                    same,
                    listed(one(size))[0],
                    seq![Value::Int(1)][0],
                ) is True);
            }
        } else {
            assert(listed(one(size)) =~= seq![Value::Missing]);
            assert(n != 1);
            assert(!one_of);
        }
    }
}

/// A test of the type of a value for a name.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_element_is(
    w: World,
    at: Scope,
    r: Predicate,
    kind: Term,
    of: Term,
    word: Term,
    v: Value,
    name: Text,
    p: means::Predicate,
)
    requires
        compares(r.formal(), kind.formal(), Op::Eq(None), each(seq![word]), Truth::False.formal()),
        says(r.formal(), p),
        forall|x: means::Term| #[trigger]
            says_term(kind.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of]),
                xs,
            ) && says_function(call_json("type_of"@, each(seq![of])), f)),
        forall|x: means::Term| #[trigger]
            says_term(word.formal(), x) ==> x == means::Term::Const(Value::Str(name)),
        worth(w, of, at, v),
    ensures
        tells(w, p, at, super::ordered_proof::is_a(v, name)),
{
    let values = each(seq![word]);
    lemma_usual(r.formal(), kind.formal(), Op::Eq(None), values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    assert(values->List_0.len() == 1);
    assert(values->List_0[0] == word.formal());
    assert(tests(p, kind, Op::Eq(None), seq![word]));
    let said = crate::told::type_said(v);
    assert forall|x: means::Term| #[trigger] says_term(kind.formal(), x) implies gives(
        w,
        x,
        at,
        said,
    ) by {
        let (f, xs) = (x->Call_0, x->Call_1);
        crate::told::lemma_known("type_of"@, each(seq![of]), f);
        let all = each(seq![of])->List_0;
        assert(all.len() == 1 && all[0] == of.formal());
        crate::told::lemma_type_gives(w, xs, at, v);
    }
    crate::told::lemma_text_worth(w, word, at, name);
    let named = seq![Value::Str(name)];
    lemma_tests_tell(w, p, kind, Op::Eq(None), seq![word], at, said, named);
    let t = p->Test_0;
    let case = taken(w.env, t.case);
    let same = plain(t.op, case);
    let met = one_meets(w.env, w.module.tokenizers, t.op, case, said, named);
    if v is Missing {
        assert(listed(one(said)) =~= seq![Value::Missing]);
        assert(!met);
    } else {
        assert(listed(one(said)) =~= seq![said]);
        assert((compare(w.env, w.module.tokenizers, same, said, named[0]) is True) == (
        opentide_semantics::function::type_name(v) == name));
        if opentide_semantics::function::type_name(v) == name {
            assert(compare(
                w.env,
                w.module.tokenizers,
                same,
                listed(one(said))[0],
                named[0],
            ) is True);
        }
    }
}

/// Where a text is in a text, from 1, and 0 where it is not.
pub(super) open spec fn placed(v: Value, what: Value) -> Value {
    match (as_text(v), as_text(what)) {
        (Some(s), Some(t)) => Value::Int(
            match find(s, t, 0) {
                Some(at) => at as int + 1,
                None => 0,
            },
        ),
        _ => Value::Missing,
    }
}

/// A value that is there and is one is a text, and the other way round.
pub(super) proof fn lemma_is_one(one_value: bool, v: Value)
    requires
        textual(v),
        text_in_list(v),
        one_value ==> !(v is List),
    ensures
        is_one(one_value, v) <==> as_text(v) is Some,
{
    match v {
        Value::List(items) => {
            if items.len() == 1 {
                assert(one(items[0]) == items[0]);
                assert(one(v) == one(items[0]));
            }
        },
        _ => {},
    }
}

/// The terms of a `LOCATE`.
pub(super) struct Located {
    pub(super) there: Predicate,
    pub(super) first: Predicate,
    pub(super) second: Predicate,
    pub(super) index: Term,
    pub(super) next: Term,
    pub(super) found: Term,
    pub(super) made: Term,
    pub(super) one_term: Term,
    pub(super) zero_term: Term,
}

/// Whether `index_of` is given a value written as a text.
pub(super) open spec fn converts(of: Val) -> bool {
    text_of(of) is None && (of.ty is Text || of.ty is Unknown)
}

/// What `index_of` is given of a value.
pub(super) open spec fn taken_as(convert: bool, v: Value) -> Value {
    if convert {
        as_kind(v, crate::words::Kind::Str, None)
    } else {
        v
    }
}

/// The terms are those of a `LOCATE` of these two.
pub(super) open spec fn located(
    t: Located,
    of: Val,
    what: Val,
    a: Term,
    b: Term,
    of_converted: bool,
    what_converted: bool,
) -> bool {
    &&& forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, of.term, at, v)]
        worth(w, of.term, at, v) ==> worth(w, a, at, taken_as(of_converted, v))
    &&& forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, what.term, at, v)]
        worth(w, what.term, at, v) ==> worth(w, b, at, taken_as(what_converted, v))
    &&& forall|p: means::Predicate| #[trigger]
        says(t.there.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
            seq![t.first, t.second],
            ps,
        ))
    &&& forall|w: World, at: Scope, v: Value, p: means::Predicate|
        #![trigger worth(w, of.term, at, v), says(t.first.formal(), p)]
        worth(w, of.term, at, v) && (of.one ==> !(v is List)) && says(t.first.formal(), p)
            ==> tells(w, p, at, is_one(of.one, v))
    &&& forall|w: World, at: Scope, v: Value, p: means::Predicate|
        #![trigger worth(w, what.term, at, v), says(t.second.formal(), p)]
        worth(w, what.term, at, v) && (what.one ==> !(v is List)) && says(t.second.formal(), p)
            ==> tells(w, p, at, is_one(what.one, v))
    &&& made_call(t.index, means::Function::IndexOf, seq![a, b])
    &&& made_call(t.next, means::Function::Add, seq![t.index, t.one_term])
    &&& made_call(
        t.found,
        means::Function::Coalesce { empty: means::Choice::Set(false) },
        seq![t.next, t.zero_term],
    )
    &&& forall|w: World, at: Scope| #[trigger] worth(w, t.one_term, at, Value::Int(1))
    &&& forall|w: World, at: Scope| #[trigger] worth(w, t.zero_term, at, Value::Int(0))
    &&& forall|x: means::Term| #[trigger]
        says_term(t.made.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
            seq![(t.there, t.found)],
            ps,
        ) && other is None)
}

/// What the terms of a `LOCATE` find in one text is the place of the other.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_found(
    w: World,
    at: Scope,
    t: Located,
    a: Term,
    b: Term,
    x: Value,
    y: Value,
    s: Text,
    n: Text,
)
    requires
        made_call(t.index, means::Function::IndexOf, seq![a, b]),
        made_call(t.next, means::Function::Add, seq![t.index, t.one_term]),
        made_call(
            t.found,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![t.next, t.zero_term],
        ),
        forall|w: World, at: Scope| #[trigger] worth(w, t.one_term, at, Value::Int(1)),
        forall|w: World, at: Scope| #[trigger] worth(w, t.zero_term, at, Value::Int(0)),
        worth(w, a, at, x),
        worth(w, b, at, y),
        x == Value::Str(s),
        y == Value::Str(n),
        fits_64(s.len() as int),
    ensures
        worth(
            w,
            t.found,
            at,
            Value::Int(
                match find(s, n, 0) {
                    Some(i) => i as int + 1,
                    None => 0,
                },
            ),
        ),
{
    let out = Value::Int(
        match find(s, n, 0) {
            Some(i) => i as int + 1,
            None => 0,
        },
    );
    let index = match find(s, n, 0) {
        Some(i) => int_value(i as int),
        None => Value::Missing,
    };
    lemma_find_fits(s, n, 0);
    let f = means::Function::IndexOf;
    let pair = seq![x, y];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, pair, false, inner) == Ok::<Value, Stop>(index) by {
        lemma_index_in(w.env, x, y, inner);
    }
    lemma_call_worth(w, t.index, f, seq![a, b], at, seq![x, y], index);
    let next = match index {
        Value::Int(i) => Value::Int(i + 1),
        _ => Value::Missing,
    };
    assert(worth(w, t.one_term, at, Value::Int(1)));
    let summed = seq![index, Value::Int(1)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::Add, summed, false, inner) == Ok::<Value, Stop>(next) by {
        lemma_next_place(w.env, index, inner);
    }
    lemma_call_worth(
        w,
        t.next,
        means::Function::Add,
        seq![t.index, t.one_term],
        at,
        seq![index, Value::Int(1)],
        next,
    );
    assert(worth(w, t.zero_term, at, Value::Int(0)));
    let g = means::Function::Coalesce { empty: means::Choice::Set(false) };
    let either = seq![next, Value::Int(0)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, g, either, false, inner) == Ok::<Value, Stop>(out) by {
        lemma_or_zero(w.env, next, inner);
    }
    lemma_call_worth(w, t.found, g, seq![t.next, t.zero_term], at, seq![next, Value::Int(0)], out);
}

/// The terms of a `LOCATE` are worth the place, where the values are those the
/// terms are worth.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_located_worth(
    w: World,
    at: Scope,
    t: Located,
    of: Val,
    what: Val,
    a: Term,
    b: Term,
    of_converted: bool,
    what_converted: bool,
    v: Value,
    u: Value,
)
    requires
        located(t, of, what, a, b, of_converted, what_converted),
        !of_converted ==> !(v is List) && !(one(v) is Int) && !(one(v) is Bool),
        !what_converted ==> !(u is List) && !(one(u) is Int) && !(one(u) is Bool),
        worth(w, of.term, at, v),
        worth(w, what.term, at, u),
        of.one ==> !(v is List),
        what.one ==> !(u is List),
        textual(v),
        textual(u),
        text_in_list(v),
        text_in_list(u),
    ensures
        worth(w, t.made, at, placed(v, u)),
{
    let holds = is_one(of.one, v) && is_one(what.one, u);
    lemma_is_one(of.one, v);
    lemma_is_one(what.one, u);
    assert forall|p: means::Predicate| #[trigger] says(t.there.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let ps = p->All_0;
        let hold = seq![is_one(of.one, v), is_one(what.one, u)];
        assert(seq![t.first, t.second][0] == t.first);
        assert(seq![t.first, t.second][1] == t.second);
        assert(says(t.first.formal(), ps[0]));
        assert(says(t.second.formal(), ps[1]));
        assert(ps.len() == 2);
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            if i == 0 {
            } else {
                assert(i == 1);
            }
        }
        lemma_all_tells(w, ps, at, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == holds) by {
            assert(hold[0] == is_one(of.one, v));
            assert(hold[1] == is_one(what.one, u));
        }
    }
    let out = placed(v, u);
    lemma_read(v);
    lemma_read(u);
    if holds {
        let s = as_text(v)->0;
        let n = as_text(u)->0;
        let x = taken_as(of_converted, v);
        let y = taken_as(what_converted, u);
        lemma_taken(of_converted, v);
        lemma_taken(what_converted, u);
        lemma_found(w, at, t, a, b, x, y, s, n);
    }
    lemma_choose_one(w, t.made, t.there, t.found, at, holds, out);
}

/// `LOCATE` without a start is the place of the second text in the first.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_locate(
    l: Lower<'_>,
    second_state: Lower<'_>,
    args: Seq<Expr>,
    of: Val,
    what: Val,
    values: Seq<Val>,
    held: Seq<(String, Term)>,
    t: Located,
    a: Term,
    b: Term,
    r: Val,
    stands: Stands,
)
    requires
        args.len() == 2,
        gives_expr(l, of, args[0], stands),
        keeps(l, second_state),
        gives_expr(second_state, what, args[1], stands),
        held_as(seq![of, what], values, held),
        located(t, values[0], values[1], a, b, converts(of), converts(what)),
        r.ty == Ty::Int,
        r.one,
        plainly(r.term.formal()),
        const_of(r.term) is None,
        column_in(r.term) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.made, held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        forall|e: Expr| #[trigger] calls(e, "locate"@, args) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "locate"@, args) implies gives_expr(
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
            lemma_locate_typed(cols, e, c);
            lemma_shaped_call(cols, r, e, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_locate_at(
                    l,
                    second_state,
                    args,
                    of,
                    what,
                    values,
                    held,
                    t,
                    a,
                    b,
                    r,
                    stands,
                    e,
                    c,
                    q,
                    w,
                    at,
                );
            }
        }
    }
}

/// [`lemma_locate`] where the call is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_locate_at(
    l: Lower<'_>,
    second_state: Lower<'_>,
    args: Seq<Expr>,
    of: Val,
    what: Val,
    values: Seq<Val>,
    held: Seq<(String, Term)>,
    t: Located,
    a: Term,
    b: Term,
    r: Val,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 2,
        gives_expr(l, of, args[0], stands),
        keeps(l, second_state),
        gives_expr(second_state, what, args[1], stands),
        held_as(seq![of, what], values, held),
        located(t, values[0], values[1], a, b, converts(of), converts(what)),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.made, held, at, kept, v) ==> stays_worth(w, r.term, at, v),
        e.says == Says::Call(c),
        calls(e, "locate"@, args),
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
    hide(meaning::value);
    reveal(agrees_text_functions);
    function_names!();
    lemma_argument(l, l, of, e, c, 0, stands, q, w, at);
    lemma_argument(l, second_state, what, e, c, 1, stands, q, w, at);
    let v = meaning::value(q, args[0]);
    let u = meaning::value(q, args[1]);
    lemma_covered_call(q, stands.choosing, e, c);
    assert(textual(v) && textual(u) && text_in_list(v) && text_in_list(u)) by {
        let arg = |i: int| meaning::value(q, c.args@[i]);
        assert(arg(0) == v);
        assert(arg(1) == u);
    }
    assert(text_where_typed(meaning::type_of(q.cols, args[0]), v) && text_where_typed(
        meaning::type_of(q.cols, args[1]),
        u,
    )) by {
        let arg = |i: int| meaning::value(q, c.args@[i]);
        assert(arg(0) == v);
        assert(arg(1) == u);
    }
    lemma_unconverted(q, of, args[0]);
    lemma_unconverted(q, what, args[1]);
    lemma_locate_value(q, e, c);
    let out = placed(v, u);
    let asked = seq![of, what];
    assert forall|i: int| 0 <= i < 2 implies plainly((#[trigger] asked[i]).term.formal())
        && stays_worth(w, asked[i].term, at, seq![v, u][i]) by {
        if i == 0 {
        } else {
            assert(i == 1);
        }
    }
    let kept = lemma_held(w, at, seq![of, what], values, held, seq![v, u]);
    assert forall|here: Scope|
        elsewhere(here, at) && holding(here, held, kept) implies #[trigger] worth(
        w,
        t.made,
        here,
        out,
    ) by {
        assert(worth(w, values[0].term, here, seq![v, u][0]));
        assert(worth(w, values[1].term, here, seq![v, u][1]));
        lemma_located_worth(
            w,
            here,
            t,
            values[0],
            values[1],
            a,
            b,
            converts(of),
            converts(what),
            v,
            u,
        );
    }
    assert(premises(w, t.made, held, at, kept, out));
}

/// What `index_of` is given is the text that is read of a value, where it has
/// one.
pub(super) proof fn lemma_taken(convert: bool, v: Value)
    requires
        textual(v),
        text_in_list(v),
        as_text(v) is Some,
        !convert ==> !(v is List) && !(one(v) is Int) && !(one(v) is Bool),
    ensures
        taken_as(convert, v) == Value::Str(as_text(v)->0),
{
    lemma_one_again(v);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(one(v) == one(items[0]));
        }
    }
}

/// What is not written as a text for `index_of` has no number and no truth value
/// that would be read as one.
pub(super) proof fn lemma_unconverted(q: Asked, of: Val, e: Expr)
    requires
        shaped(q.cols, of, e),
        text_where_typed(meaning::type_of(q.cols, e), meaning::value(q, e)),
    ensures
        !converts(of) ==> !(meaning::value(q, e) is List) && !(one(meaning::value(q, e)) is Int)
            && !(one(meaning::value(q, e)) is Bool),
{
    if text_of(of) is Some {
        reveal_with_fuel(meaning::value, 2);
        assert(e.says matches Says::Text(Some(_)));
    }
}

// `REPLACE` --------------------------------------------------------------------------
/// The pattern of a `REPLACE` as the module has it, without its leading `(?i)`.
pub(super) open spec fn unflagged(written: Text) -> Text {
    if starts(written, "(?i)"@) {
        written.skip(4)
    } else {
        written
    }
}

/// How the letters of such a pattern compare.
pub(super) open spec fn flag_of(written: Text) -> Case {
    if starts(written, "(?i)"@) {
        Case::Ascii
    } else {
        Case::Exact
    }
}

/// The function that a module writes for a `REPLACE`.
pub(super) open spec fn swapping(case: Case) -> means::Function {
    means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Java), Seq::empty())),
        case: means::Choice::Set(case),
        first: means::Choice::Set(false),
    }
}

/// What `REPLACE` gives of a value.
pub(super) open spec fn swapped_in(v: Value, what: Text, case: Case, new: Text) -> Value {
    match as_text(v) {
        Some(s) => match regex_matches(Dialect::Java, what, Seq::empty(), case, Asks::Groups, s) {
            Some(found) => Value::Str(rewritten(s, found, new, 0, false)),
            None => Value::Missing,
        },
        None => Value::Missing,
    }
}

/// A call of `replace` with its dialect and letter case is read as such.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replace_made(
    first: Term,
    second: Term,
    r: Term,
    args: Seq<Term>,
    case: Case,
)
    requires
        first.formal() == call_json("replace"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "dialect"@, Dialect::Java.formal(), second.formal()),
        put_in(second.formal(), "case"@, case.formal(), r.formal()),
    ensures
        plainly(r.formal()),
        opentide_semantics::canonical::get(r.formal(), "const"@) is None,
        opentide_semantics::canonical::get(r.formal(), "field"@) is None,
        made_call(r, swapping(case), args),
{
    function_names!();
    reveal_strlit("dialect");
    reveal_strlit("case");
    reveal_strlit("flags");
    reveal_strlit("first");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    let args_json = each(args);
    lemma_calls("replace"@, args_json);
    lemma_one_option(
        first.formal(),
        "replace"@,
        args_json,
        "dialect"@,
        Dialect::Java.formal(),
        second.formal(),
    );
    lemma_option(second.formal(), "replace"@, args_json, "case"@, case.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == swapping(case) && terms_say(
        args_json,
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "replace"@, args_json, x);
        Dialect::Java.lemma_reads();
        case.lemma_reads();
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// A text the lowering writes is worth that text.
pub(super) proof fn lemma_text_worth(w: World, r: Term, at: Scope, of: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Const(Value::Str(of)),
    ensures
        worth(w, r, at, Value::Str(of)),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Str(of),
    ) by {
        reveal(gives);
        reveal(term);
    }
}

/// `replace` of a module by a pattern in Java's dialect.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replace_call(
    e: Env,
    case: Case,
    v: Value,
    what: Text,
    new: Text,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        textual(v),
    ensures
        call(e, swapping(case), seq![v, Value::Str(what), Value::Str(new)], false, inner) == Ok::<
            Value,
            Stop,
        >(swapped_in(v, what, case, new)),
{
    let values = seq![v, Value::Str(what), Value::Str(new)];
    let ones = values.map_values(|x: Value| one(x));
    lemma_call_of_ones(e, swapping(case), values, ones, inner);
    assert(ones =~= seq![one(v), Value::Str(what), Value::Str(new)]);
    assert(ones[0] == one(v));
    assert(ones[1] == Value::Str(what));
    assert(ones[2] == Value::Str(new));
    lemma_read(v);
    lemma_function_replace(e, case, ones, inner);
    if one(v) is List {
        assert(as_text(v) is None);
    } else {
        lemma_one_again(v);
        assert(as_text(one(v)) == as_text(v));
    }
}

/// What `meaning` says of a `REPLACE` whose pattern and new text are written.
pub(super) proof fn lemma_replace_value(q: Asked, of: Expr, c: Call, written: Text, new: Text)
    requires
        of.says == Says::Call(c),
        c.name@ == "replace"@,
        c.args@.len() == 3,
        !(c.kind is Aggregate),
        meaning::text_literal(c.args@[1]) == Some(written),
        meaning::text_literal(c.args@[2]) == Some(new),
        !new.contains('\\'),
        textual(meaning::value(q, c.args@[0])),
        pattern_is_read(q, c, meaning::value(q, c.args@[0])),
    ensures
        meaning::value(q, of) == swapped_in(
            meaning::value(q, c.args@[0]),
            unflagged(written),
            flag_of(written),
            new,
        ),
        meaning::value(q, c.args@[2]) == Value::Str(new),
{
    function_names!();
    lemma_read(meaning::value(q, c.args@[0]));
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// The type of a `REPLACE`.
pub(super) proof fn lemma_replace_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "replace"@,
    ensures
        meaning::type_of(cols, of) == Ty::Text,
        meaning::single(cols, of),
{
    function_names!();
}

/// What is known of the arguments of a `REPLACE` and of its term.
pub(super) struct Replaced {
    pub(super) written: Text,
    pub(super) new: Text,
    pub(super) of: Val,
    pub(super) by: Val,
    pub(super) pattern: Term,
    pub(super) made: Term,
}

/// The terms are those of a `REPLACE` with these arguments.
pub(super) open spec fn replaced(
    l: Lower<'_>,
    second: Lower<'_>,
    args: Seq<Expr>,
    t: Replaced,
    stands: Stands,
) -> bool {
    &&& args.len() == 3
    &&& meaning::text_literal(args[1]) == Some(t.written)
    &&& gives_expr(l, t.by, args[2], stands)
    &&& text_of(t.by) == Some(t.new)
    &&& !t.new.contains('\\')
    &&& keeps(l, second)
    &&& gives_expr(second, t.of, args[0], stands)
    &&& forall|x: means::Term| #[trigger]
        says_term(t.pattern.formal(), x) ==> x == means::Term::Const(
            Value::Str(unflagged(t.written)),
        )
    &&& made_call(t.made, swapping(flag_of(t.written)), seq![t.of.term, t.pattern, t.by.term])
}

/// `REPLACE` by a pattern the query writes rewrites what it finds.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replace(
    l: Lower<'_>,
    second: Lower<'_>,
    args: Seq<Expr>,
    t: Replaced,
    r: Val,
    stands: Stands,
)
    requires
        replaced(l, second, args, t, stands),
        r.term == t.made,
        r.ty == Ty::Text,
        r.one,
        plainly(t.made.formal()),
        const_of(t.made) is None,
        column_in(t.made) is None,
    ensures
        forall|e: Expr| #[trigger] calls(e, "replace"@, args) ==> gives_expr(l, r, e, stands),
{
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "replace"@, args) implies gives_expr(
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
            lemma_replace_typed(cols, e, c);
            lemma_shaped_call(cols, r, e, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_replace_at(l, second, args, t, stands, e, c, q, w, at);
            }
        }
    }
}

/// [`lemma_replace`] where the call is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replace_at(
    l: Lower<'_>,
    second: Lower<'_>,
    args: Seq<Expr>,
    t: Replaced,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        replaced(l, second, args, t, stands),
        e.says == Says::Call(c),
        calls(e, "replace"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, t.made, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(covered);
    hide(steady);
    hide(typed);
    hide(shaped);
    hide(meaning::value);
    reveal(agrees_text_functions);
    function_names!();
    lemma_argument(l, second, t.of, e, c, 0, stands, q, w, at);
    lemma_argument(l, l, t.by, e, c, 2, stands, q, w, at);
    let v = meaning::value(q, args[0]);
    lemma_covered_call(q, stands.choosing, e, c);
    assert(textual(v) && pattern_is_read(q, c, v)) by {
        let arg = |i: int| meaning::value(q, c.args@[i]);
        assert(arg(0) == v);
    }
    assert(meaning::text_literal(args[2]) == Some(t.new)) by {
        reveal(shaped);
    }
    lemma_replace_value(q, e, c, t.written, t.new);
    let what = unflagged(t.written);
    let case = flag_of(t.written);
    let out = swapped_in(v, what, case, t.new);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        t.made,
        here,
        out,
    ) by {
        assert(worth(w, t.of.term, here, v));
        assert(worth(w, t.by.term, here, Value::Str(t.new)));
        lemma_text_worth(w, t.pattern, here, what);
        let f = swapping(case);
        let values = seq![v, Value::Str(what), Value::Str(t.new)];
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_replace_call(w.env, case, v, what, t.new, inner);
        }
        let given = seq![t.of.term, t.pattern, t.by.term];
        assert forall|i: int| 0 <= i < given.len() implies worth(
            w,
            #[trigger] given[i],
            here,
            values[i],
        ) by {
            if i == 0 {
            } else if i == 1 {
            } else {
                assert(i == 2);
            }
        }
        lemma_call_worth(w, t.made, f, given, here, values, out);
    }
}

} // verus!
