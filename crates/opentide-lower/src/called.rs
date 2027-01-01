//! Calls of the functions that languages share: a text in one letter case, its
//! length, its last part, texts put together, and a list with a function over
//! each of its elements or with some of them only.
//!
//! What is proved: each call has the value that is named here, for every value of
//! its arguments, wherever it stands. That is said without the rules a call has
//! for lists and missing arguments, so that a language can say what its own
//! function gives and compare.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    all_texts, call, chosen, function, group_text, length, present, reads_lists, some_list,
    some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{inner_of, lemma_call, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, ascii_upper, find, joined, split, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case as Cased, TextUnit as Unit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, each, lemma_read_term, lemma_under, plainly, put_in, says,
    says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_call_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, called as called_by, comes, of_each, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_constant_worth, lemma_each, lemma_not_tells, lemma_text_worth, tells,
    true_when, worth,
};
use crate::words::{Case, TextUnit};

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => { letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "call" "args" "lists" "missing"] };
}

verus! {

/// Whether a draft is a call of this function on these, whatever its options.
pub open spec fn calls(j: formal::Json, name: Seq<char>, args: formal::Json) -> bool {
    &&& j is Object
    &&& get(j, "call"@) == Some(formal::Json::Str(name))
    &&& get(j, "args"@) == Some(args)
    &&& get(j, "lists"@) is None
    &&& get(j, "field"@) is None
    &&& get(j, "const"@) is None
}

/// The names of a call's own keys, and of those by which a term is told from
/// another.
pub open spec fn of_calls(k: Seq<char>) -> bool {
    k == "call"@ || k == "args"@ || k == "lists"@ || k == "field"@ || k == "const"@
}

/// A call without options is one.
pub proof fn lemma_calls(name: Seq<char>, args: formal::Json)
    ensures
        calls(call_json(name, args), name, args),
        forall|k: Seq<char>|
            k != "call"@ && k != "args"@ ==> #[trigger] get(call_json(name, args), k) is None,
{
    letters!["call" "args" "lists" "field" "const"];
    let of = seq![("call"@, formal::Json::Str(name)), ("args"@, args)];
    lemma_under(of, "call"@, 0);
    lemma_under(of, "args"@, 1);
    assert forall|k: Seq<char>| k != "call"@ && k != "args"@ implies #[trigger] get(
        call_json(name, args),
        k,
    ) is None by {
        lemma_under(of, k, -1);
    }
}

/// An option more leaves it that.
pub proof fn lemma_option(
    j: formal::Json,
    name: Seq<char>,
    args: formal::Json,
    key: Seq<char>,
    v: formal::Json,
    r: formal::Json,
)
    requires
        calls(j, name, args),
        put_in(j, key, v, r),
        !of_calls(key),
    ensures
        calls(r, name, args),
{
}

/// It is read as one, of that function with its options.
pub proof fn lemma_called(
    j: formal::Json,
    name: Seq<char>,
    args: formal::Json,
    x: means::Term,
) -> (deep: nat)
    requires
        calls(j, name, args),
        says_term(j, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && form::function_form(
            form::readers(deep),
            j,
        ) == Some(f),
{
    let deep = lemma_read_term(j, x);
    reveal(form::term_form);
    reveal(says_term);
    deep
}

/// What a function of one text gives for a value: `missing` for one that has no
/// text, and for several.
pub open spec fn per_text(v: Value, f: spec_fn(Text) -> Value) -> Value {
    match as_text(v) {
        Some(s) => f(s),
        None => Value::Missing,
    }
}

/// A text with its letters `A` to `Z` in one case.
pub open spec fn in_case(s: Text, upper: bool) -> Text {
    if upper {
        s.map_values(|c: char| ascii_upper(c))
    } else {
        s.map_values(|c: char| ascii_lower(c))
    }
}

/// What follows the last of a character; the whole text where it has none.
pub open spec fn after_last(s: Text, by: char) -> Text
    decreases s.len(),
{
    if s.len() == 0 || s.last() == by {
        Seq::empty()
    } else {
        after_last(s.drop_last(), by).push(s.last())
    }
}

/// Texts put together with another between them: `missing` where one has none.
pub open spec fn together(values: Seq<Value>, by: Text) -> Value {
    match all_texts(values) {
        Some(parts) => Value::Str(joined(parts, by)),
        None => Value::Missing,
    }
}

/// How many values one is.
pub open spec fn how_many(v: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        int_value(listed(v).len() as int)
    }
}

/// A list with a function over each of its elements, those without a value left
/// out.
pub open spec fn over_each(v: Value, f: spec_fn(Value) -> Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::List(present(listed(v).map_values(f)))
    }
}

/// How many of some values something holds for.
pub open spec fn holding(values: Seq<Value>, hold: spec_fn(Value) -> bool) -> int
    decreases values.len(),
{
    if values.len() == 0 {
        0
    } else {
        holding(values.drop_last(), hold) + if hold(values.last()) {
            1int
        } else {
            0
        }
    }
}

/// The one element of a list of one, however deep, is itself.
pub proof fn lemma_one_again(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_again(items[0]);
        }
    }
}

/// Only `missing` and a list of several have no text.
pub proof fn lemma_has_text(v: Value)
    ensures
        as_text(one(v)) == as_text(v),
        as_text(v) is None <==> one(v) is Missing || one(v) is List,
{
    lemma_one_again(v);
}

/// All of some have a text, or one has none.
proof fn lemma_all_texts(values: Seq<Value>)
    ensures
        all_texts(values.map_values(|v: Value| one(v))) == all_texts(values),
        all_texts(values) matches Some(of) ==> of.len() == values.len() && forall|i: int|
            0 <= i < values.len() ==> as_text(#[trigger] values[i]) == Some(of[i]),
        all_texts(values) is None ==> exists|i: int|
            0 <= i < values.len() && as_text(#[trigger] values[i]) is None,
    decreases values.len(),
{
    if values.len() > 0 {
        let rest = values.drop_last();
        lemma_all_texts(rest);
        lemma_has_text(values.last());
        let f = |v: Value| one(v);
        assert(values.map_values(f).drop_last() =~= rest.map_values(f));
        assert(values.map_values(f).last() == one(values.last()));
        if all_texts(rest) is None {
            let i = choose|i: int| 0 <= i < rest.len() && as_text(#[trigger] rest[i]) is None;
            assert(values[i] == rest[i]);
        }
        if let Some(of) = all_texts(values) {
            let before = all_texts(rest)->0;
            assert forall|i: int| 0 <= i < values.len() implies as_text(#[trigger] values[i])
                == Some(of[i]) by {
                if i < rest.len() {
                    assert(rest[i] == values[i]);
                }
            }
        }
    }
}

/// What a call gives, from the values of its arguments.
pub proof fn lemma_call_gives(
    w: World,
    f: means::Function,
    xs: Seq<means::Term>,
    at: Scope,
    values: Seq<Value>,
    v: Value,
)
    requires
        xs.len() == values.len(),
        forall|i: int| 0 <= i < xs.len() ==> gives(w, #[trigger] xs[i], at, values[i]),
        forall|here: Scope| #[trigger]
            alike(here, at) ==> call(w.env, f, values, false, inner_of(w, f, here)) == Ok::<
                Value,
                Stop,
            >(v),
    ensures
        gives(w, means::Term::Call(f, xs, false), at, v),
{
    reveal(gives);
    let x = means::Term::Call(f, xs, false);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        lemma_call(w, f, xs, false, here);
        let part = nth_term(w, xs, here);
        lemma_each(xs.len(), part);
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] part(i) == Ok::<Value, Stop>(
            values[i],
        ) by {
            assert(gives(w, xs[i], at, values[i]));
            assert(alike(here.part(i as nat), at));
        }
        if let Ok(of) = each_fate(xs.len(), part) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(part(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= values);
        }
        assert(alike(here.part(xs.len()), at));
    }
}

/// The terms of a call are those it was given.
pub proof fn lemma_arguments_give(
    w: World,
    args: Seq<Term>,
    xs: Seq<means::Term>,
    at: Scope,
    values: Seq<Value>,
)
    requires
        terms_say(each(args), xs),
        args.len() == values.len(),
        forall|i: int| 0 <= i < args.len() ==> worth(w, #[trigger] args[i], at, values[i]),
    ensures
        xs.len() == values.len(),
        forall|i: int| 0 <= i < xs.len() ==> gives(w, #[trigger] xs[i], at, values[i]),
{
    let all = each(args)->List_0;
    assert forall|i: int| 0 <= i < xs.len() implies gives(w, #[trigger] xs[i], at, values[i]) by {
        assert(all[i] == args[i].formal());
        assert(worth(w, args[i], at, values[i]));
    }
}

/// `lower` and `upper` of the letters `A` to `Z`.
proof fn lemma_cased(e: Env, upper: bool, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, cased(upper), seq![v], false, inner) == Ok::<Value, Stop>(
            per_text(v, |s: Text| Value::Str(in_case(s, upper))),
        ),
{
    reveal(call);
    reveal(function);
    lemma_has_text(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
}

spec fn cased(upper: bool) -> means::Function {
    if upper {
        means::Function::Upper { case: means::Choice::Set(Cased::Ascii) }
    } else {
        means::Function::Lower { case: means::Choice::Set(Cased::Ascii) }
    }
}

/// `lower` of every letter, as Unicode has it.
spec fn full_lower() -> means::Function {
    means::Function::Lower { case: means::Choice::Set(Cased::Full) }
}

/// What it gives.
proof fn lemma_full(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, full_lower(), seq![v], false, inner) == Ok::<Value, Stop>(
            per_text(v, |s: Text| Value::Str(unicode_lower(s, true))),
        ),
{
    reveal(call);
    reveal(function);
    lemma_has_text(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
}

/// `lower` with that case.
proof fn lemma_full_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("lower"@, each(args)),
        put_in(first.formal(), "case"@, Case::Full.formal(), r.formal()),
    ensures
        made_call(r, full_lower(), args),
        plainly(r.formal()),
{
    names!();
    letters!["case" "full" "field" "const" "row"];
    lemma_calls("lower"@, each(args));
    lemma_option(first.formal(), "lower"@, each(args), "case"@, Case::Full.formal(), r.formal());
    lemma_plain_option(
        first.formal(),
        "lower"@,
        each(args),
        "case"@,
        Case::Full.formal(),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == full_lower() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "lower"@, each(args), x);
        lemma_read_full(r.formal(), each(args), deep, x->Call_0);
    }
}

/// A `lower` that says `full` is read as that.
proof fn lemma_read_full(j: formal::Json, args: formal::Json, deep: nat, f: means::Function)
    requires
        calls(j, "lower"@, args),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        get(j, "case"@) == Some(formal::Json::Str("full"@)) ==> f == full_lower(),
{
    names!();
    letters!["case" "full"];
    Case::Full.lemma_reads();
    reveal(form::function_form);
    reveal(form::lower_form);
}

/// `upper` of every letter by Unicode's simple mapping.
pub open spec fn simple_upper() -> means::Function {
    means::Function::Upper { case: means::Choice::Set(Cased::Simple) }
}

/// What it gives.
proof fn lemma_simple_upper(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, simple_upper(), seq![v], false, inner) == Ok::<Value, Stop>(
            per_text(v, |s: Text| Value::Str(unicode_upper(s, false))),
        ),
{
    reveal(call);
    reveal(function);
    lemma_has_text(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
}

/// `upper` with that case.
proof fn lemma_simple_upper_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("upper"@, each(args)),
        put_in(first.formal(), "case"@, Case::Simple.formal(), r.formal()),
    ensures
        made_call(r, simple_upper(), args),
        plainly(r.formal()),
{
    names!();
    letters!["case" "simple" "field" "const" "row"];
    lemma_calls("upper"@, each(args));
    lemma_option(first.formal(), "upper"@, each(args), "case"@, Case::Simple.formal(), r.formal());
    lemma_plain_option(
        first.formal(),
        "upper"@,
        each(args),
        "case"@,
        Case::Simple.formal(),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == simple_upper() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "upper"@, each(args), x);
        lemma_read_simple_upper(r.formal(), each(args), deep, x->Call_0);
    }
}

/// An `upper` that says `simple` is read as that.
proof fn lemma_read_simple_upper(j: formal::Json, args: formal::Json, deep: nat, f: means::Function)
    requires
        calls(j, "upper"@, args),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        get(j, "case"@) == Some(formal::Json::Str("simple"@)) ==> f == simple_upper(),
{
    names!();
    letters!["case" "simple"];
    Case::Simple.lemma_reads();
    reveal(form::function_form);
    reveal(form::upper_form);
}

/// `lower` of every letter by Unicode's simple mapping.
pub open spec fn simple_lower() -> means::Function {
    means::Function::Lower { case: means::Choice::Set(Cased::Simple) }
}

/// What `lower` by Unicode's simple mapping makes of the outcomes of a text.
pub open spec fn lowered_comes(e: Env, may: Comes) -> Comes {
    of_each(seq![may], called_by(e, simple_lower(), false))
}

/// What it gives.
pub proof fn lemma_simple(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, simple_lower(), seq![v], false, inner) == Ok::<Value, Stop>(
            per_text(v, |s: Text| Value::Str(unicode_lower(s, false))),
        ),
{
    reveal(call);
    reveal(function);
    lemma_has_text(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
}

/// `lower` with that case.
proof fn lemma_simple_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("lower"@, each(args)),
        put_in(first.formal(), "case"@, Case::Simple.formal(), r.formal()),
    ensures
        made_call(r, simple_lower(), args),
        plainly(r.formal()),
{
    names!();
    letters!["case" "simple" "field" "const" "row"];
    lemma_calls("lower"@, each(args));
    lemma_option(first.formal(), "lower"@, each(args), "case"@, Case::Simple.formal(), r.formal());
    lemma_plain_option(
        first.formal(),
        "lower"@,
        each(args),
        "case"@,
        Case::Simple.formal(),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == simple_lower() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "lower"@, each(args), x);
        lemma_read_simple(r.formal(), each(args), deep, x->Call_0);
    }
}

/// A `lower` that says `simple` is read as that.
proof fn lemma_read_simple(j: formal::Json, args: formal::Json, deep: nat, f: means::Function)
    requires
        calls(j, "lower"@, args),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        get(j, "case"@) == Some(formal::Json::Str("simple"@)) ==> f == simple_lower(),
{
    names!();
    letters!["case" "simple"];
    Case::Simple.lemma_reads();
    reveal(form::function_form);
    reveal(form::lower_form);
}

/// `length` in bytes.
proof fn lemma_bytes(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(
            e,
            means::Function::Length { unit: means::Choice::Set(Unit::Byte) },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(per_text(v, |s: Text| int_value(length(s, Unit::Byte) as int))),
{
    reveal(call);
    reveal(function);
    lemma_has_text(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
}

/// `split` by a text.
proof fn lemma_split(e: Env, v: Value, by: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Split, seq![v, Value::Str(by)], false, inner) == Ok::<Value, Stop>(
            per_text(v, parted(by)),
        ),
{
    reveal(call);
    lemma_has_text(v);
    let args = seq![v, Value::Str(by)];
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= seq![one(v), Value::Str(by)]);
    assert(own[0] == one(v) && own[1] == Value::Str(by));
    lemma_split_function(e, own, by, inner);
}

/// The parts of a text between another, as values.
spec fn parted(by: Text) -> spec_fn(Text) -> Value {
    |s: Text| texts(split(s, by))
}

proof fn lemma_split_function(
    e: Env,
    of: Seq<Value>,
    by: Text,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of.len() == 2,
        of[1] == Value::Str(by),
    ensures
        function(e, means::Function::Split, of, inner) == Ok::<Value, Stop>(
            parted(by)(group_text(as_text(of[0]))),
        ),
{
    reveal(function);
    assert(group_text(as_text(of[1])) == by);
}

/// The last of some texts.
proof fn lemma_last(e: Env, of: Seq<Text>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        of.len() > 0,
    ensures
        call(e, means::Function::Get, seq![texts(of), Value::Int(-1)], false, inner) == Ok::<
            Value,
            Stop,
        >(Value::Str(of.last())),
{
    reveal(call);
    let args = seq![texts(of), Value::Int(-1)];
    assert(!(args[0] is Missing) && !(args[1] is Missing));
    lemma_last_function(e, args, of, inner);
}

/// Some texts as a list.
pub open spec fn texts(of: Seq<Text>) -> Value {
    Value::List(of.map_values(|s: Text| Value::Str(s)))
}

#[verifier::spinoff_prover]
proof fn lemma_last_function(
    e: Env,
    args: Seq<Value>,
    of: Seq<Text>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of.len() > 0,
        args.len() == 2,
        args[0] == texts(of),
        args[1] == Value::Int(-1),
    ensures
        function(e, means::Function::Get, args, inner) == Ok::<Value, Stop>(Value::Str(of.last())),
{
    reveal(function);
    let items = listed(texts(of));
    assert(items.len() == of.len());
    assert(items[items.len() - 1] == Value::Str(of.last()));
    assert(opentide_semantics::function::get(args[0], args[1]) == Value::Str(of.last()));
}

/// And of none.
proof fn lemma_last_of_none(e: Env, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Get, seq![Value::Missing, Value::Int(-1)], false, inner) == Ok::<
            Value,
            Stop,
        >(Value::Missing),
{
    reveal(call);
    assert(seq![Value::Missing, Value::Int(-1)][0] is Missing);
}

/// The last part between a character is what follows the last one.
proof fn lemma_last_part(s: Text, by: char)
    ensures
        split(s, seq![by]).len() > 0,
        split(s, seq![by]).last() == after_last(s, by),
    decreases s.len(),
{
    lemma_find(s, by, 0);
    match find(s, seq![by], 0) {
        Some(n) if n + 1 <= s.len() => {
            let rest = s.skip((n + 1) as int);
            lemma_last_part(rest, by);
            lemma_after(s.take((n + 1) as int), rest, by);
            assert(s.take((n + 1) as int) + rest =~= s);
        },
        _ => {
            lemma_none(s, by);
        },
    }
}

/// What stands before one of them says nothing.
proof fn lemma_after(a: Text, b: Text, by: char)
    requires
        a.len() > 0,
        a.last() == by,
    ensures
        after_last(a + b, by) == after_last(b, by),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_after(a, b.drop_last(), by);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

proof fn lemma_none(s: Text, by: char)
    requires
        !s.contains(by),
    ensures
        after_last(s, by) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.contains(s.last()));
        assert forall|c: char| #[trigger] s.drop_last().contains(c) implies s.contains(c) by {
            let i = choose|i: int| 0 <= i < s.drop_last().len() && s.drop_last()[i] == c;
            assert(s[i] == c);
        }
        lemma_none(s.drop_last(), by);
        assert(s.drop_last().push(s.last()) =~= s);
    } else {
        assert(s =~= Seq::empty());
    }
}

/// A character is found where it first stands.
pub proof fn lemma_find(s: Text, by: char, from: nat)
    ensures
        match find(s, seq![by], from) {
            Some(n) => from <= n < s.len() && s[n as int] == by && forall|i: int|
                from <= i < n ==> s[i] != by,
            None => forall|i: int| from <= i < s.len() ==> s[i] != by,
        },
    decreases s.len() + 1 - from,
{
    if from <= s.len() {
        lemma_find(s, by, from + 1);
        if starts(s.skip(from as int), seq![by]) {
            assert(s.skip(from as int).take(1)[0] == by);
        } else if from < s.len() && s[from as int] == by {
            assert(s.skip(from as int).take(1) =~= seq![by]);
        }
    }
}

/// `concat`.
pub(crate) proof fn lemma_concat(
    e: Env,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        values.len() > 0,
    ensures
        call(
            e,
            means::Function::Concat { missing: means::Choice::Set("spread"@) },
            values,
            false,
            inner,
        ) == Ok::<Value, Stop>(together(values, Seq::empty())),
{
    reveal(call);
    reveal(function);
    let own = values.map_values(|v: Value| one(v));
    lemma_all_texts(values);
    match all_texts(values) {
        Some(of) => {
            assert forall|i: int| 0 <= i < own.len() implies !((#[trigger] own[i]) is Missing) && !(
            own[i] is List) by {
                lemma_has_text(values[i]);
                assert(as_text(values[i]) == Some(of[i]));
            }
        },
        None => {
            let i = choose|i: int| 0 <= i < values.len() && as_text(#[trigger] values[i]) is None;
            lemma_has_text(values[i]);
            assert(own[i] == one(values[i]));
            assert(some_missing(own) || some_list(own, 0));
        },
    }
}

/// `join`, of a list and a text.
proof fn lemma_join(e: Env, v: Value, by: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Join, seq![v, by], false, inner) == Ok::<Value, Stop>(
            per_text(by, |by: Text| together(listed(v), by)),
        ),
{
    reveal(call);
    reveal(function);
    let args = seq![v, by];
    assert(args[0] == v && args[1] == by);
    lemma_has_text(by);
    if v is Missing {
        reveal_with_fuel(all_texts, 2);
        assert(listed(v).last() is Missing);
    }
    if by is Missing {
        assert(some_missing(args));
    }
    if !(v is Missing) && !(by is Missing) {
        assert(!some_missing(args));
    }
}

/// `size`.
proof fn lemma_size(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Size, seq![v], false, inner) == Ok::<Value, Stop>(how_many(v)),
{
    reveal(call);
    reveal(function);
    assert(seq![v][0] == v);
}

/// `list`.
proof fn lemma_list(e: Env, values: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::List, values, false, inner) == Ok::<Value, Stop>(
            Value::List(present(values)),
        ),
{
    reveal(call);
}

/// `list_map`.
proof fn lemma_over_each(
    e: Env,
    name: Text,
    make: Box<means::Term>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
    f: spec_fn(Value) -> Value,
)
    requires
        forall|i: int|
            !(v is Missing) && 0 <= i < listed(v).len() ==> #[trigger] inner(i, listed(v)[i])
                == Ok::<Value, Stop>(f(listed(v)[i])),
    ensures
        call(e, means::Function::ListMap { name, make }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(over_each(v, f)),
{
    reveal(call);
    reveal(function);
    assert(seq![v][0] == v);
    if v is Missing {
        return;
    }
    let g = |i: int| inner(i, listed(v)[i]);
    lemma_each(listed(v).len(), g);
    if let Ok(of) = each_fate(listed(v).len(), g) {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] == f(listed(v)[i]) by {
            assert(g(i) == Ok::<Value, Stop>(of[i]));
        }
        assert(of =~= listed(v).map_values(f));
    }
}

/// The elements of a list that something holds for.
pub open spec fn kept_of(v: Value, hold: spec_fn(Value) -> bool) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::List(listed(v).filter(hold))
    }
}

/// `list_filter`.
proof fn lemma_filtered(
    e: Env,
    name: Text,
    condition: Box<means::Predicate>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
    hold: spec_fn(Value) -> bool,
)
    requires
        forall|i: int|
            !(v is Missing) && 0 <= i < listed(v).len() ==> #[trigger] inner(i, listed(v)[i])
                == Ok::<Value, Stop>(Value::Bool(hold(listed(v)[i]))),
    ensures
        call(e, means::Function::ListFilter { name, condition }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(kept_of(v, hold)),
{
    reveal(call);
    reveal(function);
    let items = listed(v);
    assert(seq![v][0] == v);
    if v is Missing {
        return;
    }
    let g = |i: int| inner(i, listed(v)[i]);
    lemma_each(items.len(), g);
    if let Ok(of) = each_fate(items.len(), g) {
        assert forall|i: int| 0 <= i < of.len() implies of[i] == Value::Bool(hold(items[i])) by {
            assert(g(i) == Ok::<Value, Stop>(of[i]));
        }
        lemma_chosen(items, of, hold);
    }
}

proof fn lemma_chosen(items: Seq<Value>, said: Seq<Value>, hold: spec_fn(Value) -> bool)
    requires
        items.len() == said.len(),
        forall|i: int| 0 <= i < items.len() ==> said[i] == Value::Bool(hold(#[trigger] items[i])),
    ensures
        chosen(items, said).len() == holding(items, hold),
        chosen(items, said) == items.filter(hold),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() == 0 {
        assert(items.filter(hold) =~= Seq::<Value>::empty());
    }
    if items.len() > 0 {
        assert(said.last() == Value::Bool(hold(items[items.len() - 1])));
        assert forall|i: int| 0 <= i < items.len() - 1 implies said.drop_last()[i] == Value::Bool(
            hold(#[trigger] items.drop_last()[i]),
        ) by {
            assert(items.drop_last()[i] == items[i]);
        }
        lemma_chosen(items.drop_last(), said.drop_last(), hold);
    }
}

/// The functions a call without options is read as here.
pub open spec fn bare(name: Text) -> Option<means::Function> {
    if name == "split"@ {
        Some(means::Function::Split)
    } else if name == "join"@ {
        Some(means::Function::Join)
    } else if name == "size"@ {
        Some(means::Function::Size)
    } else if name == "list"@ {
        Some(means::Function::List)
    } else if name == "get"@ {
        Some(means::Function::Get)
    } else if name == "concat"@ {
        Some(means::Function::Concat { missing: means::Choice::Set("spread"@) })
    } else {
        bare_of_lists(name)
    }
}

/// Those that look at the places and the order of a list.
pub open spec fn bare_of_lists(name: Text) -> Option<means::Function> {
    if name == "least"@ {
        Some(means::Function::Least)
    } else if name == "slice"@ {
        Some(means::Function::Slice)
    } else if name == "list_sort"@ {
        Some(means::Function::ListSort)
    } else if name == "list_distinct"@ {
        Some(means::Function::ListDistinct)
    } else if name == "list_concat"@ {
        Some(means::Function::ListConcat)
    } else if name == "list_zip"@ {
        Some(means::Function::ListZip)
    } else if name == "index_of"@ {
        Some(means::Function::IndexOf)
    } else {
        None
    }
}

/// A call of one of them is one.
proof fn lemma_bare(name: Text, args: formal::Json, f: means::Function)
    requires
        bare(name) is Some,
        says_function(call_json(name, args), f),
    ensures
        Some(f) == bare(name),
{
    names!();
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::concat_form);
    lemma_calls(name, args);
}

/// One with a letter case, a unit, or a part of its own over each element.
proof fn lemma_with_options(
    name: Text,
    args: formal::Json,
    j: formal::Json,
    deep: nat,
    f: means::Function,
)
    requires
        calls(j, name, args),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        name == "lower"@ && get(j, "case"@) == Some(formal::Json::Str("ascii"@)) ==> f == cased(
            false,
        ),
        name == "upper"@ && get(j, "case"@) == Some(formal::Json::Str("ascii"@)) ==> f == cased(
            true,
        ),
        name == "length"@ && get(j, "unit"@) == Some(formal::Json::Str("byte"@)) ==> f == (
        means::Function::Length { unit: means::Choice::Set(Unit::Byte) }),
        name == "list_map"@ ==> (f matches means::Function::ListMap { name, make } && get(j, "as"@)
            == Some(formal::Json::Str(name)) && (get(j, "do"@) matches Some(of) && says_term(
            of,
            *make,
        ))),
        name == "list_filter"@ ==> (f matches means::Function::ListFilter { name, condition }
            && get(j, "as"@) == Some(formal::Json::Str(name)) && (get(j, "where"@) matches Some(of)
            && says(of, *condition))),
{
    names!();
    letters!["case" "ascii" "unit" "byte" "as" "do" "where"];
    Case::Ascii.lemma_reads();
    TextUnit::Byte.lemma_reads();
    reveal(form::function_form);
    reveal(form::lower_form);
    reveal(form::upper_form);
    reveal(form::length_form);
    reveal(form::list_map_form);
    reveal(form::list_filter_form);
    reveal(says);
    reveal(says_term);
}

/// A call with an option has only the keys of terms.
proof fn lemma_plain_option(
    j: formal::Json,
    name: Seq<char>,
    args: formal::Json,
    key: Seq<char>,
    v: formal::Json,
    r: formal::Json,
)
    requires
        put_in(j, key, v, r),
        j is Object,
        get(j, "row"@) is None,
        key != "row"@,
    ensures
        plainly(r),
{
}

/// Whether a draft is read as a call of just this function on these.
pub open spec fn made_call(r: Term, f: means::Function, args: Seq<Term>) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Call(g, xs, false) && g == f
            && terms_say(each(args), xs))
}

/// Whether a function gives a value for these, one with no part of its own.
pub open spec fn comes_out(e: Env, f: means::Function, values: Seq<Value>, v: Value) -> bool {
    forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(v)
}

/// Such a call is worth what its function gives.
pub proof fn lemma_call_worth(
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

/// `upper` and `lower` with their case.
proof fn lemma_cased_made(first: Term, r: Term, upper: bool, args: Seq<Term>)
    requires
        first.formal() == call_json(
            if upper {
                "upper"@
            } else {
                "lower"@
            },
            each(args),
        ),
        put_in(first.formal(), "case"@, Case::Ascii.formal(), r.formal()),
    ensures
        made_call(r, cased(upper), args),
        plainly(r.formal()),
{
    names!();
    letters!["case" "ascii" "field" "const" "row"];
    let name = if upper {
        "upper"@
    } else {
        "lower"@
    };
    lemma_calls(name, each(args));
    lemma_option(first.formal(), name, each(args), "case"@, Case::Ascii.formal(), r.formal());
    lemma_plain_option(first.formal(), name, each(args), "case"@, Case::Ascii.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == cased(upper) && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), name, each(args), x);
        lemma_with_options(name, each(args), r.formal(), deep, x->Call_0);
    }
}

/// `length` in bytes.
proof fn lemma_bytes_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("length"@, each(args)),
        put_in(first.formal(), "unit"@, TextUnit::Byte.formal(), r.formal()),
    ensures
        made_call(r, means::Function::Length { unit: means::Choice::Set(Unit::Byte) }, args),
        plainly(r.formal()),
{
    letters!["unit" "byte" "field" "const" "call" "args" "lists" "row"];
    lemma_calls("length"@, each(args));
    lemma_option(
        first.formal(),
        "length"@,
        each(args),
        "unit"@,
        TextUnit::Byte.formal(),
        r.formal(),
    );
    lemma_plain_option(
        first.formal(),
        "length"@,
        each(args),
        "unit"@,
        TextUnit::Byte.formal(),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Length {
        unit: means::Choice::Set(Unit::Byte),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "length"@, each(args), x);
        lemma_with_options("length"@, each(args), r.formal(), deep, x->Call_0);
    }
}

} // verus!

/// A call that has no options.
#[verus_spec(r =>
    requires
        bare(name@) is Some,
    ensures
        plainly(r.formal()),
        made_call(r, bare(name@)->0, args@),
)]
pub(crate) fn plain_call(name: &str, args: Vec<Term>) -> Term {
    proof_decl! { let ghost given = args@; }
    let r = Term::call(name, args);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == bare(name@)->0 && terms_say(each(given), xs)) by {
            lemma_bare(name@, each(given), x->Call_0);
        }
    }
    r
}

/// A text with its letters `A` to `Z` in upper case, or in lower case.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, per_text(v, |s: Text| Value::Str(in_case(s, upper)))),
)]
pub fn in_ascii_case(of: Term, upper: bool) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call(if upper { "upper" } else { "lower" }, args);
    proof_decl! { let ghost before = first; }
    let r = first.with("case", Case::Ascii);
    proof! {
        lemma_cased_made(before, r, upper, given);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, per_text(v, |s: Text| Value::Str(in_case(s, upper)))) by {
            let u = per_text(v, |s: Text| Value::Str(in_case(s, upper)));
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, cased(upper), values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_cased(w.env, upper, v, inner);
            }
            lemma_call_worth(w, r, cased(upper), given, at, seq![v], u);
        }
    }
    r
}

/// A text in Unicode's lower case, each character as itself may become several.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, per_text(v, |s: Text| Value::Str(unicode_lower(s, true)))),
)]
pub fn in_full_lower_case(of: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("lower", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("case", Case::Full);
    proof! {
        lemma_full_made(before, r, given);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, per_text(v, |s: Text| Value::Str(unicode_lower(s, true)))) by {
            let u = per_text(v, |s: Text| Value::Str(unicode_lower(s, true)));
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, full_lower(), values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_full(w.env, v, inner);
            }
            lemma_call_worth(w, r, full_lower(), given, at, seq![v], u);
        }
    }
    r
}

/// A text in Unicode's lower case, each character by its simple mapping.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, per_text(v, |s: Text| Value::Str(unicode_lower(s, false)))),
        forall|w: World, at: Scope, may: Comes| #[trigger] worth_any(w, of, at, may) ==> worth_any(w, r, at, lowered_comes(w.env, may)),
)]
pub fn in_simple_lower_case(of: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("lower", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("case", Case::Simple);
    proof! {
        lemma_simple_made(before, r, given);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, per_text(v, |s: Text| Value::Str(unicode_lower(s, false)))) by {
            let u = per_text(v, |s: Text| Value::Str(unicode_lower(s, false)));
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, simple_lower(), values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_simple(w.env, v, inner);
            }
            lemma_call_worth(w, r, simple_lower(), given, at, seq![v], u);
        }
        assert forall|w: World, at: Scope, may: Comes| #[trigger] worth_any(w, of, at, may) implies worth_any(w, r, at, lowered_comes(w.env, may)) by {
            assert(given =~= seq![of]);
            lemma_call_worth_any(w, r, simple_lower(), false, given, at, seq![may]);
        }
    }
    r
}

/// A text in Unicode's upper case, each character by its simple mapping.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, per_text(v, |s: Text| Value::Str(unicode_upper(s, false)))),
)]
pub fn in_simple_upper_case(of: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("upper", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("case", Case::Simple);
    proof! {
        lemma_simple_upper_made(before, r, given);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, per_text(v, |s: Text| Value::Str(unicode_upper(s, false)))) by {
            let u = per_text(v, |s: Text| Value::Str(unicode_upper(s, false)));
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, simple_upper(), values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_simple_upper(w.env, v, inner);
            }
            lemma_call_worth(w, r, simple_upper(), given, at, seq![v], u);
        }
    }
    r
}

/// The length of a text in bytes.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, per_text(v, |s: Text| int_value(length(s, Unit::Byte) as int))),
)]
pub fn bytes(of: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("length", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("unit", TextUnit::Byte);
    proof! {
        let f = means::Function::Length { unit: means::Choice::Set(Unit::Byte) };
        lemma_bytes_made(before, r, given);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, per_text(v, |s: Text| int_value(length(s, Unit::Byte) as int))) by {
            let u = per_text(v, |s: Text| int_value(length(s, Unit::Byte) as int));
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, f, values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_bytes(w.env, v, inner);
            }
            lemma_call_worth(w, r, f, given, at, seq![v], u);
        }
    }
    r
}

/// What a text has after the last `/`; all of it where it has none.
#[must_use]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, per_text(v, |s: Text| Value::Str(after_last(s, '/')))),
)]
pub fn after_the_last_slash(of: Term) -> Term {
    let by = Term::text("/");
    let last = Term::constant(Constant::Int(-1));
    proof_decl! { let ghost given = seq![of, by]; }
    proof! { names!(); }
    let cut = plain_call("split", vec![of, by]);
    proof_decl! { let ghost second = seq![cut, last]; }
    let r = plain_call("get", vec![cut, last]);
    proof! {
        reveal_strlit("/");
        assert("/"@ =~= seq!['/']);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, per_text(v, |s: Text| Value::Str(after_last(s, '/')))) by {
            let parts = per_text(v, parted("/"@));
            let u = per_text(v, |s: Text| Value::Str(after_last(s, '/')));
            lemma_text_worth(w, by, at, "/"@);
            lemma_constant_worth(w, Constant::Int(-1i64), last, at);
            let values = seq![v, Value::Str("/"@)];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::Split, values, false, inner) == Ok::<Value, Stop>(parts) by {
                lemma_split(w.env, v, "/"@, inner);
            }
            lemma_call_worth(w, cut, means::Function::Split, given, at, seq![v, Value::Str("/"@)], parts);
            let values = seq![parts, Value::Int(-1)];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::Get, values, false, inner) == Ok::<Value, Stop>(u) by {
                match as_text(v) {
                    Some(s) => {
                        lemma_last_part(s, '/');
                        lemma_last(w.env, split(s, "/"@), inner);
                    },
                    None => lemma_last_of_none(w.env, inner),
                }
            }
            lemma_call_worth(w, r, means::Function::Get, second, at, seq![parts, Value::Int(-1)], u);
        }
    }
    r
}

verus! {

/// Whether each of some terms has the value beside it.
pub open spec fn all_worth(w: World, of: Seq<Term>, at: Scope, values: Seq<Value>) -> bool {
    &&& of.len() == values.len()
    &&& forall|i: int| 0 <= i < of.len() ==> worth(w, #[trigger] of[i], at, values[i])
}

} // verus!

/// The parts of a text between another.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, per_text(v, |s: Text| texts(split(s, by@)))),
)]
pub fn cut_by(of: Term, by: &str) -> Term {
    let by_it = Term::text(by);
    proof_decl! { let ghost given = seq![of, by_it]; }
    proof! { names!(); }
    let r = plain_call("split", vec![of, by_it]);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, per_text(v, |s: Text| texts(split(s, by@)))) by {
            let parts = per_text(v, parted(by@));
            lemma_text_worth(w, by_it, at, by@);
            let values = seq![v, Value::Str(by@)];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::Split, values, false, inner) == Ok::<Value, Stop>(parts) by {
                lemma_split(w.env, v, by@, inner);
            }
            lemma_call_worth(w, r, means::Function::Split, given, at, seq![v, Value::Str(by@)], parts);
            assert(parts == per_text(v, |s: Text| texts(split(s, by@))));
        }
    }
    r
}

/// The texts of a list that have a character.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, of, at, Value::Missing) ==> worth(w, r, at, Value::Missing),
        forall|w: World, at: Scope, all: Seq<Text>| #[trigger] worth(w, of, at, texts(all)) ==> worth(w, r, at, texts(all.filter(|s: Text| s.len() > 0))),
)]
pub fn without_empty(of: Term) -> Term {
    let one = crate::index::element();
    let nothing = Term::text("");
    let same = crate::index::beside(&one, Op::Eq(None), nothing);
    proof_decl! { let ghost equal = same; }
    let holds = crate::index::negated(same);
    proof_decl! { let ghost own = of; }
    let args = vec![of];
    let first = Term::call("list_filter", args);
    proof_decl! { let ghost a = first; }
    let second = first.with("as", "t");
    proof_decl! { let ghost b = second; }
    let r = second.with("where", holds);
    proof! {
        assert(seq![own] =~= args@);
        lemma_filtered_made(a, b, r, own, "t"@, holds);
        let hold = |v: Value| v != Value::Str(""@);
        assert forall|w: World, at: Scope| #[trigger] worth(w, own, at, Value::Missing) implies worth(w, r, at, Value::Missing) by {
            lemma_nothing_filtered(w, r, own, "t"@, holds, at);
        }
        assert forall|w: World, at: Scope, all: Seq<Text>| #[trigger] worth(w, own, at, texts(all)) implies worth(w, r, at, texts(all.filter(|s: Text| s.len() > 0))) by {
            let items = texts(all)->List_0;
            assert forall|i: int| 0 <= i < items.len() implies true_when(w, holds, at.element(0, "t"@, #[trigger] items[i]), hold(items[i])) by {
                let here = at.element(0, "t"@, items[i]);
                assert(worth(w, one, here, items[i]));
                lemma_text_worth(w, nothing, here, ""@);
                let e = crate::indexed::compared(w.env, w.module.tokenizers, means::Op::Eq, items[i], Value::Str(""@));
                assert(e == !hold(items[i])) by {
                    lemma_same_text(w.env, w.module.tokenizers, all[i], ""@);
                }
                assert(true_when(w, equal, here, e));
                assert forall|p: means::Predicate| #[trigger] says(holds.formal(), p) implies tells(w, p, here, !e) by {
                    let q = *p->Not_0;
                    lemma_not_tells(w, *q->Settle_0, here, e);
                }
            }
            lemma_which_filtered(w, r, own, "t"@, holds, at, items, hold);
            lemma_texts_kept(all);
        }
    }
    r
}

verus! {

/// Two texts are one where they are the same.
proof fn lemma_same_text(e: Env, own: Map<Text, Text>, a: Text, b: Text)
    ensures
        crate::indexed::compared(e, own, means::Op::Eq, Value::Str(a), Value::Str(b)) == (a == b),
{
    let p = crate::told::plain(means::Op::Eq, Case::Exact);
    let (x, y) = (Value::Str(a), Value::Str(b));
    assert(listed(one(x)) =~= seq![x]);
    assert(seq![y][0] == y);
    assert(opentide_semantics::test::compare(e, own, p, x, y) is True <==> a == b);
    assert(listed(one(x))[0] == x);
}

/// The texts that are kept are the values that are.
proof fn lemma_texts_kept(all: Seq<Text>)
    ensures
        texts(all)->List_0.filter(|v: Value| v != Value::Str(""@)) == texts(
            all.filter(|s: Text| s.len() > 0),
        )->List_0,
    decreases all.len(),
{
    let (hold, some) = (|v: Value| v != Value::Str(""@), |s: Text| s.len() > 0);
    let items = texts(all)->List_0;
    reveal(Seq::filter);
    if all.len() > 0 {
        let (rest, last) = (all.drop_last(), all.last());
        lemma_texts_kept(rest);
        assert(items.drop_last() =~= texts(rest)->List_0);
        assert(items.last() == Value::Str(last));
        reveal_strlit("");
        assert((last == ""@) == (last.len() == 0)) by {
            if last.len() == 0 {
                assert(last =~= ""@);
            }
        }
        assert(items.filter(hold) =~= texts(all.filter(some))->List_0);
    } else {
        assert(items.filter(hold) =~= texts(all.filter(some))->List_0);
    }
}

} // verus!

/// Some texts one after the other; `missing` where one is.
#[must_use]
#[verus_spec(r =>
    requires
        parts@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, parts@, at, values) ==> worth(w, r, at, together(values, Seq::empty())),
)]
pub fn concat(parts: Vec<Term>) -> Term {
    proof_decl! { let ghost given = parts@; }
    proof! { names!(); }
    let r = plain_call("concat", parts);
    proof! {
        let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, given, at, values) implies worth(w, r, at, together(values, Seq::empty())) by {
            let u = together(values, Seq::empty());
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, f, values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_concat(w.env, values, inner);
            }
            lemma_call_worth(w, r, f, given, at, values, u);
        }
    }
    r
}

/// Some texts with another between them; `missing` where one of them is, or the
/// other, also where it stands between none.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>, b: Value| #[trigger] all_worth(w, parts@, at, values) && #[trigger] worth(w, by, at, b)
            && (as_text(b) is Some || values.len() > 1) ==> worth(w, r, at, per_text(b, |by: Text| together(values, by))),
)]
pub fn with_between(parts: Vec<Term>, by: Term) -> Term {
    proof_decl! { let ghost given = parts@; }
    if parts.is_empty() {
        let r = Term::text("");
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(Seq::empty())) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, Value::Str(Seq::empty())) by {
                    crate::told::lemma_plain_gives(w, x, at, Value::Str(Seq::empty()));
                }
            }
            assert forall|w: World, at: Scope, values: Seq<Value>, b: Value| #[trigger] all_worth(w, given, at, values) && #[trigger] worth(w, by, at, b)
                && (as_text(b) is Some || values.len() > 1) implies worth(w, r, at, per_text(b, |by: Text| together(values, by))) by {
                assert(worth(w, r, at, Value::Str(Seq::empty())));
            }
        }
        return r;
    }
    let mut all: Vec<Term> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            alike_terms(all@, between(given.take(iter.index() as int), by)),
    ))]
    for part in parts {
        proof_decl! { let ghost n = iter.index() as int; }
        proof! {
            assert(given.take(n + 1).drop_last() =~= given.take(n));
            assert(given.take(n + 1).last() == part);
            lemma_between_len(given.take(n), by);
        }
        if !all.is_empty() {
            all.push(by.again());
        }
        all.push(part);
        proof! { assert(alike_terms(all@, between(given.take(n + 1), by))); }
    }
    proof! {
        assert(given.take(given.len() as int) =~= given);
        lemma_between_len(given, by);
    }
    proof_decl! { let ghost made = all@; }
    let r = concat(all);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>, b: Value| #[trigger] all_worth(w, given, at, values) && #[trigger] worth(w, by, at, b)
            && (as_text(b) is Some || values.len() > 1) implies worth(w, r, at, per_text(b, |by: Text| together(values, by))) by {
            lemma_between_worth(w, given, by, at, values, b);
            lemma_between_texts(values, b);
            assert forall|i: int| 0 <= i < made.len() implies worth(w, #[trigger] made[i], at, between(values, b)[i]) by {
                assert(worth(w, between(given, by)[i], at, between(values, b)[i]));
            }
            assert(all_worth(w, made, at, between(values, b)));
        }
    }
    r
}

verus! {

/// Whether some terms are written as others are.
pub open spec fn alike_terms(some: Seq<Term>, others: Seq<Term>) -> bool {
    &&& some.len() == others.len()
    &&& forall|i: int| 0 <= i < some.len() ==> (#[trigger] some[i]).formal() == others[i].formal()
}

/// Some of a kind with another between each two of them.
pub open spec fn between<T>(of: Seq<T>, by: T) -> Seq<T>
    decreases of.len(),
{
    if of.len() <= 1 {
        of
    } else {
        between(of.drop_last(), by).push(by).push(of.last())
    }
}

proof fn lemma_between_len<T>(of: Seq<T>, by: T)
    ensures
        between(of, by).len() == if of.len() == 0 {
            0
        } else {
            2 * of.len() - 1
        },
    decreases of.len(),
{
    if of.len() > 1 {
        lemma_between_len(of.drop_last(), by);
    }
}

/// Terms with another between them have the values with its value between them.
proof fn lemma_between_worth(
    w: World,
    of: Seq<Term>,
    by: Term,
    at: Scope,
    values: Seq<Value>,
    b: Value,
)
    requires
        all_worth(w, of, at, values),
        worth(w, by, at, b),
    ensures
        all_worth(w, between(of, by), at, between(values, b)),
    decreases of.len(),
{
    if of.len() > 1 {
        let (rest, some) = (of.drop_last(), values.drop_last());
        assert forall|i: int| 0 <= i < rest.len() implies worth(
            w,
            #[trigger] rest[i],
            at,
            some[i],
        ) by {
            assert(worth(w, of[i], at, values[i]));
        }
        lemma_between_worth(w, rest, by, at, some, b);
        let (all, all_values) = (between(of, by), between(values, b));
        let n = between(rest, by).len() as int;
        assert(worth(w, of[of.len() - 1], at, values[of.len() - 1]));
        assert forall|i: int| 0 <= i < all.len() implies worth(
            w,
            #[trigger] all[i],
            at,
            all_values[i],
        ) by {
            if i < n {
                assert(worth(w, between(rest, by)[i], at, between(some, b)[i]));
            }
        }
    }
}

/// One text of them all, either way.
proof fn lemma_between_texts(values: Seq<Value>, b: Value)
    requires
        as_text(b) is Some || values.len() > 1,
        values.len() > 0,
    ensures
        together(between(values, b), Seq::empty()) == per_text(b, |by: Text| together(values, by)),
        all_texts(between(values, b)) is Some == (all_texts(values) is Some && as_text(b) is Some),
        all_texts(values) matches Some(of) ==> of.len() == values.len(),
        all_texts(between(values, b)) matches Some(of) ==> of.len() > 0,
    decreases values.len(),
{
    let nothing = Seq::<char>::empty();
    if values.len() == 1 {
        reveal_with_fuel(all_texts, 2);
        assert(values.drop_last() =~= Seq::empty());
        if all_texts(values) is Some {
            let by = as_text(b)->0;
            let of = all_texts(values)->0;
            assert(of.len() == 1);
            assert(joined(of, by) == of[0] && joined(of, nothing) == of[0]);
        }
    } else {
        let (rest, last) = (values.drop_last(), values.last());
        let before = between(rest, b);
        let all = between(values, b);
        lemma_between_len(rest, b);
        assert(all.last() == last && before.push(b).last() == b);
        assert(all.drop_last() =~= before.push(b));
        assert(before.push(b).drop_last() =~= before);
        lemma_all_texts(rest);
        lemma_all_texts(before);
        assert(all_texts(before.push(b)) is Some ==> as_text(b) is Some);
        if as_text(b) is None {
            assert(all_texts(all) is None);
        } else {
            lemma_between_texts(rest, b);
            let by = as_text(b)->0;
            if all_texts(rest) is Some && as_text(last) is Some {
                let (some, end) = (all_texts(rest)->0, as_text(last)->0);
                let these = all_texts(before)->0;
                assert(some.push(end).drop_last() =~= some);
                assert(these.push(by).push(end).drop_last() =~= these.push(by));
                assert(these.push(by).drop_last() =~= these);
                assert(joined(these, nothing) == joined(some, by));
                assert(joined(these.push(by), nothing) == joined(these, nothing) + nothing + by);
                assert(joined(these.push(by).push(end), nothing) == joined(these.push(by), nothing)
                    + nothing + end);
                assert(joined(these.push(by).push(end), nothing) =~= joined(these, nothing) + by
                    + end);
                assert(joined(some.push(end), by) =~= joined(some, by) + by + end);
            }
        }
    }
}

} // verus!

/// The texts of a list with another between them.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, b: Value| #[trigger] worth(w, of, at, v) && #[trigger] worth(w, by, at, b) ==> worth(w, r, at, per_text(b, |by: Text| together(listed(v), by))),
)]
pub fn join(of: Term, by: Term) -> Term {
    proof_decl! { let ghost given = seq![of, by]; }
    proof! { names!(); }
    let r = plain_call("join", vec![of, by]);
    proof! {
        assert forall|w: World, at: Scope, v: Value, b: Value| #[trigger] worth(w, of, at, v) && #[trigger] worth(w, by, at, b) implies worth(w, r, at, per_text(b, |by: Text| together(listed(v), by))) by {
            let u = per_text(b, |by: Text| together(listed(v), by));
            let values = seq![v, b];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::Join, values, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_join(w.env, v, b, inner);
            }
            lemma_call_worth(w, r, means::Function::Join, given, at, seq![v, b], u);
        }
    }
    r
}

/// How many values one is.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, how_many(v)),
)]
pub fn size(of: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    proof! { names!(); }
    let r = plain_call("size", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, how_many(v)) by {
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::Size, values, false, inner) == Ok::<Value, Stop>(how_many(v)) by {
                lemma_size(w.env, v, inner);
            }
            lemma_call_worth(w, r, means::Function::Size, given, at, seq![v], how_many(v));
        }
    }
    r
}

verus! {

/// Whether a draft is a list with a term made of each of its elements.
pub open spec fn is_mapped(r: Term, of: Term, name: Text, make: Term) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Call(
            means::Function::ListMap { name: n, make: m },
            xs,
            false,
        ) && n == name && says_term(make.formal(), *m) && terms_say(each(seq![of]), xs))
}

/// Whether a draft is the elements of a list that a predicate holds for.
pub open spec fn is_filtered(r: Term, of: Term, name: Text, holds: Predicate) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Call(
            means::Function::ListFilter { name: n, condition: p },
            xs,
            false,
        ) && n == name && says(holds.formal(), *p) && terms_say(each(seq![of]), xs))
}

/// `list_map` as it is written.
proof fn lemma_mapped_made(first: Term, second: Term, r: Term, of: Term, name: Text, make: Term)
    requires
        first.formal() == call_json("list_map"@, each(seq![of])),
        put_in(first.formal(), "as"@, formal::Json::Str(name), second.formal()),
        put_in(second.formal(), "do"@, make.formal(), r.formal()),
    ensures
        is_mapped(r, of, name, make),
        plainly(r.formal()),
{
    letters!["as" "do" "field" "const" "call" "args" "lists" "row"];
    let args = each(seq![of]);
    let (a, b, c) = (first.formal(), second.formal(), r.formal());
    lemma_calls("list_map"@, args);
    lemma_option(a, "list_map"@, args, "as"@, formal::Json::Str(name), b);
    lemma_option(b, "list_map"@, args, "do"@, make.formal(), c);
    assert(get(b, "row"@) is None);
    lemma_plain_option(b, "list_map"@, args, "do"@, make.formal(), c);
    assert(get(c, "as"@) == get(b, "as"@));
    assert forall|x: means::Term| #[trigger] says_term(c, x) implies (x matches means::Term::Call(
        means::Function::ListMap { name: n, make: m },
        xs,
        false,
    ) && n == name && says_term(make.formal(), *m) && terms_say(args, xs)) by {
        let deep = lemma_called(c, "list_map"@, args, x);
        lemma_with_options("list_map"@, args, c, deep, x->Call_0);
    }
}

/// `list_filter` as it is written.
pub proof fn lemma_filtered_made(
    first: Term,
    second: Term,
    r: Term,
    of: Term,
    name: Text,
    holds: Predicate,
)
    requires
        first.formal() == call_json("list_filter"@, each(seq![of])),
        put_in(first.formal(), "as"@, formal::Json::Str(name), second.formal()),
        put_in(second.formal(), "where"@, holds.formal(), r.formal()),
    ensures
        is_filtered(r, of, name, holds),
        plainly(r.formal()),
{
    letters!["as" "where" "field" "const" "call" "args" "lists" "row"];
    let args = each(seq![of]);
    let (a, b, c) = (first.formal(), second.formal(), r.formal());
    lemma_calls("list_filter"@, args);
    lemma_option(a, "list_filter"@, args, "as"@, formal::Json::Str(name), b);
    lemma_option(b, "list_filter"@, args, "where"@, holds.formal(), c);
    assert(get(b, "row"@) is None);
    lemma_plain_option(b, "list_filter"@, args, "where"@, holds.formal(), c);
    assert(get(c, "as"@) == get(b, "as"@));
    assert forall|x: means::Term| #[trigger] says_term(c, x) implies (x matches means::Term::Call(
        means::Function::ListFilter { name: n, condition: p },
        xs,
        false,
    ) && n == name && says(holds.formal(), *p) && terms_say(args, xs)) by {
        let deep = lemma_called(c, "list_filter"@, args, x);
        lemma_with_options("list_filter"@, args, c, deep, x->Call_0);
    }
}

/// Such a list is worth the value of the term for each of its elements.
pub proof fn lemma_mapped_worth(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    make: Term,
    at: Scope,
    v: Value,
    f: spec_fn(Value) -> Value,
)
    requires
        is_mapped(r, of, name, make),
        worth(w, of, at, v),
        forall|i: int|
            !(v is Missing) && 0 <= i < listed(v).len() ==> worth(
                w,
                make,
                at.element(0, name, #[trigger] listed(v)[i]),
                f(listed(v)[i]),
            ),
    ensures
        worth(w, r, at, over_each(v, f)),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        over_each(v, f),
    ) by {
        let (g, xs) = (x->Call_0, x->Call_1);
        let make_is = g->make;
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            g,
            seq![v],
            false,
            inner_of(w, g, here),
        ) == Ok::<Value, Stop>(over_each(v, f)) by {
            let inner = inner_of(w, g, here);
            assert forall|i: int|
                !(v is Missing) && 0 <= i < listed(v).len() implies #[trigger] inner(
                i,
                listed(v)[i],
            ) == Ok::<Value, Stop>(f(listed(v)[i])) by {
                let there = at.element(0, name, listed(v)[i]);
                assert(worth(w, make, there, f(listed(v)[i])));
                assert(gives(w, *make_is, there, f(listed(v)[i])));
                reveal(gives);
                assert(alike(here.element(i as nat, name, listed(v)[i]), there));
            }
            lemma_over_each(w.env, name, make_is, v, inner, f);
        }
        lemma_call_gives(w, g, xs, at, seq![v], over_each(v, f));
    }
}

/// What a list with a value made of each of its elements comes to.
pub open spec fn mapped_over(may: Comes, f: spec_fn(Value) -> Value) -> Comes {
    |out: Fate<Value>|
        exists|g: Fate<Value>| #[trigger]
            may(g) && match g {
                Ok(v) => out == Ok::<Value, Stop>(over_each(v, f)),
                Err(stop) => out == Err::<Value, Stop>(stop),
            }
}

/// What a term comes to where it is the first part of another, as the list of a `list_map` is.
pub open spec fn worth_first(w: World, of: Term, at: Scope, may: Comes) -> bool {
    forall|x: means::Term, here: Scope|
        #![trigger says_term(of.formal(), x), here.part(0)]
        says_term(of.formal(), x) && alike(here, at) ==> may(term(w, x, here.part(0)))
}

/// What a term comes to anywhere it comes to there.
pub proof fn lemma_worth_first(w: World, of: Term, at: Scope, may: Comes)
    requires
        worth_any(w, of, at, may),
    ensures
        worth_first(w, of, at, may),
{
    reveal(comes);
    assert forall|x: means::Term, here: Scope|
        #![trigger says_term(of.formal(), x), here.part(0)]
        says_term(of.formal(), x) && alike(here, at) implies may(term(w, x, here.part(0))) by {
        assert(comes(w, x, at, may));
        assert(alike(here.part(0), at));
    }
}

/// The same where the list may come to several: each has the value of the term for each of its
/// elements.
pub proof fn lemma_mapped_worth_any(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    make: Term,
    at: Scope,
    may: Comes,
    f: spec_fn(Value) -> Value,
)
    requires
        is_mapped(r, of, name, make),
        worth_first(w, of, at, may),
        forall|v: Value, i: int|
            may(Ok::<Value, Stop>(v)) && 0 <= i < listed(v).len() ==> worth(
                w,
                make,
                at.element(0, name, #[trigger] listed(v)[i]),
                f(listed(v)[i]),
            ),
    ensures
        worth_any(w, r, at, mapped_over(may, f)),
{
    let more = mapped_over(may, f);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies comes(
        w,
        x,
        at,
        more,
    ) by {
        let (g, xs) = (x->Call_0, x->Call_1);
        let make_is = g->make;
        let written = each(seq![of])->List_0;
        assert(written[0] == of.formal());
        assert(says_term(written[0], xs[0]));
        reveal(comes);
        assert forall|here: Scope| #[trigger] alike(here, at) implies more(term(w, x, here)) by {
            lemma_call(w, g, xs, false, here);
            let first = nth_term(w, xs, here);
            assert(xs.len() == 1);
            lemma_each(1, first);
            assert(alike(here.part(0), at));
            let fate = first(0);
            assert(fate == term(w, xs[0], here.part(0)));
            assert(may(fate));
            reveal_with_fuel(each_fate, 2);
            if let Err(stop) = fate {
                assert(each_fate(1, first) == Err::<Seq<Value>, Stop>(stop));
                assert(term(w, x, here) == Err::<Value, Stop>(stop));
            }
            if let Ok(v) = fate {
                assert(each_fate(1, first)->Ok_0 =~= seq![v]);
                let own = here.part(1);
                let inner = inner_of(w, g, own);
                assert forall|i: int| 0 <= i < listed(v).len() implies #[trigger] inner(
                    i,
                    listed(v)[i],
                ) == Ok::<Value, Stop>(f(listed(v)[i])) by {
                    let there = at.element(0, name, listed(v)[i]);
                    assert(worth(w, make, there, f(listed(v)[i])));
                    assert(gives(w, *make_is, there, f(listed(v)[i])));
                    reveal(gives);
                    assert(alike(own.element(i as nat, name, listed(v)[i]), there));
                }
                lemma_over_each(w.env, name, make_is, v, inner, f);
                assert(term(w, x, here) == Ok::<Value, Stop>(over_each(v, f)));
            }
        }
    }
}

/// Such a list has the elements that it holds for.
pub proof fn lemma_kept_worth(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    holds: Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        is_filtered(r, of, name, holds),
        worth(w, of, at, v),
        forall|i: int|
            !(v is Missing) && 0 <= i < listed(v).len() ==> true_when(
                w,
                holds,
                at.element(0, name, #[trigger] listed(v)[i]),
                hold(listed(v)[i]),
            ),
    ensures
        worth(w, r, at, kept_of(v, hold)),
{
    let kept = kept_of(v, hold);
    let items = listed(v);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        kept,
    ) by {
        let (g, xs) = (x->Call_0, x->Call_1);
        let p = g->condition;
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            g,
            seq![v],
            false,
            inner_of(w, g, here),
        ) == Ok::<Value, Stop>(kept) by {
            let inner = inner_of(w, g, here);
            assert forall|i: int| !(v is Missing) && 0 <= i < items.len() implies #[trigger] inner(
                i,
                items[i],
            ) == Ok::<Value, Stop>(Value::Bool(hold(items[i]))) by {
                let there = at.element(0, name, items[i]);
                assert(true_when(w, holds, there, hold(items[i])));
                assert(tells(w, *p, there, hold(items[i])));
                reveal(tells);
                assert(alike(here.element(i as nat, name, items[i]), there));
            }
            lemma_filtered(w.env, name, p, v, inner, hold);
        }
        lemma_call_gives(w, g, xs, at, seq![v], kept);
    }
}

/// Such a list is as long as the elements are many that it holds for.
pub proof fn lemma_filtered_worth(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    holds: Predicate,
    at: Scope,
    items: Seq<Value>,
    hold: spec_fn(Value) -> bool,
)
    requires
        is_filtered(r, of, name, holds),
        worth(w, of, at, Value::List(items)),
        forall|i: int|
            0 <= i < items.len() ==> true_when(
                w,
                holds,
                at.element(0, name, #[trigger] items[i]),
                hold(items[i]),
            ),
    ensures
        exists|kept: Seq<Value>|
            kept.len() == holding(items, hold) && #[trigger] worth(w, r, at, Value::List(kept)),
{
    lemma_kept_worth(w, r, of, name, holds, at, Value::List(items), hold);
    lemma_chosen(items, Seq::new(items.len(), |i: int| Value::Bool(hold(items[i]))), hold);
    assert(worth(w, r, at, Value::List(items.filter(hold))));
}

/// Such a list has the elements that it holds for, and none where the list is missing.
pub proof fn lemma_which_filtered(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    holds: Predicate,
    at: Scope,
    items: Seq<Value>,
    hold: spec_fn(Value) -> bool,
)
    requires
        is_filtered(r, of, name, holds),
        worth(w, of, at, Value::List(items)),
        forall|i: int|
            0 <= i < items.len() ==> true_when(
                w,
                holds,
                at.element(0, name, #[trigger] items[i]),
                hold(items[i]),
            ),
    ensures
        worth(w, r, at, Value::List(items.filter(hold))),
{
    lemma_kept_worth(w, r, of, name, holds, at, Value::List(items), hold);
    lemma_chosen(items, Seq::new(items.len(), |i: int| Value::Bool(hold(items[i]))), hold);
}

/// A missing list has none.
pub proof fn lemma_nothing_filtered(
    w: World,
    r: Term,
    of: Term,
    name: Text,
    holds: Predicate,
    at: Scope,
)
    requires
        is_filtered(r, of, name, holds),
        worth(w, of, at, Value::Missing),
    ensures
        worth(w, r, at, Value::Missing),
{
    lemma_kept_worth(w, r, of, name, holds, at, Value::Missing, |v: Value| true);
}

} // verus!

/// A list with a term made of each of its elements, which that term reads under
/// a name.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        is_mapped(r, of, name@, make),
)]
pub fn mapped(of: Term, name: &str, make: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("list_map", args);
    proof_decl! { let ghost a = first; }
    let second = first.with("as", name);
    proof_decl! { let ghost b = second; }
    let r = second.with("do", make);
    proof! {
        assert(given =~= seq![of]);
        lemma_mapped_made(a, b, r, of, name@, make);
    }
    r
}

/// The elements of a list that a predicate holds for, which reads each under a name.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        is_filtered(r, of, name@, holds),
)]
pub fn filtered(of: Term, name: &str, holds: Predicate) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("list_filter", args);
    proof_decl! { let ghost a = first; }
    let second = first.with("as", name);
    proof_decl! { let ghost b = second; }
    let r = second.with("where", holds);
    proof! {
        assert(given =~= seq![of]);
        lemma_filtered_made(a, b, r, of, name@, holds);
    }
    r
}

/// A value in a list, and the empty list where it is `missing`: a key that no row lacks.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, Value::List(present(seq![v]))),
)]
pub fn in_a_list(of: Term) -> Term {
    proof! { names!(); }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("list", args);
    proof! {
        assert(given =~= seq![of]);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, Value::List(present(seq![v]))) by {
            let vs = seq![v];
            let made = Value::List(present(vs));
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::List, vs, false, inner) == Ok::<Value, Stop>(made) by {
                lemma_list(w.env, vs, inner);
            }
            lemma_call_worth(w, r, means::Function::List, given, at, vs, made);
        }
    }
    r
}

/// How many of some values, those that are `missing` left out, a predicate
/// holds for, which reads each under a name.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        counts(r, values@, name@, holds),
)]
pub fn count_of(values: Vec<Term>, name: &str, holds: Predicate) -> Term {
    proof_decl! { let ghost given = values@; }
    proof! { names!(); }
    let list = plain_call("list", values);
    let kept = filtered(list, name, holds);
    let r = size(kept);
    proof! {
        assert forall|w: World, at: Scope, vs: Seq<Value>, hold: spec_fn(Value) -> bool| #[trigger] counted(w, given, name@, holds, at, vs, hold) implies worth(w, r, at, int_value(holding(present(vs), hold))) by {
            let items = present(vs);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::List, vs, false, inner) == Ok::<Value, Stop>(Value::List(items)) by {
                lemma_list(w.env, vs, inner);
            }
            lemma_call_worth(w, list, means::Function::List, given, at, vs, Value::List(items));
            lemma_filtered_worth(w, kept, list, name@, holds, at, items, hold);
            let of = choose|of: Seq<Value>| of.len() == holding(items, hold) && #[trigger] worth(w, kept, at, Value::List(of));
            assert(how_many(Value::List(of)) == int_value(holding(items, hold)));
        }
    }
    r
}

verus! {

/// Whether a predicate holds, for each of some values that is one, when `hold`
/// says so.
pub open spec fn counted(
    w: World,
    of: Seq<Term>,
    name: Text,
    holds: Predicate,
    at: Scope,
    values: Seq<Value>,
    hold: spec_fn(Value) -> bool,
) -> bool {
    &&& all_worth(w, of, at, values)
    &&& forall|i: int|
        0 <= i < present(values).len() ==> true_when(
            w,
            holds,
            at.element(0, name, #[trigger] present(values)[i]),
            hold(present(values)[i]),
        )
}

/// Whether a term is the number of some values that a predicate holds for.
pub open spec fn counts(r: Term, of: Seq<Term>, name: Text, holds: Predicate) -> bool {
    forall|w: World, at: Scope, values: Seq<Value>, hold: spec_fn(Value) -> bool| #[trigger]
        counted(w, of, name, holds, at, values, hold) ==> worth(
            w,
            r,
            at,
            int_value(holding(present(values), hold)),
        )
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::words::Truth;
    use opentide_mir::{Json, Kind};

    /// A draft in one line: its keys and what each has.
    fn line(of: &Json) -> String {
        match &of.kind {
            Kind::Object(all) => {
                let one = |(k, v): &(String, Json)| format!("{k}: {}", line(v));
                format!("{{{}}}", all.iter().map(one).collect::<Vec<_>>().join(", "))
            }
            Kind::List(all) => {
                format!("[{}]", all.iter().map(line).collect::<Vec<_>>().join(", "))
            }
            Kind::Str(text) => text.clone(),
            Kind::Int(n) => n.to_string(),
            Kind::Bool(is) => is.to_string(),
            _ => "?".to_owned(),
        }
    }

    fn a() -> Term {
        Term::field("a", None)
    }

    #[test]
    fn a_call_says_its_options() {
        let made = |of: &Term| line(of.draft());
        let of_a = "args: [{field: a}]";
        assert_eq!(
            made(&in_ascii_case(a(), true)),
            format!("{{call: upper, {of_a}, case: ascii}}")
        );
        assert_eq!(
            made(&in_ascii_case(a(), false)),
            format!("{{call: lower, {of_a}, case: ascii}}")
        );
        assert_eq!(
            made(&bytes(a())),
            format!("{{call: length, {of_a}, unit: byte}}")
        );
        assert_eq!(made(&size(a())), format!("{{call: size, {of_a}}}"));
        assert_eq!(
            made(&after_the_last_slash(a())),
            "{call: get, args: [{call: split, args: [{field: a}, {const: /}]}, {const: -1}]}"
        );
        assert_eq!(
            made(&join(a(), Term::text(","))),
            "{call: join, args: [{field: a}, {const: ,}]}"
        );
        assert_eq!(
            made(&concat(vec![a(), a()])),
            "{call: concat, args: [{field: a}, {field: a}]}"
        );
        assert_eq!(
            made(&mapped(a(), "it", Term::element("it"))),
            format!("{{call: list_map, {of_a}, as: it, do: {{element: it}}}}")
        );
    }

    #[test]
    fn a_count_filters_a_list_of_the_values() {
        let holds = Predicate::test(Term::element("v"), Op::Lt, vec![a()], Truth::False);
        let list = "{call: list, args: [{field: a}, {const: b}]}";
        assert_eq!(
            line(count_of(vec![a(), Term::text("b")], "v", holds).draft()),
            format!(
                "{{call: size, args: [{{call: list_filter, args: [{list}], as: v, where: \
                 {{test: {{element: v}}, op: lt, values: [{{field: a}}], missing: false}}}}]}}"
            )
        );
    }
}
