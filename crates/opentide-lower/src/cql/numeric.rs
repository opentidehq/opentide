//! The terms that CQL's functions of numbers lower to, made from arguments that
//! are read already.
//!
//! What is proved: each is worth what [`meaning`](super::super::meaning) says the
//! function gives for what its arguments' terms are worth, in every world and
//! row. What is trusted is said at [`math_template`].
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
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
use opentide_semantics::number::{RealFunction, modulo, power, real_call, round};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Half, Kind, OnFail, Whole};
use vstd::prelude::*;

use opentide_core::ByteSpan;

use crate::fill::{Given, Template, fill};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, each, lemma_absent, lemma_there, lemma_under, put_in, says_function,
    says_term, terms_say,
};
use crate::placed::term;
use crate::profile::Lowers;
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, second, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{ceil_of, double, floor_of, math_of, mod_of, round_of};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, open_name};

#[expect(dead_code, reason = "the reading of expressions is what calls these")]
#[path = "numeric/arithmetic.rs"]
pub(in crate::cql) mod arithmetic;
#[path = "numeric/formulas.rs"]
pub(in crate::cql) mod formulas;
#[path = "numeric/parsed.rs"]
pub(in crate::cql) mod parsed;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions, and of the keys a call has.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => { letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "call" "args" "lists" "field" "const" "missing" "to" "on_fail" "unit" "fraction" "result" "base" "half" "digits" "real" "arg"] };
}

verus! {

/// Whether a draft has this value, as [`worth`] says of a term.
spec fn read_as(w: World, j: formal::Json, at: Scope, v: Value) -> bool {
    forall|x: means::Term| #[trigger] says_term(j, x) ==> gives(w, x, at, v)
}

/// Whether a value is read as one value of its own.
spec fn single(v: Value) -> bool {
    !(one(v) is Missing) && !(one(v) is List)
}

/// Whether a function gives `out` for these, whatever it is inside.
spec fn gives_out(e: Env, f: means::Function, values: Seq<Value>, out: Value) -> bool {
    forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(out)
}

/// Whether a draft is read as this call on what these are read as.
spec fn is_read(j: formal::Json, f: means::Function, args: Seq<formal::Json>) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(j, x) ==> (x matches means::Term::Call(g, xs, false) && g == f && terms_say(
            formal::Json::List(args),
            xs,
        ))
}

/// A function of one value, which gives `missing` for none and for several.
proof fn lemma_one_value(e: Env, f: means::Function, v: Value, out: Value)
    requires
        !reads_lists(f),
        !(f is Concat),
        !single(v) ==> out is Missing,
        single(v) ==> forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
            args == seq![one(v)] ==> #[trigger] function(e, f, args, inner) == Ok::<Value, Stop>(
                out,
            ),
    ensures
        gives_out(e, f, seq![v], out),
{
    let given = seq![v];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, given, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        let args = given.map_values(|v: Value| one(v));
        assert(args =~= seq![one(v)]);
        if one(v) is Missing {
            assert(args[0] is Missing);
            assert(some_missing(args));
        } else if one(v) is List {
            assert(args[0] is List);
            assert(some_list(args, 0));
            assert(!some_missing(args));
        } else {
            assert(!some_missing(args));
            assert(!some_list(args, 0));
        }
    }
}

/// The same of two.
proof fn lemma_two_values(e: Env, f: means::Function, u: Value, v: Value, out: Value)
    requires
        !reads_lists(f),
        !(f is Concat),
        !(single(u) && single(v)) ==> out is Missing,
        single(u) && single(v) ==> forall|
            args: Seq<Value>,
            inner: spec_fn(int, Value) -> Fate<Value>,
        |
            args == seq![one(u), one(v)] ==> #[trigger] function(e, f, args, inner) == Ok::<
                Value,
                Stop,
            >(out),
    ensures
        gives_out(e, f, seq![u, v], out),
{
    let given = seq![u, v];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, given, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        let args = given.map_values(|v: Value| one(v));
        assert(args =~= seq![one(u), one(v)]);
        if one(u) is Missing || one(v) is Missing {
            assert(args[0] is Missing || args[1] is Missing);
            assert(some_missing(args));
        } else if one(u) is List || one(v) is List {
            assert(args[0] is List || args[1] is List);
            assert(some_list(args, 0));
            assert(!some_missing(args));
        } else {
            assert(!some_missing(args));
            assert(!some_list(args, 0));
        }
    }
}

/// What such a call is worth, from what its arguments are.
proof fn lemma_read_call(
    w: World,
    j: formal::Json,
    f: means::Function,
    args: Seq<formal::Json>,
    at: Scope,
    values: Seq<Value>,
    out: Value,
)
    requires
        is_read(j, f, args),
        args.len() == values.len(),
        forall|i: int| 0 <= i < args.len() ==> read_as(w, #[trigger] args[i], at, values[i]),
        gives_out(w.env, f, values, out),
    ensures
        read_as(w, j, at, out),
{
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies gives(w, x, at, out) by {
        let xs = x->Call_1;
        assert forall|i: int| 0 <= i < xs.len() implies gives(
            w,
            #[trigger] xs[i],
            at,
            values[i],
        ) by {
            assert(read_as(w, args[i], at, values[i]));
            assert(says_term(args[i], xs[i]));
        }
        crate::called::lemma_call_gives(w, x->Call_0, xs, at, values, out);
    }
}

// ---- The calls of this file, as they are read
/// A cast to a double.
spec fn casts_real() -> means::Function {
    means::Function::Cast {
        to: Kind::Real,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// Whether a draft writes a cast to a double of this.
spec fn writes_double(j: formal::Json, a: formal::Json) -> bool {
    &&& crate::called::calls(j, "cast"@, formal::Json::List(seq![a]))
    &&& get(j, "to"@) == Some(formal::Json::Str("real"@))
    &&& get(j, "on_fail"@) is None
    &&& get(j, "unit"@) is None
    &&& get(j, "fraction"@) is None
}

proof fn lemma_double_read(j: formal::Json, a: formal::Json)
    requires
        writes_double(j, a),
    ensures
        is_read(j, casts_real(), seq![a]),
{
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies (x matches means::Term::Call(
        g,
        xs,
        false,
    ) && g == casts_real() && terms_say(formal::Json::List(seq![a]), xs)) by {
        names!();
        let deep = crate::called::lemma_called(j, "cast"@, formal::Json::List(seq![a]), x);
        reveal(form::function_form);
        reveal(form::cast_form);
        Kind::Real.lemma_reads();
        assert(Kind::Real.formal() == formal::Json::Str("real"@));
    }
}

/// A value cast to a double is that double.
proof fn lemma_double(w: World, j: formal::Json, a: formal::Json, at: Scope, v: Value)
    requires
        writes_double(j, a),
        read_as(w, a, at, v),
    ensures
        read_as(w, j, at, double(v)),
{
    lemma_double_read(j, a);
    assert(taken(w.env, means::Choice::<OnFail>::Set(OnFail::Missing)) == OnFail::Missing);
    lemma_one_one(v);
    assert(!single(v) ==> double(v) is Missing);
    assert forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        single(v) && args == seq![one(v)] implies #[trigger] function(
        w.env,
        casts_real(),
        args,
        inner,
    ) == Ok::<Value, Stop>(double(v)) by {
        reveal(function);
    }
    lemma_one_value(w.env, casts_real(), v, double(v));
    assert(seq![a].len() == 1);
    lemma_read_call(w, j, casts_real(), seq![a], at, seq![v], double(v));
}

/// What one value is stays so.
proof fn lemma_one_one(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    match v {
        Value::List(items) => if items.len() == 1 {
            lemma_one_one(items[0]);
        },
        _ => {},
    }
}

// ---- math:*
/// The core function of a `math:` row that is one expression, and its base.
spec fn row_function(name: Seq<char>) -> Option<(Seq<char>, Option<int>)> {
    if name == "math:abs"@ {
        Some(("abs"@, None))
    } else if name == "math:arccos"@ {
        Some(("acos"@, None))
    } else if name == "math:arcsin"@ {
        Some(("asin"@, None))
    } else if name == "math:arctan"@ {
        Some(("atan"@, None))
    } else if name == "math:ceil"@ {
        Some(("ceil"@, None))
    } else if name == "math:cos"@ {
        Some(("cos"@, None))
    } else if name == "math:exp"@ {
        Some(("exp"@, None))
    } else if name == "math:floor"@ {
        Some(("floor"@, None))
    } else if name == "math:log"@ {
        Some(("log"@, None))
    } else if name == "math:log10"@ {
        Some(("log"@, Some(10int)))
    } else if name == "math:log2"@ {
        Some(("log"@, Some(2int)))
    } else if name == "math:sin"@ {
        Some(("sin"@, None))
    } else if name == "math:sqrt"@ {
        Some(("sqrt"@, None))
    } else if name == "math:tan"@ {
        Some(("tan"@, None))
    } else {
        None
    }
}

/// A call of the function of such a row on a cast of `a`, with its keys in the
/// order the profile writes them.
spec fn row_json(name: Seq<char>, a: formal::Json) -> formal::Json {
    let (core, base) = row_function(name)->0;
    let cast = formal::Json::Object(
        seq![
            ("call"@, formal::Json::Str("cast"@)),
            ("args"@, formal::Json::List(seq![a])),
            ("to"@, formal::Json::Str("real"@)),
        ],
    );
    let args = formal::Json::List(seq![cast]);
    match base {
        None => call_json(core, args),
        Some(base) => formal::Json::Object(
            seq![
                ("call"@, formal::Json::Str(core)),
                ("args"@, args),
                ("base"@, formal::Json::Int(base)),
            ],
        ),
    }
}

/// The template the profile's row of this function holds: `row_json` of its
/// first argument.
spec fn math_row(name: Seq<char>) -> formal::Json {
    row_json(name, formal::Json::Object(seq![("arg"@, formal::Json::Int(0))]))
}

/// The function a row's call is read as.
spec fn read_row(name: Seq<char>) -> means::Function {
    if name == "math:abs"@ {
        means::Function::Abs
    } else if name == "math:arccos"@ {
        means::Function::Acos
    } else if name == "math:arcsin"@ {
        means::Function::Asin
    } else if name == "math:arctan"@ {
        means::Function::Atan
    } else if name == "math:ceil"@ {
        means::Function::Ceil
    } else if name == "math:cos"@ {
        means::Function::Cos
    } else if name == "math:exp"@ {
        means::Function::Exp
    } else if name == "math:floor"@ {
        means::Function::Floor
    } else if name == "math:log"@ {
        means::Function::Log { base: None }
    } else if name == "math:log10"@ {
        means::Function::Log { base: Some(Value::Int(10)) }
    } else if name == "math:log2"@ {
        means::Function::Log { base: Some(Value::Int(2)) }
    } else if name == "math:sin"@ {
        means::Function::Sin
    } else if name == "math:sqrt"@ {
        means::Function::Sqrt
    } else {
        means::Function::Tan
    }
}

/// The names of the `math:` rows are all different.
proof fn lemma_row_names()
    ensures
        forall|a: Seq<char>| #[trigger] row_function(a) is Some ==> a.len() >= 8,
{
    letters!["math:abs" "math:arccos" "math:arcsin" "math:arctan" "math:ceil" "math:cos" "math:exp" "math:floor" "math:log" "math:log10" "math:log2" "math:sin" "math:sqrt" "math:tan"];
}

/// The row filled with an argument is that call.
proof fn lemma_filled(name: Seq<char>, given: Seq<Given>)
    requires
        row_function(name) is Some,
        given.len() == 1,
    ensures
        crate::fill::filling(math_row(name), given) == row_json(name, given[0].term.formal()),
{
    reveal_with_fuel(crate::fill::filling, 6);
    reveal_with_fuel(crate::fill::filling_items, 3);
    letters!["arg" "test" "bare" "args" "call" "to" "base"];
    let a = given[0].term.formal();
    let hole = formal::Json::Object(seq![("arg"@, formal::Json::Int(0))]);
    assert(crate::fill::hole_of(hole) == Some(crate::fill::Hole::Term(0)));
    assert(crate::fill::filling(hole, given) == a);
    let cast = row_json(name, hole)->Object_0[1].1->List_0[0];
    let made = row_json(name, a)->Object_0[1].1->List_0[0];
    let inside = formal::Json::List(seq![hole]);
    assert(crate::fill::filling_items(inside, 0, given) =~= Seq::<formal::Json>::empty());
    assert(crate::fill::filling_items(inside, 1, given) =~= seq![a]);
    assert(crate::fill::filling(inside, given) == formal::Json::List(seq![a]));
    assert(crate::fill::filling(cast, given)->Object_0 =~= made->Object_0);
    let outer = formal::Json::List(seq![cast]);
    assert(crate::fill::filling_items(outer, 0, given) =~= Seq::<formal::Json>::empty());
    assert(crate::fill::filling_items(outer, 1, given) =~= seq![made]);
    assert(crate::fill::filling(outer, given) == formal::Json::List(seq![made]));
    assert(crate::fill::filling(math_row(name), given)->Object_0 =~= row_json(name, a)->Object_0);
}

/// A filled row is read as its function of a cast.
proof fn lemma_row_read(name: Seq<char>, a: formal::Json)
    requires
        row_function(name) is Some,
    ensures
        ({
            let j = row_json(name, a);
            let cast = j->Object_0[1].1->List_0[0];
            &&& writes_double(cast, a)
            &&& is_read(j, read_row(name), seq![cast])
        }),
{
    names!();
    letters!["math:abs" "math:arccos" "math:arcsin" "math:arctan" "math:ceil" "math:cos" "math:exp" "math:floor" "math:log" "math:log10" "math:log2" "math:sin" "math:sqrt" "math:tan"];
    let j = row_json(name, a);
    let cast = j->Object_0[1].1->List_0[0];
    let inner = cast->Object_0;
    lemma_under(inner, "call"@, 0);
    lemma_under(inner, "args"@, 1);
    lemma_under(inner, "to"@, 2);
    lemma_under(inner, "lists"@, -1);
    lemma_under(inner, "field"@, -1);
    lemma_under(inner, "const"@, -1);
    lemma_under(inner, "on_fail"@, -1);
    lemma_under(inner, "unit"@, -1);
    lemma_under(inner, "fraction"@, -1);
    let (core, base) = row_function(name)->0;
    let all = j->Object_0;
    let args = formal::Json::List(seq![cast]);
    lemma_under(all, "call"@, 0);
    lemma_under(all, "args"@, 1);
    lemma_under(all, "lists"@, -1);
    lemma_under(all, "field"@, -1);
    lemma_under(all, "const"@, -1);
    if base is Some {
        lemma_under(all, "base"@, 2);
    } else {
        lemma_under(all, "base"@, -1);
    }
    assert(crate::called::calls(j, core, args));
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies (x matches means::Term::Call(
        g,
        xs,
        false,
    ) && g == read_row(name) && terms_say(args, xs)) by {
        let deep = crate::called::lemma_called(j, core, args, x);
        reveal(form::function_form);
        reveal(form::log_form);
    }
}

/// What such a function of a double gives is what `math:` says of the value.
proof fn lemma_row_value(e: Env, name: Seq<char>, v: Value)
    requires
        row_function(name) is Some,
    ensures
        gives_out(e, read_row(name), seq![double(v)], math_of(name, v)),
{
    letters!["math:abs" "math:arccos" "math:arcsin" "math:arctan" "math:ceil" "math:cos" "math:exp" "math:floor" "math:log" "math:log10" "math:log2" "math:sin" "math:sqrt" "math:tan"];
    let c = double(v);
    assert(c is Real || c is Missing);
    assert(one(c) == c);
    assert forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        single(c) && args == seq![one(c)] implies #[trigger] function(
        e,
        read_row(name),
        args,
        inner,
    ) == Ok::<Value, Stop>(math_of(name, v)) by {
        reveal(function);
    }
    lemma_one_value(e, read_row(name), c, math_of(name, v));
}

} // verus!
/// The template of a `math:` row of CQL's profile that is one expression.
///
/// Trusted: the profile's text holds that expression. `math_rows_are_as_proved`
/// reads every row and compares.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> row_function(name@) is Some && t.formal() == math_row(name@),
)]
fn math_template(name: &str) -> Option<&'static Template> {
    if !MATH_ROWS.contains(&name) {
        return None;
    }
    let row = crate::cql::profile().ok()?.row("function", name)?;
    match &row.lowers {
        Lowers::Term(template) if row.absent.is_none() => Some(template),
        _ => None,
    }
}

/// The `math:` functions whose rows are one expression.
const MATH_ROWS: [&str; 14] = [
    "math:abs",
    "math:arccos",
    "math:arcsin",
    "math:arctan",
    "math:ceil",
    "math:cos",
    "math:exp",
    "math:floor",
    "math:log",
    "math:log10",
    "math:log2",
    "math:sin",
    "math:sqrt",
    "math:tan",
];

/// A `math:` function of one field, by its row.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, *value, here, v) ==> worth(w, t, here, math_of(name@, v)),
)]
pub(in super::super) fn math(name: &str, value: &Term) -> Option<Term> {
    let template = math_template(name)?;
    let given = [Given {
        term: value.again(),
        test: None,
    }];
    proof_decl! { let ghost read = given@; }
    let filled = fill(template, &given)?;
    let r = Term::from_json(filled);
    proof! {
        let a = value.formal();
        lemma_filled(name@, read);
        lemma_row_read(name@, a);
        assert forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, *value, here, v) implies worth(w, r, here, math_of(name@, v)) by {
            let cast = r.formal()->Object_0[1].1->List_0[0];
            assert(read_as(w, a, here, v));
            lemma_double(w, cast, a, here, v);
            lemma_row_value(w.env, name@, v);
            lemma_read_call(w, r.formal(), read_row(name@), seq![cast], here, seq![double(v)], math_of(name@, v));
            assert(read_as(w, r.formal(), here, math_of(name@, v)));
        }
    }
    Some(r)
}

/// A value as a double, at this place.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, value, here, v) ==> worth(w, r, here, double(v)),
)]
fn doubled(s: &Session<'_>, value: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost a = value.formal(); }
    let args = vec![value];
    proof_decl! { let ghost of = args@; }
    let call = Term::call("cast", args);
    proof_decl! { let ghost first = call.formal(); }
    let made = call.with("to", "real");
    proof_decl! { let ghost second = made.formal(); }
    let r = term(s, made, at);
    proof! {
        letters!["call" "args" "lists" "field" "const" "to" "on_fail" "unit" "fraction"];
        assert(each(of)->List_0 =~= seq![a]);
        assert(first == call_json("cast"@, formal::Json::List(seq![a])));
        crate::called::lemma_calls("cast"@, formal::Json::List(seq![a]));
        crate::called::lemma_option(first, "cast"@, formal::Json::List(seq![a]), "to"@, formal::Json::Str("real"@), second);
        assert(writes_double(second, a));
        assert forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, value, here, v) implies worth(w, r, here, double(v)) by {
            assert(read_as(w, a, here, v));
            lemma_double(w, second, a, here, v);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, double(v)) by {
                assert(says_term(second, x));
            }
        }
    }
    r
}

verus! {

/// The function a call of these names without options is read as.
spec fn plain_name(name: Seq<char>) -> Option<means::Function> {
    if name == "floor"@ {
        Some(means::Function::Floor)
    } else if name == "ceil"@ {
        Some(means::Function::Ceil)
    } else if name == "pow"@ {
        Some(means::Function::Pow)
    } else if name == "atan2"@ {
        Some(means::Function::Atan2)
    } else {
        None
    }
}

/// A call without options is read as the function of its name.
proof fn lemma_plain_read(name: Seq<char>, args: Seq<formal::Json>)
    requires
        plain_name(name) is Some,
    ensures
        is_read(call_json(name, formal::Json::List(args)), plain_name(name)->0, args),
{
    let j = call_json(name, formal::Json::List(args));
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies (x matches means::Term::Call(
        g,
        xs,
        false,
    ) && g == plain_name(name)->0 && terms_say(formal::Json::List(args), xs)) by {
        names!();
        crate::called::lemma_calls(name, formal::Json::List(args));
        let deep = crate::called::lemma_called(j, name, formal::Json::List(args), x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
}

} // verus!
/// A call of one value, without options.
#[verus_spec(r =>
    requires
        plain_name(name@) is Some,
    ensures
        is_read(r.formal(), plain_name(name@)->0, seq![value.formal()]),
)]
fn call_of_one(name: &str, value: Term) -> Term {
    proof_decl! { let ghost a = value.formal(); }
    let args = vec![value];
    proof_decl! { let ghost of = args@; }
    let r = Term::call(name, args);
    proof! {
        assert(each(of)->List_0 =~= seq![a]);
        assert(r.formal() == call_json(name@, formal::Json::List(seq![a])));
        lemma_plain_read(name@, seq![a]);
    }
    r
}

/// The same of two.
#[verus_spec(r =>
    requires
        plain_name(name@) is Some,
    ensures
        is_read(r.formal(), plain_name(name@)->0, seq![a.formal(), b.formal()]),
)]
fn call_of_two(name: &str, a: Term, b: Term) -> Term {
    proof_decl! { let ghost (x, y) = (a.formal(), b.formal()); }
    let args = vec![a, b];
    proof_decl! { let ghost of = args@; }
    let r = Term::call(name, args);
    proof! {
        assert(each(of)->List_0 =~= seq![x, y]);
        assert(r.formal() == call_json(name@, formal::Json::List(seq![x, y])));
        lemma_plain_read(name@, seq![x, y]);
    }
    r
}

/// A value as a double, rounded down or up, at this place.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, value, here, v)
                ==> worth(w, r, here, if up { ceil_of(double(v)) } else { floor_of(double(v)) }),
)]
fn whole_of(s: &Session<'_>, value: Term, up: bool, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = value; }
    let cast = doubled(s, value, at);
    proof_decl! { let ghost inner = cast; }
    let name = if up { "ceil" } else { "floor" };
    proof! { letters!["floor" "ceil" "pow" "atan2"]; }
    let r = call_of_one(name, cast);
    proof! {
        assert forall|w: World, here: Scope, v: Value|
            #[trigger] worth(w, given, here, v)
                implies worth(w, r, here, if up { ceil_of(double(v)) } else { floor_of(double(v)) }) by {
            assert(worth(w, inner, here, double(v)));
            let c = double(v);
            let out = if up { ceil_of(c) } else { floor_of(c) };
            lemma_whole_value(w.env, c, up);
            assert(read_as(w, inner.formal(), here, c));
            lemma_read_call(w, r.formal(), plain_name(name@)->0, seq![inner.formal()], here, seq![c], out);
        }
    }
    r
}

verus! {

/// What `floor` and `ceil` give of a double.
proof fn lemma_whole_value(e: Env, c: Value, up: bool)
    requires
        c is Real || c is Missing,
    ensures
        gives_out(
            e,
            if up {
                means::Function::Ceil
            } else {
                means::Function::Floor
            },
            seq![c],
            if up {
                ceil_of(c)
            } else {
                floor_of(c)
            },
        ),
{
    let f = if up {
        means::Function::Ceil
    } else {
        means::Function::Floor
    };
    let out = if up {
        ceil_of(c)
    } else {
        floor_of(c)
    };
    assert(one(c) == c);
    assert forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        single(c) && args == seq![one(c)] implies #[trigger] function(e, f, args, inner) == Ok::<
        Value,
        Stop,
    >(out) by {
        reveal(function);
    }
    lemma_one_value(e, f, c, out);
}

} // verus!
/// `math:mod`: both are rounded down first, and the result too.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, value, here, v), worth(w, divisor, here, u)]
            worth(w, value, here, v) && worth(w, divisor, here, u)
                ==> worth(w, r, here, mod_of(v, u)),
)]
pub(in super::super) fn floor_mod(
    s: &Session<'_>,
    value: Term,
    divisor: Term,
    at: ByteSpan,
) -> Term {
    proof_decl! { let ghost (given, by) = (value, divisor); }
    let down = whole_of(s, value, false, at);
    let by_down = whole_of(s, divisor, false, at);
    proof_decl! { let ghost (e, f) = (down, by_down); }
    let a = term(s, down, at);
    let b = term(s, by_down, at);
    proof_decl! { let ghost (x, y) = (a.formal(), b.formal()); }
    proof_decl! { let ghost (c, d) = (a, b); }
    let args = vec![a, b];
    proof_decl! { let ghost of = args@; }
    let call = Term::call("modulo", args);
    proof_decl! { let ghost first = call.formal(); }
    let r = call.with("result", "floor");
    proof! {
        assert(each(of)->List_0 =~= seq![x, y]);
        assert(first == call_json("modulo"@, formal::Json::List(seq![x, y])));
        lemma_floored_read(first, r.formal(), x, y);
        assert forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, given, here, v), worth(w, by, here, u)]
            worth(w, given, here, v) && worth(w, by, here, u) implies worth(w, r, here, mod_of(v, u)) by {
            let (m, n) = (floor_of(double(v)), floor_of(double(u)));
            assert(worth(w, e, here, m));
            assert(worth(w, f, here, n));
            assert(worth(w, c, here, m));
            assert(worth(w, d, here, n));
            assert(read_as(w, x, here, m));
            assert(read_as(w, y, here, n));
            lemma_floored(w, r.formal(), x, y, here, m, n);
        }
    }
    r
}

verus! {

/// The floored `modulo` of two, as it is read.
proof fn lemma_floored_read(first: formal::Json, r: formal::Json, x: formal::Json, y: formal::Json)
    requires
        first == call_json("modulo"@, formal::Json::List(seq![x, y])),
        put_in(first, "result"@, formal::Json::Str("floor"@), r),
    ensures
        is_read(
            r,
            means::Function::Modulo { result: means::Choice::Set(Whole::Floor) },
            seq![x, y],
        ),
{
    let args = formal::Json::List(seq![x, y]);
    let f = means::Function::Modulo { result: means::Choice::Set(Whole::Floor) };
    assert forall|t: means::Term| #[trigger] says_term(r, t) implies (t matches means::Term::Call(
        g,
        xs,
        false,
    ) && g == f && terms_say(args, xs)) by {
        names!();
        crate::called::lemma_calls("modulo"@, args);
        crate::called::lemma_option(
            first,
            "modulo"@,
            args,
            "result"@,
            formal::Json::Str("floor"@),
            r,
        );
        let deep = crate::called::lemma_called(r, "modulo"@, args, t);
        reveal(form::function_form);
        reveal(form::modulo_form);
        lemma_floor_word();
    }
}

/// And what it gives.
proof fn lemma_floored(
    w: World,
    j: formal::Json,
    x: formal::Json,
    y: formal::Json,
    at: Scope,
    m: Value,
    n: Value,
)
    requires
        is_read(
            j,
            means::Function::Modulo { result: means::Choice::Set(Whole::Floor) },
            seq![x, y],
        ),
        read_as(w, x, at, m),
        read_as(w, y, at, n),
        m is Int || m is Missing,
        n is Int || n is Missing,
    ensures
        read_as(w, j, at, modulo(m, n, Whole::Floor)),
{
    let f = means::Function::Modulo { result: means::Choice::Set(Whole::Floor) };
    lemma_mod_value(w.env, m, n);
    lemma_read_call(w, j, f, seq![x, y], at, seq![m, n], modulo(m, n, Whole::Floor));
}

} // verus!
verus! {

/// What the floored `modulo` gives.
proof fn lemma_mod_value(e: Env, m: Value, n: Value)
    requires
        m is Int || m is Missing,
        n is Int || n is Missing,
    ensures
        gives_out(
            e,
            means::Function::Modulo { result: means::Choice::Set(Whole::Floor) },
            seq![m, n],
            modulo(m, n, Whole::Floor),
        ),
{
    hide(modulo);
    assert(!(single(m) && single(n)) ==> modulo(m, n, Whole::Floor) is Missing) by {
        reveal(modulo);
    }
    let f = means::Function::Modulo { result: means::Choice::Set(Whole::Floor) };
    assert(one(m) == m && one(n) == n);
    assert(taken(e, means::Choice::<Whole>::Set(Whole::Floor)) == Whole::Floor);
    assert forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        single(m) && single(n) && args == seq![one(m), one(n)] implies #[trigger] function(
        e,
        f,
        args,
        inner,
    ) == Ok::<Value, Stop>(modulo(m, n, Whole::Floor)) by {
        reveal(function);
    }
    lemma_two_values(e, f, m, n, modulo(m, n, Whole::Floor));
}

/// `pow` or `atan2` of two values as doubles.
pub open spec fn powered(v: Value, u: Value, angle: bool) -> Value {
    if angle {
        real_call(RealFunction::Atan2, double(v), double(u))
    } else {
        power(double(v), double(u))
    }
}

/// A call of the one or the other on two doubles is that.
proof fn lemma_two_doubles(
    w: World,
    j: formal::Json,
    x: formal::Json,
    y: formal::Json,
    angle: bool,
    at: Scope,
    v: Value,
    u: Value,
)
    requires
        is_read(
            j,
            if angle {
                means::Function::Atan2
            } else {
                means::Function::Pow
            },
            seq![x, y],
        ),
        read_as(w, x, at, double(v)),
        read_as(w, y, at, double(u)),
    ensures
        read_as(w, j, at, powered(v, u, angle)),
{
    let f = if angle {
        means::Function::Atan2
    } else {
        means::Function::Pow
    };
    lemma_powered(w.env, double(v), double(u), angle);
    lemma_read_call(w, j, f, seq![x, y], at, seq![double(v), double(u)], powered(v, u, angle));
}

/// What `pow` and `atan2` give of two doubles.
proof fn lemma_powered(e: Env, c: Value, d: Value, angle: bool)
    requires
        c is Real || c is Missing,
        d is Real || d is Missing,
    ensures
        gives_out(
            e,
            if angle {
                means::Function::Atan2
            } else {
                means::Function::Pow
            },
            seq![c, d],
            if angle {
                real_call(RealFunction::Atan2, c, d)
            } else {
                power(c, d)
            },
        ),
{
    let f = if angle {
        means::Function::Atan2
    } else {
        means::Function::Pow
    };
    let out = if angle {
        real_call(RealFunction::Atan2, c, d)
    } else {
        power(c, d)
    };
    assert(one(c) == c && one(d) == d);
    assert forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        single(c) && single(d) && args == seq![one(c), one(d)] implies #[trigger] function(
        e,
        f,
        args,
        inner,
    ) == Ok::<Value, Stop>(out) by {
        reveal(function);
    }
    lemma_two_values(e, f, c, d, out);
}

} // verus!
/// `math:pow`, and `math:arctan2` of `y` and `x`: of two doubles.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, first, here, v), worth(w, second, here, u)]
            worth(w, first, here, v) && worth(w, second, here, u)
                ==> worth(w, r, here, powered(v, u, angle)),
)]
pub(in super::super) fn of_doubles(
    s: &Session<'_>,
    first: Term,
    second: Term,
    angle: bool,
    at: ByteSpan,
) -> Term {
    proof_decl! { let ghost (given, other) = (first, second); }
    let a = doubled(s, first, at);
    let b = doubled(s, second, at);
    proof_decl! { let ghost (c, d) = (a, b); }
    proof! { letters!["floor" "ceil" "pow" "atan2"]; }
    let name = if angle { "atan2" } else { "pow" };
    let r = call_of_two(name, a, b);
    proof! {
        assert forall|w: World, here: Scope, v: Value, u: Value|
            #![trigger worth(w, given, here, v), worth(w, other, here, u)]
            worth(w, given, here, v) && worth(w, other, here, u) implies worth(w, r, here, powered(v, u, angle)) by {
            assert(worth(w, c, here, double(v)));
            assert(worth(w, d, here, double(u)));
            lemma_two_doubles(w, r.formal(), c.formal(), d.formal(), angle, here, v, u);
        }
    }
    r
}

/// `round()`: `how` is `round`, `floor` or `ceil`, and `half` is what is open
/// about a number exactly half way.
#[verus_spec(r =>
    ensures
        forall|q: Asked, v: Value| #[trigger] round_of(q, how@, v) is Some <==> r is Some,
        r matches Some(t) ==> forall|q: Asked, w: World, here: Scope, v: Value|
            #![trigger round_of(q, how@, v), worth(w, value, here, v)]
            q.env == w.env && half.name() == open_name("round_half"@) && worth(w, value, here, v)
                ==> worth(w, t, here, round_of(q, how@, v)->0),
)]
pub(in super::super) fn rounded(
    s: &Session<'_>,
    value: Term,
    how: &str,
    half: &Unknown,
    at: ByteSpan,
) -> Option<Term> {
    proof! { letters!["round" "floor" "ceil"]; }
    if how == "floor" || how == "ceil" {
        let up = how == "ceil";
        return Some(whole_of(s, value, up, at));
    }
    if how != "round" {
        return None;
    }
    proof_decl! { let ghost given = value; }
    let cast = doubled(s, value, at);
    proof_decl! { let ghost (inner, a) = (cast, cast.formal()); }
    let args = vec![cast];
    proof_decl! { let ghost of = args@; }
    let call = Term::call("round", args);
    proof_decl! { let ghost first = call.formal(); }
    let either = Choice::open(half, "up", "away");
    proof_decl! { let ghost option = either.formal(); }
    let r = call.with("half", either);
    proof! {
        letters!["round" "floor" "ceil" "up" "away"];
        assert(each(of)->List_0 =~= seq![a]);
        assert(first == call_json("round"@, formal::Json::List(seq![a])));
        assert(option == crate::made::open_json(
            *half,
            formal::Json::List(seq![formal::Json::Str("up"@), formal::Json::Str("away"@)]),
        ));
        lemma_round_read(first, r.formal(), a, *half);
        assert forall|q: Asked, w: World, here: Scope, v: Value|
            #![trigger round_of(q, how@, v), worth(w, given, here, v)]
            q.env == w.env && half.name() == open_name("round_half"@) && worth(w, given, here, v)
                implies worth(w, r, here, round_of(q, how@, v)->0) by {
            let c = double(v);
            assert(worth(w, inner, here, c));
            assert(read_as(w, a, here, c));
            lemma_rounded(w, r.formal(), a, *half, here, c);
        }
    }
    Some(r)
}

verus! {

/// Whether a draft is read as `round` of this to no digits, a half going the way
/// the open value says.
spec fn rounds(j: formal::Json, a: formal::Json, why: Unknown) -> bool {
    forall|t: means::Term| #[trigger]
        says_term(j, t) ==> (t matches means::Term::Call(f, xs, false) && f is Round
            && f->Round_digits == 0 && xs.len() == 1 && says_term(a, xs[0]) && (forall|e: Env|
         #[trigger]
            taken(e, f->Round_half) == if second(e, why.name()) {
                Half::Away
            } else {
                Half::Up
            }))
}

proof fn lemma_round_read(first: formal::Json, r: formal::Json, a: formal::Json, why: Unknown)
    requires
        first == call_json("round"@, formal::Json::List(seq![a])),
        put_in(
            first,
            "half"@,
            crate::made::open_json(
                why,
                formal::Json::List(seq![formal::Json::Str("up"@), formal::Json::Str("away"@)]),
            ),
            r,
        ),
    ensures
        rounds(r, a, why),
{
    let args = formal::Json::List(seq![a]);
    let option = crate::made::open_json(
        why,
        formal::Json::List(seq![formal::Json::Str("up"@), formal::Json::Str("away"@)]),
    );
    assert forall|t: means::Term| #[trigger] says_term(r, t) implies (t matches means::Term::Call(
        f,
        xs,
        false,
    ) && f is Round && f->Round_digits == 0 && xs.len() == 1 && says_term(a, xs[0]) && (forall|
        e: Env,
    | #[trigger]
        taken(e, f->Round_half) == if second(e, why.name()) {
            Half::Away
        } else {
            Half::Up
        })) by {
        names!();
        crate::called::lemma_calls("round"@, args);
        crate::called::lemma_option(first, "round"@, args, "half"@, option, r);
        let deep = crate::called::lemma_called(r, "round"@, args, t);
        reveal(form::function_form);
        reveal(form::round_form);
        lemma_open_half(why, t->Call_0->Round_half);
        assert(t->Call_1.len() == 1);
        assert(says_term(seq![a][0], t->Call_1[0]));
    }
}

proof fn lemma_rounded(
    w: World,
    j: formal::Json,
    a: formal::Json,
    why: Unknown,
    at: Scope,
    c: Value,
)
    requires
        rounds(j, a, why),
        read_as(w, a, at, c),
        c is Real || c is Missing,
    ensures
        read_as(
            w,
            j,
            at,
            round(
                c,
                if second(w.env, why.name()) {
                    Half::Away
                } else {
                    Half::Up
                },
                0,
            ),
        ),
{
    let out = round(
        c,
        if second(w.env, why.name()) {
            Half::Away
        } else {
            Half::Up
        },
        0,
    );
    assert forall|t: means::Term| #[trigger] says_term(j, t) implies gives(w, t, at, out) by {
        let f = t->Call_0;
        let xs = t->Call_1;
        assert(f == means::Function::Round { half: f->Round_half, digits: 0 });
        assert(taken(w.env, f->Round_half) == if second(w.env, why.name()) {
            Half::Away
        } else {
            Half::Up
        });
        lemma_round_value(w.env, f->Round_half, c);
        assert(gives(w, xs[0], at, c));
        crate::called::lemma_call_gives(w, f, xs, at, seq![c], out);
    }
}

} // verus!
verus! {

/// The word of a floored division is read as that.
proof fn lemma_floor_word()
    ensures
        form::option::<Whole>(formal::Json::Str("floor"@)) == Some(
            means::Choice::Set(Whole::Floor),
        ),
{
    letters!["floor" "truncate"];
    assert("floor"@.len() != "truncate"@.len());
    lemma_word(Whole::Floor, formal::Json::Str("floor"@));
}

/// An option that is one of up and away from zero is read as that.
proof fn lemma_open_half(why: Unknown, c: means::Choice<Half>)
    requires
        form::option::<Half>(
            crate::made::open_json(
                why,
                formal::Json::List(seq![formal::Json::Str("up"@), formal::Json::Str("away"@)]),
            ),
        ) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if second(e, why.name()) {
                Half::Away
            } else {
                Half::Up
            },
{
    letters!["open" "id" "reason" "up" "away" "even" "any"];
    let a = formal::Json::Str("up"@);
    let b = formal::Json::Str("away"@);
    let j = crate::made::open_json(why, formal::Json::List(seq![a, b]));
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert("up"@.len() != "away"@.len() && "up"@.len() != "even"@.len());
    assert("away"@[0] != "even"@[0]);
    lemma_word(Half::Up, a);
    lemma_word(Half::Away, b);
    let read = form::all_of(
        formal::Json::List(seq![a, b]),
        |v: formal::Json| form::word_of::<Half>(v),
    );
    assert(read matches Some(s) && s =~= seq![Half::Up, Half::Away]);
}

/// What `round` gives of a double.
proof fn lemma_round_value(e: Env, half: means::Choice<Half>, c: Value)
    requires
        c is Real || c is Missing,
    ensures
        gives_out(
            e,
            means::Function::Round { half, digits: 0 },
            seq![c],
            round(c, taken(e, half), 0),
        ),
{
    let f = means::Function::Round { half, digits: 0 };
    let out = round(c, taken(e, half), 0);
    assert(one(c) == c);
    assert forall|args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        single(c) && args == seq![one(c)] implies #[trigger] function(e, f, args, inner) == Ok::<
        Value,
        Stop,
    >(out) by {
        reveal(function);
    }
    lemma_one_value(e, f, c, out);
}

} // verus!
#[cfg(test)]
mod tests {
    use super::{MATH_ROWS, math_template};
    use opentide_mir::{Json, Kind as Is, read_text};

    fn same(a: &Json, b: &Json) -> bool {
        match (&a.kind, &b.kind) {
            (Is::Int(a), Is::Int(b)) => a == b,
            (Is::Str(a), Is::Str(b)) => a == b,
            (Is::List(a), Is::List(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
            }
            (Is::Object(a), Is::Object(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.0 == b.0 && same(&a.1, &b.1))
            }
            _ => false,
        }
    }

    /// The trust of `math_template`: every row holds what is proved of.
    #[test]
    fn math_rows_are_as_proved() {
        for name in MATH_ROWS {
            let core = match name {
                "math:arccos" => "acos",
                "math:arcsin" => "asin",
                "math:arctan" => "atan",
                "math:log10" | "math:log2" => "log",
                name => name.trim_start_matches("math:"),
            };
            let base = match name {
                "math:log10" => r#", "base": 10"#,
                "math:log2" => r#", "base": 2"#,
                _ => "",
            };
            let cast = r#"{"call": "cast", "args": [{"arg": 0}], "to": "real"}"#;
            let expected = format!(r#"{{"call": "{core}", "args": [{cast}]{base}}}"#);
            let expected = read_text(&expected).expect(name);
            assert!(
                same(math_template(name).expect(name).as_json(), &expected),
                "{name}"
            );
        }
    }
}
