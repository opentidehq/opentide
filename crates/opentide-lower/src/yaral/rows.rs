//! A row's `term =` expression with a call's arguments in its holes means what
//! the row means of the arguments ([`meaning::row_value`]).
//!
//! What is proved, for every world and scope: the expression that
//! [`crate::fill::fill`] makes of a row is worth the row's value wherever its
//! terms are worth the arguments. It holds for the rows that [`written`] takes:
//! a hole, a constant, or a call of one of the functions of [`row_call`] on
//! such rows.
//!
//! Not proved: a row with a predicate in it (each `test =` row, `choose`), a
//! value the environment opens (`cast.as_int`, `math.log`, the case functions),
//! a function with other options (`capture`, `hash`, the decoders), and a run's
//! time. No row of the shipped profile is held to [`written`] by a proof, only
//! read by it.
//!
//! Verus: pending #5246
use vstd::prelude::*;

use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Fate, Scope, Stop};
use opentide_semantics::form;
use opentide_semantics::function::{call, function};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{inner_of, lemma_param};
use opentide_semantics::value::{Text, Value};

use super::coded::{lemma_applied, pure};
use super::meaning;
use crate::called::{lemma_call_gives, lemma_called};
use crate::fill::{Given, Hole, filling, filling_items, hole_of};
use crate::form::{Term, Value as _};
use crate::made::{
    Reads as _, lemma_constant, lemma_param as lemma_param_read, lemma_there, lemma_under,
    says_term,
};
use crate::told::{alike, gives, lemma_plain_gives, worth};
use crate::words::{Kind as To, TextUnit};

verus! {

/// The most arguments a row is filled with here.
pub open spec fn most() -> nat {
    32
}

/// The functions without options that a row calls and this proof speaks of.
pub open spec fn plain_row(name: Text) -> Option<means::Function> {
    if name == "list_concat"@ {
        Some(means::Function::ListConcat)
    } else if name == "size"@ {
        Some(means::Function::Size)
    } else if name == "get"@ {
        Some(means::Function::Get)
    } else if name == "list_sort"@ {
        Some(means::Function::ListSort)
    } else if name == "coalesce"@ {
        Some(means::Function::Coalesce { empty: means::Choice::Set(false) })
    } else if name == "abs"@ {
        Some(means::Function::Abs)
    } else if name == "floor"@ {
        Some(means::Function::Floor)
    } else if name == "ceil"@ {
        Some(means::Function::Ceil)
    } else if name == "pow"@ {
        Some(means::Function::Pow)
    } else if name == "reverse"@ {
        Some(means::Function::Reverse)
    } else {
        None
    }
}

/// The type that a row converts to.
pub open spec fn row_type(written: formal::Json) -> Option<To> {
    if written == To::Str.formal() {
        Some(To::Str)
    } else if written == To::Int.formal() {
        Some(To::Int)
    } else if written == To::Real.formal() {
        Some(To::Real)
    } else {
        None
    }
}

/// The function of a call written in a row, and the rows of its arguments.
pub open spec fn row_call(t: formal::Json) -> Option<(means::Function, Seq<formal::Json>)> {
    match t {
        formal::Json::Object(of) => if 2 <= of.len() <= 3 && of[0].0 == "call"@ && of[0].1 is Str
            && of[1].0 == "args"@ && of[1].1 is List {
            let name = of[0].1->Str_0;
            let cs = of[1].1->List_0;
            if of.len() == 2 {
                match plain_row(name) {
                    Some(f) => Some((f, cs)),
                    None => None,
                }
            } else if name == "cast"@ && of[2].0 == "to"@ && row_type(of[2].1) is Some {
                Some((meaning::converted(row_type(of[2].1)->0, None), cs))
            } else if name == "length"@ && of[2].0 == "unit"@ && of[2].1 == TextUnit::Char.formal() {
                Some((means::Function::Length { unit: means::Choice::Set(TextUnit::Char) }, cs))
            } else {
                None
            }
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a row's expression is a constant: a text or a whole number.
pub open spec fn row_constant(t: formal::Json) -> bool {
    t matches formal::Json::Object(of) && of.len() == 1 && of[0].0 == "const"@ && (of[0].1 is Str
        || of[0].1 is Int)
}

/// Whether a row's expression is one that this proof speaks of, of a call with
/// `n` arguments.
pub open spec fn written(t: formal::Json, n: nat) -> bool
    decreases t,
{
    match meaning::hole(t) {
        Some(i) => 0 <= i < n,
        None => row_constant(t) || match t {
            formal::Json::Object(of) => row_call(t) is Some && forall|i: int|
                0 <= i < of[1].1->List_0.len() ==> written(#[trigger] of[1].1->List_0[i], n),
            _ => false,
        },
    }
}

/// What such an expression is worth of some arguments.
pub open spec fn row_worth(e: Env, t: formal::Json, args: Seq<Value>) -> Value
    decreases t, 1nat,
{
    match meaning::hole(t) {
        Some(i) => args[i],
        None => if row_constant(t) {
            formal::value_of(t->Object_0[0].1)
        } else {
            match row_call(t) {
                Some((f, _)) => meaning::applied(e, f, arg_worths(e, t, args)),
                None => Value::Missing,
            }
        },
    }
}

/// What the arguments of such a call are worth.
pub open spec fn arg_worths(e: Env, t: formal::Json, args: Seq<Value>) -> Seq<Value>
    decreases t, 0nat,
{
    match t {
        formal::Json::Object(of) => if 2 <= of.len() && of[1].1 is List {
            Seq::new(
                of[1].1->List_0.len(),
                |i: int|
                    if 0 <= i < of[1].1->List_0.len() {
                        row_worth(e, of[1].1->List_0[i], args)
                    } else {
                        Value::Missing
                    },
            )
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// Such an expression with these in its holes.
pub open spec fn put(t: formal::Json, holes: Seq<formal::Json>) -> formal::Json
    decreases t, 1nat,
{
    match meaning::hole(t) {
        Some(i) => holes[i],
        None => match t {
            formal::Json::Object(of) => if row_call(t) is Some {
                formal::Json::Object(
                    of.update(1, (of[1].0, formal::Json::List(put_args(t, holes)))),
                )
            } else {
                t
            },
            _ => t,
        },
    }
}

/// The arguments of such a call with these in their holes.
pub open spec fn put_args(t: formal::Json, holes: Seq<formal::Json>) -> Seq<formal::Json>
    decreases t, 0nat,
{
    match t {
        formal::Json::Object(of) => if 2 <= of.len() && of[1].1 is List {
            Seq::new(
                of[1].1->List_0.len(),
                |i: int|
                    if 0 <= i < of[1].1->List_0.len() {
                        put(of[1].1->List_0[i], holes)
                    } else {
                        formal::Json::Null
                    },
            )
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The terms of the arguments, as they are written.
pub open spec fn holes_of(given: Seq<Given>) -> Seq<formal::Json> {
    given.map_values(|g: Given| g.term.formal())
}

/// The names of the arguments, as a row that is read for itself reads them.
pub open spec fn names_of(n: nat) -> Seq<formal::Json> {
    Seq::new(
        n,
        |i: int|
            formal::Json::Object(seq![("param"@, formal::Json::Str(meaning::name_of(i as nat)))]),
    )
}

/// The names that the keys of a row are told apart by.
proof fn lemma_keys()
    ensures
        "arg"@ != "const"@,
        "test"@ != "const"@,
        "bare"@ != "const"@,
        "args"@ != "const"@,
        "call"@ != "case"@,
        "args"@ != "case"@,
        "to"@ != "case"@,
        "unit"@ != "case"@,
        "const"@ != "case"@,
        "arg"@ != "call"@,
        "call"@.len() == 4,
        "args"@.len() == 4,
{
    reveal_strlit("arg");
    reveal_strlit("test");
    reveal_strlit("bare");
    reveal_strlit("args");
    reveal_strlit("const");
    reveal_strlit("call");
    reveal_strlit("case");
    reveal_strlit("to");
    reveal_strlit("unit");
    assert("arg"@.len() != "const"@.len());
    assert("test"@.len() != "const"@.len());
    assert("bare"@.len() != "const"@.len());
    assert("args"@.len() != "const"@.len());
    assert("call"@[2] != "case"@[2]);
    assert("args"@[0] != "case"@[0]);
    assert("to"@.len() != "case"@.len());
    assert("unit"@[0] != "case"@[0]);
    assert("const"@.len() != "case"@.len());
    assert("arg"@.len() != "call"@.len());
}

/// What [`written`] takes is no hole of [`crate::fill`] but one for an argument,
/// which is the meaning's hole.
proof fn lemma_holes(t: formal::Json, n: nat)
    requires
        written(t, n),
        n <= most(),
    ensures
        match meaning::hole(t) {
            Some(i) => hole_of(t) == Some(Hole::Term(i as usize)),
            None => hole_of(t) is None,
        },
{
    lemma_keys();
}

/// The option of a call of a row is written as a word.
proof fn lemma_option_text(t: formal::Json)
    requires
        row_call(t) is Some,
        t->Object_0.len() == 3,
    ensures
        t->Object_0[2].1 is Str,
{
    assert(To::Str.formal() is Str);
    assert(To::Int.formal() is Str);
    assert(To::Real.formal() is Str);
    assert(TextUnit::Char.formal() is Str);
}

/// [`filling`] such a row puts each term where its hole is.
proof fn lemma_filling(t: formal::Json, given: Seq<Given>)
    requires
        written(t, given.len()),
        given.len() <= most(),
    ensures
        filling(t, given) == put(t, holes_of(given)),
    decreases t,
{
    lemma_keys();
    lemma_holes(t, given.len());
    let holes = holes_of(given);
    if meaning::hole(t) is None {
        let of = t->Object_0;
        if row_constant(t) {
            assert(filling(of[0].1, given) == of[0].1);
            assert(filling(t, given)->Object_0 =~= of);
        } else {
            let cs = of[1].1->List_0;
            assert forall|i: int| 0 <= i < cs.len() implies filling(#[trigger] cs[i], given) == put(
                cs[i],
                holes,
            ) && !(hole_of(cs[i]) matches Some(Hole::Rest(_))) by {
                lemma_filling(cs[i], given);
                lemma_holes(cs[i], given.len());
            }
            lemma_items(of[1].1, cs.len(), given);
            let put_cs = put_args(t, holes);
            assert(put_cs.len() == cs.len());
            assert forall|i: int| 0 <= i < cs.len() implies put_cs[i] == put(#[trigger] cs[i], holes) by {}
            assert(filling_items(of[1].1, cs.len(), given) =~= put_cs);
            assert(filling(of[1].1, given) == formal::Json::List(put_cs));
            assert(filling(of[0].1, given) == of[0].1);
            if of.len() == 3 {
                lemma_option_text(t);
                assert(filling(of[2].1, given) == of[2].1);
            }
            assert forall|i: int| 0 <= i < of.len() implies #[trigger] filling(t, given)->Object_0[i]
                == put(t, holes)->Object_0[i] by {
                assert(filling(t, given)->Object_0[i] == (of[i].0, filling(of[i].1, given)));
                if i == 0 {
                    assert(put(t, holes)->Object_0[0] == of[0]);
                } else if i == 1 {
                    assert(put(t, holes)->Object_0[1] == (of[1].0, formal::Json::List(put_cs)));
                } else {
                    assert(put(t, holes)->Object_0[2] == of[2]);
                }
            }
            assert(filling(t, given)->Object_0 =~= put(t, holes)->Object_0);
        }
    }
}

/// The items of a list that has no hole for the arguments from one on.
proof fn lemma_items(t: formal::Json, k: nat, given: Seq<Given>)
    requires
        t is List,
        k <= t->List_0.len(),
        forall|i: int|
            0 <= i < t->List_0.len() ==> !(hole_of(#[trigger] t->List_0[i]) matches Some(
                Hole::Rest(_),
            )),
    ensures
        filling_items(t, k, given) =~= Seq::new(k, |i: int| filling(t->List_0[i], given)),
    decreases k,
{
    if k > 0 {
        lemma_items(t, (k - 1) as nat, given);
        assert(!(hole_of(t->List_0[k - 1]) matches Some(Hole::Rest(_))));
    }
}

/// [`meaning::holed`] puts each argument's name where its hole is.
proof fn lemma_holed(t: formal::Json, n: nat)
    requires
        written(t, n),
        n <= most(),
    ensures
        meaning::holed(t, "exact"@) == put(t, names_of(n)),
    decreases t,
{
    lemma_keys();
    let names = names_of(n);
    if meaning::hole(t) is None {
        let of = t->Object_0;
        if row_constant(t) {
            assert(meaning::holed(of[0].1, "exact"@) == of[0].1);
            assert(meaning::holed(t, "exact"@)->Object_0 =~= of);
        } else {
            let cs = of[1].1->List_0;
            assert forall|i: int| 0 <= i < cs.len() implies meaning::holed(
                #[trigger] cs[i],
                "exact"@,
            ) == put(cs[i], names) by {
                lemma_holed(cs[i], n);
            }
            let put_cs = put_args(t, names);
            assert(put_cs.len() == cs.len());
            assert forall|i: int| 0 <= i < cs.len() implies put_cs[i] == put(#[trigger] cs[i], names) by {}
            assert(meaning::holed(of[1].1, "exact"@)->List_0 =~= put_cs);
            assert(meaning::holed(of[0].1, "exact"@) == of[0].1);
            if of.len() == 3 {
                lemma_option_text(t);
                assert(meaning::holed(of[2].1, "exact"@) == of[2].1);
            }
            assert(meaning::hole(t) is None);
            assert forall|i: int| 0 <= i < of.len() implies #[trigger] meaning::holed(t, "exact"@)->Object_0[i]
                == put(t, names)->Object_0[i] by {
                if i == 0 {
                    assert(put(t, names)->Object_0[0] == of[0]);
                    assert(meaning::holed(t, "exact"@)->Object_0[0] == (of[0].0, meaning::holed(of[0].1, "exact"@)));
                } else if i == 1 {
                    assert(put(t, names)->Object_0[1] == (of[1].0, formal::Json::List(put_cs)));
                    assert(meaning::holed(t, "exact"@)->Object_0[1] == (of[1].0, meaning::holed(of[1].1, "exact"@)));
                } else {
                    assert(put(t, names)->Object_0[2] == of[2]);
                    assert(meaning::holed(t, "exact"@)->Object_0[2] == (of[2].0, meaning::holed(of[2].1, "exact"@)));
                }
            }
            assert(meaning::holed(t, "exact"@)->Object_0 =~= put(t, names)->Object_0);
        }
    }
}

/// Whether a written value is worth this wherever it stands.
pub open spec fn fills(w: World, j: formal::Json, at: Scope, v: Value) -> bool {
    forall|x: means::Term| #[trigger] says_term(j, x) ==> gives(w, x, at, v)
}

/// The form of a call without options is that of the function it names.
#[verifier::spinoff_prover]
proof fn lemma_plain_form(r: form::Readers, j: formal::Json, name: Text, f: means::Function, g: means::Function)
    requires
        plain_row(name) == Some(f),
        get(j, "call"@) == Some(formal::Json::Str(name)),
        get(j, "empty"@) is None,
        form::function_form(r, j) == Some(g),
    ensures
        g == f,
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    reveal_strlit("abs");
    reveal_strlit("floor");
    reveal_strlit("ceil");
    reveal_strlit("sqrt");
    reveal_strlit("log");
    reveal_strlit("pow");
    reveal_strlit("round");
    reveal_strlit("least");
    reveal_strlit("greatest");
    reveal_strlit("coalesce");
    reveal_strlit("bin");
    reveal_strlit("date_diff");
    reveal_strlit("date_part");
    reveal_strlit("format_time");
    reveal_strlit("parse_time");
    reveal_strlit("format_number");
    reveal_strlit("parse_json");
    reveal_strlit("to_json");
    reveal_strlit("get");
    reveal_strlit("list");
    reveal_strlit("size");
    reveal_strlit("list_distinct");
    reveal_strlit("list_sort");
    reveal_strlit("list_sum");
    reveal_strlit("list_concat");
    reveal_strlit("list_zip");
    reveal_strlit("reverse");
    reveal(form::function_form);
    reveal(form::coalesce_form);
}

/// The functions of a row that [`pure`] does not take: they too have no part
/// of their own, and stop nothing.
pub open spec fn pure_row(f: means::Function) -> bool {
    ||| f is Abs || f is Floor || f is Ceil || f is Pow || f is Reverse || f is ListConcat
    ||| f is Length
}

/// A call of such a function has the value [`meaning::applied`] says.
#[verifier::spinoff_prover]
proof fn lemma_applied_row(
    e: Env,
    f: means::Function,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        pure_row(f),
    ensures
        call(e, f, values, false, inner) == Ok::<Value, Stop>(meaning::applied(e, f, values)),
{
    reveal(call);
    reveal(function);
}

/// What is read as a call of a function of a row is that call.
#[verifier::spinoff_prover]
proof fn lemma_row_call(
    t: formal::Json,
    holes: Seq<formal::Json>,
    x: means::Term,
)
    requires
        meaning::hole(t) is None,
        row_call(t) is Some,
        says_term(put(t, holes), x),
    ensures
        x matches means::Term::Call(g, xs, false) && g == (row_call(t)->0).0 && xs.len() == t->Object_0[1].1->List_0.len()
            && forall|i: int|
            0 <= i < xs.len() ==> says_term(
                put(#[trigger] t->Object_0[1].1->List_0[i], holes),
                xs[i],
            ),
{
    lemma_keys();
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("empty");
    reveal_strlit("cast");
    reveal_strlit("length");
    reveal_strlit("on_fail");
    reveal_strlit("fraction");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let of = t->Object_0;
    let cs = of[1].1->List_0;
    let j = put(t, holes);
    let made = j->Object_0;
    let list = made[1].1;
    let name = of[0].1->Str_0;
    assert(made.len() == of.len());
    assert(made[0] == of[0]);
    assert(made[1].0 == of[1].0);
    if of.len() == 3 {
        assert(made[2] == of[2]);
    }
    lemma_under(made, "call"@, 0);
    lemma_under(made, "args"@, 1);
    lemma_option_keys(t, made);
    assert(crate::called::calls(j, name, list));
    let deep = lemma_called(j, name, list, x);
    assert(x->Call_1.len() == cs.len());
    let g = x->Call_0;
    if of.len() == 2 {
        lemma_plain_form(form::readers(deep), j, name, (row_call(t)->0).0, g);
    } else {
        lemma_typed_form(form::readers(deep), t, j, g);
    }
    assert forall|i: int| 0 <= i < x->Call_1.len() implies says_term(
        put(#[trigger] cs[i], holes),
        x->Call_1[i],
    ) by {
        assert(list->List_0[i] == put(cs[i], holes));
    }
}

/// The keys that a call of a row does not have.
proof fn lemma_option_keys(t: formal::Json, made: Seq<(Text, formal::Json)>)
    requires
        row_call(t) is Some,
        made.len() == t->Object_0.len(),
        made[0].0 == "call"@,
        made[1].0 == "args"@,
        made.len() == 3 ==> made[2].0 == "to"@ || made[2].0 == "unit"@,
    ensures
        member(made, "lists"@) is None,
        member(made, "field"@) is None,
        member(made, "const"@) is None,
        member(made, "empty"@) is None,
{
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("to");
    reveal_strlit("unit");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("empty");
    assert("lists"@[0] != "call"@[0] && "lists"@[0] != "args"@[0] && "lists"@.len() != "to"@.len()
        && "lists"@.len() != "unit"@.len());
    assert("field"@.len() != "call"@.len() && "field"@.len() != "args"@.len() && "field"@.len()
        != "to"@.len() && "field"@.len() != "unit"@.len());
    assert("const"@.len() != "call"@.len() && "const"@.len() != "args"@.len() && "const"@.len()
        != "to"@.len() && "const"@.len() != "unit"@.len());
    assert("empty"@.len() != "call"@.len() && "empty"@.len() != "args"@.len() && "empty"@.len()
        != "to"@.len() && "empty"@.len() != "unit"@.len());
    lemma_under(made, "lists"@, -1);
    lemma_under(made, "field"@, -1);
    lemma_under(made, "const"@, -1);
    lemma_under(made, "empty"@, -1);
}

/// The form of a `cast` or a `length` of a row is that function.
#[verifier::spinoff_prover]
proof fn lemma_typed_form(r: form::Readers, t: formal::Json, j: formal::Json, g: means::Function)
    requires
        row_call(t) is Some,
        t->Object_0.len() == 3,
        j is Object,
        j->Object_0.len() == 3,
        j->Object_0[0] == t->Object_0[0],
        j->Object_0[1].0 == "args"@,
        j->Object_0[2] == t->Object_0[2],
        form::function_form(r, j) == Some(g),
    ensures
        g == (row_call(t)->0).0,
{
    let of = t->Object_0;
    let made = j->Object_0;
    let name = of[0].1->Str_0;
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("to");
    reveal_strlit("unit");
    reveal_strlit("on_fail");
    reveal_strlit("fraction");
    lemma_under(made, "call"@, 0);
    reveal(form::function_form);
    reveal(form::cast_form);
    reveal(form::length_form);
    reveal(form::a_duration);
    if name == "cast"@ && of[2].0 == "to"@ {
        let to = row_type(of[2].1)->0;
        to.lemma_reads();
        assert("on_fail"@.len() != "call"@.len() && "on_fail"@.len() != "args"@.len()
            && "on_fail"@.len() != "to"@.len());
        assert("unit"@.len() != "to"@.len() && "unit"@[0] != "call"@[0] && "unit"@[0]
            != "args"@[0]);
        assert("fraction"@.len() != "call"@.len() && "fraction"@.len() != "args"@.len()
            && "fraction"@.len() != "to"@.len());
        lemma_under(made, "to"@, 2);
        lemma_under(made, "on_fail"@, -1);
        lemma_under(made, "unit"@, -1);
        lemma_under(made, "fraction"@, -1);
        assert(row_type(of[2].1) == Some(to));
        assert(to.formal() == of[2].1);
    } else {
        TextUnit::Char.lemma_reads();
        lemma_under(made, "unit"@, 2);
    }
}

/// A row's expression with terms worth the arguments in its holes is worth what
/// [`row_worth`] says.
pub proof fn lemma_written(
    w: World,
    t: formal::Json,
    holes: Seq<formal::Json>,
    at: Scope,
    args: Seq<Value>,
)
    requires
        written(t, args.len()),
        holes.len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> fills(w, #[trigger] holes[i], at, args[i]),
    ensures
        fills(w, put(t, holes), at, row_worth(w.env, t, args)),
    decreases t,
{
    let v = row_worth(w.env, t, args);
    assert forall|x: means::Term| #[trigger] says_term(put(t, holes), x) implies gives(w, x, at, v) by {
        if meaning::hole(t) is Some {
            assert(fills(w, holes[meaning::hole(t)->0], at, args[meaning::hole(t)->0]));
        } else if row_constant(t) {
            let c = t->Object_0[0].1;
            assert(put(t, holes) == t);
            assert(t->Object_0 =~= seq![("const"@, c)]);
            lemma_constant(c, x);
            lemma_plain_gives(w, x, at, v);
        } else {
            let of = t->Object_0;
            let cs = of[1].1->List_0;
            let f = (row_call(t)->0).0;
            lemma_row_call(t, holes, x);
            let xs = x->Call_1;
            let values = arg_worths(w.env, t, args);
            assert(values.len() == cs.len());
            assert forall|i: int| 0 <= i < cs.len() implies values[i] == row_worth(
                w.env,
                #[trigger] cs[i],
                args,
            ) by {}
            assert forall|i: int| 0 <= i < xs.len() implies gives(w, #[trigger] xs[i], at, values[i]) by {
                lemma_written(w, cs[i], holes, at, args);
                assert(says_term(put(cs[i], holes), xs[i]));
            }
            assert(pure(f) || pure_row(f));
            assert(v == meaning::applied(w.env, f, values));
            assert forall|here: Scope| #[trigger] alike(here, at) implies call(
                w.env,
                f,
                values,
                false,
                inner_of(w, f, here),
            ) == Ok::<Value, Stop>(v) by {
                if pure(f) {
                    lemma_applied(w.env, f, f, values, inner_of(w, f, here));
                } else {
                    lemma_applied_row(w.env, f, values, inner_of(w, f, here));
                }
            }
            lemma_call_gives(w, f, xs, at, values, v);
        }
    }
}

/// The name of an argument is worth it where the row is read for itself.
proof fn lemma_named(args: Seq<Value>, n: nat, i: int)
    requires
        0 <= i < n <= args.len(),
    ensures
        meaning::under_names(args, n).contains_key(meaning::name_of(i as nat)),
        meaning::under_names(args, n)[meaning::name_of(i as nat)] == args[i],
    decreases n,
{
    if i < n - 1 {
        lemma_named(args, (n - 1) as nat, i);
        assert(meaning::name_of(i as nat).len() != meaning::name_of((n - 1) as nat).len());
    }
}

/// A row's expression filled with terms that are worth the arguments is worth
/// what the row means of them. The row must be one the definition reads, which
/// a test of the profile holds.
pub proof fn lemma_row_value(
    q: meaning::Asked,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    args: Seq<Value>,
    r: Term,
)
    requires
        written(t, args.len()),
        given.len() == args.len() <= most(),
        forall|i: int|
            0 <= i < args.len() ==> worth(q.world, (#[trigger] given[i]).term, at, args[i]),
        exists|y: means::Term| says_term(meaning::holed(t, "exact"@), y),
        r.formal() == filling(t, given),
    ensures
        worth(q.world, r, at, meaning::row_value(q, t, args)),
{
    let w = q.world;
    let n = args.len();
    let v = row_worth(w.env, t, args);
    let names = names_of(n);
    let own = meaning::given_to(args);
    lemma_holed(t, n);
    lemma_filling(t, given);
    let y = choose|y: means::Term| says_term(meaning::holed(t, "exact"@), y);
    assert forall|i: int| 0 <= i < n implies fills(w, #[trigger] names[i], own, args[i]) by {
        assert forall|x: means::Term| #[trigger] says_term(names[i], x) implies gives(
            w,
            x,
            own,
            args[i],
        ) by {
            let name = meaning::name_of(i as nat);
            lemma_param_read(name, x);
            lemma_named(args, n, i);
            reveal(gives);
            assert forall|here: Scope| #[trigger] alike(here, own) implies (term(w, x, here) matches Ok(u)
                && u == args[i]) by {
                lemma_param(w, name, here);
            }
        }
    }
    lemma_written(w, t, names, own, args);
    assert(gives(w, y, own, v));
    assert(meaning::row_value(q, t, args) == v) by {
        reveal(gives);
        assert(alike(own, own));
    }
    let holes = holes_of(given);
    assert forall|i: int| 0 <= i < n implies fills(w, #[trigger] holes[i], at, args[i]) by {
        assert(worth(w, given[i].term, at, args[i]));
    }
    lemma_written(w, t, holes, at, args);
}

} // verus!
