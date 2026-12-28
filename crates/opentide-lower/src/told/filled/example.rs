//! How a language uses the theorem, on ES|QL's row of `concat`,
//! `{"call": "concat", "args": [{"args": 0}]}`.
//!
//! The language shows that each argument's term has its value, and what the
//! row's own expression gives on such values. Nothing is said of how the
//! arguments are written.

use opentide_semantics::env::{Env, Stop};
use opentide_semantics::form::{self, readers};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_call, nth_term};
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::node::lemma_element_read;
use super::{
    filled_with, lemma_row_worth, reference, references, referred, row_scope, row_term, row_value,
    row_world, stays_worth, tidy,
};
use crate::fill::{Given, filling};
use crate::form::{Term, Value as _};
use crate::made::{
    call_json, lemma_call as lemma_call_json, lemma_read_term, one, plainly, says_term,
};
use crate::told::lemma_each;

/// The names of keys and functions, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The row of `concat`, as the profile writes it.
pub open spec fn concat_row() -> formal::Json {
    call_json("concat"@, formal::Json::List(seq![one("args"@, formal::Json::Int(0))]))
}

/// Two texts filled into the row of `concat` give the two after each other,
/// whatever terms they are.
///
/// That the row is tidy is what [`super::is_tidy`] decides of the profile's
/// template.
pub proof fn lemma_concat(
    w: World,
    given: Seq<Given>,
    at: opentide_semantics::env::Scope,
    left: Text,
    right: Text,
    r: Term,
)
    requires
        admits(w.module, w.env),
        tidy(concat_row()),
        given.len() == 2,
        plainly(given[0].term.formal()),
        plainly(given[1].term.formal()),
        stays_worth(w, given[0].term, at, Value::Str(left)),
        stays_worth(w, given[1].term, at, Value::Str(right)),
        r.formal() == filling(concat_row(), given),
    ensures
        stays_worth(w, r, at, Value::Str(left + right)),
{
    let args = seq![Value::Str(left), Value::Str(right)];
    assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] given[i]).term.formal())
        && stays_worth(w, given[i].term, at, args[i]) by {
        assert(i == 0 || i == 1);
    }
    // The theorem: the filled row has the row's value on the two values.
    lemma_row_worth(w, concat_row(), given, at, args, r);
    // What is left is what the row gives on two texts.
    lemma_concat_value(w.env, w.module.tokenizers, w.run.now, left, right);
}

/// What the row's own expression gives for two texts.
#[verifier::spinoff_prover]
proof fn lemma_concat_value(e: Env, own: Map<Text, Text>, now: int, left: Text, right: Text)
    ensures
        row_value(e, own, now, concat_row(), seq![Value::Str(left), Value::Str(right)])
            == Value::Str(left + right),
{
    let args = seq![Value::Str(left), Value::Str(right)];
    let names = formal::Json::List(seq![referred(0), referred(1)]);
    let named = call_json("concat"@, names);
    lemma_concat_named();
    assert(filled_with(concat_row(), references(2)) == named);
    // The row with the names is read, so `row_term` is a reading of it.
    let first = means::Term::Element(reference(0));
    let second = means::Term::Element(reference(1));
    let read = means::Term::Call(
        means::Function::Concat { missing: means::Choice::Set("spread"@) },
        seq![first, second],
        false,
    );
    assert(says_term(named, read)) by {
        lemma_concat_read();
    }
    let x = row_term(concat_row(), args.len());
    assert(says_term(named, x));
    // Whichever it is, it calls `concat` on the two names.
    lemma_call_json("concat"@, names, x);
    let f = x->Call_0;
    let xs = x->Call_1;
    lemma_concat_function(names, f);
    assert(xs.len() == 2);
    lemma_name_read(0, xs[0]);
    lemma_name_read(1, xs[1]);
    assert(xs =~= seq![first, second]);
    let w = row_world(e, own, now);
    lemma_concat_term(w, args, left, right);
}

/// The row with the two names in it.
proof fn lemma_concat_named()
    ensures
        filled_with(concat_row(), references(2)) == call_json(
            "concat"@,
            formal::Json::List(seq![referred(0), referred(1)]),
        ),
{
    letters!["call" "args" "arg" "test" "bare" "concat"];
    reveal_with_fuel(filled_with, 3);
    reveal_with_fuel(super::filled_items, 2);
    let spliced = one("args"@, formal::Json::Int(0));
    let list = formal::Json::List(seq![spliced]);
    assert(crate::fill::hole_of(spliced) == Some(crate::fill::Hole::Rest(0)));
    assert(super::filled_items(list, 1, references(2)) =~= seq![referred(0), referred(1)]);
    assert(filled_with(list, references(2)) == formal::Json::List(seq![referred(0), referred(1)]));
    let name = formal::Json::Str("concat"@);
    assert(filled_with(name, references(2)) == name);
    assert(filled_with(concat_row(), references(2))->Object_0 =~= seq![
        ("call"@, name),
        ("args"@, formal::Json::List(seq![referred(0), referred(1)])),
    ]);
}

/// Readers that go two deep read it.
#[verifier::spinoff_prover]
proof fn lemma_concat_read()
    ensures
        says_term(
            call_json("concat"@, formal::Json::List(seq![referred(0), referred(1)])),
            means::Term::Call(
                means::Function::Concat { missing: means::Choice::Set("spread"@) },
                seq![means::Term::Element(reference(0)), means::Term::Element(reference(1))],
                false,
            ),
        ),
{
    let names = formal::Json::List(seq![referred(0), referred(1)]);
    let j = call_json("concat"@, names);
    let inner = readers(1);
    reveal(form::readers);
    let both = seq![referred(0), referred(1)];
    assert forall|i: int| 0 <= i < 2 implies (inner.term)(#[trigger] both[i]) == Some(
        means::Term::Element(reference(i)),
    ) by {
        assert(referred(i) == one("element"@, formal::Json::Str(reference(i))));
        lemma_element_read(readers(0), reference(i));
    }
    let xs = form::all_of(names, inner.term)->0;
    assert(xs =~= seq![means::Term::Element(reference(0)), means::Term::Element(reference(1))]);
    let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
    lemma_concat_members(names);
    assert(form::function_form(inner, j) == Some(f)) by {
        lemma_concat_dispatch(inner, j);
        lemma_concat_options(inner, names);
    }
    assert(form::term_form(inner, j) == Some(means::Term::Call(f, xs, false))) by {
        lemma_concat_form(inner, j);
    }
    assert((readers(2).term)(j) == Some(means::Term::Call(f, xs, false)));
    reveal(says_term);
}

/// The members of the call.
proof fn lemma_concat_members(names: formal::Json)
    ensures
        ({
            let j = call_json("concat"@, names);
            &&& opentide_semantics::canonical::get(j, "call"@) == Some(formal::Json::Str("concat"@))
            &&& opentide_semantics::canonical::get(j, "args"@) == Some(names)
            &&& opentide_semantics::canonical::get(j, "field"@) is None
            &&& opentide_semantics::canonical::get(j, "const"@) is None
            &&& opentide_semantics::canonical::get(j, "lists"@) is None
            &&& opentide_semantics::canonical::get(j, "missing"@) is None
            &&& opentide_semantics::canonical::get(j, "at"@) is None
            &&& opentide_semantics::canonical::get(j, "via"@) is None
            &&& opentide_semantics::canonical::get(j, "written"@) is None
        }),
{
    letters!["call" "args" "field" "const" "lists" "missing" "at" "via" "written"];
    let of = seq![("call"@, formal::Json::Str("concat"@)), ("args"@, names)];
    crate::made::lemma_there(of, 0);
    crate::made::lemma_there(of, 1);
    crate::made::lemma_absent(of);
}

#[verifier::spinoff_prover]
proof fn lemma_concat_form(r: form::Readers, j: formal::Json)
    requires
        opentide_semantics::canonical::get(j, "field"@) is None,
        opentide_semantics::canonical::get(j, "const"@) is None,
        opentide_semantics::canonical::get(j, "call"@) is Some,
        opentide_semantics::canonical::get(j, "lists"@) is None,
        form::function_form(r, j) is Some,
        opentide_semantics::canonical::get(j, "args"@) matches Some(args) && form::all_of(
            args,
            r.term,
        ) is Some,
    ensures
        form::term_form(r, j) == Some(
            means::Term::Call(
                form::function_form(r, j)->0,
                form::all_of(opentide_semantics::canonical::get(j, "args"@)->0, r.term)->0,
                false,
            ),
        ),
{
    reveal(form::term_form);
}

#[verifier::spinoff_prover]
proof fn lemma_concat_dispatch(r: form::Readers, j: formal::Json)
    requires
        opentide_semantics::canonical::get(j, "call"@) == Some(formal::Json::Str("concat"@)),
    ensures
        form::function_form(r, j) == form::concat_form(r, j),
{
    letters!["lower" "upper" "length" "substring" "concat"];
    reveal(form::function_form);
}

#[verifier::spinoff_prover]
proof fn lemma_concat_options(r: form::Readers, names: formal::Json)
    ensures
        form::concat_form(r, call_json("concat"@, names)) == Some(
            means::Function::Concat { missing: means::Choice::Set("spread"@) },
        ),
{
    lemma_concat_members(names);
    reveal(form::concat_form);
    reveal(form::only);
    reveal(form::exactly);
    let j = call_json("concat"@, names);
    let keys = form::call_keys(seq!["missing"@]) + seq!["at"@, "via"@, "written"@];
    assert(keys[0] == "call"@);
    assert(keys[1] == "args"@);
}

/// Whatever reads the call as a function reads `concat`.
proof fn lemma_concat_function(names: formal::Json, f: means::Function)
    requires
        crate::made::says_function(call_json("concat"@, names), f),
    ensures
        f == (means::Function::Concat { missing: means::Choice::Set("spread"@) }),
{
    let j = call_json("concat"@, names);
    reveal(crate::made::says_function);
    let deep = choose|deep: nat| #[trigger] form::function_form(readers(deep), j) == Some(f);
    lemma_concat_members(names);
    lemma_concat_dispatch(readers(deep), j);
    lemma_concat_options(readers(deep), names);
}

/// A name is read as its element.
proof fn lemma_name_read(i: int, x: means::Term)
    requires
        0 <= i,
        says_term(referred(i), x),
    ensures
        x == means::Term::Element(reference(i)),
{
    let deep = lemma_read_term(referred(i), x);
    assert(referred(i) == one("element"@, formal::Json::Str(reference(i))));
    assert(reference(i).len() > 0);
    lemma_element_read(readers(deep), reference(i));
}

/// `concat` of two names that have texts.
#[verifier::spinoff_prover]
proof fn lemma_concat_term(w: World, args: Seq<Value>, left: Text, right: Text)
    requires
        args == seq![Value::Str(left), Value::Str(right)],
    ensures
        term(
            w,
            means::Term::Call(
                means::Function::Concat { missing: means::Choice::Set("spread"@) },
                seq![means::Term::Element(reference(0)), means::Term::Element(reference(1))],
                false,
            ),
            row_scope(args),
        ) == Ok::<Value, Stop>(Value::Str(left + right)),
{
    let at = row_scope(args);
    let names = seq![reference(0), reference(1)];
    let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
    let xs = seq![means::Term::Element(reference(0)), means::Term::Element(reference(1))];
    super::lemma_row_named(args);
    lemma_call(w, f, xs, false, at);
    let each_of = nth_term(w, xs, at);
    assert forall|i: int| 0 <= i < 2 implies #[trigger] each_of(i) == Ok::<Value, Stop>(
        args[i],
    ) by {
        assert(at.elements.contains_key(reference(i)));
        reveal(term);
    }
    lemma_each(2, each_of);
    assert(opentide_semantics::env::each(xs.len(), each_of)->Ok_0 =~= args);
    lemma_concat_call(
        w,
        args,
        left,
        right,
        opentide_semantics::spelled::inner_of(w, f, at.part(2)),
    );
}

#[verifier::spinoff_prover]
proof fn lemma_concat_call(
    w: World,
    args: Seq<Value>,
    left: Text,
    right: Text,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        args == seq![Value::Str(left), Value::Str(right)],
    ensures
        opentide_semantics::function::call(
            w.env,
            means::Function::Concat { missing: means::Choice::Set("spread"@) },
            args,
            false,
            inner,
        ) == Ok::<Value, Stop>(Value::Str(left + right)),
{
    let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
    reveal(opentide_semantics::function::call);
    reveal(opentide_semantics::function::function);
    reveal(opentide_semantics::value::one);
    reveal_with_fuel(opentide_semantics::function::all_texts, 3);
    reveal_with_fuel(opentide_semantics::text::joined, 3);
    assert(args.map_values(|v: Value| opentide_semantics::value::one(v)) =~= args);
    assert(args.drop_last() =~= seq![Value::Str(left)]);
    assert(seq![Value::Str(left)].drop_last() =~= Seq::<Value>::empty());
    let parts = seq![left, right];
    assert(opentide_semantics::function::all_texts(args)->0 =~= parts);
    assert(!opentide_semantics::function::some_missing(args));
    assert(!opentide_semantics::function::some_list(args, 0));
    assert(parts.drop_last() =~= seq![left]);
    assert(seq![left].drop_last() =~= Seq::<Text>::empty());
    assert(opentide_semantics::text::joined(parts, Seq::empty()) =~= left + right);
}

} // verus!
