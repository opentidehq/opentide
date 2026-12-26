//! A large argument written once: what [`crate::fill::once`] writes is the get
//! of the first of the row's expression mapped over the list of the argument.

use opentide_semantics::env::{Scope, Stop, each};
use opentide_semantics::form::{self, Readers, all_of, readers};
use opentide_semantics::formed::admits;
use opentide_semantics::function::{call, function, get, present};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{inner_of, lemma_call, lemma_const, nth_term};
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

use super::alike::{lemma_once_named, lemma_part_named};
use super::node::{lemma_element_read, lemma_readers};
use super::shape::lemma_filling;
use super::{
    Spot, elsewhere, formals, lemma_walked, once_value, row_scope, row_world, stays_worth, tidy,
    walk,
};
use crate::fill::{Absent, Given, filling, is_element, once, once_mapped};
use crate::form::{Term, Value as _};
use crate::made::{call_json, lemma_one, lemma_there, lemma_under, one, plainly, says_term};
use crate::told::{lemma_each, worth};

/// The names of keys and functions, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What an object that calls a function is read as, where it has no key that
/// makes it another term.
#[verifier::spinoff_prover]
proof fn lemma_read_call(r: Readers, j: formal::Json)
    requires
        opentide_semantics::canonical::get(j, "field"@) is None,
        opentide_semantics::canonical::get(j, "const"@) is None,
        opentide_semantics::canonical::get(j, "call"@) is Some,
        opentide_semantics::canonical::get(j, "lists"@) is None,
        form::term_form(r, j) is Some,
    ensures
        form::function_form(r, j) is Some,
        opentide_semantics::canonical::get(j, "args"@) matches Some(args) && all_of(args, r.term)
            is Some && form::term_form(r, j) == Some(
            means::Term::Call(form::function_form(r, j)->0, all_of(args, r.term)->0, false),
        ),
{
    reveal(form::term_form);
}

/// The members of a call by name.
proof fn lemma_members(name: Seq<char>, args: formal::Json)
    ensures
        ({
            let j = call_json(name, args);
            &&& opentide_semantics::canonical::get(j, "call"@) == Some(formal::Json::Str(name))
            &&& opentide_semantics::canonical::get(j, "args"@) == Some(args)
            &&& opentide_semantics::canonical::get(j, "field"@) is None
            &&& opentide_semantics::canonical::get(j, "const"@) is None
            &&& opentide_semantics::canonical::get(j, "lists"@) is None
            &&& opentide_semantics::canonical::get(j, "empty"@) is None
        }),
{
    letters!["call" "args" "field" "const" "lists" "empty"];
    let of = seq![("call"@, formal::Json::Str(name)), ("args"@, args)];
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_under(of, "field"@, -1);
    lemma_under(of, "const"@, -1);
    lemma_under(of, "lists"@, -1);
    lemma_under(of, "empty"@, -1);
}

/// A constant without a type is read as the value its JSON is.
#[verifier::spinoff_prover]
proof fn lemma_read_constant(deep: nat, of: formal::Json, x: means::Term)
    requires
        (readers(deep).term)(one("const"@, of)) == Some(x),
    ensures
        x == means::Term::Const(formal::value_of(of)),
{
    let j = one("const"@, of);
    reveal(says_term);
    assert(says_term(j, x));
    assert(j == formal::Json::Object(seq![("const"@, of)]));
    crate::made::lemma_constant(of, x);
}

/// The list of the argument has its value, or none.
#[verifier::spinoff_prover]
proof fn lemma_list_value(
    w: World,
    argument: Term,
    at: Scope,
    v: Value,
    deep: nat,
    x: means::Term,
    there: Scope,
)
    requires
        stays_worth(w, argument, at, v),
        elsewhere(there, at),
        (readers(deep).term)(call_json("list"@, formal::Json::List(seq![argument.formal()])))
            == Some(x),
    ensures
        term(w, x, there) == Ok::<Value, Stop>(Value::List(present(seq![v]))),
{
    let args = formal::Json::List(seq![argument.formal()]);
    let j = call_json("list"@, args);
    letters!["list" "get" "coalesce"];
    lemma_members("list"@, args);
    lemma_readers(deep, j);
    let r = readers((deep - 1) as nat);
    lemma_read_call(r, j);
    lemma_once_named(r, j);
    let xs = all_of(args, r.term)->0;
    assert(seq![argument.formal()][0] == argument.formal());
    let inner = xs[0];
    assert((r.term)(argument.formal()) == Some(inner));
    reveal(says_term);
    assert(says_term(argument.formal(), inner));
    let here = there.part(0);
    assert(elsewhere(here, at));
    assert(worth(w, argument, here, v));
    reveal(crate::told::gives);
    assert(crate::told::alike(here, here));
    assert(term(w, inner, here) == Ok::<Value, Stop>(v));
    let f = means::Function::List;
    assert(x == means::Term::Call(f, xs, false));
    lemma_call(w, f, xs, false, there);
    let right = nth_term(w, xs, there);
    lemma_each(1, right);
    assert(right(0) == Ok::<Value, Stop>(v));
    assert(each(xs.len(), right)->Ok_0 =~= seq![v]);
    reveal(call);
}

/// The row's expression mapped over that list.
#[verifier::spinoff_prover]
proof fn lemma_mapped_value(
    w: World,
    t: formal::Json,
    element: Given,
    argument: Term,
    at: Scope,
    v: Value,
    deep: nat,
    x: means::Term,
    there: Scope,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        is_element(element),
        plainly(argument.formal()),
        stays_worth(w, argument, at, v),
        elsewhere(there, at),
        (readers(deep).term)(once_mapped(t, element, argument.formal())) == Some(x),
    ensures
        term(w, x, there) == Ok::<Value, Stop>(
            Value::List(
                if v is Missing {
                    Seq::empty()
                } else {
                    present(
                        seq![
                            super::row_value(w.env, w.module.tokenizers, w.run.now, t, seq![v]),
                        ],
                    )
                },
            ),
        ),
{
    let list = call_json("list"@, formal::Json::List(seq![argument.formal()]));
    let args = formal::Json::List(seq![list]);
    let body = filling(t, seq![element]);
    let j = once_mapped(t, element, argument.formal());
    let of = seq![
        ("call"@, formal::Json::Str("list_map"@)),
        ("args"@, args),
        ("as"@, formal::Json::Str("it"@)),
        ("do"@, body),
    ];
    assert(j == formal::Json::Object(of));
    letters!["call" "args" "as" "do" "field" "const" "lists" "it" "list_map" "list_filter" "bin"
        "list" "get" "coalesce" "at" "via" "written"];
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    lemma_there(of, 3);
    lemma_under(of, "field"@, -1);
    lemma_under(of, "const"@, -1);
    lemma_under(of, "lists"@, -1);
    lemma_readers(deep, j);
    let e = (deep - 1) as nat;
    let r = readers(e);
    lemma_read_call(r, j);
    lemma_part_named(r, j);
    reveal(form::list_map_form);
    let f = form::function_form(r, j)->0;
    assert(f is ListMap);
    assert(f->ListMap_name == "it"@);
    let make = f->ListMap_make;
    assert((r.term)(body) == Some(*make));
    let xs = all_of(args, r.term)->0;
    assert(seq![list][0] == list);
    assert((r.term)(list) == Some(xs[0]));
    let here = there.part(0);
    assert(elsewhere(here, at));
    lemma_list_value(w, argument, at, v, e, xs[0], here);
    assert(x == means::Term::Call(f, xs, false));
    lemma_call(w, f, xs, false, there);
    let right = nth_term(w, xs, there);
    let listed_one = Value::List(present(seq![v]));
    assert(right(0) == Ok::<Value, Stop>(listed_one));
    lemma_each(1, right);
    assert(each(xs.len(), right)->Ok_0 =~= seq![listed_one]);
    let inner = inner_of(w, f, there.part(1));
    lemma_listed_one(v);
    if !(v is Missing) {
        let bound_at = there.part(1).element(0, "it"@, v);
        lemma_element_row(w, t, element, at, v, e, *make, bound_at);
        assert(inner(0, v) == term(w, *make, bound_at));
    }
    lemma_map(w, f, v, inner);
}

/// What `list` keeps of one value.
proof fn lemma_listed_one(v: Value)
    ensures
        present(seq![v]) =~= if v is Missing {
            Seq::<Value>::empty()
        } else {
            seq![v]
        },
{
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![v].drop_last() =~= Seq::empty());
}

/// `list_map` over the list of one value, or of none.
#[verifier::spinoff_prover]
proof fn lemma_map(
    w: World,
    f: means::Function,
    v: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        f is ListMap,
        !(v is Missing) ==> inner(0, v) is Ok,
    ensures
        call(w.env, f, seq![Value::List(present(seq![v]))], false, inner) == Ok::<Value, Stop>(
            Value::List(
                if v is Missing {
                    Seq::empty()
                } else {
                    present(seq![inner(0, v)->Ok_0])
                },
            ),
        ),
{
    lemma_listed_one(v);
    let items = present(seq![v]);
    let args = seq![Value::List(items)];
    assert(listed(args[0]) == items);
    let each_of = |i: int| inner(i, listed(args[0])[i]);
    reveal(call);
    reveal(function);
    lemma_each(items.len(), each_of);
    if v is Missing {
        assert(items.len() == 0);
        reveal_with_fuel(Seq::filter, 1);
        assert(each(0, each_of)->Ok_0 =~= Seq::empty());
        assert(present(Seq::<Value>::empty()) =~= Seq::empty());
    } else {
        assert(items.len() == 1);
        assert(each_of(0) == inner(0, v));
        assert(each(1, each_of)->Ok_0 =~= seq![inner(0, v)->Ok_0]);
    }
}

/// The row's expression on the one element of the list has the row's value on
/// that element.
#[verifier::spinoff_prover]
proof fn lemma_element_row(
    w: World,
    t: formal::Json,
    element: Given,
    at: Scope,
    v: Value,
    deep: nat,
    y: means::Term,
    there: Scope,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        is_element(element),
        (readers(deep).term)(filling(t, seq![element])) == Some(y),
        there.row == at.row && there.of == at.of && there.params == at.params,
        there.elements.contains_key("it"@),
        there.elements["it"@] == v,
    ensures
        term(w, y, there) == Ok::<Value, Stop>(
            super::row_value(w.env, w.module.tokenizers, w.run.now, t, seq![v]),
        ),
{
    let written = element.term.formal();
    assert(written == one("element"@, formal::Json::Str("it"@)));
    letters!["it" "row" "element"];
    let base = at.element(0, "it"@, v);
    let keep = Set::<Text>::empty().insert("it"@);
    let h = walk::Case {
        w,
        row: row_world(w.env, w.module.tokenizers, w.run.now),
        of: formals(seq![element]),
        at: base,
        keep,
        args: seq![v],
    };
    assert(h.of =~= seq![written]);
    assert(plainly(written)) by {
        assert("row"@ != "element"@);
        lemma_one("element"@, formal::Json::Str("it"@));
    }
    assert(walk::answers(w, written, base, keep, v)) by {
        assert forall|d: nat| (#[trigger] (readers(d).term)(written)) is Some implies forall|
            here: Scope,
        |
            #[trigger] walk::kept(here, base, keep) ==> term(
                w,
                (readers(d).term)(written)->0,
                here,
            ) == Ok::<Value, Stop>(v) by {
            lemma_readers(d, written);
            lemma_element_read(readers((d - 1) as nat), "it"@);
            assert forall|here: Scope| #[trigger] walk::kept(here, base, keep) implies term(
                w,
                means::Term::Element("it"@),
                here,
            ) == Ok::<Value, Stop>(v) by {
                assert(keep.contains("it"@));
                reveal(term);
            }
        }
    }
    assert forall|i: int| 0 <= i < h.of.len() implies plainly(#[trigger] h.of[i]) && walk::answers(
        w,
        h.of[i],
        base,
        keep,
        h.args[i],
    ) by {
        assert(i == 0);
    }
    assert(walk::held(h));
    assert(walk::kept(there, base, keep));
    super::lemma_row_paired(h, there);
    lemma_filling(t, Spot::Term, Seq::empty(), seq![element]);
    lemma_walked(h, t, deep, there, y);
}

/// The get of the first of the mapped list.
#[verifier::spinoff_prover]
proof fn lemma_first_value(
    w: World,
    t: formal::Json,
    element: Given,
    argument: Term,
    at: Scope,
    v: Value,
    deep: nat,
    x: means::Term,
    there: Scope,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        is_element(element),
        plainly(argument.formal()),
        stays_worth(w, argument, at, v),
        elsewhere(there, at),
        (readers(deep).term)(
            once(t, element, argument.formal(), Absent::Missing),
        ) == Some(x),
    ensures
        term(w, x, there) == Ok::<Value, Stop>(
            once_value(w.env, w.module.tokenizers, w.run.now, t, v, Absent::Missing),
        ),
{
    let mapped = once_mapped(t, element, argument.formal());
    let zero = one("const"@, formal::Json::Int(0));
    let args = formal::Json::List(seq![mapped, zero]);
    let j = call_json("get"@, args);
    assert(once(t, element, argument.formal(), Absent::Missing) == j);
    letters!["list" "get" "coalesce"];
    lemma_members("get"@, args);
    lemma_readers(deep, j);
    let e = (deep - 1) as nat;
    let r = readers(e);
    lemma_read_call(r, j);
    lemma_once_named(r, j);
    let xs = all_of(args, r.term)->0;
    assert(seq![mapped, zero][0] == mapped);
    assert(seq![mapped, zero][1] == zero);
    assert((r.term)(mapped) == Some(xs[0]));
    assert((r.term)(zero) == Some(xs[1]));
    let here = there.part(0);
    assert(elsewhere(here, at));
    lemma_mapped_value(w, t, element, argument, at, v, e, xs[0], here);
    lemma_read_constant(e, formal::Json::Int(0), xs[1]);
    let f = means::Function::Get;
    assert(x == means::Term::Call(f, xs, false));
    lemma_call(w, f, xs, false, there);
    let right = nth_term(w, xs, there);
    let found = right(0)->Ok_0;
    let number = formal::value_of(formal::Json::Int(0));
    lemma_const(w, number, there.part(1));
    assert(right(1) == Ok::<Value, Stop>(number));
    lemma_each(2, right);
    assert(each(xs.len(), right)->Ok_0 =~= seq![found, number]);
    let value = once_value(w.env, w.module.tokenizers, w.run.now, t, v, Absent::Missing);
    lemma_get_first(w, found, number, inner_of(w, f, there.part(2)));
    if !(v is Missing) {
        lemma_listed_one(super::row_value(w.env, w.module.tokenizers, w.run.now, t, seq![v]));
    }
}

/// The first of a list, `missing` for an empty one.
#[verifier::spinoff_prover]
proof fn lemma_get_first(
    w: World,
    found: Value,
    zero: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        found is List,
        zero == Value::Int(0),
    ensures
        call(w.env, means::Function::Get, seq![found, zero], false, inner) == Ok::<Value, Stop>(
            if found->List_0.len() > 0 {
                found->List_0[0]
            } else {
                Value::Missing
            },
        ),
{
    let args = seq![found, zero];
    assert(!opentide_semantics::function::some_missing(args));
    reveal(call);
    reveal(function);
    reveal(opentide_semantics::value::one);
}

/// What the whole of it gives.
pub proof fn lemma_once_value(
    w: World,
    t: formal::Json,
    element: Given,
    argument: Term,
    at: Scope,
    v: Value,
    absent: Absent,
    deep: nat,
    x: means::Term,
    there: Scope,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        is_element(element),
        plainly(argument.formal()),
        stays_worth(w, argument, at, v),
        elsewhere(there, at),
        (readers(deep).term)(once(t, element, argument.formal(), absent)) == Some(x),
    ensures
        term(w, x, there) == Ok::<Value, Stop>(
            once_value(w.env, w.module.tokenizers, w.run.now, t, v, absent),
        ),
{
    match absent {
        Absent::Missing => lemma_first_value(w, t, element, argument, at, v, deep, x, there),
        Absent::Empty => lemma_or_empty(w, t, element, argument, at, v, deep, x, there),
    }
}

/// `""` where there is none.
#[verifier::spinoff_prover]
proof fn lemma_or_empty(
    w: World,
    t: formal::Json,
    element: Given,
    argument: Term,
    at: Scope,
    v: Value,
    deep: nat,
    x: means::Term,
    there: Scope,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        is_element(element),
        plainly(argument.formal()),
        stays_worth(w, argument, at, v),
        elsewhere(there, at),
        (readers(deep).term)(once(t, element, argument.formal(), Absent::Empty)) == Some(x),
    ensures
        term(w, x, there) == Ok::<Value, Stop>(
            once_value(w.env, w.module.tokenizers, w.run.now, t, v, Absent::Empty),
        ),
{
    let first = once(t, element, argument.formal(), Absent::Missing);
    let empty = one("const"@, formal::Json::Str(""@));
    let args = formal::Json::List(seq![first, empty]);
    let j = call_json("coalesce"@, args);
    assert(once(t, element, argument.formal(), Absent::Empty) == j);
    letters!["list" "get" "coalesce" "empty" "call" "args" "lists" "at" "via" "written"];
    lemma_members("coalesce"@, args);
    lemma_readers(deep, j);
    let e = (deep - 1) as nat;
    let r = readers(e);
    lemma_read_call(r, j);
    lemma_once_named(r, j);
    reveal(form::coalesce_form);
    let f = form::function_form(r, j)->0;
    assert(f == means::Function::Coalesce { empty: means::Choice::Set(false) });
    let xs = all_of(args, r.term)->0;
    assert(seq![first, empty][0] == first);
    assert(seq![first, empty][1] == empty);
    assert((r.term)(first) == Some(xs[0]));
    assert((r.term)(empty) == Some(xs[1]));
    let here = there.part(0);
    assert(elsewhere(here, at));
    lemma_first_value(w, t, element, argument, at, v, e, xs[0], here);
    lemma_read_constant(e, formal::Json::Str(""@), xs[1]);
    assert(x == means::Term::Call(f, xs, false));
    lemma_call(w, f, xs, false, there);
    let right = nth_term(w, xs, there);
    let found = once_value(w.env, w.module.tokenizers, w.run.now, t, v, Absent::Missing);
    let blank = formal::value_of(formal::Json::Str(""@));
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    assert(blank == Value::Str(Seq::empty()));
    assert(right(0) == Ok::<Value, Stop>(found));
    lemma_const(w, blank, there.part(1));
    assert(right(1) == Ok::<Value, Stop>(blank));
    lemma_each(2, right);
    assert(each(xs.len(), right)->Ok_0 =~= seq![found, blank]);
    lemma_coalesce_two(w, found, blank, inner_of(w, f, there.part(2)));
}

/// The first of two that is there.
#[verifier::spinoff_prover]
proof fn lemma_coalesce_two(
    w: World,
    found: Value,
    other: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        !(other is Missing),
    ensures
        call(
            w.env,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![found, other],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            if found is Missing {
                other
            } else {
                found
            },
        ),
{
    reveal(call);
    reveal_with_fuel(Seq::filter, 3);
    let args = seq![found, other];
    assert(args.drop_last() =~= seq![found]);
    assert(seq![found].drop_last() =~= Seq::empty());
    let empty = means::Choice::<bool>::Set(false);
    assert(!opentide_semantics::env::taken(w.env, empty));
}

} // verus!
