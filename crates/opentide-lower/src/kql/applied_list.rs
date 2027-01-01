//! What the list of `mv-apply`'s column tells (#5243): of a row where the column holds a list
//! of no or more than one element, that list; where it is null, null.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::function::{call, function, some_missing};
use opentide_semantics::json::{json_text, shown};
use opentide_semantics::meaning::{World, pred, term};
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, compared_with, stands_for, test, tested_as};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Text, Value, column, key, one};
use vstd::prelude::*;

use super::applied_term::{asks_empty_bag, is_listed_term};
use crate::form::{Term, Value as _};
use crate::made::says_term;
use crate::told::algebra::lemma_choose_gives;
use crate::told::exact::{comes_to, lemma_test_comes};
use crate::told::many::lemma_call_gives;
use crate::told::outcomes::{comes, just, lemma_gives_comes, worth_any};
use crate::told::{alike, gives, tells};

verus! {

/// Whether a column holds what [`lemma_listed_term`] says the list of: a null, or a list that
/// is not one of one element, which a field reads as that element.
pub(in crate::kql) open spec fn lists_or_null(v: Value) -> bool {
    v is Missing || (v matches Value::List(items) && items.len() != 1)
}

/// The text of a null and of a list is not that of an empty bag.
proof fn lemma_no_empty_bag(v: Value)
    requires
        lists_or_null(v),
    ensures
        json_text(shown(v)) != "{}"@,
{
    reveal_strlit("{}");
    reveal_strlit("null");
    reveal_with_fuel(json_text, 2);
    if v is Missing {
        assert(json_text(shown(v))[0] == 'n');
    } else {
        assert(json_text(shown(v))[0] == '[');
    }
    assert("{}"@[0] == '{');
}

/// A field gives its column.
proof fn lemma_column_gives(w: World, name: Text, at: Scope)
    requires
        lists_or_null(column(Value::Map(at.row), name)),
    ensures
        gives(w, means::Term::Field(name, None), at, column(Value::Map(at.row), name)),
{
    let v = column(Value::Map(at.row), name);
    assert(one(v) == v);
    reveal(gives);
    reveal(term);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(
        w,
        means::Term::Field(name, None),
        here,
    ) matches Ok(u) && u == v) by {}
}

/// A constant gives what it is.
proof fn lemma_constant_gives(w: World, v: Value, at: Scope)
    ensures
        gives(w, means::Term::Const(v), at, v),
{
    reveal(gives);
    reveal(term);
}

/// The test for an empty bag is false of the text of a null or of a list.
proof fn lemma_no_bag_value(w: World, p: means::Test, name: Text, v: Value)
    requires
        asks_empty_bag(p, name),
        lists_or_null(v),
    ensures
        test(
            w.env,
            w.module.tokenizers,
            p,
            if v is Missing {
                v
            } else {
                Value::Str(json_text(shown(v)))
            },
            seq![Value::Str("{}"@)],
        ) == Truth::False,
{
    let bag = Value::Str("{}"@);
    let values = seq![bag];
    let tested = if v is Missing {
        v
    } else {
        Value::Str(json_text(shown(v)))
    };
    lemma_no_empty_bag(v);
    reveal(opentide_semantics::test::test);
    reveal(opentide_semantics::test::compare);
    reveal_with_fuel(key, 2);
    let how = opentide_semantics::words::Elements::Any;
    assert(values.map_values(|x: Value| stands_for(x)) =~= seq![seq![bag]]) by {
        assert(stands_for(bag) =~= seq![bag]);
    }
    seq![seq![bag]].lemma_flatten_one_element();
    let against = compared_with(values, how);
    assert(against =~= seq![bag]);
    assert(tested_as(tested, how) == tested);
    let each = against.map_values(|x: Value| compare(w.env, w.module.tokenizers, p, tested, x));
    let said = compare(w.env, w.module.tokenizers, p, tested, bag);
    assert(said == if v is Missing {
        Truth::Unknown
    } else {
        Truth::False
    });
    assert(each =~= seq![said]);
    assert(seq![said][0] == said);
}

/// The test for an empty bag holds of neither a null nor a list.
proof fn lemma_no_bag_held(w: World, p: means::Test, name: Text, at: Scope)
    requires
        asks_empty_bag(p, name),
        lists_or_null(column(Value::Map(at.row), name)),
    ensures
        tells(w, means::Predicate::Test(p), at, false),
{
    let v = column(Value::Map(at.row), name);
    let field = means::Term::Field(name, None);
    lemma_column_gives(w, name, at);
    let bag = Value::Str("{}"@);
    let text = if v is Missing {
        v
    } else {
        Value::Str(json_text(shown(v)))
    };
    if let means::Term::Call(g, looked, e) = p.test {
        assert(looked =~= seq![field]);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, g, seq![v], e, inner) == Ok::<Value, Stop>(text) by {
            reveal(call);
            reveal(function);
            let one_of = seq![v];
            assert(one_of[0] == v);
            assert(v is Missing == some_missing(one_of));
        }
        lemma_call_gives(w, g, looked, e, at, seq![v], text);
    }
    lemma_constant_gives(w, bag, at);
    lemma_test_comes(w, p, at, text, seq![bag]);
    lemma_no_bag_value(w, p, name, v);
    reveal(comes_to);
    reveal(tells);
}

/// A slice from 0 with no count is the whole list.
proof fn lemma_slice_whole(items: Seq<Value>)
    ensures
        opentide_semantics::function::slice(items, 0, None) == items,
{
    assert(items.subrange(0, items.len() as int) =~= items);
    assert(opentide_semantics::function::slice(items, 0, None) =~= items);
}

/// A `slice` from 0 of a list is the list, and of null it is null.
proof fn lemma_sliced(w: World, f: means::Function, values: Seq<Value>, each_element: bool)
    requires
        f == means::Function::Slice,
        values.len() == 2,
        values[1] == Value::Int(0),
        lists_or_null(values[0]),
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, each_element, inner) == Ok::<Value, Stop>(values[0]),
{
    let v = values[0];
    assert(v is Missing == some_missing(values));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, values, each_element, inner) == Ok::<Value, Stop>(v) by {
        reveal(call);
        if let Value::List(items) = v {
            lemma_slice_whole(items);
            reveal(function);
        }
    }
}

/// The list's term gives the column's list, and null of a null, which an expansion keeps as
/// one row as it does a list of that null.
pub(in crate::kql) proof fn lemma_listed_term(w: World, x: means::Term, name: Text, at: Scope)
    requires
        is_listed_term(x, name),
        lists_or_null(column(Value::Map(at.row), name)),
    ensures
        gives(w, x, at, column(Value::Map(at.row), name)),
{
    let v = column(Value::Map(at.row), name);
    if let means::Term::Call(f, args, each_element) = x {
        if let means::Term::Choose(cases, Some(other)) = args[0] {
            if let means::Predicate::Test(p) = cases[0].0 {
                lemma_no_bag_held(w, p, name, at);
                lemma_column_gives(w, name, at);
                lemma_choose_gives(w, cases, Some(other), at, 1, seq![false], v);
            }
        }
        let zero = Value::Int(0);
        lemma_constant_gives(w, zero, at);
        lemma_sliced(w, f, seq![v, zero], each_element);
        assert(args =~= seq![args[0], args[1]]);
        lemma_call_gives(w, f, args, each_element, at, seq![v, zero], v);
    }
}

/// The same of the draft's term that [`super::applied_term::listed_column`] makes, as the
/// walk of a `map` that sets it asks.
pub(in crate::kql) proof fn lemma_listed_worth(w: World, r: Term, name: Text, at: Scope)
    requires
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> is_listed_term(x, name),
        lists_or_null(column(Value::Map(at.row), name)),
    ensures
        worth_any(w, r, at, just(column(Value::Map(at.row), name))),
{
    let v = column(Value::Map(at.row), name);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies comes(
        w,
        x,
        at,
        just(v),
    ) by {
        lemma_listed_term(w, x, name, at);
        lemma_gives_comes(w, x, at, v);
    }
}

} // verus!
