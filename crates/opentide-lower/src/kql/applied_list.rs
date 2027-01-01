//! What the list of `mv-apply`'s column tells (#5243): of a row where the column holds a list
//! of no or more than one element, or of one that stands alone, that list; where it is null,
//! null.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::function::{call, function, some_missing};
use opentide_semantics::json::{Json, json_text, member_texts, shown};
use opentide_semantics::meaning::{World, pred, term};
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, compared_with, stands_for, test, tested_as};
use opentide_semantics::text::joined;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Text, Value, column, key, listed, one};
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

/// An element that a field still reads as itself, and that the slice lifts to its list again:
/// no list, no null and no empty bag. A number is left out: nothing here says how its text
/// begins.
pub(in crate::kql) open spec fn stands_alone(e: Value) -> bool {
    e is Bool || e is Str || e is Time || e is Duration || e is Ip || (e matches Value::Map(r)
        && r.len() > 0)
}

/// Whether a column holds what [`lemma_listed_term`] says the list of: a null, a list that is
/// not of one element, or one of an element that stands alone.
pub(in crate::kql) open spec fn lists_or_null(v: Value) -> bool {
    v is Missing || (v matches Value::List(items) && (items.len() != 1 || stands_alone(items[0])))
}

/// What a field reads of such a column.
pub(super) open spec fn reads_listed(u: Value) -> bool {
    u is Missing || stands_alone(u) || (u matches Value::List(items) && items.len() != 1)
}

proof fn lemma_read_of_listed(v: Value)
    requires
        lists_or_null(v),
    ensures
        reads_listed(one(v)),
        one(v) is Missing <==> v is Missing,
        !(v is Missing) ==> Value::List(listed(one(v))) == v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            let e = items[0];
            assert(one(e) == e);
            assert(one(v) == e);
            assert(listed(e) =~= items);
        }
    }
}

/// The text of what a field reads is not that of an empty bag.
proof fn lemma_no_empty_bag(u: Value)
    requires
        reads_listed(u),
    ensures
        json_text(shown(u)) != "{}"@,
{
    reveal_strlit("{}");
    reveal_strlit("null");
    reveal_strlit("true");
    reveal_strlit("false");
    reveal_with_fuel(json_text, 2);
    let text = json_text(shown(u));
    assert("{}"@[0] == '{');
    assert("{}"@.len() == 2);
    match u {
        Value::Missing => assert(text[0] == 'n'),
        Value::Bool(b) => assert(text[0] == if b {
            't'
        } else {
            'f'
        }),
        Value::List(_) => assert(text[0] == '['),
        Value::Map(r) => {
            let members = match shown(u) {
                Json::Object(m) => member_texts(m),
                _ => Seq::empty(),
            };
            assert(members.len() == r.len());
            assert(members.last().len() > 0);
            let all = joined(members, seq![',']);
            assert(all.len() >= members.last().len()) by {
                reveal_with_fuel(joined, 2);
            }
            assert(text =~= seq!['{'] + all + seq!['}']);
            assert(text.len() >= 3);
        },
        _ => assert(text[0] == '"'),
    }
}

/// A field gives what it reads of its column.
proof fn lemma_column_gives(w: World, name: Text, at: Scope)
    requires
        lists_or_null(column(Value::Map(at.row), name)),
    ensures
        gives(w, means::Term::Field(name, None), at, one(column(Value::Map(at.row), name))),
{
    let v = one(column(Value::Map(at.row), name));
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

/// The test for an empty bag is false of the text of what a field reads.
proof fn lemma_no_bag_value(w: World, p: means::Test, name: Text, v: Value)
    requires
        asks_empty_bag(p, name),
        reads_listed(v),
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

/// The test for an empty bag holds of no such column.
proof fn lemma_no_bag_held(w: World, p: means::Test, name: Text, at: Scope)
    requires
        asks_empty_bag(p, name),
        lists_or_null(column(Value::Map(at.row), name)),
    ensures
        tells(w, means::Predicate::Test(p), at, false),
{
    let v = one(column(Value::Map(at.row), name));
    lemma_read_of_listed(column(Value::Map(at.row), name));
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

/// A `slice` from 0 of what a field reads is the column's list, and of null it is null.
proof fn lemma_sliced(w: World, f: means::Function, values: Seq<Value>, each_element: bool)
    requires
        f == means::Function::Slice,
        values.len() == 2,
        values[1] == Value::Int(0),
        reads_listed(values[0]),
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, each_element, inner) == Ok::<Value, Stop>(
                if values[0] is Missing {
                    values[0]
                } else {
                    Value::List(listed(values[0]))
                },
            ),
{
    let v = values[0];
    assert(v is Missing == some_missing(values));
    let r = if v is Missing {
        v
    } else {
        Value::List(listed(v))
    };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, values, each_element, inner) == Ok::<Value, Stop>(r) by {
        reveal(call);
        if !(v is Missing) {
            lemma_slice_whole(listed(v));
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
    let u = one(v);
    lemma_read_of_listed(v);
    if let means::Term::Call(f, args, each_element) = x {
        if let means::Term::Choose(cases, Some(other)) = args[0] {
            if let means::Predicate::Test(p) = cases[0].0 {
                lemma_no_bag_held(w, p, name, at);
                lemma_column_gives(w, name, at);
                lemma_choose_gives(w, cases, Some(other), at, 1, seq![false], u);
            }
        }
        let zero = Value::Int(0);
        lemma_constant_gives(w, zero, at);
        lemma_sliced(w, f, seq![u, zero], each_element);
        assert(args =~= seq![args[0], args[1]]);
        lemma_call_gives(w, f, args, each_element, at, seq![u, zero], v);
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
