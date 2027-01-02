//! What the terms that `parseJson()` is lowered to are worth: `get`, `to_json`,
//! `type_of`, `coalesce`, a `choose` of cases, a value nobody states, and the tests of a
//! kind and of an opening bracket.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::told::plain;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, type_name};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{position_of, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::string_rest;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, escaped, json_text, member_texts, quoted, shown};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, key, listed, one, place, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_quoted;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    bare, comes_out, is_mapped, lemma_all_texts, lemma_arguments_give, lemma_bare,
    lemma_call_gives, lemma_call_worth, lemma_called, lemma_calls, lemma_mapped_worth, made_call,
    over_each, together,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate, Term, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, call_json, cases_say, each, says as says_predicate, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_is_coalesce;
#[cfg(verus_keep_ghost)]
use crate::told::{
    child, gives, lemma_any_tells, lemma_get_named, lemma_known, lemma_plain_gives,
    lemma_present_tells, lemma_tests_tell, lemma_text_worth, one_meets, tells, tests, there,
    true_when, type_said, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::all_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::joined;

verus! {

/// What `to_json` gives of a value.
pub open spec fn written_value(p: Value) -> Value {
    if p is Missing {
        Value::Missing
    } else {
        Value::Str(json_text(shown(p)))
    }
}

/// Whether the text of a value opens with `[`: that of a list.
pub open spec fn bracketed(v: Value) -> bool {
    !(v is Missing) && json_text(shown(v)).len() > 0 && json_text(shown(v))[0] == '['
}

/// The first of some values that is one.
pub open spec fn first_of(values: Seq<Value>) -> Value
    decreases values.len(),
{
    if values.len() == 0 {
        Value::Missing
    } else if !(values[0] is Missing) {
        values[0]
    } else {
        first_of(values.drop_first())
    }
}

/// What the first case that holds gives, and nothing where none does.
pub open spec fn chosen_of(holds: Seq<bool>, values: Seq<Value>) -> Value
    decreases holds.len(),
{
    if holds.len() == 0 || values.len() == 0 {
        Value::Missing
    } else if holds[0] {
        values[0]
    } else {
        chosen_of(holds.drop_first(), values.drop_first())
    }
}

/// A term has the value of what it is made as.
pub proof fn lemma_made_worth(w: World, r: Term, made: Term, at: Scope, v: Value)
    requires
        forall|y: means::Term| #[trigger] says_term(r.formal(), y) ==> says_term(made.formal(), y),
        worth(w, made, at, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(
        w,
        y,
        at,
        v,
    ) by {
        assert(says_term(made.formal(), y));
    }
}

/// `get` of a value and a key.
pub proof fn lemma_get_term(w: World, made: Term, of: Term, key: Term, at: Scope, v: Value, k: Text)
    requires
        made.formal() == call_json("get"@, each(seq![of, key])),
        worth(w, of, at, v),
        worth(w, key, at, Value::Str(k)),
    ensures
        worth(w, made, at, child(v, k)),
{
    let args = seq![of, key];
    let values = seq![v, Value::Str(k)];
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        child(v, k),
    ) by {
        lemma_calls("get"@, each(args));
        let deep = lemma_called(made.formal(), "get"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        assert(crate::made::says_function(made.formal(), f)) by {
            reveal(crate::made::says_function);
        }
        lemma_get_named(each(args), f);
        assert forall|i: int| 0 <= i < args.len() implies worth(
            w,
            #[trigger] args[i],
            at,
            values[i],
        ) by {}
        lemma_arguments_give(w, args, xs, at, values);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies call(
            w.env,
            f,
            values,
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(child(v, k)) by {
            lemma_get_call(w.env, v, k, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, values, child(v, k));
    }
}

proof fn lemma_get_call(
    e: Env,
    v: Value,
    k: Text,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    ensures
        call(e, means::Function::Get, seq![v, Value::Str(k)], false, inner) == Ok::<Value, Stop>(
            child(v, k),
        ),
{
    reveal(call);
    reveal(function);
    let args = seq![v, Value::Str(k)];
    assert(args[0] == v && args[1] == Value::Str(k));
    if v is Missing {
        assert(opentide_semantics::function::some_missing(args));
    } else {
        assert(!opentide_semantics::function::some_missing(args));
    }
}

/// `to_json` is worth the text of what it is given.
pub proof fn lemma_written_worth(w: World, r: Term, of: Term, at: Scope, p: Value)
    requires
        r.formal() == call_json("to_json"@, each(seq![of])),
        worth(w, of, at, p),
    ensures
        worth(w, r, at, written_value(p)),
{
    let args = seq![of];
    let u = written_value(p);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        reveal_strlit("to_json");
        reveal_strlit("parse_json");
        reveal_strlit("cast");
        reveal_strlit("call");
        reveal_strlit("args");
        reveal_strlit("lists");
        reveal_strlit("field");
        reveal_strlit("const");
        lemma_calls("to_json"@, each(args));
        let deep = lemma_called(r.formal(), "to_json"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        reveal(form::function_form);
        assert(f == means::Function::ToJson);
        lemma_arguments_give(w, args, xs, at, seq![p]);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies call(
            w.env,
            f,
            seq![p],
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(u) by {
            lemma_to_json_call(w.env, p, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![p], u);
    }
}

proof fn lemma_to_json_call(
    e: Env,
    p: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    ensures
        call(e, means::Function::ToJson, seq![p], false, inner) == Ok::<Value, Stop>(
            written_value(p),
        ),
{
    reveal(call);
    reveal(function);
    assert(seq![p][0] == p);
}

/// `type_of` is worth the name of the kind of what it is given.
pub proof fn lemma_type_term(w: World, r: Term, of: Term, at: Scope, p: Value)
    requires
        r.formal() == call_json("type_of"@, each(seq![of])),
        worth(w, of, at, p),
    ensures
        worth(w, r, at, type_said(p)),
{
    let args = seq![of];
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        type_said(p),
    ) by {
        lemma_calls("type_of"@, each(args));
        let deep = lemma_called(r.formal(), "type_of"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        assert(crate::made::says_function(r.formal(), f)) by {
            reveal(crate::made::says_function);
        }
        lemma_known("type_of"@, each(args), f);
        lemma_arguments_give(w, args, xs, at, seq![p]);
        crate::told::lemma_type_gives(w, xs, at, p);
    }
}

/// `coalesce` is worth the first of its values that is one.
pub proof fn lemma_coalesce_term(
    w: World,
    made: Term,
    args: Seq<Term>,
    at: Scope,
    values: Seq<Value>,
)
    requires
        made.formal() == call_json("coalesce"@, each(args)),
        args.len() == values.len(),
        forall|i: int| 0 <= i < args.len() ==> worth(w, #[trigger] args[i], at, values[i]),
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        worth(w, made, at, first_of(values)),
{
    let v = first_of(values);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_calls("coalesce"@, each(args));
        let deep = lemma_called(made.formal(), "coalesce"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        assert(crate::made::says_function(made.formal(), f)) by {
            reveal(crate::made::says_function);
        }
        lemma_is_coalesce(each(args), f);
        lemma_arguments_give(w, args, xs, at, values);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies call(
            w.env,
            f,
            values,
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(v) by {
            lemma_coalesce_call(w.env, values, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, values, v);
    }
}

proof fn lemma_coalesce_call(
    e: Env,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            values,
            false,
            inner,
        ) == Ok::<Value, Stop>(first_of(values)),
{
    reveal(call);
    assert(!taken(e, means::Choice::Set(false)));
    assert(values.map_values(|v: Value| one(v)) =~= values) by {
        assert forall|i: int| 0 <= i < values.len() implies one(#[trigger] values[i])
            == values[i] by {
            assert(!(values[i] is List));
        }
    }
    let keep = |v: Value|
        !(v is Missing) && !(taken(e, means::Choice::Set(false)) && v == Value::Str(Seq::empty()));
    lemma_filtered_first(values, keep);
}

proof fn lemma_filtered_first(values: Seq<Value>, keep: spec_fn(Value) -> bool)
    requires
        forall|v: Value| #[trigger] keep(v) == !(v is Missing),
    ensures
        values.filter(keep).len() == 0 ==> first_of(values) == Value::Missing,
        values.filter(keep).len() > 0 ==> first_of(values) == values.filter(keep)[0],
    decreases values.len(),
{
    reveal(Seq::filter);
    if values.len() > 0 {
        let rest = values.drop_first();
        lemma_filtered_first(rest, keep);
        assert(values =~= seq![values[0]] + rest);
        Seq::filter_distributes_over_add(seq![values[0]], rest, keep);
        assert(seq![values[0]].drop_last() =~= Seq::empty());
        assert(Seq::<Value>::empty().filter(keep) =~= Seq::empty());
    }
}

/// A `choose` without an `else` is worth what its first case that holds gives.
pub proof fn lemma_choose_term(
    w: World,
    made: Term,
    cases: Seq<(Predicate, Term)>,
    at: Scope,
    holds: Seq<bool>,
    values: Seq<Value>,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                cases,
                ps,
            ) && other is None),
        holds.len() == cases.len(),
        values.len() == cases.len(),
        forall|i: int| 0 <= i < cases.len() ==> true_when(w, #[trigger] cases[i].0, at, holds[i]),
        forall|i: int|
            0 <= i < cases.len() && holds[i] ==> worth(w, (#[trigger] cases[i]).1, at, values[i]),
    ensures
        worth(w, made, at, chosen_of(holds, values)),
{
    let v = chosen_of(holds, values);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        if let means::Term::Choose(ps, other) = x {
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i].0,
                at,
                holds[i],
            ) by {
                assert(true_when(w, cases[i].0, at, holds[i]));
                assert(says_predicate(cases[i].0.formal(), ps[i].0));
            }
            let k = lemma_chosen_place(holds, values);
            if k < cases.len() {
                assert(says_term(cases[k].1.formal(), ps[k].1));
                assert(worth(w, cases[k].1, at, values[k]));
            }
            crate::told::algebra::lemma_choose_gives(w, ps, other, at, k, holds, v);
        }
    }
}

/// A `choose` of one case with an `else` is worth the case's where it holds.
pub proof fn lemma_choose_else(
    w: World,
    made: Term,
    test: Predicate,
    value: Term,
    other: Term,
    at: Scope,
    holds: bool,
    a: Value,
    b: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                seq![(test, value)],
                ps,
            ) && o is Some && says_term(other.formal(), *o->0)),
        true_when(w, test, at, holds),
        worth(w, value, at, a),
        worth(w, other, at, b),
    ensures
        worth(
            w,
            made,
            at,
            if holds {
                a
            } else {
                b
            },
        ),
{
    let v = if holds {
        a
    } else {
        b
    };
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        if let means::Term::Choose(ps, o) = x {
            let cases = seq![(test, value)];
            assert(ps.len() == 1);
            assert(says_predicate(cases[0].0.formal(), ps[0].0));
            assert(says_term(cases[0].1.formal(), ps[0].1));
            assert(tells(w, ps[0].0, at, holds));
            let k: int = if holds {
                0
            } else {
                1
            };
            crate::told::algebra::lemma_choose_gives(w, ps, o, at, k, seq![holds], v);
        }
    }
}

/// A `real` meets a comparison with a whole number as its number does.
pub proof fn lemma_real_meets(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    r: u64,
    n: i64,
)
    requires
        op == means::Op::Gt || op == means::Op::Le,
    ensures
        one_meets(e, own, op, case, Value::Real(r), seq![Value::Int(n as int)]) == if op
            == means::Op::Gt {
            scaled(r) > n * two_to(1074)
        } else {
            scaled(r) <= n * two_to(1074)
        },
{
    let v = Value::Real(r);
    let values = seq![Value::Int(n as int)];
    reveal_with_fuel(one, 2);
    assert(listed(one(v)) =~= seq![v]);
    let t = compare(e, own, plain(op, case), v, Value::Int(n as int));
    assert(one_meets(e, own, op, case, v, values) == (t is True)) by {
        if t is True {
            assert(compare(e, own, plain(op, case), listed(one(v))[0], values[0]) is True);
        }
    }
}

proof fn lemma_chosen_place(holds: Seq<bool>, values: Seq<Value>) -> (k: int)
    requires
        holds.len() == values.len(),
    ensures
        0 <= k <= holds.len(),
        forall|i: int| 0 <= i < k ==> !#[trigger] holds[i],
        k < holds.len() ==> holds[k] && chosen_of(holds, values) == values[k],
        k == holds.len() ==> chosen_of(holds, values) == Value::Missing,
    decreases holds.len(),
{
    if holds.len() == 0 || holds[0] {
        0
    } else {
        let rest = holds.drop_first();
        let k = lemma_chosen_place(rest, values.drop_first());
        assert forall|i: int| 0 <= i < k + 1 implies !#[trigger] holds[i] by {
            if i > 0 {
                assert(holds[i] == rest[i - 1]);
            }
        }
        if k < rest.len() {
            assert(rest[k] == holds[k + 1]);
        }
        k + 1
    }
}

/// A value nobody states is what the run has under its name.
pub proof fn lemma_unsaid_worth(w: World, made: Term, why: Unknown, at: Scope)
    requires
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Open(of) && of.id == why.name()
                && of.candidates is None),
    ensures
        worth(w, made, at, (w.env.opened)(why.name()).value),
{
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        (w.env.opened)(why.name()).value,
    ) by {
        crate::told::fields::lemma_any_value(w, x->Open_0, at);
    }
}

/// A test of the name of a value's kind against some names.
pub proof fn lemma_kind_test(
    w: World,
    r: Predicate,
    kind: Term,
    names: Seq<Term>,
    texts: Seq<Text>,
    at: Scope,
    p: Value,
)
    requires
        forall|q: means::Predicate| #[trigger]
            says_predicate(r.formal(), q) ==> tests(q, kind, Op::Eq(None), names),
        worth(w, kind, at, type_said(p)),
        names.len() == texts.len(),
        forall|i: int|
            0 <= i < names.len() ==> worth(w, #[trigger] names[i], at, Value::Str(texts[i])),
    ensures
        true_when(w, r, at, !(p is Missing) && texts.contains(type_name(p))),
{
    let holds = !(p is Missing) && texts.contains(type_name(p));
    let values = texts.map_values(|t: Text| Value::Str(t));
    Reads::lemma_reads(Case::Exact);
    assert forall|q: means::Predicate| #[trigger] says_predicate(r.formal(), q) implies tells(
        w,
        q,
        at,
        holds,
    ) by {
        assert(tests(q, kind, Op::Eq(None), names));
        lemma_tests_tell(w, q, kind, Op::Eq(None), names, at, type_said(p), values);
        let t = q->Test_0;
        assert(t.op is Eq);
        assert(taken(w.env, t.case) == opentide_semantics::words::Case::Exact);
        lemma_equal_texts(w.env, w.module.tokenizers, type_said(p), texts);
        assert(one_meets(
            w.env,
            w.module.tokenizers,
            t.op,
            taken(w.env, t.case),
            type_said(p),
            values,
        ) == holds);
    }
}

/// `=`, whose case matters, holds of a text and one of some texts where it is one of them.
proof fn lemma_equal_texts(e: Env, own: Map<Text, Text>, v: Value, texts: Seq<Text>)
    requires
        v is Missing || v is Str,
    ensures
        one_meets(
            e,
            own,
            means::Op::Eq,
            opentide_semantics::words::Case::Exact,
            v,
            texts.map_values(|t: Text| Value::Str(t)),
        ) == (v is Str && texts.contains(v->Str_0)),
{
    let values = texts.map_values(|t: Text| Value::Str(t));
    let p = crate::told::plain(means::Op::Eq, opentide_semantics::words::Case::Exact);
    assert(one(v) == v);
    assert(opentide_semantics::value::listed(v) =~= seq![v]);
    assert forall|j: int|
        0 <= j < values.len() implies #[trigger] opentide_semantics::test::compare(
        e,
        own,
        p,
        v,
        values[j],
    ) is True == (v is Str && v->Str_0 == texts[j]) by {
        lemma_equal_text(e, own, v, texts[j]);
        assert(values[j] == Value::Str(texts[j]));
    }
    if v is Str && texts.contains(v->Str_0) {
        let j = choose|j: int| 0 <= j < texts.len() && texts[j] == v->Str_0;
        assert(opentide_semantics::test::compare(
            e,
            own,
            p,
            opentide_semantics::value::listed(one(v))[0],
            values[j],
        ) is True);
    }
}

proof fn lemma_equal_text(e: Env, own: Map<Text, Text>, v: Value, t: Text)
    requires
        v is Missing || v is Str,
    ensures
        opentide_semantics::test::compare(
            e,
            own,
            crate::told::plain(means::Op::Eq, opentide_semantics::words::Case::Exact),
            v,
            Value::Str(t),
        ) is True <==> v is Str && v->Str_0 == t,
{
    reveal_with_fuel(one, 2);
    if v is Str {
        let p = crate::told::plain(means::Op::Eq, opentide_semantics::words::Case::Exact);
        assert(taken(e, p.case) == opentide_semantics::words::Case::Exact);
        assert(opentide_semantics::test::conversion(
            p.op,
            opentide_semantics::env::taken_if(e, p.convert),
        ) is None);
        assert(opentide_semantics::test::converted(None, v, Value::Str(t)) == Some(
            (v, Value::Str(t)),
        ));
        assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Exact, v->Str_0)
            == v->Str_0);
        assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Exact, t) == t);
    }
}

/// The test of the text of a value for its bracket.
pub proof fn lemma_bracket_test(
    w: World,
    written: Term,
    placed: Term,
    opening: Term,
    r: Predicate,
    op: Op,
    shown_term: Term,
    at: Scope,
    v: Value,
)
    requires
        written.formal() == call_json("to_json"@, each(seq![shown_term])),
        forall|y: means::Term| #[trigger]
            says_term(placed.formal(), y) ==> says_term(written.formal(), y),
        forall|y: means::Term| #[trigger]
            says_term(opening.formal(), y) ==> y == means::Term::Const(Value::Str("["@)),
        op matches Op::Prefix(case) && case.formal() == Case::Exact.formal(),
        forall|p: means::Predicate| #[trigger]
            says_predicate(r.formal(), p) ==> tests(p, placed, op, seq![opening]),
        worth(w, shown_term, at, v),
    ensures
        true_when(w, r, at, bracketed(v)),
{
    lemma_written_worth(w, written, shown_term, at, v);
    let u = written_value(v);
    lemma_made_worth(w, placed, written, at, u);
    let bracket = Value::Str("["@);
    lemma_text_worth(w, opening, at, "["@);
    lemma_opens(w.env, w.module.tokenizers, v);
    Reads::lemma_reads(Case::Exact);
    assert forall|p: means::Predicate| #[trigger]
        says_predicate(r.formal(), p) implies crate::told::tells(w, p, at, bracketed(v)) by {
        assert(tests(p, placed, op, seq![opening]));
        lemma_tests_tell(w, p, placed, op, seq![opening], at, u, seq![bracket]);
    }
}

/// What the test of a text for its bracket says.
proof fn lemma_bracket(e: Env, own: Map<Text, Text>, t: Text)
    ensures
        opentide_semantics::test::compare(
            e,
            own,
            crate::told::plain(means::Op::Prefix, opentide_semantics::words::Case::Exact),
            Value::Str(t),
            Value::Str("["@),
        ) is True <==> t.len() > 0 && t[0] == '[',
{
    reveal_strlit("[");
    reveal(opentide_semantics::test::on_texts);
    let (u, bracket) = (Value::Str(t), Value::Str("["@));
    assert(one(u) == u && one(bracket) == bracket) by {
        reveal_with_fuel(one, 2);
    }
    if t.len() > 0 && t[0] == '[' {
        assert(t.take(1) =~= "["@);
    }
    if t.len() >= 1 && t.take(1) == "["@ {
        assert(t.take(1)[0] == t[0]);
    }
    assert(opentide_semantics::text::starts(t, "["@) <==> t.len() > 0 && t[0] == '[');
    let p = crate::told::plain(means::Op::Prefix, opentide_semantics::words::Case::Exact);
    assert(taken(e, p.case) == opentide_semantics::words::Case::Exact);
    assert(opentide_semantics::test::conversion(
        p.op,
        opentide_semantics::env::taken_if(e, p.convert),
    ) is None);
    assert(opentide_semantics::test::converted(None, u, bracket) == Some((u, bracket)));
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Exact, t) == t);
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Exact, "["@) == "["@);
    assert(opentide_semantics::test::on_texts(
        e,
        own,
        means::Op::Prefix,
        opentide_semantics::words::Case::Exact,
        t,
        "["@,
    ) == opentide_semantics::test::said(opentide_semantics::text::starts(t, "["@)));
    assert(opentide_semantics::test::compare(e, own, p, u, bracket)
        == opentide_semantics::test::on_texts(
        e,
        own,
        means::Op::Prefix,
        opentide_semantics::words::Case::Exact,
        t,
        "["@,
    ));
}

/// The test of the text of a value is [`bracketed`].
proof fn lemma_opens(e: Env, own: Map<Text, Text>, v: Value)
    ensures
        one_meets(
            e,
            own,
            means::Op::Prefix,
            opentide_semantics::words::Case::Exact,
            written_value(v),
            seq![Value::Str("["@)],
        ) == bracketed(v),
{
    let u = written_value(v);
    let values = seq![Value::Str("["@)];
    let p = crate::told::plain(means::Op::Prefix, opentide_semantics::words::Case::Exact);
    assert(values[0] == Value::Str("["@));
    assert(one(u) == u) by {
        reveal_with_fuel(one, 2);
    }
    assert(opentide_semantics::value::listed(u) =~= seq![u]);
    assert(opentide_semantics::value::listed(one(u))[0] == u);
    if v is Missing {
        assert(!(opentide_semantics::test::compare(e, own, p, u, values[0]) is True));
    } else {
        lemma_bracket(e, own, json_text(shown(v)));
    }
}

// ---- A key with a null
/// What `entries` gives of a value: a map's keys as maps of one key.
pub open spec fn entries_said(v: Value) -> Value {
    match v {
        Value::Map(r) => Value::List(r.map_values(|x: (Text, Value)| Value::Map(seq![x]))),
        _ => Value::Missing,
    }
}

/// `to_json` of an object of one member, a key with a null.
pub open spec fn null_member(name: Text) -> Text {
    seq!['{'] + quoted(name) + seq![':'] + "null"@ + seq!['}']
}

/// Whether an object has a key with a value that is written `null`.
pub open spec fn key_null(above: Value, name: Text) -> bool {
    above matches Value::Map(r) && exists|i: int|
        0 <= i < r.len() && (#[trigger] r[i]).0 == name && json_text(shown(r[i].1)) == "null"@
}

/// The text of an object of one member.
proof fn lemma_one_member(x: (Text, Value))
    ensures
        written_value(Value::Map(seq![x])) == Value::Str(
            seq!['{'] + quoted(x.0) + seq![':'] + json_text(shown(x.1)) + seq!['}'],
        ),
{
    let made = shown(Value::Map(seq![x]));
    let items = made->Object_0;
    assert(made is Object);
    assert(items =~= seq![(x.0, shown(x.1))]);
    let texts = member_texts(items);
    assert(texts =~= seq![quoted(x.0) + seq![':'] + json_text(shown(x.1))]);
    assert(opentide_semantics::text::joined(texts, seq![',']) == texts[0]) by {
        reveal_with_fuel(opentide_semantics::text::joined, 2);
    }
    assert(json_text(made) =~= seq!['{'] + quoted(x.0) + seq![':'] + json_text(shown(x.1)) + seq![
        '}',
    ]);
}

/// A quoted text and what follows it say which text it is and what follows.
proof fn lemma_quoted_apart(k: Text, a: Text, name: Text, b: Text)
    requires
        quoted(k) + a == quoted(name) + b,
    ensures
        k == name,
        a == b,
{
    hide(escaped);
    lemma_quoted(k, a);
    lemma_quoted(name, b);
    let body_k = k.map_values(|c: char| escaped(c)).flatten() + seq!['"'] + a;
    let body_n = name.map_values(|c: char| escaped(c)).flatten() + seq!['"'] + b;
    assert((seq!['"'] + body_k).drop_first() =~= body_k);
    assert((seq!['"'] + body_n).drop_first() =~= body_n);
    assert(body_k == body_n);
}

/// Two such texts are one where the key and what is written for the value are.
proof fn lemma_member_alike(k: Text, value: Text, name: Text)
    ensures
        seq!['{'] + quoted(k) + seq![':'] + value + seq!['}'] == null_member(name) <==> k == name
            && value == "null"@,
{
    hide(quoted);
    let x = seq!['{'] + quoted(k) + seq![':'] + value + seq!['}'];
    let y = null_member(name);
    if x == y {
        let a = seq![':'] + value + seq!['}'];
        let b = seq![':'] + "null"@ + seq!['}'];
        assert(x.drop_first() =~= quoted(k) + a);
        assert(y.drop_first() =~= quoted(name) + b);
        lemma_quoted_apart(k, a, name, b);
        assert(a.drop_first().drop_last() =~= value);
        assert(b.drop_first().drop_last() =~= "null"@);
    }
}

/// Whether `index_of` finds the text of a key with a null among the entries.
pub open spec fn key_found(above: Value, name: Text) -> bool {
    !(position_of(
        listed(over_each(entries_said(above), |x: Value| written_value(x))),
        Value::Str(null_member(name)),
        0,
    ) is Missing)
}

/// It finds one only where there is one, and in an object whose members a whole number
/// counts wherever there is one: `index_of` is `missing` beyond that.
pub proof fn lemma_key_found(above: Value, name: Text)
    ensures
        key_found(above, name) ==> key_null(above, name),
        key_null(above, name) && (above matches Value::Map(r) && fits(r.len() as int))
            ==> key_found(above, name),
{
    let f = |x: Value| written_value(x);
    let made = listed(over_each(entries_said(above), f));
    let want = Value::Str(null_member(name));
    match above {
        Value::Map(r) => {
            let items = r.map_values(|x: (Text, Value)| Value::Map(seq![x]));
            let all = items.map_values(f);
            assert(listed(Value::List(items)) == items);
            assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Missing) by {}
            assert(present(all) =~= all) by {
                lemma_none_missing(all);
            }
            assert(made == all);
            lemma_found_match(made, want, 0);
            if fits(r.len() as int) {
                lemma_position(made, want, 0);
            }
            assert forall|i: int| 0 <= i < r.len() implies (key(#[trigger] made[i]) == key(want)
                <==> (r[i].0 == name && json_text(shown(r[i].1)) == "null"@)) by {
                assert(made[i] == written_value(Value::Map(seq![r[i]])));
                lemma_one_member(r[i]);
                lemma_member_alike(r[i].0, json_text(shown(r[i].1)), name);
            }
            if key_null(above, name) && fits(r.len() as int) {
                let i = choose|i: int|
                    0 <= i < r.len() && (#[trigger] r[i]).0 == name && json_text(shown(r[i].1))
                        == "null"@;
                assert(key(made[i]) == key(want));
            }
            if exists|i: int| 0 <= i < made.len() && key(#[trigger] made[i]) == key(want) {
                let i = choose|i: int| 0 <= i < made.len() && key(#[trigger] made[i]) == key(want);
                assert(r[i].0 == name);
            }
        },
        _ => {
            assert(made =~= seq![Value::Missing]);
            reveal_with_fuel(position_of, 2);
            assert(key(Value::Missing) != key(want));
        },
    }
}

proof fn lemma_none_missing(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is Missing),
    ensures
        present(values) == values,
    decreases values.len(),
{
    reveal(Seq::filter);
    if values.len() > 0 {
        let front = values.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies !((#[trigger] front[i]) is Missing) by {
            assert(front[i] == values[i]);
        }
        lemma_none_missing(front);
        assert(present(values) =~= values);
    } else {
        assert(present(values) =~= values);
    }
}

/// A place is that of a value that is the one looked for.
proof fn lemma_found_match(items: Seq<Value>, v: Value, i: nat)
    ensures
        !(position_of(items, v, i) is Missing) ==> exists|k: int|
            i <= k < items.len() && key(#[trigger] items[k]) == key(v),
    decreases items.len() - i,
{
    if i < items.len() {
        lemma_found_match(items, v, i + 1);
        if key(items[i as int]) != key(v) {
            assert(position_of(items, v, i) == position_of(items, v, i + 1));
        }
    }
}

/// `position_of` is `missing` exactly where no value from `i` on is the one looked for.
proof fn lemma_position(items: Seq<Value>, v: Value, i: nat)
    requires
        fits(items.len() as int),
    ensures
        position_of(items, v, i) is Missing <==> forall|k: int|
            i <= k < items.len() ==> key(#[trigger] items[k]) != key(v),
    decreases items.len() - i,
{
    if i < items.len() {
        lemma_position(items, v, i + 1);
        assert(fits(i as int));
        if key(items[i as int]) == key(v) {
            assert(position_of(items, v, i) == int_value(i as int));
        } else {
            assert(position_of(items, v, i) == position_of(items, v, i + 1));
        }
    }
}

/// An element of a list function is worth the element.
pub proof fn lemma_element_worth(w: World, r: Term, name: Text, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Element(name),
        at.elements.contains_key(name),
        at.elements[name] == v,
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_plain_gives(w, x, at, v);
    }
}

/// `entries` as it is written.
pub proof fn lemma_entries_made(r: Term, of: Term)
    requires
        r.formal() == call_json("entries"@, each(seq![of])),
    ensures
        made_call(r, means::Function::Entries, seq![of]),
{
    let args = each(seq![of]);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Entries
        && crate::made::terms_say(args, xs)) by {
        lemma_calls("entries"@, args);
        let deep = lemma_called(r.formal(), "entries"@, args, x);
        let f = x->Call_0;
        assert(crate::made::says_function(r.formal(), f)) by {
            reveal(crate::made::says_function);
        }
        reveal(crate::made::says_function);
        reveal(form::function_form);
        reveal_strlit("entries");
        reveal_strlit("call");
        assert(f == means::Function::Entries);
    }
}

/// `entries` is worth the keys of a map, each alone.
pub proof fn lemma_entries_term(w: World, r: Term, of: Term, at: Scope, v: Value)
    requires
        r.formal() == call_json("entries"@, each(seq![of])),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, entries_said(v)),
{
    lemma_entries_made(r, of);
    assert(comes_out(w.env, means::Function::Entries, seq![v], entries_said(v))) by {
        assert forall|inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>|
         #[trigger]
            call(w.env, means::Function::Entries, seq![v], false, inner) == Ok::<Value, Stop>(
                entries_said(v),
            ) by {
            reveal(call);
            reveal(function);
            assert(seq![v][0] == v);
        }
    }
    lemma_call_worth(w, r, means::Function::Entries, seq![of], at, seq![v], entries_said(v));
}

/// `index_of` as it is written.
proof fn lemma_index_made(r: Term, list: Term, what: Term)
    requires
        r.formal() == call_json("index_of"@, each(seq![list, what])),
    ensures
        made_call(r, means::Function::IndexOf, seq![list, what]),
{
    let args = each(seq![list, what]);
    assert(bare("index_of"@) == Some(means::Function::IndexOf)) by {
        reveal_strlit("index_of");
        reveal_strlit("least");
        reveal_strlit("slice");
        reveal_strlit("list_sort");
        reveal_strlit("list_distinct");
        reveal_strlit("list_concat");
        reveal_strlit("list_zip");
        reveal_strlit("split");
        reveal_strlit("join");
        reveal_strlit("size");
        reveal_strlit("list");
        reveal_strlit("get");
        reveal_strlit("concat");
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::IndexOf
        && crate::made::terms_say(args, xs)) by {
        lemma_calls("index_of"@, args);
        let deep = lemma_called(r.formal(), "index_of"@, args, x);
        let f = x->Call_0;
        assert(crate::made::says_function(r.formal(), f)) by {
            reveal(crate::made::says_function);
        }
        lemma_bare("index_of"@, args, f);
    }
}

proof fn lemma_index_comes(e: Env, v: Value, x: Value)
    requires
        !(v is Str),
        x is Str,
    ensures
        comes_out(e, means::Function::IndexOf, seq![v, x], position_of(listed(v), x, 0)),
{
    hide(position_of);
    if v is Missing {
        lemma_missing_has_no_text(x);
    }
    let values = seq![v, x];
    let u = position_of(listed(v), x, 0);
    assert(v is Missing ==> some_missing(values) && u == Value::Missing) by {
        assert(values[0] == v);
    }
    assert(!(v is Missing) ==> !some_missing(values)) by {
        assert(values[0] == v && values[1] == x);
    }
    assert forall|inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>| #[trigger]
        call(e, means::Function::IndexOf, values, false, inner) == Ok::<Value, Stop>(u) by {
        reveal(call);
        reveal(function);
        assert(values[0] == v && values[1] == x);
    }
}

proof fn lemma_missing_has_no_text(x: Value)
    requires
        x is Str,
    ensures
        position_of(listed(Value::Missing), x, 0) == Value::Missing,
{
    reveal_with_fuel(position_of, 2);
    assert(listed(Value::Missing) =~= seq![Value::Missing]);
    assert(key(Value::Missing) != key(x)) by {
        reveal_with_fuel(key, 2);
    }
}

/// `index_of` of a list is the first place of a value.
pub proof fn lemma_index_term(
    w: World,
    r: Term,
    list: Term,
    what: Term,
    at: Scope,
    v: Value,
    x: Value,
)
    requires
        r.formal() == call_json("index_of"@, each(seq![list, what])),
        worth(w, list, at, v),
        worth(w, what, at, x),
        !(v is Str),
        x is Str,
    ensures
        worth(w, r, at, position_of(listed(v), x, 0)),
{
    lemma_index_made(r, list, what);
    lemma_index_comes(w.env, v, x);
    lemma_call_worth(
        w,
        r,
        means::Function::IndexOf,
        seq![list, what],
        at,
        seq![v, x],
        position_of(listed(v), x, 0),
    );
}

// ---- The test of an empty text
/// Whether `= ""` holds of a value: of an empty text, and of a list that holds one.
pub open spec fn blank_said(w: World, v: Value) -> bool {
    one_meets(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        opentide_semantics::words::Case::Exact,
        v,
        seq![Value::Str(Seq::empty())],
    )
}

/// Of a value that is no list, that is of an empty text alone.
pub proof fn lemma_blank_said(w: World, v: Value)
    requires
        !(v is List),
    ensures
        blank_said(w, v) == (v == Value::Str(Seq::empty())),
{
    let values = seq![Value::Str(Seq::empty())];
    let p = crate::told::plain(means::Op::Eq, opentide_semantics::words::Case::Exact);
    reveal_with_fuel(one, 2);
    assert(opentide_semantics::value::listed(one(v)) =~= seq![v]);
    assert(opentide_semantics::test::compare(w.env, w.module.tokenizers, p, v, values[0]) is True
        == (v == Value::Str(Seq::empty()))) by {
        lemma_compare_blank(w.env, w.module.tokenizers, v);
    }
    assert(blank_said(w, v) == (v == Value::Str(Seq::empty()))) by {
        let all = seq![v];
        if v == Value::Str(Seq::empty()) {
            assert(all[0] == v);
        }
    }
}

proof fn lemma_compare_blank(e: Env, own: Map<Text, Text>, v: Value)
    requires
        !(v is List),
    ensures
        opentide_semantics::test::compare(
            e,
            own,
            crate::told::plain(means::Op::Eq, opentide_semantics::words::Case::Exact),
            v,
            Value::Str(Seq::empty()),
        ) is True <==> v == Value::Str(Seq::empty()),
{
    if v is Missing || v is Str {
        lemma_equal_text(e, own, v, Seq::empty());
    } else {
        let p = crate::told::plain(means::Op::Eq, opentide_semantics::words::Case::Exact);
        reveal_with_fuel(one, 2);
        reveal_with_fuel(key, 2);
        assert(taken(e, p.case) == opentide_semantics::words::Case::Exact);
        assert(opentide_semantics::test::conversion(
            p.op,
            opentide_semantics::env::taken_if(e, p.convert),
        ) is None);
    }
}

/// The test of a value for an empty text.
pub proof fn lemma_blank_test(w: World, r: Predicate, value: Term, empty: Term, at: Scope, v: Value)
    requires
        forall|q: means::Predicate| #[trigger]
            says_predicate(r.formal(), q) ==> tests(q, value, Op::Eq(None), seq![empty]),
        worth(w, value, at, v),
        worth(w, empty, at, Value::Str(Seq::empty())),
    ensures
        true_when(w, r, at, blank_said(w, v)),
{
    let values = seq![Value::Str(Seq::empty())];
    let given = seq![empty];
    Reads::lemma_reads(Case::Exact);
    assert forall|q: means::Predicate| #[trigger] says_predicate(r.formal(), q) implies tells(
        w,
        q,
        at,
        blank_said(w, v),
    ) by {
        assert(tests(q, value, Op::Eq(None), given));
        assert forall|i: int| 0 <= i < given.len() implies worth(
            w,
            #[trigger] given[i],
            at,
            values[i],
        ) && !(values[i] is List) by {}
        lemma_tests_tell(w, q, value, Op::Eq(None), given, at, v, values);
        let t = q->Test_0;
        assert(t.op is Eq);
        assert(taken(w.env, t.case) == opentide_semantics::words::Case::Exact);
    }
}

/// The text of a list opens with `[`.
pub proof fn lemma_list_bracketed(v: Value)
    requires
        v is List,
    ensures
        bracketed(v),
{
    let j = shown(v);
    assert(j is List);
    assert(json_text(j).len() > 0 && json_text(j)[0] == '[');
}

// ---- The predicate that finds a key with a null
/// The text of a null member, as it is put together.
proof fn lemma_null_together(name: Text)
    ensures
        together(
            seq![Value::Str("{"@), Value::Str(quoted(name)), Value::Str(":null}"@)],
            Seq::empty(),
        ) == Value::Str(null_member(name)),
{
    let values = seq![Value::Str("{"@), Value::Str(quoted(name)), Value::Str(":null}"@)];
    let texts = seq!["{"@, quoted(name), ":null}"@];
    reveal_strlit("{");
    reveal_strlit(":null}");
    reveal_strlit("null");
    assert(all_texts(values) == Some(texts)) by {
        lemma_three_texts(values, texts);
    }
    assert(joined(texts, Seq::empty()) =~= null_member(name)) by {
        reveal_with_fuel(joined, 4);
        assert(texts.drop_first() =~= seq![quoted(name), ":null}"@]);
        assert(texts.drop_last() =~= seq!["{"@, quoted(name)]);
        assert(texts.drop_last().drop_last() =~= seq!["{"@]);
    }
}

proof fn lemma_three_texts(values: Seq<Value>, texts: Seq<Text>)
    requires
        values.len() == 3,
        texts.len() == 3,
        forall|i: int| 0 <= i < 3 ==> #[trigger] values[i] == Value::Str(texts[i]),
    ensures
        all_texts(values) == Some(texts),
{
    lemma_all_texts(values);
    assert forall|i: int| 0 <= i < 3 implies as_text(#[trigger] values[i]) == Some(texts[i]) by {
        reveal_with_fuel(one, 2);
    }
    match all_texts(values) {
        Some(of) => {
            assert forall|i: int| 0 <= i < 3 implies of[i] == texts[i] by {
                assert(as_text(values[i]) == Some(texts[i]));
            }
            assert(of =~= texts);
        },
        None => {
            let i = choose|i: int| 0 <= i < values.len() && as_text(#[trigger] values[i]) is None;
            assert(as_text(values[i]) == Some(texts[i]));
        },
    }
}

/// `present(index_of(list_map(entries(above), to_json(member)), concat("{", to_json(name),
/// ":null}")))` holds of a key with a null, in an object whose members a whole number
/// counts, and of nothing else ([`lemma_key_found`]). `listed_entries` is the `list_map`,
/// `null` the `concat`.
pub proof fn lemma_key_there(
    w: World,
    r: Predicate,
    place: Term,
    listed_entries: Term,
    entries: Term,
    make: Term,
    null: Term,
    member: Text,
    at: Scope,
    above: Value,
    name: Text,
)
    requires
        worth(w, entries, at, entries_said(above)),
        is_mapped(listed_entries, entries, member, make),
        forall|x: Value|
            #![trigger at.element(0, member, x)]
            worth(w, make, at.element(0, member, x), written_value(x)),
        worth(
            w,
            null,
            at,
            together(
                seq![Value::Str("{"@), Value::Str(quoted(name)), Value::Str(":null}"@)],
                Seq::empty(),
            ),
        ),
        place.formal() == call_json("index_of"@, each(seq![listed_entries, null])),
        forall|p: means::Predicate| #[trigger]
            says_predicate(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(place.formal(), x) && empty == means::Choice::Set(false)),
    ensures
        true_when(w, r, at, key_found(above, name)),
{
    let f = |x: Value| written_value(x);
    let v = entries_said(above);
    let made = over_each(v, f);
    let want = Value::Str(null_member(name));
    assert forall|i: int| !(v is Missing) && 0 <= i < listed(v).len() implies worth(
        w,
        make,
        at.element(0, member, #[trigger] listed(v)[i]),
        f(listed(v)[i]),
    ) by {}
    lemma_mapped_worth(w, listed_entries, entries, member, make, at, v, f);
    lemma_null_together(name);
    assert(!(made is Str));
    lemma_index_term(w, place, listed_entries, null, at, made, want);
    let found = position_of(listed(made), want, 0);
    lemma_found(listed(made), want, 0);
    assert(there(found) == key_found(above, name));
    assert forall|p: means::Predicate| #[trigger] says_predicate(r.formal(), p) implies tells(
        w,
        p,
        at,
        key_found(above, name),
    ) by {
        let x = p->Present_0;
        assert(gives(w, x, at, found));
        lemma_present_tells(w, x, at, found);
    }
}

/// A place is a whole number or nothing, never a list.
proof fn lemma_found(items: Seq<Value>, v: Value, i: nat)
    ensures
        !(position_of(items, v, i) is List),
    decreases items.len() - i,
{
    if i < items.len() {
        lemma_found(items, v, i + 1);
    }
}

/// Where a member has no value, the predicate holds exactly where the object has its key:
/// so where no value is read under a name, a null is there or no member.
pub proof fn lemma_key_null_missing(above: Value, name: Text)
    ensures
        above matches Value::Map(of) ==> (value_at(of, name) is Missing ==> (key_null(above, name)
            <== holds(of, name))),
        key_null(above, name) ==> (above matches Value::Map(of) && holds(of, name)),
{
    if let Value::Map(of) = above {
        lemma_placed(of, name);
        if holds(of, name) && value_at(of, name) is Missing {
            let i = place(of, name);
            assert(of[i].0 == name);
            assert(json_text(shown(of[i].1)) == "null"@) by {
                reveal_with_fuel(shown, 1);
                reveal_with_fuel(json_text, 1);
            }
        }
    }
}

/// Where a name is placed, and that every member's name is.
proof fn lemma_placed(of: Record, name: Text)
    ensures
        holds(of, name) ==> 0 <= place(of, name) < of.len() && of[place(of, name)].0 == name,
        !holds(of, name) ==> forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != name,
    decreases of.len(),
{
    if of.len() > 0 {
        let front = of.drop_last();
        lemma_placed(front, name);
        if of.last().0 != name && !holds(of, name) {
            assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 != name by {
                if i < front.len() {
                    assert(front[i] == of[i]);
                }
            }
        }
    }
}

} // verus!
