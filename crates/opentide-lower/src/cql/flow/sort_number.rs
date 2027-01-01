//! What the terms of the number a value is have: the whole number it is, whether it
//! is a bool, and the two together.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::flow::{Says, asked, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::sort_reads::reads_as;
#[cfg(verus_keep_ghost)]
use super::sort_terms::lemma_one_one;
#[cfg(verus_keep_ghost)]
use super::ways::{number_key, real_key};
#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate, Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, call_json, each, put_in, says, says_function, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_known, lemma_tests_tell, lemma_text_worth, lemma_type_gives, one_meets,
    plain, tells, tests, true_when, type_said, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_missing, type_name};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_case, lemma_choose, lemma_const, lemma_pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction, Kind, OnFail};
use vstd::prelude::*;

verus! {

/// `cast` to a whole number that gives nothing where there is a fraction.
pub open spec fn exact_cast() -> means::Function {
    means::Function::Cast {
        to: Kind::Int,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(Fraction::Missing),
    }
}

/// What the call gives of a value.
proof fn lemma_exact_call(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, exact_cast(), seq![v], false, inner) == Ok::<Value, Stop>(
            cast(v, Kind::Int, None, Fraction::Missing),
        ),
{
    reveal(call);
    reveal(function);
    lemma_one_one(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
    if one(v) is Missing {
        assert(own[0] is Missing);
        assert(some_missing(own));
    }
}

/// The term of that cast has the value of the type.
pub proof fn lemma_exact_worth(
    w: World,
    first: Term,
    typed: Term,
    made: Term,
    of: Term,
    at: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("cast"@, each(seq![of])),
        put_in(first.formal(), "to"@, Kind::Int.formal(), typed.formal()),
        put_in(typed.formal(), "fraction"@, Fraction::Missing.formal(), made.formal()),
        worth(w, of, at, v),
    ensures
        worth(w, made, at, cast(v, Kind::Int, None, Fraction::Missing)),
{
    let args = seq![of];
    let u = cast(v, Kind::Int, None, Fraction::Missing);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        reveal_strlit("cast");
        reveal_strlit("to");
        reveal_strlit("on_fail");
        reveal_strlit("unit");
        reveal_strlit("fraction");
        reveal_strlit("call");
        reveal_strlit("args");
        reveal_strlit("lists");
        reveal_strlit("field");
        reveal_strlit("const");
        lemma_calls("cast"@, each(args));
        lemma_option(
            first.formal(),
            "cast"@,
            each(args),
            "to"@,
            Kind::Int.formal(),
            typed.formal(),
        );
        lemma_option(
            typed.formal(),
            "cast"@,
            each(args),
            "fraction"@,
            Fraction::Missing.formal(),
            made.formal(),
        );
        let deep = lemma_called(made.formal(), "cast"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        Kind::Int.lemma_reads();
        Fraction::Missing.lemma_reads();
        reveal(form::function_form);
        reveal(form::cast_form);
        assert(f == exact_cast());
        lemma_arguments_give(w, args, xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            seq![v],
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(u) by {
            lemma_exact_call(w.env, v, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![v], u);
    }
}

/// The type of a value is what `type_of` gives of it.
pub proof fn lemma_type_worth(w: World, made: Term, of: Term, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Call(f, xs, false)
                && crate::made::terms_say(each(seq![of]), xs) && says_function(
                call_json("type_of"@, each(seq![of])),
                f,
            )),
        worth(w, of, at, v),
    ensures
        worth(w, made, at, type_said(v)),
{
    let args = seq![of];
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        type_said(v),
    ) by {
        let f = x->Call_0;
        let xs = x->Call_1;
        lemma_known("type_of"@, each(args), f);
        lemma_arguments_give(w, args, xs, at, seq![v]);
        lemma_type_gives(w, xs, at, v);
    }
}

/// The names of the types that are not `bool`.
proof fn lemma_no_other_bool(v: Value)
    requires
        one(v) == v,
    ensures
        type_name(v) == "bool"@ <==> one(v) is Bool,
{
    reveal_strlit("bool");
    reveal_strlit("missing");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    assert("real"@[0] != "bool"@[0]);
    assert("time"@[0] != "bool"@[0]);
    assert("list"@[0] != "bool"@[0]);
}

/// The test of the type of a value with `bool` holds of bools alone.
pub proof fn lemma_is_bool(
    w: World,
    made: Predicate,
    kind: Term,
    name: Term,
    op: Op,
    at: Scope,
    v: Value,
)
    requires
        op == Op::Eq(None),
        forall|p: means::Predicate| #[trigger]
            says(made.formal(), p) ==> tests(p, kind, op, seq![name]),
        worth(w, kind, at, type_said(v)),
        worth(w, name, at, Value::Str("bool"@)),
        one(v) == v,
    ensures
        true_when(w, made, at, one(v) is Bool),
{
    lemma_no_other_bool(v);
    assert forall|p: means::Predicate| #[trigger] says(made.formal(), p) implies tells(
        w,
        p,
        at,
        one(v) is Bool,
    ) by {
        lemma_tests_tell(w, p, kind, op, seq![name], at, type_said(v), seq![Value::Str("bool"@)]);
        let t = p->Test_0;
        let case = opentide_semantics::env::taken(w.env, t.case);
        assert(case == Case::Exact);
        assert(one_meets(
            w.env,
            w.module.tokenizers,
            t.op,
            case,
            type_said(v),
            seq![Value::Str("bool"@)],
        ) == (one(v) is Bool)) by {
            lemma_type_meets(w.env, w.module.tokenizers, t.op, v);
        }
    }
}

/// The type of a value meets `bool` where it is one.
proof fn lemma_type_meets(e: Env, own: Map<Text, Text>, op: means::Op, v: Value)
    requires
        op is Eq,
        one(v) == v,
    ensures
        one_meets(e, own, op, Case::Exact, type_said(v), seq![Value::Str("bool"@)]) == (one(
            v,
        ) is Bool),
{
    lemma_no_other_bool(v);
    let of = opentide_semantics::value::listed(one(type_said(v)));
    let words = seq![Value::Str("bool"@)];
    let said = plain(op, Case::Exact);
    if v is Missing {
        assert(of =~= seq![Value::Missing]);
    } else {
        assert(of =~= seq![Value::Str(type_name(v))]);
    }
    if one(v) is Bool {
        lemma_same_text(e, own, op, "bool"@, "bool"@);
        assert(opentide_semantics::test::compare(e, own, said, of[0], words[0]) is True);
    }
    if one_meets(e, own, op, Case::Exact, type_said(v), words) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < of.len() && 0 <= j < words.len()
                && #[trigger] opentide_semantics::test::compare(
                e,
                own,
                said,
                of[i],
                words[j],
            ) is True;
        if !(v is Missing) {
            lemma_same_text(e, own, op, type_name(v), "bool"@);
        }
    }
}

/// Two texts are equal where they are the same text.
proof fn lemma_same_text(e: Env, own: Map<Text, Text>, op: means::Op, a: Text, b: Text)
    requires
        op is Eq,
    ensures
        opentide_semantics::test::compare(
            e,
            own,
            plain(op, Case::Exact),
            Value::Str(a),
            Value::Str(b),
        ) is True <==> a == b,
{
    reveal(opentide_semantics::test::compare);
}

/// The number a value is: what two cases and what is left give, in turn.
pub proof fn lemma_number_choice(
    names: Names,
    query: Text,
    cols: Layout,
    says_of: Says,
    boolean: Predicate,
    none: Term,
    there: Predicate,
    whole: Term,
    double: Term,
    chosen: Term,
    cases: Seq<(Predicate, Term)>,
    made: Term,
)
    requires
        forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) ==> true_when(
                w,
                boolean,
                here,
                one(says_of(asked(ground(w), query, cols, here.row))) is Bool,
            ),
        forall|y: means::Term| #[trigger]
            says_term(none.formal(), y) ==> y == means::Term::Const(Value::Missing),
        forall|p: means::Predicate| #[trigger]
            says(there.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                whole.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        reads_as(
            names,
            query,
            cols,
            whole,
            says_of,
            |e: Env, v: Value| cast(v, Kind::Int, None, Fraction::Missing),
        ),
        reads_as(
            names,
            query,
            cols,
            double,
            says_of,
            |e: Env, v: Value| cast(v, Kind::Real, None, Fraction::Cut),
        ),
        cases == seq![(boolean, none), (there, whole)],
        forall|x: means::Term| #[trigger]
            says_term(chosen.formal(), x) ==> (x matches means::Term::Choose(ps, rest)
                && crate::made::cases_say(cases, ps) && (rest matches Some(y) && says_term(
                double.formal(),
                *y,
            ))),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> says_term(chosen.formal(), x),
    ensures
        reads_as(names, query, cols, made, says_of, |e: Env, v: Value| number_key(v)),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        made,
        here,
        number_key(says_of(asked(ground(w), query, cols, here.row))),
    ) by {
        let v = says_of(asked(ground(w), query, cols, here.row));
        let u = number_key(v);
        let exact = cast(v, Kind::Int, None, Fraction::Missing);
        let near = cast(v, Kind::Real, None, Fraction::Cut);
        assert(worth(w, whole, here, exact));
        assert(worth(w, double, here, near));
        assert(true_when(w, boolean, here, one(v) is Bool));
        assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
            w,
            x,
            here,
            u,
        ) by {
            let ps = x->Choose_0;
            let rest = x->Choose_1;
            assert(says(cases[0].0.formal(), ps[0].0));
            assert(says(cases[1].0.formal(), ps[1].0));
            assert(says_term(cases[0].1.formal(), ps[0].1));
            assert(says_term(cases[1].1.formal(), ps[1].1));
            let first = ps[0].0;
            let second = ps[1].0;
            let inner = second->Present_0;
            let y = *(rest->Some_0);
            assert(tells(w, first, here, one(v) is Bool));
            assert(gives(w, inner, here, exact));
            assert(gives(w, ps[1].1, here, exact));
            assert(gives(w, y, here, near));
            reveal(gives);
            reveal(tells);
            assert forall|at: Scope| #[trigger] alike(at, here) implies (
            opentide_semantics::meaning::term(w, x, at) matches Ok(t) && t == u) by {
                assert(alike(at.part(0), here));
                assert(alike(at.part(1), here));
                assert(alike(at.part(ps.len()), here));
                lemma_choose(w, ps, rest, at);
                lemma_case(w, ps, at, 0);
                lemma_case(w, ps, at, 1);
                lemma_case(w, ps, at, 2);
                lemma_pred(w, second, at.part(1));
                lemma_const(w, Value::Missing, at.part(0));
            }
        }
    }
}

/// The double a value is: what one case and what is left give, in turn.
pub proof fn lemma_real_choice(
    names: Names,
    query: Text,
    cols: Layout,
    says_of: Says,
    boolean: Predicate,
    none: Term,
    double: Term,
    chosen: Term,
    cases: Seq<(Predicate, Term)>,
    made: Term,
)
    requires
        forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) ==> true_when(
                w,
                boolean,
                here,
                one(says_of(asked(ground(w), query, cols, here.row))) is Bool,
            ),
        forall|y: means::Term| #[trigger]
            says_term(none.formal(), y) ==> y == means::Term::Const(Value::Missing),
        reads_as(
            names,
            query,
            cols,
            double,
            says_of,
            |e: Env, v: Value| cast(v, Kind::Real, None, Fraction::Cut),
        ),
        cases == seq![(boolean, none)],
        forall|x: means::Term| #[trigger]
            says_term(chosen.formal(), x) ==> (x matches means::Term::Choose(ps, rest)
                && crate::made::cases_say(cases, ps) && (rest matches Some(y) && says_term(
                double.formal(),
                *y,
            ))),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> says_term(chosen.formal(), x),
    ensures
        reads_as(names, query, cols, made, says_of, |e: Env, v: Value| real_key(v)),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        made,
        here,
        real_key(says_of(asked(ground(w), query, cols, here.row))),
    ) by {
        let v = says_of(asked(ground(w), query, cols, here.row));
        let u = real_key(v);
        let near = cast(v, Kind::Real, None, Fraction::Cut);
        assert(worth(w, double, here, near));
        assert(true_when(w, boolean, here, one(v) is Bool));
        assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
            w,
            x,
            here,
            u,
        ) by {
            let ps = x->Choose_0;
            let rest = x->Choose_1;
            assert(says(cases[0].0.formal(), ps[0].0));
            assert(says_term(cases[0].1.formal(), ps[0].1));
            let first = ps[0].0;
            let y = *(rest->Some_0);
            assert(tells(w, first, here, one(v) is Bool));
            assert(gives(w, y, here, near));
            reveal(gives);
            reveal(tells);
            assert forall|at: Scope| #[trigger] alike(at, here) implies (
            opentide_semantics::meaning::term(w, x, at) matches Ok(t) && t == u) by {
                assert(alike(at.part(0), here));
                assert(alike(at.part(ps.len()), here));
                lemma_choose(w, ps, rest, at);
                lemma_case(w, ps, at, 0);
                lemma_case(w, ps, at, 1);
                lemma_const(w, Value::Missing, at.part(0));
            }
        }
    }
}

} // verus!
