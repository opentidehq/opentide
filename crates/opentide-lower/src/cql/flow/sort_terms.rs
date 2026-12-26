//! What the terms of a sort key have: the text of a value, its letters in one case, the
//! number it is, and whether it is there.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_missing};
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
use opentide_semantics::text::ascii_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction, Kind, OnFail, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::flow::{Says, asked, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::ways::in_letters;
#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Unknown, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, call_json, each, open_json, put_in, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Names;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, second, worth};

verus! {

/// Whether the option that a value writes is this word in an environment.
pub open spec fn picks<T: Word>(j: formal::Json, e: Env, v: T) -> bool {
    forall|c: means::Choice<T>| #[trigger] form::option::<T>(j) == Some(c) ==> taken(e, c) == v
}

/// A word is read as itself.
pub proof fn lemma_picks_word<T: Reads>(word: T)
    ensures
        forall|e: Env| #[trigger] picks::<T>(word.formal(), e, word),
{
    word.lemma_reads();
}

/// What a value that is one of two writes.
pub open spec fn either_json(why: Unknown, a: formal::Json, b: formal::Json) -> formal::Json {
    open_json(why, formal::Json::List(seq![a, b]))
}

/// Which of two an environment takes for a value nobody states.
pub open spec fn taken_of<T>(e: Env, id: Text, a: T, b: T) -> T {
    if second(e, id) {
        b
    } else {
        a
    }
}

/// One of two words is read as the one the environment takes.
pub proof fn lemma_picks_open<T: Reads>(why: Unknown, a: T, b: T)
    requires
        a.formal() is Str,
        b.formal() is Str,
    ensures
        forall|e: Env| #[trigger]
            picks::<T>(either_json(why, a.formal(), b.formal()), e, taken_of(e, why.name(), a, b)),
{
    let j = either_json(why, a.formal(), b.formal());
    assert forall|e: Env| #[trigger] picks::<T>(j, e, taken_of(e, why.name(), a, b)) by {
        assert forall|c: means::Choice<T>| #[trigger] form::option::<T>(j) == Some(c) implies taken(
            e,
            c,
        ) == taken_of(e, why.name(), a, b) by {
            lemma_open_option::<T>(why, a, b, c);
        }
    }
}

/// `cast` to a text or a real, with nothing but its type.
pub open spec fn cast_to(to: Kind) -> means::Function {
    means::Function::Cast {
        to,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// A value that is one already.
pub(in crate::cql) proof fn lemma_one_one(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_one(items[0]);
        }
    }
}

/// What the call gives of a value.
proof fn lemma_cast_call(e: Env, to: Kind, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        to is Str || to is Real,
    ensures
        call(e, cast_to(to), seq![v], false, inner) == Ok::<Value, Stop>(
            cast(v, to, None, Fraction::Cut),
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

/// `cast` with its type has the value of the type.
pub proof fn lemma_cast_worth(
    w: World,
    first: Term,
    made: Term,
    to: Kind,
    of: Term,
    at: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("cast"@, each(seq![of])),
        put_in(first.formal(), "to"@, to.formal(), made.formal()),
        to is Str || to is Real,
        worth(w, of, at, v),
    ensures
        worth(w, made, at, cast(v, to, None, Fraction::Cut)),
{
    let args = seq![of];
    let u = cast(v, to, None, Fraction::Cut);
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
        lemma_option(first.formal(), "cast"@, each(args), "to"@, to.formal(), made.formal());
        let deep = lemma_called(made.formal(), "cast"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        to.lemma_reads();
        reveal(form::function_form);
        reveal(form::cast_form);
        assert(f == cast_to(to));
        lemma_arguments_give(w, args, xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            seq![v],
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(u) by {
            lemma_cast_call(w.env, to, v, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![v], u);
    }
}

/// The text in one case, of the two a sort may take.
pub open spec fn folded(e: Env, id: Text, v: Value) -> Value {
    match v {
        Value::Str(s) => Value::Str(
            if second(e, id) {
                s.map_values(|c: char| ascii_lower(c))
            } else {
                unicode_lower(s, false)
            },
        ),
        _ => Value::Missing,
    }
}

/// What `lower` gives of a text in the case it takes.
proof fn lemma_lower_call(
    e: Env,
    case: means::Choice<Case>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        v is Str || v is Missing,
        taken(e, case) == Case::Ascii || taken(e, case) == Case::Simple,
    ensures
        call(e, means::Function::Lower { case }, seq![v], false, inner) == Ok::<Value, Stop>(
            match v {
                Value::Str(s) => Value::Str(
                    if taken(e, case) == Case::Ascii {
                        s.map_values(|c: char| ascii_lower(c))
                    } else {
                        unicode_lower(s, false)
                    },
                ),
                _ => Value::Missing,
            },
        ),
{
    reveal(call);
    reveal(function);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![v]);
    assert(own[0] == v);
    if v is Missing {
        assert(own[0] is Missing);
        assert(some_missing(own));
    }
}

/// `lower` in the case that folds the letters of a sort.
pub proof fn lemma_lower_worth(
    w: World,
    first: Term,
    made: Term,
    why: Unknown,
    case: formal::Json,
    of: Term,
    at: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("lower"@, each(seq![of])),
        case == open_json(
            why,
            formal::Json::List(seq![formal::Json::Str("simple"@), formal::Json::Str("ascii"@)]),
        ),
        put_in(first.formal(), "case"@, case, made.formal()),
        v is Str || v is Missing,
        worth(w, of, at, v),
    ensures
        worth(w, made, at, folded(w.env, why.name(), v)),
{
    let args = seq![of];
    let u = folded(w.env, why.name(), v);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        reveal_strlit("lower");
        reveal_strlit("case");
        reveal_strlit("call");
        reveal_strlit("args");
        reveal_strlit("lists");
        reveal_strlit("field");
        reveal_strlit("const");
        lemma_calls("lower"@, each(args));
        lemma_option(first.formal(), "lower"@, each(args), "case"@, case, made.formal());
        let deep = lemma_called(made.formal(), "lower"@, each(args), x);
        let f = x->Call_0;
        let xs = x->Call_1;
        reveal(form::function_form);
        reveal(form::lower_form);
        let c = f->Lower_case;
        Case::Simple.lemma_reads();
        Case::Ascii.lemma_reads();
        assert(Case::Simple.formal() == formal::Json::Str("simple"@));
        assert(Case::Ascii.formal() == formal::Json::Str("ascii"@));
        lemma_open_option::<Case>(why, Case::Simple, Case::Ascii, c);
        lemma_arguments_give(w, args, xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            seq![v],
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(u) by {
            lemma_lower_call(w.env, c, v, opentide_semantics::spelled::inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![v], u);
    }
}

/// `1` where a value is there, and nothing where it is not.
pub proof fn lemma_there_worth(
    w: World,
    made: Term,
    cases: Seq<(Predicate, Term)>,
    read: Term,
    at: Scope,
    v: Value,
)
    requires
        cases.len() == 1,
        worth(w, read, at, v),
        forall|p: means::Predicate| #[trigger]
            says(cases[0].0.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(read.formal(), x) && empty == means::Choice::Set(false)),
        forall|y: means::Term| #[trigger]
            says_term(cases[0].1.formal(), y) ==> y == means::Term::Const(Value::Int(1)),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && crate::made::cases_say(cases, ps) && other is None),
    ensures
        worth(
            w,
            made,
            at,
            if v is Missing || v == Value::List(Seq::empty()) {
                Value::Missing
            } else {
                Value::Int(1)
            },
        ),
{
    let u = if v is Missing || v == Value::List(Seq::empty()) {
        Value::Missing
    } else {
        Value::Int(1)
    };
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        let ps = x->Choose_0;
        let other = x->Choose_1;
        assert(says(cases[0].0.formal(), ps[0].0));
        assert(says_term(cases[0].1.formal(), ps[0].1));
        let p = ps[0].0;
        let inner = p->Present_0;
        assert(gives(w, inner, at, v));
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (
        opentide_semantics::meaning::term(w, x, here) matches Ok(t) && t == u) by {
            assert(alike(here.part(0), at));
            lemma_choose(w, ps, other, here);
            lemma_case(w, ps, here, 0);
            lemma_case(w, ps, here, 1);
            lemma_pred(w, p, here.part(0));
            lemma_const(w, Value::Int(1), here.part(0));
        }
    }
}

/// Whether a term has, of each row that fits the columns, what `f` makes of what
/// `says` says of it.
pub open spec fn reads_as(
    names: Names,
    query: Text,
    cols: Layout,
    t: Term,
    says: Says,
    f: spec_fn(Env, Value) -> Value,
) -> bool {
    forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) ==> worth(
            w,
            t,
            here,
            f(w.env, says(asked(ground(w), query, cols, here.row))),
        )
}

/// The text of a column in the letters a sort takes for the same.
pub proof fn lemma_text_term(
    names: Names,
    query: Text,
    cols: Layout,
    given: Term,
    says: Says,
    text_first: Term,
    text_made: Term,
    text: Term,
    lower_first: Term,
    lower_made: Term,
    why: Unknown,
    case: formal::Json,
    lowered: Term,
)
    requires
        worth_there(names, query, cols, given, says),
        text_first.formal() == call_json("cast"@, each(seq![given])),
        put_in(text_first.formal(), "to"@, Kind::Str.formal(), text_made.formal()),
        forall|x: means::Term| #[trigger]
            says_term(text.formal(), x) ==> says_term(text_made.formal(), x),
        lower_first.formal() == call_json("lower"@, each(seq![text])),
        why.name() == "cql:sort_case"@,
        case == either_json(why, formal::Json::Str("simple"@), formal::Json::Str("ascii"@)),
        put_in(lower_first.formal(), "case"@, case, lower_made.formal()),
        forall|x: means::Term| #[trigger]
            says_term(lowered.formal(), x) ==> says_term(lower_made.formal(), x),
    ensures
        reads_as(names, query, cols, lowered, says, |e: Env, v: Value| in_letters(e, v)),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        lowered,
        here,
        in_letters(w.env, says(asked(ground(w), query, cols, here.row))),
    ) by {
        let v = says(asked(ground(w), query, cols, here.row));
        assert(worth(w, given, here, v));
        let t = cast(v, Kind::Str, None, Fraction::Cut);
        lemma_cast_worth(w, text_first, text_made, Kind::Str, given, here, v);
        assert(worth(w, text, here, t));
        lemma_lower_worth(w, lower_first, lower_made, why, case, text, here, t);
    }
}

/// The number that a column is.
pub proof fn lemma_number_term(
    names: Names,
    query: Text,
    cols: Layout,
    given: Term,
    says: Says,
    first: Term,
    made: Term,
    number: Term,
)
    requires
        worth_there(names, query, cols, given, says),
        first.formal() == call_json("cast"@, each(seq![given])),
        put_in(first.formal(), "to"@, Kind::Real.formal(), made.formal()),
        forall|x: means::Term| #[trigger]
            says_term(number.formal(), x) ==> says_term(made.formal(), x),
    ensures
        reads_as(
            names,
            query,
            cols,
            number,
            says,
            |e: Env, v: Value| cast(v, Kind::Real, None, Fraction::Cut),
        ),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        number,
        here,
        cast(says(asked(ground(w), query, cols, here.row)), Kind::Real, None, Fraction::Cut),
    ) by {
        let v = says(asked(ground(w), query, cols, here.row));
        assert(worth(w, given, here, v));
        lemma_cast_worth(w, first, made, Kind::Real, given, here, v);
    }
}

/// Whether a column holds a value: one, or nothing.
pub proof fn lemma_there_term(
    names: Names,
    query: Text,
    cols: Layout,
    given: Term,
    says_of: Says,
    chosen: Term,
    cases: Seq<(Predicate, Term)>,
    there: Term,
)
    requires
        worth_there(names, query, cols, given, says_of),
        cases.len() == 1,
        forall|p: means::Predicate| #[trigger]
            says(cases[0].0.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(given.formal(), x) && empty == means::Choice::Set(false)),
        forall|y: means::Term| #[trigger]
            says_term(cases[0].1.formal(), y) ==> y == means::Term::Const(Value::Int(1)),
        forall|x: means::Term| #[trigger]
            says_term(chosen.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && crate::made::cases_say(cases, ps) && other is None),
        forall|x: means::Term| #[trigger]
            says_term(there.formal(), x) ==> says_term(chosen.formal(), x),
    ensures
        reads_as(
            names,
            query,
            cols,
            there,
            says_of,
            |e: Env, v: Value|
                if v is Missing || v == Value::List(Seq::empty()) {
                    Value::Missing
                } else {
                    Value::Int(1)
                },
        ),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        there,
        here,
        if says_of(asked(ground(w), query, cols, here.row)) is Missing || says_of(
            asked(ground(w), query, cols, here.row),
        ) == Value::List(Seq::empty()) {
            Value::Missing
        } else {
            Value::Int(1)
        },
    ) by {
        let v = says_of(asked(ground(w), query, cols, here.row));
        assert(worth(w, given, here, v));
        lemma_there_worth(w, chosen, cases, given, here, v);
    }
}

} // verus!
