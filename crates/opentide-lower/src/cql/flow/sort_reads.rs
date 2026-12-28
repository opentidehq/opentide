//! What the terms of a sort key have of the rows that fit the columns.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::flow::{Says, asked, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, field, read};
#[cfg(verus_keep_ghost)]
use super::sort_terms::*;
#[cfg(verus_keep_ghost)]
use super::ways::{in_letters, number_key, tie};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Unknown, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Names;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
use vstd::prelude::*;

verus! {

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

/// Whether what is said of each row that fits the columns is no list of one.
pub open spec fn settled_says(names: Names, query: Text, cols: Layout, says: Says) -> bool {
    forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) ==> {
            let v = says(asked(ground(w), query, cols, here.row));
            one(v) == v
        }
}

/// What stands in a column is no list of one.
pub proof fn lemma_settled_column(
    names: Names,
    query: Text,
    cols: Layout,
    column: Text,
    says: Says,
)
    requires
        forall|q: crate::cql::meaning::Asked| #[trigger] says(q) == read(q, column),
    ensures
        settled_says(names, query, cols, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies {
            let v = says(asked(ground(w), query, cols, here.row));
            one(v) == v
        } by {
        let q = asked(ground(w), query, cols, here.row);
        assert(says(q) == read(q, column));
        lemma_one_is_settled(opentide_semantics::value::column(Value::Map(q.row), column));
    }
}

/// What a field holds is no list of one.
pub proof fn lemma_settled_field(names: Names, query: Text, cols: Layout, name: Text, says: Says)
    requires
        forall|q: crate::cql::meaning::Asked| #[trigger] says(q) == field(q, name),
    ensures
        settled_says(names, query, cols, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies {
            let v = says(asked(ground(w), query, cols, here.row));
            one(v) == v
        } by {
        let q = asked(ground(w), query, cols, here.row);
        assert(says(q) == field(q, name));
        super::columns::lemma_field_one(q, name);
    }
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

/// What is no number goes on to its text: numbers are told apart before it.
pub proof fn lemma_tie_term(
    names: Names,
    query: Text,
    cols: Layout,
    says_of: Says,
    number: Term,
    one: Term,
    text: Term,
    chosen: Term,
    cases: Seq<(Predicate, Term)>,
    last: Term,
)
    requires
        reads_as(names, query, cols, number, says_of, |e: Env, v: Value| number_key(v)),
        forall|y: means::Term| #[trigger]
            says_term(one.formal(), y) ==> y == means::Term::Const(Value::Int(1)),
        reads_as(names, query, cols, text, says_of, |e: Env, v: Value| in_letters(e, v)),
        cases.len() == 1,
        cases[0].1 == one,
        forall|p: means::Predicate| #[trigger]
            says(cases[0].0.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(number.formal(), x) && empty == means::Choice::Set(false)),
        forall|x: means::Term| #[trigger]
            says_term(chosen.formal(), x) ==> (x matches means::Term::Choose(ps, rest)
                && crate::made::cases_say(cases, ps) && (rest matches Some(y) && says_term(
                text.formal(),
                *y,
            ))),
        forall|x: means::Term| #[trigger]
            says_term(last.formal(), x) ==> says_term(chosen.formal(), x),
    ensures
        reads_as(names, query, cols, last, says_of, |e: Env, v: Value| tie(e, v)),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        last,
        here,
        tie(w.env, says_of(asked(ground(w), query, cols, here.row))),
    ) by {
        let v = says_of(asked(ground(w), query, cols, here.row));
        let key = number_key(v);
        assert(worth(w, number, here, key));
        assert(worth(w, text, here, in_letters(w.env, v)));
        assert(worth(w, one, here, Value::Int(1))) by {
            assert forall|x: means::Term| #[trigger] says_term(one.formal(), x) implies gives(
                w,
                x,
                here,
                Value::Int(1),
            ) by {
                lemma_plain_gives(w, x, here, Value::Int(1));
            }
        }
        lemma_else_worth(
            w,
            chosen,
            cases,
            number,
            text,
            here,
            key,
            Value::Int(1),
            in_letters(w.env, v),
        );
    }
}

} // verus!
