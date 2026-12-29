//! What the proof of a call rests on: the terms a box is given, and what a box
//! of a call gives.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::canonical::get;
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::case_proof::first_known;
use super::expr::{Lower, Stands};
use super::expr_proof::lemma_bare_plain;
use super::fits::{
    all_proved, bare, calls, cols_of, covered, everywhere, fits, gives_box, gives_expr, keeps,
    proved, shaped, steady, typed, waits, written_only,
};
use super::fits_call::{
    agrees_call_types, agrees_calls, box_row, boxed_gives, call_pending, pending_name,
    plain_box_row, row_for,
};
use super::meaning::{self, Asked};
use super::texts_proof::{lemma_call_value, lemma_part};
use super::value::{Ty, Val};
use crate::fill::{Hole, has, number};
use crate::form::{Argument, Boxed, Term, Value as _};
use crate::made::{argument_says, box_name, box_says, lemma_absent, plainly, says_term};
use crate::told::filled::{elsewhere, stays_worth};
use crate::told::{asks, gives, lemma_asks_worth, worth};
use crate::words::{Depends, OnFailure, Repeats};

verus! {

/// The type a profile's row names, in the language's words.
pub open spec fn read_ty(word: Text) -> Ty {
    if word == "boolean"@ {
        Ty::Bool
    } else if word == "integer"@ {
        Ty::Int
    } else if word == "long"@ || word == "unsigned_long"@ {
        Ty::Long
    } else if word == "double"@ {
        Ty::Double
    } else if word == "keyword"@ {
        Ty::Text
    } else if word == "date"@ {
        Ty::Time
    } else if word == "duration"@ {
        Ty::Span
    } else if word == "ip"@ {
        Ty::Ip
    } else if word == "version"@ {
        Ty::Version
    } else if word == "dense_vector"@ {
        Ty::Vector
    } else if word == "summary"@ {
        Ty::Summary
    } else {
        Ty::Unknown
    }
}

/// The marks that end the type of a row: `*` and `[]`.
pub(super) open spec fn is_mark(c: char) -> bool {
    c == '*' || c == '[' || c == ']'
}

/// What a row says it gives, without the marks of a list.
pub(super) open spec fn word_of(gives: Text) -> Text
    decreases gives.len(),
{
    if gives.len() > 0 && is_mark(gives[gives.len() - 1]) {
        word_of(gives.drop_last())
    } else {
        gives
    }
}

/// Whether what a row says it gives is a list: it ends in `[]`.
pub(super) open spec fn gives_list(gives: Text) -> bool {
    gives.len() >= 2 && gives[gives.len() - 2] == '[' && gives[gives.len() - 1] == ']'
}

/// Whether what a row says it gives may be a list: it ends in `*` or `]`.
pub(super) open spec fn gives_maybe_list(gives: Text) -> bool {
    gives.len() > 0 && (gives[gives.len() - 1] == '*' || gives[gives.len() - 1] == ']')
}

/// Dropping marks that the end of a text has, one at a time, ends in its word.
pub(super) proof fn lemma_word_of_cut(gives: Text, n: int)
    requires
        0 < n <= gives.len(),
        is_mark(gives[n - 1]),
    ensures
        word_of(gives.take(n)) == word_of(gives.take(n - 1)),
{
    assert(gives.take(n).drop_last() =~= gives.take(n - 1));
}

/// The type of what a row gives over arguments of these types: its own, or for
/// `same`, that of the first argument that has one.
pub(super) open spec fn given_type(gives: Text, tys: Seq<Ty>) -> Ty {
    if word_of(gives) != "same"@ {
        read_ty(word_of(gives))
    } else {
        first_known(tys)
    }
}

/// The first type of some that is not `null` is that of a prefix that has one.
pub(super) proof fn lemma_first_known_prefix(types: Seq<Ty>, k: int)
    requires
        0 < k <= types.len(),
        !(first_known(types.take(k)) is Null),
    ensures
        first_known(types) == first_known(types.take(k)),
    decreases types.len(),
{
    if types.len() == k {
        assert(types.take(k) =~= types);
    } else {
        let d = types.drop_last();
        assert(d.take(k) =~= types.take(k));
        lemma_first_known_prefix(d, k);
    }
}

/// The types of some values.
pub(super) open spec fn types_of(of: Seq<Val>) -> Seq<Ty> {
    of.map_values(|v: Val| v.ty)
}

/// Whether a template has a hole for each of so many arguments, no more and no
/// fewer, or for the rest of them.
pub(super) open spec fn takes_every(t: formal::Json, n: nat) -> bool {
    (exists|hole: Hole| #[trigger] has(t, hole) && hole is Rest) || ((forall|hole: Hole| #[trigger]
        has(t, hole) ==> number(hole) <= n) && (n == 0 || exists|hole: Hole| #[trigger]
        has(t, hole) && number(hole) == n))
}

/// The functions that read more than their arguments: the event, and the time of
/// the run.
pub(super) open spec fn reads_event(name: Text) -> bool {
    name == "kql"@ || name == "qstr"@ || name == "tbucket"@
}

/// What a term that stands for an argument of a call is worth: the value of the
/// part of the query it is made of, which for `*` and a map of options is its
/// text as it is written.
pub(super) open spec fn gives_term(l: Lower<'_>, t: Term, of: Expr, stands: Stands) -> bool {
    &&& plainly(t.formal())
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, t, at, meaning::value(q, of))]
        fits(l, q, w, at) && (written_only(of) || (covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ))) ==> stays_worth(w, t, at, meaning::value(q, of))
}

/// A term is worth the same in a state that [`keeps`] what the contracts read.
pub(super) proof fn lemma_same_term(
    before: Lower<'_>,
    after: Lower<'_>,
    t: Term,
    of: Expr,
    stands: Stands,
)
    requires
        keeps(before, after),
        gives_term(after, t, of, stands),
    ensures
        gives_term(before, t, of, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, t, at, meaning::value(q, of))]
        fits(before, q, w, at) && (written_only(of) || (covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ))) implies stays_worth(w, t, at, meaning::value(q, of)) by {
        assert(fits(after, q, w, at));
    }
}

/// The terms of the arguments of a call, one for each, as `args` are written.
pub(super) open spec fn gives_terms(
    l: Lower<'_>,
    given: Seq<Term>,
    args: Seq<Expr>,
    stands: Stands,
) -> bool {
    &&& given.len() == args.len()
    &&& forall|i: int| 0 <= i < args.len() ==> gives_term(l, #[trigger] given[i], args[i], stands)
}

/// A box that the vendor answers by what its arguments are worth has what
/// `meaning` asks of it for a call of this name.
pub(super) proof fn lemma_boxed_gives(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    given: Seq<Term>,
    stands: Stands,
)
    requires
        gives_terms(l, given, args, stands),
        plainly(r.term.formal()),
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(r.term.formal(), x) ==> asks(x, meaning::upper(name), given),
    ensures
        gives_box(l, r, name, args, stands),
{
    assert forall|of: Expr, q: Asked, w: World, at: Scope|
        #![trigger calls(of, name, args), stays_worth(w, r.term, at, meaning::value(q, of))]
        calls(of, name, args) && fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ) && (of.says matches Says::Call(c) && meaning::value(q, of) == meaning::call_box(
            q,
            c,
            meaning::values_to(q, of, args.len()),
        )) implies stays_worth(w, r.term, at, meaning::value(q, of)) by {
        match of.says {
            Says::Call(c) => {
                let values = meaning::values_to(q, of, args.len());
                meaning::lemma_values_to(q, of, args.len());
                assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                    w,
                    r.term,
                    here,
                    meaning::value(q, of),
                ) by {
                    assert forall|x: opentide_semantics::module::Term| #[trigger]
                        says_term(r.term.formal(), x) implies gives(
                        w,
                        x,
                        here,
                        meaning::value(q, of),
                    ) by {
                        assert forall|i: int| 0 <= i < args.len() implies plainly(
                            (#[trigger] given[i]).formal(),
                        ) && worth(w, given[i], here, values[i]) by {
                            lemma_part(q, of, c, i, stands);
                            assert(gives_term(l, given[i], args[i], stands));
                            assert(values[i] == meaning::value_at(q, of, i));
                            assert(meaning::value_at(q, of, i) == meaning::value(q, c.args@[i]));
                            assert(stays_worth(w, given[i], at, meaning::value(q, args[i])));
                        }
                        lemma_asks_worth(w, x, meaning::upper(name), given, here, values);
                        assert(meaning::value(q, of) == meaning::call_box(q, c, values));
                        assert(meaning::call_box(q, c, values) == meaning::boxed(
                            q,
                            meaning::upper(c.name@),
                            values,
                        ));
                    }
                }
            },
            _ => {},
        }
    }
}

/// Whether an expression is this call.
pub(super) open spec fn is_call(of: Expr, c: Call) -> bool {
    of.says == Says::Call(c)
}

/// What a call of a function whose row is a box gives, for each expression that
/// writes it: the lowering of the function by its name, which is for the calls
/// that are not left out.
pub(super) proof fn lemma_call_gives(l: Lower<'_>, r: Val, c: Call, stands: Stands)
    requires
        all_proved(c.args@) && !pending_name(c.name@) && box_row(c.name@) ==> gives_scalars(
            l,
            r,
            c.name@,
            c.args@,
            stands,
        ),
    ensures
        forall|of: Expr| #[trigger]
            is_call(of, c) && proved(of) ==> gives_expr(l, r, of, stands) && bare(l, r, of, stands),
{
    assert forall|of: Expr| #[trigger] is_call(of, c) && proved(of) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        reveal_with_fuel(everywhere, 1);
        assert(!waits(of));
        assert(all_proved(c.args@));
        assert(calls_scalar(of, c.name@, c.args@));
    }
}

/// A call of a function by this name and these arguments, of a function of the
/// catalogue's scalars.
pub(super) open spec fn calls_scalar(of: Expr, name: Text, args: Seq<Expr>) -> bool {
    of.says matches Says::Call(c) && c.name@ == name && c.args@ == args && c.kind is Scalar
}

/// The value of such a call, and what it says as a condition.
pub(super) open spec fn gives_scalars(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
) -> bool {
    forall|of: Expr| #[trigger]
        calls_scalar(of, name, args) ==> gives_expr(l, r, of, stands) && bare(l, r, of, stands)
}

/// A box is no constant, no column and no predicate.
pub(super) proof fn lemma_box_shape(b: Boxed, made: Term)
    requires
        made.formal() == formal::Json::Object(b.says()),
    ensures
        get(made.formal(), "const"@) is None,
        get(made.formal(), "field"@) is None,
        get(made.formal(), "bool"@) is None,
{
    reveal_strlit("box");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("bool");
    let says = b.says();
    assert forall|i: int| 0 <= i < says.len() implies box_name((#[trigger] says[i]).0) by {}
    lemma_absent(says);
    assert(opentide_semantics::canonical::member(says, "const"@) is None);
    assert(opentide_semantics::canonical::member(says, "field"@) is None);
    assert(opentide_semantics::canonical::member(says, "bool"@) is None);
}

/// A box that reads its arguments alone and answers alike for the same ones is
/// what the vendor answers for them: it asks the call of these terms.
pub(super) proof fn lemma_plain_box(b: Boxed, made: Term, given: Seq<Term>)
    requires
        b.args@ == given.map_values(|t: Term| Argument::Of(t)),
        b.reads == Some(Depends::Args),
        b.same_answer == Some(Repeats::Always),
        b.on_failure == Some(OnFailure::Missing),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                b,
                call,
            )),
    ensures
        forall|x: means::Term| #[trigger] says_term(made.formal(), x) ==> asks(x, b.name@, given),
{
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies asks(
        x,
        b.name@,
        given,
    ) by {
        let call = x->Opaque_0;
        assert(box_says(b, call));
        assert forall|i: int|
            0 <= i < given.len() && plainly((#[trigger] given[i]).formal()) implies (
        call.args[i] matches means::Argument::Term(None, t) && says_term(given[i].formal(), t)) by {
            assert(b.args@[i] == Argument::Of(given[i]));
            assert(argument_says(b.args@[i], call.args[i]));
        }
    }
}

/// A call of a function that nothing of the meaning names is what the vendor
/// answers for its arguments.
pub(super) proof fn lemma_called_box(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        !pending_name(c.name@),
        c.name@.len() > 0,
        c.name@[0] != '?',
    ensures
        meaning::value(q, of) == meaning::call_box(q, c, meaning::values_to(q, of, c.args@.len())),
{
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// A call that is proved is of a type that is not `null`: that of a function that
/// is no [`pending_name`] is one the lowering says, or `Unknown`.
pub(super) proof fn lemma_call_not_null(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        proved(of),
    ensures
        !(meaning::type_of(cols, of) is Null),
{
    reveal_with_fuel(everywhere, 1);
    assert(!waits(of));
    assert(!pending_name(c.name@));
    reveal_with_fuel(meaning::type_of, 2);
    assert(c.name@ != "case"@);
}

/// What a call of a function whose row is a box gives, from what its box gives.
pub(super) proof fn lemma_scalar_box(
    l: Lower<'_>,
    made: Val,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
)
    requires
        plain_box_row(name) ==> gives_box(l, made, name, args, stands),
        plainly(made.term.formal()),
        get(made.term.formal(), "const"@) is None,
        get(made.term.formal(), "field"@) is None,
        get(made.term.formal(), "bool"@) is None,
        r.term == made.term,
        !pending_name(name),
        box_row(name),
        r.ty == read_ty(word_of(boxed_gives(row_for(name)->0))),
        r.one == (boxed_gives(row_for(name)->0).len() > 0 && !gives_maybe_list(
            boxed_gives(row_for(name)->0),
        )),
    ensures
        gives_scalars(l, r, name, args, stands),
{
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        match of.says {
            Says::Call(c) => {
                let cols = cols_of(l.env);
                reveal_with_fuel(everywhere, 1);
                reveal(agrees_call_types);
                reveal(agrees_calls);
                assert(!written_only(of));
                if l.aggs is None && typed(cols, of) {
                    assert(agrees_call_types(cols, of));
                    assert(shaped(cols, r, of));
                }
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
                    fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
                        q,
                        stands,
                        of,
                    ) implies {
                    &&& stays_worth(w, r.term, at, meaning::value(q, of))
                    &&& r.one ==> !(meaning::value(q, of) is List)
                } by {
                    assert(agrees_calls(of));
                    lemma_called_box(q, of, c);
                    assert(calls(of, name, args));
                }
                lemma_bare_plain(l, r, of, stands);
            },
            _ => {},
        }
    }
}

} // verus!
