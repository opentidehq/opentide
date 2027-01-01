//! What the proof of a call rests on: the terms a box is given, and what a box
//! of a call gives.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::canonical::get;
use opentide_semantics::env::Scope;
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::arithmetic::narrowed;
use super::case_proof::first_known;
use super::expr::{Lower, Stands};
use super::expr_proof::{lemma_as_value, lemma_as_value_here, lemma_bare_plain, lemma_same_state};
use super::fits::{
    all_proved, bare, calls, cols_of, column_in, const_of, covered, everywhere, filled_row, fits,
    gives_bare, gives_box, gives_call, gives_each, gives_expr, holds_values, keeps, negation_row,
    operators_answer, proved, rest_row, rows_hold, shaped, steady, typed, waits, whole_literal,
    written_only,
};
use super::fits_call::{
    after_row, agrees_call_types, agrees_calls, agrees_coded, agrees_nothing, agrees_rows,
    always_coded, box_row, boxed_gives, call_pending, cast_converts, cast_whole, code_type,
    coded_called, constant_called, constant_row, converts, dated_rows, furthest_called,
    makes_lists, narrows, never_one, nothing_called, pending_name, plain_box_row, plain_function,
    plain_operator, proved_name, row_agrees, row_called, row_for, row_of_operator, row_type,
    row_typed, takes_lists, test_called, typed_as_given,
};
use super::meaning::{self, Asked};
use super::once::{held_as, holding, lemma_held, once_name, premises};
use super::settled::{plain_items, settles};
use super::texts_proof::{function_names, lemma_call_value, lemma_part};
use super::value::{Ty, Val};
use super::widened::{scalar_number, widened_of};
use crate::fill::{Hole, expression_gives, has, hole_of, number};
use crate::form::{Argument, Boxed, Predicate, Term, Unknown, Value as _};
use crate::made::{
    argument_says, box_name, box_says, lemma_absent, plainly, says, says_term, term_opens,
};
use crate::profile::{EntrySays, Given, LowersSays};
use crate::told::filled::{
    elsewhere, held_name, kept as within, lemma_row_keys, lemma_row_truth, lemma_row_truth_kept,
    lemma_row_worth, lemma_row_worth_kept, may_bind, row_truth, row_value, stays_truth,
    stays_worth, tidy, tidy_test,
};
use crate::told::{answer, asks, gives, lemma_asks_worth, second, worth};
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

/// Whether a type is the one the meaning has for an expression: `*` and a map of options have
/// none, nor has an expression beside aggregates.
pub(super) open spec fn is_typed(l: Lower<'_>, ty: Ty, of: Expr) -> bool {
    l.aggs is None && !written_only(of) && typed(cols_of(l.env), of) ==> ty == meaning::type_of(
        cols_of(l.env),
        of,
    )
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
        all_proved(c.args@) && proved_name(c.name@, c.args@) ==> gives_scalars(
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

/// What a call gives is the same of the state that a step before it left.
pub(super) proof fn lemma_same_scalars(
    before: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
)
    requires
        keeps(before, after),
        gives_scalars(after, r, name, args, stands),
    ensures
        gives_scalars(before, r, name, args, stands),
{
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        before,
        r,
        of,
        stands,
    ) && bare(before, r, of, stands) by {
        lemma_same_state(before, after, r, of, stands);
        lemma_same_bare(before, after, r, of, stands);
    }
}

/// The same of what a condition takes of it.
#[verifier::spinoff_prover]
proof fn lemma_same_bare(before: Lower<'_>, after: Lower<'_>, r: Val, of: Expr, stands: Stands)
    requires
        keeps(before, after),
        bare(after, r, of, stands),
    ensures
        bare(before, r, of, stands),
{
    hide(covered);
    hide(steady);
    hide(meaning::value);
    reveal(bare);
    if !super::expr_proof::is_condition(of) {
        assert(super::fits::unwraps(after, r, of, stands));
        assert forall|p: Predicate, q: Asked, w: World, at: Scope|
            #![trigger stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of)))]
            get(r.term.formal(), "bool"@) == Some(p.formal()) && fits(before, q, w, at) && covered(
                q,
                stands.choosing,
                of,
            ) && steady(q, stands, of) implies stays_truth(
            w,
            p,
            at,
            meaning::as_truth(meaning::value(q, of)),
        ) by {
            assert(fits(after, q, w, at));
        }
        assert(super::fits::unwraps(before, r, of, stands));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger fits(before, q, w, at), meaning::value(q, of)]
            fits(before, q, w, at) && covered(q, stands.choosing, of) && steady(
                q,
                stands,
                of,
            ) implies super::fits::const_agrees(r.term.formal(), meaning::value(q, of)) by {
            assert(fits(after, q, w, at));
            // Names what the contract is told by.
            let named = stays_worth(w, r.term, at, meaning::value(q, of));
            assert(named || !named);
        }
    }
}

/// What is said of every call by this name is said of one of the catalogue's scalars.
pub(super) proof fn lemma_scalars_of(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
)
    requires
        super::fits::gives_call(l, r, name, args, stands),
        super::fits::gives_bare(l, r, name, args, stands),
    ensures
        gives_scalars(l, r, name, args, stands),
{
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        assert(super::fits::calls(of, name, args));
    }
}

/// What `MV_MIN` and `MV_MAX` choose between: the row over the list, where the values have an
/// order of their own, the engine asked for the function, or the one or the other by the
/// mapping.
pub(super) open spec fn furthest_from(
    list: Val,
    own: Option<Term>,
    boxed: Term,
    why: Option<Unknown>,
    body: Term,
) -> bool {
    ||| body == boxed
    ||| own == Some(body) && !(list.ty is Ip) && !(list.ty is Version) && !(list.ty is Unknown)
    ||| {
        &&& own is Some
        &&& why matches Some(u) && u.name() == super::fits::mapping_of(list) && forall|
            x: means::Term,
        | #[trigger]
            says_term(body.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                u,
                own->0.formal(),
                boxed.formal(),
            ))
        &&& list.ty is Unknown
    }
}

/// What the meaning makes of `MV_MIN` and `MV_MAX`.
#[verifier::spinoff_prover]
proof fn lemma_furthest_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        furthest_called(c.name@, c.args@.len()),
        !written_only(c.args@[0]),
    ensures
        meaning::values_to(q, of, 1) == seq![meaning::value(q, c.args@[0])],
        ({
            let v = meaning::value(q, c.args@[0]);
            let t = meaning::type_of(q.cols, c.args@[0]);
            !(t is Ip || t is Version || (t is Unknown && second(
                q.env,
                meaning::mapping_id(q, c.args@[0]),
            ))) ==> meaning::value(q, of) == meaning::held(
                meaning::by_row(q.env, q.own, q.now, "function"@, c.name@, seq![v]),
            )
        }),
{
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("case");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("mv_sum");
    reveal_strlit("coalesce");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("to_long");
    reveal_strlit("to_double");
    lemma_call_value(q, of, c);
    assert(meaning::values_to(q, of, 1) =~= seq![meaning::value(q, c.args@[0])]);
    assert(meaning::written(c, 0) == Some(c.args@[0]));
    reveal(meaning::called);
}

/// `MV_MIN` and `MV_MAX` are worth what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_furthest(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
    list: Val,
    copy: Seq<Val>,
    now: Seq<Val>,
    around: Seq<(String, Term)>,
    asked: Seq<Val>,
    own: Option<Term>,
    boxed: Term,
    why: Option<Unknown>,
    body: Term,
    r: Val,
)
    requires
        furthest_called(name, args.len()),
        plain_function(name),
        !written_only(args[0]),
        gives_expr(l, list, args[0], stands),
        copy.len() == 1,
        copy[0].term.formal() == list.term.formal(),
        held_as(copy, now, around),
        asked.len() == 1,
        asked[0].term.formal() == now[0].term.formal(),
        own matches Some(t) ==> row_worth_under(row_for(name)->0, now, t),
        forall|x: means::Term| #[trigger]
            says_term(boxed.formal(), x) ==> asks(
                x,
                meaning::upper(name),
                asked.map_values(|x: Val| x.term),
            ),
        furthest_from(list, own, boxed, why, body),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, around, at, kept, v) ==> stays_worth(w, r.term, at, v),
        r.ty == list.ty,
        r.one,
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
        get(r.term.formal(), "bool"@) is None,
    ensures
        gives_scalars(l, r, name, args, stands),
{
    let cols = cols_of(l.env);
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        assert(!written_only(of));
        if l.aggs is None && typed(cols, of) {
            lemma_typed_part(cols, of, c, 0);
            lemma_furthest_shaped(cols, r, of, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& !(meaning::value(q, of) is List)
        } by {
            lemma_furthest_at(
                l,
                of,
                c,
                stands,
                list,
                copy,
                now,
                around,
                asked,
                own,
                boxed,
                why,
                body,
                r,
                q,
                w,
                at,
            );
        }
        lemma_bare_plain(l, r, of, stands);
    }
}

/// What the question says of such a call: the engine's answer, and where the row gives it.
#[verifier::spinoff_prover]
proof fn lemma_furthest_told(
    l: Lower<'_>,
    of: Expr,
    c: Call,
    stands: Stands,
    list: Val,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
        furthest_called(c.name@, c.args@.len()),
        !written_only(c.args@[0]),
        gives_expr(l, list, c.args@[0], stands),
    ensures
        ({
            let v = meaning::value(q, c.args@[0]);
            let got = meaning::value(q, of);
            &&& stays_worth(w, list.term, at, v)
            &&& answer(w.env, meaning::upper(c.name@), seq![v]) == got
            &&& !(got is List)
            &&& !(list.ty is Ip || list.ty is Version || (list.ty is Unknown && second(
                w.env,
                super::fits::mapping_of(list),
            ))) ==> got == meaning::by_row(
                w.env,
                w.module.tokenizers,
                w.run.now,
                "function"@,
                c.name@,
                seq![v],
            )
        }),
{
    assert(super::fits::agrees_furthest_of(q, of) && typed(q.cols, of)) by {
        reveal_with_fuel(everywhere, 1);
        assert(super::fits::agrees_call(q, of));
    }
    reveal(super::fits::agrees_furthest_of);
    lemma_furthest_meant(q, of, c);
    lemma_part(q, of, c, 0, stands);
    lemma_typed_part(q.cols, of, c, 0);
    assert(list.ty is Unknown ==> super::fits::mapping_of(list) == meaning::mapping_id(
        q,
        c.args@[0],
    ));
}

/// What is chosen is worth the call's value under the elements that hold the list.
#[verifier::spinoff_prover]
proof fn lemma_furthest_held(
    name: Text,
    w: World,
    at: Scope,
    list: Val,
    copy: Seq<Val>,
    now: Seq<Val>,
    around: Seq<(String, Term)>,
    asked: Seq<Val>,
    own: Option<Term>,
    boxed: Term,
    why: Option<Unknown>,
    body: Term,
    v: Value,
    got: Value,
) -> (kept: Seq<Value>)
    requires
        plain_function(name),
        name == "mv_min"@ || name == "mv_max"@,
        admits(w.module, w.env),
        plainly(list.term.formal()),
        stays_worth(w, list.term, at, v),
        copy.len() == 1,
        copy[0].term.formal() == list.term.formal(),
        held_as(copy, now, around),
        asked.len() == 1,
        asked[0].term.formal() == now[0].term.formal(),
        own matches Some(t) ==> row_worth_under(row_for(name)->0, now, t),
        forall|x: means::Term| #[trigger]
            says_term(boxed.formal(), x) ==> asks(
                x,
                meaning::upper(name),
                asked.map_values(|x: Val| x.term),
            ),
        furthest_from(list, own, boxed, why, body),
        answer(w.env, meaning::upper(name), seq![v]) == got,
        !(list.ty is Ip || list.ty is Version || (list.ty is Unknown && second(
            w.env,
            super::fits::mapping_of(list),
        ))) ==> got == meaning::by_row(
            w.env,
            w.module.tokenizers,
            w.run.now,
            "function"@,
            name,
            seq![v],
        ),
    ensures
        premises(w, body, around, at, kept, got),
{
    assert(args_worth(w, seq![list], at, seq![v]));
    let kept = lemma_under_held(w, at, seq![list], copy, now, around, seq![v]);
    assert forall|here: Scope|
        #![trigger worth(w, body, here, got)]
        elsewhere(here, at) && holding(here, around, kept) implies worth(w, body, here, got) by {
        lemma_furthest_here(name, w, at, here, now, around, kept, asked, own, boxed, v, got);
        if list.ty is Unknown && body != boxed {
            super::lists_proof::lemma_open_worth(w, body, why->0, own->0, boxed, here, got);
        }
    }
    kept
}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_furthest_at(
    l: Lower<'_>,
    of: Expr,
    c: Call,
    stands: Stands,
    list: Val,
    copy: Seq<Val>,
    now: Seq<Val>,
    around: Seq<(String, Term)>,
    asked: Seq<Val>,
    own: Option<Term>,
    boxed: Term,
    why: Option<Unknown>,
    body: Term,
    r: Val,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
        furthest_called(c.name@, c.args@.len()),
        plain_function(c.name@),
        !written_only(c.args@[0]),
        gives_expr(l, list, c.args@[0], stands),
        copy.len() == 1,
        copy[0].term.formal() == list.term.formal(),
        held_as(copy, now, around),
        asked.len() == 1,
        asked[0].term.formal() == now[0].term.formal(),
        own matches Some(t) ==> row_worth_under(row_for(c.name@)->0, now, t),
        forall|x: means::Term| #[trigger]
            says_term(boxed.formal(), x) ==> asks(
                x,
                meaning::upper(c.name@),
                asked.map_values(|x: Val| x.term),
            ),
        furthest_from(list, own, boxed, why, body),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, around, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        !(meaning::value(q, of) is List),
{
    let v = meaning::value(q, c.args@[0]);
    let got = meaning::value(q, of);
    lemma_furthest_told(l, of, c, stands, list, q, w, at);
    let kept = lemma_furthest_held(
        c.name@,
        w,
        at,
        list,
        copy,
        now,
        around,
        asked,
        own,
        boxed,
        why,
        body,
        v,
        got,
    );
    assert(premises(w, body, around, at, kept, got));
}

/// What the row over the list and the engine are worth where the elements hold what is held.
#[verifier::spinoff_prover]
proof fn lemma_furthest_here(
    name: Text,
    w: World,
    at: Scope,
    here: Scope,
    now: Seq<Val>,
    around: Seq<(String, Term)>,
    kept: Seq<Value>,
    asked: Seq<Val>,
    own: Option<Term>,
    boxed: Term,
    v: Value,
    got: Value,
)
    requires
        plain_function(name),
        name == "mv_min"@ || name == "mv_max"@,
        admits(w.module, w.env),
        elsewhere(here, at),
        holding(here, around, kept),
        args_under(w, now, at, around, kept, seq![v]),
        asked.len() == 1,
        asked[0].term.formal() == now[0].term.formal(),
        own matches Some(t) ==> row_worth_under(row_for(name)->0, now, t),
        forall|x: means::Term| #[trigger]
            says_term(boxed.formal(), x) ==> asks(
                x,
                meaning::upper(name),
                asked.map_values(|x: Val| x.term),
            ),
        answer(w.env, meaning::upper(name), seq![v]) == got,
    ensures
        worth(w, boxed, here, got),
        own matches Some(t) ==> worth(
            w,
            t,
            here,
            meaning::by_row(w.env, w.module.tokenizers, w.run.now, "function"@, name, seq![v]),
        ),
{
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("contains");
    reveal_strlit("starts_with");
    reveal_strlit("ends_with");
    reveal_strlit("mv_contains");
    reveal_strlit("mv_intersects");
    reveal_strlit("cidr_match");
    let terms = asked.map_values(|x: Val| x.term);
    assert(plainly(now[0].term.formal()) && worth(w, now[0].term, here, seq![v][0]));
    assert(worth(w, terms[0], here, v));
    assert forall|x: means::Term| #[trigger] says_term(boxed.formal(), x) implies gives(
        w,
        x,
        here,
        got,
    ) by {
        lemma_asks_worth(w, x, meaning::upper(name), terms, here, seq![v]);
    }
}

/// The type and the one value of such a call.
#[verifier::spinoff_prover]
proof fn lemma_furthest_shaped(cols: meaning::Columns, r: Val, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        furthest_called(c.name@, c.args@.len()),
        r.ty == meaning::type_of(cols, c.args@[0]),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
    ensures
        shaped(cols, r, of),
{
    let n = c.args@.len();
    meaning::lemma_types_to(cols, of, n);
    let types = meaning::types_to(cols, of, n);
    assert(meaning::type_at(cols, of, 0) == meaning::type_of(cols, c.args@[0]));
    lemma_type_of_one(c.name@, types);
    lemma_furthest_single(c.name@);
    reveal_with_fuel(meaning::type_of, 1);
    reveal_with_fuel(meaning::single, 1);
    assert(meaning::type_of(cols, of) == r.ty);
    assert(meaning::text_literal(of) is None);
    assert(whole_literal(of) is None);
}

/// The two names give one value, and are neither of the other functions that are proved.
pub(super) proof fn lemma_furthest_single(name: Text)
    ensures
        name == "mv_min"@ || name == "mv_max"@ ==> {
            &&& forall|each: bool, gives: Ty| #[trigger] meaning::call_single(name, each, gives)
            &&& !row_called(name, 1) && !coded_called(name, 1) && !meaning::rounds(name)
            &&& name != "cidr_match"@ && !meaning::is_full_text(name)
            &&& pending_name(name)
        },
{
    lemma_row_called(name, 1);
    lemma_coded_called(name, 1);
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("coalesce");
    reveal_strlit("case");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("to_version");
    reveal_strlit("to_long");
    reveal_strlit("to_integer");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("to_double");
    reveal_strlit("to_boolean");
    reveal_strlit("to_ip");
    reveal_strlit("to_datetime");
    reveal_strlit("to_date_nanos");
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("split");
    reveal_strlit("mv_append");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("mv_union");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("field_extract");
    reveal_strlit("cidr_match");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("kql");
    reveal_strlit("qstr");
}

/// The names of [`nothing_called`] in the meaning.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_nothing_called(name: Text)
    ensures
        nothing_called(name, 0) ==> {
            &&& meaning::has_row(name) && pending_name(name)
            &&& name.len() > 0 && name[0] != '?' && name != "case"@
            &&& !meaning::is_full_text(name) && !meaning::rounds(name) && !meaning::clamps(name)
            &&& name != "abs"@ && name != "mv_sum"@ && name != "coalesce"@
            &&& name != "mv_min"@ && name != "mv_max"@
            &&& meaning::row_with(name, Ty::Unknown) == ("function"@, name)
            &&& forall|each: bool, gives: Ty| #[trigger] meaning::call_single(name, each, gives)
            &&& forall|types: Seq<Ty>| #[trigger]
                meaning::call_of(name, types) == if name == "now"@ {
                    Ty::Time
                } else {
                    Ty::Double
                }
            &&& name == "now"@ ==> !test_called(name) && !constant_called(name)
        },
{
    function_names!();
    reveal_strlit("now");
    reveal_strlit("e");
    reveal_strlit("pi");
    reveal_strlit("tau");
    reveal_strlit("case");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("mv_sum");
    reveal_strlit("coalesce");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("to_long");
    reveal_strlit("to_double");
    reveal_strlit("mv_append");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    reveal_strlit("contains");
    reveal_strlit("starts_with");
    reveal_strlit("ends_with");
    reveal_strlit("mv_contains");
    reveal_strlit("mv_intersects");
    reveal_strlit("cidr_match");
    reveal_strlit("greatest");
    reveal_strlit("least");
    reveal_strlit("mv_union");
    reveal_strlit("mv_first");
    reveal_strlit("mv_last");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("to_counter");
    reveal_strlit("to_gauge");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("to_version");
    reveal_strlit("to_integer");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("to_boolean");
    reveal_strlit("to_ip");
    reveal_strlit("to_datetime");
    reveal_strlit("to_date_nanos");
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("split");
    reveal_strlit("field_extract");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("cos");
    reveal_strlit("sin");
    reveal_strlit("tan");
    reveal_strlit("exp");
    reveal_strlit("atan2");
    reveal_strlit("sqrt");
    reveal_strlit("pow");
    reveal_strlit("log");
    reveal_strlit("log10");
    reveal_strlit("signum");
}

/// A call of no argument is worth what its row gives, or what the engine answers.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_nothing(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
    boxed: bool,
    r: Val,
)
    requires
        nothing_called(name, args.len()),
        plain_function("now"@),
        constant_called(name) ==> constant_row(name),
        !boxed ==> row_worth(row_for(name)->0, Seq::empty(), r.term),
        boxed ==> forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> asks(x, meaning::upper(name), Seq::empty()),
        plainly(r.term.formal()),
        get(r.term.formal(), "field"@) is None,
        get(r.term.formal(), "bool"@) is None,
        get(r.term.formal(), "const"@) matches Some(k) ==> constant_called(name) && !(k is Bool)
            && !(k is Int),
        r.ty == if name == "now"@ {
            Ty::Time
        } else {
            Ty::Double
        },
        r.one,
    ensures
        gives_scalars(l, r, name, args, stands),
{
    lemma_nothing_called(name);
    let cols = cols_of(l.env);
    assert(args =~= Seq::empty());
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        assert(!written_only(of));
        if l.aggs is None && typed(cols, of) {
            reveal_with_fuel(meaning::type_of, 1);
            reveal_with_fuel(meaning::single, 1);
            assert(shaped(cols, r, of));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            #![trigger fits(l, q, w, at), meaning::value(q, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& !(meaning::value(q, of) is List)
            &&& constant_called(name) ==> meaning::value(q, of) is Real
        } by {
            assert(agrees_nothing(q, of)) by {
                reveal_with_fuel(everywhere, 1);
                assert(super::fits::agrees_call(q, of));
            }
            reveal(agrees_nothing);
            lemma_call_value(q, of, c);
            assert(meaning::values_to(q, of, 0) =~= Seq::<Value>::empty());
            reveal(meaning::called);
            let given = meaning::by_row(q.env, q.own, q.now, "function"@, name, Seq::empty());
            assert(meaning::value(q, of) == given);
            assert(args_worth(w, Seq::empty(), at, Seq::empty()));
            if boxed {
                assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                    w,
                    r.term,
                    here,
                    given,
                ) by {
                    assert forall|x: means::Term| #[trigger]
                        says_term(r.term.formal(), x) implies gives(w, x, here, given) by {
                        lemma_asks_worth(
                            w,
                            x,
                            meaning::upper(name),
                            Seq::empty(),
                            here,
                            Seq::empty(),
                        );
                    }
                }
            }
        }
        reveal(bare);
    }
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

/// What the names of [`row_called`] are in the meaning: functions with a row, which give
/// one value of a type of their own.
pub(super) proof fn lemma_row_called(name: Text, args: nat)
    ensures
        row_called(name, args) ==> {
            &&& meaning::has_row(name)
            &&& pending_name(name)
            &&& name.len() > 0 && name[0] != '?'
            &&& name != "case"@ && !meaning::is_full_text(name)
            &&& name != "mv_min"@ && name != "mv_max"@
            &&& forall|each: bool, gives: Ty| #[trigger]
                meaning::call_single(name, each, gives) == (!never_one(name) && (!takes_lists(name)
                    || each))
            &&& forall|types: Seq<Ty>|
                !typed_as_given(name) ==> !(#[trigger] meaning::call_of(name, types) is Null)
        },
{
    reveal(typed_as_given);
    reveal_strlit("mv_first");
    reveal_strlit("mv_last");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("cos");
    reveal_strlit("sin");
    reveal_strlit("tan");
    reveal_strlit("sqrt");
    reveal_strlit("exp");
    reveal_strlit("log10");
    reveal_strlit("length");
    reveal_strlit("byte_length");
    reveal_strlit("bit_length");
    reveal_strlit("trim");
    reveal_strlit("ltrim");
    reveal_strlit("rtrim");
    reveal_strlit("md5");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("mv_count");
    reveal_strlit("atan2");
    reveal_strlit("pow");
    reveal_strlit("left");
    reveal_strlit("mv_concat");
    reveal_strlit("concat");
    reveal_strlit("signum");
    reveal_strlit("right");
    reveal_strlit("mv_avg");
    reveal_strlit("case");
    reveal_strlit("coalesce");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("to_version");
    reveal_strlit("to_long");
    reveal_strlit("to_integer");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("to_double");
    reveal_strlit("to_boolean");
    reveal_strlit("to_ip");
    reveal_strlit("to_datetime");
    reveal_strlit("to_date_nanos");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("abs");
    reveal_strlit("mv_sum");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("mv_append");
    reveal_strlit("split");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("mv_union");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("field_extract");
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("contains");
    reveal_strlit("starts_with");
    reveal_strlit("ends_with");
    reveal_strlit("mv_contains");
    reveal_strlit("mv_intersects");
}

/// The names of the types and of the functions that convert to them.
proof fn lemma_cast_names()
    ensures
        "to_string"@.subrange(3, 9) == "string"@,
        "to_text"@.subrange(3, 7) == "text"@,
        "to_version"@.subrange(3, 10) == "version"@,
        "to_long"@.subrange(3, 7) == "long"@,
        "to_integer"@.subrange(3, 10) == "integer"@,
        "to_unsigned_long"@.subrange(3, 16) == "unsigned_long"@,
        "to_double"@.subrange(3, 9) == "double"@,
        "to_boolean"@.subrange(3, 10) == "boolean"@,
        "to_ip"@.subrange(3, 5) == "ip"@,
        "to_datetime"@.subrange(3, 11) == "datetime"@,
{
    reveal_strlit("string");
    reveal_strlit("text");
    reveal_strlit("version");
    reveal_strlit("long");
    reveal_strlit("integer");
    reveal_strlit("unsigned_long");
    reveal_strlit("double");
    reveal_strlit("boolean");
    reveal_strlit("ip");
    reveal_strlit("datetime");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("to_version");
    reveal_strlit("to_long");
    reveal_strlit("to_integer");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("to_double");
    reveal_strlit("to_boolean");
    reveal_strlit("to_ip");
    reveal_strlit("to_datetime");
    assert("to_string"@.subrange(3, 9) =~= "string"@);
    assert("to_text"@.subrange(3, 7) =~= "text"@);
    assert("to_version"@.subrange(3, 10) =~= "version"@);
    assert("to_long"@.subrange(3, 7) =~= "long"@);
    assert("to_integer"@.subrange(3, 10) =~= "integer"@);
    assert("to_unsigned_long"@.subrange(3, 16) =~= "unsigned_long"@);
    assert("to_double"@.subrange(3, 9) =~= "double"@);
    assert("to_boolean"@.subrange(3, 10) =~= "boolean"@);
    assert("to_ip"@.subrange(3, 5) =~= "ip"@);
    assert("to_datetime"@.subrange(3, 11) =~= "datetime"@);
}

/// The value of such a call is what the row gives for the values of its arguments.
proof fn lemma_row_value(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        row_called(c.name@, c.args@.len()),
        agrees_rows(q, of),
        forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i]),
    ensures
        ({
            let values = meaning::values_to(q, of, c.args@.len());
            let first = meaning::type_of(q.cols, c.args@[0]);
            let given = meaning::by_row_with(q.env, q.own, q.now, c.name@, first, values);
            let ty = meaning::type_of(q.cols, of);
            &&& meaning::value(q, of) == after_row(c.name@, ty, meaning::held(given))
            &&& row_agrees(q, c.name@, ty, meaning::type_of(q.cols, c.args@[0]), values)
        }),
{
    if cast_whole(c.name@) || narrows(c.name@) {
        lemma_call_types(q, of, c);
    }
    let n = c.args@.len();
    lemma_row_called(c.name@, n);
    lemma_call_value(q, of, c);
    lemma_called_row(
        q,
        c,
        meaning::values_to(q, of, n),
        meaning::argument_types(q, c),
        meaning::argument_ids(q, c),
    );
    reveal(agrees_rows);
}

/// What the meaning of such a call is where the row gives what a column holds.
#[verifier::spinoff_prover]
proof fn lemma_called_row(q: Asked, c: Call, args: Seq<Value>, types: Seq<Ty>, ids: Seq<Text>)
    requires
        c.kind is Scalar,
        row_called(c.name@, c.args@.len()),
        args.len() == c.args@.len(),
        types.len() == args.len(),
    ensures
        ({
            let given = meaning::by_row_with(q.env, q.own, q.now, c.name@, types[0], args);
            meaning::called(q, c, args, types, ids) == after_row(
                c.name@,
                meaning::call_of(c.name@, types),
                meaning::held(given),
            )
        }),
{
    hide(meaning::by_row);
    hide(meaning::case_value);
    hide(meaning::narrow);
    reveal(meaning::by_row_with);
    lemma_row_called(c.name@, c.args@.len());
    if narrows(c.name@) {
        lemma_type_of_one(c.name@, types);
    }
    reveal(meaning::called);
}

/// The type of a call of [`narrows`], and of `MV_MIN` and `MV_MAX`, is its argument's.
proof fn lemma_type_of_one(name: Text, types: Seq<Ty>)
    requires
        narrows(name) || name == "mv_min"@ || name == "mv_max"@,
        types.len() == 1,
    ensures
        meaning::call_of(name, types) == types[0],
{
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("abs");
    reveal_strlit("mv_sum");
    reveal_strlit("case");
    reveal_strlit("round");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_with_fuel(first_known, 2);
    lemma_first_is_known(types);
}

/// The types of a call's arguments, as its type is asked for and as its value is.
proof fn lemma_call_types(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i]),
    ensures
        meaning::type_of(q.cols, of) == meaning::call_of(c.name@, meaning::argument_types(q, c)),
{
    let n = c.args@.len();
    meaning::lemma_types_to(q.cols, of, n);
    assert(meaning::types_to(q.cols, of, n) =~= meaning::argument_types(q, c)) by {
        assert forall|i: int| 0 <= i < n implies meaning::types_to(q.cols, of, n)[i]
            == #[trigger] meaning::argument_types(q, c)[i] by {
            assert(meaning::type_at(q.cols, of, i) == meaning::type_of(q.cols, c.args@[i]));
            assert(!written_only(c.args@[i]));
            assert(meaning::written(c, i) == Some(c.args@[i]));
        }
    }
}

/// Whether a term is what is written around the row of a call of this type, or around the
/// box of the function.
pub(super) open spec fn around_row(name: Text, ty: Ty, made: Term, r: Term) -> bool {
    if cast_whole(name) && ty is Double {
        widened_of(made, r)
    } else if narrows(name) && ty is Int {
        narrowed(r, made)
    } else {
        r == made
    }
}

/// Whether a value is what `row_call` makes: the row filled and what is written around it, or
/// the box of the function.
pub(super) open spec fn made_row(
    name: Text,
    given: Seq<Val>,
    boxed: bool,
    made: Term,
    r: Val,
) -> bool {
    {
        &&& boxed ==> forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> asks(
                x,
                meaning::upper(name),
                given.map_values(|x: Val| x.term),
            )
        &&& !boxed ==> if makes_lists(name) {
            row_settles(row_typed(name, given[0].ty)->0, given, r.term, r.one)
        } else {
            row_worth(row_typed(name, given[0].ty)->0, given, made)
        }
        &&& !makes_lists(name) || boxed ==> around_row(name, r.ty, made, r.term)
    }
}

/// Whether an expression casts another to the type that this function converts to.
pub(super) open spec fn casts_by(of: Expr, name: Text, x: Expr) -> bool {
    of.says matches Says::Cast(y, to) && *y == x && cast_converts(to@) && meaning::cast_function(
        to@,
    ) == name
}

/// The value of such a cast, and what it says as a condition.
pub(super) open spec fn gives_casts(
    l: Lower<'_>,
    r: Val,
    name: Text,
    x: Expr,
    stands: Stands,
) -> bool {
    forall|of: Expr| #[trigger]
        casts_by(of, name, x) ==> gives_expr(l, r, of, stands) && bare(l, r, of, stands)
}

/// A call of [`row_called`] is worth what the meaning says: its row filled, or the
/// engine asked for the function.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_call(
    l: Lower<'_>,
    made: Term,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    given: Seq<Val>,
    boxed: bool,
    stands: Stands,
)
    requires
        dated_rows(),
        row_called(name, args.len()),
        plain_function(name),
        all_proved(args),
        gives_each(l, given, args, stands),
        forall|i: int| 0 <= i < args.len() ==> !written_only(#[trigger] args[i]),
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
        boxed || !test_called(name) ==> get(r.term.formal(), "bool"@) is None,
        !boxed ==> row_unwraps(row_typed(name, given[0].ty)->0, given, r.term),
        r.ty == row_type(name, boxed_gives(row_for(name)->0), types_of(given)),
        r.one == (!never_one(name) && (!takes_lists(name) || forall|i: int|
            0 <= i < given.len() ==> (#[trigger] given[i]).one)),
        made_row(name, given, boxed, made, r),
    ensures
        gives_scalars(l, r, name, args, stands),
{
    lemma_row_called(name, args.len());
    lemma_exclusive(name);
    assert(gives_expr(l, given[0], args[0], stands));
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        let cols = cols_of(l.env);
        assert(!written_only(of));
        if l.aggs is None && typed(cols, of) {
            lemma_row_shaped(l, r, of, c, given, stands);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            lemma_row_call_worth(l, made, r, of, c, given, boxed, stands, q, w, at);
        }
        if boxed || !test_called(name) {
            lemma_bare_plain(l, r, of, stands);
        } else {
            lemma_test_bare(l, r, of, c, given, stands);
        }
    }
}

/// A call whose row is a test says as a condition what the test does.
#[verifier::spinoff_prover]
proof fn lemma_test_bare(l: Lower<'_>, r: Val, of: Expr, c: Call, given: Seq<Val>, stands: Stands)
    requires
        of.says == Says::Call(c),
        c.kind is Scalar,
        test_called(c.name@),
        row_called(c.name@, c.args@.len()),
        plain_function(c.name@),
        gives_each(l, given, c.args@, stands),
        row_unwraps(row_for(c.name@)->0, given, r.term),
        get(r.term.formal(), "const"@) is None,
        forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i]),
    ensures
        bare(l, r, of, stands),
{
    reveal(bare);
    reveal(meaning::by_row_with);
    assert forall|p: Predicate, q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of)))]
        get(r.term.formal(), "bool"@) == Some(p.formal()) && fits(l, q, w, at) && covered(
            q,
            stands.choosing,
            of,
        ) && steady(q, stands, of) implies stays_truth(
        w,
        p,
        at,
        meaning::as_truth(meaning::value(q, of)),
    ) by {
        let values = meaning::values_to(q, of, c.args@.len());
        assert(agrees_rows(q, of)) by {
            reveal_with_fuel(everywhere, 1);
        }
        lemma_row_value(q, of, c);
        lemma_row_called(c.name@, c.args@.len());
        lemma_args_worth(l, of, c, given, stands, q, w, at);
        assert(!takes_lists(c.name@));
        let t = meaning::row_of("function"@, c.name@);
        let truth = row_truth(q.env, q.own, q.now, t, values);
        assert(meaning::value(q, of) == meaning::as_value(truth));
        meaning::lemma_truth_of_value(truth);
        assert(args_worth(w, given, at, values));
        assert(stays_truth(w, p, at, truth));
    }
}

/// The arguments of a call are worth the values of its parts.
pub(super) proof fn lemma_args_worth(
    l: Lower<'_>,
    of: Expr,
    c: Call,
    given: Seq<Val>,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says == Says::Call(c),
        c.name@ != "case"@,
        !meaning::is_full_text(c.name@),
        c.name@.len() > 0,
        c.name@[0] != '?',
        gives_each(l, given, c.args@, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
        forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i]),
    ensures
        args_worth(w, given, at, meaning::values_to(q, of, c.args@.len())),
{
    let values = meaning::values_to(q, of, c.args@.len());
    lemma_call_value(q, of, c);
    assert forall|i: int| 0 <= i < given.len() implies plainly((#[trigger] given[i]).term.formal())
        && stays_worth(w, given[i].term, at, values[i]) by {
        assert(gives_expr(l, given[i], c.args@[i], stands));
        lemma_part(q, of, c, i, stands);
        assert(values[i] == meaning::value(q, c.args@[i]));
    }
}

/// The first type that is not `null`, as the meaning picks it.
proof fn lemma_first_is_known(types: Seq<Ty>)
    ensures
        ({
            let known = types.filter(|t: Ty| !(t is Null));
            first_known(types) == if known.len() > 0 {
                known[0]
            } else {
                Ty::Null
            }
        }),
    decreases types.len(),
{
    reveal(Seq::filter);
    if types.len() > 0 {
        lemma_first_is_known(types.drop_last());
    }
}

/// The types of a call's first `n` arguments are those of the values they were lowered to.
proof fn lemma_types_are(l: Lower<'_>, of: Expr, c: Call, given: Seq<Val>, stands: Stands, n: nat)
    requires
        of.says == Says::Call(c),
        n <= c.args@.len(),
        l.aggs is None,
        gives_each(l, given, c.args@, stands),
        typed(cols_of(l.env), of),
        forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i]),
    ensures
        meaning::types_to(cols_of(l.env), of, n) == types_of(given).take(n as int),
        (forall|i: int| 0 <= i < n ==> (#[trigger] given[i]).one) ==> meaning::singles_to(
            cols_of(l.env),
            of,
            n,
        ),
    decreases n,
{
    let cols = cols_of(l.env);
    reveal_with_fuel(meaning::types_to, 2);
    reveal_with_fuel(meaning::singles_to, 2);
    reveal_with_fuel(meaning::type_at, 2);
    reveal_with_fuel(meaning::single_at, 2);
    if n > 0 {
        lemma_types_are(l, of, c, given, stands, (n - 1) as nat);
        let i = n - 1;
        assert(gives_expr(l, given[i], c.args@[i], stands));
        lemma_typed_part(cols, of, c, i);
        assert(shaped(cols, given[i], c.args@[i]));
        assert(types_of(given).take(n as int) =~= types_of(given).take(i).push(given[i].ty));
    } else {
        assert(types_of(given).take(0) =~= Seq::<Ty>::empty());
    }
}

/// What holds of the types of a call holds of its arguments'.
proof fn lemma_typed_part(cols: meaning::Columns, of: Expr, c: Call, i: int)
    requires
        of.says == Says::Call(c),
        0 <= i < c.args@.len(),
        typed(cols, of),
    ensures
        typed(cols, c.args@[i]),
{
    reveal_with_fuel(everywhere, 1);
}

/// The type and the one value of such a call are the meaning's.
#[verifier::spinoff_prover]
proof fn lemma_row_shaped(l: Lower<'_>, r: Val, of: Expr, c: Call, given: Seq<Val>, stands: Stands)
    requires
        of.says == Says::Call(c),
        row_called(c.name@, c.args@.len()),
        plain_function(c.name@),
        l.aggs is None,
        typed(cols_of(l.env), of),
        gives_each(l, given, c.args@, stands),
        forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i]),
        r.ty == row_type(c.name@, boxed_gives(row_for(c.name@)->0), types_of(given)),
        r.one == (!never_one(c.name@) && (!takes_lists(c.name@) || forall|i: int|
            0 <= i < given.len() ==> (#[trigger] given[i]).one)),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
    ensures
        shaped(cols_of(l.env), r, of),
{
    let cols = cols_of(l.env);
    let n = c.args@.len();
    lemma_row_called(c.name@, n);
    lemma_types_are(l, of, c, given, stands, n);
    assert(types_of(given).take(n as int) =~= types_of(given));
    reveal_with_fuel(meaning::type_of, 1);
    reveal_with_fuel(meaning::single, 1);
    assert(meaning::type_of(cols, of) == meaning::call_of(c.name@, types_of(given)));
    assert(meaning::text_literal(of) is None);
    assert(whole_literal(of) is None);
}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_row_call_worth(
    l: Lower<'_>,
    made: Term,
    r: Val,
    of: Expr,
    c: Call,
    given: Seq<Val>,
    boxed: bool,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        dated_rows(),
        of.says == Says::Call(c),
        c.kind is Scalar,
        row_called(c.name@, c.args@.len()),
        plain_function(c.name@),
        gives_each(l, given, c.args@, stands),
        made_row(c.name@, given, boxed, made, r),
        r.ty == meaning::type_of(q.cols, of),
        r.one == (!never_one(c.name@) && (!takes_lists(c.name@) || forall|i: int|
            0 <= i < given.len() ==> (#[trigger] given[i]).one)),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
        forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i]),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        r.one ==> !(meaning::value(q, of) is List),
{
    let values = meaning::values_to(q, of, c.args@.len());
    assert(agrees_rows(q, of)) by {
        reveal_with_fuel(everywhere, 1);
    }
    lemma_row_value(q, of, c);
    lemma_row_called(c.name@, c.args@.len());
    lemma_call_value(q, of, c);
    lemma_args_worth(l, of, c, given, stands, q, w, at);
    if takes_lists(c.name@) && r.one {
        assert forall|i: int| 0 <= i < values.len() implies !(#[trigger] values[i] is List) by {
            assert(gives_expr(l, given[i], c.args@[i], stands));
            assert(given[i].one);
            lemma_part(q, of, c, i, stands);
            assert(stays_worth(w, given[i].term, at, meaning::value(q, c.args@[i])) && !(
            meaning::value(q, c.args@[i]) is List));
        }
    }
    assert(gives_expr(l, given[0], c.args@[0], stands));
    lemma_typed_part(q.cols, of, c, 0);
    lemma_row_made(
        c.name@,
        given,
        boxed,
        made,
        r,
        q,
        w,
        at,
        meaning::type_of(q.cols, c.args@[0]),
        values,
    );
}

/// What `row_call` makes is worth what the meaning makes of what the row gives, for any
/// values of the arguments.
#[verifier::spinoff_prover]
proof fn lemma_row_made(
    name: Text,
    given: Seq<Val>,
    boxed: bool,
    made: Term,
    r: Val,
    q: Asked,
    w: World,
    at: Scope,
    first: Ty,
    values: Seq<Value>,
)
    requires
        dated_rows(),
        plain_function(name),
        made_row(name, given, boxed, made, r),
        given[0].ty == first,
        row_agrees(q, name, r.ty, first, values),
        admits(w.module, w.env),
        q.env == w.env,
        q.own == w.module.tokenizers,
        q.now == w.run.now,
        args_worth(w, given, at, values),
        r.one && takes_lists(name) ==> forall|i: int|
            0 <= i < values.len() ==> !(#[trigger] values[i] is List),
        r.one ==> !never_one(name),
    ensures
        ({
            let of = meaning::by_row_with(q.env, q.own, q.now, name, first, values);
            let v = after_row(name, r.ty, meaning::held(of));
            stays_worth(w, r.term, at, v) && (r.one ==> !(v is List))
        }),
{
    reveal(meaning::by_row_with);
    let of = meaning::by_row_with(q.env, q.own, q.now, name, first, values);
    let v = after_row(name, r.ty, meaning::held(of));
    lemma_exclusive(name);
    if boxed {
        lemma_asked_stays(w, made, at, meaning::upper(name), given, values);
    }
    let first = if boxed {
        v
    } else {
        of
    };
    assert(args_worth(w, given, at, values));
    if makes_lists(name) && !boxed {
        assert(stays_worth(w, r.term, at, meaning::held(of)));
    } else if cast_whole(name) && r.ty is Double {
        assert(stays_worth(w, made, at, first));
        assert(scalar_number(first));
        assert(meaning::as_double(first) == v);
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            r.term,
            here,
            v,
        ) by {
            assert(worth(w, made, here, first));
        }
    }
}

/// A function of [`makes_lists`] is none of those whose value is cast or bounded.
proof fn lemma_exclusive(name: Text)
    ensures
        makes_lists(name) ==> !cast_whole(name) && !narrows(name),
        never_one(name) ==> !cast_whole(name) && !narrows(name),
        test_called(name) ==> !converts(name),
{
    reveal_strlit("contains");
    reveal_strlit("starts_with");
    reveal_strlit("ends_with");
    reveal_strlit("mv_contains");
    reveal_strlit("mv_intersects");
    reveal_strlit("coalesce");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("abs");
    reveal_strlit("mv_sum");
    reveal_strlit("mv_append");
    reveal_strlit("split");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("to_version");
    reveal_strlit("to_long");
    reveal_strlit("to_integer");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("to_double");
    reveal_strlit("to_boolean");
    reveal_strlit("to_ip");
    reveal_strlit("to_datetime");
}

/// The types that the conversions give.
#[verifier::spinoff_prover]
proof fn lemma_conversion_types(to: Text, types: Seq<Ty>, ty: Ty)
    ensures
        cast_converts(to) ==> {
            let name = meaning::cast_function(to);
            &&& meaning::call_of(name, types) == meaning::cast_type(to, ty)
            &&& !(meaning::cast_type(to, ty) is Null)
        },
{
    let name = meaning::cast_function(to);
    if name == "to_"@ + to {
        reveal_strlit("to_");
        assert(to =~= name.subrange(3, name.len() as int));
    }
    lemma_cast_names();
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("greatest");
    reveal_strlit("least");
    reveal_strlit("coalesce");
    reveal_strlit("mv_append");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("mv_union");
    reveal_strlit("mv_first");
    reveal_strlit("mv_last");
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("mv_sum");
    reveal_strlit("to_counter");
    reveal_strlit("to_gauge");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("cos");
    reveal_strlit("sin");
    reveal_strlit("tan");
    reveal_strlit("exp");
    reveal_strlit("atan2");
    reveal_strlit("sqrt");
    reveal_strlit("pow");
    reveal_strlit("log");
    reveal_strlit("log10");
    reveal_strlit("signum");
    reveal_strlit("e");
    reveal_strlit("pi");
    reveal_strlit("tau");
    reveal_strlit("mv_avg");
    reveal_strlit("to_double");
    reveal_strlit("acosh");
    reveal_strlit("asinh");
    reveal_strlit("atanh");
    reveal_strlit("cosh");
    reveal_strlit("sinh");
    reveal_strlit("tanh");
    reveal_strlit("cbrt");
    reveal_strlit("hypot");
    reveal_strlit("scalb");
    reveal_strlit("to_degrees");
    reveal_strlit("to_radians");
    reveal_strlit("concat");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("substring");
    reveal_strlit("trim");
    reveal_strlit("ltrim");
    reveal_strlit("rtrim");
    reveal_strlit("replace");
    reveal_strlit("split");
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("url_decode");
    reveal_strlit("from_base64");
    reveal_strlit("reverse");
    reveal_strlit("hash");
    reveal_strlit("md5");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("repeat");
    reveal_strlit("space");
    reveal_strlit("to_base64");
    reveal_strlit("url_encode");
    reveal_strlit("url_encode_component");
    reveal_strlit("json_extract");
    reveal_strlit("chunk");
    reveal_strlit("field_extract");
    reveal_strlit("date_format");
    reveal_strlit("day_name");
    reveal_strlit("month_name");
    reveal_strlit("mv_concat");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("length");
    reveal_strlit("byte_length");
    reveal_strlit("bit_length");
    reveal_strlit("locate");
    reveal_strlit("date_diff");
    reveal_strlit("mv_count");
    reveal_strlit("to_integer");
    reveal_strlit("date_extract");
    reveal_strlit("to_long");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("contains");
    reveal_strlit("starts_with");
    reveal_strlit("ends_with");
    reveal_strlit("cidr_match");
    reveal_strlit("mv_contains");
    reveal_strlit("mv_intersects");
    reveal_strlit("to_boolean");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    reveal_strlit("now");
    reveal_strlit("date_parse");
    reveal_strlit("to_datetime");
    reveal_strlit("tbucket");
    reveal_strlit("date_trunc");
    reveal_strlit("bucket");
    reveal_strlit("to_ip");
    reveal_strlit("to_version");
    reveal_strlit("to_dateperiod");
    reveal_strlit("to_timeduration");
    reveal_strlit("to_dense_vector");
    reveal_strlit("to_aggregate_metric_double");
    reveal_strlit("to_exponential_histogram");
    reveal_strlit("to_tdigest");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("case");
    reveal_strlit("bool");
    reveal_strlit("boolean");
    reveal_strlit("int");
    reveal_strlit("integer");
    reveal_strlit("long");
    reveal_strlit("unsigned_long");
    reveal_strlit("double");
    reveal_strlit("keyword");
    reveal_strlit("string");
    reveal_strlit("date");
    reveal_strlit("datetime");
    reveal_strlit("date_nanos");
    reveal_strlit("time_duration");
    reveal_strlit("ip");
    reveal_strlit("version");
    reveal_strlit("dense_vector");
    reveal_strlit("aggregate_metric_double");
    reveal_strlit("exponential_histogram");
    reveal_strlit("tdigest");
    reveal_strlit("counter");
    reveal_strlit("gauge");
    reveal_strlit("date_period");
    reveal_strlit("geo_point");
    reveal_strlit("to_geopoint");
    reveal_strlit("geo_shape");
    reveal_strlit("to_geoshape");
    reveal_strlit("cartesian_point");
    reveal_strlit("to_cartesianpoint");
    reveal_strlit("cartesian_shape");
    reveal_strlit("to_cartesianshape");
    reveal_strlit("to_");
}

/// The type of a cast is that of the call of its function.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cast_type(to: Text, ty: Ty)
    requires
        cast_converts(to),
    ensures
        meaning::cast_type(to, ty) == meaning::call_of(meaning::cast_function(to), seq![ty]),
        meaning::has_row(meaning::cast_function(to)),
        !(meaning::cast_type(to, ty) is Null),
{
    lemma_row_called(meaning::cast_function(to), 1);
    lemma_conversion_types(to, seq![ty], ty);
}

/// A cast of nothing is nothing.
pub(super) proof fn lemma_cast_missing(q: Asked, of: Expr, x: Expr)
    requires
        of.says matches Says::Cast(y, to) && *y == x && cast_converts(to@),
        agrees_rows(q, of),
        meaning::value(q, x) is Missing,
    ensures
        meaning::value(q, of) is Missing,
{
    reveal(agrees_rows);
    lemma_cast_value(q, of);
}

/// `x::type` is worth what the call of its function is.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_casts(
    l: Lower<'_>,
    made: Term,
    r: Val,
    name: Text,
    x: Expr,
    given: Seq<Val>,
    boxed: bool,
    stands: Stands,
)
    requires
        dated_rows(),
        converts(name),
        plain_function(name),
        gives_each(l, given, seq![x], stands),
        !written_only(x),
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
        get(r.term.formal(), "bool"@) is None,
        r.ty == row_type(name, boxed_gives(row_for(name)->0), types_of(given)),
        r.one == given[0].one,
        made_row(name, given, boxed, made, r),
    ensures
        gives_casts(l, r, name, x, stands),
{
    lemma_row_called(name, 1);
    let cols = cols_of(l.env);
    assert(gives_expr(l, given[0], seq![x][0], stands));
    assert forall|of: Expr| #[trigger] casts_by(of, name, x) implies gives_expr(l, r, of, stands)
        && bare(l, r, of, stands) by {
        let to = match of.says {
            Says::Cast(_, to) => to@,
            _ => arbitrary(),
        };
        if l.aggs is None && typed(cols, of) {
            assert(typed(cols, x)) by {
                reveal_with_fuel(everywhere, 1);
            }
            assert(types_of(given) =~= seq![meaning::type_of(cols, x)]);
            lemma_cast_type(to, meaning::type_of(cols, x));
            reveal_with_fuel(meaning::type_of, 1);
            reveal_with_fuel(meaning::single, 1);
            assert(shaped(cols, r, of));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            assert(typed(cols, x) && covered(q, stands.choosing, x) && steady(q, stands, x)
                && agrees_rows(q, of)) by {
                reveal_with_fuel(everywhere, 1);
            }
            let v = meaning::value(q, x);
            assert(stays_worth(w, given[0].term, at, v));
            assert(args_worth(w, given, at, seq![v]));
            reveal(agrees_rows);
            lemma_cast_type(to, meaning::type_of(cols, x));
            lemma_row_made(
                name,
                given,
                boxed,
                made,
                r,
                q,
                w,
                at,
                meaning::type_of(cols, x),
                seq![v],
            );
            lemma_exclusive(name);
            lemma_cast_value(q, of);
        }
        lemma_bare_plain(l, r, of, stands);
    }
}

/// What the meaning makes of such a cast.
proof fn lemma_cast_value(q: Asked, of: Expr)
    requires
        of.says matches Says::Cast(_, to) && cast_converts(to@),
    ensures
        of.says matches Says::Cast(x, to) && meaning::value(q, of) == meaning::held(
            meaning::by_row_with(
                q.env,
                q.own,
                q.now,
                meaning::cast_function(to@),
                meaning::type_of(q.cols, *x),
                seq![meaning::value(q, *x)],
            ),
        ),
{
    let to = match of.says {
        Says::Cast(_, to) => to@,
        _ => arbitrary(),
    };
    lemma_row_called(meaning::cast_function(to), 1);
    reveal_with_fuel(meaning::value, 1);
}

/// A call that is proved and reads nothing of the row is of a type that is not `null`:
/// that of a function that is no [`pending_name`] is one the lowering says, or `Unknown`,
/// and a rounding of a constant is not proved.
pub(super) proof fn lemma_call_not_null(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        proved(of),
        meaning::row_free(of),
    ensures
        !(meaning::type_of(cols, of) is Null),
{
    reveal_with_fuel(everywhere, 1);
    assert(!waits(of));
    lemma_row_called(c.name@, c.args@.len());
    lemma_coded_called(c.name@, c.args@.len());
    super::coded::lemma_asks_text(c.name@, c.args@);
    lemma_furthest_single(c.name@);
    reveal_with_fuel(meaning::type_of, 2);
}

/// What the names of [`coded_called`] are in the meaning: functions of code, of which those
/// of [`code_type`] have a type of their own.
pub(super) proof fn lemma_coded_called(name: Text, args: nat)
    ensures
        coded_called(name, args) ==> {
            &&& pending_name(name)
            &&& name.len() > 0 && name[0] != '?'
            &&& !meaning::is_full_text(name)
            &&& code_type(name) matches Some(t) ==> !(t is Null) && forall|types: Seq<Ty>|
             #[trigger]
                meaning::call_of(name, types) == t
        },
{
    reveal_strlit("substring");
    reveal_strlit("replace");
    reveal_strlit("hash");
    reveal_strlit("date_format");
    reveal_strlit("day_name");
    reveal_strlit("month_name");
    reveal_strlit("locate");
    reveal_strlit("date_diff");
    reveal_strlit("date_extract");
    reveal_strlit("date_parse");
    reveal_strlit("log");
    reveal_strlit("case");
    reveal_strlit("greatest");
    reveal_strlit("least");
    reveal_strlit("mv_union");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("date_trunc");
    reveal_strlit("bucket");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("kql");
    reveal_strlit("qstr");
}

/// The type of a `BUCKET` of a value of this type.
pub(super) open spec fn bucket_type(t: Ty) -> Ty {
    if t is Time {
        Ty::Time
    } else if meaning::number_type(t) {
        Ty::Double
    } else {
        Ty::Unknown
    }
}

/// The type of a `BUCKET`, of a width or of a number of buckets.
#[verifier::spinoff_prover]
proof fn lemma_bucket_type(types: Seq<Ty>)
    requires
        types.len() >= 2,
        !(types[1] is Span) || types[0] is Time,
    ensures
        meaning::call_of("bucket"@, types) == bucket_type(types[0]),
{
    function_names!();
    reveal_strlit("case");
    reveal_strlit("round");
    reveal_strlit("abs");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("greatest");
    reveal_strlit("least");
    reveal_strlit("coalesce");
    reveal_strlit("mv_append");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("mv_union");
    reveal_strlit("mv_first");
    reveal_strlit("mv_last");
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("mv_sum");
    reveal_strlit("to_counter");
    reveal_strlit("to_gauge");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("bucket");
}

/// The type of a call of code that the engine is asked: its own, or that of the argument
/// that gives it one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_coded_type(l: Lower<'_>, ty: Ty, first: Ty, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        l.aggs is None,
        typed(cols_of(l.env), of),
        coded_called(c.name@, c.args@.len()),
        !always_coded(c.name@),
        code_type(c.name@) matches Some(t) ==> ty == t,
        code_type(c.name@) is None ==> {
            let i = if c.name@ == "date_trunc"@ {
                1int
            } else {
                0int
            };
            &&& is_typed(l, first, c.args@[i])
            &&& ty == if c.name@ == "bucket"@ {
                bucket_type(first)
            } else {
                first
            }
        },
    ensures
        ty == meaning::type_of(cols_of(l.env), of),
{
    let cols = cols_of(l.env);
    let n = c.args@.len();
    lemma_coded_called(c.name@, n);
    reveal_with_fuel(everywhere, 1);
    meaning::lemma_types_to(cols, of, n);
    let types = meaning::types_to(cols, of, n);
    assert(meaning::type_of(cols, of) == meaning::call_of(c.name@, types));
    if code_type(c.name@) is None {
        let i = if c.name@ == "date_trunc"@ {
            1int
        } else {
            0int
        };
        reveal_strlit("mv_sort");
        reveal_strlit("mv_slice");
        reveal_strlit("date_trunc");
        reveal_strlit("bucket");
        lemma_typed_part(cols, of, c, i);
        assert(types[i] == meaning::type_at(cols, of, i));
        assert(types[i] == first);
        if c.name@ == "bucket"@ {
            lemma_typed_part(cols, of, c, 1);
            assert(types[1] == meaning::type_at(cols, of, 1));
            assert(super::fits::agrees_truncation(cols, of));
            lemma_bucket_type(types);
        } else if i == 0 {
            assert(!(types[0] is Null));
            lemma_first_is_known(types);
            assert(types.take(1).drop_last() =~= Seq::<Ty>::empty());
            assert(types.take(1).last() == types[0]);
            reveal_with_fuel(first_known, 2);
            super::call_proof::lemma_first_known_prefix(types, 1);
        }
    }
}

/// What a call of code gives, from what the code gives of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_coded_made(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
)
    requires
        gives_call(l, r, name, args, stands),
        get(r.term.formal(), "const"@) is None && get(r.term.formal(), "bool"@) is None
            || gives_bare(l, r, name, args, stands),
    ensures
        gives_scalars(l, r, name, args, stands),
{
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        assert(calls(of, name, args));
        if get(r.term.formal(), "const"@) is None && get(r.term.formal(), "bool"@) is None {
            lemma_bare_plain(l, r, of, stands);
        }
    }
}

/// What a call of code gives, from what the engine is asked in its place.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_coded_box(
    l: Lower<'_>,
    made: Val,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
)
    requires
        coded_called(name, args.len()),
        name != "case"@,
        gives_box(l, made, name, args, stands),
        plainly(made.term.formal()),
        get(made.term.formal(), "const"@) is None,
        get(made.term.formal(), "field"@) is None,
        get(made.term.formal(), "bool"@) is None,
        r.term == made.term,
        !r.one,
        forall|of: Expr|
            #![trigger calls_scalar(of, name, args)]
            calls_scalar(of, name, args) && l.aggs is None && typed(cols_of(l.env), of) ==> r.ty
                == meaning::type_of(cols_of(l.env), of),
    ensures
        gives_scalars(l, r, name, args, stands),
{
    assert forall|of: Expr| #[trigger] calls_scalar(of, name, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) && bare(l, r, of, stands) by {
        assert(calls(of, name, args));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
                q,
                stands,
                of,
            ) implies stays_worth(w, r.term, at, meaning::value(q, of)) by {
            assert(agrees_coded(q, of)) by {
                reveal_with_fuel(everywhere, 1);
            }
            reveal(agrees_coded);
        }
        if l.aggs is None && typed(cols_of(l.env), of) {
            assert(shaped(cols_of(l.env), r, of));
        }
        lemma_bare_plain(l, r, of, stands);
    }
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

// A row that is a term or a test ------------------------------------------------------
/// Whether some terms are worth some values, wherever the elements that a list binds
/// may stand.
pub(super) open spec fn args_worth(w: World, args: Seq<Val>, at: Scope, vs: Seq<Value>) -> bool {
    &&& args.len() == vs.len()
    &&& forall|i: int|
        0 <= i < args.len() ==> plainly((#[trigger] args[i]).term.formal()) && stays_worth(
            w,
            args[i].term,
            at,
            vs[i],
        )
}

/// Whether a term is worth what a row gives for the values of its arguments: the row's
/// expression as `meaning::by_row` reads it. Of a row that is no tidy one, or that says
/// what it gives without its argument, nothing is said.
pub(super) open spec fn row_worth(row: EntrySays, args: Seq<Val>, r: Term) -> bool {
    forall|w: World, at: Scope, vs: Seq<Value>|
        #![trigger args_worth(w, args, at, vs)]
        admits(w.module, w.env) && args_worth(w, args, at, vs) ==> match row.lowers {
            LowersSays::Term(t) => tidy(t) && row.absent is None ==> stays_worth(
                w,
                r,
                at,
                row_value(w.env, w.module.tokenizers, w.run.now, t, vs),
            ),
            LowersSays::Test(t) => tidy_test(t) ==> stays_worth(
                w,
                r,
                at,
                meaning::as_value(row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)),
            ),
            _ => true,
        }
}

/// Whether the predicate that a term is, where it is one and its row is a test, comes to
/// the test's truth for the values of its arguments.
pub(super) open spec fn row_unwraps(row: EntrySays, args: Seq<Val>, r: Term) -> bool {
    row.lowers matches LowersSays::Test(t) ==> forall|
        p: Predicate,
        w: World,
        at: Scope,
        vs: Seq<Value>,
    |
        #![trigger stays_truth(w, p, at, row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)), args_worth(w, args, at, vs)]
        get(r.formal(), "bool"@) == Some(p.formal()) && admits(w.module, w.env) && args_worth(
            w,
            args,
            at,
            vs,
        ) && tidy_test(t) ==> stays_truth(
            w,
            p,
            at,
            row_truth(w.env, w.module.tokenizers, w.run.now, t, vs),
        )
}

/// Whether a name is one that holds an argument.
pub(super) open spec fn is_once(name: Text) -> bool {
    exists|n: int| 0 <= n && name == #[trigger] once_name(n)
}

/// Whether some terms are worth some values wherever the elements hold what is held.
pub(super) open spec fn args_under(
    w: World,
    args: Seq<Val>,
    at: Scope,
    held: Seq<(String, Term)>,
    kept: Seq<Value>,
    vs: Seq<Value>,
) -> bool {
    &&& args.len() == vs.len()
    &&& kept.len() == held.len()
    &&& forall|k: int| 0 <= k < held.len() ==> is_once((#[trigger] held[k]).0@)
    &&& forall|i: int|
        0 <= i < args.len() ==> plainly((#[trigger] args[i]).term.formal()) && forall|here: Scope|
            elsewhere(here, at) && #[trigger] holding(here, held, kept) ==> worth(
                w,
                args[i].term,
                here,
                vs[i],
            )
}

/// What [`row_worth`] says, of arguments that are what the elements that hold them have.
pub(super) open spec fn row_worth_under(row: EntrySays, args: Seq<Val>, r: Term) -> bool {
    forall|w: World, at: Scope, held: Seq<(String, Term)>, kept: Seq<Value>, vs: Seq<Value>|
        #![trigger args_under(w, args, at, held, kept, vs)]
        admits(w.module, w.env) && args_under(w, args, at, held, kept, vs) ==> forall|here: Scope|
            elsewhere(here, at) && #[trigger] holding(here, held, kept) ==> match row.lowers {
                LowersSays::Term(t) => tidy(t) && row.absent is None ==> worth(
                    w,
                    r,
                    here,
                    row_value(w.env, w.module.tokenizers, w.run.now, t, vs),
                ),
                LowersSays::Test(t) => tidy_test(t) ==> worth(
                    w,
                    r,
                    here,
                    meaning::as_value(row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)),
                ),
                _ => true,
            }
}

/// Whether a term has no key that its row has not, where the row is no hole, and is no
/// constant and no column where the row is a test.
pub(super) open spec fn row_keys(row: EntrySays, r: Term) -> bool {
    &&& row.lowers is Test ==> plainly(r.formal()) && get(r.formal(), "const"@) is None && get(
        r.formal(),
        "field"@,
    ) is None
    &&& row.lowers matches LowersSays::Term(t) ==> (row.absent is None && tidy(t) && t is Object
        && hole_of(t) is None && get(t, "row"@) is None ==> {
        &&& plainly(r.formal())
        &&& forall|key: Text| get(t, key) is None ==> #[trigger] get(r.formal(), key) is None
    })
}

/// Whether a term is plain, and no constant, column or truth value where its row is a
/// term that is none, and no constant or column where it is a test.
pub(super) open spec fn row_bare(row: EntrySays, r: Term) -> bool {
    &&& row.lowers is Test ==> plainly(r.formal()) && get(r.formal(), "const"@) is None && get(
        r.formal(),
        "field"@,
    ) is None
    &&& row.lowers matches LowersSays::Term(t) ==> (row.absent is None && tidy(t) && t is Object
        && hole_of(t) is None && get(t, "row"@) is None ==> {
        &&& plainly(r.formal())
        &&& get(t, "const"@) is None && get(t, "field"@) is None ==> get(
            r.formal(),
            "const"@,
        ) is None && get(r.formal(), "field"@) is None
        &&& get(t, "bool"@) is None ==> get(r.formal(), "bool"@) is None
    })
}

/// Whether some holes are filled with some arguments.
pub(super) open spec fn holes_hold(holes: Seq<Given>, args: Seq<Val>) -> bool {
    &&& holes.len() == args.len()
    &&& forall|i: int|
        0 <= i < args.len() ==> (#[trigger] holes[i]).term.formal() == args[i].term.formal()
}

/// A row's term, filled.
pub(super) proof fn lemma_term_over(
    row: EntrySays,
    t: formal::Json,
    args: Seq<Val>,
    holes: Seq<Given>,
    r: Term,
)
    requires
        row.lowers == LowersSays::Term(t),
        holes_hold(holes, args),
        expression_gives(t, row.absent, holes, r.formal()),
    ensures
        row_worth(row, args, r),
        row_keys(row, r),
{
    if row.absent is None && tidy(t) && t is Object && hole_of(t) is None && get(
        t,
        "row"@,
    ) is None {
        lemma_row_keys(t, holes, r);
    }
    assert forall|w: World, at: Scope, vs: Seq<Value>|
        #![trigger args_worth(w, args, at, vs)]
        admits(w.module, w.env) && args_worth(w, args, at, vs) && tidy(t)
            && row.absent is None implies stays_worth(
        w,
        r,
        at,
        row_value(w.env, w.module.tokenizers, w.run.now, t, vs),
    ) by {
        lemma_holes_worth(w, args, holes, at, vs);
        lemma_row_worth(w, t, holes, at, vs, r);
    }
}

/// A row's test, filled, as a value.
pub(super) proof fn lemma_test_over(
    row: EntrySays,
    t: formal::Json,
    args: Seq<Val>,
    holes: Seq<Given>,
    p: Predicate,
    r: Term,
)
    requires
        row.lowers == LowersSays::Test(t),
        holes_hold(holes, args),
        expression_gives(t, None, holes, p.formal()),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Bool(q) && says(p.formal(), *q)),
        get(r.formal(), "bool"@) == Some(p.formal()),
    ensures
        row_worth(row, args, r),
        row_unwraps(row, args, r),
{
    assert forall|p2: Predicate, w: World, at: Scope, vs: Seq<Value>|
        #![trigger stays_truth(w, p2, at, row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)), args_worth(w, args, at, vs)]
        get(r.formal(), "bool"@) == Some(p2.formal()) && admits(w.module, w.env) && args_worth(
            w,
            args,
            at,
            vs,
        ) && tidy_test(t) implies stays_truth(
        w,
        p2,
        at,
        row_truth(w.env, w.module.tokenizers, w.run.now, t, vs),
    ) by {
        lemma_holes_worth(w, args, holes, at, vs);
        lemma_row_truth(w, t, holes, at, vs, p2);
    }
    assert forall|w: World, at: Scope, vs: Seq<Value>|
        #![trigger args_worth(w, args, at, vs)]
        admits(w.module, w.env) && args_worth(w, args, at, vs) && tidy_test(t) implies stays_worth(
        w,
        r,
        at,
        meaning::as_value(row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)),
    ) by {
        lemma_holes_worth(w, args, holes, at, vs);
        lemma_row_truth(w, t, holes, at, vs, p);
        lemma_as_value(w, p, r, at, row_truth(w.env, w.module.tokenizers, w.run.now, t, vs));
    }
}

/// An element that a row may bind hides nothing that is held.
proof fn lemma_still_holding(
    here: Scope,
    held: Seq<(String, Term)>,
    kept: Seq<Value>,
    name: Text,
    n: nat,
    v: Value,
)
    requires
        holding(here, held, kept),
        may_bind(name),
        forall|k: int| 0 <= k < held.len() ==> is_once((#[trigger] held[k]).0@),
    ensures
        holding(here.element(n, name, v), held, kept),
{
    assert forall|k: int| 0 <= k < held.len() implies (#[trigger] held[k]).0@ != name by {
        reveal_strlit("once");
        assert(is_once(held[k].0@));
        let m = choose|m: int| 0 <= m && held[k].0@ == #[trigger] once_name(m);
        assert(held_name(once_name(m)));
    }
}

/// A row filled with arguments that are held, where the elements hold them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_over_under(
    row: EntrySays,
    args: Seq<Val>,
    holes: Seq<Given>,
    p: Option<Predicate>,
    r: Term,
)
    requires
        holes_hold(holes, args),
        match row.lowers {
            LowersSays::Term(t) => expression_gives(t, row.absent, holes, r.formal()),
            LowersSays::Test(t) => p matches Some(p) && expression_gives(t, None, holes, p.formal())
                && forall|x: means::Term| #[trigger]
                says_term(r.formal(), x) ==> (x matches means::Term::Bool(q) && says(
                    p.formal(),
                    *q,
                )),
            _ => true,
        },
    ensures
        row_worth_under(row, args, r),
{
    assert forall|
        w: World,
        at: Scope,
        held: Seq<(String, Term)>,
        kept: Seq<Value>,
        vs: Seq<Value>,
        here: Scope,
    |
        #![trigger args_under(w, args, at, held, kept, vs), holding(here, held, kept)]
        admits(w.module, w.env) && args_under(w, args, at, held, kept, vs) && elsewhere(here, at)
            && holding(here, held, kept) implies match row.lowers {
        LowersSays::Term(t) => tidy(t) && row.absent is None ==> worth(
            w,
            r,
            here,
            row_value(w.env, w.module.tokenizers, w.run.now, t, vs),
        ),
        LowersSays::Test(t) => tidy_test(t) ==> worth(
            w,
            r,
            here,
            meaning::as_value(row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)),
        ),
        _ => true,
    } by {
        let keep = |s: Scope| holding(s, held, kept);
        assert forall|i: int| 0 <= i < vs.len() implies plainly((#[trigger] holes[i]).term.formal())
            && forall|there: Scope| #[trigger]
            within(there, at, keep) ==> worth(w, holes[i].term, there, vs[i]) by {
            assert(plainly(args[i].term.formal()));
            assert forall|there: Scope| #[trigger] within(there, at, keep) implies worth(
                w,
                holes[i].term,
                there,
                vs[i],
            ) by {
                assert(holding(there, held, kept));
                assert(worth(w, args[i].term, there, vs[i]));
            }
        }
        assert forall|b: Scope, name: Text, i: nat, v: Value|
            keep(b) && may_bind(name) implies #[trigger] keep(b.element(i, name, v)) by {
            lemma_still_holding(b, held, kept, name, i, v);
        }
        assert(within(here, at, keep));
        match row.lowers {
            LowersSays::Term(t) => if tidy(t) && row.absent is None {
                lemma_row_worth_kept(w, t, holes, at, keep, vs, r);
            },
            LowersSays::Test(t) => if tidy_test(t) {
                let p = p->Some_0;
                lemma_row_truth_kept(w, t, holes, at, keep, vs, p);
                let truth = row_truth(w.env, w.module.tokenizers, w.run.now, t, vs);
                lemma_as_value_here(w, p, r, here, truth);
            },
            _ => {},
        }
    }
}

/// Arguments that are held are worth, where the elements hold them, what they were.
#[verifier::spinoff_prover]
proof fn lemma_under_held(
    w: World,
    at: Scope,
    args: Seq<Val>,
    copy: Seq<Val>,
    now: Seq<Val>,
    held: Seq<(String, Term)>,
    vs: Seq<Value>,
) -> (kept: Seq<Value>)
    requires
        copy.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> (#[trigger] copy[i]).term.formal() == args[i].term.formal(),
        held_as(copy, now, held),
        args_worth(w, args, at, vs),
    ensures
        args_under(w, now, at, held, kept, vs),
        kept.len() == held.len(),
        forall|k: int|
            0 <= k < held.len() ==> stays_worth(w, (#[trigger] held[k]).1, at, kept[k])
                && held[k].0@.len() > 0,
{
    assert forall|i: int| 0 <= i < copy.len() implies plainly((#[trigger] copy[i]).term.formal())
        && stays_worth(w, copy[i].term, at, vs[i]) by {
        assert(plainly(args[i].term.formal()) && stays_worth(w, args[i].term, at, vs[i]));
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            copy[i].term,
            here,
            vs[i],
        ) by {
            assert(worth(w, args[i].term, here, vs[i]));
        }
    }
    let kept = lemma_held(w, at, copy, now, held, vs);
    assert forall|k: int| 0 <= k < held.len() implies is_once((#[trigger] held[k]).0@)
        && held[k].0@.len() > 0 by {
        reveal_strlit("once");
        let n = choose|n: int|
            0 <= n < copy.len() && held[k].0@ == once_name(n) && held[k].1.formal() == (
            #[trigger] copy[n]).term.formal();
        assert(held[k].0@ == once_name(n));
    }
    assert forall|i: int| 0 <= i < now.len() implies plainly((#[trigger] now[i]).term.formal())
        && forall|here: Scope|
        elsewhere(here, at) && #[trigger] holding(here, held, kept) ==> worth(
            w,
            now[i].term,
            here,
            vs[i],
        ) by {
        assert(plainly(copy[i].term.formal()));
        assert forall|here: Scope|
            elsewhere(here, at) && #[trigger] holding(here, held, kept) implies worth(
            w,
            now[i].term,
            here,
            vs[i],
        ) by {}
    }
    assert(args_under(w, now, at, held, kept, vs));
    kept
}

/// Whether a term is worth what a column holds of what a row gives for the values of its
/// arguments. `alone` says that it is asked of lists of one value at most.
pub(super) open spec fn row_settles(row: EntrySays, args: Seq<Val>, r: Term, alone: bool) -> bool {
    forall|w: World, at: Scope, vs: Seq<Value>|
        #![trigger args_worth(w, args, at, vs)]
        admits(w.module, w.env) && args_worth(w, args, at, vs) ==> (
        row.lowers matches LowersSays::Term(t) ==> {
            let v = row_value(w.env, w.module.tokenizers, w.run.now, t, vs);
            tidy(t) && row.absent is None && plain_items(v) && (alone ==> !(meaning::held(
                v,
            ) is List)) ==> stays_worth(w, r, at, meaning::held(v))
        })
}

/// The row over arguments that are held, what a column holds of it, and what is held around
/// that.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_settles(
    row: EntrySays,
    args: Seq<Val>,
    copy: Seq<Val>,
    now: Seq<Val>,
    held: Seq<(String, Term)>,
    of: Term,
    body: Term,
    r: Term,
)
    requires
        copy.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> (#[trigger] copy[i]).term.formal() == args[i].term.formal(),
        held_as(copy, now, held),
        row_worth_under(row, now, of),
        settles(of, body, false),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, held, at, kept, v) ==> stays_worth(w, r, at, v),
    ensures
        row_settles(row, args, r, false),
{
    assert forall|w: World, at: Scope, vs: Seq<Value>|
        #![trigger args_worth(w, args, at, vs)]
        admits(w.module, w.env) && args_worth(w, args, at, vs) implies (
    row.lowers matches LowersSays::Term(t) ==> {
        let v = row_value(w.env, w.module.tokenizers, w.run.now, t, vs);
        tidy(t) && row.absent is None && plain_items(v) ==> stays_worth(w, r, at, meaning::held(v))
    }) by {
        if let LowersSays::Term(t) = row.lowers {
            let v = row_value(w.env, w.module.tokenizers, w.run.now, t, vs);
            if tidy(t) && row.absent is None && plain_items(v) {
                let kept = lemma_under_held(w, at, args, copy, now, held, vs);
                assert forall|here: Scope|
                    #![trigger worth(w, body, here, meaning::held(v))]
                    elsewhere(here, at) && holding(here, held, kept) implies worth(
                    w,
                    body,
                    here,
                    meaning::held(v),
                ) by {
                    assert(worth(w, of, here, v));
                }
                assert(premises(w, body, held, at, kept, meaning::held(v)));
            }
        }
    }
}

/// A row over arguments of which the large ones are held, with what holds them around
/// it, is worth what the row is over the arguments.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_bound(
    row: EntrySays,
    args: Seq<Val>,
    copy: Seq<Val>,
    now: Seq<Val>,
    held: Seq<(String, Term)>,
    body: Term,
    r: Term,
)
    requires
        copy.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> (#[trigger] copy[i]).term.formal() == args[i].term.formal(),
        held_as(copy, now, held),
        row_worth_under(row, now, body),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, held, at, kept, v) ==> stays_worth(w, r, at, v),
    ensures
        row_worth(row, args, r),
{
    assert forall|w: World, at: Scope, vs: Seq<Value>|
        #![trigger args_worth(w, args, at, vs)]
        admits(w.module, w.env) && args_worth(w, args, at, vs) implies match row.lowers {
        LowersSays::Term(t) => tidy(t) && row.absent is None ==> stays_worth(
            w,
            r,
            at,
            row_value(w.env, w.module.tokenizers, w.run.now, t, vs),
        ),
        LowersSays::Test(t) => tidy_test(t) ==> stays_worth(
            w,
            r,
            at,
            meaning::as_value(row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)),
        ),
        _ => true,
    } by {
        let kept = lemma_under_held(w, at, args, copy, now, held, vs);
        let v = match row.lowers {
            LowersSays::Term(t) => row_value(w.env, w.module.tokenizers, w.run.now, t, vs),
            LowersSays::Test(t) => meaning::as_value(
                row_truth(w.env, w.module.tokenizers, w.run.now, t, vs),
            ),
            _ => Value::Missing,
        };
        let says_so = match row.lowers {
            LowersSays::Term(t) => tidy(t) && row.absent is None,
            LowersSays::Test(t) => tidy_test(t),
            _ => false,
        };
        if says_so {
            assert forall|here: Scope|
                #![trigger worth(w, body, here, v)]
                elsewhere(here, at) && holding(here, held, kept) implies worth(
                w,
                body,
                here,
                v,
            ) by {}
            assert(premises(w, body, held, at, kept, v));
        }
    }
}

/// What is said of the predicate of a row over the arguments that are held is said of the
/// row over the arguments, where none was held.
pub(super) proof fn lemma_unwraps_held(
    row: EntrySays,
    args: Seq<Val>,
    copy: Seq<Val>,
    now: Seq<Val>,
    held: Seq<(String, Term)>,
    body: Term,
    r: Term,
)
    requires
        copy.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> (#[trigger] copy[i]).term.formal() == args[i].term.formal(),
        held_as(copy, now, held),
        row_unwraps(row, now, body),
        held.len() == 0 ==> r.formal() == body.formal(),
        held.len() > 0 ==> get(r.formal(), "bool"@) is None,
    ensures
        row_unwraps(row, args, r),
{
    if held.len() == 0 {
        if let LowersSays::Test(t) = row.lowers {
            assert forall|p: Predicate, w: World, at: Scope, vs: Seq<Value>|
                #![trigger stays_truth(w, p, at, row_truth(w.env, w.module.tokenizers, w.run.now, t, vs)), args_worth(w, args, at, vs)]
                get(r.formal(), "bool"@) == Some(p.formal()) && admits(w.module, w.env)
                    && args_worth(w, args, at, vs) && tidy_test(t) implies stays_truth(
                w,
                p,
                at,
                row_truth(w.env, w.module.tokenizers, w.run.now, t, vs),
            ) by {
                assert forall|i: int| 0 <= i < now.len() implies plainly(
                    (#[trigger] now[i]).term.formal(),
                ) && stays_worth(w, now[i].term, at, vs[i]) by {
                    assert(copy[i].term.formal() == args[i].term.formal());
                    assert(now[i].term.formal() == copy[i].term.formal());
                    assert(stays_worth(w, args[i].term, at, vs[i]));
                    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                        w,
                        now[i].term,
                        here,
                        vs[i],
                    ) by {
                        assert(worth(w, args[i].term, here, vs[i]));
                    }
                }
                assert(args_worth(w, now, at, vs));
            }
        }
    }
}

/// Whether these are the arguments of `-x` or `%`, and the sign it is asked by.
pub(super) open spec fn is_operator(name: Text, called: Text, args: nat) -> bool {
    name == "neg"@ && called == "-"@ && args == 1 || name == "mod"@ && called == "%"@ && args == 2
}

/// What the meaning says the row of `-x` or `%` gives is the row's value, and what the
/// engine answers where it is asked for the operator.
proof fn lemma_operator_gives(q: Asked, name: Text, called: Text, values: Seq<Value>)
    requires
        is_operator(name, called, values.len()),
        plain_operator(name),
        rows_hold(),
        operators_answer(q.env, q.own, q.now),
    ensures
        meaning::of_row(q, "operator"@, name, values) == row_value(
            q.env,
            q.own,
            q.now,
            meaning::row_of("operator"@, name),
            values,
        ),
        meaning::of_row(q, "operator"@, name, values) == answer(
            q.env,
            meaning::upper(called),
            values,
        ),
{
    reveal(operators_answer);
    reveal_strlit("neg");
    reveal_strlit("mod");
    let given = meaning::by_row(q.env, q.own, q.now, "operator"@, name, values);
    if values.len() == 1 {
        assert(values =~= seq![values[0]]);
        assert(given == negation_row(q.env, q.own, q.now, values[0]));
    } else {
        assert(values =~= seq![values[0], values[1]]);
        assert(given == rest_row(q.env, q.own, q.now, values[0], values[1]));
    }
    assert(!(given is List));
}

/// The box of a call of some terms is worth what the engine answers for their values.
pub(super) proof fn lemma_asked_stays(
    w: World,
    r: Term,
    at: Scope,
    called: Text,
    args: Seq<Val>,
    values: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        args_worth(w, args, at, values),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> asks(x, called, args.map_values(|x: Val| x.term)),
    ensures
        stays_worth(w, r, at, answer(w.env, called, values)),
{
    let terms = args.map_values(|x: Val| x.term);
    let given = answer(w.env, called, values);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, r, here, given) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            here,
            given,
        ) by {
            assert forall|i: int| 0 <= i < terms.len() implies plainly(
                (#[trigger] terms[i]).formal(),
            ) && worth(w, terms[i], here, values[i]) by {
                assert(plainly(args[i].term.formal()));
                assert(stays_worth(w, args[i].term, at, values[i]));
            }
            lemma_asks_worth(w, x, called, terms, here, values);
        }
    }
}

/// The row of `-x` or `%`, filled, or the engine asked for the operator, gives what the
/// meaning says the row gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_operator_row(
    l: Lower<'_>,
    r: Val,
    name: Text,
    called: Text,
    args: Seq<Val>,
    boxed: bool,
)
    requires
        is_operator(name, called, args.len()),
        plain_operator(name),
        plainly(r.term.formal()),
        const_of(r.term) is None && column_in(r.term) is None,
        boxed ==> forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> asks(
                x,
                meaning::upper(called),
                args.map_values(|x: Val| x.term),
            ),
        !boxed ==> row_worth(row_of_operator(name)->0, args, r.term),
    ensures
        filled_row(l, r, "operator"@, name, args),
{
    hide(meaning::of_row);
    hide(asks);
    hide(plainly);
    hide(stays_worth);
    let of = "operator"@;
    assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
        #![trigger stays_worth(w, r.term, at, meaning::of_row(q, of, name, values))]
        fits(l, q, w, at) && holds_values(w, at, args, values) implies stays_worth(
        w,
        r.term,
        at,
        meaning::of_row(q, of, name, values),
    ) by {
        lemma_operator_gives(q, name, called, values);
        assert(args_worth(w, args, at, values)) by {
            assert forall|i: int| 0 <= i < args.len() implies plainly(
                (#[trigger] args[i]).term.formal(),
            ) && stays_worth(w, args[i].term, at, values[i]) by {}
        }
        if boxed {
            lemma_asked_stays(w, r.term, at, meaning::upper(called), args, values);
        }
    }
}

/// What the holes are filled with is worth what the arguments are.
proof fn lemma_holes_worth(w: World, args: Seq<Val>, holes: Seq<Given>, at: Scope, vs: Seq<Value>)
    requires
        holes_hold(holes, args),
        args_worth(w, args, at, vs),
    ensures
        forall|i: int|
            0 <= i < vs.len() ==> plainly((#[trigger] holes[i]).term.formal()) && stays_worth(
                w,
                holes[i].term,
                at,
                vs[i],
            ),
{
    assert forall|i: int| 0 <= i < vs.len() implies plainly((#[trigger] holes[i]).term.formal())
        && stays_worth(w, holes[i].term, at, vs[i]) by {
        assert(plainly(args[i].term.formal()));
        assert(holes[i].term.formal() == args[i].term.formal());
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            holes[i].term,
            here,
            vs[i],
        ) by {
            assert(worth(w, args[i].term, here, vs[i]));
        }
    }
}

} // verus!
