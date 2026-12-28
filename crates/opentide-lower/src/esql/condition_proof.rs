//! What the proofs of ES|QL's conditions share: what a predicate that was just
//! made comes to in every scope that differs in its elements alone.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Expr, Says};
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::spelled;
use opentide_semantics::truth::{Truth, not};
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

use super::expr::{Lower, Stands};
use super::fits::{
    covered, fits, gives_expr, keeps, said_of, steady, steady_under, truth_match, truth_of,
};
use super::meaning::{self, Asked};
use super::value::Val;
use crate::form::Chosen as _;
use crate::form::{Constant, Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, compares, dressed, each, lemma_plain_options, lemma_test, put_in, says, says_term,
};
use crate::told::exact::{
    as_known, comes_to, lemma_dressed_may, lemma_literal_comes, lemma_not_only,
    lemma_present_comes, lemma_truth_comes, only,
};
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
use crate::told::{gives, lemma_constant_worth, lemma_plain_gives, there, worth};
use crate::words::{Elements, Truth as Word};

verus! {

/// What fits one state fits one that a lowering of a part left.
pub(super) proof fn lemma_kept(before: Lower<'_>, after: Lower<'_>, q: Asked, w: World, at: Scope)
    requires
        keeps(before, after),
    ensures
        fits(before, q, w, at) <==> fits(after, q, w, at),
{
}

/// Where a draft is, and how it was written, changes nothing of what it comes to.
pub(super) proof fn lemma_stays_dressed(w: World, r: Predicate, of: Predicate, at: Scope, t: Truth)
    requires
        dressed(r.formal(), of.formal()),
        stays_truth(w, of, at, t),
    ensures
        stays_truth(w, r, at, t),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        lemma_dressed_may(w, r, of, here, only(t));
    }
}

/// The `not` of a predicate that comes to `t`.
pub(super) proof fn lemma_stays_not(w: World, r: Predicate, of: Predicate, at: Scope, t: Truth)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
        stays_truth(w, of, at, t),
    ensures
        stays_truth(w, r, at, not(t)),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(not(t)),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(not(t)),
        ) by {
            lemma_not_only(w, *p->Not_0, here, t);
        }
    }
}

/// A literal comes to itself.
pub(super) proof fn lemma_stays_literal(w: World, r: Predicate, at: Scope, t: Truth)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> p == means::Predicate::Lit(t),
    ensures
        stays_truth(w, r, at, t),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            lemma_literal_comes(w, t, here);
        }
    }
}

/// `present` of a term is whether it has a value.
pub(super) proof fn lemma_stays_present(w: World, r: Predicate, of: Term, at: Scope, v: Value)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        stays_worth(w, of, at, v),
    ensures
        stays_truth(w, r, at, as_known(there(v))),
{
    let t = as_known(there(v));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert(worth(w, of, here, v));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            if let means::Predicate::Present(x, empty) = p {
                assert(gives(w, x, here, v));
                lemma_present_comes(w, x, here, v);
            }
        }
    }
}

/// `truth` of a term is the truth value its value stands for.
pub(super) proof fn lemma_stays_truth_of(w: World, r: Predicate, of: Term, at: Scope, v: Value)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                of.formal(),
                x,
            )),
        stays_worth(w, of, at, v),
    ensures
        stays_truth(w, r, at, meaning::as_truth(v)),
{
    let t = meaning::as_truth(v);
    assert(t == spelled::as_truth(one(v)));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert(worth(w, of, here, v));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            if let means::Predicate::Truth(x) = p {
                assert(gives(w, x, here, v));
                lemma_truth_comes(w, x, here, v);
            }
        }
    }
}

/// Whether a value reads the same in two places that differ in nothing the
/// meaning asks of.
pub(super) proof fn lemma_steady(q: Asked, a: Stands, b: Stands, of: Expr)
    requires
        a.choosing == b.choosing,
        a.several == b.several,
        steady(q, a, of),
    ensures
        steady(q, b, of),
    decreases of,
{
    match of.says {
        Says::List(items) => {
            assert forall|i: int| 0 <= i < items@.len() implies steady(
                q,
                b,
                (#[trigger] items@[i]).1,
            ) by {
                lemma_steady(q, a, b, items@[i].1);
            }
        },
        Says::Minus(x) => lemma_steady(q, a, b, *x),
        Says::Cast(x, _) => lemma_steady(q, a, b, *x),
        Says::Not(x) => lemma_steady(q, a, b, *x),
        Says::IsNull(x, _) => lemma_steady(q, a, b, *x),
        Says::Chain(first, rest) => {
            lemma_steady(q, a, b, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies steady(
                q,
                b,
                (#[trigger] rest@[i]).1,
            ) by {
                lemma_steady(q, a, b, rest@[i].1);
            }
        },
        Says::Call(c) => {
            assert forall|i: int| 0 <= i < c.args@.len() implies steady(
                q,
                b,
                #[trigger] c.args@[i],
            ) by {
                lemma_steady(q, a, b, c.args@[i]);
            }
        },
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies steady(
                q,
                b,
                #[trigger] parts@[i],
            ) by {
                lemma_steady(q, a, b, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies steady(
                q,
                b,
                #[trigger] parts@[i],
            ) by {
                lemma_steady(q, a, b, parts@[i]);
            }
        },
        Says::Compare(_, left, right) => {
            lemma_steady(q, a, b, *left);
            lemma_steady(q, a, b, *right);
        },
        Says::In(x, _, values) => {
            lemma_steady(q, a, b, *x);
            assert forall|i: int| 0 <= i < values@.len() implies steady(
                q,
                b,
                #[trigger] values@[i],
            ) by {
                lemma_steady(q, a, b, values@[i]);
            }
        },
        Says::InQuery(x, _, _) => lemma_steady(q, a, b, *x),
        Says::InTuples(operands, _) => {
            assert forall|i: int| 0 <= i < operands@.len() implies steady(
                q,
                b,
                #[trigger] operands@[i],
            ) by {
                lemma_steady(q, a, b, operands@[i]);
            }
        },
        Says::Like(like) => {
            lemma_steady(q, a, b, *like.of);
            assert forall|i: int| 0 <= i < like.patterns@.len() implies steady(
                q,
                b,
                #[trigger] like.patterns@[i],
            ) by {
                lemma_steady(q, a, b, like.patterns@[i]);
            }
        },
        Says::Match(field, asked) => {
            lemma_steady(q, a, b, *field);
            lemma_steady(q, a, b, *asked);
        },
        _ => {},
    }
}

/// The same of the values under a condition.
pub(super) proof fn lemma_steady_under(q: Asked, a: Stands, b: Stands, of: Expr)
    requires
        a.choosing == b.choosing,
        a.several == b.several,
        steady_under(q, a, of),
    ensures
        steady_under(q, b, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies steady_under(
                q,
                b,
                #[trigger] parts@[i],
            ) by {
                lemma_steady_under(q, a, b, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies steady_under(
                q,
                b,
                #[trigger] parts@[i],
            ) by {
                lemma_steady_under(q, a, b, parts@[i]);
            }
        },
        Says::Not(x) => lemma_steady_under(q, a, b, *x),
        Says::Compare(_, left, right) => {
            lemma_steady(q, a, b, *left);
            lemma_steady(q, a, b, *right);
        },
        Says::In(x, _, values) => {
            lemma_steady(q, a, b, *x);
            assert forall|i: int| 0 <= i < values@.len() implies steady(
                q,
                b,
                #[trigger] values@[i],
            ) by {
                lemma_steady(q, a, b, values@[i]);
            }
        },
        Says::InQuery(x, _, _) => lemma_steady(q, a, b, *x),
        Says::InTuples(operands, _) => {
            assert forall|i: int| 0 <= i < operands@.len() implies steady(
                q,
                b,
                #[trigger] operands@[i],
            ) by {
                lemma_steady(q, a, b, operands@[i]);
            }
        },
        Says::IsNull(x, _) => lemma_steady(q, a, b, *x),
        Says::Like(like) => {
            lemma_steady(q, a, b, *like.of);
            assert forall|i: int| 0 <= i < like.patterns@.len() implies steady(
                q,
                b,
                #[trigger] like.patterns@[i],
            ) by {
                lemma_steady(q, a, b, like.patterns@[i]);
            }
        },
        Says::Match(field, asked) => {
            lemma_steady(q, a, b, *field);
            lemma_steady(q, a, b, *asked);
        },
        _ => lemma_steady(q, a, b, of),
    }
}

/// `AND`, `OR` and `NOT` say the same under a `NOT` as elsewhere.
pub(super) proof fn lemma_truth_same(
    l: Lower<'_>,
    r: Predicate,
    of: Expr,
    stands: Stands,
    whole: Stands,
)
    requires
        of.says is All || of.says is Any || of.says is Not,
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        !stands.under_not,
        truth_of(l, r, of, stands),
    ensures
        truth_of(l, r, of, whole),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, whole.choosing, of) && steady_under(q, whole, of)
            && super::fits::agrees_condition(q, of) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, of, whole),
    ) by {
        lemma_steady_under(q, whole, stands, of);
        assert(stays_truth(w, r, at, said_of(q, of, stands)));
    }
}

/// A predicate at its place says what it said.
pub(super) proof fn lemma_truth_dressed(
    l: Lower<'_>,
    r: Predicate,
    of: Predicate,
    expr: Expr,
    stands: Stands,
)
    requires
        dressed(r.formal(), of.formal()),
        truth_of(l, of, expr, stands),
    ensures
        truth_of(l, r, expr, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, expr) && steady_under(q, stands, expr)
            && super::fits::agrees_condition(q, expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, stands),
    ) by {
        assert(stays_truth(w, of, at, said_of(q, expr, stands)));
        lemma_stays_dressed(w, r, of, at, said_of(q, expr, stands));
    }
}

/// `NOT x` is the `not` of what `x` gives where it stands under a `NOT`.
pub(super) proof fn lemma_truth_negated(
    l: Lower<'_>,
    r: Predicate,
    of: Predicate,
    x: Expr,
    stands: Stands,
)
    requires
        truth_of(l, of, x, Stands { under_not: true, ..stands }),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
    ensures
        forall|whole: Expr|
            (whole.says matches Says::Not(y) && *y == x) ==> #[trigger] truth_of(
                l,
                r,
                whole,
                Stands { under_not: false, ..stands },
            ),
{
    let out = Stands { under_not: false, ..stands };
    assert forall|whole: Expr|
        (whole.says matches Says::Not(y) && *y == x) implies #[trigger] truth_of(
        l,
        r,
        whole,
        out,
    ) by {
        assert forall|q: Asked, w: World, at: Scope|
            fits(l, q, w, at) && covered(q, out.choosing, whole) && steady_under(q, out, whole)
                && super::fits::agrees_condition(q, whole) implies #[trigger] stays_truth(
            w,
            r,
            at,
            said_of(q, whole, out),
        ) by {
            if fits(l, q, w, at) && covered(q, out.choosing, whole) && steady_under(q, out, whole)
                && super::fits::agrees_condition(q, whole) {
                lemma_truth_negated_at(l, r, of, x, stands, whole, q, w, at);
            }
        }
    }
}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_truth_negated_at(
    l: Lower<'_>,
    r: Predicate,
    of: Predicate,
    x: Expr,
    stands: Stands,
    whole: Expr,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        truth_of(l, of, x, Stands { under_not: true, ..stands }),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
        whole.says matches Says::Not(y) && *y == x,
        fits(l, q, w, at),
        covered(q, stands.choosing, whole),
        steady_under(q, Stands { under_not: false, ..stands }, whole),
        super::fits::agrees_condition(q, whole),
    ensures
        stays_truth(w, r, at, said_of(q, whole, Stands { under_not: false, ..stands })),
{
    let under = Stands { under_not: true, ..stands };
    let out = Stands { under_not: false, ..stands };
    reveal_with_fuel(super::fits::everywhere, 2);
    assert(covered(q, out.choosing, x));
    assert(super::fits::agrees_condition(q, x));
    assert(steady_under(q, out, x));
    lemma_steady_under(q, out, under, x);
    let t = said_of(q, x, under);
    assert(stays_truth(w, of, at, t));
    lemma_stays_not(w, r, of, at, t);
    meaning::lemma_truth_of_value(meaning::negation_truth(q, x));
    meaning::lemma_truth_of_value(meaning::holds(q, x));
    assert(not(t) == said_of(q, whole, out));
}

/// `IS NULL` and `IS NOT NULL` ask whether the operand has a value.
pub(super) proof fn lemma_truth_is_null(
    l: Lower<'_>,
    of: Val,
    present: Predicate,
    r: Predicate,
    expr: Expr,
    operand: Expr,
    negated: bool,
    stands: Stands,
    whole: Stands,
)
    requires
        expr.says matches Says::IsNull(x, n) && *x == operand && n == negated,
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        !stands.under_not,
        gives_expr(l, of, operand, stands),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(of.term.formal(), x) && empty == means::Choice::Set(false)),
        negated ==> r == present,
        !negated ==> forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                present.formal(),
                *q,
            )),
    ensures
        truth_of(l, r, expr, whole),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && super::fits::agrees_condition(q, expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        if fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && super::fits::agrees_condition(q, expr) {
            lemma_truth_is_null_at(
                l,
                of,
                present,
                r,
                expr,
                operand,
                negated,
                stands,
                whole,
                q,
                w,
                at,
            );
        }
    }
}

/// What the lowering gives of an expression is worth, where it is asked.
#[verifier::spinoff_prover]
proof fn lemma_given_worth(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_expr(l, r, of, stands),
        !super::fits::written_only(of),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
{
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady);
    hide(super::fits::typed);
    hide(super::fits::shaped);
    hide(meaning::value);
    hide(stays_worth);
}

/// [`lemma_truth_is_null`] where the condition is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_truth_is_null_at(
    l: Lower<'_>,
    of: Val,
    present: Predicate,
    r: Predicate,
    expr: Expr,
    operand: Expr,
    negated: bool,
    stands: Stands,
    whole: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        expr.says matches Says::IsNull(x, n) && *x == operand && n == negated,
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        !stands.under_not,
        gives_expr(l, of, operand, stands),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(of.term.formal(), x) && empty == means::Choice::Set(false)),
        negated ==> r == present,
        !negated ==> forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                present.formal(),
                *q,
            )),
        fits(l, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
        super::fits::agrees_condition(q, expr),
    ensures
        stays_truth(w, r, at, said_of(q, expr, whole)),
{
    hide(meaning::value);
    hide(said_of);
    hide(stays_worth);
    hide(stays_truth);
    reveal_with_fuel(super::fits::everywhere, 2);
    assert(covered(q, whole.choosing, operand));
    assert(!super::fits::written_only(operand)) by {
        assert(super::fits::agrees_read(expr));
    }
    lemma_steady(q, whole, stands, operand);
    let v = meaning::value(q, operand);
    lemma_given_worth(l, of, operand, stands, q, w, at);
    lemma_stays_present(w, present, of.term, at, v);
    let t = as_known(there(v));
    if !negated {
        lemma_stays_not(w, r, present, at, t);
    }
    lemma_said_is_null(q, expr, operand, negated, whole);
}

/// What `IS NULL` and `IS NOT NULL` say, wherever they stand.
#[verifier::spinoff_prover]
proof fn lemma_said_is_null(q: Asked, expr: Expr, operand: Expr, negated: bool, stands: Stands)
    requires
        expr.says matches Says::IsNull(x, n) && *x == operand && n == negated,
    ensures
        said_of(q, expr, stands) == if negated {
            as_known(there(meaning::value(q, operand)))
        } else {
            not(as_known(there(meaning::value(q, operand))))
        },
{
    assert(meaning::value(q, expr) == Value::Bool(there(meaning::value(q, operand)) == negated));
}

/// What `:` and `MATCH` say, wherever they stand.
#[verifier::spinoff_prover]
proof fn lemma_said_match(q: Asked, expr: Expr, field: Expr, asked: Expr, stands: Stands)
    requires
        expr.says matches Says::Match(x, y) && *x == field && *y == asked,
    ensures
        said_of(q, expr, stands) == meaning::said(
            meaning::matched(q, field, meaning::value(q, asked), false),
        ),
{
}

/// `:`, `MATCH` and `MATCH_PHRASE` written as a condition.
pub(super) proof fn lemma_truth_matched(
    l: Lower<'_>,
    r: Predicate,
    expr: Expr,
    field: Expr,
    asked: Expr,
    stands: Stands,
    whole: Stands,
)
    requires
        expr.says matches Says::Match(x, y) && *x == field && *y == asked,
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        !stands.under_not,
        truth_match(l, r, field, asked, false, stands),
    ensures
        truth_of(l, r, expr, whole),
{
    hide(meaning::value);
    hide(said_of);
    hide(stays_truth);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && super::fits::agrees_condition(q, expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        reveal_with_fuel(super::fits::everywhere, 2);
        assert(covered(q, whole.choosing, field));
        assert(covered(q, whole.choosing, asked));
        lemma_steady(q, whole, stands, field);
        lemma_steady(q, whole, stands, asked);
        let t = meaning::said(meaning::matched(q, field, meaning::value(q, asked), false));
        assert(stays_truth(w, r, at, t));
        lemma_said_match(q, expr, field, asked, whole);
    }
}

/// A value written as a condition.
pub(super) proof fn lemma_truth_as_value(
    l: Lower<'_>,
    of: Val,
    r: Predicate,
    expr: Expr,
    stands: Stands,
    whole: Stands,
)
    requires
        !(expr.says is All || expr.says is Any || expr.says is Not || expr.says is Compare
            || expr.says is In || expr.says is InQuery || expr.says is InTuples
            || expr.says is IsNull || expr.says is Like || expr.says is Match),
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        !stands.under_not,
        gives_expr(l, of, expr, stands),
        forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
            stays_worth(w, of.term, at, v) && (of.one ==> !(v is List)) && (one(v) is Bool || one(
                v,
            ) is Missing || one(v) is List) ==> stays_truth(w, r, at, meaning::as_truth(v)),
    ensures
        truth_of(l, r, expr, whole),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && super::fits::agrees_condition(q, expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        lemma_steady(q, whole, stands, expr);
        let v = meaning::value(q, expr);
        assert(stays_worth(w, of.term, at, v));
        assert(stays_truth(w, r, at, meaning::as_truth(v)));
        meaning::lemma_truth_of_value(meaning::as_truth(v));
        assert(said_of(q, expr, whole) == meaning::as_truth(v));
    }
}

/// The test a value that may be a list makes as a condition: `== true`, unknown
/// where there is none or several.
pub(super) proof fn lemma_stays_test(first: Predicate, r: Predicate, of: Term, yes: Term)
    requires
        compares(
            first.formal(),
            of.formal(),
            Op::Eq(None),
            each(seq![yes]),
            Word::Unknown.formal(),
        ),
        put_in(first.formal(), "elements"@, Elements::Single.chosen(), r.formal()),
        forall|x: means::Term| #[trigger]
            says_term(yes.formal(), x) ==> (x matches means::Term::Const(v)
                && crate::made::constant_says(Constant::Bool(true).says(), v)),
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
            stays_worth(w, of, at, v) && (one(v) is Bool || one(v) is Missing || one(v) is List)
                ==> stays_truth(w, r, at, meaning::as_truth(v)),
{
    assert forall|w: World, at: Scope, v: Value|
        #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
        stays_worth(w, of, at, v) && (one(v) is Bool || one(v) is Missing || one(
            v,
        ) is List) implies stays_truth(w, r, at, meaning::as_truth(v)) by {
        let t = meaning::as_truth(v);
        assert forall|here: Scope| #[trigger]
            elsewhere(here, at) implies crate::told::exact::may_be(w, r, here, only(t)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                here,
                only(t),
            ) by {
                lemma_tested_true(w, first, r, of, yes, here, v, p);
            }
        }
    }
}

/// The same in one place, of one reading.
proof fn lemma_tested_true(
    w: World,
    first: Predicate,
    r: Predicate,
    of: Term,
    yes: Term,
    at: Scope,
    v: Value,
    p: means::Predicate,
)
    requires
        compares(
            first.formal(),
            of.formal(),
            Op::Eq(None),
            each(seq![yes]),
            Word::Unknown.formal(),
        ),
        put_in(first.formal(), "elements"@, Elements::Single.chosen(), r.formal()),
        forall|x: means::Term| #[trigger]
            says_term(yes.formal(), x) ==> (x matches means::Term::Const(v)
                && crate::made::constant_says(Constant::Bool(true).says(), v)),
        worth(w, of, at, v),
        one(v) is Bool || one(v) is Missing || one(v) is List,
        says(r.formal(), p),
    ensures
        comes_to(w, p, at, only(meaning::as_truth(v))),
{
    reveal_strlit("elements");
    reveal_strlit("match");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("as");
    let values = each(seq![yes]);
    let missing = Word::Unknown.formal();
    lemma_plain_options(first.formal(), of.formal(), Op::Eq(None), values, missing);
    lemma_test(first.formal(), r.formal(), of.formal(), Op::Eq(None), values, missing, p);
    Elements::Single.lemma_reads();
    Word::Unknown.lemma_reads();
    let test = p->Test_0;
    assert(gives(w, test.test, at, v));
    assert(values->List_0[0] == yes.formal());
    assert(test.values.len() == 1);
    assert(says_term(yes.formal(), test.values[0]));
    let truth = Value::Bool(true);
    assert(worth(w, yes, at, truth)) by {
        lemma_constant_worth(w, Constant::Bool(true), yes, at);
    }
    assert(gives(w, test.values[0], at, truth));
    crate::told::exact::lemma_test_comes(w, test, at, v, seq![truth]);
    lemma_equal_true(w, test, v);
}

/// What `== true` with one element says of a boolean, a null and a list.
proof fn lemma_equal_true(w: World, p: means::Test, v: Value)
    requires
        p.op is Eq,
        p.case == means::Choice::<opentide_semantics::words::Case>::Set(
            opentide_semantics::words::Case::Exact,
        ),
        p.convert is None,
        p.elements == means::Choice::Set(Elements::Single),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Truth::Unknown),
        p.both_missing == p.missing,
        one(v) is Bool || one(v) is Missing || one(v) is List,
    ensures
        opentide_semantics::test::test(w.env, w.module.tokenizers, p, v, seq![Value::Bool(true)])
            == meaning::as_truth(v),
{
    reveal(opentide_semantics::test::test);
    let e = w.env;
    let own = w.module.tokenizers;
    let given = seq![Value::Bool(true)];
    assert(one(Value::Bool(true)) == Value::Bool(true));
    let against = opentide_semantics::test::compared_with(given, Elements::Single);
    assert(against =~= given);
    let x = one(v);
    let tested = if x is List {
        Value::Missing
    } else {
        x
    };
    let each = against.map_values(
        |a: Value| opentide_semantics::test::compare(e, own, p, tested, a),
    );
    let said = opentide_semantics::test::compare(e, own, p, tested, Value::Bool(true));
    assert(each =~= seq![said]);
    assert(said == meaning::as_truth(v)) by {
        reveal_with_fuel(one, 2);
    }
    assert(opentide_semantics::truth::any(seq![said]) == said) by {
        assert(seq![said][0] == said);
        assert(seq![said].contains(said));
    }
}

} // verus!
