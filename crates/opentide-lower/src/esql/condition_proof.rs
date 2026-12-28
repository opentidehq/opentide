//! What the proofs of ES|QL's conditions share: what a predicate that was just
//! made comes to in every scope that differs in its elements alone.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Compare, Expr, Says};
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::spelled;
use opentide_semantics::text::{Piece, glob, pieces};
use opentide_semantics::truth::{Truth, all, any, not};
use opentide_semantics::value::{Text, Value, one};
use opentide_semantics::words::{Case, Wildcards};
use vstd::prelude::*;

use super::expr::{Lower, Stands};
use super::fits::{
    covered, fits, gives_expr, keeps, said_of, steady, steady_under, truth_match, truth_of,
};
use super::meaning::{self, Asked};
use super::value::{Ty, Val};
use crate::form::Chosen as _;
use crate::form::{Predicate, Term, Value as _};
use crate::made::{dressed, says, says_term};
use crate::told::exact::{
    as_known, comes_to, lemma_all_only, lemma_any_only, lemma_dressed_may, lemma_literal_comes,
    lemma_not_only, lemma_present_comes, lemma_truth_comes, only,
};
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
use crate::told::{gives, there, worth};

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

/// A value that reads the same in one place does in another that chooses rows
/// likewise and asks no more of several.
pub(super) proof fn lemma_steady(q: Asked, a: Stands, b: Stands, of: Expr)
    requires
        a.choosing == b.choosing,
        b.several ==> a.several,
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
        b.several ==> a.several,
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
            implies #[trigger] stays_truth(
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
    hide(said_of);
    hide(stays_truth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, expr) && steady_under(q, stands, expr)
            && !super::fits::written_only(expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, stands),
    ) by {
        assert(stays_truth(w, of, at, said_of(q, expr, stands)));
        lemma_stays_dressed(w, r, of, at, said_of(q, expr, stands));
    }
}

/// What `NOT x` says, where `x` stands under it and is no `NOT` of its own.
#[verifier::spinoff_prover]
proof fn lemma_said_not(q: Asked, whole: Expr, x: Expr, stands: Stands)
    requires
        whole.says matches Says::Not(y) && *y == x,
        !(x.says is Not),
        super::fits::agrees_left(q, whole),
    ensures
        said_of(q, whole, Stands { under_not: false, ..stands }) == not(
            said_of(q, x, Stands { under_not: true, ..stands }),
        ),
{
    let under = Stands { under_not: true, ..stands };
    let out = Stands { under_not: false, ..stands };
    assert(meaning::cased_test(whole) is None);
    meaning::lemma_truth_of_value(meaning::negation_truth(q, x));
    assert(meaning::value(q, whole) == meaning::as_value(meaning::negation_truth(q, x)));
    assert(meaning::holds(q, whole) == meaning::negation_truth(q, x));
    if x.says is All || x.says is Any {
        assert(meaning::cased_test(x) is None);
        if stands.choosing {
            assert(meaning::is_logic(x));
            if exists|column: (Seq<Text>, Text), text: Text| #[trigger]
                meaning::where_left_as(q, x, column, text) {
                let (column, text) = choose|column: (Seq<Text>, Text), text: Text| #[trigger]
                    meaning::where_left_as(q, x, column, text);
                lemma_left_as(q, x, column, text);
            }
        } else {
            if exists|column: (Seq<Text>, Text), text: Text| #[trigger]
                meaning::left_as(x, column, text) {
                let (column, text) = choose|column: (Seq<Text>, Text), text: Text| #[trigger]
                    meaning::left_as(x, column, text);
                assert(meaning::where_left_as(q, x, column, text));
                lemma_left_as(q, x, column, text);
            }
        }
    } else {
        assert forall|column: (Seq<Text>, Text), text: Text| !#[trigger] meaning::where_left_as(
            q,
            x,
            column,
            text,
        ) by {}
        assert(!meaning::is_logic(x));
    }
}

/// `NOT x` is the `not` of what `x` gives where it stands under a `NOT`, where
/// `x` is no `NOT`.
pub(super) proof fn lemma_truth_negated(
    l: Lower<'_>,
    r: Predicate,
    of: Predicate,
    x: Expr,
    stands: Stands,
)
    requires
        !(x.says is Not),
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
                implies #[trigger] stays_truth(w, r, at, said_of(q, whole, out)) by {
            if fits(l, q, w, at) && covered(q, out.choosing, whole) && steady_under(q, out, whole) {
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
        !(x.says is Not),
        truth_of(l, of, x, Stands { under_not: true, ..stands }),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
        whole.says matches Says::Not(y) && *y == x,
        fits(l, q, w, at),
        covered(q, stands.choosing, whole),
        steady_under(q, Stands { under_not: false, ..stands }, whole),
    ensures
        stays_truth(w, r, at, said_of(q, whole, Stands { under_not: false, ..stands })),
{
    hide(meaning::value);
    hide(said_of);
    hide(stays_truth);
    hide(super::fits::fits);
    let under = Stands { under_not: true, ..stands };
    let out = Stands { under_not: false, ..stands };
    lemma_covered_not(q, stands.choosing, whole, x);
    assert(steady_under(q, out, x));
    lemma_steady_under(q, out, under, x);
    let t = said_of(q, x, under);
    assert(stays_truth(w, of, at, t));
    lemma_stays_not(w, r, of, at, t);
    lemma_said_not(q, whole, x, stands);
}

/// What is covered of a `NOT` is covered of what is under it.
#[verifier::spinoff_prover]
proof fn lemma_covered_not(q: Asked, choosing: bool, whole: Expr, x: Expr)
    requires
        whole.says matches Says::Not(y) && *y == x,
        covered(q, choosing, whole),
    ensures
        covered(q, choosing, x),
        super::fits::agrees_left(q, whole),
{
    reveal_with_fuel(super::fits::everywhere, 2);
}

/// The value of `NOT x`, and whether it holds.
#[verifier::spinoff_prover]
proof fn lemma_value_not(q: Asked, of: Expr, x: Expr)
    requires
        of.says matches Says::Not(y) && *y == x,
    ensures
        meaning::value(q, of) == meaning::as_value(meaning::negation_truth(q, x)),
        meaning::holds(q, of) == meaning::negation_truth(q, x),
        x.says matches Says::Not(z) ==> meaning::negation_truth(q, x) == meaning::holds(q, *z),
{
    meaning::lemma_truth_of_value(meaning::negation_truth(q, x));
}

/// What `NOT NOT x` says.
#[verifier::spinoff_prover]
proof fn lemma_said_twice(q: Asked, whole: Expr, of: Expr, x: Expr, stands: Stands)
    requires
        whole.says matches Says::Not(y) && *y == of,
        of.says matches Says::Not(y) && *y == x,
        super::fits::agrees_left(q, of),
    ensures
        said_of(q, whole, Stands { under_not: false, ..stands }) == said_of(
            q,
            x,
            Stands { choosing: stands.choosing, several: false, under_not: false },
        ),
{
    hide(meaning::value);
    hide(meaning::negation_truth);
    hide(meaning::holds);
    assert(meaning::cased_test(whole) is None);
    lemma_value_not(q, whole, of);
    lemma_value_not(q, of, x);
    assert(meaning::holds(q, whole) == meaning::holds(q, x));
    assert forall|column: (Seq<Text>, Text), text: Text| !#[trigger] meaning::where_left_as(
        q,
        of,
        column,
        text,
    ) by {}
    assert(meaning::is_logic(of) == meaning::is_logic(x)) by {
        reveal_with_fuel(meaning::is_logic, 2);
    }
    if stands.choosing {
        reveal_with_fuel(meaning::filtered, 3);
        if meaning::is_logic(x) {
            // Whatever test `x` is left as, it says what `x` says.
            assert forall|column: (Seq<Text>, Text), text: Text| #[trigger]
                meaning::where_left_as(q, x, column, text) implies meaning::filtered(q, x) == not(
                meaning::differs(q, column, text),
            ) by {
                lemma_left_as(q, x, column, text);
            }
        } else {
            match x.says {
                Says::Not(z) => {
                    assert(!meaning::is_logic(*z)) by {
                        reveal_with_fuel(meaning::is_logic, 2);
                    }
                    assert(!(z.says is All) && !(z.says is Any));
                    assert forall|column: (Seq<Text>, Text), text: Text|
                        !#[trigger] meaning::where_left_as(q, *z, column, text) by {}
                },
                _ => {},
            }
            assert(meaning::filtered(q, x) == meaning::holds(q, x));
        }
    }
}

/// `NOT NOT x` is `x`, which is lowered as where no `NOT` stands.
pub(super) proof fn lemma_truth_twice(
    l: Lower<'_>,
    r: Predicate,
    placed: Predicate,
    first: Predicate,
    given: Predicate,
    of: Expr,
    x: Expr,
    stands: Stands,
)
    requires
        of.says matches Says::Not(y) && *y == x,
        truth_of(
            l,
            given,
            x,
            Stands { choosing: stands.choosing, several: false, under_not: false },
        ),
        forall|p: means::Predicate| #[trigger]
            says(first.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                given.formal(),
                *q,
            )),
        dressed(placed.formal(), first.formal()),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                placed.formal(),
                *q,
            )),
    ensures
        forall|whole: Expr|
            (whole.says matches Says::Not(y) && *y == of) ==> #[trigger] truth_of(
                l,
                r,
                whole,
                Stands { under_not: false, ..stands },
            ),
{
    let out = Stands { under_not: false, ..stands };
    assert forall|whole: Expr|
        (whole.says matches Says::Not(y) && *y == of) implies #[trigger] truth_of(
        l,
        r,
        whole,
        out,
    ) by {
        assert forall|q: Asked, w: World, at: Scope|
            fits(l, q, w, at) && covered(q, out.choosing, whole) && steady_under(q, out, whole)
                implies #[trigger] stays_truth(w, r, at, said_of(q, whole, out)) by {
            if fits(l, q, w, at) && covered(q, out.choosing, whole) && steady_under(q, out, whole) {
                lemma_truth_twice_at(l, r, placed, first, given, of, x, stands, whole, q, w, at);
            }
        }
    }
}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_truth_twice_at(
    l: Lower<'_>,
    r: Predicate,
    placed: Predicate,
    first: Predicate,
    given: Predicate,
    of: Expr,
    x: Expr,
    stands: Stands,
    whole: Expr,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says matches Says::Not(y) && *y == x,
        whole.says matches Says::Not(y) && *y == of,
        truth_of(
            l,
            given,
            x,
            Stands { choosing: stands.choosing, several: false, under_not: false },
        ),
        forall|p: means::Predicate| #[trigger]
            says(first.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                given.formal(),
                *q,
            )),
        dressed(placed.formal(), first.formal()),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                placed.formal(),
                *q,
            )),
        fits(l, q, w, at),
        covered(q, stands.choosing, whole),
        steady_under(q, Stands { under_not: false, ..stands }, whole),
    ensures
        stays_truth(w, r, at, said_of(q, whole, Stands { under_not: false, ..stands })),
{
    hide(meaning::value);
    hide(said_of);
    hide(stays_truth);
    hide(super::fits::fits);
    let out = Stands { under_not: false, ..stands };
    let plain = Stands { choosing: stands.choosing, several: false, under_not: false };
    lemma_covered_not(q, stands.choosing, whole, of);
    lemma_covered_not(q, stands.choosing, of, x);
    assert(steady_under(q, out, of));
    assert(steady_under(q, out, x));
    lemma_steady_under(q, out, plain, x);
    let t = said_of(q, x, plain);
    assert(stays_truth(w, given, at, t));
    lemma_stays_not(w, first, given, at, t);
    lemma_stays_dressed(w, placed, first, at, not(t));
    lemma_stays_not(w, r, placed, at, not(t));
    assert(not(not(t)) == t);
    lemma_said_twice(q, whole, of, x, stands);
}

// A lone test of a casing ------------------------------------------------------------
/// What the casing of a column is of, however many calls there are, is read of
/// the column, and its type is `keyword`.
proof fn lemma_cased(q: Asked, of: Expr, column: (Seq<Text>, Text))
    requires
        meaning::cased_column(of) == Some(column),
    ensures
        meaning::is_casing(of),
        meaning::uncased(q, of) == meaning::read(q, column.1),
        meaning::type_of(q.cols, of) == Ty::Text,
        column.0.len() > 0,
        of.says matches Says::Call(c) && c.name@ == column.0[0],
        meaning::column_name(of) is None,
    decreases of,
{
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("case");
    assert(of.says is Call);
    let c = match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    let x = c.args@[0];
    match meaning::column_name(x) {
        Some(name) => {
            assert(meaning::value(q, x) == meaning::read(q, name));
            assert(!meaning::is_casing(x));
            assert(meaning::uncased(q, x) == meaning::value(q, x));
        },
        None => {
            let inner = meaning::cased_column(x)->0;
            lemma_cased(q, x, inner);
        },
    }
    assert(meaning::uncased(q, of) == meaning::uncased(q, x));
    meaning::lemma_types_to(q.cols, of, c.args@.len());
    assert(c.name@ != "case"@) by {
        assert(c.name@.len() != "case"@.len());
    }
}

/// A part that tests a casing for equality is nothing that is settled or null
/// before a row is read.
proof fn lemma_test_unsettled(q: Asked, part: Expr)
    requires
        meaning::cased_test(part) is Some,
    ensures
        forall|to: bool| !#[trigger] meaning::decided(q, part, to),
        !meaning::null_for_all(q, part),
{
    match part.says {
        Says::Compare(_, left, right) => {
            if meaning::cased_column(*left) is Some && meaning::text_literal(*right) is Some {
                lemma_cased(q, *left, meaning::cased_column(*left)->0);
                lemma_column_not_null(q, *left);
                assert(!meaning::null_for_all(q, *right));
            } else {
                lemma_cased(q, *right, meaning::cased_column(*right)->0);
                lemma_column_not_null(q, *right);
                assert(!meaning::null_for_all(q, *left));
            }
        },
        Says::In(x, _, _) => {
            lemma_cased(q, *x, meaning::cased_column(*x)->0);
            lemma_column_not_null(q, *x);
        },
        Says::Like(like) => {
            lemma_cased(q, *like.of, meaning::cased_column(*like.of)->0);
            lemma_column_not_null(q, *like.of);
        },
        _ => {},
    }
    assert(meaning::type_of(q.cols, part) == Ty::Bool);
    assert(!meaning::row_free(part));
    assert forall|to: bool| !#[trigger] meaning::decided(q, part, to) by {}
}

/// The casing of a column reads a row, and is not null before it does.
proof fn lemma_column_not_null(q: Asked, of: Expr)
    requires
        meaning::cased_column(of) is Some,
    ensures
        !meaning::row_free(of),
        !meaning::null_for_all(q, of),
    decreases of,
{
    lemma_cased(q, of, meaning::cased_column(of)->0);
    assert(of.says is Call);
    let c = match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    let x = c.args@[0];
    match meaning::column_name(x) {
        Some(name) => {
            assert(!meaning::row_free(x));
        },
        None => {
            lemma_column_not_null(q, x);
        },
    }
    assert(!meaning::row_free(x));
    assert(!meaning::row_free(of));
}

/// What a part that tests one casing for one text comes to, and what it says of
/// the column.
#[verifier::spinoff_prover]
proof fn lemma_test_part(q: Asked, part: Expr, column: (Seq<Text>, Text), text: Text)
    requires
        meaning::tests_only(part, column, text),
        meaning::keeps_case(q, column.0[0], text),
        !(part.says matches Says::In(_, _, values) && values@.len() > 1),
    ensures
        meaning::holds(q, part) == meaning::alike(q, meaning::read(q, column.1), text),
        meaning::filtered(q, part) == meaning::holds(q, part),
        forall|k: int|
            0 <= k < meaning::facts(q, part).len() ==> #[trigger] meaning::facts(q, part)[k] == (
            meaning::Fact { name: column, op: Compare::Eq, constant: Value::Str(text) }),
{
    reveal(meaning::comparison);
    let t = meaning::alike(q, meaning::read(q, column.1), text);
    let said = (meaning::cased_test(part)->0).1;
    assert(said[0] == text);
    match part.says {
        Says::Compare(_, left, right) => {
            if meaning::cased_column(*left) is Some && meaning::text_literal(*right) is Some {
                lemma_cased(q, *left, column);
                assert(meaning::value(q, *right) == Value::Str(text));
                assert(meaning::row_free(*right));
            } else {
                lemma_cased(q, *right, column);
                assert(meaning::value(q, *left) == Value::Str(text));
                assert(meaning::row_free(*left));
                assert(!meaning::is_casing(*left));
            }
        },
        Says::In(x, _, values) => {
            lemma_cased(q, *x, column);
            assert(meaning::text_literal(values@[0]) == Some(text));
            assert(meaning::value(q, values@[0]) == Value::Str(text));
            assert(meaning::row_free(values@[0]));
        },
        Says::Like(like) => {
            reveal(meaning::like_truth);
            lemma_cased(q, *like.of, column);
            let patterns = meaning::pattern_texts(like);
            lemma_one_text_is_not_all(patterns, like.is_regex);
        },
        _ => {},
    }
    meaning::lemma_truth_of_value(t);
    assert(meaning::holds(q, part) == t);
}

/// Stars alone are runs alone.
proof fn lemma_stars(pattern: Text)
    requires
        forall|i: int| 0 <= i < pattern.len() ==> #[trigger] pattern[i] == '*',
    ensures
        pieces(pattern, Wildcards::StarMark, Case::Exact).len() == pattern.len(),
        forall|i: int|
            0 <= i < pattern.len() ==> (#[trigger] pieces(
                pattern,
                Wildcards::StarMark,
                Case::Exact,
            )[i]) is Run,
    decreases pattern.len(),
{
    if pattern.len() > 0 {
        let rest = pattern.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == '*' by {
            assert(rest[i] == pattern[i + 1]);
        }
        lemma_stars(rest);
    }
}

/// Runs match every text.
proof fn lemma_runs(s: Text, p: Seq<Piece>)
    requires
        p.len() > 0,
        forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]) is Run,
    ensures
        glob(s, p),
    decreases p.len(), s.len(),
{
    let rest = p.skip(1);
    assert(p[0] is Run);
    if s.len() > 0 {
        lemma_runs(s.skip(1), p);
    } else if rest.len() > 0 {
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]) is Run by {
            assert(rest[i] == p[i + 1]);
        }
        lemma_runs(s, rest);
    } else {
        assert(glob(s, rest));
    }
}

/// A pattern that matches every text spells none.
proof fn lemma_all_spells_none(pattern: Text, regex: bool, w: Text)
    requires
        meaning::spells(pattern, regex, w),
    ensures
        !meaning::matches_all(pattern, regex),
{
    let other = w.push('a');
    assert(other.len() != w.len());
    if meaning::matches_all(pattern, regex) {
        if regex {
            assert(meaning::lucene_matches(pattern, Case::Exact, other));
        } else {
            lemma_stars(pattern);
            lemma_runs(other, pieces(pattern, Wildcards::StarMark, Case::Exact));
            assert(meaning::glob_matches(pattern, Case::Exact, other));
        }
    }
}

/// Patterns that are each one same text match not every text.
proof fn lemma_one_text_is_not_all(patterns: Seq<Text>, regex: bool)
    requires
        meaning::one_text(patterns, regex) is Some,
    ensures
        forall|i: int|
            0 <= i < patterns.len() ==> !meaning::matches_all(#[trigger] patterns[i], regex),
{
    assert forall|i: int| 0 <= i < patterns.len() implies !meaning::matches_all(
        #[trigger] patterns[i],
        regex,
    ) by {
        assert(meaning::only_text(patterns[i], regex) == meaning::only_text(patterns[0], regex));
        let w = choose|w: Text| #[trigger] meaning::spells(patterns[i], regex, w);
        assert(meaning::spells(patterns[i], regex, w));
        lemma_all_spells_none(patterns[i], regex, w);
    }
}

/// `any` and `all` of truths that are each one truth or the one that says
/// nothing to them.
proof fn lemma_any_of_one(ts: Seq<Truth>, t: Truth, i: int)
    requires
        0 <= i < ts.len(),
        ts[i] == t,
        forall|j: int| 0 <= j < ts.len() ==> #[trigger] ts[j] == t || ts[j] == Truth::False,
    ensures
        any(ts) == t,
{
    assert(ts.contains(t));
}

proof fn lemma_all_of_one(ts: Seq<Truth>, t: Truth, i: int)
    requires
        0 <= i < ts.len(),
        ts[i] == t,
        forall|j: int| 0 <= j < ts.len() ==> #[trigger] ts[j] == t || ts[j] == Truth::True,
    ensures
        all(ts) == t,
{
    assert(ts.contains(t));
}

/// An `AND` or `OR` that is left as one test of a casing comes to what the test
/// does.
proof fn lemma_left_as(q: Asked, of: Expr, column: (Seq<Text>, Text), text: Text)
    requires
        meaning::where_left_as(q, of, column, text),
        super::fits::agrees_lone(q, of),
    ensures
        meaning::filtered(q, of) == not(meaning::differs(q, column, text)),
        meaning::left_as(of, column, text) ==> meaning::holds(q, of) == not(
            meaning::differs(q, column, text),
        ),
{
    assert(meaning::keeps_case(q, column.0[0], text));
    let t = meaning::alike(q, meaning::read(q, column.1), text);
    assert(not(meaning::differs(q, column, text)) == t);
    match of.says {
        Says::Any(parts) => {
            lemma_left_any(q, of, parts@, column, text);
        },
        Says::All(parts) => {
            lemma_left_all(q, of, parts@, column, text);
        },
        _ => {},
    }
}

/// What a part of an `OR` that is left as one test of a casing is to it.
#[verifier::spinoff_prover]
proof fn lemma_left_part(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    column: (Seq<Text>, Text),
    text: Text,
    i: int,
)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        0 <= i < parts.len(),
        meaning::tests_only(parts[i], column, text) || meaning::decided(q, parts[i], false)
            || meaning::null_for_all(q, parts[i]),
        meaning::keeps_case(q, column.0[0], text),
        !(parts[i].says matches Says::In(_, _, values) && values@.len() > 1),
        meaning::decided(q, parts[i], false) && !meaning::null_for_all(q, parts[i])
            ==> meaning::filtered(q, parts[i]) is False,
        forall|j: int|
            0 <= j < parts.len() ==> !meaning::tests_another(#[trigger] parts[j], column, text),
    ensures
        ({
            let t = meaning::alike(q, meaning::read(q, column.1), text);
            let kept = meaning::filtered_any_part(q, of, i);
            &&& kept == t || kept == Truth::False
            &&& meaning::tests_only(parts[i], column, text) ==> kept == t
        }),
{
    hide(meaning::value);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    if meaning::tests_only(parts[i], column, text) {
        lemma_test_unsettled(q, parts[i]);
        lemma_test_part(q, parts[i], column, text);
    }
    assert(!meaning::one_of_several(parts, i)) by {
        reveal(meaning::one_of_several);
        if meaning::cased_test(parts[i]) is Some {
            lemma_test_unsettled(q, parts[i]);
        }
    }
    assert(!meaning::repeated(parts, i)) by {
        if meaning::cased_test(parts[i]) is Some {
            lemma_test_unsettled(q, parts[i]);
        }
    }
}

/// The same as a value, where every part is a test or `false`.
#[verifier::spinoff_prover]
proof fn lemma_left_value(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    column: (Seq<Text>, Text),
    text: Text,
    i: int,
)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        0 <= i < parts.len(),
        meaning::tests_only(parts[i], column, text) || parts[i].says == Says::Bool(false),
        meaning::keeps_case(q, column.0[0], text),
        !(parts[i].says matches Says::In(_, _, values) && values@.len() > 1),
        forall|j: int|
            0 <= j < parts.len() ==> !meaning::tests_another(#[trigger] parts[j], column, text),
    ensures
        ({
            let t = meaning::alike(q, meaning::read(q, column.1), text);
            let said = meaning::any_part(q, of, i);
            &&& said == t || said == Truth::False
            &&& meaning::tests_only(parts[i], column, text) ==> said == t
        }),
{
    hide(meaning::value);
    lemma_alone(q, parts, column, text, i);
    lemma_one_said(q, parts[i], column, text);
    lemma_any_part_alone(q, of, parts, i);
}

/// A test of the one text, or `false`, is computed by no other part.
#[verifier::spinoff_prover]
proof fn lemma_alone(
    q: Asked,
    parts: Seq<Expr>,
    column: (Seq<Text>, Text),
    text: Text,
    i: int,
)
    requires
        0 <= i < parts.len(),
        meaning::tests_only(parts[i], column, text) || parts[i].says == Says::Bool(false),
        !(parts[i].says matches Says::In(_, _, values) && values@.len() > 1),
        forall|j: int|
            0 <= j < parts.len() ==> !meaning::tests_another(#[trigger] parts[j], column, text),
    ensures
        !meaning::one_of_several(parts, i),
        !meaning::repeated(parts, i),
{
    hide(meaning::value);
    if meaning::cased_test(parts[i]) is Some {
        lemma_test_unsettled(q, parts[i]);
    }
    reveal(meaning::one_of_several);
}

/// What a part that no other computes is to an `OR`.
proof fn lemma_any_part_alone(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        0 <= i < parts.len(),
        !meaning::one_of_several(parts, i),
        !meaning::repeated(parts, i),
    ensures
        meaning::any_part(q, of, i) == meaning::holds(q, parts[i]),
{
}

/// The same part comes to the one test, or to `false`.
#[verifier::spinoff_prover]
proof fn lemma_one_said(q: Asked, part: Expr, column: (Seq<Text>, Text), text: Text)
    requires
        meaning::tests_only(part, column, text) || part.says == Says::Bool(false),
        meaning::keeps_case(q, column.0[0], text),
        !(part.says matches Says::In(_, _, values) && values@.len() > 1),
    ensures
        ({
            let t = meaning::alike(q, meaning::read(q, column.1), text);
            &&& meaning::holds(q, part) == t || meaning::holds(q, part) == Truth::False
            &&& meaning::tests_only(part, column, text) ==> meaning::holds(q, part) == t
        }),
{
    hide(meaning::value);
    if meaning::tests_only(part, column, text) {
        lemma_test_part(q, part, column, text);
    } else {
        lemma_bool(q, part, false);
    }
}

/// `false` is worked out to `false`.
proof fn lemma_false_decided(q: Asked, of: Expr)
    requires
        of.says == Says::Bool(false),
    ensures
        meaning::decided(q, of, false),
{
    assert(meaning::value(q, of) == Value::Bool(false));
    assert(meaning::row_free(of));
}

/// No part of such an `OR` tests the casing for another text.
#[verifier::spinoff_prover]
proof fn lemma_no_other(q: Asked, part: Expr, column: (Seq<Text>, Text), text: Text)
    requires
        meaning::tests_only(part, column, text) || meaning::decided(q, part, false)
            || meaning::null_for_all(q, part),
    ensures
        !meaning::tests_another(part, column, text),
{
    hide(meaning::value);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    if meaning::cased_test(part) is Some {
        lemma_test_unsettled(q, part);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_left_any(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    column: (Seq<Text>, Text),
    text: Text,
)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        meaning::where_left_as(q, of, column, text),
        super::fits::agrees_lone(q, of),
    ensures
        meaning::filtered(q, of) == meaning::alike(q, meaning::read(q, column.1), text),
        meaning::left_as(of, column, text) ==> meaning::holds(q, of) == meaning::alike(
            q,
            meaning::read(q, column.1),
            text,
        ),
{
    hide(meaning::value);
    hide(meaning::tests_only);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(meaning::alike);
    hide(meaning::filtered_any_part);
    hide(meaning::any_part);
    let t = meaning::alike(q, meaning::read(q, column.1), text);
    let n = parts.len();
    assert(meaning::keeps_case(q, column.0[0], text));
    let first = choose|i: int|
        0 <= i < parts.len() && meaning::tests_only(#[trigger] parts[i], column, text);
    assert(0 <= first < n && meaning::tests_only(parts[first], column, text));
    assert forall|j: int| 0 <= j < n implies meaning::tests_only(#[trigger] parts[j], column, text)
        || meaning::decided(q, parts[j], false) || meaning::null_for_all(q, parts[j]) by {
        if parts[j].says == Says::Bool(false) {
            lemma_false_decided(q, parts[j]);
        }
    }
    // No part tests the casing for another text.
    assert forall|j: int| 0 <= j < n implies !meaning::tests_another(
        #[trigger] parts[j],
        column,
        text,
    ) by {
        lemma_no_other(q, parts[j], column, text);
    }
    // In a `WHERE`.
    assert(!meaning::decided(q, of, true));
    assert(!meaning::null_for_all(q, of)) by {
        lemma_left_not_null(q, of, parts, column, text, first);
    }
    let kept = meaning::filtered_any(q, of, n);
    meaning::lemma_filtered_any(q, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == t || kept[i] == Truth::False by {
        assert(kept[i] == meaning::filtered_any_part(q, of, i));
        lemma_left_part(q, of, parts, column, text, i);
    }
    assert(kept[first] == t) by {
        assert(kept[first] == meaning::filtered_any_part(q, of, first));
        lemma_left_part(q, of, parts, column, text, first);
    }
    lemma_any_of_one(kept, t, first);
    // As a value.
    if meaning::left_as(of, column, text) {
        let said = meaning::any_parts(q, of, n);
        meaning::lemma_any_parts(q, of, n);
        assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == t || said[i]
            == Truth::False by {
            assert(said[i] == meaning::any_part(q, of, i));
            lemma_left_value(q, of, parts, column, text, i);
        }
        assert(said[first] == t) by {
            assert(said[first] == meaning::any_part(q, of, first));
            lemma_left_value(q, of, parts, column, text, first);
        }
        lemma_any_of_one(said, t, first);
        meaning::lemma_truth_of_value(t);
        lemma_value_any(q, of, parts);
    }
}

/// An `OR` that has a test is not null before a row is read.
#[verifier::spinoff_prover]
proof fn lemma_left_not_null(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    column: (Seq<Text>, Text),
    text: Text,
    first: int,
)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        0 <= first < parts.len(),
        meaning::tests_only(parts[first], column, text),
    ensures
        !meaning::null_for_all(q, of),
        !meaning::row_free(of),
{
    hide(meaning::value);
    lemma_test_unsettled(q, parts[first]);
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    assert(!meaning::row_free(of));
    assert(!meaning::decided(q, parts[first], false));
}

/// What a part of such an `AND` comes to, and says of the column.
#[verifier::spinoff_prover]
proof fn lemma_left_conjunct(q: Asked, part: Expr, column: (Seq<Text>, Text), text: Text)
    requires
        meaning::tests_only(part, column, text) || part.says == Says::Bool(true),
        meaning::keeps_case(q, column.0[0], text),
        !(part.says matches Says::In(_, _, values) && values@.len() > 1),
    ensures
        meaning::holds(q, part) == meaning::alike(q, meaning::read(q, column.1), text)
            || meaning::holds(q, part) == Truth::True,
        meaning::tests_only(part, column, text) ==> meaning::holds(q, part) == meaning::alike(
            q,
            meaning::read(q, column.1),
            text,
        ),
        meaning::filtered(q, part) == meaning::holds(q, part),
        !meaning::decided(q, part, false),
        !meaning::null_for_all(q, part),
        forall|k: int|
            0 <= k < meaning::facts(q, part).len() ==> #[trigger] meaning::facts(q, part)[k] == (
            meaning::Fact { name: column, op: Compare::Eq, constant: Value::Str(text) }),
{
    if meaning::tests_only(part, column, text) {
        lemma_test_part(q, part, column, text);
        lemma_test_unsettled(q, part);
    } else {
        lemma_bool(q, part, true);
    }
}

/// An `AND` of tests of one text is not settled, nor null, before a row is
/// read.
#[verifier::spinoff_prover]
proof fn lemma_left_open(q: Asked, of: Expr, parts: Seq<Expr>, fact: meaning::Fact)
    requires
        of.says matches Says::All(list) && list@ == parts,
        fact.op == Compare::Eq,
        fact.constant matches Value::Str(_),
        forall|i: int|
            0 <= i < parts.len() ==> !meaning::decided(q, #[trigger] parts[i], false)
                && !meaning::null_for_all(q, parts[i]),
        forall|i: int, k: int|
            0 <= i < parts.len() && 0 <= k < meaning::facts(q, parts[i]).len()
                ==> #[trigger] meaning::facts(q, parts[i])[k] == fact,
    ensures
        !meaning::contradicted(q, meaning::facts(q, of)),
        !meaning::decided(q, of, false),
        !meaning::null_for_all(q, of),
{
    hide(meaning::value);
    let n = parts.len();
    lemma_facts_all(q, of, parts, fact, n);
    let facts = meaning::facts(q, of);
    assert(facts == meaning::facts_to(q, of, n));
    assert(!meaning::contradicted(q, facts)) by {
        reveal(meaning::contradicted);
        lemma_text_meets_itself(q, fact.constant->Str_0);
        assert forall|i: int, j: int|
            0 <= i < facts.len() && 0 <= j < facts.len() && (#[trigger] facts[i]).op is Eq
                && facts[i].name == (#[trigger] facts[j]).name implies !(meaning::meet(
            q,
            facts[j].op,
            facts[i].constant,
            facts[j].constant,
        ) is False) by {
            assert(facts[i] == fact);
            assert(facts[j] == fact);
        }
    }
    assert(!meaning::row_free(of));
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
}

#[verifier::spinoff_prover]
proof fn lemma_left_all(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    column: (Seq<Text>, Text),
    text: Text,
)
    requires
        of.says matches Says::All(list) && list@ == parts,
        meaning::where_left_as(q, of, column, text),
        super::fits::agrees_lone(q, of),
    ensures
        meaning::filtered(q, of) == meaning::alike(q, meaning::read(q, column.1), text),
        meaning::holds(q, of) == meaning::alike(q, meaning::read(q, column.1), text),
{
    hide(meaning::value);
    hide(meaning::tests_only);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(meaning::alike);
    hide(meaning::filtered_all_part);
    hide(meaning::facts);
    let t = meaning::alike(q, meaning::read(q, column.1), text);
    let n = parts.len();
    assert(meaning::keeps_case(q, column.0[0], text));
    let first = choose|i: int|
        0 <= i < parts.len() && meaning::tests_only(#[trigger] parts[i], column, text);
    assert(0 <= first < n && meaning::tests_only(parts[first], column, text));
    let fact = meaning::Fact { name: column, op: Compare::Eq, constant: Value::Str(text) };
    assert forall|i: int| 0 <= i < n implies !meaning::decided(q, #[trigger] parts[i], false)
        && !meaning::null_for_all(q, parts[i]) by {
        lemma_left_conjunct(q, parts[i], column, text);
    }
    assert forall|i: int, k: int|
        0 <= i < n && 0 <= k < meaning::facts(q, parts[i]).len() implies #[trigger] meaning::facts(
        q,
        parts[i],
    )[k] == fact by {
        lemma_left_conjunct(q, parts[i], column, text);
    }
    lemma_left_open(q, of, parts, fact);
    // In a `WHERE`.
    let kept = meaning::filtered_all(q, of, n);
    meaning::lemma_filtered_all(q, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == t || kept[i] == Truth::True by {
        assert(kept[i] == meaning::filtered_all_part(q, of, i));
        lemma_left_conjunct(q, parts[i], column, text);
        lemma_filtered_conjunct(q, of, parts, i);
    }
    assert(kept[first] == t) by {
        assert(kept[first] == meaning::filtered_all_part(q, of, first));
        lemma_left_conjunct(q, parts[first], column, text);
        lemma_filtered_conjunct(q, of, parts, first);
    }
    lemma_all_of_one(kept, t, first);
    // As a value.
    let each = meaning::values_to(q, of, n);
    meaning::lemma_values_to(q, of, n);
    let said = each.map_values(|v: Value| meaning::as_truth(v));
    assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == t || said[i] == Truth::True by {
        lemma_left_conjunct(q, parts[i], column, text);
        lemma_each_holds(q, of, parts, i);
        assert(said[i] == meaning::as_truth(each[i]));
    }
    assert(said[first] == t) by {
        lemma_left_conjunct(q, parts[first], column, text);
        lemma_each_holds(q, of, parts, first);
        assert(said[first] == meaning::as_truth(each[first]));
    }
    lemma_all_of_one(said, t, first);
    meaning::lemma_truth_of_value(t);
    lemma_value_all(q, of, parts);
}

/// What a part of an `AND` is to it in a `WHERE`.
proof fn lemma_filtered_conjunct(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::All(list) && list@ == parts,
        0 <= i < parts.len(),
    ensures
        meaning::filtered_all_part(q, of, i) == meaning::filtered(q, parts[i]),
{
}

/// The value of a part of an `AND`, as a condition.
proof fn lemma_each_holds(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::All(list) && list@ == parts,
        0 <= i < parts.len(),
    ensures
        meaning::as_truth(meaning::value_at(q, of, i)) == meaning::holds(q, parts[i]),
{
}

/// What `true` and `false` come to.
proof fn lemma_bool(q: Asked, of: Expr, b: bool)
    requires
        of.says == Says::Bool(b),
    ensures
        meaning::holds(q, of) == meaning::said(b),
        meaning::filtered(q, of) == meaning::said(b),
        meaning::facts(q, of) == Seq::<meaning::Fact>::empty(),
        !meaning::decided(q, of, !b),
        !meaning::null_for_all(q, of),
{
    assert(meaning::value(q, of) == Value::Bool(b));
}

/// The value of an `OR` is `any` of what its parts are to it.
proof fn lemma_value_any(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
    ensures
        meaning::value(q, of) == meaning::as_value(any(meaning::any_parts(q, of, parts.len()))),
{
}

/// The value of an `AND`.
proof fn lemma_value_all(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::All(list) && list@ == parts,
    ensures
        meaning::value(q, of) == meaning::as_value(
            meaning::all_truth(
                q,
                meaning::facts(q, of),
                meaning::values_to(q, of, parts.len()),
            ),
        ),
{
}

/// What the parts of an `AND` say is what each of them says.
proof fn lemma_facts_all(q: Asked, of: Expr, parts: Seq<Expr>, fact: meaning::Fact, n: nat)
    requires
        of.says matches Says::All(list) && list@ == parts,
        n <= parts.len(),
        forall|i: int, k: int|
            0 <= i < parts.len() && 0 <= k < meaning::facts(q, parts[i]).len()
                ==> #[trigger] meaning::facts(q, parts[i])[k] == fact,
    ensures
        forall|k: int|
            0 <= k < meaning::facts_to(q, of, n).len() ==> #[trigger] meaning::facts_to(q, of, n)[k]
                == fact,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_facts_all(q, of, parts, fact, m);
        meaning::lemma_facts_to(q, of, parts, m);
    }
}

/// A text is equal to itself.
proof fn lemma_text_meets_itself(q: Asked, text: Text)
    ensures
        meaning::meet(q, Compare::Eq, Value::Str(text), Value::Str(text)) is True,
{
    reveal(opentide_semantics::test::compare);
}

// Null in a `WHERE` -------------------------------------------------------------------
/// Beside `true` in an `OR` and `unknown` in an `AND`, a predicate is unknown
/// whatever it comes to.
pub(super) proof fn lemma_unknown(
    r: Predicate,
    either: Predicate,
    of: Predicate,
    yes: Predicate,
    null: Predicate,
    first: Seq<Predicate>,
    second: Seq<Predicate>,
)
    requires
        first == seq![of, yes],
        second == seq![either, null],
        forall|p: means::Predicate| #[trigger]
            says(either.formal(), p) ==> (p matches means::Predicate::Any(ps) && crate::made::each_says(
                first,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && crate::made::each_says(
                second,
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
        forall|p: means::Predicate| #[trigger]
            says(null.formal(), p) ==> p == means::Predicate::Lit(Truth::Unknown),
    ensures
        forall|w: World, at: Scope, t: Truth|
            #[trigger] stays_truth(w, of, at, t) ==> stays_truth(w, r, at, Truth::Unknown),
{
    assert forall|w: World, at: Scope, t: Truth| #[trigger]
        stays_truth(w, of, at, t) implies stays_truth(w, r, at, Truth::Unknown) by {
        lemma_stays_literal(w, yes, at, Truth::True);
        lemma_stays_literal(w, null, at, Truth::Unknown);
        let ts = seq![t, Truth::True];
        lemma_stays_any(w, either, first, at, ts);
        assert(ts.contains(Truth::True)) by {
            assert(ts[1] == Truth::True);
        }
        let both = seq![any(ts), Truth::Unknown];
        lemma_stays_all(w, r, second, at, both);
        assert(both.contains(Truth::Unknown)) by {
            assert(both[1] == Truth::Unknown);
        }
    }
}

/// `all` of predicates that each come to a truth comes to `all` of them.
pub(super) proof fn lemma_stays_all(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    at: Scope,
    ts: Seq<Truth>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && crate::made::each_says(
                of,
                ps,
            )),
        ts.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> stays_truth(w, #[trigger] of[i], at, ts[i]),
    ensures
        stays_truth(w, r, at, all(ts)),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(all(ts)),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(all(ts)),
        ) by {
            let ps = p->All_0;
            assert forall|i: int| 0 <= i < ps.len() implies comes_to(
                w,
                #[trigger] ps[i],
                here,
                only(ts[i]),
            ) by {
                assert(says(of[i].formal(), ps[i]));
                assert(stays_truth(w, of[i], at, ts[i]));
                assert(crate::told::exact::may_be(w, of[i], here, only(ts[i])));
            }
            lemma_all_only(w, ps, here, ts);
        }
    }
}

/// The same of `any`.
pub(super) proof fn lemma_stays_any(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    at: Scope,
    ts: Seq<Truth>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && crate::made::each_says(
                of,
                ps,
            )),
        ts.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> stays_truth(w, #[trigger] of[i], at, ts[i]),
    ensures
        stays_truth(w, r, at, any(ts)),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(any(ts)),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(any(ts)),
        ) by {
            let ps = p->Any_0;
            assert forall|i: int| 0 <= i < ps.len() implies comes_to(
                w,
                #[trigger] ps[i],
                here,
                only(ts[i]),
            ) by {
                assert(says(of[i].formal(), ps[i]));
                assert(stays_truth(w, of[i], at, ts[i]));
                assert(crate::told::exact::may_be(w, of[i], here, only(ts[i])));
            }
            lemma_any_only(w, ps, here, ts);
        }
    }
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
            implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        if fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
{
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
            implies #[trigger] stays_truth(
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
            stays_worth(w, of.term, at, v) ==> stays_truth(w, r, at, meaning::as_truth(v)),
    ensures
        truth_of(l, r, expr, whole),
{
    hide(meaning::value);
    hide(said_of);
    hide(stays_truth);
    hide(stays_worth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !super::fits::written_only(expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        if fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !super::fits::written_only(expr) {
            lemma_steady(q, whole, stands, expr);
            let v = meaning::value(q, expr);
            lemma_given_worth(l, of, expr, stands, q, w, at);
            assert(stays_truth(w, r, at, meaning::as_truth(v)));
            lemma_said_value(q, expr, whole);
        }
    }
}

/// What a value written as a condition says, wherever it stands.
#[verifier::spinoff_prover]
proof fn lemma_said_value(q: Asked, expr: Expr, stands: Stands)
    requires
        !(expr.says is All || expr.says is Any || expr.says is Not || expr.says is Compare
            || expr.says is In || expr.says is InQuery || expr.says is InTuples
            || expr.says is IsNull || expr.says is Like || expr.says is Match),
    ensures
        said_of(q, expr, stands) == meaning::as_truth(meaning::value(q, expr)),
{
    assert(meaning::cased_test(expr) is None);
    meaning::lemma_truth_of_value(meaning::holds(q, expr));
}

} // verus!
