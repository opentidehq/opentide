//! What the proofs of ES|QL's conditions share: what a predicate that was just
//! made comes to in every scope that differs in its elements alone.
//!
//! Only ghost code: a normal build has none of it.

use super::condition::Written;
use opentide_esql::reading::{Compare, Expr, Says};
use opentide_semantics::canonical::get;
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::spelled;
use opentide_semantics::truth::{Truth, all, any, not};
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

use super::call_proof::{lemma_call_not_null, lemma_cast_missing, lemma_cast_type};
use super::expr::{Lower, Stands};
use super::fits::{
    asked_parts, bare, can_read, cols_of, const_agrees, covered, fits, gives_expr, keeps,
    literal_of, proved, read_at, said_of, seen_gather_parts, seen_gather_upto, seen_read,
    seen_within, steady, steady_under, truth_of,
};
use super::meaning::{self, Asked};
use super::paired::parts_known;
use super::value::{Ty, Val};
use crate::form::Chosen as _;
use crate::form::{Predicate, Term, Value as _};
use crate::made::{dressed, plainly, says, says_term};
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
            && super::fits::finds_in(w, of) implies #[trigger] stays_truth(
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
#[verifier::spinoff_prover]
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
    hide(super::fits::everywhere);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, expr) && steady_under(q, stands, expr)
            && super::fits::finds_in(w, expr) && !super::fits::written_only(
            expr,
        ) implies #[trigger] stays_truth(w, r, at, said_of(q, expr, stands)) by {
        assert(stays_truth(w, of, at, said_of(q, expr, stands)));
        lemma_stays_dressed(w, r, of, at, said_of(q, expr, stands));
    }
}

/// `NOT` of an `AND` or `OR` that comes down to no test of a casing is the `not` of it.
#[verifier::spinoff_prover]
proof fn lemma_negation_logic(q: Asked, x: Expr)
    requires
        x.says is All || x.says is Any,
        meaning::one_test(q, x) is None,
    ensures
        meaning::negation_truth(q, x) == not(meaning::holds(q, x)),
{
}

/// An `AND` or `OR` under `NOT`s comes down to no test of a casing, which
/// [`super::fits::agrees_left`] says of each.
proof fn lemma_logic_no_test(q: Asked, choosing: bool, whole: Expr, x: Expr)
    requires
        whole.says matches Says::Not(y) && *y == x,
        covered(q, choosing, whole),
        meaning::is_logic(x),
    ensures
        meaning::one_test(q, x) is None,
    decreases x,
{
    lemma_covered_not(q, choosing, whole, x);
    if let Says::Not(y) = x.says {
        lemma_logic_no_test(q, choosing, x, *y);
        lemma_no_test_not(q, x, *y);
    }
}

/// A test of a casing of a column says what its one test does.
#[verifier::spinoff_prover]
proof fn lemma_column_test_holds(q: Asked, of: Expr)
    requires
        super::fits::column_test(of),
    ensures
        meaning::one_test(q, of) matches Some(t) && t.nots <= 1 && meaning::holds(q, of)
            == meaning::casing_truth(q, t),
{
    if let Says::Compare(op, left, right) = of.says {
        if meaning::cased_column(*left) is Some && meaning::text_literal(*right) is Some {
            lemma_cased_reads(*left);
            super::cased_proof::lemma_test_holds(q, of, op, *left, *right, *left, *right);
        } else {
            lemma_cased_reads(*right);
            super::cased_proof::lemma_test_holds(q, of, op, *left, *right, *right, *left);
        }
    }
}

/// What comes down to one test and is no `AND` or `OR` says what the test does.
#[verifier::spinoff_prover]
proof fn lemma_one_test_holds(q: Asked, choosing: bool, of: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        !(of.says is All || of.says is Any),
    ensures
        meaning::one_test(q, of) matches Some(t) ==> t.nots <= 1 && meaning::holds(q, of)
            == meaning::casing_truth(q, t),
{
    hide(meaning::value);
    hide(covered);
    hide(meaning::casing_truth);
    lemma_proved_kind(of);
    match of.says {
        Says::Not(x) => {
            lemma_proved_not(of, *x);
            lemma_no_lone(*x);
            lemma_not_holds(q, of, *x);
            lemma_not_test(q, of, *x);
        },
        Says::Compare(op, left, right) => {
            if super::fits::column_test(of) {
                lemma_column_test_holds(q, of);
            } else {
                lemma_covered_sides(q, choosing, of);
                reveal(super::compared_said::agrees_compared);
                assert(!super::compared_said::bool_quirk(q, op, *left, *right));
                reveal(meaning::one_test);
            }
        },
        Says::Like(l) => {
            if meaning::is_casing(*l.of) {
                super::like_proof::lemma_uncased_no_test(q, of, l);
            }
            reveal(meaning::one_test);
        },
        Says::In(..) => {
            reveal(meaning::one_test);
        },
        _ => {
            lemma_other_test(q, of);
        },
    }
}

/// `NOT x` where `x` comes down to one test is that test with the `NOT`.
#[verifier::spinoff_prover]
proof fn lemma_not_test(q: Asked, of: Expr, x: Expr)
    requires
        of.says matches Says::Not(y) && *y == x,
        !meaning::lone_in(x),
    ensures
        meaning::one_test(q, of) == match meaning::one_test(q, x) {
            Some(t) => Some(meaning::under_not(t)),
            None => None,
        },
        meaning::one_test(q, x) matches Some(t) ==> meaning::negation_truth(q, x)
            == meaning::casing_truth(q, meaning::under_not(t)),
{
    hide(meaning::casing_truth);
    reveal(meaning::one_test);
}

/// What `NOT x` says, where `x` stands under it and is no `NOT` of its own.
#[verifier::spinoff_prover]
proof fn lemma_said_not(q: Asked, whole: Expr, x: Expr, stands: Stands)
    requires
        whole.says matches Says::Not(y) && *y == x,
        !(x.says is Not),
        proved(x) || super::among_proof::one_casing(x),
        covered(q, stands.choosing, whole),
    ensures
        said_of(q, whole, Stands { under_not: false, ..stands }) == not(
            said_of(q, x, Stands { under_not: true, ..stands }),
        ),
{
    hide(meaning::value);
    hide(meaning::negation_truth);
    hide(meaning::holds);
    hide(covered);
    assert(meaning::cased_test(whole) is None);
    lemma_not_holds(q, whole, x);
    if x.says is All || x.says is Any {
        assert(meaning::is_logic(x));
        lemma_logic_no_test(q, stands.choosing, whole, x);
        lemma_negation_logic(q, x);
    } else {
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
        proved(x) || super::among_proof::one_casing(x),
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
                && super::fits::finds_in(w, whole) implies #[trigger] stays_truth(
            w,
            r,
            at,
            said_of(q, whole, out),
        ) by {
            if fits(l, q, w, at) && covered(q, out.choosing, whole) && steady_under(q, out, whole) {
                lemma_truth_negated_at(l, r, of, x, stands, whole, q, w, at);
            }
        }
    }
}

/// A part that is asked stands for the part of the query it is.
pub(super) proof fn lemma_asked_at(held: Seq<(&Expr, Compare, Written)>, i: int)
    requires
        0 <= i < held.len(),
    ensures
        asked_parts(held).len() == held.len(),
        asked_parts(held)[i] == (*held[i].0, held[i].1, literal_of(held[i].2)),
{
}

/// One more of what is asked is one more of the parts of the query it stands for.
pub(super) proof fn lemma_asked_push(
    held: Seq<(&Expr, Compare, Written)>,
    x: (&Expr, Compare, Written),
)
    ensures
        asked_parts(held.push(x)) == asked_parts(held) + seq![(*x.0, x.1, literal_of(x.2))],
{
    assert(asked_parts(held.push(x)) =~= asked_parts(held) + seq![(*x.0, x.1, literal_of(x.2))]);
}

/// What the first `n` parts of an `AND` ask is what `gather` asks of them.
pub(super) proof fn lemma_gather_all(
    text: Text,
    cols: meaning::Columns,
    of: Expr,
    within: Seq<Expr>,
    n: nat,
)
    requires
        of.says matches Says::All(list) && list@ == within,
        n <= within.len(),
    ensures
        seen_gather_upto(text, cols, of, n) == seen_gather_parts(text, cols, within, n),
    decreases n,
{
    if n > 0 {
        lemma_gather_all(text, cols, of, within, (n - 1) as nat);
    }
}

/// The first part that can be read is the only one there is.
pub(super) proof fn lemma_read_unique(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    and: bool,
    parts: Seq<Expr>,
    i: int,
    j: int,
)
    requires
        read_at(text, cols, choosing, and, parts, i),
        read_at(text, cols, choosing, and, parts, j),
    ensures
        i == j,
{
    if i < j {
        assert(!can_read(text, cols, choosing, and, parts, i));
    } else if j < i {
        assert(!can_read(text, cols, choosing, and, parts, j));
    }
}

/// What `read_index` finds of the parts of an `AND` or an `OR` is what
/// [`seen_within`] says.
pub(super) proof fn lemma_within_parts(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    of: Expr,
    and: bool,
    parts: Seq<Expr>,
    r: Option<usize>,
)
    requires
        match of.says {
            Says::All(list) => list@ == parts && and,
            Says::Any(list) => list@ == parts && !and,
            _ => false,
        },
        match r {
            Some(k) => k < parts.len() && read_at(text, cols, choosing, and, parts, k as int),
            None => !exists|k: int| read_at(text, cols, choosing, and, parts, k),
        },
    ensures
        seen_within(text, cols, choosing, of) == match r {
            Some(k) => Some(parts[k as int]),
            None => None,
        },
{
    if r is Some {
        let k = r->0 as int;
        let c = choose|i: int| read_at(text, cols, choosing, and, parts, i);
        lemma_read_unique(text, cols, choosing, and, parts, k, c);
    }
}

/// A condition `lone` reads one part of is read as that part.
pub(super) proof fn lemma_read_step(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    of: Expr,
    part: Expr,
)
    requires
        seen_within(text, cols, choosing, of) == Some(part),
    ensures
        seen_read(text, cols, choosing, of) == seen_read(text, cols, choosing, part),
{
}

/// Where `lone` finds no part to read, the condition is what it reads.
pub(super) proof fn lemma_read_stops(text: Text, cols: meaning::Columns, choosing: bool, of: Expr)
    requires
        seen_within(text, cols, choosing, of) is None,
    ensures
        seen_read(text, cols, choosing, of) == of,
{
}

/// Nothing is said of a `NOT` over a condition that `lone` finds, which
/// [`super::fits::agrees_left`] leaves out.
pub(super) proof fn lemma_lone_left_out(l: Lower<'_>, r: Predicate, x: Expr, stands: Stands)
    requires
        super::fits::seen_lone(l.text@, cols_of(l.env), stands.choosing, x),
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
                && super::fits::finds_in(w, whole) implies #[trigger] stays_truth(
            w,
            r,
            at,
            said_of(q, whole, out),
        ) by {
            if covered(q, out.choosing, whole) {
                lemma_covered_left(q, out.choosing, whole);
            }
        }
    }
}

/// What is covered of a `NOT` agrees with what it stands over.
#[verifier::spinoff_prover]
proof fn lemma_covered_left(q: Asked, choosing: bool, whole: Expr)
    requires
        covered(q, choosing, whole),
    ensures
        super::fits::agrees_left(q, choosing, whole),
{
    reveal_with_fuel(super::fits::everywhere, 2);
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
        proved(x) || super::among_proof::one_casing(x),
        truth_of(l, of, x, Stands { under_not: true, ..stands }),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
        whole.says matches Says::Not(y) && *y == x,
        fits(l, q, w, at),
        covered(q, stands.choosing, whole),
        steady_under(q, Stands { under_not: false, ..stands }, whole),
        super::fits::finds_in(w, whole),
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
        super::fits::agrees_left(q, choosing, whole),
{
    reveal_with_fuel(super::fits::everywhere, 2);
}

/// What `NOT NOT x` says.
#[verifier::spinoff_prover]
proof fn lemma_said_twice(q: Asked, whole: Expr, of: Expr, x: Expr, stands: Stands)
    requires
        whole.says matches Says::Not(y) && *y == of,
        of.says matches Says::Not(y) && *y == x,
        proved(of),
        covered(q, stands.choosing, whole),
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
    hide(meaning::casing_truth);
    hide(covered);
    lemma_proved_not(of, x);
    assert(meaning::cased_test(whole) is None);
    lemma_not_holds(q, whole, of);
    lemma_not_holds(q, of, x);
    lemma_no_lone(x);
    lemma_no_lone(of);
    assert(meaning::is_logic(of) == meaning::is_logic(x)) by {
        reveal_with_fuel(meaning::is_logic, 2);
    }
    lemma_covered_not(q, stands.choosing, whole, of);
    lemma_covered_not(q, stands.choosing, of, x);
    lemma_not_test(q, whole, of);
    lemma_not_test(q, of, x);
    if meaning::is_logic(x) {
        lemma_logic_no_test(q, stands.choosing, of, x);
    }
    // Two `NOT`s on a test are none, and on anything else they are two `not`s.

    assert(meaning::holds(q, whole) == meaning::holds(q, x)) by {
        if meaning::one_test(q, x) is Some {
            lemma_one_test_holds(q, stands.choosing, x);
        } else {
            lemma_negation_under(q, of, x);
        }
    }
    if stands.choosing {
        reveal_with_fuel(meaning::filtered, 2);
        if !meaning::is_logic(x) {
            match x.says {
                Says::Not(z) => {
                    assert(!meaning::is_logic(*z)) by {
                        reveal_with_fuel(meaning::is_logic, 2);
                    }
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
        proved(of),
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
                && super::fits::finds_in(w, whole) implies #[trigger] stays_truth(
            w,
            r,
            at,
            said_of(q, whole, out),
        ) by {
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
        proved(of),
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
        super::fits::finds_in(w, whole),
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
    assert(super::fits::finds_in(w, of));
    assert(super::fits::finds_in(w, x));
    let t = said_of(q, x, plain);
    assert(stays_truth(w, given, at, t));
    lemma_stays_not(w, first, given, at, t);
    lemma_stays_dressed(w, placed, first, at, not(t));
    lemma_stays_not(w, r, placed, at, not(t));
    assert(not(not(t)) == t);
    lemma_said_twice(q, whole, of, x, stands);
}

// A condition with no part that waits -----------------------------------------------
/// The kinds such a condition is of: none is an `IN` of a query, or of a casing but one of texts
/// that differ ([`super::fits::cased_texts`]), a call whose row is no box, or one of the others
/// that [`super::fits::waits`] lists. A `:` is not one.
pub(super) proof fn lemma_proved_kind(of: Expr)
    requires
        proved(of),
    ensures
        of.says matches Says::InQuery(x, _, _) ==> proved(*x),
        of.says matches Says::In(x, _, values) ==> {
            &&& proved(*x) && (meaning::is_casing(*x) ==> super::fits::cased_texts(of))
            &&& forall|i: int|
                0 <= i < values@.len() ==> proved(#[trigger] values@[i]) && !meaning::is_casing(
                    values@[i],
                )
        },
        of.says matches Says::Call(c) ==> !super::fits_call::call_pending(c),
        of.says matches Says::Cast(x, to) ==> proved(*x) && super::fits_call::cast_converts(to@),
        of.says matches Says::Like(l) ==> {
            &&& meaning::is_casing(*l.of) ==> !super::like_proof::plain_like(l)
                && !super::like_proof::cased_open(l)
            &&& meaning::tested_casing(of) is None
            &&& meaning::patterns_read(l)
            &&& !meaning::row_free(*l.of)
        },
        of.says matches Says::Compare(_, left, right) ==> proved(*left) && proved(*right) && (
        super::fits::column_test(of) || (!meaning::is_casing(*left) && !meaning::is_casing(
            *right,
        ))),
{
    reveal_with_fuel(super::fits::everywhere, 2);
    assert(!super::fits::waits(of));
    if let Says::Like(l) = of.says {
        if meaning::is_casing(*l.of) {
            super::like_proof::lemma_uncased_no_test(arbitrary(), of, l);
        }
    }
}

/// Whether nothing waits in a condition and no test of a casing is in it: it has none, or it
/// reads no row, which a test of a column does.
pub(super) open spec fn calm(of: Expr) -> bool {
    proved(of) && (meaning::row_free(of) || super::fits::untested(of))
}

/// A casing of a column reads the row.
proof fn lemma_cased_reads(of: Expr)
    requires
        meaning::cased_column(of) is Some,
    ensures
        !meaning::row_free(of),
        meaning::is_casing(of),
    decreases of,
{
    if let Says::Call(c) = of.says {
        if meaning::column_name(c.args@[0]) is None {
            lemma_cased_reads(c.args@[0]);
        }
        assert(!meaning::row_free(c.args@[0]));
    }
}

/// What such a condition is by itself, and its parts.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_calm(of: Expr)
    requires
        calm(of),
    ensures
        !super::fits::column_test(of),
        of.says matches Says::Compare(_, left, right) ==> !meaning::is_casing(*left)
            && !meaning::is_casing(*right) && calm(*left) && calm(*right),
        of.says matches Says::Not(x) ==> calm(*x),
        of.says matches Says::All(parts) ==> forall|i: int|
            0 <= i < parts@.len() ==> calm(#[trigger] parts@[i]),
        of.says matches Says::Any(parts) ==> forall|i: int|
            0 <= i < parts@.len() ==> calm(#[trigger] parts@[i]),
{
    reveal_with_fuel(super::fits::everywhere, 2);
    lemma_proved_kind(of);
    if let Says::Compare(_, left, right) = of.says {
        if meaning::cased_column(*left) is Some {
            lemma_cased_reads(*left);
        }
        if meaning::cased_column(*right) is Some {
            lemma_cased_reads(*right);
        }
    }
}

/// An `IN` with no part that waits is of no casing but beside texts that differ, and lists none.
pub(super) proof fn lemma_proved_in(of: Expr)
    requires
        proved(of),
    ensures
        of.says matches Says::In(x, _, values) ==> (meaning::is_casing(*x)
            ==> super::fits::cased_texts(of)) && forall|i: int|
            0 <= i < values@.len() ==> !meaning::is_casing(#[trigger] values@[i]),
{
    lemma_proved_kind(of);
}

/// A part of an `AND` or `OR` with no part that waits has none either.
pub(super) proof fn lemma_proved_part(of: Expr, parts: Seq<Expr>, i: int)
    requires
        proved(of),
        of.says is All || of.says is Any,
        parts == super::fits::parts_of(of),
        0 <= i < parts.len(),
    ensures
        proved(parts[i]),
{
    reveal_with_fuel(super::fits::everywhere, 2);
    assert(!super::fits::waits(of));
    match of.says {
        Says::All(list) => {
            assert(parts =~= list@);
        },
        Says::Any(list) => {
            assert(parts =~= list@);
        },
        _ => {},
    }
}

/// The same of what a `NOT` stands over.
proof fn lemma_proved_not(of: Expr, x: Expr)
    requires
        proved(of),
        of.says matches Says::Not(y) && *y == x,
    ensures
        proved(x),
{
    reveal_with_fuel(super::fits::everywhere, 2);
    assert(!super::fits::waits(of));
}

/// Such a condition is no test of a casing, and is left as none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_no_test(q: Asked, of: Expr)
    requires
        calm(of),
    ensures
        meaning::one_test(q, of) is None,
        meaning::cased_test(of) is None || super::fits::cased_texts(of),
        forall|column: (Seq<Text>, Text), text: Text|
            !#[trigger] meaning::where_left_as(q, of, column, text),
    decreases of,
{
    lemma_proved_kind(of);
    lemma_calm(of);
    lemma_left_as_none(q, of);
    match of.says {
        Says::Not(x) => {
            lemma_no_test(q, *x);
            lemma_no_test_not(q, of, *x);
        },
        Says::All(parts) | Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies meaning::one_test(
                q,
                #[trigger] parts@[i],
            ) is None by {
                lemma_no_test(q, parts@[i]);
            }
            lemma_no_test_parts(q, of, parts@);
        },
        Says::Like(l) => {
            if meaning::is_casing(*l.of) {
                super::like_proof::lemma_uncased_no_test(q, of, l);
            }
            reveal(meaning::one_test);
        },
        Says::In(..) => {
            reveal(meaning::one_test);
        },
        Says::Compare(op, left, right) => {
            lemma_no_test(q, *left);
            lemma_no_test(q, *right);
            assert(!meaning::is_casing(*left) && !meaning::is_casing(*right));
            reveal(meaning::one_test);
            assert(meaning::one_test(q, of) is None);
        },
        _ => {
            lemma_other_test(q, of);
        },
    }
}

/// An `IN` of a casing and texts that differ tests it for no single text.
proof fn lemma_texts_apart(of: Expr, column: (Seq<Text>, Text), text: Text)
    requires
        super::fits::cased_texts(of),
    ensures
        !meaning::tests_only(of, column, text),
{
    if let Says::In(x, _, values) = of.says {
        if meaning::tests_only(of, column, text) {
            let said = values@.map_values(|v: Expr| meaning::text_literal(v)->0);
            let k = choose|k: int|
                0 <= k < values@.len() && meaning::text_literal(#[trigger] values@[k])
                    != meaning::text_literal(values@[0]);
            assert(said[k] == text && said[0] == text);
        }
    }
}

/// An `AND` or `OR` of parts that test no casing is left as no test.
#[verifier::spinoff_prover]
proof fn lemma_left_as_none(q: Asked, of: Expr)
    requires
        calm(of),
    ensures
        forall|column: (Seq<Text>, Text), text: Text|
            !#[trigger] meaning::where_left_as(q, of, column, text),
        of.says is All || of.says is Any ==> meaning::said_again(q, of) is None,
{
    lemma_proved_kind(of);
    lemma_calm(of);
    if of.says is All || of.says is Any {
        let parts = super::fits::parts_of(of);
        assert forall|i: int, column: (Seq<Text>, Text), text: Text|
            0 <= i < parts.len() implies !#[trigger] meaning::tests_only(
            parts[i],
            column,
            text,
        ) by {
            lemma_proved_part(of, parts, i);
            assert(calm(parts[i]));
            lemma_proved_kind(parts[i]);
            lemma_calm(parts[i]);
            if super::fits::cased_texts(parts[i]) {
                lemma_texts_apart(parts[i], column, text);
            }
        }
    }
    assert forall|column: (Seq<Text>, Text), text: Text|
        !#[trigger] meaning::where_left_as(q, of, column, text) by {
        reveal_with_fuel(meaning::where_left_as, 1);
    }
    if of.says is All || of.says is Any {
        lemma_not_said_again(q, of, super::fits::parts_of(of));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_no_test_not(q: Asked, of: Expr, x: Expr)
    requires
        of.says matches Says::Not(y) && *y == x,
        meaning::one_test(q, x) is None,
    ensures
        meaning::one_test(q, of) is None,
{
    reveal(meaning::one_test);
}

proof fn lemma_no_test_parts(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says is All || of.says is Any,
        parts == super::fits::parts_of(of),
        forall|i: int| 0 <= i < parts.len() ==> meaning::one_test(q, #[trigger] parts[i]) is None,
        meaning::said_again(q, of) is None,
    ensures
        meaning::one_test(q, of) is None,
{
    lemma_one_test_of_none(q, of);
}

/// An `AND` or `OR` with no part that tests a casing says no test again.
#[verifier::spinoff_prover]
proof fn lemma_not_said_again(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says is All || of.says is Any,
        parts == super::fits::parts_of(of),
        forall|column: (Seq<Text>, Text), text: Text|
            !#[trigger] meaning::left_as(of, column, text),
        forall|i: int, column: (Seq<Text>, Text), text: Text|
            0 <= i < parts.len() ==> !#[trigger] meaning::tests_only(parts[i], column, text),
    ensures
        meaning::said_again(q, of) is None,
{
    hide(meaning::folds);
    match of.says {
        Says::All(l) | Says::Any(l) => {
            assert forall|i: int, column: (Seq<Text>, Text), text: Text|
                0 <= i < l@.len() implies !#[trigger] meaning::tests_only(l@[i], column, text) by {
                assert(parts[i] == l@[i]);
            }
        },
        _ => {},
    }
    reveal(meaning::said_again);
}

/// An `AND` or `OR` of parts that are no test is the test it says again.
#[verifier::spinoff_prover]
proof fn lemma_one_test_of_none(q: Asked, of: Expr)
    requires
        of.says is All || of.says is Any,
        forall|i: int|
            0 <= i < super::fits::parts_of(of).len() ==> meaning::one_test(
                q,
                #[trigger] super::fits::parts_of(of)[i],
            ) is None,
    ensures
        meaning::one_test(q, of) == meaning::said_again(q, of),
{
    let parts = super::fits::parts_of(of);
    meaning::lemma_alone_tests(q, of, parts.len());
    reveal(meaning::one_test);
    match of.says {
        Says::All(l) => {
            assert forall|i: int| 0 <= i < l@.len() implies meaning::one_test(
                q,
                #[trigger] l@[i],
            ) is None by {
                assert(parts[i] == l@[i]);
            }
        },
        Says::Any(l) => {
            assert forall|i: int| 0 <= i < l@.len() implies meaning::one_test(
                q,
                #[trigger] l@[i],
            ) is None by {
                assert(parts[i] == l@[i]);
            }
        },
        _ => {},
    }
}

/// What is no comparison, `IN`, pattern, `NOT`, `AND` or `OR` is no test.
proof fn lemma_other_test(q: Asked, of: Expr)
    requires
        !(of.says is Compare || of.says is In || of.says is Like || of.says is Not || of.says is All
            || of.says is Any),
    ensures
        meaning::one_test(q, of) is None,
{
    reveal(meaning::one_test);
}

/// An `IN` of `TO_LOWER` or `TO_UPPER` that says one text twice waits, and what compares it
/// with `true` or `false`.
pub(super) proof fn lemma_in_waits(of: Expr)
    requires
        meaning::lone_in(of),
    ensures
        !proved(of),
{
    if proved(of) {
        lemma_proved_kind(of);
        match of.says {
            Says::Compare(_, left, right) => {
                lemma_proved_kind(*left);
                lemma_proved_kind(*right);
            },
            _ => {},
        }
    }
}

/// So a part with no part that waits is no such `IN`.
pub(super) proof fn lemma_no_lone(of: Expr)
    requires
        proved(of),
    ensures
        !meaning::lone_in(of),
{
    if meaning::lone_in(of) {
        lemma_in_waits(of);
    }
}

/// A test of a casing that an `OR` may join to another reads the row, and nothing works it
/// out before.
proof fn lemma_cased_is_read(q: Asked, of: Expr)
    requires
        proved(of),
        meaning::cased_test(of) is Some,
    ensures
        super::fits::column_test(of) || super::fits::cased_texts(of),
        !meaning::row_free(of),
        super::fits::column_test(of) ==> !calm(of),
        forall|to: bool| !#[trigger] meaning::decided(q, of, to),
{
    lemma_proved_kind(of);
    if calm(of) {
        lemma_calm(of);
    }
    if let Says::In(x, _, _) = of.says {
        lemma_cased_reads(*x);
    }
    if let Says::Compare(_, left, right) = of.says {
        if meaning::cased_column(*left) is Some {
            lemma_cased_reads(*left);
        }
        if meaning::cased_column(*right) is Some {
            lemma_cased_reads(*right);
        }
    }
}

/// A part with no part that waits is joined to another only where it tests a casing of a
/// column.
pub(super) proof fn lemma_plain_part(q: Asked, parts: Seq<Expr>, i: int)
    requires
        0 <= i < parts.len(),
        proved(parts[i]),
    ensures
        meaning::one_of_several(parts, i) ==> meaning::cased_test(parts[i]) is Some
            && super::fits::column_test(parts[i]),
        calm(parts[i]) ==> !meaning::one_of_several(parts, i),
        !meaning::one_of_several_others(q, parts, i),
        !meaning::lone_in(parts[i]),
{
    lemma_proved_kind(parts[i]);
    if meaning::cased_test(parts[i]) is Some {
        lemma_cased_is_read(q, parts[i]);
    }
    lemma_no_lone(parts[i]);
    reveal(meaning::one_of_several);
    reveal(meaning::one_of_several_others);
}

/// What reads no row is of no column.
proof fn lemma_free_subject(of: Expr)
    requires
        meaning::row_free(of),
    ensures
        meaning::subject(of) is None,
    decreases of,
{
    if let Says::Call(c) = of.says {
        if meaning::is_casing(of) {
            assert(meaning::row_free(c.args@[0]));
            lemma_free_subject(c.args@[0]);
        }
    }
}

/// What reads no row says nothing of a column, so it is never a contradiction.
#[verifier::spinoff_prover]
proof fn lemma_no_facts(q: Asked, of: Expr)
    requires
        meaning::row_free(of),
    ensures
        meaning::facts(q, of) == Seq::<meaning::Fact>::empty(),
        !meaning::contradicted(q, meaning::facts(q, of)),
    decreases of, 1nat, 0nat,
{
    hide(meaning::value);
    match of.says {
        Says::All(parts) => {
            lemma_no_facts_to(q, of, parts@.len());
        },
        Says::Not(x) => match x.says {
            Says::Not(y) => {
                assert(meaning::row_free(*x));
                lemma_no_facts(q, *y);
            },
            Says::In(y, _, _) => {
                assert(meaning::row_free(*x));
                lemma_free_subject(*y);
            },
            Says::Like(like) => {
                assert(meaning::row_free(*x));
                lemma_free_subject(*like.of);
            },
            _ => {},
        },
        Says::Any(parts) => {
            if parts@.len() == 2 {
                lemma_no_facts(q, parts@[0]);
                lemma_no_facts(q, parts@[1]);
            }
        },
        Says::Compare(_, left, right) => {
            lemma_free_subject(*left);
            lemma_free_subject(*right);
            lemma_no_facts(q, *left);
            lemma_no_facts(q, *right);
        },
        Says::In(x, _, _) => {
            lemma_free_subject(*x);
        },
        Says::Like(like) => {
            lemma_free_subject(*like.of);
        },
        _ => {},
    }
    assert(meaning::facts(q, of) =~= Seq::<meaning::Fact>::empty());
    reveal(meaning::contradicted);
}

proof fn lemma_no_facts_to(q: Asked, of: Expr, n: nat)
    requires
        meaning::row_free(of),
        of.says matches Says::All(parts) && n <= parts@.len(),
    ensures
        meaning::facts_to(q, of, n) == Seq::<meaning::Fact>::empty(),
    decreases of, 0nat, n,
{
    if n > 0 {
        let parts = super::fits::parts_of(of);
        lemma_no_facts_to(q, of, (n - 1) as nat);
        assert(meaning::row_free(parts[n - 1]));
        lemma_no_facts(q, parts[n - 1]);
        assert(meaning::facts_to(q, of, n) =~= Seq::<meaning::Fact>::empty());
    }
}

/// What folds to a constant holds as that.
proof fn lemma_folds_holds(q: Asked, of: Expr, to: bool)
    requires
        meaning::folds(q, of, to),
    ensures
        meaning::row_free(of),
        meaning::holds(q, of) == meaning::said(to),
{
}

/// What is worked out to `true` before a row is read says nothing of a column either:
/// a comparison that reads a row is not worked out.
#[verifier::spinoff_prover]
proof fn lemma_true_no_facts(q: Asked, choosing: bool, of: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::decided(q, of, true),
    ensures
        meaning::facts(q, of) == Seq::<meaning::Fact>::empty(),
    decreases of, 1nat, 0nat,
{
    hide(meaning::value);
    hide(covered);
    if meaning::row_free(of) {
        lemma_no_facts(q, of);
        return;
    }
    match of.says {
        Says::All(parts) => {
            lemma_true_no_facts_to(q, choosing, of, parts@.len());
            assert(meaning::facts(q, of) =~= Seq::<meaning::Fact>::empty());
        },
        Says::Not(x) => match x.says {
            Says::Not(y) => {
                lemma_proved_not(of, *x);
                lemma_proved_not(*x, *y);
                lemma_covered_not(q, choosing, of, *x);
                lemma_covered_not(q, choosing, *x, *y);
                assert(meaning::decided(q, *x, false));
                if meaning::row_free(*x) {
                    lemma_no_facts(q, *y);
                } else {
                    lemma_true_no_facts(q, choosing, *y);
                }
                assert(meaning::facts(q, of) == meaning::facts(q, *y));
            },
            _ => {
                if !meaning::is_logic(*x) {
                    lemma_decided_reads_none(q, of, true);
                    assert(false);
                }
                assert(meaning::facts(q, of) =~= Seq::<meaning::Fact>::empty());
            },
        },
        Says::Any(parts) => {
            if parts@.len() == 2 {
                assert(joins(of, parts@, false));
                lemma_proved_part(of, parts@, 0);
                lemma_proved_part(of, parts@, 1);
                lemma_covered_part(q, choosing, of, parts@, false, 0);
                lemma_covered_part(q, choosing, of, parts@, false, 1);
                // The part that is left is the one worked out.
                let k = choose|k: int|
                    0 <= k < parts@.len() && meaning::decided(q, #[trigger] parts@[k], true);
                assert(k == 0 || k == 1);
                if meaning::folds(q, parts@[1], false) {
                    lemma_constant(q, choosing, parts@[1]);
                    lemma_folds_holds(q, parts@[1], false);
                    if meaning::decided(q, parts@[1], true) {
                        assert(meaning::holds(q, parts@[1]) == meaning::said(true));
                        assert(false);
                    }
                    assert(k == 0);
                    lemma_true_no_facts(q, choosing, parts@[0]);
                } else if meaning::folds(q, parts@[0], false) {
                    lemma_constant(q, choosing, parts@[0]);
                    lemma_folds_holds(q, parts@[0], false);
                    if meaning::decided(q, parts@[0], true) {
                        assert(meaning::holds(q, parts@[0]) == meaning::said(true));
                        assert(false);
                    }
                    assert(k == 1);
                    lemma_true_no_facts(q, choosing, parts@[1]);
                }
            }
            assert(meaning::facts(q, of) =~= Seq::<meaning::Fact>::empty());
        },
        _ => {
            lemma_decided_reads_none(q, of, true);
            assert(false);
        },
    }
    assert(meaning::facts(q, of) =~= Seq::<meaning::Fact>::empty());
}

proof fn lemma_true_no_facts_to(q: Asked, choosing: bool, of: Expr, n: nat)
    requires
        proved(of),
        covered(q, choosing, of),
        !meaning::row_free(of),
        meaning::decided(q, of, true),
        of.says matches Says::All(parts) && n <= parts@.len(),
    ensures
        meaning::facts_to(q, of, n) == Seq::<meaning::Fact>::empty(),
    decreases of, 0nat, n,
{
    if n > 0 {
        let parts = super::fits::parts_of(of);
        lemma_true_no_facts_to(q, choosing, of, (n - 1) as nat);
        lemma_proved_part(of, parts, n - 1);
        assert(joins(of, parts, true));
        lemma_covered_part(q, choosing, of, parts, true, n - 1);
        assert(meaning::decided(q, parts[n - 1], true));
        lemma_true_no_facts(q, choosing, parts[n - 1]);
        assert(meaning::facts_to(q, of, n) =~= Seq::<meaning::Fact>::empty());
    }
}

/// The value of `NOT x`, and whether it holds.
proof fn lemma_not_holds(q: Asked, of: Expr, x: Expr)
    requires
        of.says matches Says::Not(y) && *y == x,
    ensures
        meaning::value(q, of) == meaning::as_value(meaning::negation_truth(q, x)),
        meaning::holds(q, of) == meaning::negation_truth(q, x),
{
    meaning::lemma_truth_of_value(meaning::negation_truth(q, x));
}

/// `NOT` of such a condition is the `not` of it.
#[verifier::spinoff_prover]
proof fn lemma_negation(q: Asked, of: Expr)
    requires
        calm(of),
    ensures
        meaning::negation_truth(q, of) == not(meaning::holds(q, of)),
    decreases of, 1nat,
{
    match of.says {
        Says::Not(x) => {
            lemma_negation_twice(q, of, *x);
        },
        _ => {
            lemma_negation_plain(q, of);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_negation_plain(q: Asked, of: Expr)
    requires
        calm(of),
        !(of.says is Not),
    ensures
        meaning::negation_truth(q, of) == not(meaning::holds(q, of)),
{
    lemma_proved_kind(of);
    lemma_calm(of);
    lemma_no_test(q, of);
    if let Says::Like(like) = of.says {
        let under = Stands { choosing: false, several: false, under_not: true };
        let plain = Stands { choosing: false, several: false, under_not: false };
        if meaning::is_casing(*like.of) {
            super::like_proof::lemma_uncased_not(q, of, like, under);
            super::like_proof::lemma_uncased_not(q, of, like, plain);
        } else {
            super::like_proof::lemma_like_said(q, of, like, under);
            super::like_proof::lemma_like_said(q, of, like, plain);
        }
        assert(meaning::negation_truth(q, of) == not(meaning::holds(q, of)));
    }
    if of.says is Compare {
        lemma_negation_compare(q, of);
    }
    if of.says is In {
        super::among_proof::lemma_in_not(q, of);
    }
}

/// `NOT` of a comparison that is proved is the `not` of it.
#[verifier::spinoff_prover]
proof fn lemma_negation_compare(q: Asked, of: Expr)
    requires
        calm(of),
        of.says is Compare,
    ensures
        meaning::negation_truth(q, of) == not(meaning::holds(q, of)),
{
    lemma_proved_kind(of);
    lemma_calm(of);
    match of.says {
        Says::Compare(op, left, right) => {
            lemma_no_test(q, *left);
            lemma_no_test(q, *right);
            assert(!meaning::is_casing(*left) && !meaning::is_casing(*right));
            reveal(meaning::one_test);
            assert(!super::compared_said::casing_branch(q, op, *left, *right));
            assert(!super::compared_said::bool_quirk(q, op, *left, *right));
            lemma_no_lone(of);
            super::compared_said::lemma_negation_generic(q, of, op, *left, *right);
            super::compared_said::lemma_holds_generic(q, of, op, *left, *right);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_negation_twice(q: Asked, of: Expr, x: Expr)
    requires
        calm(of),
        of.says matches Says::Not(y) && *y == x,
    ensures
        meaning::negation_truth(q, of) == not(meaning::holds(q, of)),
    decreases of, 0nat,
{
    hide(meaning::negation_truth);
    lemma_proved_not(of, x);
    lemma_calm(of);
    lemma_no_test(q, of);
    lemma_negation(q, x);
    lemma_not_holds(q, of, x);
    lemma_no_lone(x);
    lemma_no_lone(of);
    lemma_negation_under(q, of, x);
}

/// `NOT` of `NOT x` is what `x` holds.
#[verifier::spinoff_prover]
proof fn lemma_negation_under(q: Asked, of: Expr, x: Expr)
    requires
        of.says matches Says::Not(y) && *y == x,
        meaning::one_test(q, of) is None,
        !meaning::lone_in(x),
        !meaning::lone_in(of),
    ensures
        meaning::negation_truth(q, of) == meaning::holds(q, x),
{
}

/// What the parts of an `AND` or `OR` hold.
pub(super) open spec fn held_truths(q: Asked, parts: Seq<Expr>) -> Seq<Truth> {
    Seq::new(parts.len(), |i: int| meaning::holds(q, parts[i]))
}

/// The value of an `AND` that reads no row is `all` of what its parts hold.
#[verifier::spinoff_prover]
proof fn lemma_holds_all(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        proved(of),
        meaning::row_free(of),
        of.says matches Says::All(list) && list@ == parts,
        !meaning::lists_side(q, of),
    ensures
        meaning::holds(q, of) == all(held_truths(q, parts)),
{
    hide(meaning::facts);
    let n = parts.len();
    lemma_no_facts(q, of);
    lemma_value_all(q, of, parts);
    let each = meaning::values_to(q, of, n);
    meaning::lemma_values_to(q, of, n);
    let said = each.map_values(|v: Value| meaning::as_truth(v));
    assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == held_truths(q, parts)[i] by {
        lemma_each_holds(q, of, parts, i);
        assert(said[i] == meaning::as_truth(each[i]));
    }
    assert(said =~= held_truths(q, parts));
    meaning::lemma_truth_of_value(all(said));
    assert(meaning::all_truth(q, meaning::facts(q, of), each) == all(said));
}

/// The value of an `OR` is `any` of what its parts hold.
#[verifier::spinoff_prover]
proof fn lemma_holds_any(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        calm(of),
        of.says matches Says::Any(list) && list@ == parts,
        !meaning::lists_side(q, of),
    ensures
        meaning::holds(q, of) == any(held_truths(q, parts)),
{
    let n = parts.len();
    let said = meaning::any_parts(q, of, n);
    meaning::lemma_any_parts(q, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == held_truths(q, parts)[i] by {
        lemma_calm(of);
        assert(calm(parts[i]));
        lemma_plain_part(q, parts, i);
        assert(said[i] == meaning::any_part(q, of, i));
    }
    assert(said =~= held_truths(q, parts));
    lemma_value_any(q, of, parts);
    meaning::lemma_truth_of_value(any(said));
}

/// What is covered of a comparison is of its sides.
#[verifier::spinoff_prover]
proof fn lemma_covered_sides(q: Asked, choosing: bool, of: Expr)
    requires
        covered(q, choosing, of),
        of.says is Compare,
    ensures
        super::compared_said::agrees_compared(q, of),
        of.says matches Says::Compare(_, left, right) ==> covered(q, choosing, *left) && covered(
            q,
            choosing,
            *right,
        ),
{
    reveal_with_fuel(super::fits::everywhere, 2);
}

/// A comparison with null is null.
#[verifier::spinoff_prover]
proof fn lemma_compared_null(q: Asked, choosing: bool, of: Expr)
    requires
        calm(of),
        covered(q, choosing, of),
        of.says matches Says::Compare(_, left, right) && (meaning::value(q, *left) is Missing
            || meaning::value(q, *right) is Missing),
    ensures
        meaning::holds(q, of) == Truth::Unknown,
        meaning::value(q, of) is Missing,
{
    hide(super::fits::covered);
    lemma_covered_sides(q, choosing, of);
    lemma_proved_kind(of);
    match of.says {
        Says::Compare(op, left, right) => {
            lemma_calm(of);
            reveal(super::compared_said::agrees_compared);
            assert(!super::compared_said::casing_branch(q, op, *left, *right));
            super::compared_said::lemma_holds_generic(q, of, op, *left, *right);
            super::compared_proof::lemma_text_value(q, *left);
            super::compared_proof::lemma_text_value(q, *right);
            assert(super::compared_said::generic(q, op, *left, *right) == Truth::Unknown) by {
                reveal(meaning::compared);
            }
        },
        _ => {},
    }
}

/// Of a condition that reads no row and has no part that waits, what is worked
/// out before a row is read is what it holds, and so is what a `WHERE` gives.
#[verifier::spinoff_prover]
proof fn lemma_constant(q: Asked, choosing: bool, of: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
    ensures
        forall|to: bool| #[trigger]
            meaning::decided(q, of, to) ==> meaning::holds(q, of) == meaning::said(to),
        meaning::null_for_all(q, of) ==> meaning::holds(q, of) == Truth::Unknown && meaning::value(
            q,
            of,
        ) is Missing,
        meaning::filtered(q, of) == meaning::holds(q, of),
    decreases of, 2nat,
{
    hide(covered);
    lemma_proved_kind(of);
    reveal_with_fuel(super::fits::everywhere, 1);
    assert(!super::fits::waits(of));
    match of.says {
        Says::All(parts) => {
            lemma_constant_sides(q, choosing, of);
            lemma_constant_all(q, choosing, of, parts@);
            lemma_value_all(q, of, parts@);
        },
        Says::Any(parts) => {
            lemma_constant_sides(q, choosing, of);
            lemma_constant_any(q, choosing, of, parts@);
            lemma_value_any(q, of, parts@);
        },
        Says::Not(x) => {
            lemma_constant_not(q, choosing, of, *x);
            lemma_not_holds(q, of, *x);
        },
        Says::Minus(x) => {
            lemma_constant_minus(q, choosing, of, *x);
        },
        Says::Chain(..) => {
            lemma_constant_chain(q, choosing, of);
        },
        Says::Null => {},
        Says::Compare(_, left, right) => {
            lemma_constant_compare(q, choosing, of, *left, *right);
        },
        Says::In(x, _, _) => {
            lemma_constant_in(q, choosing, of, *x);
        },
        Says::IsNull(x, not) => {
            assert(meaning::value(q, of) is Bool);
        },
        Says::Call(c) => {
            lemma_call_not_null(q.cols, of, c);
        },
        Says::List(items) => {
            reveal_with_fuel(super::fits::everywhere, 1);
            reveal(super::array_proof::plain_list);
            if items@.len() > 0 {
                let first = items@[0].1;
                assert(first.says is Number || first.says is Bool || first.says is Text);
                assert(!(meaning::type_of(q.cols, first) is Null));
            }
            assert(!(meaning::type_of(q.cols, of) is Null));
        },
        Says::Like(like) => {
            assert(!meaning::row_free(*like.of));
            assert(false);
        },
        Says::Cast(x, _) => {
            lemma_constant_cast(q, choosing, of, *x);
        },
        _ => {
            assert(!(meaning::type_of(q.cols, of) is Null));
        },
    }
}

/// The same of a cast.
#[verifier::spinoff_prover]
proof fn lemma_constant_cast(q: Asked, choosing: bool, of: Expr, x: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says matches Says::Cast(y, _) && *y == x,
    ensures
        !(meaning::type_of(q.cols, of) is Null),
        meaning::null_for_all(q, x) ==> meaning::value(q, of) is Missing,
    decreases of, 1nat,
{
    lemma_proved_kind(of);
    assert(covered(q, choosing, x) && super::fits_call::agrees_rows(q, of)) by {
        reveal_with_fuel(super::fits::everywhere, 1);
    }
    let to = match of.says {
        Says::Cast(_, to) => to@,
        _ => arbitrary(),
    };
    lemma_cast_type(to, meaning::type_of(q.cols, x));
    lemma_constant(q, choosing, x);
    if meaning::null_for_all(q, x) {
        lemma_cast_missing(q, of, x);
    }
}

/// The same of an `IN`.
#[verifier::spinoff_prover]
proof fn lemma_constant_in(q: Asked, choosing: bool, of: Expr, x: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says matches Says::In(y, _, _) && *y == x,
    ensures
        forall|to: bool| #[trigger]
            meaning::decided(q, of, to) ==> meaning::holds(q, of) == meaning::said(to),
        meaning::null_for_all(q, of) ==> meaning::holds(q, of) == Truth::Unknown && meaning::value(
            q,
            of,
        ) is Missing,
        meaning::filtered(q, of) == meaning::holds(q, of),
    decreases of, 1nat,
{
    hide(covered);
    lemma_proved_kind(of);
    super::among_proof::lemma_covered_operand(q, choosing, of, x);
    lemma_constant(q, choosing, x);
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    if meaning::value(q, x) is Missing {
        super::among_proof::lemma_in_null(q, choosing, of);
    }
}

/// `-x` of a constant is null where that is: a number that the query writes is none.
#[verifier::spinoff_prover]
proof fn lemma_constant_minus(q: Asked, choosing: bool, of: Expr, x: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says matches Says::Minus(y) && *y == x,
    ensures
        meaning::null_for_all(q, of) ==> meaning::value(q, of) is Missing,
    decreases of, 1nat,
{
    hide(covered);
    lemma_proved_kind(of);
    assert(proved(x)) by {
        reveal_with_fuel(super::fits::everywhere, 1);
    }
    assert(covered(q, choosing, x) && super::fits::agrees_number(x)) by {
        reveal(covered);
        reveal_with_fuel(super::fits::everywhere, 2);
    }
    lemma_constant(q, choosing, x);
    assert(meaning::type_of(q.cols, of) is Null ==> meaning::null_for_all(q, x));
    if meaning::null_for_all(q, x) {
        assert(meaning::value(q, x) is Missing);
        assert(!(x.says is Number));
        reveal(meaning::negated);
    }
}

/// What is covered of a chain is of its operands.
#[verifier::spinoff_prover]
proof fn lemma_chain_operands(q: Asked, choosing: bool, of: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        of.says is Chain,
    ensures
        of.says matches Says::Chain(first, rest) && proved(*first) && covered(q, choosing, *first)
            && forall|i: int|
            0 <= i < rest@.len() ==> proved((#[trigger] rest@[i]).1) && covered(
                q,
                choosing,
                rest@[i].1,
            ),
{
    reveal_with_fuel(super::fits::everywhere, 1);
}

/// A chain of constants is null where one of them is.
#[verifier::spinoff_prover]
proof fn lemma_constant_chain(q: Asked, choosing: bool, of: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says is Chain,
    ensures
        meaning::null_for_all(q, of) ==> meaning::value(q, of) is Missing,
    decreases of, 1nat,
{
    hide(covered);
    hide(super::fits::everywhere);
    hide(meaning::holds);
    hide(meaning::filtered);
    hide(meaning::decided);
    hide(meaning::type_of);
    hide(meaning::chain_type);
    if let Says::Chain(first, rest) = of.says {
        let parts = rest@;
        let n = parts.len();
        lemma_chain_operands(q, choosing, of);
        lemma_constant(q, choosing, *first);
        assert forall|i: int|
            0 <= i < n && meaning::null_for_all(q, (#[trigger] parts[i]).1) implies meaning::value(
            q,
            parts[i].1,
        ) is Missing by {
            assert(meaning::row_free(parts[i].1));
            lemma_constant(q, choosing, parts[i].1);
        }
        if meaning::type_of(q.cols, of) is Null {
            lemma_chain_null_type(q, of);
            if n > 0 {
                assert(meaning::null_for_all(q, parts[n - 1].1));
            }
        }
        if meaning::null_for_all(q, of) && !(meaning::value(q, of) is Missing) {
            if meaning::null_for_all(q, *first) {
                lemma_chain_missing(q, of, 0, n);
            } else {
                let i = choose|i: int|
                    0 <= i < n && meaning::null_for_all(q, (#[trigger] parts[i]).1);
                lemma_chain_null_step(q, of, i);
                lemma_chain_missing(q, of, (i + 1) as nat, n);
            }
        }
    }
}

/// A chain is null after a step whose operand is.
proof fn lemma_chain_null_step(q: Asked, of: Expr, i: int)
    requires
        of.says matches Says::Chain(_, rest) && 0 <= i < rest@.len() && meaning::value(
            q,
            rest@[i].1,
        ) is Missing,
    ensures
        meaning::chain_value(q, of, (i + 1) as nat) is Missing,
{
    reveal(meaning::operate);
}

/// The type of a chain is that of null where its last operand is one, or it has one operand.
proof fn lemma_chain_null_type(q: Asked, of: Expr)
    requires
        of.says is Chain,
        meaning::type_of(q.cols, of) is Null,
    ensures
        of.says matches Says::Chain(first, rest) && if rest@.len() > 0 {
            meaning::type_of(q.cols, rest@[rest@.len() - 1].1) is Null
        } else {
            meaning::type_of(q.cols, *first) is Null
        },
{
    if let Says::Chain(first, rest) = of.says {
        let n = rest@.len();
        assert(meaning::type_of(q.cols, of) == meaning::chain_type(q.cols, of, n));
        if n > 0 {
            let before = meaning::chain_type(q.cols, of, (n - 1) as nat);
            let last = meaning::type_of(q.cols, rest@[n - 1].1);
            assert(meaning::chain_type(q.cols, of, n) == meaning::joined_type(before, last));
        } else {
            assert(meaning::chain_type(q.cols, of, n) == meaning::type_of(q.cols, *first));
        }
    }
}

/// A chain that is null after some steps is null after the others.
proof fn lemma_chain_missing(q: Asked, of: Expr, from: nat, n: nat)
    requires
        of.says matches Says::Chain(_, rest) && from <= n <= rest@.len(),
        meaning::chain_value(q, of, from) is Missing,
    ensures
        meaning::chain_value(q, of, n) is Missing,
    decreases n - from,
{
    if from < n {
        lemma_chain_missing(q, of, from, (n - 1) as nat);
        reveal(meaning::operate);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_constant_compare(q: Asked, choosing: bool, of: Expr, left: Expr, right: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says matches Says::Compare(_, x, y) && *x == left && *y == right,
    ensures
        forall|to: bool| #[trigger]
            meaning::decided(q, of, to) ==> meaning::holds(q, of) == meaning::said(to),
        meaning::null_for_all(q, of) ==> meaning::holds(q, of) == Truth::Unknown && meaning::value(
            q,
            of,
        ) is Missing,
        meaning::filtered(q, of) == meaning::holds(q, of),
    decreases of, 1nat,
{
    hide(meaning::value);
    hide(covered);
    lemma_proved_kind(of);
    lemma_covered_sides(q, choosing, of);
    lemma_constant(q, choosing, left);
    lemma_constant(q, choosing, right);
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    if meaning::value(q, left) is Missing || meaning::value(q, right) is Missing {
        lemma_compared_null(q, choosing, of);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_constant_parts(q: Asked, choosing: bool, of: Expr, parts: Seq<Expr>)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says is All || of.says is Any,
        parts == super::fits::parts_of(of),
    ensures
        forall|i: int|
            0 <= i < parts.len() ==> {
                &&& proved(#[trigger] parts[i])
                &&& meaning::row_free(parts[i])
                &&& forall|to: bool| #[trigger]
                    meaning::decided(q, parts[i], to) <==> meaning::holds(q, parts[i])
                        == meaning::said(to) || meaning::decided(q, parts[i], to)
                &&& forall|to: bool| #[trigger]
                    meaning::decided(q, parts[i], to) ==> meaning::holds(q, parts[i])
                        == meaning::said(to)
                &&& meaning::holds(q, parts[i]) == Truth::True ==> meaning::decided(
                    q,
                    parts[i],
                    true,
                )
                &&& meaning::holds(q, parts[i]) == Truth::False ==> meaning::decided(
                    q,
                    parts[i],
                    false,
                )
                &&& meaning::null_for_all(q, parts[i]) ==> meaning::holds(q, parts[i])
                    == Truth::Unknown
                &&& meaning::filtered(q, parts[i]) == meaning::holds(q, parts[i])
            },
    decreases of, 0nat,
{
    hide(meaning::value);
    hide(meaning::null_for_all);
    hide(meaning::filtered);
    assert forall|i: int| 0 <= i < parts.len() implies {
        &&& proved(#[trigger] parts[i])
        &&& meaning::row_free(parts[i])
        &&& forall|to: bool| #[trigger]
            meaning::decided(q, parts[i], to) <==> meaning::holds(q, parts[i]) == meaning::said(to)
                || meaning::decided(q, parts[i], to)
        &&& forall|to: bool| #[trigger]
            meaning::decided(q, parts[i], to) ==> meaning::holds(q, parts[i]) == meaning::said(to)
        &&& meaning::holds(q, parts[i]) == Truth::True ==> meaning::decided(q, parts[i], true)
        &&& meaning::holds(q, parts[i]) == Truth::False ==> meaning::decided(q, parts[i], false)
        &&& meaning::null_for_all(q, parts[i]) ==> meaning::holds(q, parts[i]) == Truth::Unknown
        &&& meaning::filtered(q, parts[i]) == meaning::holds(q, parts[i])
    } by {
        lemma_proved_part(of, parts, i);
        assert(meaning::row_free(parts[i]));
        assert(joins(of, parts, of.says is All));
        lemma_covered_part(q, choosing, of, parts, of.says is All, i);
        lemma_constant(q, choosing, parts[i]);
        lemma_folded(q, parts[i]);
    }
}

/// What reads no row and holds or fails is worked out to that.
proof fn lemma_folded(q: Asked, of: Expr)
    requires
        meaning::row_free(of),
    ensures
        meaning::holds(q, of) == Truth::True ==> meaning::decided(q, of, true),
        meaning::holds(q, of) == Truth::False ==> meaning::decided(q, of, false),
{
    hide(meaning::holds);
}

#[verifier::spinoff_prover]
proof fn lemma_constant_all(q: Asked, choosing: bool, of: Expr, parts: Seq<Expr>)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says matches Says::All(list) && list@ == parts,
    ensures
        forall|to: bool| #[trigger]
            meaning::decided(q, of, to) ==> meaning::holds(q, of) == meaning::said(to),
        meaning::null_for_all(q, of) ==> meaning::holds(q, of) == Truth::Unknown,
        meaning::filtered(q, of) == meaning::holds(q, of),
    decreases of, 1nat,
{
    hide(meaning::value);
    hide(meaning::facts);
    assert(super::fits::parts_of(of) == parts);
    lemma_constant_sides(q, choosing, of);
    lemma_constant_parts(q, choosing, of, parts);
    lemma_holds_all(q, of, parts);
    lemma_no_facts(q, of);
    let n = parts.len();
    let hs = held_truths(q, parts);
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    assert forall|to: bool| #[trigger] meaning::decided(q, of, to) implies meaning::holds(q, of)
        == meaning::said(to) by {
        if meaning::holds(q, of) != meaning::said(to) {
            if to {
                assert forall|i: int| 0 <= i < n implies #[trigger] hs[i] == Truth::True by {
                    assert(meaning::decided(q, parts[i], true));
                }
                lemma_all_true(hs);
            } else {
                let i = choose|i: int|
                    0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], false);
                assert(hs[i] == Truth::False);
                lemma_all_has_false(hs, i);
            }
        }
    }
    if meaning::null_for_all(q, of) && !(meaning::value(q, of) is Missing) {
        let i = choose|i: int|
            0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i]);
        assert(hs[i] == Truth::Unknown);
        assert forall|j: int| 0 <= j < n implies #[trigger] hs[j] != Truth::False by {
            if hs[j] == Truth::False {
                assert(meaning::decided(q, parts[j], false));
            }
        }
        assert(hs.contains(Truth::Unknown));
        assert(all(hs) == Truth::Unknown);
    }
    let kept = meaning::filtered_all(q, of, n);
    meaning::lemma_filtered_all(q, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == hs[i] by {
        lemma_filtered_conjunct(q, of, parts, i);
        assert(meaning::filtered(q, parts[i]) == meaning::holds(q, parts[i]));
    }
    assert(kept =~= hs);
    if meaning::value(q, of) is Missing {
        assert(meaning::holds(q, of) == Truth::Unknown);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_constant_any(q: Asked, choosing: bool, of: Expr, parts: Seq<Expr>)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says matches Says::Any(list) && list@ == parts,
    ensures
        forall|to: bool| #[trigger]
            meaning::decided(q, of, to) ==> meaning::holds(q, of) == meaning::said(to),
        meaning::null_for_all(q, of) ==> meaning::holds(q, of) == Truth::Unknown,
        meaning::filtered(q, of) == meaning::holds(q, of),
    decreases of, 1nat,
{
    hide(meaning::is_casing);
    hide(meaning::value);
    assert(super::fits::parts_of(of) == parts);
    lemma_constant_sides(q, choosing, of);
    lemma_constant_parts(q, choosing, of, parts);
    lemma_holds_any(q, of, parts);
    let n = parts.len();
    let hs = held_truths(q, parts);
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    assert forall|to: bool| #[trigger] meaning::decided(q, of, to) implies meaning::holds(q, of)
        == meaning::said(to) by {
        if meaning::holds(q, of) != meaning::said(to) {
            if to {
                let i = choose|i: int|
                    0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], true);
                assert(hs[i] == Truth::True);
                lemma_any_has_true(hs, i);
            } else {
                assert forall|i: int| 0 <= i < n implies #[trigger] hs[i] == Truth::False by {
                    assert(meaning::decided(q, parts[i], false));
                }
                lemma_any_false(hs);
            }
        }
    }
    if meaning::null_for_all(q, of) && !(meaning::value(q, of) is Missing) {
        let i = choose|i: int|
            0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i]);
        assert(hs[i] == Truth::Unknown);
        assert forall|j: int| 0 <= j < n implies #[trigger] hs[j] != Truth::True by {
            if !meaning::null_for_all(q, parts[j]) {
                assert(meaning::decided(q, parts[j], false));
            }
        }
        assert(hs.contains(Truth::Unknown));
        assert(any(hs) == Truth::Unknown);
    }
    let kept = meaning::filtered_any(q, of, n);
    meaning::lemma_filtered_any(q, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == if meaning::null_for_all(
        q,
        parts[i],
    ) {
        Truth::False
    } else {
        hs[i]
    } by {
        lemma_plain_part(q, parts, i);
        assert(kept[i] == meaning::filtered_any_part(q, of, i));
        assert(meaning::filtered(q, parts[i]) == meaning::holds(q, parts[i]));
    }
    if meaning::value(q, of) is Missing {
        assert(meaning::holds(q, of) == Truth::Unknown);
    }
    if !meaning::decided(q, of, true) && !meaning::null_for_all(q, of) {
        if exists|i: int| 0 <= i < n && #[trigger] hs[i] == Truth::True {
            let i = choose|i: int| 0 <= i < n && #[trigger] hs[i] == Truth::True;
            assert(!meaning::null_for_all(q, parts[i]));
            lemma_any_has_true(kept, i);
            lemma_any_has_true(hs, i);
        } else if exists|i: int| 0 <= i < n && #[trigger] hs[i] == Truth::Unknown {
            // A part that is unknown and not gone is left.
            assert(exists|i: int|
                0 <= i < n && #[trigger] hs[i] == Truth::Unknown && !meaning::null_for_all(
                    q,
                    parts[i],
                )) by {
                if forall|i: int|
                    0 <= i < n && #[trigger] hs[i] == Truth::Unknown ==> meaning::null_for_all(
                        q,
                        parts[i],
                    ) {
                    let u = choose|i: int| 0 <= i < n && #[trigger] hs[i] == Truth::Unknown;
                    assert(meaning::null_for_all(q, parts[u]));
                    assert forall|j: int| 0 <= j < n implies meaning::null_for_all(
                        q,
                        #[trigger] parts[j],
                    ) || meaning::decided(q, parts[j], false) by {
                        assert(hs[j] == meaning::holds(q, parts[j]));
                    }
                    assert(meaning::null_for_all(q, of)) by {
                        reveal_with_fuel(meaning::null_for_all, 1);
                    }
                }
            }
            let i = choose|i: int|
                0 <= i < n && #[trigger] hs[i] == Truth::Unknown && !meaning::null_for_all(
                    q,
                    parts[i],
                );
            assert(kept[i] == Truth::Unknown);
            assert(kept.contains(Truth::Unknown));
            assert(hs.contains(Truth::Unknown));
            assert(!kept.contains(Truth::True));
            assert(!hs.contains(Truth::True));
        } else {
            assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == Truth::False && hs[i]
                == Truth::False by {
                assert(hs[i] == meaning::holds(q, parts[i]));
            }
            lemma_any_false(kept);
            assert(hs =~= kept);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_constant_not(q: Asked, choosing: bool, of: Expr, x: Expr)
    requires
        proved(of),
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says matches Says::Not(y) && *y == x,
    ensures
        forall|to: bool| #[trigger]
            meaning::decided(q, of, to) ==> meaning::holds(q, of) == meaning::said(to),
        meaning::null_for_all(q, of) ==> meaning::holds(q, of) == Truth::Unknown,
        meaning::filtered(q, of) == meaning::holds(q, of),
    decreases of, 1nat,
{
    hide(meaning::value);
    hide(meaning::negation_truth);
    hide(meaning::holds);
    lemma_proved_not(of, x);
    assert(meaning::row_free(x));
    lemma_covered_not(q, choosing, of, x);
    lemma_constant(q, choosing, x);
    lemma_no_test(q, x);
    lemma_not_holds(q, of, x);
    lemma_negation(q, x);
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    assert forall|to: bool| #[trigger] meaning::decided(q, of, to) implies meaning::holds(q, of)
        == meaning::said(to) by {
        if meaning::holds(q, of) != meaning::said(to) {
            assert(meaning::decided(q, x, !to));
        }
    }
    if meaning::null_for_all(q, of) && !(meaning::value(q, of) is Missing) {
        assert(meaning::null_for_all(q, x));
    }
    if meaning::value(q, of) is Missing {
        assert(meaning::holds(q, of) == Truth::Unknown) by {
            reveal(meaning::holds);
        }
    }
}

/// A part of an `AND` that has no part that waits is no `IN` of a casing that
/// says one text twice (`lone_in`).
proof fn lemma_part_not_lone(of: Expr, parts: Seq<Expr>, i: int)
    requires
        proved(of),
        of.says matches Says::All(list) && list@ == parts,
        0 <= i < parts.len(),
    ensures
        !meaning::lone_in(parts[i]),
{
    lemma_proved_part(of, parts, i);
    lemma_no_lone(parts[i]);
}

/// What a part of an `AND` is to it in a `WHERE`.
proof fn lemma_filtered_conjunct(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        proved(of),
        of.says matches Says::All(list) && list@ == parts,
        0 <= i < parts.len(),
    ensures
        meaning::filtered_all_part(q, of, i) == meaning::filtered(q, parts[i]),
{
    lemma_part_not_lone(of, parts, i);
}

/// The value of a part of an `AND`, as a condition.
proof fn lemma_each_holds(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        proved(of),
        of.says matches Says::All(list) && list@ == parts,
        0 <= i < parts.len(),
    ensures
        meaning::as_truth(meaning::value_at(q, of, i)) == meaning::holds(q, parts[i]),
{
    lemma_part_not_lone(of, parts, i);
}

/// The value of an `OR` is `any` of what its parts are to it.
proof fn lemma_value_any(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        !meaning::lists_side(q, of),
    ensures
        meaning::value(q, of) == meaning::as_value(any(meaning::any_parts(q, of, parts.len()))),
{
}

/// The value of an `AND`.
proof fn lemma_value_all(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::All(list) && list@ == parts,
        !meaning::lists_side(q, of),
    ensures
        meaning::value(q, of) == meaning::as_value(
            meaning::all_truth(q, meaning::facts(q, of), meaning::values_to(q, of, parts.len())),
        ),
{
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
            says(either.formal(), p) ==> (p matches means::Predicate::Any(ps)
                && crate::made::each_says(first, ps)),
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
        forall|w: World, at: Scope, t: Truth| #[trigger]
            stays_truth(w, of, at, t) ==> stays_truth(w, r, at, Truth::Unknown),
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
            && super::fits::finds_in(w, expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        if fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr) {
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
pub(super) proof fn lemma_given_worth(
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
    lemma_other_test(q, expr);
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
    lemma_other_test(q, expr);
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
        super::matched_proof::truth_matched(l, r, field, asked, false, stands),
    ensures
        truth_of(l, r, expr, whole),
{
    hide(meaning::value);
    hide(said_of);
    hide(stays_truth);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && super::fits::finds_in(w, expr) implies #[trigger] stays_truth(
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
        assert(super::matched_proof::agrees_matches(q, expr));
        let t = meaning::said(meaning::matched(q, field, meaning::value(q, asked), false));
        assert(stays_truth(w, r, at, t));
        lemma_said_match(q, expr, field, asked, whole);
    }
}

/// A value written as a condition.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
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
        bare(l, of, expr, stands),
        get(of.term.formal(), "bool"@) is Some ==> get(of.term.formal(), "bool"@) == Some(
            r.formal(),
        ),
        get(of.term.formal(), "bool"@) is None ==> forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
            const_agrees(of.term.formal(), v) && stays_worth(w, of.term, at, v) ==> stays_truth(
                w,
                r,
                at,
                meaning::as_truth(v),
            ),
    ensures
        truth_of(l, r, expr, whole),
{
    hide(meaning::value);
    hide(said_of);
    hide(stays_truth);
    hide(stays_worth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    reveal(bare);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && super::fits::finds_in(w, expr) && !super::fits::written_only(
            expr,
        ) implies #[trigger] stays_truth(w, r, at, said_of(q, expr, whole)) by {
        if fits(l, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !super::fits::written_only(expr) {
            lemma_steady(q, whole, stands, expr);
            let v = meaning::value(q, expr);
            lemma_given_worth(l, of, expr, stands, q, w, at);
            assert(stays_worth(w, of.term, at, v));
            assert(const_agrees(of.term.formal(), v));
            assert(super::fits::unwraps(l, of, expr, stands));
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
    lemma_other_test(q, expr);
    assert(meaning::cased_test(expr) is None);
    meaning::lemma_truth_of_value(meaning::holds(q, expr));
}

// `AND` and `OR` --------------------------------------------------------------------
/// Whether `of` is the `AND` or the `OR` of these parts.
pub(super) open spec fn joins(of: Expr, parts: Seq<Expr>, and: bool) -> bool {
    if and {
        of.says matches Says::All(list) && list@ == parts
    } else {
        of.says matches Says::Any(list) && list@ == parts
    }
}

/// What the part at `i` of an `AND` or `OR` is to it.
pub(super) open spec fn part_truth(q: Asked, of: Expr, i: int, and: bool, choosing: bool) -> Truth {
    if and {
        if choosing {
            meaning::filtered(q, super::fits::parts_of(of)[i])
        } else {
            meaning::holds(q, super::fits::parts_of(of)[i])
        }
    } else {
        if choosing {
            meaning::filtered_any_part(q, of, i)
        } else {
            meaning::any_part(q, of, i)
        }
    }
}

/// Whether a predicate is what the part at `i` is to its `AND` or `OR`.
pub(super) open spec fn part_read(
    l: Lower<'_>,
    p: Predicate,
    of: Expr,
    i: int,
    and: bool,
    stands: Stands,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, p, at, part_truth(q, of, i, and, stands.choosing))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) ==> stays_truth(
            w,
            p,
            at,
            part_truth(q, of, i, and, stands.choosing),
        )
}

/// What is covered of an `AND` or `OR` is covered of each part, and no part is
/// `*` or a map.
#[verifier::spinoff_prover]
proof fn lemma_covered_part(q: Asked, choosing: bool, of: Expr, parts: Seq<Expr>, and: bool, i: int)
    requires
        joins(of, parts, and),
        0 <= i < parts.len(),
        covered(q, choosing, of),
    ensures
        covered(q, choosing, parts[i]),
        !super::fits::written_only(parts[i]),
{
    reveal_with_fuel(super::fits::everywhere, 2);
    assert(super::fits::agrees_read(of));
}

/// The predicate of a part says what the part is to its `AND` or `OR`.
#[verifier::spinoff_prover]
proof fn lemma_part_said(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    i: int,
    stands: Stands,
    among: Stands,
)
    requires
        joins(of, parts, and),
        0 <= i < parts.len(),
        proved(of),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        !stands.under_not,
        among == (Stands {
            choosing: stands.choosing,
            several: !and && super::fits::seen_shares(q.text, parts[i], parts),
            under_not: false,
        }),
        !and && stands.choosing ==> !super::fits::seen_null(q.text, q.cols, parts[i]),
    ensures
        covered(q, among.choosing, parts[i]),
        steady_under(q, among, parts[i]),
        !super::fits::written_only(parts[i]),
        said_of(q, parts[i], among) == part_truth(q, of, i, and, stands.choosing),
{
    lemma_part_stands(q, of, parts, and, i, stands, among);
    lemma_proved_part(of, parts, i);
    lemma_part_equal(q, of, parts, and, i, stands, among);
}

/// What a part is asked about, where it is lowered.
#[verifier::spinoff_prover]
proof fn lemma_part_stands(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    i: int,
    stands: Stands,
    among: Stands,
)
    requires
        joins(of, parts, and),
        0 <= i < parts.len(),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        among == (Stands {
            choosing: stands.choosing,
            several: !and && super::fits::seen_shares(q.text, parts[i], parts),
            under_not: false,
        }),
        !and && stands.choosing ==> !super::fits::seen_null(q.text, q.cols, parts[i]),
    ensures
        covered(q, among.choosing, parts[i]),
        steady_under(q, among, parts[i]),
        !super::fits::written_only(parts[i]),
        !and ==> {
            &&& among.several == meaning::one_of_several(parts, i)
            &&& !meaning::lone_in(parts[i])
            &&& stands.choosing ==> !meaning::null_for_all(q, parts[i])
        },
{
    hide(covered);
    hide(super::fits::steady);
    hide(meaning::value);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    let part = parts[i];
    lemma_covered_part(q, stands.choosing, of, parts, and, i);
    lemma_covered_whole(q, stands.choosing, of);
    let plain = Stands { choosing: stands.choosing, several: false, under_not: false };
    assert(steady_under(q, stands, part)) by {
        reveal_with_fuel(super::fits::steady_under, 2);
    }
    lemma_steady_under(q, stands, plain, part);
    if !and {
        assert(super::fits::seen_shares(q.text, parts[i], parts) == meaning::one_of_several(
            parts,
            i,
        ));
        assert(!meaning::lone_in(parts[i]));
        if stands.choosing {
            assert(super::fits::parts_of(of) == parts);
            assert(!meaning::null_for_all(q, part));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_part_equal(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    i: int,
    stands: Stands,
    among: Stands,
)
    requires
        joins(of, parts, and),
        0 <= i < parts.len(),
        proved(parts[i]),
        !stands.under_not,
        among.choosing == stands.choosing,
        !among.under_not,
        and ==> !among.several,
        !and ==> {
            &&& among.several == meaning::one_of_several(parts, i)
            &&& !meaning::lone_in(parts[i])
            &&& stands.choosing ==> !meaning::null_for_all(q, parts[i])
        },
    ensures
        said_of(q, parts[i], among) == part_truth(q, of, i, and, stands.choosing),
{
    lemma_proved_kind(parts[i]);
    if !and {
        lemma_plain_part(q, parts, i);
        if !among.several {
            assert(meaning::any_part(q, of, i) == meaning::holds(q, parts[i]));
        } else {
            assert(meaning::any_part(q, of, i) == meaning::computed_equals(q, parts[i]));
        }
    }
    lemma_said_plain(q, parts[i], among);
    assert(super::fits::parts_of(of) == parts);
}

/// What a condition says that stands under no `NOT`.
#[verifier::spinoff_prover]
proof fn lemma_said_plain(q: Asked, of: Expr, stands: Stands)
    requires
        !stands.under_not,
    ensures
        said_of(q, of, stands) == if stands.several && (of.says is Compare || of.says is In
            || of.says is Like) && meaning::cased_test(of) is Some {
            meaning::computed_equals(q, of)
        } else if stands.choosing {
            meaning::filtered(q, of)
        } else {
            meaning::holds(q, of)
        },
{
}

/// What is covered of an expression holds of the expression itself.
proof fn lemma_covered_whole(q: Asked, choosing: bool, of: Expr)
    requires
        covered(q, choosing, of),
    ensures
        super::fits::agrees_read(of),
        super::fits::agrees_any(of),
        super::fits::agrees_joined(q, of),
        super::fits::agrees_left(q, choosing, of),
        choosing ==> super::fits::agrees_choosing(q, of),
        super::fits::agrees_listed(q, choosing, of),
{
}

/// No side of an `AND` or `OR` that reads no row holds a list.
pub(super) proof fn lemma_constant_sides(q: Asked, choosing: bool, of: Expr)
    requires
        covered(q, choosing, of),
        meaning::row_free(of),
        of.says is All || of.says is Any,
    ensures
        !meaning::lists_side(q, of),
{
    hide(covered);
    lemma_covered_whole(q, choosing, of);
    reveal(super::fits::agrees_listed);
}

/// The read of a part, or what it is where the part is gone.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_part_read(
    l: Lower<'_>,
    asked: Predicate,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    i: int,
    stands: Stands,
    among: Stands,
)
    requires
        joins(of, parts, and),
        0 <= i < parts.len(),
        proved(of),
        !stands.under_not,
        among == (Stands {
            choosing: stands.choosing,
            several: !and && super::fits::seen_shares(l.text@, parts[i], parts),
            under_not: false,
        }),
        truth_of(l, asked, parts[i], among),
        !and && stands.choosing ==> !super::fits::seen_null(l.text@, cols_of(l.env), parts[i]),
    ensures
        part_read(l, asked, of, i, and, stands),
{
    hide(said_of);
    hide(part_truth);
    hide(stays_truth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) implies #[trigger] stays_truth(
        w,
        asked,
        at,
        part_truth(q, of, i, and, stands.choosing),
    ) by {
        if fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of) {
            assert(q.cols == cols_of(l.env) && q.text == l.text@) by {
                reveal(super::fits::fits);
            }
            lemma_part_said(q, of, parts, and, i, stands, among);
            assert(super::fits::finds_in(w, parts[i]));
            assert(stays_truth(w, asked, at, said_of(q, parts[i], among)));
        }
    }
}

/// A part of an `OR` that is null before a row is read is gone: `false` beside
/// it gives `false`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_part_gone(
    l: Lower<'_>,
    kept: Predicate,
    none: Predicate,
    asked: Predicate,
    no: Predicate,
    list: Seq<Predicate>,
    of: Expr,
    parts: Seq<Expr>,
    i: int,
    stands: Stands,
    among: Stands,
)
    requires
        joins(of, parts, false),
        0 <= i < parts.len(),
        stands.choosing,
        !stands.under_not,
        among.choosing,
        !among.under_not,
        among.several == super::fits::seen_shares(l.text@, parts[i], parts),
        truth_of(l, asked, parts[i], among),
        super::fits::seen_null(l.text@, cols_of(l.env), parts[i]),
        list == seq![asked, no],
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> p == means::Predicate::Lit(Truth::False),
        forall|p: means::Predicate| #[trigger]
            says(none.formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(list, ps)),
        dressed(kept.formal(), none.formal()),
    ensures
        part_read(l, kept, of, i, false, stands),
{
    hide(said_of);
    hide(part_truth);
    hide(stays_truth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    hide(super::fits::seen_null);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) implies #[trigger] stays_truth(
        w,
        kept,
        at,
        part_truth(q, of, i, false, stands.choosing),
    ) by {
        if fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of) {
            assert(q.cols == cols_of(l.env) && q.text == l.text@) by {
                reveal(super::fits::fits);
            }
            lemma_gone_said(q, of, parts, i, stands, among);
            let said = said_of(q, parts[i], among);
            assert(super::fits::finds_in(w, parts[i]));
            assert(stays_truth(w, asked, at, said));
            lemma_stays_literal(w, no, at, Truth::False);
            let ts = seq![said, Truth::False];
            assert forall|j: int| 0 <= j < list.len() implies stays_truth(
                w,
                #[trigger] list[j],
                at,
                ts[j],
            ) by {}
            lemma_stays_all(w, none, list, at, ts);
            assert(all(ts) == Truth::False) by {
                assert(ts[1] is False);
            }
            lemma_stays_dressed(w, kept, none, at, Truth::False);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_gone_said(
    q: Asked,
    of: Expr,
    parts: Seq<Expr>,
    i: int,
    stands: Stands,
    among: Stands,
)
    requires
        joins(of, parts, false),
        0 <= i < parts.len(),
        stands.choosing,
        among.choosing,
        !among.under_not,
        among.several == super::fits::seen_shares(q.text, parts[i], parts),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        super::fits::seen_null(q.text, q.cols, parts[i]),
    ensures
        covered(q, among.choosing, parts[i]),
        steady_under(q, among, parts[i]),
        !super::fits::written_only(parts[i]),
        part_truth(q, of, i, false, true) == Truth::False,
{
    hide(meaning::value);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    let part = parts[i];
    lemma_covered_part(q, stands.choosing, of, parts, false, i);
    lemma_covered_whole(q, stands.choosing, of);
    assert(super::fits::parts_of(of) == parts);
    assert(meaning::null_for_all(q, part));
    let plain = Stands { choosing: stands.choosing, several: false, under_not: false };
    assert(steady_under(q, stands, part)) by {
        reveal_with_fuel(super::fits::steady_under, 2);
    }
    lemma_steady_under(q, stands, plain, part);
    assert(super::fits::seen_shares(q.text, parts[i], parts) == meaning::one_of_several(parts, i));
}

// What `AND` and `OR` say -----------------------------------------------------------
/// What the parts are to their `AND` or `OR`.
pub(super) open spec fn part_truths(q: Asked, of: Expr, and: bool, choosing: bool) -> Seq<Truth> {
    Seq::new(super::fits::parts_of(of).len(), |i: int| part_truth(q, of, i, and, choosing))
}

/// What the lowering makes of its parts.
pub(super) open spec fn joined_truth(q: Asked, of: Expr, and: bool, choosing: bool) -> Truth {
    let parts = super::fits::parts_of(of);
    let null = choosing && exists|i: int|
        0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]);
    if and {
        if super::fits::seen_contradiction(q.text, q.cols, parts) || (null && exists|i: int|
            0 <= i < parts.len() && super::fits::seen_settled(
                q.text,
                q.cols,
                #[trigger] parts[i],
                false,
            )) {
            Truth::False
        } else if null {
            Truth::Unknown
        } else {
            core_truth(q, of, and, choosing)
        }
    } else {
        if null && (forall|i: int|
            0 <= i < parts.len() ==> super::fits::seen_null(q.text, q.cols, #[trigger] parts[i])
                || super::fits::seen_settled(q.text, q.cols, parts[i], false)) {
            Truth::Unknown
        } else {
            core_truth(q, of, and, choosing)
        }
    }
}

/// What is worked out before a row is read is what the `WHERE` gives.
#[verifier::spinoff_prover]
proof fn lemma_decided_where(q: Asked, of: Expr, to: bool)
    requires
        meaning::decided(q, of, to),
        !meaning::null_for_all(q, of),
        covered(q, true, of),
        proved(of),
    ensures
        meaning::filtered(q, of) == meaning::said(to),
    decreases of, 3nat,
{
    hide(meaning::value);
    hide(meaning::null_for_all);
    if meaning::row_free(of) {
        lemma_constant(q, true, of);
        return;
    }
    match of.says {
        Says::All(list) => {
            if to {
                lemma_decided_all(q, of, list@);
            }
        },
        Says::Any(list) => {
            if !to {
                lemma_decided_any(q, of, list@);
            }
        },
        Says::Not(x) => {
            lemma_decided_not(q, of, *x, to);
        },
        _ => {},
    }
}

/// An `AND` that is worked out to `true`.
#[verifier::spinoff_prover]
proof fn lemma_decided_all(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::All(list) && list@ == parts,
        meaning::decided(q, of, true),
        !meaning::row_free(of),
        !meaning::null_for_all(q, of),
        covered(q, true, of),
        proved(of),
    ensures
        meaning::filtered(q, of) == Truth::True,
    decreases of, 2nat,
{
    hide(meaning::value);
    hide(covered);
    assert(super::fits::parts_of(of) == parts);
    assert forall|i: int| 0 <= i < parts.len() implies meaning::filtered(q, #[trigger] parts[i])
        == Truth::True && !meaning::decided(q, parts[i], false) by {
        lemma_proved_part(of, parts, i);
        lemma_decided_part(q, of, parts, true, i, true);
        lemma_decided_where(q, parts[i], true);
        if meaning::decided(q, parts[i], false) {
            lemma_decided_where(q, parts[i], false);
        }
    }
    lemma_true_no_facts(q, true, of);
    assert(meaning::lists_side(q, of) ==> super::fits::agrees_listed(q, true, of)) by {
        lemma_covered_whole(q, true, of);
    }
    reveal(super::fits::agrees_listed);
    lemma_all_filtered_true(q, of, parts);
}

/// What the parts of an `AND` or `OR` that is worked out to `to` are worked
/// out to.
#[verifier::spinoff_prover]
proof fn lemma_decided_part(q: Asked, of: Expr, parts: Seq<Expr>, and: bool, i: int, to: bool)
    requires
        joins(of, parts, and),
        and == to,
        0 <= i < parts.len(),
        meaning::decided(q, of, to),
        !meaning::row_free(of),
        covered(q, true, of),
    ensures
        meaning::decided(q, parts[i], to),
        !meaning::null_for_all(q, parts[i]),
        covered(q, true, parts[i]),
{
    hide(meaning::value);
    hide(meaning::null_for_all);
    lemma_covered_whole(q, true, of);
    lemma_covered_part(q, true, of, parts, and, i);
    assert(super::fits::parts_of(of) == parts);
    assert(meaning::decided(q, parts[i], to));
    assert(super::fits::agrees_choosing(q, of));
}

/// An `AND` of parts that are each `true`.
#[verifier::spinoff_prover]
proof fn lemma_all_filtered_true(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        proved(of),
        of.says matches Says::All(list) && list@ == parts,
        forall|i: int|
            0 <= i < parts.len() ==> meaning::filtered(q, #[trigger] parts[i]) == Truth::True
                && !meaning::decided(q, parts[i], false),
        meaning::facts(q, of) == Seq::<meaning::Fact>::empty(),
        !meaning::row_free(of),
        !meaning::null_for_all(q, of),
        meaning::lists_side(q, of) ==> forall|i: int|
            (#[trigger] meaning::value_at(q, of, i)) is List ==> meaning::as_truth(
                meaning::value_at(q, of, i),
            ) is Unknown,
    ensures
        meaning::filtered(q, of) == Truth::True,
{
    hide(meaning::value);
    hide(meaning::null_for_all);
    assert(!meaning::contradicted(q, meaning::facts(q, of))) by {
        reveal(meaning::contradicted);
    }
    assert forall|i: int| 0 <= i < parts.len() implies !#[trigger] meaning::decided(
        q,
        parts[i],
        false,
    ) by {
        assert(meaning::filtered(q, parts[i]) == Truth::True);
    }
    assert(!meaning::decided(q, of, false));
    if meaning::lists_side(q, of) {
        let i = lemma_lists_side(q, of, parts);
        assert(meaning::as_truth(meaning::value_at(q, of, i)) is Unknown);
        lemma_says_no_list(q, parts[i]);
        assert(meaning::filtered(q, parts[i]) == Truth::True);
    }
    let ts = meaning::filtered_all(q, of, parts.len());
    meaning::lemma_filtered_all(q, of, parts.len());
    assert forall|i: int| 0 <= i < ts.len() implies #[trigger] ts[i] == Truth::True by {
        lemma_filtered_conjunct(q, of, parts, i);
    }
    lemma_all_true(ts);
}

/// An `OR` that is worked out to `false`.
#[verifier::spinoff_prover]
proof fn lemma_decided_any(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        meaning::decided(q, of, false),
        !meaning::row_free(of),
        !meaning::null_for_all(q, of),
        covered(q, true, of),
        proved(of),
    ensures
        meaning::filtered(q, of) == Truth::False,
    decreases of, 2nat,
{
    hide(meaning::value);
    hide(covered);
    assert(super::fits::parts_of(of) == parts);
    assert forall|i: int| 0 <= i < parts.len() implies meaning::filtered(q, #[trigger] parts[i])
        == Truth::False && !meaning::decided(q, parts[i], true) && !meaning::null_for_all(
        q,
        parts[i],
    ) && meaning::decided(q, parts[i], false) && proved(parts[i]) by {
        lemma_proved_part(of, parts, i);
        lemma_decided_part(q, of, parts, false, i, false);
        lemma_decided_where(q, parts[i], false);
        if meaning::decided(q, parts[i], true) {
            lemma_decided_where(q, parts[i], true);
        }
    }
    assert(meaning::lists_side(q, of) ==> super::fits::agrees_listed(q, true, of)) by {
        lemma_covered_whole(q, true, of);
    }
    reveal(super::fits::agrees_listed);
    lemma_any_filtered_false(q, of, parts);
}

/// An `OR` of parts that are each `false`.
#[verifier::spinoff_prover]
proof fn lemma_any_filtered_false(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        forall|i: int|
            0 <= i < parts.len() ==> meaning::filtered(q, #[trigger] parts[i]) == Truth::False
                && !meaning::decided(q, parts[i], true) && !meaning::null_for_all(q, parts[i])
                && meaning::decided(q, parts[i], false) && proved(parts[i]),
        !meaning::row_free(of),
        !meaning::null_for_all(q, of),
        meaning::lists_side(q, of) ==> forall|i: int|
            (#[trigger] meaning::value_at(q, of, i)) is List ==> meaning::as_truth(
                meaning::value_at(q, of, i),
            ) is Unknown,
    ensures
        meaning::filtered(q, of) == Truth::False,
{
    hide(meaning::value);
    assert(!meaning::decided(q, of, true));
    if meaning::lists_side(q, of) {
        let i = lemma_lists_side(q, of, parts);
        assert(meaning::as_truth(meaning::value_at(q, of, i)) is Unknown);
        lemma_says_no_list(q, parts[i]);
        assert(meaning::filtered(q, parts[i]) == Truth::False);
    }
    let ts = meaning::filtered_any(q, of, parts.len());
    meaning::lemma_filtered_any(q, of, parts.len());
    assert forall|i: int| 0 <= i < ts.len() implies #[trigger] ts[i] == Truth::False by {
        assert(ts[i] == meaning::filtered_any_part(q, of, i));
        assert(meaning::decided(q, parts[i], false));
        lemma_any_part_settled(q, of, parts, i, false);
    }
    lemma_any_false(ts);
}

/// What is worked out before a row is read and is no `AND` or `OR` reads none.
proof fn lemma_decided_reads_none(q: Asked, of: Expr, to: bool)
    requires
        meaning::decided(q, of, to),
        !meaning::is_logic(of),
    ensures
        meaning::row_free(of),
    decreases of,
{
    if !meaning::row_free(of) {
        if let Says::Not(x) = of.says {
            lemma_decided_reads_none(q, *x, !to);
        }
    }
}

/// `NOT` of what is worked out.
#[verifier::spinoff_prover]
proof fn lemma_decided_not(q: Asked, of: Expr, x: Expr, to: bool)
    requires
        of.says matches Says::Not(y) && *y == x,
        meaning::decided(q, of, to),
        !meaning::row_free(of),
        !meaning::null_for_all(q, of),
        covered(q, true, of),
        proved(of),
    ensures
        meaning::filtered(q, of) == meaning::said(to),
    decreases of, 2nat,
{
    hide(meaning::value);
    hide(meaning::negation_truth);
    hide(meaning::holds);
    lemma_covered_not(q, true, of, x);
    lemma_proved_not(of, x);
    assert(meaning::decided(q, x, !to));
    assert(!meaning::null_for_all(q, x));
    lemma_decided_where(q, x, !to);
    lemma_not_holds(q, of, x);
    if meaning::is_logic(x) {
        lemma_logic_no_test(q, true, of, x);
    } else {
        lemma_decided_reads_none(q, x, !to);
        assert(meaning::row_free(of));
    }
}

/// What a part of an `OR` that is worked out to `to` is to it in a `WHERE`.
#[verifier::spinoff_prover]
proof fn lemma_any_part_settled(q: Asked, of: Expr, parts: Seq<Expr>, i: int, to: bool)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        0 <= i < parts.len(),
        meaning::decided(q, parts[i], to),
        !meaning::null_for_all(q, parts[i]),
        meaning::filtered(q, parts[i]) == meaning::said(to),
        proved(parts[i]),
    ensures
        meaning::filtered_any_part(q, of, i) == meaning::said(to),
{
    hide(meaning::decided);
    hide(meaning::null_for_all);
    lemma_plain_part(q, parts, i);
    if meaning::cased_test(parts[i]) is Some {
        lemma_cased_is_read(q, parts[i]);
    }
}

proof fn lemma_all_true(ts: Seq<Truth>)
    requires
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] == Truth::True,
    ensures
        all(ts) == Truth::True,
{
}

proof fn lemma_any_false(ts: Seq<Truth>)
    requires
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] == Truth::False,
    ensures
        any(ts) == Truth::False,
{
}

proof fn lemma_all_has_false(ts: Seq<Truth>, i: int)
    requires
        0 <= i < ts.len(),
        ts[i] == Truth::False,
    ensures
        all(ts) == Truth::False,
{
}

proof fn lemma_any_has_true(ts: Seq<Truth>, i: int)
    requires
        0 <= i < ts.len(),
        ts[i] == Truth::True,
    ensures
        any(ts) == Truth::True,
{
}

/// What [`meaning::filtered`] is of an `AND` or `OR` with a side that holds a list.
#[verifier::spinoff_prover]
proof fn lemma_filtered_listed(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
        meaning::lists_side(q, of),
    ensures
        meaning::filtered(q, of) == if meaning::decided(q, of, !and) {
            meaning::said(!and)
        } else if meaning::null_for_all(q, of) {
            Truth::Unknown
        } else {
            meaning::folded(
                and,
                if and {
                    meaning::filtered_all(q, of, parts.len())
                } else {
                    meaning::filtered_any(q, of, parts.len())
                },
                meaning::held_lists(meaning::values_to(q, of, parts.len())),
                meaning::dropped_sides(q, of, parts.len()),
                parts.len(),
            )
        },
{
    hide(meaning::value);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(meaning::folded);
    hide(meaning::values_to);
    hide(meaning::dropped_sides);
}

/// What [`meaning::listed_truth`] is.
#[verifier::spinoff_prover]
proof fn lemma_listed_is(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
    ensures
        meaning::listed_truth(q, of) == if (and && meaning::contradicted(q, meaning::facts(q, of)))
            || exists|i: int|
            0 <= i < parts.len() && meaning::simplified(q, #[trigger] parts[i], !and) {
            meaning::said(!and)
        } else {
            meaning::folded(
                and,
                if and {
                    meaning::values_to(q, of, parts.len()).map_values(
                        |v: Value| meaning::as_truth(v),
                    )
                } else {
                    meaning::any_parts(q, of, parts.len())
                },
                meaning::held_lists(meaning::values_to(q, of, parts.len())),
                meaning::constant_sides(q, of, parts.len()),
                parts.len(),
            )
        },
{
    hide(meaning::folded);
    reveal(meaning::listed_truth);
}

/// What a `WHERE` has of the sides is what the lowering has.
#[verifier::spinoff_prover]
proof fn lemma_listed_seqs(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
        proved(of),
    ensures
        part_truths(q, of, and, true) == if and {
            meaning::filtered_all(q, of, parts.len())
        } else {
            meaning::filtered_any(q, of, parts.len())
        },
{
    hide(meaning::value);
    hide(meaning::lone_in);
    hide(meaning::filtered);
    hide(meaning::filtered_any_part);
    hide(meaning::filtered_all_part);
    hide(meaning::filtered_all);
    hide(meaning::filtered_any);
    assert(super::fits::parts_of(of) == parts);
    let n = parts.len();
    let ts = part_truths(q, of, and, true);
    if and {
        let kept = meaning::filtered_all(q, of, n);
        meaning::lemma_filtered_all(q, of, n);
        assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == ts[i] by {
            lemma_filtered_conjunct(q, of, parts, i);
        }
        assert(kept =~= ts);
    } else {
        let kept = meaning::filtered_any(q, of, n);
        meaning::lemma_filtered_any(q, of, n);
        assert(kept =~= ts);
    }
}

/// Whether a part is null for all, as the lowering sees it.
spec fn seen_nulls(q: Asked, of: Expr) -> bool {
    let parts = super::fits::parts_of(of);
    exists|i: int|
        0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i])
}

/// Whether each part of an `OR` is null for all or false, as the lowering sees it.
spec fn seen_none(q: Asked, of: Expr) -> bool {
    let parts = super::fits::parts_of(of);
    forall|i: int|
        0 <= i < parts.len() ==> super::fits::seen_null(q.text, q.cols, #[trigger] parts[i])
            || super::fits::seen_settled(q.text, q.cols, parts[i], false)
}

/// What a `WHERE` works out of such an `AND` or `OR` before a row is read, as the lowering sees
/// it.
#[verifier::spinoff_prover]
proof fn lemma_listed_seen(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
        covered(q, true, of),
        meaning::lists_side(q, of),
    ensures
        meaning::decided(q, of, !and) == ((and && super::fits::seen_contradiction(
            q.text,
            q.cols,
            parts,
        )) || seen_side(q, of, !and)),
        meaning::null_for_all(q, of) == (seen_nulls(q, of) && if and {
            !meaning::decided(q, of, false)
        } else {
            seen_none(q, of)
        }),
        !and && seen_none(q, of) ==> !seen_side(q, of, true),
        seen_gone(q, of, and, true) == meaning::dropped_sides(q, of, parts.len()),
{
    hide(meaning::value);
    hide(covered);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(super::fits::seen_settled);
    hide(super::fits::seen_null);
    hide(meaning::value_at);
    hide(meaning::facts);
    hide(meaning::filtered);
    hide(meaning::any_part);
    hide(meaning::filtered_any_part);
    hide(meaning::simplified);
    lemma_covered_whole(q, true, of);
    lemma_listed_where_at(q, of, parts, and);
    reveal(super::fits::agrees_listed);
    assert(super::fits::parts_of(of) == parts);
    lemma_listed_part(q, of, parts);
    assert(seen_gone(q, of, and, true) =~= meaning::dropped_sides(q, of, parts.len()));
    if !and && seen_none(q, of) && seen_side(q, of, true) {
        let i = choose|i: int|
            0 <= i < parts.len() && super::fits::seen_settled(
                q.text,
                q.cols,
                #[trigger] parts[i],
                true,
            );
        assert(meaning::decided(q, parts[i], true));
        assert(!meaning::null_for_all(q, parts[i]));
        assert(super::fits::seen_settled(q.text, q.cols, parts[i], false));
        assert(meaning::any_part(q, of, i) == meaning::said(true));
        assert(meaning::any_part(q, of, i) == meaning::said(false));
    }
}

/// [`lemma_listed_where`] of one that reads a row.
proof fn lemma_listed_where_at(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
        covered(q, true, of),
        meaning::lists_side(q, of),
    ensures
        meaning::decided(q, of, !and) == ((and && meaning::contradicted(q, meaning::facts(q, of)))
            || exists|i: int|
            0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], !and)),
        meaning::null_for_all(q, of) == ((exists|i: int|
            0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i])) && if and {
            !meaning::decided(q, of, false)
        } else {
            forall|i: int|
                0 <= i < parts.len() ==> meaning::null_for_all(q, #[trigger] parts[i])
                    || meaning::decided(q, parts[i], false)
        }),
{
    hide(covered);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(meaning::row_free);
    if meaning::row_free(of) {
        lemma_constant_sides(q, true, of);
    }
    lemma_listed_where(q, of, parts, and);
}

/// The same in a `WHERE`.
#[verifier::spinoff_prover]
proof fn lemma_listed_filtered(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
        covered(q, true, of),
        proved(of),
        meaning::lists_side(q, of),
    ensures
        meaning::filtered(q, of) == joined_truth(q, of, and, true),
{
    hide(meaning::value);
    hide(covered);
    hide(meaning::folded);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(super::fits::seen_settled);
    hide(super::fits::seen_null);
    hide(meaning::filtered);
    hide(meaning::values_to);
    hide(part_truths);
    hide(seen_gone);
    hide(meaning::dropped_sides);
    assert(super::fits::parts_of(of) == parts);
    lemma_filtered_listed(q, of, parts, and);
    lemma_listed_seqs(q, of, parts, and);
    lemma_listed_seen(q, of, parts, and);
    if seen_side(q, of, !and) {
        lemma_settled_side(q, of, parts, and, true);
    }
}

/// The same as a value.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_listed_holds(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
        covered(q, false, of),
        proved(of),
        meaning::lists_side(q, of),
    ensures
        meaning::holds(q, of) == joined_truth(q, of, and, false),
{
    hide(meaning::value);
    hide(covered);
    hide(meaning::folded);
    hide(meaning::lone_in);
    hide(meaning::value_at);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(meaning::simplified);
    hide(super::fits::seen_settled);
    hide(meaning::facts);
    hide(meaning::values_to);
    hide(meaning::any_parts);
    hide(meaning::constant_sides);
    hide(meaning::filtered);
    hide(super::fits::seen_null);
    lemma_listed_is(q, of, parts, and);
    lemma_covered_whole(q, false, of);
    reveal(super::fits::agrees_listed);
    assert(super::fits::parts_of(of) == parts);
    lemma_listed_part(q, of, parts);
    let n = parts.len();
    let ts = part_truths(q, of, and, false);
    if seen_side(q, of, !and) {
        lemma_settled_side(q, of, parts, and, false);
    }
    let gone = seen_gone(q, of, and, false);
    meaning::lemma_constant_sides(q, of, n);
    assert(gone =~= meaning::constant_sides(q, of, n));
    meaning::lemma_truth_of_value(meaning::listed_truth(q, of));
    lemma_listed_value(q, of);
    if and {
        let each = meaning::values_to(q, of, n);
        meaning::lemma_values_to(q, of, n);
        let said = each.map_values(|v: Value| meaning::as_truth(v));
        assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == ts[i] by {
            lemma_each_holds(q, of, parts, i);
            assert(said[i] == meaning::as_truth(each[i]));
        }
        assert(said =~= ts);
    } else {
        let said = meaning::any_parts(q, of, n);
        meaning::lemma_any_parts(q, of, n);
        assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == ts[i] by {
            assert(said[i] == meaning::any_part(q, of, i));
        }
        assert(said =~= ts);
    }
}

/// An `AND` or `OR` with a side that holds a list says what the lowering makes of its parts.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_joined_listed(q: Asked, of: Expr, parts: Seq<Expr>, and: bool, choosing: bool)
    requires
        joins(of, parts, and),
        covered(q, choosing, of),
        proved(of),
        meaning::lists_side(q, of),
    ensures
        (if choosing {
            meaning::filtered(q, of)
        } else {
            meaning::holds(q, of)
        }) == joined_truth(q, of, and, choosing),
{
    if choosing {
        lemma_listed_filtered(q, of, parts, and);
    } else {
        lemma_listed_holds(q, of, parts, and);
    }
}

/// A side that is the constant that decides makes the whole what it is.
#[verifier::spinoff_prover]
proof fn lemma_settled_side(q: Asked, of: Expr, parts: Seq<Expr>, and: bool, choosing: bool)
    requires
        joins(of, parts, and),
        covered(q, choosing, of),
        meaning::lists_side(q, of),
        seen_side(q, of, !and),
    ensures
        and ==> all(part_truths(q, of, and, choosing)) == Truth::False,
        !and ==> any(part_truths(q, of, and, choosing)) == Truth::True,
{
    hide(meaning::value);
    hide(meaning::value_at);
    hide(covered);
    hide(meaning::decided);
    hide(meaning::null_for_all);
    hide(meaning::simplified);
    hide(meaning::filtered);
    hide(meaning::filtered_any_part);
    hide(meaning::any_part);
    hide(super::fits::seen_settled);
    hide(super::fits::seen_null);
    lemma_covered_whole(q, choosing, of);
    reveal(super::fits::agrees_listed);
    assert(super::fits::parts_of(of) == parts);
    lemma_listed_part(q, of, parts);
    let ts = part_truths(q, of, and, choosing);
    let i = choose|i: int|
        0 <= i < parts.len() && super::fits::seen_settled(
            q.text,
            q.cols,
            #[trigger] parts[i],
            !and,
        );
    if choosing && !and {
        assert(meaning::decided(q, parts[i], true));
    }
    assert(ts[i] == meaning::said(!and));
    if and {
        lemma_all_has_false(ts, i);
    } else {
        lemma_any_has_true(ts, i);
    }
}

/// The value of an `AND` or `OR` with a side that holds a list.
#[verifier::spinoff_prover]
proof fn lemma_listed_value(q: Asked, of: Expr)
    requires
        of.says is All || of.says is Any,
        meaning::lists_side(q, of),
    ensures
        meaning::value(q, of) == meaning::as_value(meaning::listed_truth(q, of)),
{
}

/// Which `AND` or `OR` with a side that holds a list is worked out or null before a row is
/// read, in a `WHERE`.
#[verifier::spinoff_prover]
proof fn lemma_listed_where(q: Asked, of: Expr, parts: Seq<Expr>, and: bool)
    requires
        joins(of, parts, and),
        !meaning::row_free(of),
    ensures
        meaning::decided(q, of, !and) == ((and && meaning::contradicted(q, meaning::facts(q, of)))
            || exists|i: int|
            0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], !and)),
        meaning::null_for_all(q, of) == ((exists|i: int|
            0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i])) && if and {
            !meaning::decided(q, of, false)
        } else {
            forall|i: int|
                0 <= i < parts.len() ==> meaning::null_for_all(q, #[trigger] parts[i])
                    || meaning::decided(q, parts[i], false)
        }),
{
    hide(meaning::value);
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
}

/// A side that holds a list is no condition of its own.
proof fn lemma_listed_part(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        super::fits::parts_of(of) == parts,
        meaning::lists_side(q, of),
        of.says is All || of.says is Any,
    ensures
        exists|i: int|
            0 <= i < parts.len() && !super::expr_proof::is_condition(#[trigger] parts[i]),
{
    hide(meaning::value);
    let i = lemma_lists_side(q, of, parts);
    if super::expr_proof::is_condition(parts[i]) {
        lemma_condition_no_list(q, parts[i]);
    }
}

/// An `AND` says what the lowering makes of its parts.
#[verifier::spinoff_prover]
proof fn lemma_and_said(q: Asked, of: Expr, parts: Seq<Expr>, choosing: bool)
    requires
        of.says matches Says::All(list) && list@ == parts,
        covered(q, choosing, of),
        proved(of),
    ensures
        (if choosing {
            meaning::filtered(q, of)
        } else {
            meaning::holds(q, of)
        }) == joined_truth(q, of, true, choosing),
{
    hide(meaning::value);
    lemma_covered_whole(q, choosing, of);
    assert(super::fits::parts_of(of) == parts);
    if meaning::lists_side(q, of) {
        lemma_joined_listed(q, of, parts, true, choosing);
        return;
    }
    let n = parts.len();
    let ts = part_truths(q, of, true, choosing);
    let contra = super::fits::seen_contradiction(q.text, q.cols, parts);
    assert(contra == meaning::contradicted(q, meaning::facts(q, of)));
    if !choosing {
        let each = meaning::values_to(q, of, n);
        meaning::lemma_values_to(q, of, n);
        lemma_value_all(q, of, parts);
        let said = each.map_values(|v: Value| meaning::as_truth(v));
        assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == ts[i] by {
            lemma_each_holds(q, of, parts, i);
            assert(said[i] == meaning::as_truth(each[i]));
        }
        assert(said =~= ts);
        meaning::lemma_truth_of_value(meaning::all_truth(q, meaning::facts(q, of), each));
        assert(meaning::holds(q, of) == meaning::all_truth(q, meaning::facts(q, of), each));
    } else {
        lemma_and_where(q, of, parts);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_and_where(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::All(list) && list@ == parts,
        covered(q, true, of),
        proved(of),
        !meaning::lists_side(q, of),
    ensures
        meaning::filtered(q, of) == joined_truth(q, of, true, true),
{
    hide(meaning::value);
    hide(meaning::holds);
    lemma_covered_whole(q, true, of);
    assert(super::fits::parts_of(of) == parts);
    let n = parts.len();
    let ts = part_truths(q, of, true, true);
    let contra = super::fits::seen_contradiction(q.text, q.cols, parts);
    assert(contra == meaning::contradicted(q, meaning::facts(q, of)));
    if meaning::row_free(of) {
        lemma_and_constant(q, of, parts);
        return;
    }
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    let nulls = exists|i: int|
        0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i]);
    let seen = exists|i: int|
        0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]);
    assert(nulls == seen) by {
        if nulls {
            let i = choose|i: int|
                0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i]);
            assert(super::fits::seen_null(q.text, q.cols, parts[i]));
        }
        if seen {
            let i = choose|i: int|
                0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]);
            assert(meaning::null_for_all(q, parts[i]));
        }
    }
    let settled = exists|i: int|
        0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], false);
    let found = exists|i: int|
        0 <= i < parts.len() && super::fits::seen_settled(
            q.text,
            q.cols,
            #[trigger] parts[i],
            false,
        );
    assert(nulls ==> settled == found) by {
        if nulls && settled {
            let i = choose|i: int|
                0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], false);
            assert(super::fits::seen_settled(q.text, q.cols, parts[i], false));
        }
        if nulls && found {
            let i = choose|i: int|
                0 <= i < parts.len() && super::fits::seen_settled(
                    q.text,
                    q.cols,
                    #[trigger] parts[i],
                    false,
                );
            assert(meaning::decided(q, parts[i], false));
        }
    }
    assert(meaning::decided(q, of, false) == (contra || settled));
    assert(meaning::null_for_all(q, of) == (!meaning::decided(q, of, false) && nulls));
    let kept = meaning::filtered_all(q, of, n);
    meaning::lemma_filtered_all(q, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == ts[i] by {
        lemma_filtered_conjunct(q, of, parts, i);
    }
    assert(kept =~= ts);
    if !contra && !seen && settled {
        let i = choose|i: int|
            0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], false);
        assert(!meaning::null_for_all(q, parts[i]));
        lemma_covered_part(q, true, of, parts, true, i);
        lemma_proved_part(of, parts, i);
        lemma_decided_where(q, parts[i], false);
        assert(ts[i] == meaning::filtered(q, parts[i]));
        lemma_all_has_false(ts, i);
    }
}

/// The same of an `OR`.
#[verifier::spinoff_prover]
proof fn lemma_or_said(q: Asked, of: Expr, parts: Seq<Expr>, choosing: bool)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        covered(q, choosing, of),
        proved(of),
    ensures
        (if choosing {
            meaning::filtered(q, of)
        } else {
            meaning::holds(q, of)
        }) == joined_truth(q, of, false, choosing),
{
    hide(meaning::value);
    lemma_covered_whole(q, choosing, of);
    assert(super::fits::parts_of(of) == parts);
    if meaning::lists_side(q, of) {
        lemma_joined_listed(q, of, parts, false, choosing);
        return;
    }
    let n = parts.len();
    let ts = part_truths(q, of, false, choosing);
    if !choosing {
        let said = meaning::any_parts(q, of, n);
        meaning::lemma_any_parts(q, of, n);
        assert forall|i: int| 0 <= i < n implies #[trigger] said[i] == ts[i] by {
            assert(said[i] == meaning::any_part(q, of, i));
        }
        assert(said =~= ts);
        lemma_value_any(q, of, parts);
        meaning::lemma_truth_of_value(any(said));
        assert(meaning::holds(q, of) == any(said));
    } else {
        lemma_or_where(q, of, parts);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_or_where(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        covered(q, true, of),
        proved(of),
        !meaning::lists_side(q, of),
    ensures
        meaning::filtered(q, of) == joined_truth(q, of, false, true),
{
    hide(meaning::is_casing);
    hide(meaning::value);
    hide(meaning::holds);
    lemma_covered_whole(q, true, of);
    assert(super::fits::parts_of(of) == parts);
    let n = parts.len();
    let ts = part_truths(q, of, false, true);
    if meaning::row_free(of) {
        lemma_or_constant(q, of, parts);
        return;
    }
    assert(meaning::type_of(q.cols, of) == Ty::Bool);
    let nulls = exists|i: int|
        0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i]);
    let seen = exists|i: int|
        0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]);
    assert(nulls == seen) by {
        if nulls {
            let i = choose|i: int|
                0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i]);
            assert(super::fits::seen_null(q.text, q.cols, parts[i]));
        }
        if seen {
            let i = choose|i: int|
                0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]);
            assert(meaning::null_for_all(q, parts[i]));
        }
    }
    let gone = forall|i: int|
        0 <= i < parts.len() ==> meaning::null_for_all(q, #[trigger] parts[i]) || meaning::decided(
            q,
            parts[i],
            false,
        );
    let found = forall|i: int|
        0 <= i < parts.len() ==> super::fits::seen_null(q.text, q.cols, #[trigger] parts[i])
            || super::fits::seen_settled(q.text, q.cols, parts[i], false);
    assert(nulls ==> gone == found) by {
        if nulls && gone {
            assert forall|i: int| 0 <= i < parts.len() implies super::fits::seen_null(
                q.text,
                q.cols,
                #[trigger] parts[i],
            ) || super::fits::seen_settled(q.text, q.cols, parts[i], false) by {
                assert(meaning::null_for_all(q, parts[i]) || meaning::decided(q, parts[i], false));
            }
        }
        if nulls && found {
            assert forall|i: int| 0 <= i < parts.len() implies meaning::null_for_all(
                q,
                #[trigger] parts[i],
            ) || meaning::decided(q, parts[i], false) by {
                assert(super::fits::seen_null(q.text, q.cols, parts[i])
                    || super::fits::seen_settled(q.text, q.cols, parts[i], false));
            }
        }
    }
    assert(meaning::null_for_all(q, of) == (nulls && gone));
    let settled = exists|i: int|
        0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], true);
    assert(meaning::decided(q, of, true) == settled);
    let kept = meaning::filtered_any(q, of, n);
    meaning::lemma_filtered_any(q, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] kept[i] == ts[i] by {
        assert(kept[i] == meaning::filtered_any_part(q, of, i));
    }
    assert(kept =~= ts);
    if settled {
        let i = choose|i: int|
            0 <= i < parts.len() && meaning::decided(q, #[trigger] parts[i], true);
        assert(!meaning::null_for_all(q, parts[i]));
        lemma_covered_part(q, true, of, parts, false, i);
        lemma_proved_part(of, parts, i);
        lemma_decided_where(q, parts[i], true);
        lemma_any_part_settled(q, of, parts, i, true);
        lemma_any_has_true(ts, i);
        if meaning::decided(q, parts[i], false) {
            lemma_decided_where(q, parts[i], false);
        }
        assert(!gone);
    }
}

/// An `AND` that reads no row.
#[verifier::spinoff_prover]
proof fn lemma_and_constant(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::All(list) && list@ == parts,
        covered(q, true, of),
        proved(of),
        meaning::row_free(of),
        !meaning::lists_side(q, of),
    ensures
        meaning::filtered(q, of) == joined_truth(q, of, true, true),
{
    hide(meaning::value);
    hide(meaning::facts);
    hide(covered);
    lemma_covered_whole(q, true, of);
    assert(super::fits::parts_of(of) == parts);
    lemma_constant(q, true, of);
    lemma_constant_parts(q, true, of, parts);
    lemma_holds_all(q, of, parts);
    lemma_no_facts(q, of);
    assert(!super::fits::seen_contradiction(q.text, q.cols, parts));
    let n = parts.len();
    let hs = held_truths(q, parts);
    let ts = part_truths(q, of, true, true);
    assert forall|i: int| 0 <= i < n implies #[trigger] ts[i] == hs[i] by {
        assert(meaning::filtered(q, parts[i]) == meaning::holds(q, parts[i]));
    }
    assert(ts =~= hs);
    if exists|i: int|
        0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]) {
        let i = choose|i: int|
            0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]);
        assert(meaning::null_for_all(q, parts[i]));
        assert(hs[i] == Truth::Unknown);
        if exists|j: int|
            0 <= j < parts.len() && super::fits::seen_settled(
                q.text,
                q.cols,
                #[trigger] parts[j],
                false,
            ) {
            let j = choose|j: int|
                0 <= j < parts.len() && super::fits::seen_settled(
                    q.text,
                    q.cols,
                    #[trigger] parts[j],
                    false,
                );
            assert(meaning::decided(q, parts[j], false));
            assert(hs[j] == Truth::False);
            lemma_all_has_false(hs, j);
        } else {
            assert forall|j: int| 0 <= j < n implies #[trigger] hs[j] != Truth::False by {
                if hs[j] == Truth::False {
                    assert(meaning::decided(q, parts[j], false));
                    assert(super::fits::seen_settled(q.text, q.cols, parts[j], false));
                }
            }
            assert(hs.contains(Truth::Unknown));
            assert(all(hs) == Truth::Unknown);
        }
    }
}

/// What the lowering reads of the part at `i`.
#[verifier::spinoff_prover]
proof fn lemma_part_truths_at(q: Asked, of: Expr, and: bool, choosing: bool, i: int)
    requires
        0 <= i < super::fits::parts_of(of).len(),
    ensures
        part_truths(q, of, and, choosing)[i] == part_truth(q, of, i, and, choosing),
{
}

/// What the part at `i` holds.
#[verifier::spinoff_prover]
proof fn lemma_held_truths_at(q: Asked, parts: Seq<Expr>, i: int)
    requires
        0 <= i < parts.len(),
    ensures
        held_truths(q, parts)[i] == meaning::holds(q, parts[i]),
{
}

/// What a part of an `OR` that is no one of several and no `IN` of a casing is
/// to it in a `WHERE`: what it is there, or `false` where it is null.
#[verifier::spinoff_prover]
proof fn lemma_or_part_filtered(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        0 <= i < parts.len(),
        !meaning::one_of_several(parts, i),
        !meaning::one_of_several_others(q, parts, i),
        !meaning::lone_in(parts[i]),
    ensures
        meaning::filtered_any_part(q, of, i) == if meaning::null_for_all(q, parts[i]) {
            Truth::False
        } else {
            meaning::filtered(q, parts[i])
        },
{
}

/// What the lowering reads of each part of an `OR` that is worked out, in a
/// `WHERE`: what the part holds, or `false` where it is null.
#[verifier::spinoff_prover]
proof fn lemma_or_parts_constant(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        proved(of),
        covered(q, true, of),
        meaning::row_free(of),
    ensures
        forall|i: int|
            0 <= i < parts.len() ==> #[trigger] part_truths(q, of, false, true)[i]
                == if meaning::null_for_all(q, parts[i]) {
                Truth::False
            } else {
                held_truths(q, parts)[i]
            },
{
    hide(covered);
    hide(meaning::value);
    assert(super::fits::parts_of(of) == parts);
    lemma_constant_parts(q, true, of, parts);
    assert forall|i: int| 0 <= i < parts.len() implies #[trigger] part_truths(q, of, false, true)[i]
        == if meaning::null_for_all(q, parts[i]) {
        Truth::False
    } else {
        held_truths(q, parts)[i]
    } by {
        assert(meaning::filtered(q, parts[i]) == meaning::holds(q, parts[i]));
        lemma_proved_part(of, parts, i);
        lemma_plain_part(q, parts, i);
        lemma_or_part_filtered(q, of, parts, i);
        lemma_part_truths_at(q, of, false, true, i);
        lemma_held_truths_at(q, parts, i);
        assert(part_truth(q, of, i, false, true) == meaning::filtered_any_part(q, of, i));
    }
}

/// The same of an `OR`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_or_constant(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        covered(q, true, of),
        proved(of),
        meaning::row_free(of),
        !meaning::lists_side(q, of),
    ensures
        meaning::filtered(q, of) == joined_truth(q, of, false, true),
{
    hide(meaning::value);
    hide(covered);
    lemma_covered_whole(q, true, of);
    assert(super::fits::parts_of(of) == parts);
    lemma_constant(q, true, of);
    lemma_constant_parts(q, true, of, parts);
    lemma_holds_any(q, of, parts);
    let n = parts.len();
    let hs = held_truths(q, parts);
    let ts = part_truths(q, of, false, true);
    lemma_or_parts_constant(q, of, parts);
    if exists|i: int|
        0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]) {
        let u = choose|i: int|
            0 <= i < parts.len() && super::fits::seen_null(q.text, q.cols, #[trigger] parts[i]);
        assert(meaning::null_for_all(q, parts[u]));
        assert(hs[u] == Truth::Unknown);
        if forall|i: int|
            0 <= i < parts.len() ==> super::fits::seen_null(q.text, q.cols, #[trigger] parts[i])
                || super::fits::seen_settled(q.text, q.cols, parts[i], false) {
            assert forall|j: int| 0 <= j < n implies #[trigger] hs[j] != Truth::True by {
                if !meaning::null_for_all(q, parts[j]) {
                    assert(super::fits::seen_settled(q.text, q.cols, parts[j], false));
                    assert(meaning::decided(q, parts[j], false));
                }
            }
            assert(hs.contains(Truth::Unknown));
            assert(any(hs) == Truth::Unknown);
        } else {
            let j = choose|j: int|
                0 <= j < parts.len() && !(super::fits::seen_null(
                    q.text,
                    q.cols,
                    #[trigger] parts[j],
                ) || super::fits::seen_settled(q.text, q.cols, parts[j], false));
            assert(!meaning::null_for_all(q, parts[j]));
            assert(!meaning::decided(q, parts[j], false));
            assert(ts[j] == hs[j]);
            assert(hs[j] != Truth::False);
            if exists|i: int| 0 <= i < n && #[trigger] hs[i] == Truth::True {
                let i = choose|i: int| 0 <= i < n && #[trigger] hs[i] == Truth::True;
                assert(!meaning::null_for_all(q, parts[i]));
                lemma_any_has_true(ts, i);
                lemma_any_has_true(hs, i);
            } else {
                assert(hs[j] == Truth::Unknown);
                assert(ts.contains(Truth::Unknown));
                assert(hs.contains(Truth::Unknown));
                assert(!ts.contains(Truth::True));
                assert(!hs.contains(Truth::True));
            }
        }
    } else {
        assert forall|i: int| 0 <= i < n implies #[trigger] ts[i] == hs[i] by {
            assert(!meaning::null_for_all(q, parts[i]));
        }
        assert(ts =~= hs);
    }
}

/// Whether a predicate is the `all` or the `any` of what the parts are.
pub(super) open spec fn core_read(
    l: Lower<'_>,
    p: Predicate,
    of: Expr,
    and: bool,
    stands: Stands,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, p, at, core_truth(q, of, and, stands.choosing))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) ==> stays_truth(
            w,
            p,
            at,
            core_truth(q, of, and, stands.choosing),
        )
}

/// What the parts say together, where none of them is null for all.
pub(super) open spec fn core_truth(q: Asked, of: Expr, and: bool, choosing: bool) -> Truth {
    let parts = super::fits::parts_of(of);
    let ts = part_truths(q, of, and, choosing);
    if meaning::lists_side(q, of) && !seen_side(q, of, !and) {
        meaning::folded(
            and,
            ts,
            meaning::held_lists(meaning::values_to(q, of, parts.len())),
            seen_gone(q, of, and, choosing),
            parts.len(),
        )
    } else if and {
        all(ts)
    } else {
        any(ts)
    }
}

/// Whether the lowering sees a part to be the constant `to`.
pub(super) open spec fn seen_side(q: Asked, of: Expr, to: bool) -> bool {
    let parts = super::fits::parts_of(of);
    exists|i: int|
        0 <= i < parts.len() && super::fits::seen_settled(q.text, q.cols, #[trigger] parts[i], to)
}

/// Which parts the lowering sees to be dropped.
pub(super) open spec fn seen_gone(q: Asked, of: Expr, and: bool, choosing: bool) -> Seq<bool> {
    let parts = super::fits::parts_of(of);
    Seq::new(
        parts.len(),
        |i: int| super::fits::seen_dropped(q.text, q.cols, choosing, and, parts[i]),
    )
}

/// What is known of the value of a part that stands by itself: its term, or that it holds no
/// list.
pub(super) open spec fn side_known(
    l: Lower<'_>,
    side: Option<Val>,
    of: Expr,
    stands: Stands,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger fits(l, q, w, at), covered(q, stands.choosing, of)]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && !super::fits::written_only(of) ==> match side {
            Some(v) => !super::expr_proof::is_condition(of) && plainly(v.term.formal())
                && stays_worth(w, v.term, at, meaning::value(q, of)),
            None => !(meaning::value(q, of) is List),
        }
}

/// The same of the part at `i` of an `AND` or `OR`, and what it is to that where the lowering
/// does not see it dropped.
pub(super) open spec fn side_read(
    l: Lower<'_>,
    side: Option<Val>,
    of: Expr,
    i: int,
    and: bool,
    stands: Stands,
) -> bool {
    let part = super::fits::parts_of(of)[i];
    forall|q: Asked, w: World, at: Scope|
        #![trigger fits(l, q, w, at), covered(q, stands.choosing, of)]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            ==> match side {
            Some(v) => {
                &&& !super::expr_proof::is_condition(part)
                &&& plainly(v.term.formal())
                &&& stays_worth(w, v.term, at, meaning::value(q, part))
                &&& !super::fits::seen_dropped(q.text, q.cols, stands.choosing, and, part)
                    ==> part_truth(q, of, i, and, stands.choosing) == meaning::as_truth(
                    meaning::value(q, part),
                )
            },
            None => !(meaning::value(q, part) is List),
        }
}

/// A condition holds no list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_condition_no_list(q: Asked, of: Expr)
    requires
        super::expr_proof::is_condition(of),
    ensures
        !(meaning::value(q, of) is List),
{
}

/// What a part whose value is a list is to a `WHERE`.
proof fn lemma_says_no_list(q: Asked, of: Expr)
    requires
        meaning::value(q, of) is List,
        meaning::holds(q, of) is Unknown,
    ensures
        meaning::filtered(q, of) is Unknown,
{
    hide(meaning::value);
    hide(meaning::one_test);
    if super::expr_proof::is_condition(of) {
        lemma_condition_no_list(q, of);
    } else {
        assert(meaning::filtered(q, of) == meaning::holds(q, of));
    }
}

/// The side at `i` of an `AND` as a value.
#[verifier::spinoff_prover]
proof fn lemma_side_all(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::All(list) && list@ == parts,
    ensures
        meaning::value_at(q, of, i) == side_value(q, parts, i),
{
    hide(meaning::lone_in);
}

/// The same of an `OR`.
#[verifier::spinoff_prover]
proof fn lemma_side_any(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::Any(list) && list@ == parts,
    ensures
        meaning::value_at(q, of, i) == side_value(q, parts, i),
{
    hide(meaning::lone_in);
}

/// What a side is as a value.
spec fn side_value(q: Asked, parts: Seq<Expr>, i: int) -> Value {
    if 0 <= i < parts.len() {
        if meaning::lone_in(parts[i]) {
            meaning::as_value(meaning::open_in(q, parts[i]))
        } else {
            meaning::value(q, parts[i])
        }
    } else {
        Value::Missing
    }
}

/// What the value of the side at `i` is, where it is a list.
proof fn lemma_side_at(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        super::fits::parts_of(of) == parts,
        meaning::value_at(q, of, i) is List,
        of.says is All || of.says is Any,
    ensures
        0 <= i < parts.len(),
        meaning::value(q, parts[i]) is List,
        meaning::value_at(q, of, i) == meaning::value(q, parts[i]),
{
    hide(meaning::value);
    hide(meaning::value_at);
    hide(meaning::lone_in);
    hide(meaning::open_in);
    if of.says is All {
        lemma_side_all(q, of, parts, i);
    } else {
        lemma_side_any(q, of, parts, i);
    }
}

/// Where a side holds a list.
proof fn lemma_lists_at(q: Asked, of: Expr) -> (i: int)
    requires
        meaning::lists_side(q, of),
    ensures
        0 <= i < meaning::sides(of),
        meaning::value_at(q, of, i) is List,
{
    hide(meaning::value_at);
    hide(meaning::values_to);
    meaning::lemma_lists_side(q, of);
    let vs = meaning::values_to(q, of, meaning::sides(of));
    meaning::lemma_values_to(q, of, meaning::sides(of));
    let i = choose|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]) is List;
    assert(vs[i] == meaning::value_at(q, of, i));
    i
}

/// Of a side that is a list the `AND` or `OR` has one.
proof fn lemma_at_lists(q: Asked, of: Expr, i: int)
    requires
        0 <= i < meaning::sides(of),
        meaning::value_at(q, of, i) is List,
    ensures
        meaning::lists_side(q, of),
{
    hide(meaning::value_at);
    hide(meaning::values_to);
    meaning::lemma_lists_side(q, of);
    let vs = meaning::values_to(q, of, meaning::sides(of));
    meaning::lemma_values_to(q, of, meaning::sides(of));
    assert(vs[i] == meaning::value_at(q, of, i));
    assert(vs[i] is List);
}

/// A side of an `AND` or `OR` that is a list is a part whose value is one.
proof fn lemma_lists_side(q: Asked, of: Expr, parts: Seq<Expr>) -> (i: int)
    requires
        super::fits::parts_of(of) == parts,
        meaning::lists_side(q, of),
        of.says is All || of.says is Any,
    ensures
        0 <= i < parts.len(),
        meaning::value(q, parts[i]) is List,
        meaning::value_at(q, of, i) == meaning::value(q, parts[i]),
{
    hide(meaning::value);
    hide(meaning::value_at);
    hide(meaning::lone_in);
    let i = lemma_lists_at(q, of);
    lemma_side_at(q, of, parts, i);
    i
}

/// What the value of a part that is a condition of its own is known to be.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_side_none(l: Lower<'_>, of: Expr, stands: Stands)
    requires
        super::expr_proof::is_condition(of),
    ensures
        side_known(l, None, of, stands),
{
    hide(meaning::value);
    assert forall|q: Asked| !(#[trigger] meaning::value(q, of) is List) by {
        lemma_condition_no_list(q, of);
    }
}

/// The same of any other part, `v` what its value is lowered to.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_side_value(
    l: Lower<'_>,
    v: Val,
    side: Option<Val>,
    of: Expr,
    stands: Stands,
)
    requires
        !super::expr_proof::is_condition(of),
        !stands.under_not,
        gives_expr(l, v, of, stands),
        match side {
            Some(u) => u.term.formal() == v.term.formal(),
            None => v.one,
        },
    ensures
        side_known(l, side, of, stands),
{
    hide(meaning::value);
    hide(stays_worth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger fits(l, q, w, at), covered(q, stands.choosing, of)]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && !super::fits::written_only(of) implies match side {
        Some(u) => plainly(u.term.formal()) && stays_worth(w, u.term, at, meaning::value(q, of)),
        None => !(meaning::value(q, of) is List),
    } by {
        lemma_steady(q, stands, stands, of);
        lemma_given_worth(l, v, of, stands, q, w, at);
        assert(super::fits::worth_of(l, v, of, stands));
        if let Some(u) = side {
            assert(stays_worth(w, u.term, at, meaning::value(q, of))) by {
                reveal(stays_worth);
            }
        }
    }
}

/// What is known of a part is known of it in its `AND` or `OR`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_side_read(
    before: Lower<'_>,
    held: Lower<'_>,
    side: Option<Val>,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    i: int,
    stands: Stands,
    among: Stands,
)
    requires
        joins(of, parts, and),
        0 <= i < parts.len(),
        proved(of),
        !stands.under_not,
        keeps(before, held),
        among == (Stands {
            choosing: stands.choosing,
            several: !and && super::fits::seen_shares(before.text@, parts[i], parts),
            under_not: false,
        }),
        side_known(held, side, parts[i], among),
    ensures
        side_read(before, side, of, i, and, stands),
{
    hide(said_of);
    hide(part_truth);
    hide(stays_worth);
    hide(meaning::value);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    assert(super::fits::parts_of(of) == parts);
    let part = parts[i];
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger fits(before, q, w, at), covered(q, stands.choosing, of)]
        fits(before, q, w, at) && covered(q, stands.choosing, of) && steady_under(
            q,
            stands,
            of,
        ) implies match side {
        Some(v) => {
            &&& !super::expr_proof::is_condition(part)
            &&& plainly(v.term.formal())
            &&& stays_worth(w, v.term, at, meaning::value(q, part))
            &&& !super::fits::seen_dropped(q.text, q.cols, stands.choosing, and, part)
                ==> part_truth(q, of, i, and, stands.choosing) == meaning::as_truth(
                meaning::value(q, part),
            )
        },
        None => !(meaning::value(q, part) is List),
    } by {
        assert(q.cols == cols_of(before.env) && q.text == before.text@) by {
            reveal(super::fits::fits);
        }
        if !and && stands.choosing && super::fits::seen_null(q.text, q.cols, part) {
            lemma_gone_said(q, of, parts, i, stands, among);
            lemma_kept(before, held, q, w, at);
            assert(fits(held, q, w, at) && covered(q, among.choosing, part));
        } else {
            lemma_part_said(q, of, parts, and, i, stands, among);
            lemma_kept(before, held, q, w, at);
            assert(fits(held, q, w, at) && covered(q, among.choosing, part));
            if side is Some {
                assert(!super::expr_proof::is_condition(part));
                lemma_said_value(q, part, among);
            }
        }
    }
}

/// The parts joined.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_core(
    l: Lower<'_>,
    r: Predicate,
    read: Seq<Predicate>,
    sides: Seq<Option<Val>>,
    dropped: Seq<bool>,
    listed: bool,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    stands: Stands,
)
    requires
        joins(of, parts, and),
        read.len() == parts.len(),
        forall|i: int| 0 <= i < read.len() ==> part_read(l, #[trigger] read[i], of, i, and, stands),
        sides_read(l, sides, dropped, listed, of, and, stands),
        sides.len() == parts.len(),
        !listed || exists|i: int|
            0 <= i < parts.len() && super::fits::seen_settled(
                l.text@,
                cols_of(l.env),
                #[trigger] parts[i],
                !and,
            ),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> if and {
                p matches means::Predicate::All(ps) && crate::made::each_says(read, ps)
            } else {
                p matches means::Predicate::Any(ps) && crate::made::each_says(read, ps)
            },
    ensures
        core_read(l, r, of, and, stands),
{
    hide(part_truth);
    hide(stays_truth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    reveal(sides_read);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) implies #[trigger] stays_truth(
        w,
        r,
        at,
        core_truth(q, of, and, stands.choosing),
    ) by {
        if fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of) {
            let ts = part_truths(q, of, and, stands.choosing);
            assert(super::fits::parts_of(of) == parts);
            assert forall|i: int| 0 <= i < read.len() implies stays_truth(
                w,
                #[trigger] read[i],
                at,
                ts[i],
            ) by {
                assert(part_read(l, read[i], of, i, and, stands));
                assert(stays_truth(w, read[i], at, part_truth(q, of, i, and, stands.choosing)));
            }
            if and {
                lemma_stays_all(w, r, read, at, ts);
            } else {
                lemma_stays_any(w, r, read, at, ts);
            }
            assert(q.cols == cols_of(l.env) && q.text == l.text@) by {
                reveal(super::fits::fits);
            }
            if meaning::lists_side(q, of) && !seen_side(q, of, !and) {
                let i = lemma_lists_side(q, of, parts);
                assert(side_read(l, sides[i], of, i, and, stands));
                assert(false);
            }
        }
    }
}

/// What `joined` has of the first parts: the value of each that may be a list, and whether the
/// lowering sees it dropped. Opaque, or the proof of `joined` would carry each of them.
#[verifier::opaque]
pub(super) open spec fn sides_read(
    l: Lower<'_>,
    sides: Seq<Option<Val>>,
    dropped: Seq<bool>,
    listed: bool,
    of: Expr,
    and: bool,
    stands: Stands,
) -> bool {
    let parts = super::fits::parts_of(of);
    &&& sides.len() == dropped.len()
    &&& sides.len() <= parts.len()
    &&& listed == exists|i: int| 0 <= i < sides.len() && #[trigger] sides[i] is Some
    &&& forall|i: int|
        0 <= i < sides.len() ==> side_read(l, #[trigger] sides[i], of, i, and, stands)
    &&& forall|i: int|
        0 <= i < dropped.len() ==> #[trigger] dropped[i] == super::fits::seen_dropped(
            l.text@,
            cols_of(l.env),
            stands.choosing,
            and,
            parts[i],
        )
}

/// Before the first part.
pub(super) proof fn lemma_sides_none(l: Lower<'_>, of: Expr, and: bool, stands: Stands)
    ensures
        sides_read(l, Seq::empty(), Seq::empty(), false, of, and, stands),
{
    reveal(sides_read);
}

/// One part more.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sides_push(
    l: Lower<'_>,
    sides: Seq<Option<Val>>,
    dropped: Seq<bool>,
    listed: bool,
    side: Option<Val>,
    drops: bool,
    of: Expr,
    and: bool,
    stands: Stands,
)
    requires
        sides_read(l, sides, dropped, listed, of, and, stands),
        sides.len() < super::fits::parts_of(of).len(),
        side_read(l, side, of, sides.len() as int, and, stands),
        drops == super::fits::seen_dropped(
            l.text@,
            cols_of(l.env),
            stands.choosing,
            and,
            super::fits::parts_of(of)[sides.len() as int],
        ),
    ensures
        sides_read(
            l,
            sides.push(side),
            dropped.push(drops),
            listed || side is Some,
            of,
            and,
            stands,
        ),
{
    hide(side_read);
    hide(super::fits::seen_dropped);
    reveal(sides_read);
    let now = sides.push(side);
    assert(now[sides.len() as int] == side);
    assert forall|i: int| 0 <= i < sides.len() implies now[i] == #[trigger] sides[i] by {}
    if listed {
        let i = choose|i: int| 0 <= i < sides.len() && #[trigger] sides[i] is Some;
        assert(now[i] is Some);
    }
}

/// What each part says, of a question.
#[verifier::spinoff_prover]
proof fn lemma_reads_known(
    l: Lower<'_>,
    read: Seq<Predicate>,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        joins(of, parts, and),
        read.len() == parts.len(),
        forall|i: int| 0 <= i < read.len() ==> part_read(l, #[trigger] read[i], of, i, and, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        super::fits::finds_in(w, of),
    ensures
        part_truths(q, of, and, stands.choosing).len() == read.len(),
        forall|i: int|
            0 <= i < read.len() ==> stays_truth(
                w,
                #[trigger] read[i],
                at,
                part_truths(q, of, and, stands.choosing)[i],
            ),
{
    hide(part_truth);
    hide(stays_truth);
    hide(covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    assert(super::fits::parts_of(of) == parts);
    let ts = part_truths(q, of, and, stands.choosing);
    assert forall|i: int| 0 <= i < read.len() implies stays_truth(
        w,
        #[trigger] read[i],
        at,
        ts[i],
    ) by {
        assert(part_read(l, read[i], of, i, and, stands));
        assert(stays_truth(w, read[i], at, part_truth(q, of, i, and, stands.choosing)));
    }
}

/// What the value of one side is, as `together` asks it.
#[verifier::spinoff_prover]
proof fn lemma_side_held(
    l: Lower<'_>,
    side: Option<Val>,
    of: Expr,
    parts: Seq<Expr>,
    i: int,
    and: bool,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        joins(of, parts, and),
        proved(of),
        0 <= i < parts.len(),
        side_read(l, side, of, i, and, stands),
        !super::fits::seen_dropped(q.text, q.cols, stands.choosing, and, parts[i]),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
    ensures
        match side {
            Some(v) => plainly(v.term.formal()) && stays_worth(
                w,
                v.term,
                at,
                meaning::value_at(q, of, i),
            ) && meaning::as_truth(meaning::value_at(q, of, i)) == part_truth(
                q,
                of,
                i,
                and,
                stands.choosing,
            ) && (meaning::value_at(q, of, i) is List ==> part_truth(
                q,
                of,
                i,
                and,
                stands.choosing,
            ) is Unknown),
            None => !(meaning::value_at(q, of, i) is List),
        },
{
    hide(part_truth);
    hide(stays_worth);
    hide(meaning::value);
    hide(meaning::value_at);
    hide(meaning::lone_in);
    hide(covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    hide(super::fits::seen_dropped);
    assert(super::fits::parts_of(of) == parts);
    lemma_proved_part(of, parts, i);
    lemma_no_lone(parts[i]);
    lemma_side_is(q, of, parts, i);
    if meaning::value_at(q, of, i) is List {
        lemma_list_says(q, stands.choosing, of, i);
    }
}

/// A side that holds a list says nothing.
#[verifier::spinoff_prover]
proof fn lemma_list_says(q: Asked, choosing: bool, of: Expr, i: int)
    requires
        0 <= i < meaning::sides(of),
        covered(q, choosing, of),
        of.says is All || of.says is Any,
        meaning::value_at(q, of, i) is List,
    ensures
        meaning::as_truth(meaning::value_at(q, of, i)) is Unknown,
{
    hide(covered);
    hide(meaning::value_at);
    hide(meaning::value);
    hide(super::fits::seen_settled);
    hide(super::fits::seen_dropped);
    lemma_covered_whole(q, choosing, of);
    reveal(super::fits::agrees_listed);
    lemma_at_lists(q, of, i);
}

/// What each part says and its value, as [`super::paired::together`] asks it.
#[verifier::spinoff_prover]
proof fn lemma_sides_known(
    l: Lower<'_>,
    read: Seq<Predicate>,
    sides: Seq<Option<Val>>,
    gone: Seq<bool>,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        joins(of, parts, and),
        proved(of),
        read.len() == parts.len(),
        forall|i: int| 0 <= i < read.len() ==> part_read(l, #[trigger] read[i], of, i, and, stands),
        sides_read(l, sides, gone, true, of, and, stands),
        sides.len() == parts.len(),
        !exists|i: int|
            0 <= i < parts.len() && super::fits::seen_settled(
                l.text@,
                cols_of(l.env),
                #[trigger] parts[i],
                !and,
            ),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        super::fits::finds_in(w, of),
    ensures
        parts_known(
            w,
            at,
            read,
            sides,
            gone,
            part_truths(q, of, and, stands.choosing),
            meaning::values_to(q, of, parts.len()),
            and,
        ),
{
    hide(part_truth);
    hide(stays_truth);
    hide(stays_worth);
    hide(meaning::value);
    hide(meaning::value_at);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    hide(super::fits::seen_settled);
    hide(super::fits::seen_null);
    hide(meaning::folded);
    hide(meaning::lone_in);
    reveal(sides_read);
    assert(super::fits::parts_of(of) == parts);
    let n = parts.len();
    let ts = part_truths(q, of, and, stands.choosing);
    let vs = meaning::values_to(q, of, n);
    meaning::lemma_values_to(q, of, n);
    assert(q.cols == cols_of(l.env) && q.text == l.text@) by {
        reveal(super::fits::fits);
    }
    let k = choose|i: int| 0 <= i < sides.len() && #[trigger] sides[i] is Some;
    assert(side_read(l, sides[k], of, k, and, stands));
    assert(!super::expr_proof::is_condition(parts[k]));
    assert forall|i: int| 0 <= i < n && #[trigger] gone[i] implies ts[i] == meaning::said(and) by {
        lemma_dropped_says(q, of, parts, and, i, stands);
    }
    assert forall|i: int| 0 <= i < sides.len() && !gone[i] implies match #[trigger] sides[i] {
        Some(v) => plainly(v.term.formal()) && stays_worth(w, v.term, at, vs[i])
            && meaning::as_truth(vs[i]) == ts[i] && (vs[i] is List ==> ts[i] is Unknown),
        None => !(vs[i] is List),
    } by {
        assert(side_read(l, sides[i], of, i, and, stands));
        lemma_side_held(l, sides[i], of, parts, i, and, stands, q, w, at);
        assert(vs[i] == meaning::value_at(q, of, i));
    }
    lemma_reads_known(l, read, of, parts, and, stands, q, w, at);
}

/// What a side is as a value, where it is no `IN` that says one text twice.
proof fn lemma_side_is(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        super::fits::parts_of(of) == parts,
        0 <= i < parts.len(),
        !meaning::lone_in(parts[i]),
        of.says is All || of.says is Any,
    ensures
        meaning::value_at(q, of, i) == meaning::value(q, parts[i]),
{
    hide(meaning::value);
    hide(meaning::value_at);
    hide(meaning::lone_in);
    if of.says is All {
        lemma_side_all(q, of, parts, i);
    } else {
        lemma_side_any(q, of, parts, i);
    }
}

/// What `together` says is what the parts say together.
#[verifier::spinoff_prover]
proof fn lemma_folded_sides(
    l: Lower<'_>,
    sides: Seq<Option<Val>>,
    gone: Seq<bool>,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        joins(of, parts, and),
        proved(of),
        sides_read(l, sides, gone, true, of, and, stands),
        sides.len() == parts.len(),
        !exists|i: int|
            0 <= i < parts.len() && super::fits::seen_settled(
                l.text@,
                cols_of(l.env),
                #[trigger] parts[i],
                !and,
            ),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
    ensures
        core_truth(q, of, and, stands.choosing) == meaning::folded(
            and,
            part_truths(q, of, and, stands.choosing),
            meaning::held_lists(meaning::values_to(q, of, parts.len())),
            gone,
            parts.len(),
        ),
{
    hide(part_truth);
    hide(stays_worth);
    hide(meaning::value);
    hide(meaning::value_at);
    hide(meaning::values_to);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    hide(super::fits::seen_settled);
    hide(super::fits::seen_null);
    hide(meaning::folded);
    hide(meaning::lone_in);
    reveal(sides_read);
    assert(super::fits::parts_of(of) == parts);
    let n = parts.len();
    let ts = part_truths(q, of, and, stands.choosing);
    let vs = meaning::values_to(q, of, n);
    meaning::lemma_values_to(q, of, n);
    assert(q.cols == cols_of(l.env) && q.text == l.text@) by {
        reveal(super::fits::fits);
    }
    assert(seen_gone(q, of, and, stands.choosing) =~= gone);
    assert(!seen_side(q, of, !and));
    if !meaning::lists_side(q, of) {
        let lists = meaning::held_lists(vs);
        assert forall|i: int| 0 <= i < n implies !#[trigger] lists[i] by {
            assert(vs[i] == meaning::value_at(q, of, i));
            if meaning::value_at(q, of, i) is List {
                lemma_at_lists(q, of, i);
            }
            assert(lists[i] == (vs[i] is List));
        }
        let k = choose|i: int| 0 <= i < sides.len() && #[trigger] sides[i] is Some;
        assert(side_read(l, sides[k], of, k, and, stands));
        assert(!super::expr_proof::is_condition(parts[k]));
        assert forall|i: int| 0 <= i < n && #[trigger] gone[i] implies ts[i] == meaning::said(
            and,
        ) by {
            lemma_dropped_says(q, of, parts, and, i, stands);
        }
        super::paired::lemma_no_lists(and, ts, lists, gone, n);
    }
}

/// The parts joined where a side may hold a list: `together` has the value of each that may.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_core_listed(
    l: Lower<'_>,
    r: Predicate,
    read: Seq<Predicate>,
    sides: Seq<Option<Val>>,
    gone: Seq<bool>,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    stands: Stands,
)
    requires
        joins(of, parts, and),
        proved(of),
        read.len() == parts.len(),
        forall|i: int| 0 <= i < read.len() ==> part_read(l, #[trigger] read[i], of, i, and, stands),
        sides_read(l, sides, gone, true, of, and, stands),
        sides.len() == parts.len(),
        !exists|i: int|
            0 <= i < parts.len() && super::fits::seen_settled(
                l.text@,
                cols_of(l.env),
                #[trigger] parts[i],
                !and,
            ),
        forall|w: World, at: Scope, ts: Seq<Truth>, vs: Seq<Value>|
            #![trigger parts_known(w, at, read, sides, gone, ts, vs, and)]
            parts_known(w, at, read, sides, gone, ts, vs, and) ==> stays_truth(
                w,
                r,
                at,
                meaning::folded(and, ts, meaning::held_lists(vs), gone, read.len()),
            ),
    ensures
        core_read(l, r, of, and, stands),
{
    hide(part_truth);
    hide(stays_truth);
    hide(stays_worth);
    hide(meaning::value);
    hide(super::fits::covered);
    hide(parts_known);
    hide(part_read);
    hide(core_truth);
    hide(part_truths);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    hide(super::fits::seen_settled);
    hide(super::fits::seen_dropped);
    hide(meaning::folded);
    hide(meaning::lone_in);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) implies #[trigger] stays_truth(
        w,
        r,
        at,
        core_truth(q, of, and, stands.choosing),
    ) by {
        if fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) {
            lemma_sides_known(l, read, sides, gone, of, parts, and, stands, q, w, at);
            lemma_folded_sides(l, sides, gone, of, parts, and, stands, q, w, at);
        }
    }
}

/// What a part is that the lowering sees to be dropped.
#[verifier::spinoff_prover]
proof fn lemma_dropped_says(q: Asked, of: Expr, parts: Seq<Expr>, and: bool, i: int, stands: Stands)
    requires
        joins(of, parts, and),
        0 <= i < parts.len(),
        covered(q, stands.choosing, of),
        steady_under(q, stands, of),
        super::fits::seen_dropped(q.text, q.cols, stands.choosing, and, parts[i]),
        exists|i: int|
            0 <= i < parts.len() && !super::expr_proof::is_condition(#[trigger] parts[i]),
    ensures
        part_truth(q, of, i, and, stands.choosing) == meaning::said(and),
{
    hide(meaning::value);
    hide(meaning::filtered);
    hide(meaning::filtered_any_part);
    hide(meaning::any_part);
    assert(super::fits::parts_of(of) == parts);
    lemma_covered_whole(q, stands.choosing, of);
    reveal(super::fits::agrees_listed);
    if super::fits::seen_settled(q.text, q.cols, parts[i], and) {
    } else {
        let among = Stands {
            choosing: true,
            several: super::fits::seen_shares(q.text, parts[i], parts),
            under_not: false,
        };
        lemma_gone_said(q, of, parts, i, stands, among);
    }
}

/// A predicate at its place says what it said.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_core_dressed(
    l: Lower<'_>,
    r: Predicate,
    of: Predicate,
    expr: Expr,
    and: bool,
    stands: Stands,
)
    requires
        dressed(r.formal(), of.formal()),
        core_read(l, of, expr, and, stands),
    ensures
        core_read(l, r, expr, and, stands),
{
    hide(core_truth);
    hide(stays_truth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, expr) && steady_under(q, stands, expr)
            && super::fits::finds_in(w, expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        core_truth(q, expr, and, stands.choosing),
    ) by {
        if fits(l, q, w, at) && covered(q, stands.choosing, expr) && steady_under(q, stands, expr) {
            let t = core_truth(q, expr, and, stands.choosing);
            assert(stays_truth(w, of, at, t));
            lemma_stays_dressed(w, r, of, at, t);
        }
    }
}

/// What the lowering gives, said as what it makes of its parts, is what
/// `meaning` says of the `AND` or `OR`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined(
    l: Lower<'_>,
    r: Predicate,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    stands: Stands,
)
    requires
        joins(of, parts, and),
        proved(of),
        !stands.under_not,
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_truth(w, r, at, joined_truth(q, of, and, stands.choosing))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
                && super::fits::finds_in(w, of) ==> stays_truth(
                w,
                r,
                at,
                joined_truth(q, of, and, stands.choosing),
            ),
    ensures
        truth_of(l, r, of, stands),
{
    hide(joined_truth);
    hide(stays_truth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    hide(meaning::filtered);
    hide(meaning::holds);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) && !super::fits::written_only(
            of,
        ) implies #[trigger] stays_truth(w, r, at, said_of(q, of, stands)) by {
        if fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of) {
            if and {
                lemma_and_said(q, of, parts, stands.choosing);
            } else {
                lemma_or_said(q, of, parts, stands.choosing);
            }
            assert(said_of(q, of, stands) == joined_truth(q, of, and, stands.choosing));
            assert(stays_truth(w, r, at, joined_truth(q, of, and, stands.choosing)));
        }
    }
}

/// How the lowering ends an `AND` or `OR`: the parts joined, `false` beside
/// them, or null.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_core(
    l: Lower<'_>,
    r: Predicate,
    core: Predicate,
    of: Expr,
    parts: Seq<Expr>,
    and: bool,
    stands: Stands,
    ends: Option<Truth>,
)
    requires
        joins(of, parts, and),
        proved(of),
        !stands.under_not,
        core_read(l, core, of, and, stands),
        match ends {
            None => r == core,
            Some(t) => forall|w: World, at: Scope, said: Truth| #[trigger]
                stays_truth(w, core, at, said) ==> stays_truth(w, r, at, t),
        },
        forall|q: Asked| #[trigger]
            covered(q, stands.choosing, of) && q.cols == cols_of(l.env) && q.text == l.text@
                ==> joined_truth(q, of, and, stands.choosing) == match ends {
                None => core_truth(q, of, and, stands.choosing),
                Some(t) => t,
            },
    ensures
        truth_of(l, r, of, stands),
{
    hide(joined_truth);
    hide(core_truth);
    hide(stays_truth);
    hide(super::fits::covered);
    hide(super::fits::fits);
    hide(super::fits::steady_under);
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) implies #[trigger] stays_truth(
        w,
        r,
        at,
        joined_truth(q, of, and, stands.choosing),
    ) by {
        if fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of) {
            assert(q.cols == cols_of(l.env) && q.text == l.text@) by {
                reveal(super::fits::fits);
            }
            assert(stays_truth(w, core, at, core_truth(q, of, and, stands.choosing)));
        }
    }
    lemma_joined(l, r, of, parts, and, stands);
}

/// A part may be lowered after others: what was said of the state before them
/// holds of the state after.
pub(super) proof fn lemma_truth_kept(
    before: Lower<'_>,
    after: Lower<'_>,
    r: Predicate,
    of: Expr,
    stands: Stands,
)
    requires
        keeps(before, after),
        truth_of(after, r, of, stands),
    ensures
        truth_of(before, r, of, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(before, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && super::fits::finds_in(w, of) && !super::fits::written_only(
            of,
        ) implies #[trigger] stays_truth(w, r, at, said_of(q, of, stands)) by {
        lemma_kept(before, after, q, w, at);
        assert(fits(after, q, w, at));
    }
}

/// `false` beside a predicate is `false`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_false_beside(
    r: Predicate,
    core: Predicate,
    no: Predicate,
    list: Seq<Predicate>,
)
    requires
        list == seq![core, no],
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> p == means::Predicate::Lit(Truth::False),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && crate::made::each_says(
                list,
                ps,
            )),
    ensures
        forall|w: World, at: Scope, said: Truth| #[trigger]
            stays_truth(w, core, at, said) ==> stays_truth(w, r, at, Truth::False),
{
    assert forall|w: World, at: Scope, said: Truth| #[trigger]
        stays_truth(w, core, at, said) implies stays_truth(w, r, at, Truth::False) by {
        lemma_stays_literal(w, no, at, Truth::False);
        let ts = seq![said, Truth::False];
        assert forall|j: int| 0 <= j < list.len() implies stays_truth(
            w,
            #[trigger] list[j],
            at,
            ts[j],
        ) by {}
        lemma_stays_all(w, r, list, at, ts);
        lemma_all_has_false(ts, 1);
    }
}

} // verus!
