//! Predicates that give the same at every place: `equal_pred`, its congruence,
//! and the rules that keep every part at its own site (De Morgan, `not` twice,
//! `settle` twice, a literal, a negated test, a settled test).
//!
//! `equal_pred(w, p, q)` is `forall at. pred(w, p, at) == pred(w, q, at)`, a
//! stop included. Two predicates that are equal in this sense tell the same
//! (`tells`, `comes_to`) wherever they stand, a box too, so a bridge needs no
//! premise about sites. The rules that move a part to another site (`All[p] == p`,
//! flattening, reordering) need the parts to be site-free and are not here.
//!
//! | Fact | Lemma |
//! | --- | --- |
//! | `equal_pred` is an equivalence | `lemma_equal` |
//! | a part replaced by one that gives the same | `lemma_equal_parts`, `lemma_equal_inside`, `lemma_equal_tested` |
//! | each part turned, then `each` | `turned`, `lemma_each_turned` |
//! | De Morgan over a list of parts | `lemma_not_all`, `lemma_not_any` |
//! | `not` twice, `settle` twice, a literal, a settled `present` | `lemma_not_not`, `lemma_settle_twice`, `lemma_literal`, `lemma_settled_present` |
//! | a negated test, a settled test | `lemma_negated_test`, `lemma_settled_test` |
//!
//! Specifications and lemmas only. Every lemma is called by its path, never
//! glob-imported.

use vstd::prelude::*;

use crate::algebra::kleene;
use crate::algebra::tests;
use crate::env::{Fate, Scope, Stop, each};
use crate::lineage::each_same;
use crate::meaning::{World, pred, term};
use crate::module::{Choice, Predicate, Term, Test};
use crate::spelled::{lemma_pred, nth_pred, nth_term};
use crate::truth::{Truth, not, settle};
use crate::value::Value;

verus! {

/// Whether two predicates give the same, wherever they stand.
pub open spec fn equal_pred(w: World, p: Predicate, q: Predicate) -> bool {
    forall|at: Scope| #[trigger] pred(w, p, at) == pred(w, q, at)
}

/// The same of two terms.
pub open spec fn equal_term(w: World, x: Term, y: Term) -> bool {
    forall|at: Scope| #[trigger] term(w, x, at) == term(w, y, at)
}

/// The parts, each under a `not`.
pub open spec fn nots(of: Seq<Predicate>) -> Seq<Predicate> {
    of.map_values(|p: Predicate| Predicate::Not(Box::new(p)))
}

/// A truth value turned, or the same stop.
pub open spec fn turned(f: Fate<Truth>) -> Fate<Truth> {
    match f {
        Ok(t) => Ok(not(t)),
        Err(stop) => Err(stop),
    }
}

/// Giving the same is reflexive, symmetric and transitive.
pub proof fn lemma_equal(w: World, p: Predicate, q: Predicate, r: Predicate)
    ensures
        equal_pred(w, p, p),
        equal_pred(w, p, q) ==> equal_pred(w, q, p),
        equal_pred(w, p, q) && equal_pred(w, q, r) ==> equal_pred(w, p, r),
{
    if equal_pred(w, p, q) && equal_pred(w, q, r) {
        assert forall|at: Scope| #[trigger] pred(w, p, at) == pred(w, r, at) by {
            assert(pred(w, p, at) == pred(w, q, at));
            assert(pred(w, q, at) == pred(w, r, at));
        }
    }
}

/// Parts that give the same one by one, at the same place, are `each` the same.
proof fn lemma_same_parts(w: World, ps: Seq<Predicate>, qs: Seq<Predicate>, at: Scope)
    requires
        ps.len() == qs.len(),
        forall|i: int| 0 <= i < ps.len() ==> equal_pred(w, #[trigger] ps[i], qs[i]),
    ensures
        each(ps.len(), nth_pred(w, ps, at)) == each(qs.len(), nth_pred(w, qs, at)),
{
    let (f, g) = (nth_pred(w, ps, at), nth_pred(w, qs, at));
    assert forall|i: int| 0 <= i < ps.len() implies #[trigger] f(i) == g(i) by {
        assert(equal_pred(w, ps[i], qs[i]));
        assert(pred(w, ps[i], at.part(i as nat)) == pred(w, qs[i], at.part(i as nat)));
    }
    each_same(ps.len(), f, g);
}

/// Parts replaced, each by one that gives the same, at the same index: `all`
/// and `any` of them give the same.
#[verifier::spinoff_prover]
pub proof fn lemma_equal_parts(w: World, ps: Seq<Predicate>, qs: Seq<Predicate>)
    requires
        ps.len() == qs.len(),
        forall|i: int| 0 <= i < ps.len() ==> equal_pred(w, #[trigger] ps[i], qs[i]),
    ensures
        equal_pred(w, Predicate::All(ps), Predicate::All(qs)),
        equal_pred(w, Predicate::Any(ps), Predicate::Any(qs)),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::All(ps), at) == pred(w, Predicate::All(qs), at) by {
        lemma_pred(w, Predicate::All(ps), at);
        lemma_pred(w, Predicate::All(qs), at);
        lemma_same_parts(w, ps, qs, at);
    }
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Any(ps), at) == pred(w, Predicate::Any(qs), at) by {
        lemma_pred(w, Predicate::Any(ps), at);
        lemma_pred(w, Predicate::Any(qs), at);
        lemma_same_parts(w, ps, qs, at);
    }
}

/// A part replaced by one that gives the same: `not` and `settle` of it give
/// the same.
#[verifier::spinoff_prover]
pub proof fn lemma_equal_inside(w: World, p: Predicate, q: Predicate)
    requires
        equal_pred(w, p, q),
    ensures
        equal_pred(w, Predicate::Not(Box::new(p)), Predicate::Not(Box::new(q))),
        equal_pred(w, Predicate::Settle(Box::new(p)), Predicate::Settle(Box::new(q))),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Not(Box::new(p)), at) == pred(w, Predicate::Not(Box::new(q)), at) by {
        lemma_pred(w, Predicate::Not(Box::new(p)), at);
        lemma_pred(w, Predicate::Not(Box::new(q)), at);
        assert(pred(w, p, at) == pred(w, q, at));
    }
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Settle(Box::new(p)), at) == pred(
            w,
            Predicate::Settle(Box::new(q)),
            at,
        ) by {
        lemma_pred(w, Predicate::Settle(Box::new(p)), at);
        lemma_pred(w, Predicate::Settle(Box::new(q)), at);
        assert(pred(w, p, at) == pred(w, q, at));
    }
}

/// A test whose tested term and values are replaced by terms that give the
/// same, one by one, gives the same.
#[verifier::spinoff_prover]
pub proof fn lemma_equal_tested(w: World, p: Test, x: Term, values: Seq<Term>)
    requires
        equal_term(w, p.test, x),
        values.len() == p.values.len(),
        forall|j: int| 0 <= j < values.len() ==> equal_term(w, #[trigger] p.values[j], values[j]),
    ensures
        equal_pred(w, Predicate::Test(p), Predicate::Test(Test { test: x, values, ..p })),
{
    let q = Test { test: x, values, ..p };
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Test(p), at) == pred(w, Predicate::Test(q), at) by {
        lemma_pred(w, Predicate::Test(p), at);
        lemma_pred(w, Predicate::Test(q), at);
        let (f, g) = (nth_term(w, p.values, at.part(1)), nth_term(w, values, at.part(1)));
        assert forall|j: int| 0 <= j < values.len() implies #[trigger] f(j) == g(j) by {
            assert(term(w, p.values[j], at.part(1).part(j as nat)) == term(
                w,
                values[j],
                at.part(1).part(j as nat),
            ));
        }
        each_same(values.len(), f, g);
        assert(term(w, p.test, at.part(0)) == term(w, x, at.part(0)));
        if let Ok((v, vs)) = crate::env::both(term(w, p.test, at.part(0)), each(values.len(), f)) {
            tests::lemma_test_ignores(w.env, w.module.tokenizers, p, x, values, v, vs);
        }
    }
}

/// Each part turned is each of them, turned.
pub proof fn lemma_each_turned(
    n: nat,
    f: spec_fn(int) -> Fate<Truth>,
    g: spec_fn(int) -> Fate<Truth>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] g(i) == turned(f(i)),
    ensures
        each(n, g) == match each(n, f) {
            Ok(said) => Ok::<Seq<Truth>, Stop>(said.map_values(|t: Truth| not(t))),
            Err(stop) => Err(stop),
        },
    decreases n,
{
    if n == 0 {
        assert(Seq::<Truth>::empty().map_values(|t: Truth| not(t)) =~= Seq::<Truth>::empty());
    } else {
        lemma_each_turned((n - 1) as nat, f, g);
        assert(g(n - 1) == turned(f(n - 1)));
        if let Ok(said) = each((n - 1) as nat, f) {
            if let Ok(t) = f(n - 1) {
                assert(said.push(t).map_values(|t: Truth| not(t)) =~= said.map_values(
                    |t: Truth| not(t),
                ).push(not(t)));
            }
        }
    }
}

/// The parts of a list under a `not`, each at its own place, are the parts
/// turned.
#[verifier::spinoff_prover]
proof fn lemma_nots_turned(w: World, of: Seq<Predicate>, at: Scope)
    ensures
        each(of.len(), nth_pred(w, nots(of), at)) == match each(of.len(), nth_pred(w, of, at)) {
            Ok(said) => Ok::<Seq<Truth>, Stop>(said.map_values(|t: Truth| not(t))),
            Err(stop) => Err(stop),
        },
{
    let f = nth_pred(w, of, at);
    let g = nth_pred(w, nots(of), at);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] g(i) == turned(f(i)) by {
        lemma_pred(w, Predicate::Not(Box::new(of[i])), at.part(i as nat));
    }
    lemma_each_turned(of.len(), f, g);
}

/// De Morgan: `not` of `all` is `any` of the `not`s, at every place.
#[verifier::spinoff_prover]
pub proof fn lemma_not_all(w: World, of: Seq<Predicate>)
    ensures
        equal_pred(w, Predicate::Not(Box::new(Predicate::All(of))), Predicate::Any(nots(of))),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Not(Box::new(Predicate::All(of))), at) == pred(
            w,
            Predicate::Any(nots(of)),
            at,
        ) by {
        lemma_pred(w, Predicate::Not(Box::new(Predicate::All(of))), at);
        lemma_pred(w, Predicate::All(of), at);
        lemma_pred(w, Predicate::Any(nots(of)), at);
        lemma_nots_turned(w, of, at);
        if let Ok(said) = each(of.len(), nth_pred(w, of, at)) {
            kleene::lemma_de_morgan(said);
        }
    }
}

/// De Morgan: `not` of `any` is `all` of the `not`s, at every place.
#[verifier::spinoff_prover]
pub proof fn lemma_not_any(w: World, of: Seq<Predicate>)
    ensures
        equal_pred(w, Predicate::Not(Box::new(Predicate::Any(of))), Predicate::All(nots(of))),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Not(Box::new(Predicate::Any(of))), at) == pred(
            w,
            Predicate::All(nots(of)),
            at,
        ) by {
        lemma_pred(w, Predicate::Not(Box::new(Predicate::Any(of))), at);
        lemma_pred(w, Predicate::Any(of), at);
        lemma_pred(w, Predicate::All(nots(of)), at);
        lemma_nots_turned(w, of, at);
        if let Ok(said) = each(of.len(), nth_pred(w, of, at)) {
            kleene::lemma_de_morgan(said);
        }
    }
}

/// `not` twice gives what the part gives, at every place.
#[verifier::spinoff_prover]
pub proof fn lemma_not_not(w: World, p: Predicate)
    ensures
        equal_pred(w, Predicate::Not(Box::new(Predicate::Not(Box::new(p)))), p),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Not(Box::new(Predicate::Not(Box::new(p)))), at) == pred(w, p, at) by {
        lemma_pred(w, Predicate::Not(Box::new(Predicate::Not(Box::new(p)))), at);
        lemma_pred(w, Predicate::Not(Box::new(p)), at);
        if let Ok(t) = pred(w, p, at) {
            kleene::lemma_twice(t);
        }
    }
}

/// `settle` twice is `settle`, and `settle` of a `not` of a `settle` is the
/// `not` of the `settle`: what is settled has no unknown to settle.
#[verifier::spinoff_prover]
pub proof fn lemma_settle_twice(w: World, p: Predicate)
    ensures
        equal_pred(
            w,
            Predicate::Settle(Box::new(Predicate::Settle(Box::new(p)))),
            Predicate::Settle(Box::new(p)),
        ),
        equal_pred(
            w,
            Predicate::Settle(Box::new(Predicate::Not(Box::new(Predicate::Settle(Box::new(p)))))),
            Predicate::Not(Box::new(Predicate::Settle(Box::new(p)))),
        ),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Settle(Box::new(Predicate::Settle(Box::new(p)))), at) == pred(
            w,
            Predicate::Settle(Box::new(p)),
            at,
        ) by {
        lemma_pred(w, Predicate::Settle(Box::new(Predicate::Settle(Box::new(p)))), at);
        lemma_pred(w, Predicate::Settle(Box::new(p)), at);
        if let Ok(t) = pred(w, p, at) {
            kleene::lemma_twice(t);
        }
    }
    assert forall|at: Scope| #[trigger]
        pred(
            w,
            Predicate::Settle(Box::new(Predicate::Not(Box::new(Predicate::Settle(Box::new(p)))))),
            at,
        ) == pred(w, Predicate::Not(Box::new(Predicate::Settle(Box::new(p)))), at) by {
        lemma_pred(
            w,
            Predicate::Settle(Box::new(Predicate::Not(Box::new(Predicate::Settle(Box::new(p)))))),
            at,
        );
        lemma_pred(w, Predicate::Not(Box::new(Predicate::Settle(Box::new(p)))), at);
        lemma_pred(w, Predicate::Settle(Box::new(p)), at);
        if let Ok(t) = pred(w, p, at) {
            kleene::lemma_twice(t);
        }
    }
}

/// `not` and `settle` of a literal are a literal.
#[verifier::spinoff_prover]
pub proof fn lemma_literal(w: World, t: Truth)
    ensures
        equal_pred(w, Predicate::Not(Box::new(Predicate::Lit(t))), Predicate::Lit(not(t))),
        equal_pred(w, Predicate::Settle(Box::new(Predicate::Lit(t))), Predicate::Lit(settle(t))),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Not(Box::new(Predicate::Lit(t))), at) == pred(
            w,
            Predicate::Lit(not(t)),
            at,
        ) by {
        lemma_pred(w, Predicate::Not(Box::new(Predicate::Lit(t))), at);
        lemma_pred(w, Predicate::Lit(t), at);
        lemma_pred(w, Predicate::Lit(not(t)), at);
    }
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Settle(Box::new(Predicate::Lit(t))), at) == pred(
            w,
            Predicate::Lit(settle(t)),
            at,
        ) by {
        lemma_pred(w, Predicate::Settle(Box::new(Predicate::Lit(t))), at);
        lemma_pred(w, Predicate::Lit(t), at);
        lemma_pred(w, Predicate::Lit(settle(t)), at);
    }
}

/// `present` is never unknown, so `settle` leaves it as it is.
#[verifier::spinoff_prover]
pub proof fn lemma_settled_present(w: World, x: Term, empty_list: Choice<bool>)
    ensures
        equal_pred(
            w,
            Predicate::Settle(Box::new(Predicate::Present(x, empty_list))),
            Predicate::Present(x, empty_list),
        ),
{
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Settle(Box::new(Predicate::Present(x, empty_list))), at) == pred(
            w,
            Predicate::Present(x, empty_list),
            at,
        ) by {
        lemma_pred(w, Predicate::Settle(Box::new(Predicate::Present(x, empty_list))), at);
        lemma_pred(w, Predicate::Present(x, empty_list), at);
    }
}

/// A negated test is `not` of the test that is not negated, with its two
/// undecided answers turned.
#[verifier::spinoff_prover]
pub proof fn lemma_negated_test(w: World, p: Test, m: Truth, b: Truth)
    requires
        p.negated == Choice::Set(true),
        p.missing == Choice::Set(m),
        p.both_missing == Choice::Set(b),
    ensures
        equal_pred(
            w,
            Predicate::Test(p),
            Predicate::Not(
                Box::new(
                    Predicate::Test(
                        Test {
                            negated: Choice::Set(false),
                            missing: Choice::Set(not(m)),
                            both_missing: Choice::Set(not(b)),
                            ..p
                        },
                    ),
                ),
            ),
        ),
{
    let q = Test {
        negated: Choice::Set(false),
        missing: Choice::Set(not(m)),
        both_missing: Choice::Set(not(b)),
        ..p
    };
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Test(p), at) == pred(
            w,
            Predicate::Not(Box::new(Predicate::Test(q))),
            at,
        ) by {
        lemma_pred(w, Predicate::Test(p), at);
        lemma_pred(w, Predicate::Test(q), at);
        lemma_pred(w, Predicate::Not(Box::new(Predicate::Test(q))), at);
        assert forall|v: Value, values: Seq<Value>| #[trigger]
            crate::test::test(w.env, w.module.tokenizers, p, v, values) == not(
                crate::test::test(w.env, w.module.tokenizers, q, v, values),
            ) by {
            tests::lemma_negated(w.env, w.module.tokenizers, p, q, m, b, v, values);
        }
    }
}

/// A test whose undecided answers are settled is the test, settled, when it
/// is not negated.
#[verifier::spinoff_prover]
pub proof fn lemma_settled_test(w: World, p: Test, m: Truth, b: Truth)
    requires
        p.negated == Choice::Set(false),
        p.missing == Choice::Set(m),
        p.both_missing == Choice::Set(b),
    ensures
        equal_pred(
            w,
            Predicate::Settle(Box::new(Predicate::Test(p))),
            Predicate::Test(
                Test { missing: Choice::Set(settle(m)), both_missing: Choice::Set(settle(b)), ..p },
            ),
        ),
{
    let q = Test { missing: Choice::Set(settle(m)), both_missing: Choice::Set(settle(b)), ..p };
    assert forall|at: Scope| #[trigger]
        pred(w, Predicate::Settle(Box::new(Predicate::Test(p))), at) == pred(
            w,
            Predicate::Test(q),
            at,
        ) by {
        lemma_pred(w, Predicate::Settle(Box::new(Predicate::Test(p))), at);
        lemma_pred(w, Predicate::Test(p), at);
        lemma_pred(w, Predicate::Test(q), at);
        assert forall|v: Value, values: Seq<Value>|
            settle(#[trigger] crate::test::test(w.env, w.module.tokenizers, p, v, values))
                == crate::test::test(w.env, w.module.tokenizers, q, v, values) by {
            tests::lemma_settled(w.env, w.module.tokenizers, p, q, m, b, v, values);
        }
    }
}

} // verus!
