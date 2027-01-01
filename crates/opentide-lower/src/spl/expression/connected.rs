//! `AND`, `OR` and `NOT` of an expression as a condition: what each connective tells when
//! its parts are told.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_part, lemma_reach_parts, told_reach};
#[cfg(verus_keep_ghost)]
use super::{
    Made, asked, is_covered, made_said, test_said, told_condition, told_covered, told_made,
    told_truth, truth,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, lemma_dressed, says};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::Table;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_all_tells, lemma_any_tells, lemma_not_tells, tells, true_when};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

verus! {

/// A part of a list of them is smaller than the whole.
pub(in crate::spl) proof fn lemma_part_smaller(of: Expr, i: int)
    ensures
        match of.says {
            Says::All(parts) => 0 <= i < parts@.len() ==> is_smaller_than(parts@[i], of),
            Says::Any(parts) => 0 <= i < parts@.len() ==> is_smaller_than(parts@[i], of),
            _ => true,
        },
{
}

/// What an expression that the check takes has of its parts: it takes each.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_parts_taken(cols: Layout, of: Expr, i: int)
    requires
        told_covered(cols, of),
    ensures
        match of.says {
            Says::All(parts) => 0 <= i < parts@.len() ==> told_covered(cols, parts@[i]),
            Says::Any(parts) => 0 <= i < parts@.len() ==> told_covered(cols, parts@[i]),
            Says::Not(part) => told_covered(cols, *part),
            _ => true,
        },
{
    reveal(told_covered);
    assert(is_covered(of));
    match of.says {
        Says::All(parts) => {
            if 0 <= i < parts@.len() {
                assert(is_covered(parts@[i]));
            }
        },
        Says::Any(parts) => {
            if 0 <= i < parts@.len() {
                assert(is_covered(parts@[i]));
            }
        },
        _ => {},
    }
}

/// `AND`: it holds when each part does.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_truth_all(on: On, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::All(all) && all@ == parts,
    ensures
        told_truth(on, of) == (forall|i: int|
            0 <= i < parts.len() ==> told_truth(on, #[trigger] parts[i])),
{
    reveal(told_truth);
    assert forall|i: int| 0 <= i < parts.len() implies told_truth(on, #[trigger] parts[i]) == truth(
        on,
        parts[i],
    ) by {
        reveal(told_truth);
    }
}

/// `OR`: it holds when a part does.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_truth_any(on: On, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(any) && any@ == parts,
    ensures
        told_truth(on, of) == (exists|i: int|
            0 <= i < parts.len() && told_truth(on, #[trigger] parts[i])),
{
    reveal(told_truth);
    assert forall|i: int| 0 <= i < parts.len() implies told_truth(on, #[trigger] parts[i]) == truth(
        on,
        parts[i],
    ) by {
        reveal(told_truth);
    }
}

/// `NOT`: it holds when the part does not.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_truth_not(on: On, of: Expr, part: Expr)
    requires
        of.says matches Says::Not(p) && *p == part,
    ensures
        told_truth(on, of) == !told_truth(on, part),
{
    reveal(told_truth);
}

/// What a part is told of is told of it at each row that fits.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_told_at(
    me: Lowering,
    table: Table,
    part: Expr,
    one: Predicate,
    on: On,
    w: World,
    at: Scope,
)
    requires
        test_said(me, table, part, one),
        asked(me, table, on, w, at),
        told_reach(on, part),
        told_covered(table.layout(me.elements()), part),
    ensures
        true_when(w, one, at, told_truth(on, part)),
{
}

/// What each part of an `AND` holds, as one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_hold_all(on: On, of: Expr, parts: Seq<Expr>, hold: Seq<bool>)
    requires
        of.says matches Says::All(all) && all@ == parts,
        hold.len() == parts.len(),
        forall|i: int| 0 <= i < hold.len() ==> #[trigger] hold[i] == told_truth(on, parts[i]),
    ensures
        (forall|i: int| 0 <= i < hold.len() ==> hold[i]) == told_truth(on, of),
{
    lemma_truth_all(on, of, parts);
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|i: int| 0 <= i < parts.len() implies told_truth(on, #[trigger] parts[i]) by {
            assert(hold[i]);
        }
    }
    if forall|i: int| 0 <= i < parts.len() ==> told_truth(on, #[trigger] parts[i]) {
        assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
            assert(told_truth(on, parts[i]));
        }
    }
}

/// What the parts of an `OR` hold, as one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_hold_any(on: On, of: Expr, parts: Seq<Expr>, hold: Seq<bool>)
    requires
        of.says matches Says::Any(any) && any@ == parts,
        hold.len() == parts.len(),
        forall|i: int| 0 <= i < hold.len() ==> #[trigger] hold[i] == told_truth(on, parts[i]),
    ensures
        (exists|i: int| 0 <= i < hold.len() && hold[i]) == told_truth(on, of),
{
    lemma_truth_any(on, of, parts);
    if exists|i: int| 0 <= i < hold.len() && hold[i] {
        let i = choose|i: int| 0 <= i < hold.len() && hold[i];
        assert(told_truth(on, parts[i]));
    }
    if exists|i: int| 0 <= i < parts.len() && told_truth(on, #[trigger] parts[i]) {
        let i = choose|i: int| 0 <= i < parts.len() && told_truth(on, #[trigger] parts[i]);
        assert(hold[i]);
    }
}

/// `a AND b`: each part, as it is told.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_all_test(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Expr,
    parts: Seq<Expr>,
    made: Seq<Predicate>,
)
    requires
        of.says matches Says::All(all) && all@ == parts,
        made.len() == parts.len(),
        forall|i: int| 0 <= i < parts.len() ==> test_said(me, table, parts[i], #[trigger] made[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(made, ps)),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) && told_covered(
            cols,
            of,
        ) implies true_when(w, r, at, told_truth(on, of)) by {
        let hold = Seq::new(parts.len(), |i: int| told_truth(on, parts[i]));
        assert forall|i: int| 0 <= i < hold.len() implies #[trigger] hold[i] == told_truth(
            on,
            parts[i],
        ) by {}
        lemma_hold_all(on, of, parts, hold);
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            told_truth(on, of),
        ) by {
            let ps = p->All_0;
            assert(ps.len() == parts.len());
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                hold[i],
            ) by {
                lemma_parts_taken(cols, of, i);
                lemma_reach_part(on, of, i);
                lemma_told_at(me, table, parts[i], made[i], on, w, at);
                assert(says(made[i].formal(), ps[i]));
            }
            lemma_all_tells(w, ps, at, hold);
        }
    }
}

/// `a OR b`: one part, as it is told.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_any_test(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Expr,
    parts: Seq<Expr>,
    made: Seq<Predicate>,
)
    requires
        of.says matches Says::Any(any) && any@ == parts,
        made.len() == parts.len(),
        forall|i: int| 0 <= i < parts.len() ==> test_said(me, table, parts[i], #[trigger] made[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(made, ps)),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) && told_covered(
            cols,
            of,
        ) implies true_when(w, r, at, told_truth(on, of)) by {
        let hold = Seq::new(parts.len(), |i: int| told_truth(on, parts[i]));
        assert forall|i: int| 0 <= i < hold.len() implies #[trigger] hold[i] == told_truth(
            on,
            parts[i],
        ) by {}
        lemma_hold_any(on, of, parts, hold);
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            told_truth(on, of),
        ) by {
            let ps = p->Any_0;
            assert(ps.len() == parts.len());
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                hold[i],
            ) by {
                lemma_parts_taken(cols, of, i);
                lemma_reach_part(on, of, i);
                lemma_told_at(me, table, parts[i], made[i], on, w, at);
                assert(says(made[i].formal(), ps[i]));
            }
            lemma_any_tells(w, ps, at, hold);
        }
    }
}

/// `NOT a`: what is not told of the part, which is settled first.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_not_test(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Expr,
    part: Expr,
    one: Predicate,
    settled: Predicate,
)
    requires
        of.says matches Says::Not(p) && *p == part,
        test_said(me, table, part, one),
        forall|q: means::Predicate| #[trigger]
            says(settled.formal(), q) ==> (q matches means::Predicate::Settle(s) && says(
                one.formal(),
                *s,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                settled.formal(),
                *q,
            )),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) && told_covered(
            cols,
            of,
        ) implies true_when(w, r, at, told_truth(on, of)) by {
        lemma_parts_taken(cols, of, 0);
        lemma_reach_parts(on, of);
        lemma_truth_not(on, of, part);
        assert(true_when(w, one, at, told_truth(on, part)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            told_truth(on, of),
        ) by {
            let q = *p->Not_0;
            let s = *q->Settle_0;
            assert(says(settled.formal(), q));
            assert(says(one.formal(), s));
            assert(tells(w, s, at, told_truth(on, part)));
            lemma_not_tells(w, s, at, told_truth(on, part));
        }
    }
}

/// What a test says is said of a lowering that differs in its flags alone.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_test_said_asked(
    me: Lowering,
    was: Lowering,
    table: Table,
    of: Expr,
    r: Predicate,
)
    requires
        me.elements() == was.elements(),
        forall|t: Table, on: On, w: World, at: Scope| #[trigger]
            me.fits(t, on, w, at) == was.fits(t, on, w, at),
        forall|on: On, w: World| #[trigger] me.timely(on, w) == was.timely(on, w),
        test_said(me, table, of, r),
    ensures
        test_said(was, table, of, r),
{
    let cols = table.layout(was.elements());
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(was, table, on, w, at) && told_reach(on, of) && told_covered(
            cols,
            of,
        ) implies true_when(w, r, at, told_truth(on, of)) by {
        assert(me.fits(table, on, w, at) == was.fits(table, on, w, at));
        assert(me.timely(on, w) == was.timely(on, w));
        assert(asked(me, table, on, w, at));
    }
}

/// What is said of a part by what it is asked of is said by what stays but for what is left
/// out.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_test_said_stays(
    me: Lowering,
    was: Lowering,
    table: Table,
    of: Expr,
    r: Predicate,
)
    requires
        me.stays_but_aside(was),
        test_said(me, table, of, r),
    ensures
        test_said(was, table, of, r),
{
    let cols = table.layout(was.elements());
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(was, table, on, w, at) && told_reach(on, of) && told_covered(
            cols,
            of,
        ) implies true_when(w, r, at, told_truth(on, of)) by {
        me.lemma_aside_fits(was, table, on, w, at);
        assert(asked(me, table, on, w, at));
        assert(table.layout(me.elements()) == cols);
    }
}

/// A condition at its place in the query is told as it was.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_test_said_at(
    me: Lowering,
    table: Table,
    of: Expr,
    bare: Predicate,
    r: Predicate,
)
    requires
        dressed(r.formal(), bare.formal()),
        test_said(me, table, of, bare),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) && told_covered(
            cols,
            of,
        ) implies true_when(w, r, at, told_truth(on, of)) by {
        assert(true_when(w, bare, at, told_truth(on, of)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            told_truth(on, of),
        ) by {
            lemma_dressed(r.formal(), bare.formal(), p);
        }
    }
}

/// Whether an expression is `AND`, `OR`, `XOR` or `NOT`.
pub(in crate::spl) open spec fn is_connective(of: Expr) -> bool {
    match of.says {
        Says::All(_) | Says::Any(_) | Says::Xor(..) | Says::Not(_) => true,
        _ => false,
    }
}

/// A connective as what is made: a condition, told as `test_said` says.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_made_test(me: Lowering, table: Table, of: Expr, r: Predicate)
    requires
        is_connective(of),
        test_said(me, table, of, r),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    reveal(told_condition);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_made(on, of).ty is Bool by {
        reveal(told_made);
    }
}

} // verus!
