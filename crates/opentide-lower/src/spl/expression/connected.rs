//! `AND`, `OR` and `NOT` of an expression as a condition: what each connective tells when
//! its parts are told.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::{test_said, truth};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, lemma_dressed, says};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::refused;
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

/// What an expression that is not refused has of its parts: none is refused.
pub(in crate::spl) proof fn lemma_parts_not_refused(cols: Layout, of: Expr, i: int)
    requires
        !refused(cols, of),
    ensures
        match of.says {
            Says::All(parts) => 0 <= i < parts@.len() ==> !refused(cols, parts@[i]),
            Says::Any(parts) => 0 <= i < parts@.len() ==> !refused(cols, parts@[i]),
            Says::Not(part) => !refused(cols, *part),
            _ => true,
        },
{
}

/// `a AND b`: each part, as it is told.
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
        forall|i: int|
            0 <= i < parts.len() ==> test_said(me, table, parts[i], #[trigger] made[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(made, ps)),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && !refused(cols, of) implies #[trigger] true_when(
        w,
        r,
        at,
        truth(on, of),
    ) by {
        let hold = Seq::new(parts.len(), |i: int| truth(on, parts[i]));
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == truth(on, of)) by {
            if truth(on, of) {
                assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
                    assert(truth(on, parts[i]));
                }
            } else {
                assert(!forall|i: int| 0 <= i < parts.len() ==> truth(on, parts[i]));
            }
        }
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            truth(on, of),
        ) by {
            let ps = p->All_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                hold[i],
            ) by {
                lemma_parts_not_refused(cols, of, i);
                assert(test_said(me, table, parts[i], made[i]));
                assert(true_when(w, made[i], at, hold[i]));
                assert(says(made[i].formal(), ps[i]));
            }
            lemma_all_tells(w, ps, at, hold);
        }
    }
}

/// `a OR b`: one part, as it is told.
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
        forall|i: int|
            0 <= i < parts.len() ==> test_said(me, table, parts[i], #[trigger] made[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(made, ps)),
    ensures
        test_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && !refused(cols, of) implies #[trigger] true_when(
        w,
        r,
        at,
        truth(on, of),
    ) by {
        let hold = Seq::new(parts.len(), |i: int| truth(on, parts[i]));
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == truth(on, of)) by {
            if exists|i: int| 0 <= i < hold.len() && hold[i] {
                let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                assert(truth(on, parts[i]));
            }
            if truth(on, of) {
                let i = choose|i: int| 0 <= i < parts.len() && #[trigger] truth(on, parts[i]);
                assert(hold[i]);
            }
        }
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            truth(on, of),
        ) by {
            let ps = p->Any_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                hold[i],
            ) by {
                lemma_parts_not_refused(cols, of, i);
                assert(test_said(me, table, parts[i], made[i]));
                assert(true_when(w, made[i], at, hold[i]));
                assert(says(made[i].formal(), ps[i]));
            }
            lemma_any_tells(w, ps, at, hold);
        }
    }
}

/// `NOT a`: what is not told of the part, which is settled first.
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
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && !refused(cols, of) implies #[trigger] true_when(
        w,
        r,
        at,
        truth(on, of),
    ) by {
        lemma_parts_not_refused(cols, of, 0);
        assert(true_when(w, one, at, truth(on, part)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            truth(on, of),
        ) by {
            let q = *p->Not_0;
            let s = *q->Settle_0;
            assert(says(settled.formal(), q));
            assert(says(one.formal(), s));
            assert(tells(w, s, at, truth(on, part)));
            lemma_not_tells(w, s, at, truth(on, part));
        }
    }
}

/// What is said of a part by what it is asked of is said by what stays but for what is left
/// out.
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
    assert forall|on: On, w: World, at: Scope|
        was.fits(table, on, w, at) && !refused(cols, of) implies #[trigger] true_when(
        w,
        r,
        at,
        truth(on, of),
    ) by {
        me.lemma_aside_fits(was, table, on, w, at);
        assert(me.fits(table, on, w, at));
        assert(table.layout(me.elements()) == cols);
    }
}

/// A condition at its place in the query is told as it was.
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
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && !refused(cols, of) implies #[trigger] true_when(
        w,
        r,
        at,
        truth(on, of),
    ) by {
        assert(true_when(w, bare, at, truth(on, of)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            truth(on, of),
        ) by {
            lemma_dressed(r.formal(), bare.formal(), p);
        }
    }
}

} // verus!
