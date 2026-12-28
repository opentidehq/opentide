//! The functions of lists that have code: `GREATEST`, `LEAST`, `MV_UNION`,
//! `MV_SORT` and `MV_SLICE`.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;

use super::expr::{Lower, Rank, Stands, pure, some_of_it, terms, uppercase, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{fits_64, gives_call, keeps};
#[cfg(verus_keep_ghost)]
use super::lists_proof::{
    Sliced, United, kept_if_some, lemma_above_none, lemma_listing, lemma_mv_slice, lemma_mv_union,
    lemma_no_count, nothing_if_empty,
};
use super::once::{Held, bound, held, held_one};
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_choose_one;
use super::value::{Ty, Val};
use crate::called::size;
#[cfg(verus_keep_ghost)]
use crate::called::how_many;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::told::{tells, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// `GREATEST` and `LEAST`: of all values of all arguments, where each is
    /// there.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, function@, args@, stands),
    )]
    pub(super) fn extreme(&mut self, function: &str, args: &[Expr], stands: Stands) -> Option<Val> {
        let given = self.values(args, stands);
        if given.is_empty() {
            return None;
        }
        let mut ty = given[0].ty;
        let mut rank = Rank::Own;
        let mut i = 0;
        while i < given.len() {
            if ty != given[i].ty {
                ty = ty.with(given[i].ty);
            }
            // The first of them that does not go by its own order.
            if matches!(rank, Rank::Own) && !given[i].literal() {
                rank = self.rank(&given[i]);
            }
            i += 1;
        }
        let (given, held) = held(given);
        let mut there = Vec::new();
        let mut boxed = Vec::new();
        let mut i = 0;
        while i < given.len() {
            there.push(Predicate::present(given[i].term.again()));
            boxed.push(given[i].term.again());
            i += 1;
        }
        let boxed = Term::boxed(pure(&uppercase(function), boxed));
        let all = Term::call("list_concat", terms(given));
        let sorted = Term::call("list_sort", vec![all]);
        let end = whole(if function == "least" { 0 } else { -1 });
        let of = Term::call("get", vec![sorted, end]);
        let of = Term::choose(vec![(Predicate::all(there), of)], None);
        Some(Val::one(bound(rank.choose(of, boxed), held), ty))
    }

    /// `MV_UNION`.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "mv_union"@, args@, stands),
    )]
    pub(super) fn mv_union(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        proof_decl! { let ghost before = *self; }
        let given = self.values(args, stands);
        if given.is_empty() {
            return None;
        }
        proof_decl! { let ghost first = given@; }
        let ty = given[0].ty;
        let (given, held) = held(given);
        let parts = terms_of(&given);
        proof_decl! {
            let ghost now = given@;
            let ghost listed = parts@;
        }
        let all = Term::call("list_concat", parts);
        proof! { lemma_listing(all, "list_concat"@, listed); }
        proof_decl! { let ghost joined = all; }
        let taken = vec![all];
        proof_decl! { let ghost by = taken@; }
        let distinct = Term::call("list_distinct", taken);
        proof! {
            lemma_listing(distinct, "list_distinct"@, by);
            assert(by =~= seq![joined]);
        }
        proof_decl! { let ghost different = distinct; }
        let body = some_here(distinct, ty).term;
        proof_decl! {
            let ghost made = body;
            let ghost kept = held@;
        }
        let term = bound(body, held);
        let r = Val {
            term,
            ty,
            one: false,
        };
        proof! {
            let t = United {
                given: first,
                now,
                held: kept,
                parts: listed,
                all: joined,
                distinct: different,
                body: made,
            };
            lemma_mv_union(before, args@, stands, t, r);
        }
        Some(r)
    }

    /// `MV_SORT`, up or, where the query says nothing else, not at all.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "mv_sort"@, args@, stands),
    )]
    pub(super) fn mv_sort(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.is_empty() || args.len() > 2 {
            return None;
        }
        if args.len() > 1 {
            match self.string(&args[1]) {
                Some(order) if is_ascending(&order) => {}
                _ => return None,
            }
        }
        let of = self.value(&args[0], stands);
        let rank = self.rank(&of);
        let (of, held) = held_one(&of);
        let sorted = Term::call("list_sort", vec![of.term.again()]);
        let boxed = Term::boxed(pure("MV_SORT", vec![of.term.again()]));
        let term = bound(rank.choose(sorted, boxed), held);
        Some(Val {
            term,
            ty: of.ty,
            one: of.one,
        })
    }

    /// `MV_SLICE` between two places the query writes, from the start.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(v) ==> gives_call(*old(self), v, "mv_slice"@, args@, stands),
    )]
    pub(super) fn mv_slice(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() < 2 || args.len() > 3 {
            return None;
        }
        proof_decl! { let ghost before = *self; }
        let from = self.value(&args[1], stands);
        let start = from.int()?;
        if args.len() < 3 {
            return None;
        }
        proof_decl! { let ghost second = *self; }
        let to = self.value(&args[2], stands);
        let end = to.int()?;
        if start < 0 || end < start {
            return None;
        }
        proof_decl! { let ghost third = *self; }
        let of = self.value(&args[0], stands);
        let more = end - start;
        let count = whole(if more == i64::MAX { more } else { more + 1 });
        proof_decl! {
            let ghost length = count;
            let ghost list = of;
        }
        let (of, held) = held_one(&of);
        proof_decl! { let ghost now = of; }
        let place = whole(start);
        proof_decl! { let ghost first = place; }
        let parts = vec![of.term, place, count];
        proof_decl! { let ghost taken = parts@; }
        let slice = Term::call("slice", parts);
        proof! {
            lemma_listing(slice, "slice"@, taken);
            assert(taken =~= seq![now.term, first, length]);
        }
        proof_decl! { let ghost sliced = slice; }
        let body = some_here(slice, of.ty).term;
        proof_decl! {
            let ghost made = body;
            let ghost kept = held@;
        }
        let term = bound(body, held);
        let r = Val {
            term,
            ty: of.ty,
            one: false,
        };
        proof! {
            let t = Sliced {
                second,
                third,
                from,
                to,
                list,
                now,
                held: kept,
                start: start as int,
                end: end as int,
                first,
                length,
                sliced,
                body: made,
            };
            lemma_mv_slice(before, args@, stands, t, r);
        }
        Some(r)
    }
}

/// A value, with what was held written around it.
fn rebound(of: Val, held: Held) -> Val {
    Val {
        term: bound(of.term, held),
        ty: of.ty,
        one: of.one,
    }
}

/// Whether an order is `ASC`.
fn is_ascending(order: &str) -> bool {
    order.eq_ignore_ascii_case("asc")
}

/// The terms of some values, each in turn.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|i: int| 0 <= i < of@.len() ==> (#[trigger] r@[i]).formal() == of@[i].term.formal(),
)]
fn terms_of(of: &[Val]) -> Vec<Term> {
    let mut terms: Vec<Term> = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= of@.len(),
                terms@.len() == i,
                forall|j: int|
                    0 <= j < i ==> (#[trigger] terms@[j]).formal() == of@[j].term.formal(),
            decreases of@.len() - i,
        )
    )]
    while i < of.len() {
        terms.push(of[i].term.again());
        i += 1;
    }
    terms
}

/// A list, or nothing where it is empty, at every place that reads the list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.ty == ty && !r.one,
        kept_if_some(of, r.term),
)]
fn some_here(of: Term, ty: Ty) -> Val {
    proof_decl! { let ghost list = of; }
    let again = of.again();
    proof_decl! { let ghost same = again; }
    let count = size(again);
    let zero = whole(0);
    proof_decl! {
        let ghost counted = count;
        let ghost none = zero;
    }
    let taken = vec![zero];
    proof_decl! { let ghost values = taken@; }
    let there = Predicate::test(count, Op::Gt, taken, Truth::False);
    proof_decl! { let ghost asked = there; }
    let cases = vec![(there, of)];
    proof_decl! { let ghost all = cases@; }
    let term = Term::choose(cases, None);
    proof! {
        assert(values =~= seq![none]);
        assert(all =~= seq![(asked, list)]);
        assert forall|w: World, at: Scope, items: Seq<Value>|
            fits_64(items.len() as int) && #[trigger] worth(w, list, at, Value::List(items))
            implies worth(w, term, at, nothing_if_empty(items)) by {
            assert(worth(w, same, at, Value::List(items)));
            assert(worth(w, counted, at, how_many(Value::List(items))));
            assert(how_many(Value::List(items)) == Value::Int(items.len() as int));
            assert forall|p: means::Predicate| #[trigger] says(asked.formal(), p) implies tells(
                w,
                p,
                at,
                items.len() > 0,
            ) by {
                lemma_above_none(w, at, asked, counted, none, items.len(), p);
            }
            lemma_choose_one(w, term, asked, list, at, items.len() > 0, Value::List(items));
        }
        assert forall|w: World, at: Scope| #[trigger] worth(w, list, at, Value::Missing)
            implies worth(w, term, at, Value::Missing) by {
            assert(worth(w, same, at, Value::Missing));
            assert(worth(w, counted, at, how_many(Value::Missing)));
            assert forall|p: means::Predicate| #[trigger] says(asked.formal(), p) implies tells(
                w,
                p,
                at,
                false,
            ) by {
                lemma_no_count(w, at, asked, counted, none, p);
            }
            lemma_choose_one(w, term, asked, list, at, false, Value::Missing);
        }
    }
    Val {
        term,
        ty,
        one: false,
    }
}
