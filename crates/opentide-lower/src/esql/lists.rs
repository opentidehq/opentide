//! The functions of lists that have code: `GREATEST`, `LEAST`, `MV_UNION`,
//! `MV_SORT` and `MV_SLICE`.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;

use super::expr::{Lower, Rank, Stands, pure, terms, uppercase, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{fits_64, gives_call, keeps, mapping_of};
#[cfg(verus_keep_ghost)]
use super::lists_proof::{
    Ordered, Sliced, United, kept_if_some, lemma_above_none, lemma_listing, lemma_mv_slice,
    lemma_mv_sort, lemma_mv_union, lemma_no_count, nothing_if_empty,
};
use super::once::{bound, held, held_one};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{lemma_choose_one, lemma_no_column};
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::how_many;
use crate::called::size;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::under;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::told::{tells, worth};
use crate::words::Truth;
use opentide_mir::{Json, Kind as Is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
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

    /// How the values of a column are ranked, as [`Lower::rank`] has it.
    #[verus_spec(r =>
        ensures
            match r {
                Rank::Own => !(of.ty is Ip) && !(of.ty is Version) && !(of.ty is Unknown),
                Rank::Other => of.ty is Ip || of.ty is Version,
                Rank::Open(why) => of.ty is Unknown && why.name() == mapping_of(*of),
            },
    )]
    fn ranked(&self, of: &Val) -> Rank {
        match of.ty {
            Ty::Ip | Ty::Version => Rank::Other,
            Ty::Unknown => {
                let mut why = self.s.profile().unknown("mapping");
                let mut id = String::new();
                id.append("esql:mapping");
                if let Some(Json {
                    kind: Is::Str(column),
                    ..
                }) = under(of.term.draft(), "field")
                {
                    proof! { reveal_strlit("esql:mapping:"); reveal_strlit("esql:mapping"); reveal_strlit(":"); }
                    id.append(":");
                    id.append(column.as_str());
                    proof! { assert(id@ =~= "esql:mapping:"@ + column@); }
                }
                why.id = id;
                Rank::Open(why)
            }
            _ => Rank::Own,
        }
    }

    /// `MV_SORT`, up or, where the query says nothing else, not at all.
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
        proof_decl! { let ghost before = *self; }
        let of = self.value(&args[0], stands);
        let rank = self.ranked(&of);
        proof_decl! { let ghost list = of; }
        let (of, held) = held_one(&of);
        proof_decl! { let ghost now = of; }
        let parts = vec![of.term.again()];
        proof_decl! { let ghost taken = parts@; }
        let sorted = Term::call("list_sort", parts);
        proof! {
            lemma_listing(sorted, "list_sort"@, taken);
            lemma_no_column(sorted.formal(), "list_sort"@, each(taken));
        }
        let given = vec![of.term.again()];
        proof_decl! { let ghost asked = given@; }
        let boxed = crate::index::pure("MV_SORT", given);
        proof_decl! {
            let ghost own = sorted;
            let ghost other = boxed;
            let ghost why_open: Option<Unknown> = None;
        }
        let chosen = match rank {
            Rank::Own => sorted,
            Rank::Other => boxed,
            Rank::Open(why) => {
                proof! { why_open = Some(why); }
                Term::open(&why, sorted, boxed)
            }
        };
        proof_decl! {
            let ghost made = chosen;
            let ghost kept = held@;
        }
        let term = bound(chosen, held);
        let r = Val {
            term,
            ty: of.ty,
            one: of.one,
        };
        proof! {
            let t = Ordered {
                list,
                now,
                held: kept,
                sorted: own,
                boxed: other,
                why: why_open,
                body: made,
            };
            assert(seq![now][0].ty == seq![list][0].ty);
            lemma_mv_sort(before, args@, stands, t, taken, asked, r);
        }
        Some(r)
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

/// Whether an order is `ASC`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> fold(Case::Ascii, order@) == "asc"@,
)]
fn is_ascending(order: &str) -> bool {
    if order.unicode_len() != 3 {
        return false;
    }
    let is = matches!(order.get_char(0), 'a' | 'A')
        && matches!(order.get_char(1), 's' | 'S')
        && matches!(order.get_char(2), 'c' | 'C');
    proof! {
        reveal_strlit("asc");
        if is {
            assert(fold(Case::Ascii, order@) =~= "asc"@);
        }
    }
    is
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
