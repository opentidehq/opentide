//! The functions of lists that have code: `GREATEST`, `LEAST`, `MV_UNION`,
//! `MV_SORT` and `MV_SLICE`.
//!
//! Verus: proved in #5242

use opentide_esql::reading::Expr;

use super::expr::{Lower, Rank, Stands, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{all_proved, fits_64, gives_call, keeps, mapping_of};
#[cfg(verus_keep_ghost)]
use super::lists_proof::{
    Furthest, Ordered, Sliced, United, all_are, asks_there, kept_if_some, lemma_above_none,
    lemma_choose_no_value, lemma_extreme, lemma_listing, lemma_mv_slice, lemma_mv_sort,
    lemma_mv_union, lemma_no_count, lemma_ranks_more, nothing_if_empty, ranks, typed_together,
};
use super::once::{bound, held, held_one};
use super::settled::settled;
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

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// `GREATEST` and `LEAST`: of all values of all arguments, where each is
    /// there.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            function@ == "greatest"@ || function@ == "least"@,
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, function@, args@, stands)),
            args@.len() > 0 ==> r is Some,
    )]
    pub(super) fn extreme(&mut self, function: &str, args: &[Expr], stands: Stands) -> Option<Val> {
        proof_decl! { let ghost before = *self; }
        let given = self.values(args, stands);
        if given.is_empty() {
            return None;
        }
        let ty = type_of_all(&given);
        let rank = self.first_ranked(&given);
        proof_decl! { let ghost first = given@; }
        let (given, held) = held(given);
        let there = presents(&given);
        let least = function == "least";
        let parts = terms_of(&given);
        let asked = terms_of(&given);
        proof_decl! {
            let ghost now = given@;
            let ghost checks = there@;
            let ghost listed = parts@;
            let ghost boxed_over = asked@;
        }
        let boxed = crate::index::pure(if least { "LEAST" } else { "GREATEST" }, asked);
        let all = Term::call("list_concat", parts);
        proof! { lemma_listing(all, "list_concat"@, listed); }
        proof_decl! { let ghost joined = all; }
        let taken = vec![all];
        proof_decl! { let ghost by = taken@; }
        let sorted = Term::call("list_sort", taken);
        proof! {
            lemma_listing(sorted, "list_sort"@, by);
            assert(by =~= seq![joined]);
        }
        proof_decl! { let ghost in_order = sorted; }
        let end = whole(if least { 0 } else { -1 });
        proof_decl! { let ghost place = end; }
        let taken = vec![sorted, end];
        proof_decl! { let ghost at = taken@; }
        let of = Term::call("get", taken);
        proof! {
            lemma_listing(of, "get"@, at);
            assert(at =~= seq![in_order, place]);
        }
        proof_decl! { let ghost picked = of; }
        let every = Predicate::all(there);
        proof_decl! { let ghost asked_all = every; }
        let cases = vec![(every, of)];
        proof_decl! { let ghost all_cases = cases@; }
        let of = Term::choose(cases, None);
        proof! {
            assert(all_cases =~= seq![(asked_all, picked)]);
            lemma_choose_no_value(of);
        }
        proof_decl! {
            let ghost own = of;
            let ghost other = boxed;
            let ghost how = rank;
        }
        let chosen = match rank {
            Rank::Own => of,
            Rank::Other => boxed,
            Rank::Open(why) => Term::open(&why, of, boxed),
        };
        proof_decl! {
            let ghost made = chosen;
            let ghost kept = held@;
        }
        let term = bound(chosen, held);
        let r = Val::one(term, ty);
        proof! {
            let t = Furthest {
                given: first,
                now,
                held: kept,
                checks,
                parts: listed,
                asked: boxed_over,
                all: joined,
                sorted: in_order,
                place,
                picked,
                every: asked_all,
                own,
                boxed: other,
                how,
                body: made,
            };
            if all_proved(args@) { lemma_extreme(before, function@, args@, stands, t, r); }
        }
        Some(r)
    }

    /// How the values of the first of some that does not go by its own order
    /// are ranked.
    #[verus_spec(r =>
        ensures
            ranks(r, of@),
    )]
    fn first_ranked(&self, of: &[Val]) -> Rank {
        let mut rank = Rank::Own;
        let mut i = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= of@.len(),
                    ranks(rank, of@.take(i as int)),
                decreases of@.len() - i,
            )
        )]
        while i < of.len() {
            proof_decl! { let ghost before = rank; }
            if matches!(rank, Rank::Own) {
                rank = self.ranked(&of[i]);
            }
            proof! { lemma_ranks_more(before, rank, of@, i as int); }
            i += 1;
        }
        proof! { assert(of@.take(of@.len() as int) =~= of@); }
        rank
    }

    /// `MV_UNION`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "mv_union"@, args@, stands)),
            args@.len() > 0 ==> r is Some,
    )]
    pub(super) fn mv_union(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        proof_decl! { let ghost before = *self; }
        let given = self.values(args, stands);
        if given.is_empty() {
            return None;
        }
        proof_decl! { let ghost first = given@; }
        // That of the first argument that has one: `MV_UNION(null, d)` of a `double` is one.
        let ty = if matches!(given[0].ty, Ty::Null) && given.len() > 1 {
            given[1].ty
        } else {
            given[0].ty
        };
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
        let body = settled(distinct, false);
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
            if all_proved(args@) { lemma_mv_union(before, args@, stands, t, r); }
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
    pub(super) fn ranked(&self, of: &Val) -> Rank {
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
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "mv_sort"@, args@, stands)),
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
        proof! { lemma_listing(sorted, "list_sort"@, taken); }
        proof_decl! { let ghost listed = sorted; }
        let sorted = settled(sorted, of.one);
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
                sorted: listed,
                own,
                boxed: other,
                why: why_open,
                body: made,
            };
            assert(seq![now][0].ty == seq![list][0].ty);
            if all_proved(args@) { lemma_mv_sort(before, args@, stands, t, taken, asked, r); }
        }
        Some(r)
    }

    /// `MV_SLICE` between two places the query writes, from the start.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, "mv_slice"@, args@, stands)),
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
        let body = settled(slice, false);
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
            if all_proved(args@) { lemma_mv_slice(before, args@, stands, t, r); }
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
pub(super) fn some_here(of: Term, ty: Ty) -> Val {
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

/// The type of some values together.
#[verus_verify]
#[verus_spec(r =>
    requires
        of@.len() > 0,
    ensures
        typed_together(r, of@),
)]
fn type_of_all(of: &[Val]) -> Ty {
    let mut ty = of[0].ty;
    let mut i = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= of@.len(),
                of@.len() > 0,
                forall|f: Ty| #[trigger]
                    all_are(of@, f) ==> (ty is Null || ty == f) && forall|j: int|
                        0 <= j < i && !((#[trigger] of@[j]).ty is Null) ==> ty == f,
            decreases of@.len() - i,
        )
    )]
    while i < of.len() {
        proof_decl! { let ghost before = ty; }
        if !same_type(ty, of[i].ty) {
            ty = ty.with(of[i].ty);
        }
        proof! {
            assert forall|f: Ty| #[trigger] all_are(of@, f) implies (ty is Null || ty == f)
                && forall|j: int|
                0 <= j < i + 1 && !((#[trigger] of@[j]).ty is Null) ==> ty == f by {
                assert(of@[i as int].ty is Null || of@[i as int].ty == f);
                assert(before is Null || before == f);
            }
        }
        i += 1;
    }
    ty
}

/// Whether two types are one.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (a == b),
)]
pub(super) fn same_type(a: Ty, b: Ty) -> bool {
    match a {
        Ty::Unknown => matches!(b, Ty::Unknown),
        Ty::Null => matches!(b, Ty::Null),
        Ty::Bool => matches!(b, Ty::Bool),
        Ty::Int => matches!(b, Ty::Int),
        Ty::Long => matches!(b, Ty::Long),
        Ty::Double => matches!(b, Ty::Double),
        Ty::Text => matches!(b, Ty::Text),
        Ty::Time => matches!(b, Ty::Time),
        Ty::Span => matches!(b, Ty::Span),
        Ty::Ip => matches!(b, Ty::Ip),
        Ty::Version => matches!(b, Ty::Version),
        Ty::Vector => matches!(b, Ty::Vector),
        Ty::Summary => matches!(b, Ty::Summary),
        Ty::Other => matches!(b, Ty::Other),
    }
}

/// Whether each of some values is there.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|i: int| 0 <= i < of@.len() ==> asks_there(#[trigger] r@[i], of@[i].term),
)]
fn presents(of: &[Val]) -> Vec<Predicate> {
    let mut there: Vec<Predicate> = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= of@.len(),
                there@.len() == i,
                forall|j: int| 0 <= j < i ==> asks_there(#[trigger] there@[j], of@[j].term),
            decreases of@.len() - i,
        )
    )]
    while i < of.len() {
        there.push(Predicate::present(of[i].term.again()));
        i += 1;
    }
    there
}
