//! `n=count(), arg_max(t, *) by k`: a `window` of the other aggregates over each group, one row
//! of each group kept, then the columns as Kusto has them (#5243). What the proof is said of is
//! in `kql::picked::beside`.
//!
//! Verus: proved in #6100

#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{saids_of, what_asks};
use vstd::prelude::*;

use super::asks::{More, Which, after_of, completed, gives_type, plainly_made, read_by, suits};
use super::grouped::aggregate_of;
#[cfg(verus_keep_ghost)]
use super::less;
use super::picked::{differ, is_picked, reordered, said};
#[cfg(verus_keep_ghost)]
use super::picked::{is_keep_of, is_only, is_row_of, names_of, order_said, per_of, picked_values};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Choice, Frame, From, Keys, Limit, Order, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{item_value, values_in};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{
    Made, aggregate_name, all_differ, all_suit, are_aggs, ends_one, ends_so, is_agg, is_base,
    lemma_ends_with, lemma_ends_without, lemma_is_agg, lemma_one_more_call, made_ty, made_type,
    reads_from, rest_made, said as asked_of, suits_made, walks_calls,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found;
#[cfg(verus_keep_ghost)]
use crate::kql::narrowed::read;
#[cfg(verus_keep_ghost)]
use crate::kql::picked::beside::{
    Walked, beside_columns, can_pick_beside, is_completed, is_walked_beside, is_window_of,
    lemma_picks_unnamed, makes_beside, names_beside, other_names, others_of, picking_at,
    picks_beside, the_pick, typed_of,
};
#[cfg(verus_keep_ghost)]
use crate::kql::picked::{
    Shown, few_of, greatest_of, named_in, pick_of, picked_by, picked_columns, picks_rows, shown_of,
};
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::tree::Expr;
use crate::kql::tree::{Item, Stage};
use crate::kql::types::{Columns, Table, Type, type_in};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, put_in};
use crate::words::{Dir, MissingKey, Place};

/// The one aggregate that is not one a `group` takes, where there is one and no more.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> p < aggs@.len() && aggregate_name(aggs@[p as int]) is None
            && forall|k: int| 0 <= k < aggs@.len() && k != p ==> aggregate_name(#[trigger] aggs@[k]) is Some,
        r is None ==> !exists|p: int| 0 <= p < aggs@.len() && #[trigger] aggregate_name(aggs@[p]) is None
            && forall|k: int| 0 <= k < aggs@.len() && k != p ==> aggregate_name(#[trigger] aggs@[k]) is Some,
)]
fn lone(aggs: &[Item]) -> Option<usize> {
    let mut at: Option<usize> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            at matches Some(p) ==> p < i && aggregate_name(aggs@[p as int]) is None,
            forall|k: int| 0 <= k < i && Some(k as usize) != at ==> aggregate_name(#[trigger] aggs@[k]) is Some,
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        if aggregate_of(&aggs[i]).is_none() {
            if at.is_some() {
                proof! {
                    let a = at->0 as int;
                    assert(aggregate_name(aggs@[a]) is None && aggregate_name(aggs@[i as int]) is None);
                }
                return None;
            }
            at = Some(i);
        }
        i += 1;
    }
    at
}

/// The columns of the other aggregates, by their names.
#[verus_spec(r =>
    requires
        at < aggs@.len(),
        forall|k: int| 0 <= k < aggs@.len() && k != at ==> aggregate_name(#[trigger] aggs@[k]) is Some,
    ensures
        r@.len() == aggs@.remove(at as int).len(),
        forall|k: int| 0 <= k < r@.len() ==> Some((#[trigger] r@[k])@) == aggregate_name(aggs@.remove(at as int)[k]),
)]
fn names_of_others(aggs: &[Item], at: usize) -> Vec<String> {
    proof_decl! { let ghost others = aggs@.remove(at as int); }
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            at < aggs@.len(),
            others == aggs@.remove(at as int),
            forall|k: int| 0 <= k < aggs@.len() && k != at ==> aggregate_name(#[trigger] aggs@[k]) is Some,
            out@.len() == if i <= at { i as int } else { i - 1 },
            forall|k: int| 0 <= k < out@.len() ==> Some((#[trigger] out@[k])@) == aggregate_name(others[k]),
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        if i != at {
            proof! {
                assert(aggregate_name(aggs@[i as int]) is Some);
                assert(others[out@.len() as int] == aggs@[i as int]);
            }
            if let Some((name, _)) = aggregate_of(&aggs[i]) {
                out.push(name);
            }
        }
        i += 1;
    }
    out
}

verus! {

/// Where the one that picks is, with what is asked of the names.
proof fn lemma_picking_at(aggs: Seq<Item>, p: int)
    requires
        0 <= p < aggs.len(),
        pick_of(aggs[p]) is Some,
        forall|k: int| 0 <= k < aggs.len() && k != p ==> aggregate_name(#[trigger] aggs[k]) is Some,
    ensures
        picking_at(aggs) == p,
        forall|k: int| 0 <= k < aggs.len() && k != p ==> pick_of(#[trigger] aggs[k]) is None,
{
    assert forall|k: int| 0 <= k < aggs.len() && k != p implies pick_of(
        #[trigger] aggs[k],
    ) is None by {
        if pick_of(aggs[k]) is Some {
            lemma_picks_unnamed(aggs[k]);
        }
    }
}

} // verus!
/// Whether the walk here takes such a `summarize` of this table.
#[verus_spec(r =>
    ensures
        r == (picks_beside(keys@, aggs@)
            && can_pick_beside(table.open, known(table.columns@), keys@, aggs@)),
)]
pub(super) fn is_picked_beside(table: &Table, keys: &[Item], aggs: &[Item]) -> bool {
    proof! {
        if picks_beside(keys@, aggs@) {
            let p = picking_at(aggs@);
            lemma_picks_unnamed(aggs@[p]);
        }
    }
    if aggs.len() < 2 {
        return false;
    }
    let Some(at) = lone(aggs) else {
        return false;
    };
    proof! {
        if picks_beside(keys@, aggs@) {
            let p = picking_at(aggs@);
            assert(aggregate_name(aggs@[p]) is None);
            assert(p == at);
        }
    }
    proof! { assert(at < aggs.len()); }
    let one = vstd::slice::slice_subrange(aggs, at, at + 1);
    proof! {
        assert(one@ =~= seq![aggs@[at as int]]);
        if pick_of(aggs@[at as int]) is Some {
            lemma_picking_at(aggs@, at as int);
        }
    }
    let Some((_, _, mut by, _, _)) = said(keys, one) else {
        proof! {
            if picks_beside(keys@, aggs@) {
                assert(pick_of(one@[0]) is Some);
            }
        }
        return false;
    };
    proof! {
        assert(one@ =~= the_pick(aggs@));
        assert(by@.map_values(|s: String| s@) =~= names_of(by@));
    }
    let others = names_of_others(aggs, at);
    proof_decl! {
        let ghost few = by@.map_values(|s: String| s@);
        let ghost more = other_names(aggs@);
    }
    proof! {
        assert(others@.map_values(|s: String| s@) =~= more);
    }
    if !is_picked(table, keys, one) {
        proof! {
            if picks_beside(keys@, aggs@) {
                let first = picked_by(keys@, one@) + named_in(shown_of(one@));
                assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i] != #[trigger] first[j] by {
                    assert(names_beside(keys@, aggs@)[i] == first[i]);
                    assert(names_beside(keys@, aggs@)[j] == first[j]);
                }
                assert(picks_rows(keys@, one@));
            }
        }
        return false;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= others@.len(),
            more == other_names(aggs@),
            others@.map_values(|s: String| s@) == more,
            by@.map_values(|s: String| s@) == few + more.take(n as int),
            forall|j: int| 0 <= j < n ==> found(known(table.columns@), #[trigger] more[j]) is None,
        decreases others@.len() - n,
    ))]
    while n < others.len() {
        proof! { assert(more[n as int] == others@[n as int]@); }
        if type_in(&table.columns, &others[n]).is_some() {
            return false;
        }
        proof_decl! { let ghost before = by@; }
        by.push(others[n].clone());
        proof! {
            assert(by@.map_values(|s: String| s@) =~= before.map_values(|s: String| s@).push(more[n as int]));
            assert(more.take(n + 1) =~= more.take(n as int).push(more[n as int]));
        }
        n += 1;
    }
    proof! {
        assert(more.take(n as int) =~= more);
        assert(by@.map_values(|s: String| s@) =~= names_beside(keys@, aggs@));
    }
    differ(&by)
}

/// The columns picked, with those of the other aggregates put in: after the first `keys`, the
/// first `at` of them, and the rest at the end.
#[verus_spec(r =>
    requires
        keys <= picked@.len(),
        at <= others@.len(),
    ensures
        known(r@) == known(picked@).take(keys as int) + known(others@).take(at as int)
            + known(picked@).skip(keys as int) + known(others@).skip(at as int),
)]
fn spliced(
    picked: &[(String, Type)],
    keys: usize,
    others: &[(String, Type)],
    at: usize,
) -> Columns {
    let mut out: Columns = Vec::new();
    proof_decl! { let ghost (a, b) = (known(picked@), known(others@)); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys, keys <= picked@.len(), a == known(picked@),
            known(out@) == a.take(i as int),
        decreases keys - i,
    ))]
    while i < keys {
        proof_decl! { let ghost was = known(out@); }
        out.push((picked[i].0.clone(), picked[i].1));
        proof! {
            assert(known(out@) =~= was.push(a[i as int]));
            assert(a.take(i + 1) =~= a.take(i as int).push(a[i as int]));
        }
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= at, at <= others@.len(), b == known(others@),
            known(out@) == a.take(keys as int) + b.take(j as int),
        decreases at - j,
    ))]
    while j < at {
        proof_decl! { let ghost was = known(out@); }
        out.push((others[j].0.clone(), others[j].1));
        proof! {
            assert(known(out@) =~= was.push(b[j as int]));
            assert(b.take(j + 1) =~= b.take(j as int).push(b[j as int]));
        }
        j += 1;
    }
    let mut i = keys;
    proof! { assert(a.subrange(keys as int, i as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            keys <= i <= picked@.len(), a == known(picked@),
            known(out@) == a.take(keys as int) + b.take(at as int) + a.subrange(keys as int, i as int),
        decreases picked@.len() - i,
    ))]
    while i < picked.len() {
        proof_decl! { let ghost was = known(out@); }
        out.push((picked[i].0.clone(), picked[i].1));
        proof! {
            assert(known(out@) =~= was.push(a[i as int]));
            assert(a.subrange(keys as int, i + 1) =~= a.subrange(keys as int, i as int).push(a[i as int]));
        }
        i += 1;
    }
    proof! { assert(a.subrange(keys as int, i as int) =~= a.skip(keys as int)); }
    let mut j = at;
    proof! { assert(b.subrange(at as int, j as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= j <= others@.len(), b == known(others@), keys <= picked@.len(), a == known(picked@),
            known(out@) == a.take(keys as int) + b.take(at as int) + a.skip(keys as int) + b.subrange(at as int, j as int),
        decreases others@.len() - j,
    ))]
    while j < others.len() {
        proof_decl! { let ghost was = known(out@); }
        out.push((others[j].0.clone(), others[j].1));
        proof! {
            assert(known(out@) =~= was.push(b[j as int]));
            assert(b.subrange(at as int, j + 1) =~= b.subrange(at as int, j as int).push(b[j as int]));
        }
        j += 1;
    }
    proof! { assert(b.subrange(at as int, j as int) =~= b.skip(at as int)); }
    out
}

/// The names of some columns.
#[verus_spec(r =>
    ensures
        r@.map_values(|s: String| s@) == known(columns@).map_values(|c: (Seq<char>, Type)| c.0),
)]
fn listed(columns: &[(String, Type)]) -> Vec<String> {
    proof_decl! { let ghost all = known(columns@).map_values(|c: (Seq<char>, Type)| c.0); }
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            all == known(columns@).map_values(|c: (Seq<char>, Type)| c.0),
            out@.map_values(|s: String| s@) == all.take(i as int),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost was = out@; }
        out.push(columns[i].0.clone());
        proof! {
            assert(all[i as int] == columns@[i as int].0@);
            assert(out@.map_values(|s: String| s@) =~= was.map_values(|s: String| s@).push(all[i as int]));
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// The same terms once more.
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|i: int| 0 <= i < of@.len() ==> (#[trigger] r@[i]).formal() == of@[i].formal(),
)]
fn once_more(of: &[Term]) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]).formal() == of@[j].formal(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i].again());
        i += 1;
    }
    out
}

#[verus_verify]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::elidable_lifetime_names, reason = "only the contract names it")
)]
impl<'a> Kql<'a> {
    /// A row of each group as it is, with what the other aggregates say of the group.
    #[verus_spec(r =>
        requires
            of.is matches crate::kql::tree::Does::Summarize(some, by) && some@ == aggs@ && by@ == keys@,
            picks_beside(keys@, aggs@),
            can_pick_beside(table.open, known(table.columns@), keys@, aggs@),
        ensures
            exists|walked: Walked<'a>|
                #[trigger] is_walked_beside(*old(self), table, *final(self), r, keys@, aggs@, walked),
        decreases *of, 5nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads the stage")
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one stage: its walk, its aggregates, its columns and its proof"
    )]
    #[expect(
        clippy::manual_map,
        reason = "a proof reads no closure that changes what it takes"
    )]
    pub(super) fn picks_beside_rows(
        &mut self,
        table: Table,
        keys: &[Item],
        aggs: &[Item],
        of: &Stage,
    ) -> Table {
        proof_decl! {
            let ghost was = table;
            let ghost p = picking_at(aggs@);
        }
        proof! { lemma_picks_unnamed(aggs@[p]); }
        let Some(at) = lone(aggs) else {
            proof! {
                assert(aggregate_name(aggs@[p]) is None);
                assert(false);
            }
            return table;
        };
        proof! {
            assert(aggregate_name(aggs@[p]) is None);
            assert(p == at);
        }
        proof! { assert(at < aggs.len()); }
        let one = vstd::slice::slice_subrange(aggs, at, at + 1);
        proof! {
            assert(one@ =~= the_pick(aggs@));
            let first = picked_by(keys@, one@) + named_in(shown_of(one@));
            assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i] != #[trigger] first[j] by {
                assert(names_beside(keys@, aggs@)[i] == first[i]);
                assert(names_beside(keys@, aggs@)[j] == first[j]);
            }
            assert(picks_rows(keys@, one@));
        }
        let Some((greatest, values, by, star, ordered)) = said(keys, one) else {
            proof! { assert(false); }
            return table;
        };
        proof_decl! {
            let ghost pick = the_pick(aggs@);
            let ghost others = others_of(aggs@);
            let ghost names = other_names(aggs@);
            let ghost all = picked_values(keys@, pick);
        }
        let mut row = Row::of(&table);
        proof_decl! {
            let ghost row0 = row;
            let ghost mut made: Seq<(Term, Type)> = Seq::empty();
        }
        let mut per: Vec<Term> = Vec::new();
        let mut i = 0;
        proof! {
            assert(walks_terms(*self, row0, *self, row, all.take(0), made));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                less::are_items_of(keys@, *of),
                less::are_items_of(aggs@, *of),
                picks_beside(keys@, aggs@),
                pick == the_pick(aggs@),
                i <= values@.len(),
                all == picked_values(keys@, pick),
                all == values@.map_values(|e: &Expr| *e),
                per@.len() == i,
                made.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] per@[j] == made[j].0,
                walks_terms(*old(self), row0, *self, row, all.take(i as int), made),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            proof_decl! { let ghost (k1, row1, sofar) = (*self, row, made); }
            proof! {
                assert(all[i as int] == *values@[i as int]);
                less::lemma_picked_less(*of, keys@, aggs@, picking_at(aggs@), i as int);
            }
            let (term, ty) = self.term(values[i], &mut row);
            proof! {
                assert(all[i as int] == *values@[i as int]);
                lemma_one_more_term(*old(self), row0, k1, row1, *self, row, all, i as int, sofar, (term, ty));
                made = sofar.push((term, ty));
            }
            per.push(term);
            i += 1;
        }
        proof! {
            assert(all.take(i as int) =~= all);
            assert(per@.len() == keys@.len() + (if ordered { 1int } else { 0 }));
        }
        proof_decl! { let ghost row1 = row; }
        let x = if ordered { per.pop() } else { None };
        proof! {
            assert(ordered ==> x is Some);
            assert(per@ =~= per_of(made, shown_of(pick)));
        }
        // What the other aggregates ask is walked apart.
        let mut row = Row::of(&table);
        proof_decl! {
            let ghost mid = *self;
            let ghost rowb = row;
            let ghost mut calls: Seq<Made> = Seq::empty();
            let ghost plain = was.order@.len() == 0;
        }
        proof! {
            assert(walks_calls(mid, rowb, *self, row, saids_of(values_in(others)).take(0), calls));
        }
        let mut each_of: Vec<Aggregate> = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut more = More::none();
        proof_decl! { let ghost mut picked: Seq<int> = Seq::empty(); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                less::are_items_of(aggs@, *of),
                n <= aggs@.len(),
                at < aggs@.len(),
                p == at,
                others == aggs@.remove(p),
                others == others_of(aggs@),
                names == other_names(aggs@),
                forall|k: int| 0 <= k < aggs@.len() && k != p ==> aggregate_name(#[trigger] aggs@[k]) is Some,
                plain == (was.order@.len() == 0),
                table == was,
                each_of@.len() == if n <= at { n as int } else { n - 1 },
                calls.len() == each_of@.len(),
                columns@.len() == each_of@.len(),
                walks_calls(mid, rowb, *self, row, saids_of(values_in(others)).take(calls.len() as int), calls),
                plain && (forall|j: int| 0 <= j < calls.len() ==> suits_made(#[trigger] calls[j], what_asks(item_value(others[j])))) ==> ends_so(more.set@, picked, names, calls, saids_of(values_in(others)).take(calls.len() as int)),
                forall|j: int| 0 <= j < calls.len() && plain && suits_made(#[trigger] calls[j], what_asks(item_value(others[j]))) ==> is_agg(each_of@[j].formal(), names[j], what_asks(item_value(others[j])), calls[j]),
                forall|j: int| 0 <= j < columns@.len() ==> (#[trigger] columns@[j]).0@ == names[j],
                forall|j: int| 0 <= j < calls.len() && plain && suits_made(#[trigger] calls[j], what_asks(item_value(others[j]))) ==> columns@[j].1 == made_type(calls[j], what_asks(item_value(others[j]))),
            decreases aggs@.len() - n,
        ))]
        while n < aggs.len() {
            if n == at {
                n += 1;
                continue;
            }
            proof_decl! { let ghost c = each_of@.len() as int; }
            proof! {
                assert(aggregate_name(aggs@[n as int]) is Some);
                assert(others[c] == aggs@[n as int]);
            }
            if let Some((name, asks)) = aggregate_of(&aggs[n]) {
                proof_decl! {
                    let ghost (k1, row1b, sofar) = (*self, row, calls);
                    let ghost mut one_made = Made { meets: None, value: None };
                }
                proof! {
                    assert(names[c] == name@);
                    assert(values_in(others)[c] == item_value(others[c]));
                    less::lemma_item_less(*of, aggs@, n as int);
                    less::lemma_asks_less(item_value(aggs@[n as int]));
                }
                let meets = match asks.test {
                    Some(test) => Some(self.test(test, &mut row)),
                    None => None,
                };
                proof_decl! { let ghost (km, rowm) = (*self, row); }
                let value = match asks.value {
                    Some(value) => Some(self.term(value, &mut row)),
                    None => None,
                };
                proof! {
                    one_made = Made { meets, value };
                    lemma_one_more_call(mid, rowb, k1, row1b, km, rowm, *self, row, saids_of(values_in(others)), c, sofar, one_made);
                    calls = sofar.push(one_made);
                }
                let ty = match &value {
                    Some((_, ty)) => *ty,
                    None => Type::Unknown,
                };
                proof_decl! {
                    let ghost mut from: Option<Term> = None;
                    let ghost (set0, picked0) = (more.set@, picked);
                }
                let gathers = matches!(asks.which, Which::List | Which::Set);
                let (agg, ty) = if suits(asks.which, ty) && (table.order.is_empty() || !gathers) {
                    let of = read_by(asks.which, value);
                    proof_decl! { let ghost read = of; }
                    let agg = plainly_made(
                        asks.which,
                        &name,
                        ty,
                        of,
                        (asks.most, asks.stated),
                        asks.percent,
                    );
                    proof! { from = read; }
                    if gathers {
                        // Its elements are read as one value each.
                        if ty.is_loose() {
                            more.top.push(name.clone());
                        }
                        more.lists.push(name.clone());
                    }
                    let place = (self.s.place(asks.call.at), self.s.via());
                    if let Some(term) = after_of(asks.which, ty, &name, place) {
                        more.set.push((name.clone(), term));
                    }
                    (agg, gives_type(asks.which, ty))
                } else {
                    more.shaped(
                        (self.s.followed(), self.s.place(asks.call.at), self.s.via()),
                        &asks,
                        &name,
                        value,
                        &table.order,
                    )
                };
                proof_decl! { let ghost base = agg.formal(); }
                let agg = match meets {
                    Some(meets) => agg.only(meets),
                    None => agg,
                };
                proof_decl! { let ghost dressed_of = agg.formal(); }
                let agg = agg.at(self.s.place(asks.call.at), self.s.via());
                proof! {
                    let e = item_value(others[c]);
                    assert(asked_of(e) == Some(asks.said()));
                    assert forall|j: int| 0 <= j < c implies calls[j] == #[trigger] sofar[j] by {}
                    assert(calls[c] == one_made);
                    if plain && suits_made(one_made, what_asks(item_value(others[c]))) {
                        assert(reads_from(asks.which, one_made, from));
                        assert(is_base(base, name@, asks.which, made_ty(one_made), from, asks.said().most));
                        assert(dressed(agg.formal(), dressed_of));
                        if let Some(meets) = one_made.meets {
                            assert(put_in(base, "where"@, meets.formal(), dressed_of));
                        } else {
                            assert(base == dressed_of);
                        }
                        lemma_is_agg(base, dressed_of, agg.formal(), name@, what_asks(e), one_made, from);
                    }
                    if forall|j: int| 0 <= j < c + 1 ==> suits_made(#[trigger] calls[j], what_asks(item_value(others[j]))) {
                        assert forall|j: int| 0 <= j < c implies suits_made(#[trigger] sofar[j], what_asks(item_value(others[j]))) by {
                            assert(calls[j] == sofar[j]);
                        }
                        assert(suits_made(calls[c], what_asks(item_value(others[c]))));
                        if plain {
                            if rest_made(one_made, what_asks(item_value(others[c]))) is Some {
                                let last = more.set@.last();
                                assert(more.set@ == set0.push(last));
                                assert(ends_one(last, name@, one_made, what_asks(item_value(others[c]))));
                                picked = picked0.push(c);
                                lemma_ends_with(set0, picked0, names, sofar, saids_of(values_in(others)), c, one_made, last);
                            } else {
                                assert(more.set@ == set0);
                                lemma_ends_without(set0, picked0, names, sofar, saids_of(values_in(others)), c, one_made);
                            }
                        }
                    }
                }
                each_of.push(agg);
                columns.push((name, ty));
            }
            n += 1;
        }
        proof! {
            assert(values_in(others).take(calls.len() as int) =~= values_in(others));
            assert(others.take(calls.len() as int) =~= others);
        }
        proof_decl! {
            let ghost typed = columns@;
            let ghost told = each_of@.map_values(|a: Aggregate| a.formal());
        }
        let More { set, lists, top } = more;
        let dir = if greatest { Dir::Desc } else { Dir::Asc };
        proof_decl! {
            let ghost each_key = per@;
            let ghost best = made.last().0;
            assert(ordered ==> x == Some(best));
        }
        // The columns that hold the order stay until the lists are made: the last node leaves
        // them out.
        let table = Self::let_go(table, true);
        let picked_cols = reordered(&table.columns, &by, star);
        proof! {
            if was.copies.keeps_none() && was.order@.len() == 0 {
            let (few, named) = (picked_by(keys@, pick), named_in(shown_of(pick)));
            assert(table == was);
            assert forall|i: int| 0 <= i < by@.len() implies found(known(table.columns@), #[trigger] names_of(by@)[i]) is Some by {
                assert(names_of(by@)[i] == (few + named)[i]);
                if i >= few.len() {
                    assert((few + named)[i] == named[i - few.len()]);
                }
            }
            if star {
                assert(few + named =~= few);
            } else {
                assert(names_of(by@) + Seq::<Seq<char>>::empty() =~= names_of(by@));
            }
            assert(known(picked_cols@) =~= picked_columns(known(was.columns@), few, shown_of(pick)));
            assert(few_of(few, shown_of(pick)).len() == keys@.len());
            assert(picked_cols@.len() == known(picked_cols@).len());
            }
        }
        let first = if keys.len() < picked_cols.len() {
            keys.len()
        } else {
            picked_cols.len()
        };
        let columns = spliced(&picked_cols, first, &columns, at);
        let kept_names = listed(&columns);
        proof_decl! { let ghost kept_list = kept_names@; }
        let order = Order(match x {
            Some(x) => vec![(x, Choice::of(dir), Choice::of(Place::Last))],
            None => Vec::new(),
        });
        proof_decl! { let ghost ordered_by = order; }
        let again = once_more(&per);
        let partition = Keys::by(per, MissingKey::Same);
        let unsorted = Order(Vec::new());
        proof_decl! { let ghost (by_of, none) = (partition, unsorted); }
        proof_decl! { let ghost set_of = set@; }
        let window = table.plan.window(partition, unsorted, Frame::All, each_of);
        proof_decl! { let ghost window_of = window.formal(); }
        let completed_plan = completed(window, set);
        proof_decl! { let ghost completed_of = completed_plan.formal(); }
        let limit = Limit::by(From::Engine, 1);
        let keyed = Keys::by(again, MissingKey::Same);
        proof_decl! { let ghost (n_of, kept_by) = (limit, keyed); }
        let kept = completed_plan.keep(limit, keyed, order);
        proof_decl! { let ghost keep_of = kept.formal(); }
        let plan = kept.project(Vec::new(), kept_names);
        let mut r = Table {
            plan,
            columns,
            order: Vec::new(),
            ..table
        };
        proof_decl! { let ghost bare = r; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                r.plan == bare.plan,
                r.columns == bare.columns,
                r.open == bare.open,
                r.order == bare.order,
                r.split == bare.split,
                was.copies.keeps_none() && was.order@.len() == 0 ==> r.copies.keeps_none(),
            decreases lists@.len() - i,
        ))]
        while i < lists.len() {
            r.copies.says_listed(&lists[i], &top);
            i += 1;
        }
        proof! {
            let walked = Walked {
                row0, mid, row1, rowb, row2: row, made, calls, aggs: told, set: set_of, ends: picked,
            };
            if was.copies.keeps_none() && plain && all_suit(calls, saids_of(values_in(others))) {
                assert(table == was);
                assert(each(each_of@)->List_0 =~= told);
                assert(by_of.of() =~= each_key);
                assert(none.formal()->List_0 =~= Seq::empty());
                assert(each(kept_by.of())->List_0 =~= each(each_key)->List_0);
                let head = seq![("input"@, was.plan.formal()), ("partition"@, each(by_of.of()))]
                    + by_of.options() + seq![("order"@, none.formal())]
                    + seq![("frame"@, Frame::All.formal())] + seq![("aggs"@, each(each_of@))];
                assert(head =~= seq![
                    ("input"@, was.plan.formal()),
                    ("partition"@, each(each_key)),
                    ("missing_key"@, MissingKey::Same.formal()),
                    ("order"@, opentide_semantics::json::Json::List(Seq::empty())),
                    ("frame"@, opentide_semantics::json::Json::Str("all"@)),
                    ("aggs"@, opentide_semantics::json::Json::List(told)),
                ]);
                assert(is_window_of(window_of, was.plan.formal(), each_key, told));
                assert(is_completed(completed_of, window_of, set_of));
                assert(ordered_by.formal() == order_said(best, greatest, shown_of(pick).ordered)) by {
                    assert(ordered_by.formal()->List_0 =~= order_said(best, greatest, shown_of(pick).ordered)->List_0);
                }
                let keep_head = seq![
                    ("input"@, completed_of),
                    ("n"@, n_of.formal()),
                    ("per"@, each(kept_by.of())),
                ] + kept_by.options() + seq![("order"@, ordered_by.formal())];
                assert(keep_head =~= seq![
                    ("input"@, completed_of),
                    ("n"@, opentide_semantics::json::Json::Object(seq![("value"@, 1u32.formal()), ("from"@, From::Engine.formal())])),
                    ("per"@, each(each_key)),
                    ("missing_key"@, MissingKey::Same.formal()),
                    ("order"@, ordered_by.formal()),
                ]);
                assert(is_keep_of(keep_of, completed_of, each_key, best, greatest, shown_of(pick).ordered));
                assert(is_only(r.plan.formal(), keep_of, kept_list));
                assert(read(kept_list) =~= known(r.columns@).map_values(|c: (Seq<char>, Type)| c.0));
                assert(known(typed) =~= typed_of(aggs@, calls)) by {
                    assert forall|j: int| 0 <= j < typed.len() implies #[trigger] known(typed)[j] == typed_of(aggs@, calls)[j] by {
                        assert(suits_made(calls[j], what_asks(item_value(others[j]))));
                    }
                }
                assert(are_aggs(told, names, saids_of(values_in(others)), calls)) by {
                    assert forall|j: int| 0 <= j < told.len() implies is_agg(#[trigger] told[j], names[j], what_asks(values_in(others)[j]), calls[j]) by {
                        assert(suits_made(calls[j], what_asks(item_value(others[j]))));
                    }
                }
                assert(known(picked_cols@) == picked_columns(known(was.columns@), picked_by(keys@, pick), shown_of(pick)));
                assert(makes_beside(was, r, each_key, best, greatest, picked_by(keys@, pick), shown_of(pick), typed_of(aggs@, calls), p, told, set_of));
            }
            assert(per_of(made, shown_of(pick)) =~= each_key);
            assert(is_walked_beside(*old(self), was, *self, r, keys@, aggs@, walked));
        }
        r
    }
}
