//! `project` whose items are columns, or name a column and give it a value: the walk that is
//! proved (#5243). What the proof is said of is in `kql::projected`.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use super::reads;
use crate::form::Term;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{all_own, is_own, is_plain, item_name, item_value, typed_so, values_in};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::projected::{
    is_alone, lemma_projected, lemma_split_more, lemma_split_none, split_so, walks_project,
};
use crate::kql::scalar::Row;
use crate::kql::tree::{Expr, Gives, Item, Says, Stands};
use crate::kql::types::{Columns, Table};
use crate::words::{Dir, Place};

/// The column that an item makes and the value that it gives it, where it is a column by its
/// name alone, or names one and gives it a value that is not that column.
#[verus_spec(r =>
    ensures
        r is Some == is_own(*of),
        r matches Some((name, value)) ==> name@ == item_name(*of) && *value == item_value(*of),
)]
fn own_column(of: &Item) -> Option<(&String, &Expr)> {
    match &of.gives {
        Gives::Named(name, Some(value)) => {
            if super::added::may_be_column(value, name) {
                None
            } else {
                Some((name, value))
            }
        }
        Gives::Unnamed(value) => match &value.says {
            Says::Name(one) if matches!(one.stands, Stands::Nothing) => Some((&one.text, value)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether each item makes a column of its own name in such a way.
#[verus_spec(r =>
    ensures
        r == all_own(of@),
)]
pub(super) fn are_own(of: &[Item]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all_own(of@.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let Some((name, _)) = own_column(&of[i]) else {
            proof! { assert(!is_own(of@[i as int])); }
            return false;
        };
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < of@.len(),
                name@ == item_name(of@[i as int]),
                all_own(of@.take(i as int)),
                forall|n: int| 0 <= n < j ==> item_name(#[trigger] of@[n]) != name@,
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(of@.take(i as int)[j as int] == of@[j as int]); }
            let Some((other, _)) = own_column(&of[j]) else {
                return false;
            };
            if other.as_str() == name.as_str() {
                return false;
            }
            j += 1;
        }
        proof! {
            let more = of@.take(i + 1);
            assert forall|n: int| 0 <= n < more.len() implies is_own(#[trigger] more[n]) by {
                if n < i {
                    assert(of@.take(i as int)[n] == more[n]);
                }
            }
            assert forall|a: int, b: int| 0 <= a < b < more.len() implies item_name(#[trigger] more[a]) != item_name(#[trigger] more[b]) by {
                assert(more[a] == of@[a]);
                if b < i {
                    assert(of@.take(i as int)[a] == more[a] && of@.take(i as int)[b] == more[b]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    true
}

/// Whether a term is the column of this name and no more.
// unproved(no-promise): the walk is proved for either answer: a column set to itself has the
// same value, but for a list of one.
#[verus_verify(external_body)]
fn is_column(of: &Term, name: &str) -> bool {
    reads(of, name)
}

/// The columns that rows are sorted by, which stay.
#[verus_spec(r =>
    ensures
        order@.len() == 0 ==> r@.len() == 0,
)]
pub(super) fn sorted_by(order: &[(String, Dir, Place)]) -> Vec<String> {
    if order.is_empty() {
        return Vec::new();
    }
    names_of_order(order)
}

// unproved(pending #5243): no stage that is covered sorts the rows
#[verus_verify(external_body)]
fn names_of_order(order: &[(String, Dir, Place)]) -> Vec<String> {
    order.iter().map(|(name, ..)| name.clone()).collect()
}

#[verus_verify]
impl Kql<'_> {
    /// `project` with such items: each value reads the row before, and a column by its name
    /// alone stays as it is. Set to itself, it would lose a list of one.
    #[verus_spec(r =>
        requires
            all_own(of@),
        ensures
            walks_project(*old(self), table, *final(self), r, of@),
        decreases of@,
    )]
    pub(super) fn chosen(&mut self, table: Table, of: &[Item]) -> Table {
        proof_decl! { let ghost was = table; }
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        proof_decl! {
            let ghost row0 = row;
            let ghost mut made: Seq<(Term, crate::kql::types::Type)> = Seq::empty();
            let ghost mut kept: Seq<bool> = Seq::empty();
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut stay: Vec<String> = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut i = 0;
        proof! {
            assert(walks_terms(*self, row0, *self, row, values_in(of@).take(0), made));
            lemma_split_none(of@.take(0));
            assert(set@ =~= Seq::empty() && stay@ =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                all_own(of@),
                split_so(set@, stay@, of@.take(i as int), made, kept),
                typed_so(columns@, of@.take(i as int), made),
                walks_terms(*old(self), row0, *self, row, values_in(of@).take(i as int), made),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof! { assert(is_own(of@[i as int])); }
            if let Some((name, value)) = own_column(&of[i]) {
                proof_decl! {
                    let ghost (k1, row1, sofar, before) = (*self, row, made, kept);
                    let ghost (set0, stay0) = (set@, stay@);
                }
                let (term, ty) = self.stored(value, &mut row, false);
                proof! {
                    assert(values_in(of@)[i as int] == *value);
                    lemma_one_more_term(*old(self), row0, k1, row1, *self, row, values_in(of@), i as int, sofar, (term, ty));
                    made = sofar.push((term, ty));
                }
                columns.push((name.clone(), ty));
                let plain = matches!(of[i].gives, Gives::Unnamed(_)) && is_column(&term, name);
                proof! { kept = before.push(plain); }
                if plain {
                    stay.push(name.clone());
                } else {
                    set.push((name.clone(), term));
                }
                proof! {
                    if plain {
                        assert(stay@.drop_last() =~= stay0);
                        assert(stay@.last()@ == name@);
                    } else {
                        assert(set@.drop_last() =~= set0);
                        assert(set@.last().0@ == name@);
                    }
                    lemma_split_more(set0, stay0, of@, i as int, sofar, before, (term, ty), plain, set@, stay@);
                    let (less, more) = (of@.take(i as int), of@.take(i + 1));
                    assert forall|j: int| 0 <= j < i implies more[j] == #[trigger] less[j] by {}
                }
            }
            i += 1;
        }
        proof! {
            assert(of@.take(i as int) =~= of@);
            assert(values_in(of@).take(i as int) =~= values_in(of@));
        }
        proof_decl! { let ghost row1 = row; }
        #[expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus has no specification of `Option::unwrap_or_default`"
        )]
        let windows = match row.windows {
            Some(windows) => windows,
            None => Vec::new(),
        };
        let (table, _) = Self::widened(table, windows);
        proof_decl! { let ghost (given, left, typed) = (set@, stay@, columns@); }
        let r = Self::put_alone(table, set, stay, columns);
        proof! { lemma_projected(*old(self), was, row0, *self, row1, of@, given, left, typed, made, kept, r); }
        r
    }

    /// Rows of the columns that are set and of those that stay, alone.
    #[verus_spec(r =>
        ensures
            table.copies.keeps_none() && table.order@.len() == 0 ==> is_alone(table, r, set@, stay@, columns@),
    )]
    fn put_alone(
        table: Table,
        set: Vec<(String, Term)>,
        mut stay: Vec<String>,
        columns: Columns,
    ) -> Table {
        let (order, mut copies) = (table.order, table.copies);
        let mut keep = sorted_by(&order);
        proof_decl! { let ghost (sorted, named) = (keep@, stay@); }
        keep.append(&mut stay);
        let made = copies.made(&set);
        let mut held = copies.these_stay(made, &keep);
        keep.append(&mut held);
        proof! {
            if table.copies.keeps_none() && table.order@.len() == 0 {
                assert(keep@ =~= named);
            }
        }
        let mut out = Table::new(table.plan.project(set, keep), columns, false);
        out.order = order;
        out.copies = copies;
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Only a column by the item's own name stays as it came.
    #[test]
    fn a_term_is_a_column_by_its_name_alone() {
        assert!(is_column(&Term::field("d", None), "d"));
        assert!(!is_column(&Term::field("e", None), "d"));
        assert!(!is_column(&Term::text("d"), "d"));
        let lower = Term::call("lower", vec![Term::field("d", None)]);
        assert!(!is_column(&lower, "d"));
    }

    /// Every column that rows are sorted by stays, in the order of the sort.
    #[test]
    fn the_columns_of_a_sort_stay() {
        let by = |name: &str| (name.to_owned(), Dir::Desc, Place::Last);
        assert!(sorted_by(&[]).is_empty());
        assert_eq!(sorted_by(&[by("b"), by("a")]), ["b", "a"]);
    }
}
