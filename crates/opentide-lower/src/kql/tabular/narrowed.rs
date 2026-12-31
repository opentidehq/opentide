//! `project-away` and `project-keep` of columns by their names: the walk that is proved (#5243).
//! What the proof is said of is in `kql::narrowed`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::chosen::sorted_by;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::{by_pattern, is_left, names_among};
#[cfg(verus_keep_ghost)]
use crate::kql::narrowed::{
    is_narrowed, lemma_all_listed, lemma_left_more, lemma_listed_more, lemma_named_among, lists,
};
#[cfg(verus_keep_ghost)]
use crate::kql::projected::has_text;
use crate::kql::tree::Column;
use crate::kql::types::{Columns, Table};

/// Whether each is a name and none a pattern.
#[verus_spec(r =>
    ensures
        r == !by_pattern(of@),
)]
pub(super) fn are_names(of: &[Column]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] of@[j]) is Like),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if matches!(of[i], Column::Like(_)) {
            proof! { assert(of@[i as int] is Like); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether it is this name.
#[verus_spec(r =>
    ensures
        r == (*of matches Column::Named(one) && one@ == name@),
)]
fn is_name(of: &Column, name: &str) -> bool {
    match of {
        Column::Named(one) => one.as_str() == name,
        Column::Like(_) => false,
    }
}

/// Whether a column is among those named.
#[verus_spec(r =>
    requires
        !by_pattern(of@),
    ensures
        r == names_among(of@, name@),
)]
fn is_named(of: &[Column], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            !by_pattern(of@),
            forall|j: int| 0 <= j < i ==> !((#[trigger] of@[j]) matches Column::Named(n) && n@ == name@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if is_name(&of[i], name) {
            proof! { lemma_named_among(of@, i as int); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < of@.len() implies !((#[trigger] of@[j]) is Like) by {}
    }
    false
}

/// Whether a column of this name is one of some.
#[verus_spec(r =>
    ensures
        r ==> exists|i: int| 0 <= i < columns@.len() && (#[trigger] columns@[i]).0@ == name@,
)]
fn is_there(columns: &Columns, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if columns[i].0.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// The columns named: those of the table in their order, then those that it is not known to
/// have.
#[verus_spec(r =>
    requires
        !by_pattern(of@),
    ensures
        lists(r@, of@),
)]
fn listed(columns: &Columns, of: &[Column]) -> Vec<String> {
    let mut list: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            !by_pattern(of@),
            forall|j: int| 0 <= j < list@.len() ==> names_among(of@, (#[trigger] list@[j])@),
            forall|j: int| 0 <= j < i && names_among(of@, (#[trigger] columns@[j]).0@) ==> has_text(list@, columns@[j].0@),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if is_named(of, &columns[i].0) {
            proof_decl! { let ghost before = list@; }
            list.push(columns[i].0.clone());
            proof! {
            assert(list@.drop_last() =~= before);
            lemma_listed_more(before, list@); }
        }
        i += 1;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of@.len(),
            !by_pattern(of@),
            forall|j: int| 0 <= j < list@.len() ==> names_among(of@, (#[trigger] list@[j])@),
            forall|j: int| 0 <= j < columns@.len() && names_among(of@, (#[trigger] columns@[j]).0@) ==> has_text(list@, columns@[j].0@),
            forall|j: int| 0 <= j < n ==> ((#[trigger] of@[j]) matches Column::Named(one) ==> has_text(list@, one@)),
        decreases of@.len() - n,
    ))]
    while n < of.len() {
        if let Column::Named(name) = &of[n] {
            proof! { lemma_named_among(of@, n as int); }
            if !is_there(columns, name) {
                proof_decl! { let ghost before = list@; }
                list.push(name.clone());
                proof! {
                assert(list@.drop_last() =~= before);
                lemma_listed_more(before, list@); }
            }
        }
        n += 1;
    }
    proof! { lemma_all_listed(list@, of@); }
    list
}

/// The columns that are left.
#[verus_spec(r =>
    requires
        !by_pattern(of@),
    ensures
        known(r@) == known(columns@).filter(is_left(of@, keep)),
)]
fn left_of(columns: &Columns, of: &[Column], keep: bool) -> Columns {
    let mut left: Columns = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(known(left@) =~= known(columns@).take(0).filter(is_left(of@, keep)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            !by_pattern(of@),
            known(left@) == known(columns@).take(i as int).filter(is_left(of@, keep)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost before = left@; }
        if is_named(of, &columns[i].0) == keep {
            left.push((columns[i].0.clone(), columns[i].1));
        }
        proof! {
            if names_among(of@, columns@[i as int].0@) == keep {
                assert(left@.drop_last() =~= before);
            }
            lemma_left_more(columns@, of@, keep, i as int, before, left@);
        }
        i += 1;
    }
    proof! { assert(known(columns@).take(i as int) =~= known(columns@)); }
    left
}

/// The columns to take away, but for those that are held for a copy.
#[verus_spec(r =>
    ensures
        held@.len() == 0 ==> r == list,
)]
pub(super) fn but_held(list: Vec<String>, held: &[String]) -> Vec<String> {
    if held.is_empty() {
        return list;
    }
    less_held(list, held)
}

// unproved(pending #5243): no stage that is covered keeps a column for a copy
#[verus_verify(external_body)]
fn less_held(mut list: Vec<String>, held: &[String]) -> Vec<String> {
    list.retain(|one| !held.contains(one));
    list
}

/// The rows without the columns named, or with those alone.
#[verus_spec(r =>
    requires
        !by_pattern(of@),
    ensures
        table.copies.keeps_none() && table.order@.len() == 0 ==> is_narrowed(table, r, of@, keep),
)]
pub(super) fn narrowed(table: Table, of: &[Column], keep: bool) -> Table {
    let columns = left_of(&table.columns, of, keep);
    let mut list = listed(&table.columns, of);
    proof_decl! { let ghost named = list@; }
    let mut copies = table.copies;
    let (plan, open) = if keep {
        let mut order = sorted_by(&table.order);
        list.append(&mut order);
        let mut held = copies.these_stay(Vec::new(), &list);
        list.append(&mut held);
        proof! {
            if table.copies.keeps_none() && table.order@.len() == 0 {
                assert(list@ =~= named);
            }
        }
        (table.plan.project(Vec::new(), list), false)
    } else {
        let held = copies.these_go(Vec::new(), &list);
        (table.plan.without(but_held(list, &held)), table.open)
    };
    Table {
        plan,
        columns,
        open,
        order: table.order,
        split: table.split,
        copies,
    }
}

#[cfg(test)]
mod tests {
    use super::but_held;

    /// A column that is held for a copy is not taken away yet.
    #[test]
    fn a_column_held_for_a_copy_stays() {
        let list = || vec!["a".to_owned(), "b".to_owned(), "c".to_owned()];
        assert_eq!(but_held(list(), &[]), list());
        assert_eq!(
            but_held(list(), &["b".to_owned(), "d".to_owned()]),
            ["a", "c"]
        );
    }
}
