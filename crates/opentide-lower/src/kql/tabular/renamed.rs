//! `project-rename` of columns that the table is known to have: the walk that is proved (#5243).
//! What the proof is said of is in `kql::renamed`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::narrowed::but_held;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::{new_name, with_new_name};
#[cfg(verus_keep_ghost)]
use crate::kql::narrowed::lemma_listed_more;
#[cfg(verus_keep_ghost)]
use crate::kql::projected::has_text;
#[cfg(verus_keep_ghost)]
use crate::kql::renamed::{
    goes, has_name, is_new, is_old, is_renamed, lemma_all_gone, lemma_new_name, renames, sets_names,
};
use crate::kql::types::{Columns, Table};

/// The first pair whose old name this is, or how many there are.
#[verus_spec(r =>
    ensures
        r <= pairs@.len(),
        r < pairs@.len() ==> pairs@[r as int].1@ == name@,
        r == pairs@.len() ==> !is_old(pairs@, name@),
        forall|j: int| 0 <= j < r ==> (#[trigger] pairs@[j]).1@ != name@,
)]
fn old_at(pairs: &[(String, String)], name: &str) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] pairs@[j]).1@ != name@,
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        if pairs[i].1.as_str() == name {
            return i;
        }
        i += 1;
    }
    i
}

/// The same of the new names.
#[verus_spec(r =>
    ensures
        r <= pairs@.len(),
        r < pairs@.len() ==> pairs@[r as int].0@ == name@,
        r == pairs@.len() ==> !is_new(pairs@, name@),
        forall|j: int| 0 <= j < r ==> (#[trigger] pairs@[j]).0@ != name@,
)]
fn new_at(pairs: &[(String, String)], name: &str) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] pairs@[j]).0@ != name@,
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        if pairs[i].0.as_str() == name {
            return i;
        }
        i += 1;
    }
    i
}

/// Whether a column of this name is one of some.
#[verus_spec(r =>
    ensures
        r == has_name(columns@, name@),
)]
fn is_there(columns: &Columns, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] columns@[j]).0@ != name@,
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

/// Whether Kusto takes these pairs, of a table that has each old column: no name is given
/// twice, and no new one is that of a column that stays.
#[verus_spec(r =>
    ensures
        r == renames(columns@, pairs@),
)]
pub(super) fn can_rename(columns: &Columns, pairs: &[(String, String)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|j: int| 0 <= j < i ==> has_name(columns@, (#[trigger] pairs@[j]).1@) && (has_name(columns@, pairs@[j].0@) ==> is_old(pairs@, pairs@[j].0@)),
            forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] pairs@[a]).0@ != (#[trigger] pairs@[b]).0@ && pairs@[a].1@ != pairs@[b].1@,
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        let (new, old) = (&pairs[i].0, &pairs[i].1);
        if new_at(pairs, new) != i || old_at(pairs, old) != i || !is_there(columns, old) {
            return false;
        }
        let found = old_at(pairs, new);
        if found == pairs.len() && is_there(columns, new) {
            return false;
        }
        proof! {
            if found < pairs@.len() {
                assert(is_old(pairs@, pairs@[i as int].0@)) by {
                    assert(pairs@[found as int].1@ == pairs@[i as int].0@);
                }
            }
        }
        i += 1;
    }
    true
}

/// Each new name with the column that it is given to.
#[verus_spec(r =>
    ensures
        sets_names(r@, pairs@),
)]
fn given(pairs: &[(String, String)]) -> Vec<(String, Term)> {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            sets_names(set@, pairs@.take(i as int)),
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        set.push((pairs[i].0.clone(), Term::field(&pairs[i].1, None)));
        i += 1;
    }
    proof! { assert(pairs@.take(i as int) =~= pairs@); }
    set
}

/// The columns under their names after it.
#[verus_spec(r =>
    requires
        renames(columns@, pairs@),
    ensures
        known(r@) == known(columns@).map_values(with_new_name(pairs@)),
)]
fn named_anew(columns: &Columns, pairs: &[(String, String)]) -> Columns {
    let mut out: Columns = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            renames(columns@, pairs@),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]).0@ == new_name(pairs@, columns@[j].0@) && out@[j].1 == columns@[j].1,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let at = old_at(pairs, &columns[i].0);
        proof! { lemma_new_name(columns@, pairs@, columns@[i as int].0@, at as int); }
        if at < pairs.len() {
            out.push((pairs[at].0.clone(), columns[i].1));
        } else {
            out.push((columns[i].0.clone(), columns[i].1));
        }
        i += 1;
    }
    proof! { assert(known(out@) =~= known(columns@).map_values(with_new_name(pairs@))); }
    out
}

/// The old names that are not new ones too.
#[verus_spec(r =>
    ensures
        goes(r@, pairs@),
)]
fn gone(pairs: &[(String, String)]) -> Vec<String> {
    let mut drop: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|j: int| 0 <= j < drop@.len() ==> is_old(pairs@, (#[trigger] drop@[j])@) && !is_new(pairs@, drop@[j]@),
            forall|j: int| 0 <= j < i && !is_new(pairs@, (#[trigger] pairs@[j]).1@) ==> has_text(drop@, pairs@[j].1@),
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        let old = &pairs[i].1;
        let at = new_at(pairs, old);
        proof! {
            assert(is_old(pairs@, pairs@[i as int].1@));
            if at < pairs@.len() {
                assert(pairs@[at as int].0@ == old@);
                assert(is_new(pairs@, old@));
            }
        }
        if at == pairs.len() {
            proof_decl! { let ghost before = drop@; }
            drop.push(old.clone());
            proof! {
                assert(drop@.drop_last() =~= before);
                lemma_listed_more(before, drop@);
            }
        }
        i += 1;
    }
    proof! { lemma_all_gone(drop@, pairs@); }
    drop
}

/// The rows with each new name for its old one.
#[verus_spec(r =>
    requires
        renames(table.columns@, pairs@),
    ensures
        table.copies.keeps_none() && table.order@.len() == 0 ==> is_renamed(table, r, pairs@),
)]
pub(super) fn renamed(table: Table, pairs: &[(String, String)]) -> Table {
    let columns = named_anew(&table.columns, pairs);
    let set = given(pairs);
    let drop = gone(pairs);
    let mut copies = table.copies;
    let made = copies.renamed(&set, &table.columns);
    let held = copies.these_go(made, &drop);
    Table {
        plan: table.plan.replace(set, but_held(drop, &held)),
        columns,
        open: table.open,
        order: table.order,
        split: table.split,
        copies,
    }
}
