//! `distinct` of columns by their names, or of all of them: the walk that is proved (#5243).
//! What the proof is said of is in `kql::distinct`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::distinct::{is_distinct, keys_are, listed, lists_columns};
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{is_plain, item_name};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::{found, loose};
use crate::kql::scalar::Row;
use crate::kql::tree::{Gives, Item, Says, Stands};
use crate::kql::types::{Columns, Table};
use crate::words::{MissingKey, OnEmpty};

/// The name of the column that an item is, where it is one by its name alone.
#[verus_spec(r =>
    ensures
        r is Some == is_plain(*of),
        r matches Some(name) ==> name@ == item_name(*of),
)]
fn plain_name(of: &Item) -> Option<&String> {
    match &of.gives {
        Gives::Unnamed(value) => match &value.says {
            Says::Name(one) if matches!(one.stands, Stands::Nothing) => Some(&one.text),
            _ => None,
        },
        _ => None,
    }
}

/// Whether some column has this name.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < columns@.len() && (#[trigger] columns@[i]).0@ == name@,
)]
fn has_name(columns: &Columns, name: &str) -> bool {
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

/// The columns that some items name, each once, where each is one of the table's whose type is
/// known.
#[verus_spec(r =>
    ensures
        r is Some == lists_columns(known(table.columns@), table.open, false, of@),
        r matches Some(columns) ==> known(columns@) == listed(known(table.columns@), false, of@),
)]
fn columns_named(table: &Table, of: &[Item]) -> Option<Columns> {
    if of.is_empty() {
        return None;
    }
    let row = Row::of(table);
    let mut columns: Columns = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            row.columns@ == table.columns@,
            columns@.len() == i,
            forall|j: int| 0 <= j < i ==> {
                &&& is_plain(#[trigger] of@[j])
                &&& found(known(table.columns@), item_name(of@[j])) == Some(columns@[j].1)
                &&& !loose(columns@[j].1)
                &&& columns@[j].0@ == item_name(of@[j])
            },
            forall|a: int, b: int| 0 <= a < b < i ==> item_name(#[trigger] of@[a]) != item_name(#[trigger] of@[b]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost one = of@[i as int]; }
        let name = plain_name(&of[i])?;
        let ty = row.find(name)?;
        if ty.is_loose() {
            return None;
        }
        if has_name(&columns, name) {
            proof! {
                let j = choose|j: int| 0 <= j < columns@.len() && (#[trigger] columns@[j]).0@ == name@;
                assert(item_name(of@[j]) == item_name(of@[i as int]));
            }
            return None;
        }
        proof_decl! { let ghost before = columns@; }
        columns.push((name.clone(), ty));
        proof! {
            assert forall|j: int| 0 <= j < i implies columns@[j] == #[trigger] before[j] by {}
            assert forall|a: int, b: int| 0 <= a < b < i + 1 implies item_name(#[trigger] of@[a]) != item_name(#[trigger] of@[b]) by {
                if b == i {
                    assert(before[a].0@ == item_name(of@[a]));
                }
            }
            assert forall|j: int| 0 <= j < i + 1 implies {
                &&& is_plain(#[trigger] of@[j])
                &&& found(known(table.columns@), item_name(of@[j])) == Some(columns@[j].1)
                &&& !loose(columns@[j].1)
                &&& columns@[j].0@ == item_name(of@[j])
            } by {
                if j < i {
                    assert(columns@[j] == before[j]);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert(known(columns@) =~= listed(known(table.columns@), false, of@));
    }
    Some(columns)
}

/// The same columns.
#[verus_spec(r =>
    ensures
        known(r@) == known(columns@),
)]
fn copied(columns: &Columns) -> Columns {
    let mut all: Columns = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            known(all@) =~= known(columns@).take(i as int),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost before = all@; }
        all.push((columns[i].0.clone(), columns[i].1));
        proof! {
            assert(all@.drop_last() =~= before);
            assert(known(all@) =~= known(before).push(known(columns@)[i as int]));
        }
        i += 1;
    }
    proof! { assert(known(columns@).take(i as int) =~= known(columns@)); }
    all
}

/// The columns that a `distinct` leaves, where it lists columns of the table alone.
#[verus_spec(r =>
    ensures
        r is Some == lists_columns(known(table.columns@), table.open, all, of@),
        r matches Some(columns) ==> known(columns@) == listed(known(table.columns@), all, of@),
)]
pub(super) fn columns_of(table: &Table, all: bool, of: &[Item]) -> Option<Columns> {
    if !all {
        return columns_named(table, of);
    }
    if of.is_empty() && !table.open && !table.columns.is_empty() {
        Some(copied(&table.columns))
    } else {
        None
    }
}

/// Each column as a key under its own name.
#[verus_spec(r =>
    ensures
        keys_are(r@, known(columns@)),
)]
fn keys_of(columns: &Columns) -> Vec<(String, Term)> {
    let mut keys: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            keys_are(keys@, known(columns@).take(i as int)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        proof_decl! { let ghost before = keys@; }
        keys.push((columns[i].0.clone(), Term::field(&columns[i].0, None)));
        proof! {
            let (less, more) = (known(columns@).take(i as int), known(columns@).take(i + 1));
            assert forall|c: int| 0 <= c < i + 1 implies (#[trigger] keys@[c]).0@ == more[c].0 && crate::kql::distinct::is_field(keys@[c].1, more[c].0) by {
                if c < i {
                    assert(keys@[c] == before[c]);
                    assert(more[c] == less[c]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(known(columns@).take(i as int) =~= known(columns@)); }
    keys
}

/// One row for each different value of some columns of a table.
#[verus_spec(r =>
    requires
        columns@.len() > 0,
        all ==> known(columns@) == known(table.columns@) && !table.open,
    ensures
        table.copies.keeps_none() && table.order@.len() == 0 ==> is_distinct(table, r, known(columns@)),
)]
pub(super) fn one_of_each(table: Table, all: bool, columns: Columns) -> Table {
    proof_decl! { let ghost was = table; }
    let table = Kql::unordered(table);
    let keys = keys_of(&columns);
    proof_decl! { let ghost (from, by, named) = (table.plan, keys@, known(columns@)); }
    let plan = table
        .plan
        .group(Keys::by(keys, MissingKey::Same), Vec::new(), OnEmpty::None);
    proof_decl! { let ghost made = plan; }
    proof! {
        let none = Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty();
        let head = seq![
            ("input"@, from.formal()),
            ("keys"@, crate::made::each_pair(by)),
        ];
        let missing = ("missing_key"@, MissingKey::Same.formal());
        assert(crate::made::each(Seq::<crate::form::Aggregate>::empty())->List_0 =~= Seq::empty());
        let aggs = ("aggs"@, opentide_semantics::json::Json::List(Seq::empty()));
        assert(head + seq![missing] + seq![aggs] + none =~= seq![head[0], head[1], missing, aggs]);
        assert(by.len() > 0);
    }
    let r = if all {
        Table { plan, ..table }
    } else {
        Table::new(plan, columns, false)
    };
    proof! {
        if was.copies.keeps_none() && was.order@.len() == 0 {
            assert(keys_are(by, named));
            assert(r.plan == made);
        }
    }
    r
}
