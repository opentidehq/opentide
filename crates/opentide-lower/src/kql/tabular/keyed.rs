//! `parse-kv`: the box that reads the keys, with the columns it declares.
//!
//! Verus: proved (#5243)

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::keyed_stage::{lemma_keyed, names_of_texts, walks_keyed};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::columns_of;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::shapes::set_columns;
use crate::kql::types::{Table, Type};
use crate::words::BoxRows;
use opentide_core::ByteSpan;

#[verus_verify]
impl Kql<'_> {
    /// `parse-kv`: each row as the box leaves it, with the columns that the stage declares. The
    /// box writes no other, so the table is as open as the one before.
    #[verus_spec(r =>
        ensures
            walks_keyed(*old(self), table, *final(self), r, given@),
    )]
    pub(super) fn keyed(&mut self, table: Table, given: &[(String, Type)], at: ByteSpan) -> Table {
        proof_decl! { let ghost from = table; }
        let mut names: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= given@.len(),
                names_of_texts(names@) =~= columns_of(given@.take(i as int)).map_values(
                    |c: (Seq<char>, Type)| c.0,
                ),
            decreases given@.len() - i,
        ))]
        while i < given.len() {
            let name = given[i].0.as_str().to_owned();
            proof_decl! { let ghost before = names@; }
            names.push(name);
            proof! {
                assert(names_of_texts(names@) =~= names_of_texts(before).push(name@));
                assert(columns_of(given@.take(i + 1)).map_values(|c: (Seq<char>, Type)| c.0)
                    =~= columns_of(given@.take(i as int)).map_values(
                    |c: (Seq<char>, Type)| c.0,
                ).push(given@[i as int].0@));
            }
            i += 1;
        }
        proof! { assert(given@.take(i as int) =~= given@); }
        let open = table.open;
        let mut made = self.unlowered("parse-kv", at, table, BoxRows::Each);
        proof_decl! { let ghost (boxed, said) = (made.plan.formal(), names@); }
        made.plan = made.plan.sets(names);
        proof_decl! { let ghost written = made.plan.formal(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= given@.len(),
                made.plan.formal() == written,
                made.order@.len() == 0,
                made.split@.len() == 0,
                made.copies.keeps_none(),
                from.copies.keeps_none() && from.order@.len() == 0 ==> known(made.columns@)
                    == set_columns(known(from.columns@), columns_of(given@), i as nat),
            decreases given@.len() - i,
        ))]
        while i < given.len() {
            made.set(&given[i].0, given[i].1);
            i += 1;
        }
        made.open = open;
        proof_decl! { let ghost set = made; }
        let r = self.never_missing(made);
        proof! {
            lemma_keyed(*old(self), from, *self, r, set, given@, boxed, said);
        }
        r
    }
}
