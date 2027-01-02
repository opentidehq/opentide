//! `top n by e` where nothing of the query reads the order after it: the walk that is proved
//! (#5243). What the proof is said of is in `kql::topped`.
//!
//! Verus: pending #5243
use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::kql::Kql;
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::topped::{by_key, is_keyed, key_name, lemma_topped, sets_key};
use crate::kql::tree::{Expr, Sort, Stage};
use crate::kql::types::Table;
use crate::words::{Dir, Place};

/// The column that holds the key.
#[verus_spec(r =>
    ensures
        r@ == key_name(),
)]
fn order_name() -> String {
    "order::1".to_owned()
}

/// Which way a key goes, and where what has no value comes: first where it goes up, unless the
/// query says.
#[verus_spec(r =>
    ensures
        r == (by.up, match by.nulls_first {
            Some(first) => first,
            None => by.up,
        }),
)]
fn way_of(by: &Sort) -> (bool, bool) {
    let first = match by.nulls_first {
        Some(first) => first,
        None => by.up,
    };
    (by.up, first)
}

/// A table with its key as a column, by which its rows are to be sorted.
#[verus_spec(r =>
    ensures
        is_keyed(table, r, term, way),
)]
fn with_key(table: Table, term: Term, way: (bool, bool)) -> Table {
    let dir = if way.0 { Dir::Asc } else { Dir::Desc };
    let place = if way.1 { Place::First } else { Place::Last };
    let set = vec![(order_name(), term)];
    proof! { assert(sets_key(set@, term)); }
    let plan = table.plan.map(set);
    let order = vec![(order_name(), dir, place)];
    proof! { assert(by_key(order@, way)); }
    Table {
        plan,
        order,
        ..table
    }
}

#[verus_verify]
impl Kql<'_> {
    /// The first rows by one key, whose column goes again.
    #[verus_spec(r =>
        requires
            s.is matches crate::kql::tree::Does::Top(n, Some(sort)) && n == (match count {
                Some(e) => Some(*e),
                None => None,
            }) && sort == *by && by.by == Some(*of),
        ensures
            crate::kql::staged::walks_stage(*old(self), table, *final(self), r, *s),
        decreases *s, 5nat,
    )]
    pub(super) fn topped(
        &mut self,
        table: Table,
        count: Option<&Expr>,
        by: &Sort,
        of: &Expr,
        s: &Stage,
    ) -> Table {
        let at: ByteSpan = s.at;
        proof_decl! { let ghost was = table; }
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        proof_decl! { let ghost row0 = row; }
        proof! { super::less::lemma_key_less(*s); }
        let key = self.term(of, &mut row);
        proof_decl! { let ghost (done, row1, made) = (*self, row, key); }
        #[expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus has no specification of `Option::unwrap_or_default`"
        )]
        let windows = match row.windows {
            Some(windows) => windows,
            None => Vec::new(),
        };
        let (table, gone) = Self::widened(table, windows);
        let table = with_key(table, key.0, way_of(by));
        let table = Self::dropped(table, gone);
        proof_decl! { let ghost keyed_by = table; }
        let table = self.first(table, count, "top", at);
        proof_decl! { let ghost cut = table; }
        let r = Self::without_order(table);
        proof! {
            assert(crate::kql::meaning::tables::ways_of(crate::kql::meaning::tables::sorts_of(*s))[0]
                == (by.up, match by.nulls_first { Some(first) => first, None => by.up }));
            lemma_topped(*old(self), row0, done, row1, *of, made, was, keyed_by, *self, cut, r, *s);
        }
        r
    }
}
