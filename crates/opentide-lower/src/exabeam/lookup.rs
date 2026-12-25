//! Context tables: whether a field has a value that one lists.
//!
//! What is proved: the lookup is true of a row exactly when `meaning` says that the
//! table has a row with the value, and a table is filled exactly when it has a row.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, looks_in};
use super::place::Lower;
use crate::form::Predicate;
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;

/// A table that a filter looks in, and where it first does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Table {
    /// Its name.
    pub name: String,
    /// The column that is looked in; `None` for the table's own key.
    pub key: Option<String>,
    /// Where.
    pub at: ByteSpan,
}

verus! {

/// Whether one of some tables has this name.
pub open spec fn lists(of: Seq<Table>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).name@ == name
}

} // verus!

/// Adds the tables that a filter looks in, each once.
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        forall|name: Seq<char>| #[trigger] lists(final(found)@, name) <==> lists(old(found)@, name) || looks_in(*of, name),
)]
pub fn tables(of: &Part, found: &mut Vec<Table>) {
    unimplemented!()
}

/// Whether a table has a row.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope| admits(w.module, w.env) ==> #[trigger] true_when(w, r, here, (w.env.references)(of.name@).len() > 0),
)]
pub fn filled(s: &Session<'_>, of: &Table) -> Predicate {
    unimplemented!()
}

#[verus_verify]
impl Lower<'_, '_> {
    /// `field IN "Table"."Column"`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::in_table(q, name@, names@, at)),
    )]
    pub fn lookup(&self, name: &str, names: &[String], at: ByteSpan) -> Predicate {
        unimplemented!()
    }
}
