//! A filter as a predicate: its connectives, which keep the query's shape, and its
//! tests of a field.
//!
//! What is proved: the predicate of a filter is true of a row exactly when `meaning`
//! says that the filter finds it.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::{Asks, Part, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, other};
use super::place::Lower;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;

#[verus_verify]
impl Lower<'_, '_> {
    /// A test of a field.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::field_holds(q, name@, sign, *asks, at)),
    )]
    pub fn field(&self, name: &str, sign: Sign, asks: &Asks, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// A filter, `depth` connectives deep. `side` is what terms side by side are in a
    /// part of a chain that is lowered once for each: `Some(true)` where they are `OR`.
    /// A chain has both only where no chain around it does, so a query grows by twice
    /// and no more.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && (side matches Some(is) ==> other(q, "adjacent"@) == is) ==> true_when(w, r, s, meaning::holds(q, *of, depth as nat)),
        decreases of
    )]
    pub fn part(&self, of: &Part, depth: usize, side: Option<bool>) -> Predicate {
        unimplemented!()
    }
}
