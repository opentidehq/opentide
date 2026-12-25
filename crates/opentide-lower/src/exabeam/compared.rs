//! Comparisons, ranges and networks.
//!
//! What is proved: each test is true of a row exactly when `meaning` says that the
//! field has a value there.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Sign;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

use super::column::Column;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::place::Lower;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;

#[verus_verify]
impl Lower<'_, '_> {
    /// `field:>5`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            sign is Gt || sign is Ge || sign is Lt || sign is Le,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_compared(q, of.means(), sign, value@, at)),
    )]
    pub fn comparison(&self, of: &Column, sign: Sign, value: &str, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// `field:[a TO b]`, and `field:[a]` for a block.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_in_range(q, of.means(), open, close, bounds@, at)),
    )]
    pub fn range(
        &self,
        of: &Column,
        open: bool,
        close: bool,
        bounds: &[String],
        at: ByteSpan,
    ) -> Predicate {
        unimplemented!()
    }
}
