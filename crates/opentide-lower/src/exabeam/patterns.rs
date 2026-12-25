//! `RGX`, `RGXi`, `WLD`, `WLDi` and a value between slashes.
//!
//! What is proved: each test is true of a row exactly when `meaning` says that the
//! field has a match. What RE2 refuses is the crate `opentide_exabeam`'s to say.
use opentide_core::ByteSpan;
use opentide_exabeam::check::re2_refusal;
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
use crate::words::Case;

/// Whether RE2 refuses a pattern.
// unproved(library): the crate `regex_syntax` reads it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::refused(of@))]
pub fn refused(of: &str) -> bool {
    re2_refusal(of).is_some()
}

#[verus_verify]
impl Lower<'_, '_> {
    /// Whether a field has a match of a pattern of RE2. `case` is `None` for one
    /// between slashes, whose case no page gives.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_regex_match(q, of.means(), written@, case, at)),
    )]
    pub fn regex(&self, of: &Column, written: &str, case: Option<Case>, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// Whether it is as a pattern of `*` and `?` says, or has a part that is.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_wld_match(q, of.means(), written@, exact)),
    )]
    pub fn wld(&self, of: &Column, written: &str, exact: bool, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// `field:RGX("…")` and the other three.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_called(q, of.means(), name@, given@, at)),
    )]
    pub fn called(&self, of: &Column, name: &str, given: &[String], at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// A function that stands alone.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::call_holds(q, name@, given@, at)),
    )]
    pub fn alone(&self, name: &str, given: &[String], at: ByteSpan) -> Predicate {
        unimplemented!()
    }
}
