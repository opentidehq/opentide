//! Verus: proved in #5318
//!
//! A listing of the marker lookup's own rules ([`Marked`]): the platforms
//! whose rules it reads by their id and markers alone.

use opentide_compile::marker::Marked;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rules::texts_of;
use super::rules::{Exact, Keyed, ListedRule, copied};

// The contract. Ghost only, erased from a normal build.
verus! {

impl Keyed for Marked {
    open spec fn key(&self) -> Option<Seq<char>> {
        Some(self.id@)
    }

    open spec fn marks(&self) -> Seq<Seq<char>> {
        texts_of(self.uuids@)
    }
}

} // verus!

#[verus_verify]
impl ListedRule for Marked {
    type Ids = Exact;

    #[verus_spec]
    fn is(&self, id: &str) -> bool {
        self.id.as_str() == id
    }

    #[verus_spec]
    fn again(&self) -> Self {
        Self {
            id: self.id.as_str().to_owned(),
            uuids: copied(&self.uuids),
        }
    }
}
