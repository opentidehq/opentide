//! Verus: pending #5318
//!
//! How the run's cache ([`Listings`](super::listing::Listings)) keeps a proved
//! listing ([`Held`]) and corrects it. What each function does is the proved
//! function it calls. They have a file of their own because nothing that Verus
//! does not read may stand beside the evidence of a listing (`tests/wire.rs`).

use opentide_compile::marker::Marked;

use crate::deploy::listed::{Gone, Held, Made, Place};
use crate::deploy::listing::{Listed, ListedRule};

impl<P: Place> Clone for Held<P> {
    fn clone(&self) -> Self {
        self.again()
    }
}

impl<P: Place> Clone for Made<P> {
    fn clone(&self) -> Self {
        self.again()
    }
}

impl<P: Place + Send + Sync + 'static> ListedRule for Made<P> {
    // unproved(pending #5318)
    fn is(&self, id: &str) -> bool {
        self.id() == id
    }
}

impl<P: Place> AsRef<str> for Gone<P> {
    fn as_ref(&self) -> &str {
        self.id()
    }
}

impl<P: Place + Send + Sync + 'static> Listed for Held<P> {
    type Rule = Marked;
    type Made = Made<P>;
    type Gone = Gone<P>;

    fn rules(&self) -> &[Marked] {
        self.as_rules()
    }

    fn add(&mut self, _id: &str, made: Made<P>) {
        Held::add(self, &made);
    }

    fn remove(&mut self, gone: &Gone<P>) {
        Held::remove(self, gone);
    }
}
