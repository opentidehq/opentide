//! Which of the occurrences a correlation gives: every one, or one for each group and time frame.
use opentide_sigma::rule::Word;

use super::super::super::unknown;
use super::super::Whole;
use super::of_first;
use crate::form::{Choice, From, Keys, Limit, Order, Plan, Term};
use crate::words::{KeepTies, MissingKey};

impl Whole<'_> {
    /// Every occurrence, or one that the engine picks for each group and time frame, which is the
    /// product's to say (`occurrences`). A time frame that slides is the one that ends at the last
    /// event. Without an order all rows of a key are tied, so a `keep` with its ties has each.
    pub(super) fn kept(&self, all: Plan, keys: &[&Word]) -> Plan {
        let mut per: Vec<Term> = Vec::with_capacity(keys.len() + 1);
        for key in keys {
            per.push(Term::field(&of_first(key), None));
        }
        per.push(self.frame(Term::field("last", None), "last"));
        let why = unknown("occurrences");
        let ties = Choice::open(&why, KeepTies::All, KeepTies::Pick);
        all.keep(
            Limit::by(From::Engine, 1),
            Keys::by(per, MissingKey::Same),
            Order(Vec::new()),
        )
        .with("ties", ties)
    }
}
