//! The column that a field of a query is, in the rows at hand.
//!
//! What is proved: it is what `meaning::field_of` says, for every name. What the
//! Common Information Model lists is the catalogue's.

use opentide_exabeam::catalog::{Catalog, FieldKind};
use vstd::prelude::*;

use super::glyphs::{is, lower, starts};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Named};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

/// What a field holds, as far as a test cares.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Holds {
    /// Text.
    Text,
    /// A number.
    Number,
    /// A boolean.
    Bool,
    /// An instant.
    Time,
    /// An address.
    Address,
    /// Several values.
    List,
    /// Nobody says.
    Unknown,
}

/// A field as a column of the rows at hand.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Column {
    /// The column.
    pub name: String,
    /// What it holds.
    pub holds: Holds,
    /// Why no page says what a read of it gives, where that is so.
    pub unsaid: Option<Unknown>,
}

/// The names that a statement gave its result.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub struct Shown {
    /// Each in lower case, the last of a name counting.
    pub names: Vec<(String, Column)>,
    /// Whether the result has only the columns that a `SELECT` lists.
    pub closed: bool,
}

verus! {

impl Column {
    /// It as the meaning has it.
    pub open spec fn means(self) -> Named {
        Named {
            name: self.name@,
            holds: self.holds,
            unsaid: match self.unsaid {
                Some(why) => Some(why.name()),
                None => None,
            },
        }
    }
}

/// Such names, as the meaning has them.
pub open spec fn names_of(of: Seq<(String, Column)>) -> Seq<(Seq<char>, Named)> {
    of.map_values(|one: (String, Column)| (one.0@, one.1.means()))
}

} // verus!

/// The field of the Common Information Model that a name is, in any case.
// unproved(library): it reads the catalogue, a table of the crate `opentide_exabeam`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some((spelled, holds)) => meaning::catalogued(name@) == Some((spelled@, holds)),
            None => meaning::catalogued(name@) is None,
        },
)]
fn catalogued(name: &str) -> Option<(String, Holds)> {
    Catalog::cached().field(name).map(|field| {
        let holds = match field.kind() {
            FieldKind::String => Holds::Text,
            FieldKind::Number => Holds::Number,
            FieldKind::Boolean => Holds::Bool,
            FieldKind::Datetime => Holds::Time,
            FieldKind::Ip => Holds::Address,
            FieldKind::Other if field.ty == "array" => Holds::List,
            FieldKind::Other => Holds::Text,
        };
        (field.name.clone(), holds)
    })
}

#[verus_verify]
impl Column {
    /// A column that the rows at hand have.
    #[verus_spec(r => ensures r.means() == (Named { name: name@, holds, unsaid: None }))]
    pub fn new(name: String, holds: Holds) -> Self {
        Self {
            name,
            holds,
            unsaid: None,
        }
    }

    /// A read of it.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> match self.unsaid {
                Some(why) => x matches means::Term::Open(of) && of.id == why.name() && of.candidates is None,
                None => x == means::Term::Field(self.name@, None),
            },
    )]
    pub fn term(&self) -> Term {
        unimplemented!()
    }

    /// The column a field of an event is.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r.means() == meaning::field_of_event(written@))]
    pub fn of_event(written: &str) -> Self {
        unimplemented!()
    }

    /// A name that the rows at hand may not have, `why` being one of the profile's
    /// open values: each name has an answer of its own.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r.means() == (Named { unsaid: Some(meaning::open_name(why@) + ":"@ + meaning::lower(written@)), ..meaning::field_of_event(written@) }))]
    pub fn unsaid(written: &str, why: &str) -> Self {
        unimplemented!()
    }
}

#[verus_verify]
impl Shown {
    /// Whether a statement gave a column this name.
    // unproved(pending #5250): the stages read it, which are not proved yet
    #[verus_verify(external_body)]
    pub fn has(&self, name: &str) -> bool {
        self.names.iter().any(|(of, _)| is(name, of))
    }

    /// The column that a name is.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: meaning::Asked| q.shown == names_of(self.names@) && q.closed == self.closed ==> r.means() == #[trigger] meaning::field_of(q, written@),
    )]
    pub fn column(&self, written: &str) -> Column {
        unimplemented!()
    }
}
