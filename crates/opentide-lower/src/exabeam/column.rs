//! The column that a field of a query is, in the rows at hand.
//!
//! What is proved: it is what `meaning::field_of` says, for every name. What the
//! Common Information Model lists is the catalogue's.

use opentide_exabeam::catalog::{Catalog, FieldKind};
use vstd::prelude::*;

use super::glyphs::{is, lower, same, starts};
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

/// What the profile says of an open value.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
pub(super) fn because(name: &str) -> String {
    super::profile().map_or_else(|wrong| wrong.0.clone(), |of| of.unknown(name).reason)
}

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

    /// The same column once more.
    #[verus_spec(r => ensures r.means() == self.means())]
    #[expect(
        clippy::manual_map,
        reason = "a proof reads a match, and `map` takes a closure with no contract"
    )]
    fn again(&self) -> Self {
        let unsaid = match &self.unsaid {
            Some(why) => Some(Unknown::new(&why.id, &why.reason)),
            None => None,
        };
        Self {
            name: self.name.clone(),
            holds: self.holds,
            unsaid,
        }
    }

    /// A read of it.
    #[verus_spec(r =>
        ensures
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> match self.unsaid {
                Some(why) => x matches means::Term::Open(of) && of.id == why.name() && of.candidates is None,
                None => x == means::Term::Field(self.name@, None),
            },
    )]
    pub fn term(&self) -> Term {
        match &self.unsaid {
            Some(why) => Term::any(why),
            None => Term::field(&self.name, None),
        }
    }

    /// The column a field of an event is.
    #[verus_spec(r => ensures r.means() == meaning::field_of_event(written@))]
    pub fn of_event(written: &str) -> Self {
        let small = lower(written);
        if same(&small, "approxlogtime") {
            Self::new("$time".to_owned(), Holds::Time)
        } else if same(&small, "ingest_time") {
            Self::new("$arrived".to_owned(), Holds::Time)
        } else if same(&small, "time") || same(&small, "raw_log_time") {
            Self::new(small, Holds::Time)
        } else {
            match catalogued(written) {
                Some((spelled, holds)) => Self::new(spelled, holds),
                // "Search supports only custom fields with data type string."
                None if starts(&small, "c_") => Self::new(written.to_owned(), Holds::Text),
                None => Self::new(written.to_owned(), Holds::Unknown),
            }
        }
    }

    /// A name that the rows at hand may not have, `why` being one of the profile's
    /// open values: each name has an answer of its own.
    #[verus_spec(r => ensures r.means() == (Named { unsaid: Some(meaning::open_name(why@) + ":"@ + meaning::lower(written@)), ..meaning::field_of_event(written@) }))]
    pub fn unsaid(written: &str, why: &str) -> Self {
        let mut id = "exabeam:".to_owned();
        id.push_str(why);
        id.push(':');
        let small = lower(written);
        id.push_str(&small);
        proof! {
            reveal_strlit(":");
            assert(id@ =~= meaning::open_name(why@) + ":"@ + meaning::lower(written@));
        }
        let mut of = Self::of_event(written);
        of.unsaid = Some(Unknown::new(&id, &because(why)));
        of
    }
}

#[verus_verify]
impl Shown {
    /// Whether a statement gave a column this name.
    #[verus_spec(r =>
        ensures
            r == exists|i: int|
                0 <= i < names_of(self.names@).len() && (#[trigger] names_of(self.names@)[i]).0
                    == meaning::lower(name@),
    )]
    pub fn has(&self, name: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.names@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] names_of(self.names@)[k]).0 != meaning::lower(name@),
            decreases self.names@.len() - i
        ))]
        while i < self.names.len() {
            if is(name, &self.names[i].0) {
                proof! { assert(names_of(self.names@)[i as int].0 == meaning::lower(name@)); }
                return true;
            }
            i += 1;
        }
        false
    }

    /// The column that a name is.
    #[verus_spec(r =>
        ensures
            forall|q: meaning::Asked| q.shown == names_of(self.names@) && q.closed == self.closed ==> r.means() == #[trigger] meaning::field_of(q, written@),
    )]
    pub fn column(&self, written: &str) -> Column {
        let small = lower(written);
        let mut i = self.names.len();
        proof_decl! { let ghost all = names_of(self.names@); }
        proof! { assert(all.take(i as int) =~= all); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.names@.len(),
                all == names_of(self.names@),
                small@ == meaning::lower(written@),
                meaning::last_named(all, small@) == meaning::last_named(all.take(i as int), small@),
            decreases i
        ))]
        while i > 0 {
            proof! {
                assert(all.take(i as int).last() == all[i - 1]);
                assert(all.take(i as int).drop_last() =~= all.take(i - 1));
            }
            i -= 1;
            if same(&self.names[i].0, &small) {
                return self.names[i].1.again();
            }
        }
        proof! { assert(all.take(0) =~= Seq::empty()); }
        if self.closed {
            Column::unsaid(written, "not_selected")
        } else {
            Column::of_event(written)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn told(of: &Column) -> (&str, Holds, Option<&str>) {
        (
            &of.name,
            of.holds,
            of.unsaid.as_ref().map(|why| why.id.as_str()),
        )
    }

    #[test]
    fn a_field_of_an_event_is_a_column_in_any_case() {
        for (written, name, holds) in [
            ("ApproxLogTime", "$time", Holds::Time),
            ("Ingest_Time", "$arrived", Holds::Time),
            ("TIME", "time", Holds::Time),
            ("raw_log_time", "raw_log_time", Holds::Time),
            ("C_Mine", "C_Mine", Holds::Text),
            ("No_Such_Field", "No_Such_Field", Holds::Unknown),
        ] {
            assert_eq!(told(&Column::of_event(written)), (name, holds, None));
        }
    }

    /// One field of each type that the Common Information Model has.
    #[test]
    fn a_field_holds_what_the_catalogue_says() {
        for (written, holds) in [
            ("Access", Holds::Text),
            ("DEST_PORT", Holds::Number),
            ("is_executable", Holds::Bool),
            ("start_time", Holds::Time),
            ("SRC_IP", Holds::Address),
            ("added_permissions", Holds::List),
        ] {
            let column = Column::of_event(written);
            assert_eq!(
                (column.name, column.holds),
                (written.to_ascii_lowercase(), holds)
            );
        }
    }

    #[test]
    fn the_last_column_of_a_name_wins() {
        let mut shown = Shown::default();
        shown
            .names
            .push(("n".to_owned(), Column::new("a".to_owned(), Holds::Text)));
        shown
            .names
            .push(("n".to_owned(), Column::new("b".to_owned(), Holds::Number)));
        assert!(shown.has("N") && !shown.has("m"));
        assert_eq!(told(&shown.column("N")), ("b", Holds::Number, None));
        assert_eq!(told(&shown.column("TIME")), ("time", Holds::Time, None));
        shown.closed = true;
        assert_eq!(
            told(&shown.column("TIME")),
            ("time", Holds::Time, Some("exabeam:not_selected:time"))
        );
    }
}
