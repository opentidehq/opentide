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
use crate::form::{Argument, Boxed, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{
    argument_gives, gives, lemma_box_gives, lemma_plain_gives, lemma_text_worth, second, worth,
};
use crate::words::{Depends, OnFailure, Repeats};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, column, lemma_one_is_settled, one};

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
    /// Where no page says what a read of it gives: the name that is read, in lower case.
    pub unsaid: Option<String>,
    /// Why no page says which of two columns it is, and the other one, where that is so.
    pub other: Option<(Unknown, String)>,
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
    /// The names of the rows that this `SELECT` read, where the rows have those too.
    pub before: Option<Vec<(String, Column)>>,
}

verus! {

impl Column {
    /// It as the meaning has it.
    pub open spec fn means(self) -> Named {
        Named {
            name: self.name@,
            holds: self.holds,
            unsaid: match self.unsaid {
                Some(name) => Some(name@),
                None => None,
            },
            other: match self.other {
                Some((why, name)) => Some((why.name(), name@)),
                None => None,
            },
        }
    }
}

/// What a term that reads a column has of a row, before a list of one is that value.
pub open spec fn raw(e: Env, of: Named, row: Record) -> Value {
    match (of.unsaid, of.other) {
        (Some(name), _) => meaning::unsaid_value(e, name, row),
        (None, Some((id, name))) if second(e, id) => one(column(Value::Map(row), name)),
        _ => one(column(Value::Map(row), of.name)),
    }
}

/// A list of one is its value once: what `value_of` says of a column is that of `raw`.
pub proof fn lemma_raw(q: meaning::Asked, of: Named)
    ensures
        one(raw(q.env, of, q.row)) == meaning::value_of(q, of),
        of.unsaid is None ==> raw(q.env, of, q.row) == meaning::value_of(q, of),
        one(meaning::value_of(q, of)) == meaning::value_of(q, of),
{
    lemma_one_is_settled(column(Value::Map(q.row), of.name));
    if let Some((_, name)) = of.other {
        lemma_one_is_settled(column(Value::Map(q.row), name));
    }
    if let Some(name) = of.unsaid {
        lemma_one_is_settled(meaning::unsaid_value(q.env, name, q.row));
    }
}

/// The names of the rows before, as the meaning has them.
pub open spec fn before_of(of: Option<Vec<(String, Column)>>) -> Option<Seq<(Seq<char>, Named)>> {
    match of {
        Some(names) => Some(names_of(names@)),
        None => None,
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
    #[verus_spec(r => ensures r.means() == (Named { name: name@, holds, unsaid: None, other: None }))]
    pub fn new(name: String, holds: Holds) -> Self {
        Self {
            name,
            holds,
            unsaid: None,
            other: None,
        }
    }

    /// The same column once more.
    #[verus_spec(r => ensures r.means() == self.means())]
    #[expect(
        clippy::manual_map,
        reason = "a proof reads a match, and `map` takes a closure with no contract"
    )]
    pub fn again(&self) -> Self {
        let unsaid = match &self.unsaid {
            Some(name) => Some(name.clone()),
            None => None,
        };
        let other = match &self.other {
            Some((why, name)) => Some((Unknown::new(&why.id, &why.reason), name.clone())),
            None => None,
        };
        Self {
            name: self.name.clone(),
            holds: self.holds,
            unsaid,
            other,
        }
    }

    /// A read of it.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope| admits(w.module, w.env) ==> #[trigger] worth(w, r, at, raw(w.env, self.means(), at.row)),
    )]
    pub fn term(&self) -> Term {
        if let Some(name) = &self.unsaid {
            let text = Term::text(name);
            proof_decl! { let ghost said = text; }
            let mut of = Boxed::new(
                "field",
                Why::Unresolved,
                vec![Argument::Of(text), Argument::Row],
            );
            of.reads = Some(Depends::Args);
            of.same_answer = Some(Repeats::Always);
            of.on_failure = Some(OnFailure::Missing);
            proof_decl! { let ghost asked = of; }
            let r = Term::boxed(of);
            proof! {
                assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, at, raw(w.env, self.means(), at.row)) by {
                    let args = seq![Value::Str(name@), Value::Map(visible(at.row))];
                    lemma_text_worth(w, said, at, name@);
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, raw(w.env, self.means(), at.row)) by {
                        let call = x->Opaque_0;
                        assert(box_says(asked, call));
                        assert(argument_says(asked.args@[0], call.args[0]));
                        assert(argument_says(asked.args@[1], call.args[1]));
                        assert forall|i: int| 0 <= i < args.len() implies argument_gives(w, #[trigger] call.args[i], at, args[i]) by {}
                        lemma_box_gives(w, call, at, args);
                    }
                }
            }
            return r;
        }
        let first = Term::field(&self.name, None);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] worth(w, first, at, one(column(Value::Map(at.row), self.name@))) by {
                assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies gives(w, x, at, one(column(Value::Map(at.row), self.name@))) by {
                    lemma_plain_gives(w, x, at, one(column(Value::Map(at.row), self.name@)));
                }
            }
        }
        match &self.other {
            Some((why, name)) => {
                proof_decl! { let ghost one_of = first; }
                let second_one = Term::field(name, None);
                proof_decl! { let ghost other_of = second_one; }
                let r = Term::open(why, first, second_one);
                proof! {
                    assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, raw(w.env, self.means(), at.row)) by {
                        let v = raw(w.env, self.means(), at.row);
                        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, v) by {
                            let of = x->Open_0.candidates->0;
                            assert(worth(w, one_of, at, one(column(Value::Map(at.row), self.name@))));
                            assert(says_term(other_of.formal(), of[1]));
                            lemma_plain_gives(w, of[1], at, one(column(Value::Map(at.row), name@)));
                            lemma_open_term_taken(w, x->Open_0, at, v);
                        }
                    }
                }
                r
            }
            None => first,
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

    /// A name that the rows at hand may not have: Exabeam is asked what it is in each.
    #[verus_spec(r => ensures r.means() == (Named { unsaid: Some(meaning::lower(written@)), ..meaning::field_of_event(written@) }))]
    pub fn unsaid(written: &str) -> Self {
        let mut of = Self::of_event(written);
        of.unsaid = Some(lower(written));
        of
    }

    /// A column of which `why`, one of the profile's open values, says whether it is this
    /// one or the one of another name.
    #[verus_spec(r =>
        ensures
            r.means() == (Named { other: Some((meaning::open_name(why@), name@)), ..self.means() }),
    )]
    pub fn or(self, why: &str, name: &str) -> Self {
        let mut id = "exabeam:".to_owned();
        id.push_str(why);
        proof! { assert(id@ =~= meaning::open_name(why@)); }
        Self {
            other: Some((Unknown::new(&id, &because(why)), name.to_owned())),
            ..self
        }
    }
}

/// Where the rows of a `SELECT` have a column of the rows that it read.
#[verus_spec(r => ensures r@ == meaning::before_name(name@))]
pub(super) fn before_name(name: &str) -> String {
    let mut r = if starts(name, "$") {
        "$before".to_owned()
    } else {
        "$before.".to_owned()
    };
    r.push_str(name);
    r
}

/// The column that a name is among those that were given: the last of the name.
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => meaning::last_named(names_of(names@), meaning::lower(written@)) == Some(of.means()),
            None => meaning::last_named(names_of(names@), meaning::lower(written@)) is None,
        },
)]
pub(super) fn last_named(names: &[(String, Column)], written: &str) -> Option<Column> {
    let small = lower(written);
    let mut i = names.len();
    proof_decl! { let ghost all = names_of(names@); }
    proof! { assert(all.take(i as int) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == names_of(names@),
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
        if same(&names[i].0, &small) {
            return Some(names[i].1.again());
        }
    }
    proof! { assert(all.take(0) =~= Seq::empty()); }
    None
}

/// The column that a name is where these names were given.
#[verus_spec(r => ensures r.means() == meaning::field_among(names_of(names@), written@))]
pub(super) fn field_among(names: &[(String, Column)], written: &str) -> Column {
    match last_named(names, written) {
        Some(of) => of,
        None => Column::of_event(written),
    }
}

#[verus_verify]
impl Shown {
    /// What no statement named: any result has the names of the events' rows.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.names@.len() == 0,
            !r.closed,
            r.before is None,
            names_of(r.names@) == Seq::<(Seq<char>, Named)>::empty(),
    )]
    pub(super) fn of_events() -> Self {
        let r = Self {
            names: Vec::new(),
            closed: false,
            before: None,
        };
        proof! { assert(names_of(r.names@) =~= Seq::<(Seq<char>, Named)>::empty()); }
        r
    }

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
            forall|q: meaning::Asked| q.shown == names_of(self.names@) && q.closed == self.closed && q.before == before_of(self.before)
                ==> r.means() == #[trigger] meaning::field_of(q, written@),
    )]
    pub fn column(&self, written: &str) -> Column {
        if let Some(of) = last_named(&self.names, written) {
            return of;
        }
        if !self.closed {
            return Column::of_event(written);
        }
        match &self.before {
            Some(before) => {
                let of = field_among(before, written);
                let now = of.name.clone();
                let was = Column {
                    name: before_name(&of.name),
                    ..of
                };
                was.or("not_selected", &now)
            }
            None => Column::unsaid(written),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn told(of: &Column) -> (&str, Holds, Option<&str>) {
        (&of.name, of.holds, of.unsaid.as_deref())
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
            ("time", Holds::Time, Some("time"))
        );
    }
}
