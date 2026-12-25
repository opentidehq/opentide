//! What a search looks for, as predicates, and as a box where nobody defines what it says.
use opentide_core::ByteSpan;
use opentide_sigma::Dialect as Taxonomy;
use opentide_sigma::rule::{Field, Scalar, Value};

use super::what::{Cannot, unsupported};
use super::{entry, keywords};
use crate::form::{Argument, Boxed, Constant, Json, Predicate, Term, list, object, text};
use crate::profile::{Lowers, Profile};
use crate::session::Session;
use crate::words::Dialect;

/// One of several values, by an open value's name.
pub(super) fn open(profile: &Profile, name: &str, candidates: Vec<Json>) -> Json {
    let why = profile.unknown(name);
    object(vec![
        ("open", list(candidates)),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ])
}

/// Makes predicates of entries.
pub(super) struct Tests<'s, 'q> {
    pub(super) session: &'s Session<'q>,
    pub(super) dialect: Taxonomy,
}

impl Tests<'_, '_> {
    pub(super) fn put(&self, of: Predicate, at: ByteSpan) -> Predicate {
        entry::put(self.session, of, at)
    }

    /// A part that is not lowered.
    pub(super) fn cannot(&self, what: Cannot, args: Vec<Argument>, at: ByteSpan) -> Predicate {
        let Cannot(name, why) = what;
        let row = self.session.profile.row("modifier", &name);
        let made = match row.map(|row| &row.lowers) {
            Some(Lowers::Box(signature)) => signature.of(&name, args),
            _ => Boxed::new(&name, why, args),
        };
        let term = Term::boxed(made).at(self.session.place(at), self.session.via());
        self.put(Predicate::truth(term), at)
    }

    /// An entry of a map.
    pub(super) fn field(&self, field: &Field) -> Predicate {
        let dialect = match self.dialect {
            Taxonomy::Standard => Dialect::Pcre,
            Taxonomy::HarfangLab => Dialect::Rust,
        };
        let made = match &field.name {
            _ if field.fault.is_some() => Err(fault(field)),
            Some(name) => entry::lowered(self.session, &name.text, field, dialect),
            None => keywords::searched(self.session, &field.values, &field.modifiers, field.at),
        };
        match made {
            Ok(made) => self.put(made, field.at),
            Err(cannot) => {
                let first = match &field.name {
                    Some(name) => Argument::Of(Term::field(&name.text, None)),
                    None => Argument::Row,
                };
                self.cannot(cannot, arguments(first, &field.values), field.at)
            }
        }
    }

    /// A list of keywords without a key.
    pub(super) fn plain_keywords(&self, values: &[Value], at: ByteSpan) -> Predicate {
        match keywords::searched(self.session, values, &[], at) {
            Ok(of) => self.put(of, at),
            Err(cannot) => self.cannot(cannot, arguments(Argument::Row, values), at),
        }
    }
}

/// What a box is asked about, and the values the rule gives it.
fn arguments(first: Argument, values: &[Value]) -> Vec<Argument> {
    let mut out = vec![first];
    out.extend(
        values
            .iter()
            .filter_map(|v| constant(&v.of))
            .map(Argument::Of),
    );
    out
}

/// The box of an entry with an error: its modifiers, or what is wrong with its value.
fn fault(field: &Field) -> Cannot {
    let name = field.modifiers.last().map_or("value", |m| m.text.as_str());
    unsupported(name)
}

/// A value as a constant.
pub(super) fn constant(of: &Scalar) -> Option<Term> {
    Some(Term::constant(match of {
        Scalar::Null => Constant::Missing,
        Scalar::Bool(b) => Constant::Bool(*b),
        Scalar::Int(n) => Constant::Int(*n),
        Scalar::Real(x) => Constant::Real(*x),
        Scalar::Text(text) => Constant::Text(text.clone()),
        Scalar::Unread => return None,
    }))
}
