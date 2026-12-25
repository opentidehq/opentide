//! What an entry of a search looks for, as a predicate, and as a box where nobody defines what it
//! says.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Field, Scalar, Value, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::comes::{comes, entry_say, list_say};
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

/// An entry of a map.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        comes(r, dialect, entry_say(*f)),
)]
pub(super) fn field(s: &Session<'_>, dialect: Dialect, f: &Field) -> Predicate {
    let made = match &f.name {
        _ if f.fault.is_some() => Err(fault(f)),
        Some(name) => entry::lowered(s, &name.text, f, dialect),
        None => keywords::searched(s, &f.values, &f.modifiers, f.at),
    };
    match made {
        Ok(made) => entry::put(s, made, f.at),
        Err(cannot) => {
            let first = match &f.name {
                Some(name) => Argument::Of(Term::field(&name.text, None)),
                None => Argument::Row,
            };
            // What the profile says of a modifier's box is of an entry that the language allows.
            let known = f.fault.is_none();
            undefined(s, cannot, first, &f.values, &f.modifiers, known, f.at)
        }
    }
}

/// A list of keywords without a key.
#[verus_verify(external_body)]
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
    ensures
        comes(r, dialect, list_say(values@)),
)]
pub(super) fn plain_keywords(s: &Session<'_>, values: &[Value], at: ByteSpan) -> Predicate {
    match keywords::searched(s, values, &[], at) {
        Ok(of) => entry::put(s, of, at),
        Err(cannot) => undefined(s, cannot, Argument::Row, values, &[], false, at),
    }
}

/// An entry that says nothing the language defines: a box over what it is about, its values and
/// its modifiers. `known` says that the profile's answers for a modifier's box may hold for it.
fn undefined(
    s: &Session<'_>,
    what: Cannot,
    first: Argument,
    values: &[Value],
    ms: &[Word],
    known: bool,
    at: ByteSpan,
) -> Predicate {
    let Cannot(name, why) = what;
    let mut known = known;
    let mut args = vec![first];
    let mut n = 0;
    while n < values.len() {
        match constant(&values[n].of) {
            Some(of) => args.push(Argument::Of(of)),
            // Two values that YAML reads as nothing of Sigma's are two questions.
            None => known = false,
        }
        n += 1;
    }
    let mut n = 0;
    while n < ms.len() {
        args.push(Argument::Named(
            "modifier".to_owned(),
            Term::text(&ms[n].text),
        ));
        n += 1;
    }
    let made = if known {
        signed(s, &name, why, args)
    } else {
        Boxed::new(&name, why, args)
    };
    super::comes::asked(s, made, at)
}

/// The box of a modifier, with what the profile says of its answers.
fn signed(s: &Session<'_>, name: &str, why: crate::form::Why, args: Vec<Argument>) -> Boxed {
    match s.profile.row("modifier", name).map(|row| &row.lowers) {
        Some(Lowers::Box(signature)) => signature.of(name, args),
        _ => Boxed::new(name, why, args),
    }
}

/// The box of an entry with an error: its modifiers, or what is wrong with its value.
fn fault(f: &Field) -> Cannot {
    match f.modifiers.last() {
        Some(last) => unsupported(&last.text),
        None => unsupported("value"),
    }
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
