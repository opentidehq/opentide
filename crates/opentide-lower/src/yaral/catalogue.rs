//! What the UDM catalogue answers, as a proof takes it: the message of a
//! source, a field of a message, and the zero value of what a path reads. Each
//! is what the schema of the meaning says, or claims nothing.
use opentide_yaral::catalog::{TypeKind, Udm};
use vstd::prelude::*;

use super::fields::{Root, Zero};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{self, Typing, root_message};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::field_typing;
#[cfg(verus_keep_ghost)]
use super::spelled::{has_member, member, message_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

/// The type of what a path has read so far; none where the catalogue does not
/// have it.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(super) struct At(Option<TypeKind<'static>>);

verus! {

/// The message that is looked in, where the type is one.
pub(super) uninterp spec fn message_of(at: At) -> Option<Text>;

/// Whether the type is an enum.
pub(super) uninterp spec fn enum_at(at: At) -> bool;

/// Whether the type has no letters: a number, a boolean or a message.
pub(super) uninterp spec fn plain_at(at: At) -> bool;

/// Whether a type of the schema has no letters.
pub(super) open spec fn is_plain(typing: Typing) -> bool {
    typing is Int || typing is Real || typing is Bool || typing is Message
}

/// Whether a zero value is that of such a type.
pub(super) open spec fn zero_is_plain(zero: Zero) -> bool {
    zero is Int || zero is Real || zero is Bool || zero is Message
}

/// Whether a zero value is that of an enum.
pub(super) open spec fn zero_of_enum(zero: Zero) -> bool {
    zero is Enum || zero is EnumOpen
}

/// The source of the meaning that a source of the lowering is.
pub(super) open spec fn meant(root: Root) -> asked::Root {
    match root {
        Root::Event => asked::Root::Udm,
        Root::Entity => asked::Root::Graph,
        Root::Detection => asked::Root::Detection,
    }
}

} // verus!

/// The message that the paths of a source start in.
// unproved(library): `Udm` holds the catalogue's tables
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        message_of(r) == Some(root_message(meant(root))),
        !enum_at(r),
)]
pub(super) fn start_at(root: Root) -> At {
    let (message, _) = Udm::cached().root_for(match root {
        Root::Event => "udm",
        Root::Entity => "graph",
        Root::Detection => "detection",
    });
    At(Some(TypeKind::Message(message)))
}

/// A type that the catalogue does not have.
// unproved(library): it makes the one value that says so
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        message_of(r) is None,
        !enum_at(r),
        !plain_at(r),
)]
pub(super) fn nowhere() -> At {
    At(None)
}

/// A field of the message looked in: whether it is repeated, and its type.
// unproved(library): `Udm` holds the catalogue's tables
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        (message_of(r.1), r.0) == member(message_of(at), name@),
        message_of(at) matches Some(message) ==> message_of(r.1) == message_in(
            field_typing(message, name@).0,
        ),
        enum_at(r.1) == (message_of(at) matches Some(message) && field_typing(
            message,
            name@,
        ).0 is Enum),
        plain_at(r.1) ==> (message_of(at) matches Some(message) && is_plain(
            field_typing(message, name@).0,
        )),
)]
pub(super) fn field_of(at: At, name: &str) -> (bool, At) {
    let field = match at.0 {
        Some(TypeKind::Message(m)) => m.fields.iter().find(|f| f.name == name),
        _ => None,
    };
    let repeated = field.is_some_and(|f| f.repeated);
    (repeated, At(field.map(|f| Udm::cached().kind_of(f))))
}

/// Whether the message looked in has a field.
// unproved(library): `Udm` holds the catalogue's tables
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == has_member(message_of(at), name@),
)]
pub(super) fn has_field(at: At, name: &str) -> bool {
    matches!(at.0, Some(TypeKind::Message(m)) if m.fields.iter().any(|f| f.name == name))
}

/// Whether the type is a time, whose `seconds` are read of it where the event has no
/// column of them.
// unproved(library): `Udm` holds the catalogue's tables
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == (message_of(at) == Some("google.protobuf.Timestamp"@)),
)]
pub(super) fn is_time(at: At) -> bool {
    matches!(at.0, Some(TypeKind::Message(m)) if m.name == "google.protobuf.Timestamp")
}

/// The zero value of what a path reads; `mapped` where that is under a key,
/// whose values are free text.
// unproved(vendor): the catalogue's scalar types and enum values are Google's
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        zero_of_enum(r) == (enum_at(at) && !mapped),
        zero_is_plain(r) ==> plain_at(at) && !mapped,
)]
pub(super) fn zero_at(at: At, mapped: bool) -> Zero {
    match at.0 {
        _ if mapped => Zero::Text,
        Some(TypeKind::Scalar("bool")) => Zero::Bool,
        Some(TypeKind::Scalar("double" | "float")) => Zero::Real,
        Some(TypeKind::Scalar("string" | "bytes")) => Zero::Text,
        Some(TypeKind::Scalar(_)) => Zero::Int,
        Some(TypeKind::Enum(_, values)) => match values.first() {
            Some(first) if first.contains("UNSPECIFIED") || first.contains("UNKNOWN") => {
                Zero::Enum(values)
            }
            _ => Zero::EnumOpen(values),
        },
        Some(TypeKind::Message(_)) => Zero::Message,
        Some(TypeKind::Free) | None => Zero::Open,
    }
}

#[cfg(test)]
mod tests {
    use super::{Root, Zero, field_of, has_field, is_time, nowhere, start_at, zero_at};

    #[test]
    fn a_source_starts_in_its_message() {
        for (root, field) in [
            (Root::Event, "principal"),
            (Root::Entity, "entity"),
            (Root::Detection, "detection"),
        ] {
            assert!(has_field(start_at(root), field), "{field}");
        }
    }

    #[test]
    fn a_field_says_whether_it_is_repeated_and_what_it_is() {
        let event = start_at(Root::Event);
        let (repeated, about) = field_of(event, "about");
        assert!(repeated && has_field(about, "hostname"));
        let (repeated, principal) = field_of(event, "principal");
        assert!(!repeated && has_field(principal, "ip"));
        let (repeated, none) = field_of(event, "no_such_field");
        assert!(!repeated && !has_field(none, "ip"));
        assert!(!has_field(nowhere(), "ip"));
    }

    #[test]
    fn a_zero_is_of_the_type() {
        let event = start_at(Root::Event);
        let (_, principal) = field_of(event, "principal");
        assert_eq!(zero_at(principal, false), Zero::Message);
        assert_eq!(
            zero_at(field_of(principal, "hostname").1, false),
            Zero::Text
        );
        assert_eq!(zero_at(field_of(principal, "port").1, false), Zero::Int);
        let (_, metadata) = field_of(event, "metadata");
        let (_, kind) = field_of(metadata, "event_type");
        assert!(matches!(zero_at(kind, false), Zero::Enum(_)));
        assert_eq!(zero_at(kind, true), Zero::Text);
        // The parts of a time are whole numbers or nothing: no enum, no message.
        let (_, time) = field_of(metadata, "event_timestamp");
        assert!(is_time(time) && !is_time(metadata) && !is_time(nowhere()));
        for part in ["seconds", "nanos"] {
            let (_, of) = field_of(time, part);
            assert!(matches!(zero_at(of, false), Zero::Int | Zero::Open));
        }
        assert_eq!(zero_at(nowhere(), false), Zero::Open);
        assert_eq!(zero_at(nowhere(), true), Zero::Text);
    }
}
