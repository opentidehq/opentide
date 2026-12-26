//! A constant of a condition, as the type of its field reads it when Falco loads
//! the rule.
//!
//! What is proved: what a constant is made of is worth what
//! [`meaning::reading`](super::meaning) says, and it is refused, or may be the
//! name of a list, exactly where that says so.
use std::net::IpAddr;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_open_term;
use vstd::prelude::*;

use super::field::Ty;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Reading, a_port, is_address, is_letter, is_name, is_service, network_in,
};
use super::number::{digits, letters, whole_number};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{constant_says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_plain_gives, value_in, worth};

/// What a constant is for a field.
#[verus_verify]
pub(super) enum Read {
    Of(Term),
    /// Falco refuses the rule.
    Refused,
    /// The MIR has no room for the number.
    TooGreat,
    /// It may be the name of a list that nobody gave.
    AList,
}

verus! {

/// Whether that is what a constant was read as.
pub open(super) spec fn is_read(w: World, at: Scope, of: Reading, r: Read) -> bool {
    match of {
        Reading::Is(v) => r matches Read::Of(term) && worth(w, term, at, v),
        Reading::Refused => r is Refused,
        Reading::TooGreat => r is TooGreat,
        Reading::AList => r is AList,
    }
}

/// Whether the bits of a type are some that a number can have.
pub open spec fn is_sized(ty: Ty) -> bool {
    ty matches Ty::Number { bits, .. } ==> 0 < bits <= 64
}

} // verus!

/// A constant as the type of its field reads it. `complete` says that no list of
/// the rule is missing.
#[verus_spec(r =>
    requires
        is_sized(ty),
    ensures
        forall|w: World, at: Scope, d: super::Definitions| meaning::is_complete(d) == complete ==>
            #[trigger] is_read(w, at, meaning::reading(w.env, d, ty, value@), r),
)]
pub(super) fn read(value: &str, ty: Ty, complete: bool) -> Read {
    let mut r = typed(value, ty);
    proof_decl! { let ghost first = r; }
    if !complete
        && (matches!(r, Read::Refused) || (matches!(ty, Ty::Port) && no_number(value)))
        && names_a_list(value, ty)
    {
        r = Read::AList;
    }
    proof! {
        assert forall|w: World, at: Scope, d: super::Definitions| meaning::is_complete(d) == complete implies
            #[trigger] is_read(w, at, meaning::reading(w.env, d, ty, value@), r) by {
            assert(is_read(w, at, meaning::typed(w.env, ty, value@), first));
            if !complete {
                let _ = meaning::may_be_a_list(d, ty, value@);
            }
        }
    }
    r
}

/// Whether a text has a character that is no digit.
#[verus_spec(r =>
    ensures
        r == (meaning::decimal(value@) is None),
)]
fn no_number(value: &str) -> bool {
    let all = letters(value);
    proof! { assert(all@.skip(0) =~= all@); }
    digits(all.as_slice(), 0).is_none()
}

/// The same where no list is missing.
#[verus_spec(r =>
    requires
        is_sized(ty),
    ensures
        forall|w: World, at: Scope| #[trigger] is_read(w, at, meaning::typed(w.env, ty, value@), r),
)]
pub(super) fn typed(value: &str, ty: Ty) -> Read {
    match ty {
        Ty::Text | Ty::Bytes | Ty::Unknown => plain(Constant::Text(value.to_owned())),
        Ty::Number { signed, bits } => number(value, signed, bits),
        Ty::Port => port(value),
        Ty::Bool => {
            if value == "true" {
                plain(Constant::Bool(true))
            } else if value == "false" {
                plain(Constant::Bool(false))
            } else {
                Read::Refused
            }
        }
        Ty::Address => {
            if address(value).is_none() {
                return Read::Refused;
            }
            written_address(value)
        }
        Ty::Network => match network(value) {
            Some(of) => plain(Constant::Text(of)),
            None => Read::Refused,
        },
    }
}

/// A constant that is its value.
#[verus_spec(r =>
    requires
        value_in(of) is Some,
    ensures
        forall|w: World, at: Scope| #[trigger] is_read(w, at, Reading::Is(value_in(of)->0), r),
)]
fn plain(of: Constant) -> Read {
    proof_decl! { let ghost given = of; }
    let r = Term::constant(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] is_read(w, at, Reading::Is(value_in(given)->0), Read::Of(r)) by {
            lemma_constant_worth(w, given, r, at);
        }
    }
    Read::Of(r)
}

/// A whole number, where the MIR has room for it: one of 64 bits without a sign
/// may be past what it has.
#[verus_spec(r =>
    requires
        0 < bits <= 64,
    ensures
        forall|w: World, at: Scope| #[trigger] is_read(w, at, meaning::typed(w.env, Ty::Number { signed, bits }, value@), r),
)]
#[allow(clippy::cast_possible_truncation, reason = "it is proved to fit")]
fn number(value: &str, signed: bool, bits: u8) -> Read {
    let Some(n) = whole_number(value, signed, bits) else {
        return Read::Refused;
    };
    if n > 0x7fff_ffff_ffff_ffff {
        return Read::TooGreat;
    }
    proof! { super::number::lemma_least(meaning::in_64_bits(meaning::whole(value@)->0, signed), signed, bits); }
    plain(Constant::Int(n as i64))
}

/// A port, by its number or by the name of its service.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] is_read(w, at, meaning::typed(w.env, Ty::Port, value@), r),
)]
#[allow(clippy::cast_possible_truncation, reason = "it is proved to fit")]
fn port(value: &str) -> Read {
    let all = letters(value);
    proof! { assert(all@.skip(0) =~= all@); }
    match digits(all.as_slice(), 0) {
        Some(n) if n <= 0x7fff_ffff => plain(Constant::Int((n % 0x1_0000) as i64)),
        _ if names_a_service(all.as_slice()) => service_port(value),
        _ => Read::Refused,
    }
}

/// An address that a text writes.
#[verus_spec(r =>
    requires
        is_address(value@),
    ensures
        forall|w: World, at: Scope| #[trigger] is_read(w, at, meaning::typed(w.env, Ty::Address, value@), r),
)]
fn written_address(value: &str) -> Read {
    let of = Constant::Ip(value.to_owned());
    proof_decl! { let ghost says = of.says(); }
    let r = Term::constant(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] is_read(w, at, meaning::typed(w.env, Ty::Address, value@), Read::Of(r)) by {
            let v = meaning::typed(w.env, Ty::Address, value@)->Is_0;
            crate::told::lemma_typed(says.0, "ip"@);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, v) by {
                reveal(opentide_semantics::form::constant);
                assert(constant_says(says, x->Const_0));
                lemma_plain_gives(w, x, at, v);
            }
        }
    }
    Read::Of(r)
}

/// The port of a service, which the host that runs Falco looks up.
#[verus_spec(r =>
    ensures
        r matches Read::Of(term) && forall|w: World, at: Scope| #[trigger] worth(w, term, at, meaning::port_of(w.env, service@)),
)]
fn service_port(service: &str) -> Read {
    let mut id = "falco:service_port:".to_owned();
    id.push_str(service);
    proof! { assert(id@ =~= a_port(service@)); }
    let r = Term::any(&Unknown::new(&id, &because("service_port")));
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, meaning::port_of(w.env, service@)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, meaning::port_of(w.env, service@)) by {
                reveal(gives);
                broadcast use lemma_open_term;
            }
        }
    }
    Read::Of(r)
}

/// What the profile says of a value nobody states.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
pub(super) fn because(of: &str) -> String {
    super::profile().map_or_else(
        |wrong| wrong.0.clone(),
        |profile| profile.unknown(of).reason,
    )
}

/// How many bits the address has that a text writes: a point makes it one of
/// version 4.
// unproved(library): `std` reads the address
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some == is_address(value@),
)]
fn address(value: &str) -> Option<u8> {
    let of: IpAddr = value.parse().ok()?;
    let bits = if of.is_ipv4() { 32 } else { 128 };
    (of.is_ipv4() == value.contains('.')).then_some(bits)
}

/// A network in its written form, with its length as a number.
// unproved(library): `std` reads the address
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match network_in(value@) {
            Some(of) => r matches Some(it) && it@ == of,
            None => r is None,
        },
)]
fn network(value: &str) -> Option<String> {
    let (of, length) = value.split_once('/')?;
    let most = address(of)?;
    let length = length.parse::<u8>().ok()?;
    (length <= most).then(|| format!("{of}/{length}"))
}

/// Whether a text that is no number may be the name of a service: visible
/// characters, a letter among them.
#[verus_spec(r =>
    ensures
        r == is_service(of@),
)]
fn names_a_service(of: &[char]) -> bool {
    let mut any = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            any == (exists|k: int| 0 <= k < i && is_letter(#[trigger] of@[k])),
            forall|k: int| 0 <= k < i ==> '!' <= #[trigger] of@[k] <= '~',
        decreases of@.len() - i
    ))]
    while i < of.len() {
        let c = of[i];
        if !('!'..='~').contains(&c) {
            return false;
        }
        any = any || c.is_ascii_alphabetic();
        i += 1;
    }
    any
}

/// Whether a value may be the name of a list, for a field that takes no text.
#[verus_spec(r =>
    ensures
        forall|d: super::Definitions| !meaning::is_complete(d) ==> r == #[trigger] meaning::may_be_a_list(d, ty, value@),
)]
fn names_a_list(value: &str, ty: Ty) -> bool {
    let all = letters(value);
    if all.is_empty() || all[0].is_ascii_digit() {
        return false;
    }
    let mut under = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == value@,
            i <= all@.len(),
            under == (exists|k: int| 0 <= k < i && #[trigger] all@[k] == '_'),
            forall|k: int| 0 <= k < i ==> is_letter(#[trigger] all@[k]) || all@[k] == '_' || '0' <= all@[k] <= '9',
        decreases all@.len() - i
    ))]
    while i < all.len() {
        let c = all[i];
        if !(c.is_ascii_alphanumeric() || c == '_') {
            return false;
        }
        under = under || c == '_';
        i += 1;
    }
    match ty {
        Ty::Text | Ty::Bytes | Ty::Unknown => false,
        // Names of services have no underscore.
        Ty::Port => under,
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::{address, because, network};

    #[test]
    fn a_reason_is_the_profiles() {
        let profile = crate::falco::profile().expect("the profile");
        for name in ["field_type", "in_of_numbers", "service_port"] {
            let reason = because(name);
            assert_eq!(reason, profile.unknown(name).reason, "{name}");
            assert!(!reason.starts_with("The profile "), "{reason}");
        }
    }

    #[test]
    fn an_address_has_the_bits_its_text_says() {
        assert_eq!(address("10.0.0.1"), Some(32));
        assert_eq!(address("::1"), Some(128));
        for none in [
            "::ffff:1.2.3.4",
            "010.0.0.1",
            "10.0.0",
            "10.0.0.1/8",
            "localhost",
            "",
        ] {
            assert_eq!(address(none), None, "{none}");
        }
    }

    #[test]
    fn a_network_is_an_address_and_a_length_it_has_room_for() {
        for (text, of) in [
            ("10.0.0.0/8", "10.0.0.0/8"),
            ("10.0.0.0/08", "10.0.0.0/8"),
            ("10.0.0.1/32", "10.0.0.1/32"),
            ("::1/128", "::1/128"),
        ] {
            assert_eq!(network(text).as_deref(), Some(of), "{text}");
        }
        for none in [
            "10.0.0.0",
            "10.0.0.0/",
            "10.0.0.0/33",
            "10.0.0.0/264",
            "10.0.0.0/ 8",
            "::/129",
            "a/8",
        ] {
            assert_eq!(network(none), None, "{none}");
        }
    }
}
