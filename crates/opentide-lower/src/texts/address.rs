//! Addresses and networks in the texts of a query.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{ip_text, place, read_address, read_network, short_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::digits_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// Whether an address of IPv6 is one of IPv4, `::ffff:10.0.0.1`: the two are one to
/// Elasticsearch.
pub open spec fn is_mapped(n: nat) -> bool {
    n / 0x1_0000_0000 == 0xffff
}

/// Whether a text is one address.
pub closed spec fn one_address(text: Text) -> bool {
    read_address(text) is Some
}

/// Whether a text is an address or a network of them, as a module reads one too. A network
/// of IPv4 addresses written as those of IPv6 is none: Elasticsearch refuses it.
pub closed spec fn is_address(text: Text) -> bool {
    match read_network(text) {
        Some((six, n, Some(_))) => !(six && is_mapped(n)),
        Some(_) => true,
        None => false,
    }
}

/// Whether a text is a network that Elasticsearch refuses, or reads and a module does not:
/// one whose length is not written plainly (`/08`, `/+8`) or is too long, or of IPv4
/// addresses as those of IPv6.
pub closed spec fn odd(text: Text) -> bool {
    let at = place(text, '/');
    at < text.len() && {
        let (of, length) = (text.take(at as int), text.skip(at as int + 1));
        let most: nat = if of.contains(':') {
            128
        } else {
            32
        };
        ||| short_number(length, 3) != Some(length.len())
        ||| digits_value(length) > most
        ||| read_address(of) matches Some((true, n)) && is_mapped(n)
    }
}

/// The same of one that begins with an address: a field of unknown mapping may hold paths,
/// which have a `/` too.
pub closed spec fn odd_address(text: Text) -> bool {
    odd(text) && read_address(text.take(place(text, '/') as int)) is Some
}

/// How an address or a network of one kind is written: one of IPv4 as such.
pub closed spec fn own_address(text: Text) -> Text {
    match read_address(text) {
        Some((true, n)) if is_mapped(n) => ip_text(false, n % 0x1_0000_0000),
        _ => text,
    }
}

/// Whether a network of IPv6 has every address of IPv4, each as the one it maps to.
pub closed spec fn has_every_ipv4_in(text: Text) -> bool {
    match read_network(text) {
        Some((true, n, Some(long))) => long <= 96 && n / pow2((128 - long) as nat)
            == 0xffff_0000_0000nat / pow2((128 - long) as nat),
        _ => false,
    }
}

} // verus!
