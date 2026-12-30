//! Addresses and networks in the texts of a query.

use opentide_mir::spelled::{characters, digits, part, whole};
use opentide_mir::{Network, Value, as_text, network};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{
    colons, dotted, gap, groups, hex_leading, ip_text, place, read_address, read_network,
    short_number, some_groups,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::hex_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, int_text, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

use super::number::place_of;

/// Whether an address of IPv6 is one of IPv4.
#[verus_spec(r =>
    ensures
        r == is_mapped(n as nat),
)]
fn mapped(n: u128) -> bool {
    n / 0x1_0000_0000 == 0xffff
}

/// Whether a text is one address.
#[verus_spec(r =>
    ensures
        r == one_address(text@),
)]
pub(crate) fn is_one_address(text: &str) -> bool {
    proof! {
        if read_address(text@) is Some {
            lemma_no_mark(text@, '/');
            lemma_without(text@, '/');
        }
    }
    matches!(network(text), Some(Network { prefix: None, .. }))
}

/// Whether a text is an address or a network of them.
#[verus_spec(r =>
    ensures
        r == is_address(text@),
)]
pub(crate) fn addressed(text: &str) -> bool {
    match network(text) {
        Some(Network {
            six,
            number,
            prefix: Some(_),
        }) => !(six && mapped(number)),
        Some(_) => true,
        None => false,
    }
}

/// How an address of one kind is written.
#[verus_spec(r =>
    ensures
        r@ == own_address(text@),
)]
pub(crate) fn as_own(text: &str) -> String {
    proof! {
        if read_address(text@) is Some {
            lemma_no_mark(text@, '/');
            lemma_without(text@, '/');
        }
    }
    let mapped_to = match network(text) {
        Some(Network {
            six: true,
            number,
            prefix: None,
        }) if mapped(number) => as_text(&Value::Ip(false, number % 0x1_0000_0000)),
        _ => None,
    };
    if let Some(own) = mapped_to {
        return own;
    }
    let s = characters(text);
    let at = place_of(s.as_slice(), '/');
    if s.len() - at < 2 {
        return text.to_owned();
    }
    let from = if s[at + 1] == '+' { at + 2 } else { at + 1 };
    let mut own = part(s.as_slice(), 0, at + 1);
    own.push_str(&part(
        s.as_slice(),
        after_zeros(s.as_slice(), from),
        s.len(),
    ));
    own
}

/// Where a number goes on after the zeros it begins with.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        from <= r <= s@.len(),
        without_zeros(s@.skip(from as int)) == s@.subrange(r as int, s@.len() as int),
)]
fn after_zeros(s: &[char], from: usize) -> usize {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= s@.len(),
            without_zeros(s@.skip(from as int)) == without_zeros(s@.skip(at as int)),
        decreases s@.len() - at,
    ))]
    while s.len() - at > 1 && s[at] == '0' {
        proof! { assert(s@.skip(at as int).skip(1) =~= s@.skip(at + 1)); }
        at += 1;
    }
    proof! { assert(s@.skip(at as int) =~= s@.subrange(at as int, s@.len() as int)); }
    at
}

/// Whether a text is a network that is odd, as `odd` says.
#[verus_spec(r =>
    ensures
        r == odd(text@),
)]
pub(crate) fn odd_network(text: &str) -> bool {
    let s = characters(text);
    let at = place_of(s.as_slice(), '/');
    if at == s.len() {
        return false;
    }
    let of = part(s.as_slice(), 0, at);
    proof! {
        assert(s@.subrange(0, at as int) =~= s@.take(at as int));
        assert(s@.subrange(at + 1, s@.len() as int) =~= s@.skip(at + 1));
        lemma_without(of@, '/');
    }
    let Some(length) = plain_length(s.as_slice(), at + 1) else {
        return true;
    };
    let chars = characters(of.as_str());
    let colon = place_of(chars.as_slice(), ':') < chars.len();
    proof! { assert(colon == of@.contains(':')); }
    if length > if colon { 128 } else { 32 } {
        return true;
    }
    matches!(network(of.as_str()), Some(Network { six: true, number, .. }) if mapped(number))
}

/// The length of a prefix that the rest of a text writes plainly; the most of 64
/// bits for one past them.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        ({
            let rest = s@.skip(from as int);
            match r {
                Some(n) => short_number(rest, 3) == Some(rest.len()) && n == if digits_value(rest) <= u64::MAX {
                    digits_value(rest) as int
                } else {
                    u64::MAX as int
                },
                None => short_number(rest, 3) != Some(rest.len()),
            }
        }),
)]
fn plain_length(s: &[char], from: usize) -> Option<u64> {
    let end = digits(s, from);
    let long = end - from;
    if end != s.len() || long == 0 || long > 3 || (long > 1 && s[from] == '0') {
        return None;
    }
    proof! { assert(s@.subrange(from as int, end as int) =~= s@.skip(from as int)); }
    Some(whole(s, from, end).unwrap_or(u64::MAX))
}

/// Whether a text is written like an address of IPv6.
#[verus_spec(r =>
    ensures
        r == like_six(s@),
)]
fn written_like_six(s: &[char]) -> bool {
    let (zone, length) = (place_of(s, '%'), place_of(s, '/'));
    let end = if zone < length { zone } else { length };
    let mut gap = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= end <= s@.len(),
            end == six_end(s@),
            gap == exists|k: int| 0 < k < i && #[trigger] s@[k] == ':' && s@[k - 1] == ':',
            forall|k: int| 0 <= k < i ==> in_six(#[trigger] s@[k]),
        decreases end - i,
    ))]
    while i < end {
        if !matches!(s[i], '0'..='9' | 'a'..='f' | 'A'..='F' | ':' | '.') {
            return false;
        }
        if i > 0 && s[i] == ':' && s[i - 1] == ':' {
            gap = true;
        }
        i += 1;
    }
    gap
}

/// Whether a text may be an address or a network that only the index reads, as
/// `odd_address` says.
#[verus_spec(r =>
    ensures
        r == odd_address(text@),
)]
pub(crate) fn is_odd_address(text: &str) -> bool {
    let s = characters(text);
    if written_like_six(s.as_slice()) && !addressed(text) {
        return true;
    }
    if !odd_network(text) {
        return false;
    }
    let at = place_of(s.as_slice(), '/');
    let of = part(s.as_slice(), 0, at);
    proof! { assert(s@.subrange(0, at as int) =~= s@.take(at as int)); }
    is_one_address(of.as_str())
}

/// The network of IPv6 that one of IPv4 maps to, as `mapped_to` says.
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => mapped_to(text@) == Some(of@),
            None => mapped_to(text@) is None,
        },
)]
pub(crate) fn as_mapped(text: &str) -> Option<String> {
    let Some(Network {
        six: false,
        number,
        prefix,
    }) = network(text)
    else {
        return None;
    };
    if number >= 0x1_0000_0000 {
        return None;
    }
    let mut out = as_text(&Value::Ip(true, 0xffff_0000_0000 + number))?;
    if let Some(long) = prefix {
        out.push('/');
        out.push_str(&as_text(&Value::Int(i64::from(long) + 96))?);
    }
    Some(out)
}

/// Whether a network of IPv6 has every address of IPv4.
#[verus_spec(r =>
    ensures
        r == has_every_ipv4_in(text@),
)]
pub(crate) fn every_ipv4(text: &str) -> bool {
    match network(text) {
        Some(Network {
            six: true,
            number,
            prefix: Some(long),
        }) => long <= 96 && same_start(number, 0xffff_0000_0000, long),
        _ => false,
    }
}

/// Whether two numbers of 128 bits begin with the same so many bits.
#[verus_spec(r =>
    requires
        long <= 96,
    ensures
        r == (a as nat / pow2((128 - long) as nat) == b as nat / pow2((128 - long) as nat)),
)]
fn same_start(a: u128, b: u128, long: u8) -> bool {
    if long == 0 {
        proof! {
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma_pow2_adds(64, 64);
            vstd::arithmetic::div_mod::lemma_basic_div(a as int, pow2(128) as int);
            vstd::arithmetic::div_mod::lemma_basic_div(b as int, pow2(128) as int);
        }
        return true;
    }
    let rest = 128 - u32::from(long);
    proof! {
        vstd::bits::lemma_u128_shr_is_div(a, rest as u128);
        vstd::bits::lemma_u128_shr_is_div(b, rest as u128);
    }
    a >> rest == b >> rest
}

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

/// Where an address of IPv6 ends: before its zone and the length of a network.
pub open spec fn six_end(text: Text) -> int {
    if place(text, '%') < place(text, '/') {
        place(text, '%') as int
    } else {
        place(text, '/') as int
    }
}

/// Whether an address of IPv6 may have this character.
pub open spec fn in_six(c: char) -> bool {
    '0' <= c <= '9' || 'a' <= c <= 'f' || 'A' <= c <= 'F' || c == ':' || c == '.'
}

/// Whether a text is written like an address of IPv6: with a `::`, and nothing that one
/// can't have.
pub open spec fn like_six(text: Text) -> bool {
    &&& exists|k: int| 0 < k < six_end(text) && #[trigger] text[k] == ':' && text[k - 1] == ':'
    &&& forall|k: int| 0 <= k < six_end(text) ==> in_six(#[trigger] text[k])
}

/// The same beside a field of unknown mapping, which may hold paths too: one that begins
/// with an address, or is written like one that a module does not read. Measured,
/// `fe80::1%eth0` is `fe80::1` and `00001::1` is `1::1`.
pub closed spec fn odd_address(text: Text) -> bool {
    ||| odd(text) && read_address(text.take(place(text, '/') as int)) is Some
    ||| like_six(text) && !is_address(text)
}

/// A number without the zeros it begins with; its last digit stays.
pub open spec fn without_zeros(digits: Text) -> Text
    decreases digits.len(),
{
    if digits.len() > 1 && digits[0] == '0' {
        without_zeros(digits.skip(1))
    } else {
        digits
    }
}

/// How an address or a network of one kind is written: an address of IPv4 as such, and the
/// length of a network without the `+` and the zeros before it: measured, `10.0.0.0/08` and
/// `10.0.0.0/+8` are `10.0.0.0/8`.
pub closed spec fn own_address(text: Text) -> Text {
    let at = place(text, '/');
    match read_address(text) {
        Some((true, n)) if is_mapped(n) => ip_text(false, n % 0x1_0000_0000),
        _ => if at + 1 < text.len() {
            let plus: int = if text[at as int + 1] == '+' {
                1
            } else {
                0
            };
            text.take(at as int + 1) + without_zeros(text.skip(at as int + 1 + plus))
        } else {
            text
        },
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

/// The network of IPv6 that an address or a network of IPv4 maps to, which is the same one
/// to Elasticsearch: `::ffff:a00:0/104` for `10.0.0.0/8`, and `::ffff:a09:909` for
/// `10.9.9.9`, which a document may write as `::ffff:10.9.9.9`.
pub open spec fn mapped_to(text: Text) -> Option<Text> {
    match read_network(text) {
        Some((false, n, length)) if n < 0x1_0000_0000 => Some(
            ip_text(true, 0xffff_0000_0000 + n) + match length {
                Some(long) => seq!['/'] + int_text((long + 96) as int),
                None => Seq::empty(),
            },
        ),
        _ => None,
    }
}

/// A text that lacks a character has its place at the end.
proof fn lemma_without(s: Text, c: char)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != c,
    ensures
        place(s, c) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s[0] != c);
        assert forall|i: int| 0 <= i < s.skip(1).len() implies #[trigger] s.skip(1)[i] != c by {
            assert(s[i + 1] != c);
        }
        lemma_without(s.skip(1), c);
    }
}

/// The digits that a text begins with.
proof fn lemma_leading(s: Text, c: char)
    requires
        !in_six(c),
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> #[trigger] s[i] != c,
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        lemma_leading(s.skip(1), c);
        assert forall|i: int| 0 <= i < leading(s) implies #[trigger] s[i] != c by {
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
    }
}

/// The hexadecimal digits that a text begins with.
proof fn lemma_hex_leading(s: Text, c: char)
    requires
        !in_six(c),
    ensures
        hex_leading(s) <= s.len(),
        forall|i: int| 0 <= i < hex_leading(s) ==> #[trigger] s[i] != c,
    decreases s.len(),
{
    if s.len() > 0 && hex_value(s[0]) is Some {
        lemma_hex_leading(s.skip(1), c);
        assert forall|i: int| 0 <= i < hex_leading(s) implies #[trigger] s[i] != c by {
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
    }
}

/// No address of IPv4 has such a character.
proof fn lemma_dotted(s: Text, many: nat, before: nat, c: char)
    requires
        !in_six(c),
        dotted(s, many, before) is Some,
    ensures
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != c,
    decreases many,
{
    lemma_leading(s, c);
    let long = short_number(s, 3)->0;
    if many > 1 {
        let n = before * 256 + digits_value(s.take(long as int));
        lemma_dotted(s.skip((long + 1) as int), (many - 1) as nat, n, c);
        assert forall|i: int| long < i < s.len() implies #[trigger] s[i] != c by {
            assert(s.skip((long + 1) as int)[i - long - 1] == s[i]);
        }
    }
}

/// Nor have groups of hexadecimal digits.
proof fn lemma_groups(s: Text, last: bool, many: nat, before: nat, c: char)
    requires
        !in_six(c),
        groups(s, last, many, before) is Some,
    ensures
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != c,
    decreases s.len(),
{
    if last && many <= 6 && dotted(s, 4, 0) is Some {
        lemma_dotted(s, 4, 0, c);
    } else {
        lemma_hex_leading(s, c);
        let long = hex_leading(s);
        if long < s.len() {
            let n = before * 0x1_0000 + opentide_semantics::address::hex_number(
                s.take(long as int),
            );
            lemma_groups(s.skip((long + 1) as int), last, many + 1, n, c);
            assert forall|i: int| long < i < s.len() implies #[trigger] s[i] != c by {
                assert(s.skip((long + 1) as int)[i - long - 1] == s[i]);
            }
        }
    }
}

/// Where a `::` is found, it stands.
proof fn lemma_gap(s: Text, at: nat)
    requires
        gap(s, at) + 2 <= s.len(),
    ensures
        s[gap(s, at) as int] == ':',
        s[gap(s, at) as int + 1] == ':',
    decreases s.len() - at,
{
    if at + 1 < s.len() && !(s[at as int] == ':' && s[at as int + 1] == ':') {
        lemma_gap(s, at + 1);
    }
}

/// No address has a character that is no part of one, such as `/` or `*`.
pub proof fn lemma_no_mark(s: Text, c: char)
    requires
        !in_six(c),
        read_address(s) is Some,
    ensures
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != c,
{
    if dotted(s, 4, 0) is Some {
        lemma_dotted(s, 4, 0, c);
    } else {
        assert(colons(s) is Some);
        let at = gap(s, 0);
        if at + 2 > s.len() {
            lemma_groups(s, true, 0, 0, c);
        } else {
            lemma_gap(s, 0);
            let (high, low) = (s.take(at as int), s.skip(at as int + 2));
            assert(some_groups(high, false) is Some);
            assert(some_groups(low, true) is Some);
            if high.len() > 0 {
                lemma_groups(high, false, 0, 0, c);
            }
            if low.len() > 0 {
                lemma_groups(low, true, 0, 0, c);
            }
            assert forall|i: int| 0 <= i < s.len() implies #[trigger] s[i] != c by {
                if i < at {
                    assert(high[i] == s[i]);
                } else if i >= at + 2 {
                    assert(low[i - at - 2] == s[i]);
                }
            }
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses() {
        for text in ["10.0.0.1", "::", "::1", "fe80::1", "::ffff:10.0.0.1"] {
            assert!(is_one_address(text), "{text}");
            assert!(addressed(text), "{text}");
        }
        for text in ["10.0.0.0/8", "010.0.0.1", "10.0.0", "1::2::3", "host", ""] {
            assert!(!is_one_address(text), "{text}");
        }
    }

    #[test]
    fn addresses_and_networks() {
        let is = [
            "10.0.0.0/8",
            "::/0",
            "fe80::/10",
            "::ffff:10.0.0.1",
            "::ffff:10.0.0.0",
        ];
        for text in is {
            assert!(addressed(text), "{text}");
        }
        let not = [
            "::ffff:10.0.0.0/104",
            "10.0.0.0/08",
            "10.0.0.0/33",
            "/usr/bin",
            "a",
            "",
        ];
        for text in not {
            assert!(!addressed(text), "{text}");
        }
    }

    #[test]
    fn own_addresses() {
        let cases = [
            ("::ffff:10.0.0.1", "10.0.0.1"),
            ("::ffff:a00:1", "10.0.0.1"),
            ("::ffff:255.255.255.255", "255.255.255.255"),
            ("10.0.0.1", "10.0.0.1"),
            ("::1", "::1"),
            ("::fffe:10.0.0.1", "::fffe:10.0.0.1"),
            ("::ffff:10.0.0.0/104", "::ffff:10.0.0.0/104"),
            ("FE80::1", "FE80::1"),
            ("10.0.0.0/08", "10.0.0.0/8"),
            ("10.0.0.0/+8", "10.0.0.0/8"),
            ("10.0.0.0/+08", "10.0.0.0/8"),
            ("10.0.0.0/8", "10.0.0.0/8"),
            ("10.0.0.0/10", "10.0.0.0/10"),
            ("::/00", "::/0"),
            ("::/0", "::/0"),
            ("10.0.0.0/", "10.0.0.0/"),
            ("10.0.0.0/+", "10.0.0.0/"),
            ("10.0.0.0/033", "10.0.0.0/33"),
            ("host", "host"),
            ("", ""),
        ];
        for (text, own) in cases {
            assert_eq!(as_own(text), own, "{text}");
        }
    }

    #[test]
    fn odd_networks() {
        let cases = [
            ("10.0.0.0/08", true, true),
            ("10.0.0.0/+8", true, true),
            ("::/00", true, true),
            ("10.0.0.0/33", true, true),
            ("::/129", true, true),
            ("::ffff:10.0.0.0/104", true, true),
            ("::ffff:10.0.0.0/8", true, true),
            ("10.0.0.0/", true, true),
            ("10.0.0.0/8a", true, true),
            ("10.0.0.0/1000", true, true),
            ("10.0.0.0/8/8", true, true),
            ("10.0.0.0/32", false, false),
            ("10.0.0.0/8", false, false),
            ("10.0.0.0/0", false, false),
            ("::/0", false, false),
            ("::/33", false, false),
            // The one network of them whose own number is 0.
            ("::ffff:0:0/96", true, true),
            ("::ffff:0.0.0.0/8", true, true),
            ("::/1280", true, true),
            ("::/128", false, false),
            ("fe80::/10", false, false),
            ("/usr/bin", true, false),
            ("usr/8", false, false),
            ("a:b/64", false, false),
            ("a/33", true, false),
            ("010.0.0.1/8", false, false),
            ("10.0.0.1", false, false),
            ("::ffff:10.0.0.1", false, false),
            ("", false, false),
            ("fe80::1%eth0", false, true),
            ("fe80::1%eth0/64", false, true),
            ("00001::1", false, true),
            ("00001::/16", false, true),
            ("::%/", true, true),
            ("::1", false, false),
            ("2001:DB8::1", false, false),
            ("std::string", false, false),
            ("::g", false, false),
            ("10:17:36", false, false),
            ("a:b", false, false),
            ("a%::", false, false),
            ("a/::", true, false),
        ];
        for (text, odd, address) in cases {
            assert_eq!(odd_network(text), odd, "{text}");
            assert_eq!(is_odd_address(text), address, "{text}");
        }
    }

    #[test]
    fn networks_with_every_address_of_ipv4() {
        for text in [
            "::/0",
            "::/1",
            "::/80",
            "::ffff:0:0/96",
            "::ffff:10.0.0.0/96",
        ] {
            assert!(every_ipv4(text), "{text}");
        }
        let not = [
            "::/81",
            "::/96",
            "::ffff:0:0/97",
            "1::/90",
            "1::/16",
            "::ffff:0:0",
            "10.0.0.0/8",
            "0.0.0.0/0",
            "a",
        ];
        for text in not {
            assert!(!every_ipv4(text), "{text}");
        }
    }
}
