//! Addresses and networks as text (specs/mir.md, "JSON form").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::function::in_base;
#[cfg(verus_keep_ghost)]
use crate::grammar::hex_value;
#[cfg(verus_keep_ghost)]
use crate::text::{decimal, digits_value, joined, leading};
use crate::value::Text;

verus! {

/// A number of one to `most` digits at the start of a text, with no 0 before
/// it: how long it is.
pub open spec fn short_number(s: Text, most: nat) -> Option<nat> {
    let many = leading(s);
    if 1 <= many <= most && (many == 1 || s[0] != '0') {
        Some(many)
    } else {
        None
    }
}

/// An IPv4 address: so many numbers from 0 to 255 with a point between them,
/// after those that `before` holds.
pub open spec fn dotted(s: Text, many: nat, before: nat) -> Option<nat>
    decreases many,
{
    match short_number(s, 3) {
        Some(long) if many > 0 && digits_value(s.take(long as int)) <= 255 => {
            let n = before * 256 + digits_value(s.take(long as int));
            if many == 1 {
                if long == s.len() {
                    Some(n)
                } else {
                    None
                }
            } else if long < s.len() && s[long as int] == '.' {
                dotted(s.skip(long as int + 1), (many - 1) as nat, n)
            } else {
                None
            }
        },
        _ => None,
    }
}

/// How many hexadecimal digits stand at the start of a text.
pub open spec fn hex_leading(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && hex_value(s[0]) is Some {
        1 + hex_leading(s.skip(1))
    } else {
        0
    }
}

/// The number some hexadecimal digits write.
pub open spec fn hex_number(s: Text) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        16 * hex_number(s.drop_last()) + match hex_value(s.last()) {
            Some(n) => n,
            None => 0,
        }
    }
}

/// Groups of one to four hexadecimal digits with a colon between them, after
/// `many` that `before` holds: their number, and how many there are. The last
/// two may be written as an IPv4 address where `last` says that the text ends
/// the address.
pub open spec fn groups(s: Text, last: bool, many: nat, before: nat) -> Option<(nat, nat)>
    decreases s.len(),
{
    let long = hex_leading(s);
    if many >= 8 {
        None
    } else if last && many <= 6 && dotted(s, 4, 0) is Some {
        Some((before * 0x1_0000_0000 + dotted(s, 4, 0)->0, many + 2))
    } else if !(1 <= long <= 4) || long > s.len() {
        None
    } else {
        let n = before * 0x1_0000 + hex_number(s.take(long as int));
        if long == s.len() {
            Some((n, many + 1))
        } else if s[long as int] == ':' {
            groups(s.skip(long as int + 1), last, many + 1, n)
        } else {
            None
        }
    }
}

/// The same, or no groups at all.
pub open spec fn some_groups(s: Text, last: bool) -> Option<(nat, nat)> {
    if s.len() == 0 {
        Some((0, 0))
    } else {
        groups(s, last, 0, 0)
    }
}

/// A number with so many groups of 0 after it.
pub open spec fn widened(n: nat, many: nat) -> nat
    decreases many,
{
    if many == 0 {
        n
    } else {
        widened(n * 0x1_0000, (many - 1) as nat)
    }
}

/// Where the first `::` of a text stands, from `at` on; its end when it has
/// none.
pub open spec fn gap(s: Text, at: nat) -> nat
    decreases s.len() - at,
{
    if at + 1 >= s.len() {
        s.len()
    } else if s[at as int] == ':' && s[at as int + 1] == ':' {
        at
    } else {
        gap(s, at + 1)
    }
}

/// An IPv6 address, as RFC 4291 section 2.2 writes one: eight groups, or fewer
/// and one `::` that stands for the others, one at least.
pub open spec fn colons(s: Text) -> Option<nat> {
    let at = gap(s, 0);
    if at + 2 > s.len() {
        match groups(s, true, 0, 0) {
            Some((n, many)) if many == 8 => Some(n),
            _ => None,
        }
    } else {
        match (some_groups(s.take(at as int), false), some_groups(s.skip(at as int + 2), true)) {
            (Some((high, before)), Some((low, after))) if before + after <= 7 => Some(
                widened(high, (8 - before) as nat) + low,
            ),
            _ => None,
        }
    }
}

/// The address a text writes: whether it is IPv6, and its number.
pub open spec fn read_address(s: Text) -> Option<(bool, nat)> {
    match dotted(s, 4, 0) {
        Some(n) => Some((false, n)),
        None => match colons(s) {
            Some(n) => Some((true, n)),
            None => None,
        },
    }
}

/// Where a character first stands in a text; its end when it does not.
pub open spec fn place(s: Text, c: char) -> nat
    decreases s.len(),
{
    if s.len() == 0 || s[0] == c {
        0
    } else {
        1 + place(s.skip(1), c)
    }
}

/// The address a text writes; and with it the length of a network's prefix.
pub open spec fn read_network(s: Text) -> Option<(bool, nat, Option<nat>)> {
    let at = place(s, '/');
    if at >= s.len() {
        match read_address(s) {
            Some((six, n)) => Some((six, n, None)),
            None => None,
        }
    } else {
        let prefix = s.skip(at as int + 1);
        match (read_address(s.take(at as int)), short_number(prefix, 3)) {
            (Some((six, n)), Some(long)) if long == prefix.len() && digits_value(prefix) <= (
            if six {
                128nat
            } else {
                32
            }) => Some((six, n, Some(digits_value(prefix)))),
            _ => None,
        }
    }
}

/// The last so many digits of a number in a base, each as a number.
pub open spec fn last_parts(n: int, base: int, many: nat) -> Seq<nat>
    decreases many,
{
    if many == 0 {
        Seq::empty()
    } else {
        last_parts(n / base, base, (many - 1) as nat).push((n % base) as nat)
    }
}

/// How many groups of 0 stand in a row from a place on.
pub open spec fn zero_run(groups: Seq<nat>, at: nat) -> nat
    decreases groups.len() - at,
{
    if at < groups.len() && groups[at as int] == 0 {
        1 + zero_run(groups, at + 1)
    } else {
        0
    }
}

/// Where the longest of these runs starts, up to a place; the first of them
/// when several are as long.
pub open spec fn longest_run(groups: Seq<nat>, up_to: nat) -> nat
    decreases up_to,
{
    if up_to == 0 {
        0
    } else {
        let before = longest_run(groups, (up_to - 1) as nat);
        if zero_run(groups, up_to) > zero_run(groups, before) {
            up_to
        } else {
            before
        }
    }
}

/// Groups in hexadecimal, with a colon between them.
pub open spec fn colon_text(groups: Seq<nat>) -> Text {
    joined(groups.map_values(|n: nat| in_base(n, 16)), seq![':'])
}

/// "An address its canonical form": "RFC 5952's, without its section 5: every
/// part of an IPv6 address is written in hexadecimal". `::` stands for the
/// longest run of two groups of 0 or more, the first when several are as long.
pub open spec fn ip_text(six: bool, n: nat) -> Text {
    if six {
        let groups = last_parts(n as int, 0x1_0000, 8);
        let at = longest_run(groups, 7);
        let many = zero_run(groups, at);
        if many < 2 {
            colon_text(groups)
        } else {
            colon_text(groups.take(at as int)) + seq![':', ':'] + colon_text(
                groups.skip((at + many) as int),
            )
        }
    } else {
        joined(last_parts(n as int, 256, 4).map_values(|part: nat| decimal(part)), seq!['.'])
    }
}

} // verus!
