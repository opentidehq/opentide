//! Addresses and networks as a module writes them (specs/mir.md, "JSON
//! form").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::{
    colons, dotted, gap, groups, hex_leading, hex_number, place, read_address, read_network,
    short_number, some_groups, widened,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::hex_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::digits_value;

use crate::read::{characters, digits, hex, is, whole};

/// An address, or a network: whether it is IPv6, its number, and the length of
/// its prefix where the text gives one.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Network {
    /// Whether it is IPv6.
    pub six: bool,
    /// The address's number.
    pub number: u128,
    /// The length of the prefix.
    pub prefix: Option<u8>,
}

verus! {

/// How many numbers so many groups can write.
spec fn most(many: nat) -> nat
    decreases many,
{
    if many == 0 {
        1
    } else {
        0x1_0000 * most((many - 1) as nat)
    }
}

/// Up to eight fit 128 bits.
proof fn lemma_most(many: nat)
    requires
        many <= 8,
    ensures
        1 <= most(many) <= 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
{
    reveal_with_fuel(most, 9);
}

/// More groups, more numbers.
proof fn lemma_more(few: nat, many: nat)
    requires
        few <= many,
    ensures
        most(few) <= most(many),
    decreases many,
{
    if few < many {
        lemma_more(few, (many - 1) as nat);
    }
}

/// The network of the formal definition.
pub open spec fn network_of(n: Network) -> (bool, nat, Option<nat>) {
    (
        n.six,
        n.number as nat,
        match n.prefix {
            Some(p) => Some(p as nat),
            None => None,
        },
    )
}

} // verus!

/// The number of one to three digits, with no 0 before it, that starts at a
/// place, and where it ends.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        match r {
            Some((n, end)) => {
                &&& at < end <= s@.len()
                &&& short_number(s@.skip(at as int), 3) == Some((end - at) as nat)
                &&& digits_value(s@.skip(at as int).take(end - at)) == n
            },
            None => short_number(s@.skip(at as int), 3) is None,
        },
)]
fn short(s: &[char], at: usize) -> Option<(u64, usize)> {
    let end = digits(s, at);
    let long = end - at;
    if long == 0 || long > 3 || (long > 1 && s[at] == '0') {
        return None;
    }
    proof! {
        assert(s@.skip(at as int).take(long as int) =~= s@.subrange(at as int, end as int));
        lemma_three(s@.subrange(at as int, end as int));
    }
    Some((whole(s, at, end)?, end))
}

verus! {

/// Three digits write no more than 999.
proof fn lemma_three(s: Seq<char>)
    requires
        s.len() <= 3,
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] && s[i] <= '9',
    ensures
        digits_value(s) <= 999,
{
    reveal_with_fuel(digits_value, 4);
    if s.len() > 0 {
        let a = s.drop_last();
        assert(s.last() == s[s.len() - 1]);
        if a.len() > 0 {
            assert(a.last() == s[a.len() - 1]);
            if a.drop_last().len() > 0 {
                assert(a.drop_last().last() == s[0]);
            }
        }
    }
}

} // verus!

/// The number of an IPv4 address that is the rest of a text.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        match r {
            Some(n) => dotted(s@.skip(from as int), 4, 0) == Some(n as nat),
            None => dotted(s@.skip(from as int), 4, 0) is None,
        },
)]
fn points(s: &[char], from: usize) -> Option<u32> {
    let mut n: u32 = 0;
    let mut i = from;
    let mut many: u32 = 4;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s@.len(),
            1 <= many <= 4,
            many == 4 ==> n == 0,
            many == 3 ==> n <= 0xff,
            many == 2 ==> n <= 0xffff,
            many == 1 ==> n <= 0xff_ffff,
            dotted(s@.skip(from as int), 4, 0) == dotted(s@.skip(i as int), many as nat, n as nat),
        decreases many,
    ))]
    loop {
        let (part, end) = short(s, i)?;
        let part = u8::try_from(part).ok()?;
        n = n * 256 + u32::from(part);
        if many == 1 {
            return if end == s.len() { Some(n) } else { None };
        }
        if !is(s, end, '.') {
            return None;
        }
        proof! { assert(s@.skip(i as int).skip(end - i + 1) =~= s@.skip(end as int + 1)); }
        i = end + 1;
        many -= 1;
    }
}

/// The number of one to four hexadecimal digits at a place, and where they
/// end.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        match r {
            Some((n, end)) => {
                &&& at < end <= s@.len()
                &&& hex_leading(s@.skip(at as int)) == end - at <= 4
                &&& hex_number(s@.skip(at as int).take(end - at)) == n
            },
            None => !(1 <= hex_leading(s@.skip(at as int)) <= 4),
        },
)]
fn group(s: &[char], at: usize) -> Option<(u16, usize)> {
    let mut n: u32 = 0;
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= s@.len(),
            i - at <= 4,
            i - at == 0 ==> n == 0,
            i - at == 1 ==> n <= 0xf,
            i - at == 2 ==> n <= 0xff,
            i - at == 3 ==> n <= 0xfff,
            i - at == 4 ==> n <= 0xffff,
            hex_leading(s@.skip(at as int)) == i - at + hex_leading(s@.skip(i as int)),
            hex_number(s@.skip(at as int).take(i - at)) == n,
        ensures
            hex_leading(s@.skip(i as int)) == 0,
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let Some(digit) = hex(s[i]) else {
            break;
        };
        proof! {
            let rest = s@.skip(at as int);
            assert(s@.skip(i as int).skip(1) =~= s@.skip(i as int + 1));
            assert(rest.take(i - at + 1).drop_last() =~= rest.take(i - at));
        }
        if i - at == 4 {
            return None;
        }
        n = 16 * n + digit;
        i += 1;
    }
    if i == at {
        return None;
    }
    Some((u16::try_from(n).ok()?, i))
}

/// The number that groups with colons between them write, and how many they
/// are.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        match r {
            Some((n, many)) => groups(s@.skip(from as int), last, 0, 0) == Some((n as nat, many as nat))
                && many <= 8 && n < most(many as nat),
            None => groups(s@.skip(from as int), last, 0, 0) is None,
        },
)]
fn colon_groups(s: &[char], from: usize, last: bool) -> Option<(u128, u32)> {
    let mut n: u128 = 0;
    let mut many: u32 = 0;
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s@.len(),
            many <= 8,
            n < most(many as nat),
            groups(s@.skip(from as int), last, 0, 0) == groups(s@.skip(i as int), last, many as nat, n as nat),
        decreases s@.len() - i,
    ))]
    loop {
        if many == 8 {
            return None;
        }
        proof! { lemma_most(many as nat + 1); }
        let ending = if last && many <= 6 {
            points(s, i)
        } else {
            None
        };
        if let Some(four) = ending {
            proof! {
                lemma_most(many as nat + 2);
                reveal_with_fuel(most, 3);
            }
            return Some((n * 0x1_0000_0000 + u128::from(four), many + 2));
        }
        let (part, end) = group(s, i)?;
        n = n * 0x1_0000 + u128::from(part);
        many += 1;
        if end == s.len() {
            return Some((n, many));
        }
        if s[end] != ':' {
            return None;
        }
        proof! { assert(s@.skip(i as int).skip(end - i + 1) =~= s@.skip(end as int + 1)); }
        i = end + 1;
    }
}

/// Where the first `::` stands; the end for none.
#[verus_spec(r =>
    ensures
        r == gap(s@, 0),
        r <= s@.len(),
)]
fn first_gap(s: &[char]) -> usize {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            gap(s@, 0) == gap(s@, i as nat),
        decreases s@.len() - i,
    ))]
    while s.len() - i > 1 {
        if s[i] == ':' && s[i + 1] == ':' {
            return i;
        }
        i += 1;
    }
    s.len()
}

/// The number of an IPv6 address.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => colons(s@) == Some(n as nat),
            None => colons(s@) is None,
        },
)]
fn wide(s: &[char]) -> Option<u128> {
    let at = first_gap(s);
    if s.len() - at < 2 {
        proof! { assert(s@.skip(0) =~= s@); }
        let (n, many) = colon_groups(s, 0, true)?;
        return if many == 8 { Some(n) } else { None };
    }
    let (high, before) = if at == 0 {
        (0, 0)
    } else {
        let head = cut(s, at);
        proof! { assert(head@.skip(0) =~= head@); }
        colon_groups(head.as_slice(), 0, false)?
    };
    let (low, after) = if at + 2 == s.len() {
        (0, 0)
    } else {
        colon_groups(s, at + 2, true)?
    };
    if before + after > 7 {
        return None;
    }
    let mut n: u128 = high;
    let mut many = before;
    proof! {
        reveal_with_fuel(most, 1);
        lemma_more(after as nat, (8 - before) as nat);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            before <= many <= 8,
            n + most((many - before) as nat) <= most(many as nat),
            widened(high as nat, (8 - before) as nat) == widened(n as nat, (8 - many) as nat),
        decreases 8 - many,
    ))]
    while many < 8 {
        proof! {
            lemma_most(many as nat + 1);
            lemma_most((many - before + 1) as nat);
        }
        n *= 0x1_0000;
        many += 1;
    }
    proof! { lemma_most(8); }
    Some(n + low)
}

/// The first characters of a text.
#[verus_spec(r =>
    requires
        to <= s@.len(),
    ensures
        r@ == s@.take(to as int),
)]
fn cut(s: &[char], to: usize) -> Vec<char> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= to <= s@.len(),
            out@ == s@.take(i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(s[i]);
        i += 1;
        proof! { assert(out@ =~= s@.take(i as int)); }
    }
    out
}

/// An address: whether it is IPv6, and its number.
#[verus_spec(r =>
    ensures
        match r {
            Some((six, n)) => read_address(s@) == Some((six, n as nat)),
            None => read_address(s@) is None,
        },
)]
fn address(s: &[char]) -> Option<(bool, u128)> {
    proof! { assert(s@.skip(0) =~= s@); }
    if let Some(n) = points(s, 0) {
        return Some((false, u128::from(n)));
    }
    Some((true, wide(s)?))
}

/// The address or network a text writes; `None` when it writes none.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => read_network(text@) == Some(network_of(n)),
            None => read_network(text@) is None,
        },
)]
pub fn network(text: &str) -> Option<Network> {
    let s = characters(text);
    let s = s.as_slice();
    let mut at: usize = 0;
    proof! { assert(s@.skip(0) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            place(s@, '/') == at + place(s@.skip(at as int), '/'),
        ensures
            at == place(s@, '/'),
            at <= s@.len(),
        decreases s@.len() - at,
    ))]
    while at < s.len() && s[at] != '/' {
        proof! { assert(s@.skip(at as int).skip(1) =~= s@.skip(at as int + 1)); }
        at += 1;
    }
    if at == s.len() {
        let (six, number) = address(s)?;
        return Some(Network {
            six,
            number,
            prefix: None,
        });
    }
    let head = cut(s, at);
    let (six, number) = address(head.as_slice())?;
    let (prefix, end) = short(s, at + 1)?;
    proof! {
        let rest = s@.skip(at as int + 1);
        if end == s@.len() {
            assert(rest.take(end - at - 1) =~= rest);
        }
    }
    if end != s.len() || prefix > if six { 128 } else { 32 } {
        return None;
    }
    Some(Network {
        six,
        number,
        prefix: Some(u8::try_from(prefix).ok()?),
    })
}
