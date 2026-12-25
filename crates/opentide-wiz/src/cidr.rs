//! Verus: proved in #5173
//!
//! The ranges of `isInRange` and `isNotInRange`, for the filters that never match (V10): a
//! text is an IPv4 or IPv6 address with an optional prefix length. A text this does not read
//! (a zone, a dotted IPv6 tail) gives no range, and so no warning.
#![expect(
    clippy::many_single_char_names,
    reason = "an address is read part by part, `b` being the text"
)]
#![expect(
    clippy::cast_lossless,
    clippy::manual_range_contains,
    reason = "the proved form: Verus has no specification of what the lint asks for"
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::time::digit;
use crate::time::digit_at;

/// The addresses from `lo` to `hi` of one family.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    /// IPv6.
    pub v6: bool,
    /// The first address.
    pub lo: u128,
    /// The last address.
    pub hi: u128,
}

/// A decimal number of one to three digits at `i`, with no leading zero, and its end.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> decimal(b@, i as int) == Some((p.0, p.1 as int)) && p.0 <= 999 && i < p.1 <= b@.len(),
        r is None ==> decimal(b@, i as int) is None,
)]
fn decimal_at(b: &[u8], i: usize) -> Option<(u32, usize)> {
    if i >= b.len() {
        return None;
    }
    let a = digit_at(b, i)?;
    let Some(c) = digit_at(b, i + 1) else {
        return Some((a, i + 1));
    };
    if a == 0 {
        return None;
    }
    let Some(d) = digit_at(b, i + 2) else {
        return Some((a * 10 + c, i + 2));
    };
    if i + 3 < b.len() && digit_at(b, i + 3).is_some() {
        return None;
    }
    Some((a * 100 + c * 10 + d, i + 3))
}

/// An octet at `i`.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> octet(b@, i as int) == Some((p.0, p.1 as int)) && i < p.1 <= b@.len(),
        r is None ==> octet(b@, i as int) is None,
)]
fn octet_at(b: &[u8], i: usize) -> Option<(u128, usize)> {
    let (v, end) = decimal_at(b, i)?;
    if v > 255 {
        return None;
    }
    Some((v as u128, end))
}

/// The dotted quad at the start of `b`, and its end.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> quad(b@) == Some((p.0, p.1 as int)) && p.1 <= b@.len(),
        r is None ==> quad(b@) is None,
)]
fn quad_at(b: &[u8]) -> Option<(u128, usize)> {
    let (a, i) = octet_at(b, 0)?;
    if i >= b.len() || b[i] != b'.' {
        return None;
    }
    let (c, j) = octet_at(b, i + 1)?;
    if j >= b.len() || b[j] != b'.' {
        return None;
    }
    let (d, k) = octet_at(b, j + 1)?;
    if k >= b.len() || b[k] != b'.' {
        return None;
    }
    let (e, end) = octet_at(b, k + 1)?;
    Some(((a << 24) | (c << 16) | (d << 8) | e, end))
}

/// The hex digit at `i`.
#[verus_spec(r => ensures r == hex(b@, i as int))]
fn hex_at(b: &[u8], i: usize) -> Option<u128> {
    if i >= b.len() {
        return None;
    }
    let c = b[i];
    if b'0' <= c && c <= b'9' {
        Some((c - b'0') as u128)
    } else if b'a' <= c && c <= b'f' {
        Some((c - b'a' + 10) as u128)
    } else if b'A' <= c && c <= b'F' {
        Some((c - b'A' + 10) as u128)
    } else {
        None
    }
}

/// A group of one to four hex digits at `i`, and its end.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> group(b@, i as int) == Some((p.0, p.1 as int)) && i < p.1 <= b@.len(),
        r is None ==> group(b@, i as int) is None,
)]
fn group_at(b: &[u8], i: usize) -> Option<(u128, usize)> {
    if i >= b.len() {
        return None;
    }
    let a = hex_at(b, i)?;
    let Some(c) = hex_at(b, i + 1) else {
        return Some((a, i + 1));
    };
    let Some(d) = hex_at(b, i + 2) else {
        return Some(((a << 4) | c, i + 2));
    };
    let Some(e) = hex_at(b, i + 3) else {
        return Some(((((a << 4) | c) << 4) | d, i + 3));
    };
    if i + 4 < b.len() && hex_at(b, i + 4).is_some() {
        return None;
    }
    Some(((((((a << 4) | c) << 4) | d) << 4) | e, i + 4))
}

/// Whether the address text ends at `i`: the text's end, or `/`.
#[verus_spec(r => ensures r == stops(b@, i as int))]
fn stops_at(b: &[u8], i: usize) -> bool {
    i >= b.len() || b[i] == b'/'
}

/// The IPv6 address at the start of `b`, and its end.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> six(b@) == Some((p.0, p.1 as int)) && p.1 <= b@.len(),
        r is None ==> six(b@) is None,
)]
fn six_at(b: &[u8]) -> Option<(u128, usize)> {
    let mut i = 0;
    let mut gap = false;
    if b.len() >= 2 && b[0] == b':' && b[1] == b':' {
        if stops_at(b, 2) {
            return Some((0, 2));
        }
        i = 2;
        gap = true;
    }
    let mut head: u128 = 0;
    let mut tail: u128 = 0;
    let mut n: u32 = 0;
    let mut t: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= b@.len(),
            n + t <= 8,
            !gap ==> t == 0,
            six(b@) == groups(b@, i as int, gap, head, n, tail, t),
        decreases b@.len() - i,
    ))]
    loop {
        let (g, j) = group_at(b, i)?;
        if n + t >= 8 {
            return None;
        }
        if gap {
            tail = (tail << 16) | g;
            t += 1;
        } else {
            head = (head << 16) | g;
            n += 1;
        }
        if stops_at(b, j) {
            return finish_at(j, gap, head, n, tail, t);
        }
        if b[j] != b':' {
            return None;
        }
        if j + 1 < b.len() && b[j + 1] == b':' {
            if gap {
                return None;
            }
            gap = true;
            if stops_at(b, j + 2) {
                return finish_at(j + 2, gap, head, n, tail, t);
            }
            i = j + 2;
        } else {
            i = j + 1;
        }
    }
}

/// The address of the groups read, when there are as many as the form takes.
#[verus_spec(r =>
    requires n + t <= 8,
    ensures
        r matches Some(p) ==> finish(end as int, gap, head, n, tail, t) == Some((p.0, p.1 as int)) && p.1 == end,
        r is None ==> finish(end as int, gap, head, n, tail, t) is None,
)]
fn finish_at(
    end: usize,
    gap: bool,
    head: u128,
    n: u32,
    tail: u128,
    t: u32,
) -> Option<(u128, usize)> {
    if !gap {
        if n == 8 { Some((head, end)) } else { None }
    } else if n + t > 7 {
        None
    } else if n == 0 {
        Some((tail, end))
    } else {
        Some(((head << (16 * (8 - n))) | tail, end))
    }
}

/// The range of the address `a` and the prefix length the rest of `b`, from `at`, gives.
#[verus_spec(r =>
    requires at <= b@.len(), bits == 32 || bits == 128,
    ensures r == range_of(b@, at as int, v6, a, bits),
)]
fn range_at(b: &[u8], at: usize, v6: bool, a: u128, bits: u32) -> Option<Range> {
    let len = if at == b.len() {
        bits
    } else {
        if b[at] != b'/' {
            return None;
        }
        let (len, end) = decimal_at(b, at + 1)?;
        if end != b.len() || len > bits {
            return None;
        }
        len
    };
    let free = bits - len;
    let mut host: u128 = 0;
    let mut k: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= free,
            host == host_mask(k as nat),
        decreases free - k,
    ))]
    while k < free {
        host = (host << 1) | 1;
        k += 1;
    }
    Some(Range {
        v6,
        lo: a & !host,
        hi: a | host,
    })
}

/// The range `b` names.
#[must_use]
#[verus_spec(r => ensures r == cidr(b@))]
pub fn parse(b: &[u8]) -> Option<Range> {
    if let Some((a, at)) = quad_at(b) {
        return range_at(b, at, false, a, 32);
    }
    let (a, at) = six_at(b)?;
    range_at(b, at, true, a, 128)
}

verus! {

/// `decimal_at`.
pub open spec fn decimal(b: Seq<u8>, i: int) -> Option<(u32, int)> {
    if !(0 <= i < b.len()) || digit(b, i) is None {
        None
    } else {
        let a = digit(b, i)->Some_0;
        if digit(b, i + 1) is None {
            Some((a, i + 1))
        } else {
            let c = digit(b, i + 1)->Some_0;
            if a == 0 {
                None
            } else if digit(b, i + 2) is None {
                Some(((a * 10 + c) as u32, i + 2))
            } else if digit(b, i + 3) is Some {
                None
            } else {
                Some(((a * 100 + c * 10 + digit(b, i + 2)->Some_0) as u32, i + 3))
            }
        }
    }
}

/// A decimal number up to 255.
pub open spec fn octet(b: Seq<u8>, i: int) -> Option<(u128, int)> {
    match decimal(b, i) {
        Some(p) => if p.0 <= 255 {
            Some((p.0 as u128, p.1))
        } else {
            None
        },
        None => None,
    }
}

/// The `.` and the octet after `p`.
pub open spec fn dot_octet(b: Seq<u8>, p: int) -> Option<(u128, int)> {
    if 0 <= p < b.len() && b[p] == 46u8 {
        octet(b, p + 1)
    } else {
        None
    }
}

/// Four octets with a `.` between.
pub open spec fn quad(b: Seq<u8>) -> Option<(u128, int)> {
    match octet(b, 0) {
        None => None,
        Some(a) => match dot_octet(b, a.1) {
            None => None,
            Some(c) => match dot_octet(b, c.1) {
                None => None,
                Some(d) => match dot_octet(b, d.1) {
                    None => None,
                    Some(e) => Some(((a.0 << 24) | (c.0 << 16) | (d.0 << 8) | e.0, e.1)),
                },
            },
        },
    }
}

/// A hex digit.
pub open spec fn hex(b: Seq<u8>, i: int) -> Option<u128> {
    if !(0 <= i < b.len()) {
        None
    } else if 48 <= b[i] <= 57 {
        Some((b[i] - 48) as u128)
    } else if 97 <= b[i] <= 102 {
        Some((b[i] - 97 + 10) as u128)
    } else if 65 <= b[i] <= 70 {
        Some((b[i] - 65 + 10) as u128)
    } else {
        None
    }
}

/// One to four hex digits.
pub open spec fn group(b: Seq<u8>, i: int) -> Option<(u128, int)> {
    if hex(b, i) is None {
        None
    } else if hex(b, i + 1) is None {
        Some((hex(b, i)->Some_0, i + 1))
    } else {
        let two = (hex(b, i)->Some_0 << 4) | hex(b, i + 1)->Some_0;
        if hex(b, i + 2) is None {
            Some((two, i + 2))
        } else {
            let three = (two << 4) | hex(b, i + 2)->Some_0;
            if hex(b, i + 3) is None {
                Some((three, i + 3))
            } else if hex(b, i + 4) is Some {
                None
            } else {
                Some(((three << 4) | hex(b, i + 3)->Some_0, i + 4))
            }
        }
    }
}

/// The text's end, or `/`.
pub open spec fn stops(b: Seq<u8>, i: int) -> bool {
    i >= b.len() || (0 <= i && b[i] == 47u8)
}

/// Eight groups without `::`; at most seven with it, zeros between.
pub open spec fn finish(end: int, gap: bool, head: u128, n: u32, tail: u128, t: u32) -> Option<
    (u128, int),
> {
    if !gap {
        if n == 8 {
            Some((head, end))
        } else {
            None
        }
    } else if n + t > 7 {
        None
    } else if n == 0 {
        Some((tail, end))
    } else {
        Some(((head << ((16 * (8 - n)) as u32)) | tail, end))
    }
}

/// The groups from `i`, where one is due.
pub open spec fn groups(
    b: Seq<u8>,
    i: int,
    gap: bool,
    head: u128,
    n: u32,
    tail: u128,
    t: u32,
) -> Option<(u128, int)>
    decreases b.len() - i,
{
    match group(b, i) {
        None => None,
        Some(p) => if n + t >= 8 || !(i < p.1 <= b.len()) {
            None
        } else {
            let head2 = if gap {
                head
            } else {
                (head << 16) | p.0
            };
            let tail2 = if gap {
                (tail << 16) | p.0
            } else {
                tail
            };
            let n2 = if gap {
                n
            } else {
                (n + 1) as u32
            };
            let t2 = if gap {
                (t + 1) as u32
            } else {
                t
            };
            let j = p.1;
            if stops(b, j) {
                finish(j, gap, head2, n2, tail2, t2)
            } else if b[j] != 58u8 {
                None
            } else if j + 1 < b.len() && b[j + 1] == 58u8 {
                if gap {
                    None
                } else if stops(b, j + 2) {
                    finish(j + 2, true, head2, n2, tail2, t2)
                } else {
                    groups(b, j + 2, true, head2, n2, tail2, t2)
                }
            } else {
                groups(b, j + 1, gap, head2, n2, tail2, t2)
            }
        },
    }
}

/// An IPv6 address.
pub open spec fn six(b: Seq<u8>) -> Option<(u128, int)> {
    if b.len() >= 2 && b[0] == 58u8 && b[1] == 58u8 {
        if stops(b, 2) {
            Some((0u128, 2int))
        } else {
            groups(b, 2, true, 0, 0, 0, 0)
        }
    } else {
        groups(b, 0, false, 0, 0, 0, 0)
    }
}

/// The lowest `k` bits.
pub open spec fn host_mask(k: nat) -> u128
    decreases k,
{
    if k == 0 {
        0
    } else {
        (host_mask((k - 1) as nat) << 1) | 1
    }
}

/// The prefix length the text from `at` gives: all the bits when it ends there.
pub open spec fn prefix_length(b: Seq<u8>, at: int, bits: u32) -> Option<u32> {
    if at == b.len() {
        Some(bits)
    } else if 0 <= at < b.len() && b[at] == 47u8 {
        match decimal(b, at + 1) {
            Some(p) => if p.1 == b.len() && p.0 <= bits {
                Some(p.0)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// The network of `a` under the prefix: its host bits cleared and set.
pub open spec fn range_of(b: Seq<u8>, at: int, v6: bool, a: u128, bits: u32) -> Option<Range> {
    match prefix_length(b, at, bits) {
        Some(len) => {
            let host = host_mask((bits - len) as nat);
            Some(Range { v6, lo: a & !host, hi: a | host })
        },
        None => None,
    }
}

/// The range a text names.
pub open spec fn cidr(b: Seq<u8>) -> Option<Range> {
    match quad(b) {
        Some(p) => range_of(b, p.1, false, p.0, 32),
        None => match six(b) {
            Some(p) => range_of(b, p.1, true, p.0, 128),
            None => None,
        },
    }
}

} // verus!
