//! What a coded text holds (specs/mir.md, "Coded texts"): `base64_decode`,
//! `hex_decode` and `url_decode`, each to bytes, and the bytes as text in a
//! charset.
//!
//! Each reads the UTF-8 bytes of the text it is given. All they look for is
//! ASCII, and no byte of another character is.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{decode_utf8, encode_utf8, valid_utf8};

use crate::value::Text;
use crate::words::Charset;

verus! {

/// The three ways a text holds bytes.
pub ghost enum Coding {
    /// `%xx`.
    Url,
    /// Base64.
    Base64,
    /// Hexadecimal.
    Hex,
}

/// The value of a character of the base 64 alphabet (RFC 4648, table 1).
pub open spec fn sextet(b: u8) -> Option<int> {
    if 'A' as u8 <= b <= 'Z' as u8 {
        Some(b - 'A' as u8)
    } else if 'a' as u8 <= b <= 'z' as u8 {
        Some(b - 'a' as u8 + 26)
    } else if '0' as u8 <= b <= '9' as u8 {
        Some(b - '0' as u8 + 52)
    } else if b == '+' as u8 {
        Some(62)
    } else if b == '/' as u8 {
        Some(63)
    } else {
        None
    }
}

/// The three bytes that four values of 6 bits are, the first the highest.
pub open spec fn three(a: int, b: int, c: int, d: int) -> Seq<u8> {
    seq![(a * 4 + b / 16) as u8, (b % 16 * 16 + c / 4) as u8, (c % 4 * 64 + d) as u8]
}

/// Bytes with others after them, when there are others.
pub open spec fn then(before: Seq<u8>, rest: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match rest {
        Some(rest) => Some(before + rest),
        None => None,
    }
}

/// "Its 64 characters, in groups of four, the last one filled with `=`. The
/// bits that the last character has beyond the last byte are ignored."
#[verifier::opaque]
pub open spec fn from_base64(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seq![])
    } else if s.len() < 4 {
        None
    } else {
        match (sextet(s[0]), sextet(s[1]), sextet(s[2]), sextet(s[3])) {
            (Some(a), Some(b), Some(c), Some(d)) => then(three(a, b, c, d), from_base64(s.skip(4))),
            (Some(a), Some(b), Some(c), None) => if s.len() == 4 && s[3] == '=' as u8 {
                Some(three(a, b, c, 0).take(2))
            } else {
                None
            },
            (Some(a), Some(b), None, None) => if s.len() == 4 && s[2] == '=' as u8 && s[3]
                == '=' as u8 {
                Some(three(a, b, 0, 0).take(1))
            } else {
                None
            },
            _ => None,
        }
    }
}

/// The value of a hexadecimal digit, "in either letter case".
pub open spec fn nibble(b: u8) -> Option<int> {
    if '0' as u8 <= b <= '9' as u8 {
        Some(b - '0' as u8)
    } else if 'a' as u8 <= b <= 'f' as u8 {
        Some(b - 'a' as u8 + 10)
    } else if 'A' as u8 <= b <= 'F' as u8 {
        Some(b - 'A' as u8 + 10)
    } else {
        None
    }
}

/// The byte two hexadecimal digits write.
pub open spec fn pair(high: u8, low: u8) -> Option<u8> {
    match (nibble(high), nibble(low)) {
        (Some(high), Some(low)) => Some((16 * high + low) as u8),
        _ => None,
    }
}

/// "Two hexadecimal digits for each byte, and nothing between them."
#[verifier::opaque]
pub open spec fn from_hex(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seq![])
    } else if s.len() < 2 {
        None
    } else {
        match pair(s[0], s[1]) {
            Some(b) => then(seq![b], from_hex(s.skip(2))),
            None => None,
        }
    }
}

/// "`%` and two hexadecimal digits as one byte, and every other character as
/// its own bytes in UTF-8. A `%` without two such digits after it fails."
#[verifier::opaque]
pub open spec fn from_url(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seq![])
    } else if s[0] != '%' as u8 {
        then(seq![s[0]], from_url(s.skip(1)))
    } else if s.len() < 3 {
        None
    } else {
        match pair(s[1], s[2]) {
            Some(b) => then(seq![b], from_url(s.skip(3))),
            None => None,
        }
    }
}

/// The unit of UTF-16 two bytes are.
pub open spec fn unit(first: u8, second: u8, low_first: bool) -> int {
    if low_first {
        256 * second + first
    } else {
        256 * first + second
    }
}

/// The text of some bytes in UTF-16. "An odd number of bytes or a surrogate
/// without its other half" fails.
#[verifier::opaque]
pub open spec fn from_utf16(s: Seq<u8>, low_first: bool) -> Option<Text>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seq![])
    } else if s.len() < 2 {
        None
    } else {
        let u = unit(s[0], s[1], low_first);
        if !(0xd800 <= u < 0xe000) {
            match from_utf16(s.skip(2), low_first) {
                Some(rest) => Some(seq![u as u32 as char] + rest),
                None => None,
            }
        } else if u >= 0xdc00 || s.len() < 4 {
            None
        } else {
            let v = unit(s[2], s[3], low_first);
            if !(0xdc00 <= v < 0xe000) {
                None
            } else {
                match from_utf16(s.skip(4), low_first) {
                    Some(rest) => Some(
                        seq![(0x1_0000 + 1024 * (u - 0xd800) + (v - 0xdc00)) as u32 as char] + rest,
                    ),
                    None => None,
                }
            }
        }
    }
}

/// "The bytes are then read in `charset`. What is no text in the charset
/// fails."
pub open spec fn in_charset(charset: Charset, s: Seq<u8>) -> Option<Text> {
    match charset {
        Charset::Utf8 => if valid_utf8(s) {
            Some(decode_utf8(s))
        } else {
            None
        },
        Charset::Utf16Le => from_utf16(s, true),
        Charset::Utf16Be => from_utf16(s, false),
        // "Each byte is the character with its number."
        Charset::Latin1 => Some(s.map_values(|b: u8| b as char)),
    }
}

/// The text a coded one holds, its bytes read as `charset`, which is UTF-8
/// when none is named.
#[verifier::opaque]
pub open spec fn decoded(coding: Coding, charset: Option<Charset>, s: Text) -> Option<Text> {
    let s = encode_utf8(s);
    match match coding {
        Coding::Url => from_url(s),
        Coding::Base64 => from_base64(s),
        Coding::Hex => from_hex(s),
    } {
        Some(held) => in_charset(
            match charset {
                Some(charset) => charset,
                None => Charset::Utf8,
            },
            held,
        ),
        None => None,
    }
}

} // verus!
