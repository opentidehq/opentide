//! What a coded text holds: `base64_decode`, `hex_decode` and `url_decode`,
//! equal to `opentide_semantics::coded` (specs/mir.md, "Coded texts").

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

#[cfg(verus_keep_ghost)]
use opentide_semantics::coded as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::coded::then;
use opentide_semantics::words::Charset;

/// The value of a character of the base 64 alphabet.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => formal::sextet(b) == Some(n as int) && n < 64,
            None => formal::sextet(b) is None,
        },
)]
fn sextet(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

/// The value of a hexadecimal digit.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => formal::nibble(b) == Some(n as int) && n < 16,
            None => formal::nibble(b) is None,
        },
)]
fn nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// The byte two hexadecimal digits write.
#[verus_spec(r =>
    ensures
        r == formal::pair(high, low),
)]
fn pair(high: u8, low: u8) -> Option<u8> {
    match (nibble(high), nibble(low)) {
        (Some(high), Some(low)) => Some(16 * high + low),
        _ => None,
    }
}

/// The bytes a text in base 64 holds.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::from_base64(s@) == Some(r@),
            None => formal::from_base64(s@) is None,
        },
)]
#[expect(
    clippy::many_single_char_names,
    reason = "the four characters of a group"
)]
fn from_base64(s: &[u8]) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    let mut at: usize = 0;
    proof! { assert(s@.skip(0) =~= s@); assert(forall|x: Seq<u8>| Seq::<u8>::empty() + x =~= x); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            formal::from_base64(s@) == then(out@, formal::from_base64(s@.skip(at as int))),
        decreases s@.len() - at,
    ))]
    while at < s.len() {
        proof! { reveal_with_fuel(formal::from_base64, 1); }
        if s.len() - at < 4 {
            return None;
        }
        let last = s.len() - at == 4;
        let (Some(a), Some(b)) = (sextet(s[at]), sextet(s[at + 1])) else {
            return None;
        };
        proof_decl! { let ghost before = out@; }
        match (sextet(s[at + 2]), sextet(s[at + 3])) {
            (Some(c), Some(d)) => {
                out.push(a * 4 + b / 16);
                out.push(b % 16 * 16 + c / 4);
                out.push(c % 4 * 64 + d);
                proof! {
                    let made = formal::three(a as int, b as int, c as int, d as int);
                    assert(out@ =~= before + made);
                    assert(s@.skip(at as int).skip(4) =~= s@.skip(at + 4));
                    assert(forall|x: Seq<u8>| before + (made + x) =~= #[trigger] ((before + made) + x));
                }
            }
            (Some(c), None) => {
                if !last || s[at + 3] != b'=' {
                    return None;
                }
                out.push(a * 4 + b / 16);
                out.push(b % 16 * 16 + c / 4);
                proof! {
                    assert(out@ =~= before + formal::three(a as int, b as int, c as int, 0).take(2));
                }
                return Some(out);
            }
            (None, None) => {
                if !last || s[at + 2] != b'=' || s[at + 3] != b'=' {
                    return None;
                }
                out.push(a * 4 + b / 16);
                proof! {
                    assert(out@ =~= before + formal::three(a as int, b as int, 0, 0).take(1));
                }
                return Some(out);
            }
            (None, Some(_)) => return None,
        }
        at += 4;
    }
    proof! {
        reveal_with_fuel(formal::from_base64, 1);
        assert(out@ + Seq::<u8>::empty() =~= out@);
    }
    Some(out)
}

/// The bytes a text in hexadecimal holds.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::from_hex(s@) == Some(r@),
            None => formal::from_hex(s@) is None,
        },
)]
fn from_hex(s: &[u8]) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    let mut at: usize = 0;
    proof! { assert(s@.skip(0) =~= s@); assert(forall|x: Seq<u8>| Seq::<u8>::empty() + x =~= x); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            formal::from_hex(s@) == then(out@, formal::from_hex(s@.skip(at as int))),
        decreases s@.len() - at,
    ))]
    while at < s.len() {
        proof! { reveal_with_fuel(formal::from_hex, 1); }
        if s.len() - at < 2 {
            return None;
        }
        proof_decl! { let ghost before = out@; }
        let made = pair(s[at], s[at + 1])?;
        out.push(made);
        proof! {
            assert(s@.skip(at as int).skip(2) =~= s@.skip(at + 2));
            assert(forall|x: Seq<u8>| before + (seq![made] + x) =~= #[trigger] (out@ + x));
        }
        at += 2;
    }
    proof! {
        reveal_with_fuel(formal::from_hex, 1);
        assert(out@ + Seq::<u8>::empty() =~= out@);
    }
    Some(out)
}

/// The bytes a text in URL coding holds.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::from_url(s@) == Some(r@),
            None => formal::from_url(s@) is None,
        },
)]
fn from_url(s: &[u8]) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    let mut at: usize = 0;
    proof! { assert(s@.skip(0) =~= s@); assert(forall|x: Seq<u8>| Seq::<u8>::empty() + x =~= x); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            formal::from_url(s@) == then(out@, formal::from_url(s@.skip(at as int))),
        decreases s@.len() - at,
    ))]
    while at < s.len() {
        proof! { reveal_with_fuel(formal::from_url, 1); }
        proof_decl! { let ghost before = out@; }
        let (made, wide) = if s[at] != b'%' {
            (s[at], 1)
        } else if s.len() - at < 3 {
            return None;
        } else {
            (pair(s[at + 1], s[at + 2])?, 3)
        };
        out.push(made);
        proof! {
            assert(s@.skip(at as int).skip(wide as int) =~= s@.skip(at + wide));
            assert(forall|x: Seq<u8>| before + (seq![made] + x) =~= #[trigger] (out@ + x));
        }
        at += wide;
    }
    proof! {
        reveal_with_fuel(formal::from_url, 1);
        assert(out@ + Seq::<u8>::empty() =~= out@);
    }
    Some(out)
}

/// The unit of UTF-16 two bytes are.
#[verus_spec(r =>
    ensures
        r == formal::unit(first, second, low_first),
        r < 0x1_0000,
)]
fn unit(first: u8, second: u8, low_first: bool) -> u32 {
    if low_first {
        256 * u32::from(second) + u32::from(first)
    } else {
        256 * u32::from(first) + u32::from(second)
    }
}

/// The text of some bytes in UTF-16.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::from_utf16(s@, low_first) == Some(r@),
            None => formal::from_utf16(s@, low_first) is None,
        },
)]
fn from_utf16(s: &[u8], low_first: bool) -> Option<String> {
    let mut out = String::new();
    let mut at: usize = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(forall|x: Seq<char>| Seq::<char>::empty() + x =~= x);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            formal::from_utf16(s@, low_first) == match formal::from_utf16(s@.skip(at as int), low_first) {
                Some(rest) => Some(out@ + rest),
                None => None,
            },
        decreases s@.len() - at,
    ))]
    while at < s.len() {
        proof! { reveal_with_fuel(formal::from_utf16, 1); }
        proof_decl! { let ghost before = out@; }
        if s.len() - at < 2 {
            return None;
        }
        let u = unit(s[at], s[at + 1], low_first);
        let (code, wide) = if !(0xd800 <= u && u < 0xe000) {
            (u, 2)
        } else if u >= 0xdc00 || s.len() - at < 4 {
            return None;
        } else {
            let v = unit(s[at + 2], s[at + 3], low_first);
            if !(0xdc00 <= v && v < 0xe000) {
                return None;
            }
            (0x1_0000 + 1024 * (u - 0xd800) + (v - 0xdc00), 4)
        };
        // Every unit but a surrogate, and every pair, is a character.
        let made = char::from_u32(code)?;
        out.push(made);
        proof! {
            assert(made == code as char);
            assert(s@.skip(at as int).skip(wide as int) =~= s@.skip(at + wide));
            assert(forall|x: Seq<char>| before + (seq![made] + x) =~= #[trigger] (out@ + x));
        }
        at += wide;
    }
    proof! {
        reveal_with_fuel(formal::from_utf16, 1);
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    Some(out)
}

/// The text of some bytes in a charset.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::in_charset(charset, s@) == Some(r@),
            None => formal::in_charset(charset, s@) is None,
        },
)]
fn in_charset(charset: Charset, s: Vec<u8>) -> Option<String> {
    match charset {
        Charset::Utf8 => String::from_utf8(s).ok(),
        Charset::Utf16Le => from_utf16(s.as_slice(), true),
        Charset::Utf16Be => from_utf16(s.as_slice(), false),
        Charset::Latin1 => {
            let mut out = String::new();
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= s@.len(),
                    out@ == s@.take(i as int).map_values(|b: u8| b as char),
                decreases s@.len() - i,
            ))]
            while i < s.len() {
                out.push(s[i] as char);
                i += 1;
                proof! { assert(out@ =~= s@.take(i as int).map_values(|b: u8| b as char)); }
            }
            proof! { assert(s@.take(i as int) =~= s@); }
            Some(out)
        }
    }
}

macro_rules! decoder {
    ($(#[$doc:meta])* $name:ident, $from:ident, $coding:ident) => {
        $(#[$doc])*
        #[verus_spec(r =>
            ensures
                match r {
                    Some(r) => formal::decoded(formal::Coding::$coding, charset, s@) == Some(r@),
                    None => formal::decoded(formal::Coding::$coding, charset, s@) is None,
                },
        )]
        pub fn $name(charset: Option<Charset>, s: &str) -> Option<String> {
            proof! { reveal(formal::decoded); }
            let held = $from(s.as_bytes())?;
            let charset = match charset {
                Some(charset) => charset,
                None => Charset::Utf8,
            };
            in_charset(charset, held)
        }
    };
}
decoder! {
    /// The text that a text in base 64 holds.
    base64_decoded, from_base64, Base64
}
decoder! {
    /// The text that a text in hexadecimal holds.
    hex_decoded, from_hex, Hex
}
decoder! {
    /// The text that a text in URL coding holds.
    url_decoded, from_url, Url
}
