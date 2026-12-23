//! ECS checks for a query that reads ECS indices (the caller decides, with
//! `opentide_ecs::indices_are_ecs`). Kibana turns `field:value` into a
//! `match` query, a wildcard value into `query_string`, and `field < v` into
//! a `range` query; Elasticsearch fails each one when the value cannot be a
//! term of the field's type (`failed to create query`), and a wildcard on a
//! number, date, ip, or boolean field ("Can only use wildcard queries on
//! keyword and text fields").

use crate::check::{field_value, node_span, range, text};
use crate::parser;
use crate::syntax::{SyntaxElement, SyntaxKind as K, SyntaxNode};
use opentide_core::Diagnostic;
use opentide_core::LineIndex;
use opentide_core::escape::Escapes;
#[cfg(verus_keep_ghost)]
use opentide_core::escape::{code_of, named_by, no_bare, read, well_formed};
use opentide_ecs::ValueType;
#[cfg(verus_keep_ghost)]
use opentide_spec::hex_digit;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::is_char_value;
use rowan::TextRange;
use std::borrow::Cow;
use std::cell::OnceCell;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_scalar;

/// A literal as Kibana reads it: its text, and whether it holds an
/// unescaped `*` (a wildcard; quoted strings never do).
pub(crate) fn literal(element: &SyntaxElement, source: &str) -> (String, bool) {
    read_literal(element.kind(), text(element.text_range(), source))
}

/// [`literal`] of a token of kind `kind` and text `raw`.
fn read_literal(kind: K, raw: &str) -> (String, bool) {
    if kind == K::QuotedString {
        return (unescape_quoted(quote_body(raw)), false);
    }
    unescape(raw)
}

/// The value of the hex digit `b`.
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> v < 16 && hex_digit(b) == Some(v as u8) && b < 0x80u8,
        r is None ==> hex_digit(b) is None,
)]
fn nibble(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some(u32::from(b - b'0')),
        b'a'..=b'f' => Some(u32::from(b - b'a') + 10),
        b'A'..=b'F' => Some(u32::from(b - b'A') + 10),
        _ => None,
    }
}

/// The code unit of `\uXXXX`'s four hex digits.
///
/// Proved (#2640): `Some` exactly when they are four hex digits
/// (`quad_value`), with their value; a sign, a space is `None`.
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> quad_value(seq![a, b, c, d]) == Some(v as nat) && v <= 0xFFFF,
        r is None ==> quad_value(seq![a, b, c, d]) is None,
)]
fn quad_of(a: u8, b: u8, c: u8, d: u8) -> Option<u32> {
    let (Some(first), Some(second), Some(third), Some(fourth)) =
        (nibble(a), nibble(b), nibble(c), nibble(d))
    else {
        return None;
    };
    Some(4096 * first + 256 * second + 16 * third + fourth)
}

/// The code unit of the `\uXXXX` escape whose `\` is at `i`:
/// `unit_at`.
#[verus_spec(r =>
    ensures
        r matches Some(u) ==> unit_at(t@, i as int) == Some(u as nat) && u <= 0xFFFF && i + 6
            <= t@.len() && t@[i as int + 5] < 0x80u8,
        r is None ==> unit_at(t@, i as int) is None,
)]
fn unit_exec(t: &[u8], i: usize) -> Option<u32> {
    if t.len() < 6 || i > t.len() - 6 || t[i] != b'\\' || t[i + 1] != b'u' {
        return None;
    }
    proof! {
        let s = t@.subrange(i as int + 2, i as int + 6);
        assert(s =~= seq![t@[i as int + 2], t@[i as int + 3], t@[i as int + 4], t@[i as int + 5]]);
    }
    let r = quad_of(t[i + 2], t[i + 3], t[i + 4], t[i + 5]);
    if r.is_some() {
        proof! {
            assert(hex_digit(t@[i as int + 5]) is Some);
            assert(t@[i as int + 5] < 0x80u8);
        }
    }
    r
}

/// The character `\uXXXX` at `i` stands for: `u_escape`.
#[expect(
    clippy::question_mark,
    clippy::manual_range_contains,
    clippy::collapsible_if,
    reason = "Verus reads these forms, not `?`, `Range::contains` or let chains"
)]
#[verus_spec(r =>
    ensures
        r matches Some((v, n)) ==> u_escape(t@, i as int) == Some((v as nat, n == 12)) && (n == 6
            || n == 12) && is_char_value(v as nat) && i + n <= t@.len() && t@[i + n - 1]
            < 0x80u8,
        r is None ==> u_escape(t@, i as int) is None,
)]
fn u_escape_at(t: &[u8], i: usize) -> Option<(u32, usize)> {
    let Some(u) = unit_exec(t, i) else {
        return None;
    };
    if u < 0xD800 || u >= 0xE000 {
        return Some((u, 6));
    }
    if u <= 0xDBFF {
        proof! {
            // A slice's length is a `usize`, so `i + 6`, within it, is one.
            assert(t@.len() == t.len());
        }
        if let Some(l) = unit_exec(t, i + 6) {
            if 0xDC00 <= l && l <= 0xDFFF {
                return Some((0x10000 + (u - 0xD800) * 1024 + (l - 0xDC00), 12));
            }
        }
    }
    None
}

/// The character of a Unicode scalar value (`u_escape_at` returns only those): `char::from_u32`
/// has no other answer for one.
#[verus_spec(c => requires is_char_value(v as nat), ensures c as u32 == v)]
fn scalar_char(v: u32) -> char {
    match char::from_u32(v) {
        Some(c) => c,
        None => {
            proof! {
                assert(false);
            }
            ' '
        }
    }
}

/// The control character `\k` stands for: `control_byte`.
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> (c as u32) < 0x80 && control_byte(k) == Some((c as u32) as u8),
        r is None ==> control_byte(k) is None,
)]
fn control_char(k: u8) -> Option<char> {
    match k {
        b't' => Some('\t'),
        b'r' => Some('\r'),
        b'n' => Some('\n'),
        _ => None,
    }
}

/// What `\k` stands for inside quotes: `quoted_escape`.
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> (c as u32) < 0x80 && quoted_escape(k) == Some((c as u32) as u8),
        r is None ==> quoted_escape(k) is None,
)]
fn quoted_char(k: u8) -> Option<char> {
    match control_char(k) {
        Some(c) => Some(c),
        None => match k {
            b'\\' => Some('\\'),
            b'"' => Some('"'),
            _ => None,
        },
    }
}

/// `raw`'s bytes (`bytes`) from `from` to `to`, for a `from` on a char
/// boundary and a `to` that is the end or an ASCII byte: `str::split_at`, at
/// char boundaries.
#[verus_spec(r =>
    requires
        bytes@ == raw.spec_bytes(),
        from <= to <= raw.spec_bytes().len(),
        vstd::utf8::is_char_boundary(raw.spec_bytes(), from as int),
        to < raw.spec_bytes().len() ==> raw.spec_bytes()[to as int] < 0x80u8,
    ensures
        r.spec_bytes() == raw.spec_bytes().subrange(from as int, to as int),
)]
fn plain_run<'a>(raw: &'a str, bytes: &[u8], from: usize, to: usize) -> &'a str {
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        vstd::utf8::valid_utf8_split(raw.spec_bytes(), from as int);
    }
    let tail = raw.split_at(from).1;
    if to == bytes.len() {
        proof! {
            assert(tail.spec_bytes() =~= raw.spec_bytes().subrange(from as int, to as int));
        }
        return tail;
    }
    proof! {
        let ghost b = raw.spec_bytes();
        assert(tail.spec_bytes()[(to - from) as int] == b[to as int]);
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(
            tail.spec_bytes(),
            (to - from) as int,
        );
    }
    let r = tail.split_at(to - from).0;
    proof! {
        assert(r.spec_bytes() =~= raw.spec_bytes().subrange(from as int, to as int));
    }
    r
}

/// Appends `raw`'s bytes `from..to` to `out`, as `plain_run` reads them.
#[verus_spec(
    requires
        t@ == raw.spec_bytes(),
        from <= to <= t@.len(),
        vstd::utf8::is_char_boundary(t@, from as int),
        to < t@.len() ==> t@[to as int] < 0x80u8,
    ensures
        vstd::utf8::encode_utf8(final(out)@) == vstd::utf8::encode_utf8(old(out)@) + t@.subrange(
            from as int,
            to as int,
        ),
)]
fn copy_run(out: &mut String, raw: &str, t: &[u8], from: usize, to: usize) {
    proof_decl! { let ghost before = out@; }
    let plain = plain_run(raw, t, from, to);
    out.push_str(plain);
    proof! {
        vstd::utf8::encode_utf8_concat(before, plain@);
        assert(out@ == before + plain@);
        assert(plain.spec_bytes() == t@.subrange(from as int, to as int));
    }
}

/// Appends `c` to `out`.
#[verus_spec(
    ensures
        vstd::utf8::encode_utf8(final(out)@) == vstd::utf8::encode_utf8(old(out)@) + vstd::utf8::encode_scalar(
            c as u32,
        ),
)]
fn push_char(out: &mut String, c: char) {
    proof_decl! { let ghost before = out@; }
    out.push(c);
    proof! {
        vstd::utf8::encode_utf8_push(before, c);
    }
}

/// A quoted string token's body: the text between its first and last byte
/// (`"…"`), empty for a token shorter than two bytes or one whose first or
/// last byte starts or ends a character of several bytes.
///
/// Proved: no panic, and the body's bytes are `t[1..len - 1]` in that case.
/// The one place a quoted token's quotes are taken off, for the decoder
/// ([`unescape_quoted`]) and the checks.
#[verus_spec(r =>
    ensures
        r.spec_bytes() == if raw.spec_bytes().len() >= 2 && raw.spec_bytes()[0] < 0x80u8
            && raw.spec_bytes()[raw.spec_bytes().len() - 1] < 0x80u8 {
            raw.spec_bytes().subrange(1, raw.spec_bytes().len() - 1)
        } else {
            Seq::<u8>::empty()
        },
)]
pub(crate) fn quote_body(raw: &str) -> &str {
    let t = raw.as_bytes();
    let len = t.len();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        vstd::utf8::is_char_boundary_start_end_of_seq(t@);
    }
    if len < 2 || t[0] >= 0x80 || t[len - 1] >= 0x80 {
        let r = plain_run(raw, t, len, len);
        proof! {
            assert(r.spec_bytes() =~= Seq::<u8>::empty());
        }
        return r;
    }
    proof! {
        opentide_spec::lemma_ascii_char(t@, 0);
    }
    plain_run(raw, t, 1, len - 1)
}

/// Kibana's reading of a quoted string's body (`QuotedCharacter`): `\t`,
/// `\r`, `\n`, `\uXXXX`, `\\` and `\"` are escapes; a backslash before any
/// other character, or before a `u` without four hex digits, is a backslash,
/// and the character after it is read as itself. Unquoted values read
/// `\x` as `x` for every `x` (`unescape`); quoted ones keep it (#2927).
///
/// Kibana reads each `\uXXXX` as one UTF-16 code unit
/// (`String.fromCharCode`), so a high surrogate then a low one is one
/// character (`\uD83D\uDE00` is 😀). A lone surrogate, which a Rust string
/// cannot hold, is kept as written, its backslash included.
///
/// Proved (#2927): no panic, and the value's bytes are `quoted_value_from`
/// of the body's; on a body with nothing bare under Kibana's quoted table
/// (`kuery_escapes`) it is the table's own reading
/// (`lemma_quoted_value_agrees`). Text between escapes is copied as the
/// body's own bytes, one `push_str` per run.
#[verus_spec(r => ensures vstd::utf8::encode_utf8(r@) == quoted_value_from(inner.spec_bytes(), 0))]
pub(crate) fn unescape_quoted(inner: &str) -> String {
    let t = inner.as_bytes();
    let len = t.len();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(inner@);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(t@.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(vstd::utf8::is_char_boundary(t@, 0));
    }
    let mut out = String::with_capacity(len);
    let mut i: usize = 0;
    let mut run: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t@ == inner.spec_bytes(),
            len == t@.len(),
            vstd::utf8::valid_utf8(t@),
            run <= i <= len,
            vstd::utf8::is_char_boundary(t@, run as int),
            quoted_value_from(t@, 0) == vstd::utf8::encode_utf8(out@) + t@.subrange(
                run as int,
                i as int,
            ) + quoted_value_from(t@, i as int),
        decreases len - i,
    ))]
    while i < len {
        if t[i] == b'\\' && i + 1 < len {
            proof! {
                opentide_spec::lemma_ascii_char(t@, i as int);
            }
            if let Some(c) = quoted_char(t[i + 1]) {
                copy_run(&mut out, inner, t, run, i);
                push_char(&mut out, c);
                proof! {
                    opentide_spec::lemma_ascii_char(t@, i + 1);
                    opentide_spec::lemma_encode_scalar(c);
                    assert(vstd::utf8::encode_scalar(c as u32) =~= seq![(c as u32) as u8]);
                    assert(t@.subrange(i + 2, i + 2) =~= Seq::<u8>::empty());
                    assert(quoted_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                        i + 2,
                        i + 2,
                    ) + quoted_value_from(t@, i + 2));
                }
                run = i + 2;
                i += 2;
            } else if let Some((v, n)) = u_escape_at(t, i) {
                copy_run(&mut out, inner, t, run, i);
                let c = scalar_char(v);
                push_char(&mut out, c);
                proof! {
                    opentide_spec::lemma_ascii_char(t@, (i + n - 1) as int);
                    assert(t@.subrange((i + n) as int, (i + n) as int) =~= Seq::<u8>::empty());
                    assert(quoted_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                        (i + n) as int,
                        (i + n) as int,
                    ) + quoted_value_from(t@, (i + n) as int));
                }
                run = i + n;
                i += n;
            } else {
                // A backslash that starts no escape is a backslash: it
                // stays in the run, and the scan goes on after it.
                proof! {
                    assert(t@.subrange(run as int, i + 1) =~= t@.subrange(run as int, i as int)
                        + seq![92u8]);
                    assert(quoted_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                        run as int,
                        i + 1,
                    ) + quoted_value_from(t@, i + 1));
                }
                i += 1;
            }
        } else {
            proof! {
                assert(t@.subrange(run as int, i + 1) =~= t@.subrange(run as int, i as int) + seq![
                    t@[i as int],
                ]);
                assert(quoted_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                    run as int,
                    i + 1,
                ) + quoted_value_from(t@, i + 1));
            }
            i += 1;
        }
    }
    copy_run(&mut out, inner, t, run, len);
    proof! {
        assert(quoted_value_from(t@, len as int) =~= Seq::<u8>::empty());
    }
    out
}

/// The end of the four characters taken as they stand after a `\u` at `i`
/// that decodes to no character (`unq_value` with four characters to take):
/// the escape is dropped, and the characters are `t[i + 2..q]`.
#[verus_spec(q =>
    requires
        i + 1 < t@.len(),
        t@[i as int] == 92u8,
        t@[i as int + 1] == 117u8,
        unit_at(t@, i as int) is None,
    ensures
        i + 2 <= q <= t@.len(),
        unq_value(t@, i as int, 0) == t@.subrange(i + 2, q as int) + unq_value(t@, q as int, 0),
        unq_wild(t@, i as int, 0) == unq_wild(t@, q as int, 0),
)]
fn skip_four(t: &[u8], i: usize) -> usize {
    let len = t.len();
    let mut q = i + 2;
    let mut left: usize = 4;
    proof! {
        assert(u_escape(t@, i as int) is None);
        assert(t@.subrange(i + 2, i + 2) =~= Seq::<u8>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == t@.len(),
            i + 2 <= q <= len,
            left <= 4,
            i + 1 < len,
            t@[i as int] == 92u8,
            t@[i as int + 1] == 117u8,
            unit_at(t@, i as int) is None,
            unq_value(t@, i as int, 0) == unq_value(t@, i + 2, 4),
            unq_wild(t@, i as int, 0) == unq_wild(t@, i + 2, 4),
            unq_value(t@, i + 2, 4) == t@.subrange(i + 2, q as int) + unq_value(
                t@,
                q as int,
                left as nat,
            ),
            unq_wild(t@, i + 2, 4) == unq_wild(t@, q as int, left as nat),
        decreases len - q,
    ))]
    while q < len && left > 0 {
        if t[q] < 0x80 || t[q] >= 0xC0 {
            left -= 1;
        }
        proof! {
            assert(t@.subrange(i + 2, q + 1) =~= t@.subrange(i + 2, q as int) + seq![
                t@[q as int],
            ]);
        }
        q += 1;
    }
    proof! {
        assert(unq_value(t@, q as int, left as nat) == unq_value(t@, q as int, 0));
        assert(unq_wild(t@, q as int, left as nat) == unq_wild(t@, q as int, 0));
    }
    q
}

/// An unquoted value as Kibana reads it, and whether it holds an unescaped
/// `*` (a wildcard): `\t`, `\r`, `\n` are control characters, and a
/// backslash before any other character keeps that character (`\*`, `\:`,
/// `\and`). A surrogate pair of `\uXXXX` is one character, as in quotes, and
/// a lone surrogate, which a Rust string cannot hold, is kept as written
/// (`\uD83D`), as in quotes. Any other `\u` that decodes to no character
/// (`\u+041`, `\u41`) reads as the four characters after it.
///
/// Proved (#2927): no panic, and the value's bytes and its wildcard flag are
/// `unq_value` and `unq_wild` of the text's. Text between escapes is copied
/// as the value's own bytes, one `push_str` per run.
#[expect(
    clippy::too_many_lines,
    clippy::redundant_pattern_matching,
    reason = "one loop over the value, a branch for each escape, its proof in line; Verus learns the unit's value from the pattern, not from `is_some`"
)]
#[verus_verify(spinoff_prover, rlimit(60))]
#[verus_spec(r =>
    ensures
        vstd::utf8::encode_utf8(r.0@) == unq_value(raw.spec_bytes(), 0, 0),
        r.1 == unq_wild(raw.spec_bytes(), 0, 0),
)]
pub(crate) fn unescape(raw: &str) -> (String, bool) {
    let t = raw.as_bytes();
    let len = t.len();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(t@.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(vstd::utf8::is_char_boundary(t@, 0));
    }
    let mut out = String::with_capacity(len);
    let mut wild = false;
    let mut i: usize = 0;
    let mut run: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t@ == raw.spec_bytes(),
            len == t@.len(),
            vstd::utf8::valid_utf8(t@),
            run <= i <= len,
            vstd::utf8::is_char_boundary(t@, run as int),
            unq_value(t@, 0, 0) == vstd::utf8::encode_utf8(out@) + t@.subrange(
                run as int,
                i as int,
            ) + unq_value(t@, i as int, 0),
            unq_wild(t@, 0, 0) == (wild || unq_wild(t@, i as int, 0)),
        decreases len - i,
    ))]
    while i < len {
        if t[i] == b'\\' {
            proof! {
                opentide_spec::lemma_ascii_char(t@, i as int);
            }
            if i + 1 >= len {
                // A backslash at the end is dropped.
                copy_run(&mut out, raw, t, run, i);
                proof! {
                    assert(t@.subrange(len as int, len as int) =~= Seq::<u8>::empty());
                    assert(unq_value(t@, len as int, 0) =~= Seq::<u8>::empty());
                }
                run = len;
                i = len;
            } else if let Some(c) = control_char(t[i + 1]) {
                copy_run(&mut out, raw, t, run, i);
                push_char(&mut out, c);
                proof! {
                    opentide_spec::lemma_ascii_char(t@, i + 1);
                    opentide_spec::lemma_encode_scalar(c);
                    assert(vstd::utf8::encode_scalar(c as u32) =~= seq![(c as u32) as u8]);
                    assert(t@.subrange(i + 2, i + 2) =~= Seq::<u8>::empty());
                    assert(unq_value(t@, 0, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                        i + 2,
                        i + 2,
                    ) + unq_value(t@, i + 2, 0));
                }
                run = i + 2;
                i += 2;
            } else if t[i + 1] == b'u' {
                proof! {
                    opentide_spec::lemma_ascii_char(t@, i + 1);
                }
                if let Some((v, n)) = u_escape_at(t, i) {
                    copy_run(&mut out, raw, t, run, i);
                    let c = scalar_char(v);
                    push_char(&mut out, c);
                    proof! {
                        opentide_spec::lemma_ascii_char(t@, (i + n - 1) as int);
                        assert(t@.subrange((i + n) as int, (i + n) as int) =~= Seq::<u8>::empty());
                        assert(unq_value(t@, 0, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                            (i + n) as int,
                            (i + n) as int,
                        ) + unq_value(t@, (i + n) as int, 0));
                    }
                    run = i + n;
                    i += n;
                } else if let Some(_) = unit_exec(t, i) {
                    // A lone surrogate is kept as written, `\uXXXX`: part
                    // of the run.
                    proof! {
                        assert(t@.subrange(run as int, i + 6) =~= t@.subrange(run as int, i as int)
                            + t@.subrange(i as int, i + 6));
                        assert(unq_value(t@, 0, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                            run as int,
                            i + 6,
                        ) + unq_value(t@, i + 6, 0));
                    }
                    i += 6;
                } else {
                    // `\u` is dropped and the next four characters are
                    // taken as they stand.
                    copy_run(&mut out, raw, t, run, i);
                    run = i + 2;
                    let q = skip_four(t, i);
                    proof! {
                        assert(unq_value(t@, 0, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                            i + 2,
                            q as int,
                        ) + unq_value(t@, q as int, 0));
                    }
                    i = q;
                }
            } else {
                // Any other character after a backslash is itself.
                copy_run(&mut out, raw, t, run, i);
                proof! {
                    assert(t@.subrange(i + 1, i + 2) =~= seq![t@[i as int + 1]]);
                    assert(unq_value(t@, 0, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                        i + 1,
                        i + 2,
                    ) + unq_value(t@, i + 2, 0));
                }
                run = i + 1;
                i += 2;
            }
        } else if t[i] == b'*' {
            wild = true;
            proof! {
                assert(t@.subrange(run as int, i + 1) =~= t@.subrange(run as int, i as int) + seq![
                    t@[i as int],
                ]);
                assert(unq_value(t@, 0, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                    run as int,
                    i + 1,
                ) + unq_value(t@, i + 1, 0));
            }
            i += 1;
        } else {
            proof! {
                assert(t@.subrange(run as int, i + 1) =~= t@.subrange(run as int, i as int) + seq![
                    t@[i as int],
                ]);
                assert(unq_value(t@, 0, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                    run as int,
                    i + 1,
                ) + unq_value(t@, i + 1, 0));
            }
            i += 1;
        }
    }
    copy_run(&mut out, raw, t, run, len);
    proof! {
        assert(unq_value(t@, len as int, 0) =~= Seq::<u8>::empty());
    }
    (out, wild)
}

/// The entries of [`kuery_escapes`].
#[verus_verify]
const KUERY_NAMED: [(char, char); 5] = [
    ('\\', '\\'),
    ('"', '"'),
    ('\t', 't'),
    ('\r', 'r'),
    ('\n', 'n'),
];

/// Kibana's escape table for a quoted string (`opentide_core::escape`): a
/// backslash, then `\`, `"`, `t`, `r` or `n`.
///
/// Proved: the table is `kuery_named` after `\`, and well formed. No writer
/// uses it yet; `lemma_quoted_value_agrees` holds `unescape_quoted` to it,
/// and a test writes with it and reads back.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the table unescape_quoted is proved against (#2927); no writer yet"
    )
)]
#[verus_spec(t => ensures t.escape == '\\', t.named@ == kuery_named(), well_formed(t))]
pub(crate) fn kuery_escapes() -> Escapes {
    let t = Escapes {
        escape: '\\',
        named: &KUERY_NAMED,
    };
    proof! {
        assert(t.named@ =~= kuery_named());
        reveal_with_fuel(code_of, 2);
    }
    t
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What `\uXXXX` decodes: four bytes, each a hex digit, and their value;
/// `None` for anything else.
pub(crate) open spec fn quad_value(s: Seq<u8>) -> Option<nat> {
    if s.len() == 4 && hex_digit(s[0]) is Some && hex_digit(s[1]) is Some && hex_digit(s[2]) is Some
        && hex_digit(s[3]) is Some {
        Some(
            4096 * (hex_digit(s[0])->0 as nat) + 256 * (hex_digit(s[1])->0 as nat) + 16 * (
            hex_digit(s[2])->0 as nat) + (hex_digit(s[3])->0 as nat),
        )
    } else {
        None
    }
}

/// The code unit of the `\uXXXX` escape whose `\` is at byte `i` of `t`:
/// `Some` when `\u` and four hex digits stand there.
pub(crate) open spec fn unit_at(t: Seq<u8>, i: int) -> Option<nat> {
    if 0 <= i && i + 6 <= t.len() && t[i] == 92u8 && t[i + 1] == 117u8 {
        quad_value(t.subrange(i + 2, i + 6))
    } else {
        None
    }
}

/// The character `\uXXXX` at byte `i` stands for, as Kibana reads it
/// (`String.fromCharCode` per escape, so a high surrogate and a low one
/// right after it are one character): its value, and whether it took the
/// pair (twelve bytes, else six). `None` for a lone surrogate, which a Rust
/// string cannot hold, and for no `\u` escape.
pub(crate) open spec fn u_escape(t: Seq<u8>, i: int) -> Option<(nat, bool)> {
    match unit_at(t, i) {
        None => None,
        Some(u) => {
            if is_char_value(u) {
                Some((u, false))
            } else if u <= 0xDBFF && unit_at(t, i + 6) is Some && 0xDC00 <= unit_at(t, i + 6)->0
                && unit_at(t, i + 6)->0 <= 0xDFFF {
                Some(
                    (
                        (0x10000 + (u - 0xD800) * 1024 + (unit_at(t, i + 6)->0 - 0xDC00)) as nat,
                        true,
                    ),
                )
            } else {
                None
            }
        },
    }
}

/// The bytes a `u_escape` takes: twelve for a pair, six for one unit.
pub(crate) open spec fn esc_len(pair: bool) -> int {
    if pair {
        12
    } else {
        6
    }
}

/// What `\k` reads as in both Kibana's quoted strings and its unquoted
/// values: the control character `\t`, `\r` and `\n` stand for.
pub(crate) open spec fn control_byte(k: u8) -> Option<u8> {
    if k == 116u8 {
        Some(9u8)
    } else if k == 114u8 {
        Some(13u8)
    } else if k == 110u8 {
        Some(10u8)
    } else {
        None
    }
}

/// What `\k` reads as inside quotes: a control character, or `\` and `"`
/// as themselves (`QuotedCharacter`).
pub(crate) open spec fn quoted_escape(k: u8) -> Option<u8> {
    if control_byte(k) is Some {
        control_byte(k)
    } else if k == 92u8 || k == 34u8 {
        Some(k)
    } else {
        None
    }
}

/// The UTF-8 bytes of the value of a quoted string's body `t`, read from
/// byte `i` as Kibana reads it: `\t`, `\r`, `\n`, `\\` and `\"` are escapes,
/// a `\uXXXX` is its character (a pair of surrogates one character), and any
/// other backslash is a backslash, the character after it read as itself. A
/// backslash before a character of several bytes keeps the character: its
/// lead byte is itself, and its other bytes are no backslash. A lone
/// surrogate (`\uD83D`) is kept as written.
pub(crate) open spec fn quoted_value_from(t: Seq<u8>, i: int) -> Seq<u8>
    decreases t.len() - i,
{
    if i < 0 || i >= t.len() {
        Seq::empty()
    } else if t[i] == 92u8 && i + 1 < t.len() {
        match quoted_escape(t[i + 1]) {
            Some(b) => seq![b] + quoted_value_from(t, i + 2),
            None => match u_escape(t, i) {
                Some((v, pair)) => encode_scalar(v as u32) + quoted_value_from(
                    t,
                    i + esc_len(pair),
                ),
                None => seq![92u8] + quoted_value_from(t, i + 1),
            },
        }
    } else {
        seq![t[i]] + quoted_value_from(t, i + 1)
    }
}

/// The UTF-8 bytes of an unquoted value `t` read from byte `i` as Kibana
/// reads it (`UnquotedCharacter`), with `k` characters still to be taken as
/// they stand: `\t`, `\r`, `\n` are control characters, `\uXXXX` its
/// character (a pair of surrogates one; a lone surrogate kept as written),
/// a backslash before any other character is dropped and the character is
/// itself, a backslash at the end is dropped. A `\u` that decodes to no
/// character (`\u+041`, `\u41`) is dropped and the four characters after it
/// are taken as they stand (`k` = 4). A multi-byte character after a
/// backslash keeps its lead byte as itself, and its other bytes are plain.
pub(crate) open spec fn unq_value(t: Seq<u8>, i: int, k: nat) -> Seq<u8>
    decreases t.len() - i,
{
    if i < 0 || i >= t.len() {
        Seq::empty()
    } else if k > 0 {
        seq![t[i]] + unq_value(
            t,
            i + 1,
            if vstd::utf8::is_continuation_byte(t[i]) {
                k
            } else {
                (k - 1) as nat
            },
        )
    } else if t[i] == 92u8 {
        if i + 1 >= t.len() {
            Seq::empty()
        } else if control_byte(t[i + 1]) is Some {
            seq![control_byte(t[i + 1])->0] + unq_value(t, i + 2, 0)
        } else if t[i + 1] == 117u8 {
            match u_escape(t, i) {
                Some((v, pair)) => encode_scalar(v as u32) + unq_value(t, i + esc_len(pair), 0),
                None => if unit_at(t, i) is Some {
                    t.subrange(i, i + 6) + unq_value(t, i + 6, 0)
                } else {
                    unq_value(t, i + 2, 4)
                },
            }
        } else {
            seq![t[i + 1]] + unq_value(t, i + 2, 0)
        }
    } else {
        seq![t[i]] + unq_value(t, i + 1, 0)
    }
}

/// Whether the unquoted value `t` read from byte `i` (with `k` characters
/// still taken as they stand) holds an unescaped `*`: a wildcard.
pub(crate) open spec fn unq_wild(t: Seq<u8>, i: int, k: nat) -> bool
    decreases t.len() - i,
{
    if i < 0 || i >= t.len() {
        false
    } else if k > 0 {
        unq_wild(
            t,
            i + 1,
            if vstd::utf8::is_continuation_byte(t[i]) {
                k
            } else {
                (k - 1) as nat
            },
        )
    } else if t[i] == 92u8 {
        if i + 1 >= t.len() {
            false
        } else if control_byte(t[i + 1]) is Some {
            unq_wild(t, i + 2, 0)
        } else if t[i + 1] == 117u8 {
            match u_escape(t, i) {
                Some((v, pair)) => unq_wild(t, i + esc_len(pair), 0),
                None => if unit_at(t, i) is Some {
                    unq_wild(t, i + 6, 0)
                } else {
                    unq_wild(t, i + 2, 4)
                },
            }
        } else {
            unq_wild(t, i + 2, 0)
        }
    } else if t[i] == 42u8 {
        true
    } else {
        unq_wild(t, i + 1, 0)
    }
}

/// Kibana's named escapes inside quotes: `\\`, `\"`, `\t`, `\r`, `\n`.
pub(crate) open spec fn kuery_named() -> Seq<(char, char)> {
    seq![('\\', '\\'), ('"', '"'), ('\t', 't'), ('\r', 'r'), ('\n', 'n')]
}

/// The code `k` names in Kibana's table is ASCII, and what the quoted
/// reader reads for a backslash before it (`quoted_escape`) is the byte of
/// the character it names.
proof fn lemma_kuery_named_by(k: char)
    ensures
        named_by(kuery_named(), k) matches Some(c) ==> (k as u32) < 0x80 && (c as u32) < 0x80
            && quoted_escape((k as u32) as u8) == Some((c as u32) as u8),
{
    reveal_with_fuel(named_by, 6);
    let n = kuery_named();
    assert(n.skip(1) =~= seq![('"', '"'), ('\t', 't'), ('\r', 'r'), ('\n', 'n')]);
    assert(n.skip(1).skip(1) =~= seq![('\t', 't'), ('\r', 'r'), ('\n', 'n')]);
    assert(n.skip(1).skip(1).skip(1) =~= seq![('\r', 'r'), ('\n', 'n')]);
    assert(n.skip(1).skip(1).skip(1).skip(1) =~= seq![('\n', 'n')]);
    assert(n.skip(1).skip(1).skip(1).skip(1).skip(1) =~= Seq::<(char, char)>::empty());
}

/// Bytes from `a` to `b` with no backslash among them are themselves in the
/// value.
proof fn lemma_quoted_value_plain(t: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|k: int| a <= k < b ==> t[k] != 92u8,
    ensures
        quoted_value_from(t, a) == t.subrange(a, b) + quoted_value_from(t, b),
    decreases b - a,
{
    if a == b {
        assert(t.subrange(a, b) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + quoted_value_from(t, b) =~= quoted_value_from(t, b));
    } else {
        lemma_quoted_value_plain(t, a + 1, b);
        assert(seq![t[a]] + (t.subrange(a + 1, b) + quoted_value_from(t, b)) =~= t.subrange(a, b)
            + quoted_value_from(t, b));
    }
}

/// The UTF-8 bytes of a character that is no backslash hold no backslash.
proof fn lemma_no_backslash_byte(c: char)
    requires
        c != '\\',
    ensures
        forall|k: int|
            0 <= k < vstd::utf8::encode_scalar(c as u32).len()
                ==> #[trigger] vstd::utf8::encode_scalar(c as u32)[k] != 92u8,
{
    opentide_spec::lemma_encode_scalar(c);
    let e = vstd::utf8::encode_scalar(c as u32);
    assert forall|k: int| 0 <= k < e.len() implies #[trigger] e[k] != 92u8 by {
        if k >= 1 {
            assert(vstd::utf8::is_continuation_byte(e[k]));
        } else if (c as u32) >= 0x80 {
            assert(e[0] >= 0x80u8);
        }
    }
}

/// The quoted reader agrees with the table's canonical decoder
/// (`escape::read`): a body `b` with nothing bare under Kibana's quoted
/// table, read by `escape::read` as `v`, is `v`'s bytes in the value of any
/// body that holds `b`'s bytes from byte `i`, whatever follows. The
/// agreement a language proves for its table (`opentide_core::escape`, as
/// KQL's `lemma_kql_value_agrees`).
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub(crate) proof fn lemma_quoted_value_agrees(
    t: Escapes,
    b: Seq<char>,
    v: Seq<char>,
    body: Seq<u8>,
    i: int,
)
    requires
        t.escape == '\\',
        t.named@ == kuery_named(),
        no_bare(t, b),
        read(t, b) == Some(v),
        0 <= i,
        i + vstd::utf8::encode_utf8(b).len() <= body.len(),
        body.subrange(i, i + vstd::utf8::encode_utf8(b).len()) == vstd::utf8::encode_utf8(b),
    ensures
        quoted_value_from(body, i) == vstd::utf8::encode_utf8(v) + quoted_value_from(
            body,
            i + vstd::utf8::encode_utf8(b).len(),
        ),
    decreases b.len(),
{
    let e = vstd::utf8::encode_utf8(b);
    if b.len() == 0 {
        assert(v =~= Seq::<char>::empty());
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + quoted_value_from(body, i) =~= quoted_value_from(body, i));
    } else if b[0] == '\\' {
        let k = b[1];
        let c = named_by(t.named@, k)->Some_0;
        let rest = b.skip(2);
        let w = read(t, rest)->Some_0;
        lemma_kuery_named_by(k);
        opentide_spec::lemma_encode_scalar('\\');
        opentide_spec::lemma_encode_scalar(k);
        opentide_spec::lemma_encode_scalar(c);
        assert(b =~= seq!['\\', k] + rest);
        vstd::utf8::encode_utf8_concat(seq!['\\', k], rest);
        assert(seq!['\\', k] =~= seq!['\\'].push(k));
        vstd::utf8::encode_utf8_push(seq!['\\'], k);
        assert(seq!['\\'] =~= Seq::<char>::empty().push('\\'));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), '\\');
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        let er = vstd::utf8::encode_utf8(rest);
        assert(e =~= seq![92u8, (k as u32) as u8] + er);
        assert(body[i] == e[0]);
        assert(body[i + 1] == e[1]);
        assert(body.subrange(i + 2, i + 2 + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies body.subrange(
                i + 2,
                i + 2 + er.len(),
            )[m] == er[m] by {
                assert(body[i + 2 + m] == body.subrange(i, i + e.len())[2 + m]);
            }
        }
        lemma_quoted_value_agrees(t, rest, w, body, i + 2);
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_scalar(c as u32) =~= seq![(c as u32) as u8]);
        assert(quoted_value_from(body, i) =~= vstd::utf8::encode_utf8(v) + quoted_value_from(
            body,
            i + e.len(),
        ));
    } else {
        let c = b[0];
        let rest = b.skip(1);
        let w = read(t, rest)->Some_0;
        let ec = vstd::utf8::encode_scalar(c as u32);
        let er = vstd::utf8::encode_utf8(rest);
        assert(b =~= seq![c] + rest);
        vstd::utf8::encode_utf8_concat(seq![c], rest);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(e =~= ec + er);
        lemma_no_backslash_byte(c);
        assert forall|m: int| i <= m < i + ec.len() implies body[m] != 92u8 by {
            assert(body[m] == body.subrange(i, i + e.len())[m - i]);
            assert(e[m - i] == ec[m - i]);
        }
        lemma_quoted_value_plain(body, i, i + ec.len());
        assert(body.subrange(i, i + ec.len()) =~= ec) by {
            assert forall|m: int| 0 <= m < ec.len() implies body.subrange(i, i + ec.len())[m]
                == ec[m] by {
                assert(body[i + m] == body.subrange(i, i + e.len())[m]);
            }
        }
        assert(body.subrange(i + ec.len(), i + ec.len() + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies body.subrange(
                i + ec.len(),
                i + ec.len() + er.len(),
            )[m] == er[m] by {
                assert(body[i + ec.len() + m] == body.subrange(i, i + e.len())[ec.len() + m]);
            }
        }
        lemma_quoted_value_agrees(t, rest, w, body, i + ec.len());
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(quoted_value_from(body, i) =~= vstd::utf8::encode_utf8(v) + quoted_value_from(
            body,
            i + e.len(),
        ));
    }
}

} // verus!

/// A field's name as Kibana reads it: its literal, escapes decoded
/// ([`literal`]), a wildcard (`event.*`) kept. An unquoted name is trimmed
/// after decoding (`UnquotedLiteral` ends in `trim()`, so `host.name\t` is
/// `host.name`, with JavaScript's white space: [`js_white_space`]); a
/// quoted one keeps its spaces (`QuotedString` has no
/// `trim()`: `" process.name"` names no ECS field). The one reading of a
/// field name for the checks and completion (review of #3194: a quoted name
/// was taken with its quotes stripped and its escapes left in).
///
/// A name with no `\` has no escape to decode: it is the source's own text,
/// borrowed, and only a name with an escape allocates. The literal is found
/// on the green tree, whose children are read in place: a cursor element
/// (`children_with_tokens`) is an allocation of its own. Range checks read
/// a name on every range node, and the allocation budget holds them to it.
pub(crate) fn field_text<'a>(node: &SyntaxNode, source: &'a str) -> Option<(Cow<'a, str>, bool)> {
    let mut at = node.text_range().start();
    let mut inner = None;
    for child in node.green().children() {
        let kind = K::from_raw(child.kind());
        if kind != K::Whitespace {
            inner = Some((kind, TextRange::at(at, child.text_len())));
            break;
        }
        at += child.text_len();
    }
    let (kind, span) = inner?;
    let quoted = kind == K::QuotedString;
    let raw = text(span, source);
    if !raw.contains('\\') {
        // What `literal` reads with no escape: a quoted body as it is (no
        // wildcard), an unquoted text with `*` its wildcard.
        if quoted {
            return Some((Cow::Borrowed(quote_body(raw)), false));
        }
        return Some((
            Cow::Borrowed(raw.trim_matches(js_white_space)),
            raw.contains('*'),
        ));
    }
    let (mut name, wildcard) = read_literal(kind, raw);
    if !quoted {
        // Trimmed in place: no second string.
        name.truncate(name.trim_end_matches(js_white_space).len());
        let lead = name.len() - name.trim_start_matches(js_white_space).len();
        name.drain(..lead);
    }
    Some((Cow::Owned(name), wildcard))
}

/// Whether JavaScript's `String.prototype.trim` strips `c` (its
/// `WhiteSpace` and `LineTerminator`): Unicode's `White_Space`, which Rust's
/// `trim` strips, but for U+0085 (NEXT LINE), and with U+FEFF (the byte
/// order mark). Kibana trims an unquoted literal with it (review of #3218).
fn js_white_space(c: char) -> bool {
    (c.is_whitespace() && c != '\u{85}') || c == '\u{feff}'
}

/// The field a `field` node names, unless it is a pattern (`file.hash.*`).
fn field_name<'a>(node: &SyntaxNode, source: &'a str) -> Option<Cow<'a, str>> {
    let (name, wildcard) = field_text(node, source)?;
    (!wildcard && !name.is_empty() && !name.contains('*')).then_some(name)
}

/// Literal values under a `field:` value, through `( ... )` lists.
fn literals(element: SyntaxElement, out: &mut Vec<SyntaxElement>) {
    match element.kind() {
        K::QuotedString | K::UnquotedLiteral => out.push(element),
        _ => {
            if let Some(node) = element.as_node() {
                for child in node.children_with_tokens() {
                    literals(child, out);
                }
            }
        }
    }
}

/// Whether `node` sits under a `not` (a `not` query or a `not` value list),
/// where an equality does not select what it names.
fn negated(node: &SyntaxNode) -> bool {
    node.ancestors()
        .skip(1)
        .any(|a| matches!(a.kind(), K::NotQuery | K::NotList))
}

/// Whether `literal` sits in a `not` value list below `node`
/// (`event.type: (not connection)`).
fn in_not_list(literal: &SyntaxElement, node: &SyntaxNode) -> bool {
    std::iter::successors(literal.parent(), SyntaxNode::parent)
        .take_while(|a| a != node)
        .any(|a| a.kind() == K::NotList)
}

/// The positive literals of a `field:` value, through `( ... )` lists, and
/// `None` when one is a wildcard (what it selects is open).
fn positive_literals(element: SyntaxElement, source: &str, out: &mut Vec<String>) -> Option<()> {
    match element.kind() {
        K::QuotedString | K::UnquotedLiteral => {
            let (text, wildcard) = literal(&element, source);
            if wildcard {
                return None;
            }
            out.push(text);
        }
        K::NotList => {}
        _ => {
            if let Some(node) = element.as_node() {
                for child in node.children_with_tokens() {
                    positive_literals(child, source, out)?;
                }
            }
        }
    }
    Some(())
}

/// The `event.category` values every match of the query has to be: those
/// that a `field:value` in its top-level `and` chain (through parentheses)
/// names. `None` when there are none, or when one is a pattern.
fn category_pins(root: &SyntaxNode, source: &str) -> Option<Vec<String>> {
    let mut pins = Vec::new();
    let mut stack: Vec<SyntaxNode> = root.children().collect();
    while let Some(node) = stack.pop() {
        match node.kind() {
            K::AndQuery | K::Group => stack.extend(node.children()),
            K::FieldValueExpression => {
                let field = node.children().find(|c| c.kind() == K::Field)?;
                if field_name(&field, source).as_deref() == Some("event.category")
                    && let Some(value) = field_value(&node)
                {
                    positive_literals(value, source, &mut pins)?;
                }
            }
            _ => {}
        }
    }
    (!pins.is_empty()).then_some(pins)
}

/// `ecs_type_mismatch`, `ecs_unknown_field`, `ecs_unknown_value` and
/// `ecs_unexpected_event_type` for a query whose indices hold
/// ECS documents. Fields inside a nested query (`a:{ b:c }`) are relative to
/// their parent and are not checked. A query that does not parse gets none.
pub fn ecs_diagnostics(source: &str) -> Vec<Diagnostic> {
    diagnostics(&parser::parse_memo(source), source)
}

/// [`ecs_diagnostics`] of a parse of `source`, Kibana's or Elasticsearch's.
pub(crate) fn diagnostics(parsed: &parser::Parsed, source: &str) -> Vec<Diagnostic> {
    let (root, parse) = parsed;
    if !parse.errors.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(source);
    let mut out = Vec::new();
    // The `event.category` values the query pins, read when an `event.type`
    // needs them.
    let pins = OnceCell::new();
    let mut checks = opentide_ecs::ValueChecks::default();
    for node in root.descendants() {
        let kind = node.kind();
        if !matches!(kind, K::FieldValueExpression | K::RangeExpression)
            || node.ancestors().any(|a| a.kind() == K::NestedQuery)
        {
            continue;
        }
        let Some(field) = node.children().find(|c| c.kind() == K::Field) else {
            continue;
        };
        let Some(name) = field_name(&field, source) else {
            continue;
        };
        if let Some(d) = opentide_ecs::unknown_field_diagnostic(&name, || {
            range(&lines, node_span(field.text_range()))
        }) {
            out.push(d);
            continue;
        }
        let Some((value_type, type_name)) = opentide_ecs::field_type(&name) else {
            continue;
        };
        let value = if kind == K::FieldValueExpression {
            field_value(&node)
        } else {
            node.children_with_tokens()
                .skip_while(|e| !matches!(e.kind(), K::Lt | K::Lte | K::Gt | K::Gte))
                .skip(1)
                .find(|e| e.kind() != K::Whitespace)
        };
        let Some(value) = value else {
            continue;
        };
        let mut values = Vec::new();
        literals(value, &mut values);
        for v in values {
            let (value_text, wildcard) = literal(&v, source);
            let at = || range(&lines, node_span(v.text_range()));
            if kind == K::FieldValueExpression && wildcard {
                // `field:*` asks whether the field exists.
                if value_text.trim() == "*" || value_type == ValueType::String {
                    continue;
                }
                out.push(opentide_ecs::type_mismatch(
                    &name,
                    type_name,
                    "a wildcard",
                    at(),
                ));
                continue;
            }
            // A range compares dates in any format Kibana sends; only
            // numbers and addresses are checked there.
            if kind == K::RangeExpression
                && !matches!(value_type, ValueType::Numeric | ValueType::Ip)
            {
                continue;
            }
            if let Some(problem) = opentide_ecs::value_problem(value_type, &value_text) {
                out.push(opentide_ecs::type_mismatch(
                    &name,
                    type_name,
                    &format!("the value `{}`, which {problem},", value_text.trim()),
                    at(),
                ));
            }
            // A `field:value` literal (a range's bound is no category): the
            // values ECS allows for the field, and `event.type` against the
            // categories the query pins. Kibana's `match` is case-sensitive
            // on keywords.
            if kind == K::FieldValueExpression {
                if checks.check(&name, &value_text, false, at) {
                    // A near miss of an allowed value is no value to hint.
                } else if name == "event.type"
                    && !negated(&node)
                    && !in_not_list(&v, &node)
                    && let Some(pinned) = pins.get_or_init(|| category_pins(root, source))
                    && let Some(d) = opentide_ecs::unexpected_event_type_diagnostic(
                        pinned,
                        &value_text,
                        false,
                        at,
                    )
                {
                    out.push(d);
                }
            }
        }
    }
    out.extend(checks.finish());
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::{Severity, codes};

    /// A field name with no escape is the source's text, borrowed: the range
    /// check reads one for every range node (the allocation budget, #2927).
    /// One with an escape is decoded, and trimmed only when unquoted.
    #[test]
    fn a_field_name_without_escapes_is_borrowed() {
        let read = |source: &str| {
            let parsed = parser::parse_memo(source);
            let (root, _) = &*parsed;
            let field = root.descendants().find(|n| n.kind() == K::Field).unwrap();
            field_text(&field, source).map(|(name, wildcard)| {
                (
                    matches!(name, Cow::Borrowed(_)),
                    name.into_owned(),
                    wildcard,
                )
            })
        };
        assert_eq!(
            read("process.name >= 10"),
            Some((true, "process.name".into(), false))
        );
        assert_eq!(read("event.* : x"), Some((true, "event.*".into(), true)));
        // The no-escape path trims as JavaScript does (`js_white_space`): a
        // U+FEFF goes, a U+0085 stays (Rust's `trim` has the two the other
        // way round).
        assert_eq!(read("a.b\u{FEFF} : x"), Some((true, "a.b".into(), false)));
        assert_eq!(
            read("a.b\u{85} : x"),
            Some((true, "a.b\u{85}".into(), false))
        );
        assert_eq!(read(r#"" a.b " : x"#), Some((true, " a.b ".into(), false)));
        assert_eq!(
            read(r#""a\u002Eb" : x"#),
            Some((false, "a.b".into(), false))
        );
        assert_eq!(read(r"a\u002Eb\t : x"), Some((false, "a.b".into(), false)));
        assert_eq!(read(r"a\*b : x"), Some((false, "a*b".into(), false)));
        // JavaScript's `trim`, not Rust's: U+0085 is kept, U+FEFF stripped.
        assert_eq!(
            read(r"a.b\u0085 : x"),
            Some((false, "a.b\u{85}".into(), false))
        );
        assert_eq!(read(r"a.b\uFEFF : x"), Some((false, "a.b".into(), false)));
    }

    /// The parser starts a `field` node after its leading white space, so
    /// the skip over a `Whitespace` child in `field_text` only runs on a tree
    /// built by hand: its span must start past the white space (and past the
    /// node's own offset), or the name read is the wrong slice (#3522).
    #[test]
    fn a_field_name_is_read_past_leading_whitespace_in_its_node() {
        let mut b = rowan::GreenNodeBuilder::new();
        b.start_node(K::SourceFile.raw());
        b.token(K::Word.raw(), "ab");
        b.start_node(K::Field.raw());
        b.token(K::Whitespace.raw(), "   ");
        b.token(K::QuotedString.raw(), "\"x.y\"");
        b.finish_node();
        b.finish_node();
        let root = SyntaxNode::new_root(b.finish());
        let source = "ab   \"x.y\"";
        let field = root.descendants().find(|n| n.kind() == K::Field).unwrap();
        assert_eq!(field.text_range().start(), 2.into());
        assert_eq!(
            field_text(&field, source),
            Some((Cow::Borrowed("x.y"), false))
        );
    }

    fn found(query: &str) -> Vec<(String, Severity)> {
        ecs_diagnostics(query)
            .into_iter()
            .map(|d| (d.code, d.severity))
            .collect()
    }

    fn mismatch(query: &str) -> bool {
        found(query)
            .iter()
            .any(|(c, s)| c == codes::ECS_TYPE_MISMATCH && *s == Severity::Error)
    }

    #[test]
    fn wildcards_and_values_the_type_cannot_take() {
        assert!(mismatch("source.ip: 10.*"));
        assert!(mismatch("process.pid: 12*"));
        assert!(mismatch("@timestamp: 2024*"));
        assert!(mismatch("source.ip: abc"));
        assert!(mismatch("source.port: \"http\""));
        assert!(mismatch("process.interactive: maybe"));
        assert!(mismatch("source.port >= abc"));
        assert!(mismatch(
            "host.name: x and destination.ip:(10.0.0.1 or 192.168.*)"
        ));
    }

    #[test]
    fn what_elasticsearch_accepts() {
        for query in [
            "source.ip: *",
            "source.ip:(* and not (127.0.0.1 or \"::1\"))",
            "destination.ip:(10.0.0.0/8 or 172.16.0.0/12 or \"FE80::/10\")",
            "source.ip >= 10.0.0.0",
            "process.pid: 4624",
            "process.pid: \"4624\"",
            "process.name: cmd*",
            "process.command_line.text: *powershell*",
            "@timestamp >= now-1d",
            "@timestamp: 2024-01-01",
            "process.interactive: true",
            "file.hash.*: *",
            "user:{ name: x* }",
            "winlog.event_id: 4*",
            "process.name: \\*",
        ] {
            assert!(found(query).is_empty(), "{query}: {:?}", found(query));
        }
    }

    /// `\uXXXX` takes four hex digits: `\u+041` was read as `A`, as `from_str_radix`
    /// takes a sign (#2592).
    #[test]
    fn a_unicode_escape_takes_four_hex_digits() {
        // Inside quotes Kibana keeps a backslash it reads no escape in
        // (#2927): `"a\:b"` is `a\:b`, where `a\:b` unquoted is `a:b`.
        for (body, value) in [
            (r"a\:b", r"a\:b"),
            (r"a\*b", r"a\*b"),
            (r"a\tb", "a\tb"),
            (r"\r\n", "\r\n"),
            (r#"a\"b"#, "a\"b"),
            (r"a\\b", r"a\b"),
            (r"a\\:b", r"a\:b"),
            (r"a\\\:b", r"a\\:b"),
            (r"\u0041\u00e9", "Aé"),
            (r"\u+041", r"\u+041"),
            (r"\u41", r"\u41"),
            (r"é\😀", r"é\😀"),
            (r"end\", r"end\"),
            ("", ""),
            // A UTF-16 surrogate pair is one character, as JavaScript joins
            // the two code units Kibana reads (review of #3194). A lone
            // surrogate, which a Rust string cannot hold, stays as written.
            (r"\uD83D\uDE00", "😀"),
            (r"a\ud83d\ude00b", "a😀b"),
            (r"\uD83D", r"\uD83D"),
            (r"\uD83Dx", r"\uD83Dx"),
            (r"\uDE00\uD83D", r"\uDE00\uD83D"),
            (r"\uD83D\uD83D\uDE00", "\\uD83D😀"),
            (r"\uD83D\u0041", r"\uD83DA"),
            (r"\uD83D\uDE0", r"\uD83D\uDE0"),
        ] {
            assert_eq!(unescape_quoted(body), value, "{body:?}");
        }
        // Unquoted, the same pair; a lone surrogate is kept as written, as in
        // quotes. Any other `\u` that decodes to no character reads as the
        // four characters after it.
        assert_eq!(unescape(r"\uD83D\uDE00").0, "😀");
        assert_eq!(unescape(r"a\ud83d\ude00b").0, "a😀b");
        assert_eq!(unescape(r"\uD83D").0, r"\uD83D");
        assert_eq!(unescape(r"\uD83D\u0041").0, r"\uD83DA");
        assert_eq!(unescape(r"\uDE00\uD83D").0, r"\uDE00\uD83D");
        assert_eq!(unescape(r"a\:b").0, "a:b");
        assert_eq!(unescape(r"\u0041\u00e9").0, "Aé");
        assert_eq!(unescape(r"\u+041").0, "+041");
        assert_eq!(unescape(r"x\u-041").0, "x-041");
        assert_eq!(unescape(r"\u41").0, "41");
        assert_eq!(unescape(r"\u 041").0, " 041");
        assert_eq!(unescape(r"\u00fF").0, "ÿ");
        assert_eq!(unescape(r"\uaBcD").0, "\u{abcd}");
        assert_eq!(unescape(r"\ué1").0, "é1");
        assert!(!mismatch(r"source.ip: 10.0.0.\u0031"));
        assert!(mismatch(r"source.ip: 10.0.0.\u0031x"));
    }

    #[test]
    fn near_misses_warn() {
        let d = ecs_diagnostics("process.nmae: cmd.exe");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_FIELD);
        assert_eq!(d[0].severity, Severity::Warning);
        assert_eq!(d[0].suggestion.as_deref(), Some("process.name"));
        assert!(ecs_diagnostics("process.my_field: x and labels.team: y").is_empty());
    }

    /// Every text of up to five tokens from an alphabet of backslashes,
    /// `u`, hex runs (a lone high surrogate, a low one, a plain unit), `*`,
    /// letters and characters of two and four bytes reads as the character
    /// decoders did, quoted and unquoted, with the same wildcard flag.
    #[test]
    fn the_proved_decoders_read_every_text_as_the_old_ones() {
        let tokens = [
            "\\", "u", "D83D", "DE00", "0041", "*", "t", "n", "\"", "x", "+", "é", "😀",
        ];
        let mut texts = vec![String::new()];
        let mut level = texts.clone();
        for _ in 0..5 {
            level = level
                .iter()
                .flat_map(|t| tokens.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(level.iter().cloned());
        }
        assert_eq!(texts.len(), (0..=5).map(|n| 13_usize.pow(n)).sum::<usize>());
        for text in &texts {
            assert_eq!(
                unescape_quoted(text),
                old::old_unescape_quoted(text),
                "{text:?}"
            );
            assert_eq!(unescape(text), old::old_unescape(text), "{text:?}");
        }
    }

    /// The first test's tokens cannot build a surrogate pair (it takes six of
    /// them: `\`, `u`, `D83D`, `\`, `u`, `DE00`). Whole escapes can: every
    /// text of up to six tokens of units, pairs' halves, a short escape,
    /// `\`, `u`, `*` and `é` reads as the old decoders did.
    #[test]
    fn the_proved_decoders_read_surrogate_pairs_as_the_old_ones() {
        let tokens = [
            "\\uD83D", "\\uDE00", "\\u0041", "\\uD83", "\\", "u", "*", "é",
        ];
        let mut level = vec![String::new()];
        let mut seen = 0_usize;
        for _ in 0..=6 {
            for text in &level {
                assert_eq!(
                    unescape_quoted(text),
                    old::old_unescape_quoted(text),
                    "{text:?}"
                );
                assert_eq!(unescape(text), old::old_unescape(text), "{text:?}");
                seen += 1;
            }
            level = level
                .iter()
                .flat_map(|t| tokens.iter().map(move |c| format!("{t}{c}")))
                .collect();
        }
        assert_eq!(seen, (0..=6).map(|n| 8_usize.pow(n)).sum::<usize>());
    }

    /// What Kibana's quoted table writes reads back through
    /// `unescape_quoted` (`lemma_quoted_value_agrees` with the kernel's
    /// round trip), and a quoted token's body is what lies between its
    /// quotes.
    #[test]
    fn a_text_written_with_the_table_reads_back() {
        let table = kuery_escapes();
        for text in ["", "C:\\Windows\t", "a\"b\r\nc", "é😀 \\", "*"] {
            let written = opentide_core::escape::write(&table, text);
            assert_eq!(unescape_quoted(&written), text, "{written:?}");
            let token = format!("\"{written}\"");
            assert_eq!(quote_body(&token), written);
        }
        for (token, body) in [
            ("", ""),
            ("\"", ""),
            ("\"\"", ""),
            ("\"é\"", "é"),
            ("é\"", ""),
        ] {
            assert_eq!(quote_body(token), body, "{token:?}");
        }
    }

    fn values_of(query: &str) -> Vec<opentide_core::Diagnostic> {
        ecs_diagnostics(query)
            .into_iter()
            .filter(|d| {
                d.code == codes::ECS_UNKNOWN_VALUE || d.code == codes::ECS_UNEXPECTED_EVENT_TYPE
            })
            .collect()
    }

    #[test]
    fn a_near_miss_of_an_allowed_value_warns() {
        let d = values_of("event.category: proces");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_VALUE);
        assert_eq!(d[0].severity, Severity::Warning);
        assert_eq!(d[0].suggestion.as_deref(), Some("process"));
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (16, 22)
        );
        for query in [
            "event.category: \"proces\"",
            "event.category: Process",
            "event.outcome:(success or faliure)",
            "event.outcome:(success and sucess)",
            "not event.outcome: sucess",
            "host.name: a and event.kind: alerts",
            "event.category:process and (event.type: strat or event.type: end)",
        ] {
            let d = values_of(query);
            assert_eq!(d.len(), 1, "{query}: {d:?}");
            assert_eq!(d[0].code, codes::ECS_UNKNOWN_VALUE, "{query}");
        }
    }

    #[test]
    fn allowed_literals_and_other_forms_are_not_values() {
        for query in [
            "event.category: process and event.outcome: (success or failure)",
            // Custom values, wildcards, ranges, fields without allowed values.
            "event.category: dns",
            "event.category: proc*",
            "event.category: *",
            "event.category > proces",
            "process.name: proces",
            "event.nope: proces",
            // A nested query's fields are relative to its parent.
            "event:{ category: proces }",
        ] {
            assert!(
                values_of(query).is_empty(),
                "{query}: {:?}",
                values_of(query)
            );
        }
    }

    #[test]
    fn a_declared_field_is_not_checked_for_values() {
        let _scope = opentide_core::datasets::scope_thread(Some(
            opentide_core::datasets::DeclaredDatasets::from_visibility(
                r#"
[[logsources]]
name = "logs-custom.*"
description = "Custom."
system = "elastic"

[logsources.columns]
"event.category" = { type = "keyword" }
"event.type" = { type = "keyword" }
"#,
            )
            .unwrap(),
        ));
        let query = "event.category: proces and event.type: strat";
        opentide_ecs::with_declared_fields(&["logs-custom.*"], || {
            assert!(values_of(query).is_empty());
            assert!(values_of("event.category: process and event.type: connection").is_empty());
        });
        assert_eq!(values_of(query).len(), 2);
    }

    #[test]
    fn an_event_type_the_pinned_category_does_not_expect_is_a_hint() {
        let d = values_of("event.category: process and event.type: connection");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNEXPECTED_EVENT_TYPE);
        assert_eq!(d[0].severity, Severity::Hint);
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (40, 50)
        );
        for query in [
            "event.type: connection and event.category: process",
            "event.category: \"process\" and event.type: \"connection\"",
            "event.category: (process or file) and event.type: connection",
            "event.category: process and event.type: (start or connection)",
            "(event.category: process) and (event.type: start or event.type: connection)",
            "event.category: process and host.name: a and (event.type: connection and not host.id: b)",
            "event.category: process and event.category: file and event.type: connection",
            // `not file` leaves `process`, a negated type is no pin of its own.
            "event.category: (process and not file) and event.type: connection and not event.type: info",
        ] {
            let d = values_of(query);
            assert_eq!(d.len(), 1, "{query}: {d:?}");
            assert_eq!(d[0].code, codes::ECS_UNEXPECTED_EVENT_TYPE, "{query}");
        }
    }

    #[test]
    fn an_event_type_is_not_hinted_without_a_certain_pin() {
        for query in [
            "event.category: process and event.type: start",
            "event.category: (process or network) and event.type: connection",
            "event.category: network and event.type: connection",
            // No pin: no category, an `or`, a `not`, a pattern, a custom one.
            "event.type: connection",
            "event.category: process or event.type: connection",
            "not event.category: process and event.type: connection",
            "event.category: (not process) and event.type: connection",
            "event.category: proc* and event.type: connection",
            "event.category: (process or proc*) and event.type: connection",
            "event.category: dns and event.type: connection",
            "event.category: process and not event.type: connection",
            "event.category: process and event.type: (not connection)",
            "event.category: process and event.type: conn*",
            "event.category: process and event.type > connection",
            // Not an ECS event type.
            "event.category: process and event.type: process_started",
        ] {
            let found = values_of(query);
            assert!(
                found
                    .iter()
                    .all(|d| d.code != codes::ECS_UNEXPECTED_EVENT_TYPE),
                "{query}: {found:?}"
            );
        }
    }

    #[test]
    fn both_spellings_of_a_value_are_a_known_difference() {
        for query in [
            "event.outcome:(success or Success)",
            "event.outcome: Success and event.outcome: success",
        ] {
            assert!(values_of(query).is_empty(), "{query}");
        }
        assert_eq!(values_of("event.outcome: Success").len(), 1);
    }
}

/// The character decoders the proved ones replaced (#2927), kept to hold the
/// new ones to them.
#[cfg(test)]
mod old {

    /// The `\uXXXX` reader the proved decoders replaced: four ASCII hex digits.
    fn old_hex_quad(hex: &str) -> Option<u32> {
        (hex.len() == 4 && hex.bytes().all(|b| b.is_ascii_hexdigit()))
            .then(|| u32::from_str_radix(hex, 16).ok())
            .flatten()
    }

    pub(super) fn old_unescape_quoted(inner: &str) -> String {
        let mut out = String::with_capacity(inner.len());
        let mut rest = inner;
        while let Some(c) = rest.chars().next() {
            rest = rest.get(c.len_utf8()..).unwrap_or_default();
            if c != '\\' {
                out.push(c);
                continue;
            }
            let decoded = match rest.chars().next() {
                Some('t') => Some(('\t', 1)),
                Some('r') => Some(('\r', 1)),
                Some('n') => Some(('\n', 1)),
                Some('\\') => Some(('\\', 1)),
                Some('"') => Some(('"', 1)),
                Some('u') => rest.get(1..5).and_then(old_hex_quad).and_then(|unit| {
                    char::from_u32(unit).map(|ch| (ch, 5)).or_else(|| {
                        // A high surrogate, then `\u` and a low one: one
                        // character (review of #3194).
                        let low = rest
                            .get(5..7)
                            .filter(|escape| *escape == "\\u")
                            .and_then(|_| rest.get(7..11))
                            .and_then(old_hex_quad)?;
                        old_surrogate_pair(unit, low).map(|ch| (ch, 11))
                    })
                }),
                _ => None,
            };
            match decoded {
                Some((ch, used)) => {
                    out.push(ch);
                    rest = rest.get(used..).unwrap_or_default();
                }
                None => out.push('\\'),
            }
        }
        out
    }

    /// Kibana's escapes: `\t`, `\r`, `\n`, `\uXXXX`, and a backslash before any
    /// other character keeps that character (`\*`, `\:`, `\and`). A surrogate
    /// pair of `\uXXXX` is one character, as in quotes, and a lone surrogate,
    /// which a Rust string cannot hold, is kept as written (`\uD83D`), as in
    /// quotes. Any other `\u` that decodes to no character (`\u+041`, `\u41`)
    /// reads as the four characters after it.
    pub(super) fn old_unescape(raw: &str) -> (String, bool) {
        let mut out = String::with_capacity(raw.len());
        let mut wildcard = false;
        let mut chars = raw.chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '\\' => match chars.next() {
                    Some('t') => out.push('\t'),
                    Some('r') => out.push('\r'),
                    Some('n') => out.push('\n'),
                    Some('u') => {
                        let hex: String = chars.by_ref().take(4).collect();
                        // Four hex digits, and nothing else (`hex_quad`, #2640):
                        // `from_str_radix` alone takes a sign, and read `\u+041`
                        // as `A` (#2592). A high surrogate joins the low one of
                        // a `\u` right after it (review of #3194).
                        let decoded = old_hex_quad(&hex).and_then(|unit| {
                            char::from_u32(unit).or_else(|| {
                                let mut ahead = chars.clone();
                                if ahead.next() != Some('\\') || ahead.next() != Some('u') {
                                    return None;
                                }
                                let low: String = ahead.by_ref().take(4).collect();
                                let ch = old_surrogate_pair(unit, old_hex_quad(&low)?)?;
                                chars = ahead;
                                Some(ch)
                            })
                        });
                        match decoded {
                            Some(ch) => out.push(ch),
                            // Four hex digits and no character: a lone
                            // surrogate, kept as written, as in quotes.
                            None if old_hex_quad(&hex).is_some() => {
                                out.push_str("\\u");
                                out.push_str(&hex);
                            }
                            None => out.push_str(&hex),
                        }
                    }
                    Some(other) => out.push(other),
                    None => {}
                },
                '*' => {
                    wildcard = true;
                    out.push('*');
                }
                _ => out.push(c),
            }
        }
        (out, wildcard)
    }

    /// The character the UTF-16 surrogate pair `high`, `low` stands for, as
    /// JavaScript joins two code units: `high` in `D800..=DBFF` and `low` in
    /// `DC00..=DFFF`; `None` for any other two.
    fn old_surrogate_pair(high: u32, low: u32) -> Option<char> {
        if !(0xD800..=0xDBFF).contains(&high) || !(0xDC00..=0xDFFF).contains(&low) {
            return None;
        }
        char::from_u32(0x1_0000 + ((high - 0xD800) << 10) + (low - 0xDC00))
    }
}
