//! Small text helpers every crate shares (#1957): one copy each, never a
//! second one at a call site.
//!
//! - [`hex`]: bytes as lowercase hex digits;
//! - `sha256_hex` (the opt-in `digest` feature): the SHA-256 of bytes as 64
//!   lowercase hex digits (RustCrypto's `sha2`);
//! - line endings: [`universal_newlines`] reads `\r\n` and a lone `\r` as
//!   `\n`; [`newline_of`] is the line ending a file writes (CRLF when it has
//!   one) and [`with_newlines_of`] writes a text in it;
//! - [`lines`]: a text's lines, ended by `\n`, `\r\n` or a lone `\r` (LSP 3.17's end-of-line
//!   sequences, #2849), one iterator for every caller;
//! - [`fill`]: `{name}` placeholders of a template filled in, in one pass;
//! - [`unique`]: each item once, in the order it first came (names, ids),
//!   in linear time;
//! - [`cut`]: `text[start..end]` for a range a scanner computed, with its
//!   char-boundary precondition stated (#2935), the one copy of what the
//!   engine crates each defined;
//! - `shell_word` and `shell_line` (the opt-in `shell` feature): words
//!   quoted for a POSIX shell, as a command line the user may paste.
//!
//! A caller that reads only `\r\n` as `\n` (a lone `\r` kept), that reads
//! every YAML line break as `\n`, or that keeps CRLF only when every line
//! ends in it says so where it does, with a one-line pointer here: those
//! are different rules, not copies of these.
//!
//! Proved with Verus (#2606, `.agents/skills/verus/SKILL.md`): [`hex`] writes
//! `hex_spec`; [`universal_newlines`] writes `universal` and leaves no
//! `\r`; [`with_newlines_of`] writes `crlf` (every `\n` after a `\r`) when
//! the original has a CRLF (`has_crlf`, what [`newline_of`] reads) and the
//! text as it is otherwise; [`fill`] is `fill_spec`, one pass from the left
//! in which a value is never read again; [`cut`] is exactly the bytes
//! `text[start..end]` when both ends are char boundaries; [`next_line`] reads
//! the line from a byte on, and the lines it gives tile the text (`cargo xtask
//! verify`). A normal build erases the specs and proofs.

use std::borrow::Cow;
use std::hash::Hash;

use indexmap::IndexSet;
#[cfg(verus_keep_ghost)]
use opentide_spec::{lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within};
#[cfg(feature = "digest")]
use sha2::{Digest as _, Sha256};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::{
    string::StringSliceAdditionalSpecFns,
    utf8::{
        encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
        is_char_boundary_start_end_of_seq, valid_utf8,
    },
};

/// The lowercase hex digit of the nibble `n`.
#[verus_spec(c => requires n < 16, ensures c == hex_digit(n))]
pub(crate) fn hex_digit_exec(n: u8) -> char {
    if n < 10 {
        (48 + n) as char
    } else {
        (87 + n) as char
    }
}

/// `bytes` as lowercase hex digits, two per byte.
#[must_use]
#[verus_spec(out => ensures out@ == hex_spec(bytes@), out@.len() == 2 * bytes@.len())]
pub fn hex(bytes: &[u8]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
            out@ == hex_spec(bytes@.take(i as int)),
            out@.len() == 2 * i,
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let byte = bytes[i];
        out.push(hex_digit_exec(byte / 16));
        out.push(hex_digit_exec(byte % 16));
        proof! {
            assert(bytes@.take(i + 1).drop_last() =~= bytes@.take(i as int));
        }
        i += 1;
        proof! { assert(out@ =~= hex_spec(bytes@.take(i as int))); }
    }
    proof! { assert(bytes@.take(i as int) =~= bytes@); }
    out
}

/// Whether `text` has a `\r`.
#[verus_spec(r => ensures r == text@.contains('\r'))]
fn contains_cr(text: &str) -> bool {
    proof_decl! { let ghost t = text@; }
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            forall|j: int| 0 <= j < i ==> t[j] != '\r',
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            proof! {
                assert(!t.contains('\r')) by {
                    if t.contains('\r') {
                        let j = choose|j: int| 0 <= j < t.len() && t[j] == '\r';
                        assert(j < i);
                    }
                }
            }
            return false;
        };
        if c == '\r' {
            proof! { assert(t[i] == '\r'); }
            proof! { assert(t.contains('\r')); }
            return true;
        }
        proof! {
            i = i + 1;
        };
    }
}

/// `text` with `\r\n` and a lone `\r` read as `\n` (`universal`): `None`
/// when `text` has no `\r`, which reads as itself.
#[verus_spec(r =>
    ensures
        match r {
            Some(s) => s@ == universal(text@) && !s@.contains('\r'),
            None => universal(text@) == text@ && !text@.contains('\r'),
        },
)]
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
fn universal_newlines_owned(text: &str) -> Option<String> {
    proof_decl! { let ghost t = text@; }
    if !contains_cr(text) {
        proof! {
            lemma_universal_without_cr(t);
        }
        return None;
    }
    let mut out = String::new();
    let mut chars = text.chars();
    let mut after_cr = false;
    proof_decl! { let ghost mut i: int = 0; }
    proof! {
        assert(t.skip(0) =~= t);
        assert(out@ + universal(t.skip(0)) =~= universal(t));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            out@ + (if after_cr {
                universal_after_cr(t.skip(i))
            } else {
                universal(t.skip(i))
            }) == universal(t),
            !out@.contains('\r'),
        ensures
            out@ == universal(t),
            !out@.contains('\r'),
        decreases t.len() - i,
    ))]
    loop {
        proof_decl! { let ghost r = t.skip(i); }
        proof_decl! { let ghost before = out@; }
        let Some(c) = chars.next() else {
            proof! { assert(r.len() == 0); }
            proof! { assert(universal(r) =~= seq![]); }
            proof! { assert(universal_after_cr(r) =~= seq![]); }
            proof! { assert(out@ + seq![] =~= out@); }
            break;
        };
        proof! {
            assert(c == r[0]);
            assert(r.skip(1) =~= t.skip(i + 1));
            if r.len() >= 2 {
                assert(r.skip(2) =~= t.skip(i + 1).skip(1));
            }
        }
        if c == '\r' {
            out.push('\n');
            after_cr = true;
            proof! {
                assert(out@ + universal_after_cr(t.skip(i + 1)) =~= before + universal(r));
            };
        } else if c == '\n' && after_cr {
            after_cr = false;
        } else {
            out.push(c);
            after_cr = false;
            proof! {
                assert(out@ + universal(t.skip(i + 1)) =~= before + universal(r));
            };
        }
        proof! {
            assert(!out@.contains('\r')) by {
                if out@.contains('\r') {
                    let j = choose|j: int| 0 <= j < out@.len() && out@[j] == '\r';
                    assert(j < before.len() ==> before[j] == '\r');
                }
            }
            i = i + 1;
        };
    }
    Some(out)
}

/// Whether `text` has a CRLF (`has_crlf`).
#[verus_spec(r => ensures r == has_crlf(text@))]
fn contains_crlf(text: &str) -> bool {
    proof_decl! { let ghost t = text@; }
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    let mut after_cr = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            after_cr == (i > 0 && t[i - 1] == '\r'),
            forall|j: int| 0 < j < i ==> !(#[trigger] t[j] == '\n' && t[j - 1] == '\r'),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            proof! {
                assert(!has_crlf(t)) by {
                    if has_crlf(t) {
                        let j = choose|j: int| 0 < j < t.len() && #[trigger] t[j] == '\n' && t[j - 1] == '\r';
                        assert(j < i);
                    }
                }
            }
            return false;
        };
        proof! {
            assert(c == t[i]);
        }
        if after_cr && c == '\n' {
            proof! { assert(t[i] == '\n' && t[i - 1] == '\r'); }
            proof! { assert(has_crlf(t)); }
            return true;
        }
        after_cr = c == '\r';
        proof! {
            i = i + 1;
        };
    }
}

/// `text` in CRLF (`crlf`).
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(out =>
    ensures
        out@ == crlf(text@),
        forall|j: int|
            0 <= j < out@.len() && #[trigger] out@[j] == '\n' ==> j > 0 && out@[j - 1] == '\r',
)]
fn with_crlf(text: &str) -> String {
    proof_decl! { let ghost t = text@; }
    let mut out = String::new();
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    let mut after_cr = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            after_cr == (i > 0 && t[i - 1] == '\r'),
            out@ == crlf(t.take(i)),
            i > 0 ==> out@.len() > 0 && out@.last() == t[i - 1],
            forall|j: int|
                0 <= j < out@.len() && #[trigger] out@[j] == '\n' ==> j > 0 && out@[j - 1] == '\r',
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        proof_decl! { let ghost before = out@; }
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t[i]);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            assert(t.take(i + 1).last() == c);
            if i > 0 {
                assert(t.take(i + 1)[i - 1] == t[i - 1]);
            }
        }
        if c == '\n' && !after_cr {
            out.push('\r');
            out.push('\n');
            proof! { assert(out@ =~= before + seq!['\r', '\n']); }
        } else {
            out.push(c);
        }
        after_cr = c == '\r';
        proof! {
            i = i + 1;
        };
    }
    proof! { assert(t.take(i) =~= t); }
    out
}

/// The line ending a file uses: `"\r\n"` when it has one CRLF, else
/// `"\n"`.
#[must_use]
#[verus_spec(r => ensures r@ == newline_spec(text@))]
pub fn newline_of(text: &str) -> &'static str {
    proof! {
        reveal_strlit("\r\n");
        reveal_strlit("\n");
    }
    if contains_crlf(text) { "\r\n" } else { "\n" }
}

/// `written`, text an editor produced from `original`, in `original`'s line
/// ending (`newline_of`): every line break of `written` (`\r\n`, a lone
/// `\r`, `\n`) is written as it. Read with universal newlines first, so text
/// without a `\r` is not copied in an LF file. Proved: `breaks_as`, every
/// other character kept.
#[must_use]
#[verus_spec(out => ensures out@ == breaks_as(written@, newline_spec(original@)))]
pub fn with_newlines_of(written: String, original: &str) -> String {
    proof_decl! { let ghost t = written@; }
    let text = match universal_newlines_owned(written.as_str()) {
        Some(text) => text,
        None => written,
    };
    proof! {
        lemma_breaks_as_universal(t, newline_spec(original@));
        lemma_crlf_without_cr(text@);
        lemma_lf_as_lf(text@);
    }
    if contains_crlf(original) {
        with_crlf(text.as_str())
    } else {
        text
    }
}

/// Whether `a` and `b` are the same text.
#[verus_spec(r => ensures r == (left@ == right@))]
fn str_eq(left: &str, right: &str) -> bool {
    let mut lefts = left.chars();
    let mut rights = right.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= left@.len(),
            i <= right@.len(),
            lefts.remaining() == left@.skip(i),
            rights.remaining() == right@.skip(i),
            left@.take(i) == right@.take(i),
        decreases left@.len() - i,
    ))]
    loop {
        match (lefts.next(), rights.next()) {
            (None, None) => {
                proof! { assert(left@ =~= left@.take(i)); }
                proof! { assert(right@ =~= right@.take(i)); }
                return true;
            }
            (Some(lc), Some(rc)) => {
                if lc != rc {
                    proof! { assert(left@[i] != right@[i]); }
                    return false;
                }
                proof! {
                    assert(left@.take(i + 1) =~= left@.take(i).push(lc));
                    assert(right@.take(i + 1) =~= right@.take(i).push(rc));
                    i = i + 1;
                };
            }
            _ => {
                proof! { assert(left@.len() != right@.len()); }
                return false;
            }
        }
    }
}

/// The value `values` gives `name`: `lookup`.
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => lookup(values@, name@) == Some(v@),
            None => lookup(values@, name@) is None,
        },
)]
fn find_value<'v>(values: &[(&str, &'v str)], name: &str) -> Option<&'v str> {
    let mut k = 0;
    proof! { assert(values@.skip(0) =~= values@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= values@.len(),
            lookup(values@, name@) == lookup(values@.skip(k as int), name@),
        decreases values@.len() - k,
    ))]
    while k < values.len() {
        let (key, value) = values[k];
        proof! { assert(values@.skip(k as int)[0] == values@[k as int]); }
        if str_eq(key, name) {
            return Some(value);
        }
        proof! { assert(values@.skip(k as int).skip(1) =~= values@.skip(k + 1)); }
        k += 1;
    }
    None
}

/// `template` with each `{name}` placeholder that `values` names replaced by
/// its value, in one pass: a value is never read as a placeholder, and a
/// placeholder `values` does not name is kept as it is.
#[must_use]
// Its own solver: the escape table's slice of pairs (`escape::Escapes`) in the
// same crate took this loop past its resource limit in a shared one.
#[verus_verify(spinoff_prover)]
#[verus_spec(out => ensures out@ == fill_spec(template@, values@))]
#[expect(
    clippy::needless_else,
    reason = "a proof stood in the `else`, erased from the normal build"
)]
pub fn fill(template: &str, values: &[(&str, &str)]) -> String {
    proof_decl! { let ghost t = template@; }
    proof_decl! { let ghost vs = values@; }
    let mut out = String::new();
    // The name read since an unclosed `{`, while there is one.
    let mut name = String::new();
    let mut open = false;
    let mut chars = template.chars();
    proof_decl! { let ghost mut i: int = 0; }
    proof_decl! { let ghost mut p: int = 0; }
    proof! {
        assert(t.skip(0) =~= t);
        assert(out@ + fill_spec(t, vs) =~= fill_spec(t, vs));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            t == template@,
            vs == values@,
            chars.remaining() == t.skip(i),
            fill_state(t, vs, out@, i, open, p, name@),
        ensures
            out@ == fill_spec(t, vs),
        decreases t.len() - i,
    ))]
    loop {
        proof_decl! { let ghost before = out@; }
        proof_decl! { let ghost name0 = name@; }
        let Some(c) = chars.next() else {
            if open {
                proof! {
                    assert(t.skip(p + 1) =~= name@);
                    lemma_fill_unclosed(t, vs, p);
                    assert(t.skip(p) =~= seq!['{'] + name@);
                }
                out.push('{');
                out.push_str(name.as_str());
                proof! { assert(out@ =~= before + seq!['{'] + name@); }
            } else {
                proof! { assert(t.skip(i) =~= Seq::<char>::empty()); }
                proof! { assert(out@ + seq![] =~= out@); }
            }
            break;
        };
        proof! {
            assert(c == t[i]);
        }
        if open {
            if c == '}' {
                proof! {
                    lemma_fill_close(t, vs, p, i);
                }
                match find_value(values, name.as_str()) {
                    Some(value) => out.push_str(value),
                    None => {
                        out.push('{');
                        out.push_str(name.as_str());
                        out.push('}');
                    }
                }
                proof! {
                    assert(out@ =~= before + replacement(name0, vs));
                    assert(out@ + fill_spec(t.skip(i + 1), vs) =~= before + fill_spec(
                        t.skip(p),
                        vs,
                    ));
                }
                name = String::new();
                open = false;
            } else {
                name.push(c);
                proof! {
                    assert(t.subrange(p + 1, i + 1) =~= name0.push(c));
                    assert(!name@.contains('}')) by {
                        if name@.contains('}') {
                            let j = choose|j: int| 0 <= j < name@.len() && name@[j] == '}';
                            assert(j < name0.len() ==> name0[j] == '}');
                        }
                    }
                };
            }
        } else if c == '{' {
            open = true;
            proof! {
                p = i;
                assert(t.subrange(i + 1, i + 1) =~= name@);
            };
        } else {
            out.push(c);
            proof! {
                lemma_fill_plain(t, vs, i);
                assert(out@ =~= before + seq![c]);
                assert(out@ + fill_spec(t.skip(i + 1), vs) =~= before + fill_spec(t.skip(i), vs));
            };
        }
        proof! {
            i = i + 1;
        };
    }
    out
}

/// `text[start..end]` for a range a scanner computed (#2935).
///
/// Every scanner and lexer cuts the text at bounds it found itself: a
/// token's, a match's, a character's or an ASCII byte's. Those bounds are
/// char boundaries, which `str::get` re-checks and a verified caller can
/// prove. The precondition is the whole contract: both ends are char
/// boundaries of `text` and `start <= end`.
///
/// A caller that does not discharge it (an unverified one, or a range that
/// is not what it computed) fails a debug assertion; a release build reads
/// the empty text rather than panic or cut a character in two.
///
/// Proved (`cargo xtask verify`): under the precondition the result is
/// exactly the bytes `text[start..end]`, and the fallback is unreachable.
#[inline]
#[must_use]
#[verus_spec(r =>
    requires
        start <= end,
        is_char_boundary(text.spec_bytes(), start as int),
        is_char_boundary(text.spec_bytes(), end as int),
    ensures
        r.spec_bytes() =~= text.spec_bytes().subrange(start as int, end as int),
)]
pub fn cut(text: &str, start: usize, end: usize) -> &str {
    if start <= end && text.is_char_boundary(start) && text.is_char_boundary(end) {
        // `split_at` is what vstd specifies; the index syntax has no `ensures` for `str`.
        let (head, _) = text.split_at(end);
        proof! {
            let bytes = text.spec_bytes();
            let kept = head.spec_bytes();
            // `head` is `bytes[..end]`: `start` is a boundary of it, as of `bytes`.
            encode_utf8_valid_utf8(text@);
            encode_utf8_valid_utf8(head@);
            if start == end {
                is_char_boundary_start_end_of_seq(kept);
            } else if start != 0 {
                is_char_boundary_iff_not_is_continuation_byte(bytes, start as int);
                is_char_boundary_iff_not_is_continuation_byte(kept, start as int);
                assert(kept[start as int] == bytes[start as int]);
            }
        }
        let (_, piece) = head.split_at(start);
        piece
    } else {
        // Unreachable under the precondition; a caller that breaks it is a bug to find.
        debug_assert!(false, "{start}..{end} in {} bytes", text.len());
        ""
    }
}

/// The first line of `bytes` from byte `from`: its content is `from..end`,
/// its line break `end..next`, and the next line starts at `next`. The
/// content holds no `\r` or `\n`; the break is the one that starts at `end`
/// (`line_break_len`), none only at the end of the text; and unless `from` is
/// the end, `next` is past `from`, so reading line after line tiles the text:
/// each line's content and break, in order, are the text.
#[verus_spec(r =>
    requires
        from <= bytes.len(),
    ensures
        from <= r.0 <= r.1 <= bytes.len(),
        forall|k: int| from <= k < r.0 ==> #[trigger] bytes@[k] != 10u8 && bytes@[k] != 13u8,
        r.1 - r.0 == line_break_len(bytes@, r.0 as int),
        r.0 == bytes.len() <==> r.1 == r.0,
        from < bytes.len() ==> r.1 > from,
)]
pub fn next_line_in(bytes: &[u8], from: usize) -> (usize, usize) {
    let n = bytes.len();
    let mut end = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= end <= n,
            n == bytes.len(),
            forall|k: int| from <= k < end ==> #[trigger] bytes@[k] != 10u8 && bytes@[k] != 13u8,
        decreases n - end,
    ))]
    while end < n && bytes[end] != 10 && bytes[end] != 13 {
        end += 1;
    }
    if end == n {
        (end, end)
    } else if bytes[end] == 13 && end + 1 < n && bytes[end + 1] == 10 {
        (end, end + 2)
    } else {
        (end, end + 1)
    }
}

/// The lines of `text` as `(start, content end)` byte ranges, ended by `\n`,
/// `\r\n` or a lone `\r`; a text that ends in a break has an empty last line.
/// Proved (`bounds_wf`): they are what [`next_line_in`] reads, from 0 on, on
/// char boundaries.
#[must_use]
#[expect(clippy::too_many_lines, reason = "the loop carries its proof")]
#[verus_spec(r => ensures bounds_wf(text.spec_bytes(), r@))]
pub fn line_bounds(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    #[allow(
        unused_variables,
        reason = "named in the loop's invariants, which clippy does not see"
    )]
    let n = bytes.len();
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    proof_decl! { let ghost b = text.spec_bytes(); }
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut from = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == b,
            n == b.len(),
            valid_utf8(b),
            from <= n,
            is_char_boundary(b, from as int),
        invariant_except_break
            out@.len() == 0 ==> from == 0,
            out@.len() > 0 ==> from == out@.last().1 + line_break_len(b, out@.last().1 as int),
            out@.len() > 0 ==> line_break_len(b, out@.last().1 as int) > 0,
            forall|j: int| 0 <= j < out@.len() ==> #[trigger] out@[j].0 <= out@[j].1 < b.len(),
            forall|j: int, k: int|
                0 <= j < out@.len() && (#[trigger] out@[j]).0 <= k < out@[j].1 ==> !is_break_byte(#[trigger] b[k]),
            forall|j: int|
                0 <= j < out@.len() ==> is_char_boundary(b, #[trigger] out@[j].0 as int)
                    && is_char_boundary(b, out@[j].1 as int),
            forall|j: int|
                0 <= j && j + 1 < out@.len() ==> #[trigger] out@[j + 1].0 == out@[j].1
                    + line_break_len(b, out@[j].1 as int) && line_break_len(b, out@[j].1 as int) > 0,
            out@.len() > 0 ==> out@[0].0 == 0,
        ensures
            bounds_wf(b, out@),
        decreases n - from,
    ))]
    loop {
        let (end, next) = next_line_in(bytes, from);
        proof! {
            if end == n {
                is_char_boundary_start_end_of_seq(b);
            } else {
                assert(is_break_byte(b[end as int]));
                assert(b[end as int] < 0x80u8);
                lemma_ascii_char(b, end as int);
                if next == end + 2 {
                    assert(b[end as int + 1] == 10u8);
                    lemma_ascii_char(b, end as int + 1);
                }
            }
        }
        proof_decl! { let ghost before = out@; }
        out.push((from, end));
        proof! {
            assert forall|j: int, k: int|
                0 <= j < out@.len() && (#[trigger] out@[j]).0 <= k < out@[j].1 implies !is_break_byte(
                #[trigger] b[k],
            ) by {
                if j < before.len() {
                    assert(out@[j] == before[j]);
                }
            }
            assert forall|j: int| 0 <= j < out@.len() implies #[trigger] out@[j].0 <= out@[j].1 <= b.len() by {
                if j < before.len() {
                    assert(out@[j] == before[j]);
                }
            }
        }
        if next == end {
            proof! {
                assert(end == n);
                assert(out@[0].0 == 0) by {
                    if before.len() > 0 {
                        assert(out@[0] == before[0]);
                    }
                }
                assert forall|j: int| 0 <= j < out@.len() implies is_char_boundary(b, #[trigger] out@[j].0 as int)
                    && is_char_boundary(b, out@[j].1 as int) by {
                    if j < before.len() {
                        assert(out@[j] == before[j]);
                    }
                }
                assert forall|j: int| 0 <= j < out@.len() implies (#[trigger] out@[j].1 == b.len()
                    <==> j + 1 == out@.len()) by {
                    if j < before.len() {
                        assert(out@[j] == before[j]);
                    }
                }
                assert forall|j: int| 0 <= j && j + 1 < out@.len() implies #[trigger] out@[j + 1].0
                    == out@[j].1 + line_break_len(b, out@[j].1 as int) && line_break_len(
                    b,
                    out@[j].1 as int,
                ) > 0 by {
                    if j + 1 < before.len() {
                        assert(out@[j] == before[j] && out@[j + 1] == before[j + 1]);
                    } else {
                        assert(out@[j] == before[j]);
                    }
                }
            }
            break;
        }
        from = next;
    }
    out
}

/// The byte offset of 0-based `column` (in chars) of 0-based `line` in `text`,
/// whose `bounds` are [`line_bounds`]'s: a line past the last reads as the
/// last, a column past the line's content as its end. Proved: the offset is
/// on the line, at most its content's end, and a char boundary.
#[must_use]
#[verus_spec(r =>
    requires
        bounds_wf(text.spec_bytes(), bounds@),
    ensures
        r <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), r as int),
        ({
            let i = if line < bounds@.len() {
                line as int
            } else {
                bounds@.len() - 1
            };
            bounds@[i].0 <= r <= bounds@[i].1
        }),
)]
pub fn line_offset(text: &str, bounds: &[(usize, usize)], line: usize, column: usize) -> usize {
    let bytes = text.as_bytes();
    proof! {
        encode_utf8_valid_utf8(text@);
    }
    proof_decl! { let ghost b = text.spec_bytes(); }
    let i = if line < bounds.len() {
        line
    } else {
        bounds.len() - 1
    };
    let (start, end) = bounds[i];
    let mut p = start;
    let mut c = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == b,
            valid_utf8(b),
            start <= p <= end <= b.len(),
            is_char_boundary(b, p as int),
            is_char_boundary(b, end as int),
        decreases end - p,
    ))]
    while c < column && p < end {
        proof! {
            lemma_char_end(b, p as int);
            lemma_char_within(b, p as int, end as int);
        }
        p += lead_width_exec(bytes[p]);
        c += 1;
    }
    p
}

/// The bytes the UTF-8 character whose lead byte is `b` takes
/// (`opentide_spec::lead_width`).
#[verus_spec(r => ensures r == lead_width(b))]
fn lead_width_exec(b: u8) -> usize {
    if b < 0x80 {
        1
    } else if b < 0xe0 {
        2
    } else if b < 0xf0 {
        3
    } else {
        4
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The lowercase hex digit of `n`, a nibble.
pub open spec fn hex_digit(n: u8) -> char {
    if n < 10 {
        ((48 + n) as u8) as char
    } else {
        ((87 + n) as u8) as char
    }
}

/// `b` in hex: each byte as its high and its low nibble's digit.
pub open spec fn hex_spec(b: Seq<u8>) -> Seq<char>
    decreases b.len(),
{
    if b.len() == 0 {
        seq![]
    } else {
        hex_spec(b.drop_last()) + seq![hex_digit(b.last() / 16), hex_digit(b.last() % 16)]
    }
}

/// `t` read with universal newlines: `\r\n` and a lone `\r` as `\n`, from the
/// left.
pub open spec fn universal(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else if t[0] == '\r' && t.len() >= 2 && t[1] == '\n' {
        seq!['\n'] + universal(t.skip(2))
    } else if t[0] == '\r' {
        seq!['\n'] + universal(t.skip(1))
    } else {
        seq![t[0]] + universal(t.skip(1))
    }
}

/// What [`universal`] reads of `t` just after a `\r` it read as `\n`: a
/// `\n` there is that line break's.
pub open spec fn universal_after_cr(t: Seq<char>) -> Seq<char> {
    if t.len() > 0 && t[0] == '\n' {
        universal(t.skip(1))
    } else {
        universal(t)
    }
}

/// Text without a `\r` reads as itself.
proof fn lemma_universal_without_cr(t: Seq<char>)
    requires
        !t.contains('\r'),
    ensures
        universal(t) == t,
    decreases t.len(),
{
    if t.len() > 0 {
        assert(t[0] != '\r');
        assert(!t.skip(1).contains('\r')) by {
            if t.skip(1).contains('\r') {
                let j = choose|j: int| 0 <= j < t.skip(1).len() && t.skip(1)[j] == '\r';
                assert(t[j + 1] == '\r');
            }
        }
        lemma_universal_without_cr(t.skip(1));
        assert(t =~= seq![t[0]] + t.skip(1));
    }
}

/// Whether `t` has a CRLF.
pub open spec fn has_crlf(t: Seq<char>) -> bool {
    exists|i: int| 0 < i < t.len() && #[trigger] t[i] == '\n' && t[i - 1] == '\r'
}

/// `t` with every `\n` that does not follow a `\r` written as `\r\n`: every
/// line break (`\n` or `\r\n`) a CRLF, a lone `\r` kept.
pub open spec fn crlf(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else if t.last() == '\n' && !(t.len() >= 2 && t[t.len() - 2] == '\r') {
        crlf(t.drop_last()) + seq!['\r', '\n']
    } else {
        crlf(t.drop_last()).push(t.last())
    }
}

/// The line ending `newline_of` gives a file `t`: `\r\n` when it has a
/// CRLF, else `\n`.
pub open spec fn newline_spec(t: Seq<char>) -> Seq<char> {
    if has_crlf(t) {
        seq!['\r', '\n']
    } else {
        seq!['\n']
    }
}

/// `t` with every line break (`\r\n`, a lone `\r`, `\n`) written as `nl`,
/// from the left.
pub open spec fn breaks_as(t: Seq<char>, nl: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else if t[0] == '\r' && t.len() >= 2 && t[1] == '\n' {
        nl + breaks_as(t.skip(2), nl)
    } else if t[0] == '\r' || t[0] == '\n' {
        nl + breaks_as(t.skip(1), nl)
    } else {
        seq![t[0]] + breaks_as(t.skip(1), nl)
    }
}

/// `u` with each `\n` written as `nl`.
pub open spec fn lf_as(u: Seq<char>, nl: Seq<char>) -> Seq<char>
    decreases u.len(),
{
    if u.len() == 0 {
        seq![]
    } else if u[0] == '\n' {
        nl + lf_as(u.skip(1), nl)
    } else {
        seq![u[0]] + lf_as(u.skip(1), nl)
    }
}

/// A line break of `t` is one `\n` of `universal(t)`: writing each line
/// break as `nl` is writing each `\n` of the universal reading as `nl`.
proof fn lemma_breaks_as_universal(t: Seq<char>, nl: Seq<char>)
    ensures
        breaks_as(t, nl) == lf_as(universal(t), nl),
    decreases t.len(),
{
    if t.len() > 0 {
        let step = if t[0] == '\r' && t.len() >= 2 && t[1] == '\n' {
            2int
        } else {
            1int
        };
        lemma_breaks_as_universal(t.skip(step), nl);
        let rest = universal(t.skip(step));
        let head = if t[0] == '\r' {
            '\n'
        } else {
            t[0]
        };
        assert(universal(t) == seq![head] + rest);
        assert((seq![head] + rest)[0] == head);
        assert((seq![head] + rest).skip(1) =~= rest);
    }
}

/// `lf_as` is built from the right too.
proof fn lemma_lf_as_push(u: Seq<char>, c: char, nl: Seq<char>)
    ensures
        lf_as(u.push(c), nl) == lf_as(u, nl) + (if c == '\n' {
            nl
        } else {
            seq![c]
        }),
    decreases u.len(),
{
    let tail = if c == '\n' {
        nl
    } else {
        seq![c]
    };
    if u.len() == 0 {
        assert(seq![c].skip(1) =~= Seq::<char>::empty());
        assert(u.push(c) =~= seq![c]);
        assert(lf_as(Seq::<char>::empty(), nl) == Seq::<char>::empty());
        assert(tail + Seq::<char>::empty() =~= tail);
        assert(Seq::<char>::empty() + tail =~= tail);
    } else {
        lemma_lf_as_push(u.skip(1), c, nl);
        assert(u.push(c).skip(1) =~= u.skip(1).push(c));
        assert(u.push(c)[0] == u[0]);
        let head = if u[0] == '\n' {
            nl
        } else {
            seq![u[0]]
        };
        assert(head + (lf_as(u.skip(1), nl) + tail) =~= (head + lf_as(u.skip(1), nl)) + tail);
    }
}

/// Text without a `\r`: `crlf` writes each `\n` as `\r\n`.
proof fn lemma_crlf_without_cr(u: Seq<char>)
    requires
        !u.contains('\r'),
    ensures
        crlf(u) == lf_as(u, seq!['\r', '\n']),
    decreases u.len(),
{
    if u.len() > 0 {
        let p = u.drop_last();
        assert(!p.contains('\r')) by {
            if p.contains('\r') {
                let j = choose|j: int| 0 <= j < p.len() && p[j] == '\r';
                assert(u[j] == '\r');
            }
        }
        if u.len() >= 2 {
            assert(u[u.len() - 2] != '\r') by {
                assert(u.contains(u[u.len() - 2]));
            }
        }
        lemma_crlf_without_cr(p);
        lemma_lf_as_push(p, u.last(), seq!['\r', '\n']);
        assert(p.push(u.last()) =~= u);
        assert(crlf(p).push(u.last()) =~= crlf(p) + seq![u.last()]);
    }
}

/// `\n` written as `\n` is the text itself.
proof fn lemma_lf_as_lf(u: Seq<char>)
    ensures
        lf_as(u, seq!['\n']) == u,
    decreases u.len(),
{
    if u.len() > 0 {
        lemma_lf_as_lf(u.skip(1));
        assert(seq![u[0]] + u.skip(1) =~= u);
    }
}

/// The index in `s` of its first `}`.
pub open spec fn find_close(s: Seq<char>) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] == '}' {
        Some(0)
    } else {
        match find_close(s.skip(1)) {
            Some(j) => Some(j + 1),
            None => None,
        }
    }
}

/// The value of the first entry of `values` named `name`.
pub open spec fn lookup(values: Seq<(&str, &str)>, name: Seq<char>) -> Option<Seq<char>>
    decreases values.len(),
{
    if values.len() == 0 {
        None
    } else if values[0].0@ == name {
        Some(values[0].1@)
    } else {
        lookup(values.skip(1), name)
    }
}

/// What a placeholder `{name}` is filled with: its value, or itself when
/// `values` does not name it.
pub open spec fn replacement(name: Seq<char>, values: Seq<(&str, &str)>) -> Seq<char> {
    match lookup(values, name) {
        Some(v) => v,
        None => seq!['{'] + name + seq!['}'],
    }
}

/// `t` filled from the left: each `{name}` (up to the first `}` after its
/// `{`) is its [`replacement`], written as it is and never read again; a
/// `{` with no `}` after it is kept, with the rest of the text.
pub open spec fn fill_spec(t: Seq<char>, values: Seq<(&str, &str)>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else if t[0] != '{' {
        seq![t[0]] + fill_spec(t.skip(1), values)
    } else {
        match find_close(t.skip(1)) {
            Some(j) if 0 <= j && j + 2 <= t.len() => replacement(t.subrange(1, j + 1), values)
                + fill_spec(t.skip(j + 2), values),
            _ => t,
        }
    }
}

/// The first `}` of a text is in it, and is a `}`.
proof fn lemma_find_close_bound(s: Seq<char>)
    ensures
        match find_close(s) {
            Some(j) => 0 <= j < s.len() && s[j] == '}' && !s.take(j).contains('}'),
            None => !s.contains('}'),
        },
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_find_close_bound(s.skip(1));
        if s[0] != '}' {
            match find_close(s.skip(1)) {
                Some(j) => {
                    assert(s.take(j + 1) =~= seq![s[0]] + s.skip(1).take(j));
                    assert(!s.take(j + 1).contains('}')) by {
                        if s.take(j + 1).contains('}') {
                            let k = choose|k: int|
                                0 <= k < j + 1 && #[trigger] s.take(j + 1)[k] == '}';
                            if k > 0 {
                                assert(s.skip(1).take(j)[k - 1] == '}');
                            }
                        }
                    }
                },
                None => {
                    assert(!s.contains('}')) by {
                        if s.contains('}') {
                            let k = choose|k: int| 0 <= k < s.len() && s[k] == '}';
                            assert(s.skip(1)[k - 1] == '}');
                        }
                    }
                },
            }
        } else {
            assert(s.take(0) =~= Seq::<char>::empty());
        }
    }
}

/// A plain char is written as itself.
proof fn lemma_fill_plain(t: Seq<char>, vs: Seq<(&str, &str)>, i: int)
    requires
        0 <= i < t.len(),
        t[i] != '{',
    ensures
        fill_spec(t.skip(i), vs) == seq![t[i]] + fill_spec(t.skip(i + 1), vs),
{
    assert(t.skip(i).skip(1) =~= t.skip(i + 1));
}

/// A placeholder from the `{` at `p` to the `}` at `i` is its replacement.
proof fn lemma_fill_close(t: Seq<char>, vs: Seq<(&str, &str)>, p: int, i: int)
    requires
        0 <= p < i < t.len(),
        t[p] == '{',
        t[i] == '}',
        !t.subrange(p + 1, i).contains('}'),
    ensures
        fill_spec(t.skip(p), vs) == replacement(t.subrange(p + 1, i), vs) + fill_spec(
            t.skip(i + 1),
            vs,
        ),
{
    let s = t.skip(p);
    let name = t.subrange(p + 1, i);
    let r = t.skip(i);
    assert(s.skip(1) =~= name + r);
    lemma_find_close_after(name, r);
    assert(find_close(r) == Some(0int));
    assert(s.subrange(1, name.len() as int + 1) =~= name);
    assert(s.skip(name.len() as int + 2) =~= t.skip(i + 1));
}

/// A `{` with no `}` after it keeps the rest of the text.
proof fn lemma_fill_unclosed(t: Seq<char>, vs: Seq<(&str, &str)>, p: int)
    requires
        0 <= p < t.len(),
        t[p] == '{',
        !t.skip(p + 1).contains('}'),
    ensures
        fill_spec(t.skip(p), vs) == t.skip(p),
{
    let s = t.skip(p);
    assert(s.skip(1) =~= t.skip(p + 1));
    lemma_find_close_bound(s.skip(1));
}

/// Where [`fill`] stands after reading `t[..i]`: outside a placeholder,
/// what it wrote and the rest filled make the whole; inside one opened at
/// `p`, the name read so far has no `}` and the rest from `p` filled makes
/// the whole.
pub open spec fn fill_state(
    t: Seq<char>,
    vs: Seq<(&str, &str)>,
    out: Seq<char>,
    i: int,
    open: bool,
    p: int,
    name: Seq<char>,
) -> bool {
    &&& 0 <= i <= t.len()
    &&& if open {
        &&& 0 <= p < i
        &&& t[p] == '{'
        &&& name == t.subrange(p + 1, i)
        &&& !name.contains('}')
        &&& out + fill_spec(t.skip(p), vs) == fill_spec(t, vs)
    } else {
        &&& name.len() == 0
        &&& out + fill_spec(t.skip(i), vs) == fill_spec(t, vs)
    }
}

/// A name with no `}` before the rest: the first `}` is the rest's.
proof fn lemma_find_close_after(name: Seq<char>, r: Seq<char>)
    requires
        !name.contains('}'),
    ensures
        find_close(name + r) == (match find_close(r) {
            Some(j) => Some(j + name.len()),
            None => None::<int>,
        }),
    decreases name.len(),
{
    if name.len() == 0 {
        assert(name + r =~= r);
    } else {
        assert(name[0] != '}');
        assert(!name.skip(1).contains('}')) by {
            if name.skip(1).contains('}') {
                let j = choose|j: int| 0 <= j < name.skip(1).len() && name.skip(1)[j] == '}';
                assert(name[j + 1] == '}');
            }
        }
        assert((name + r).skip(1) =~= name.skip(1) + r);
        assert((name + r)[0] == name[0]);
        lemma_find_close_after(name.skip(1), r);
    }
}

/// The length of the line break that starts at byte `i` of `s`: 2 for
/// `\r\n`, 1 for a lone `\r` or a `\n`, 0 where none starts (`\r` and `\n`
/// are ASCII, so no UTF-8 character holds one of their bytes).
pub open spec fn line_break_len(s: Seq<u8>, i: int) -> int {
    if i < 0 || i >= s.len() {
        0
    } else if s[i] == 13u8 && i + 1 < s.len() && s[i + 1] == 10u8 {
        2
    } else if s[i] == 13u8 || s[i] == 10u8 {
        1
    } else {
        0
    }
}

/// Whether byte `b` is a line break byte (`\n` or `\r`).
pub open spec fn is_break_byte(b: u8) -> bool {
    b == 10u8 || b == 13u8
}

/// `ls` are the lines of the bytes `b`, as `(start, content end)`: the first
/// starts at 0, each content holds no break byte and ends where a line break
/// starts (`line_break_len`) or, for the last line only, at the end of `b`;
/// the next line starts where the break ends. Every bound is a char boundary.
/// These are the lines [`next_line_in`] reads, one after the other.
pub open spec fn bounds_wf(b: Seq<u8>, ls: Seq<(usize, usize)>) -> bool {
    &&& ls.len() >= 1
    &&& ls[0].0 == 0
    &&& forall|j: int| 0 <= j < ls.len() ==> #[trigger] ls[j].0 <= ls[j].1 <= b.len()
    &&& forall|j: int, k: int|
        0 <= j < ls.len() && (#[trigger] ls[j]).0 <= k < ls[j].1 ==> !is_break_byte(#[trigger] b[k])
    &&& forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j].1 == b.len() <==> j + 1 == ls.len())
    &&& forall|j: int|
        0 <= j < ls.len() ==> is_char_boundary(b, #[trigger] ls[j].0 as int) && is_char_boundary(
            b,
            ls[j].1 as int,
        )
    &&& forall|j: int|
        0 <= j && j + 1 < ls.len() ==> #[trigger] ls[j + 1].0 == ls[j].1 + line_break_len(
            b,
            ls[j].1 as int,
        ) && line_break_len(b, ls[j].1 as int) > 0
}

} // verus!

/// The SHA-256 of `bytes`: 64 lowercase hex digits.
#[cfg(feature = "digest")]
#[must_use]
pub fn sha256_hex(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

/// The line of `text` from byte `from` (a char boundary): its content's end
/// and the next line's start ([`next_line_in`], proved).
#[must_use]
pub fn next_line(text: &str, from: usize) -> (usize, usize) {
    next_line_in(text.as_bytes(), from)
}

/// The lines of a text, without their line breaks, ended by `\n`, `\r\n` or
/// a lone `\r` (LSP 3.17's end-of-line sequences). Like [`str::lines`], a
/// text that ends in a line break has no empty line after it; a position
/// model that wants that last line adds it itself.
#[must_use]
pub fn lines(text: &str) -> Lines<'_> {
    Lines { text, next: 0 }
}

/// Whether YAML text names a Tide schema in its top-level `metadata` block
/// (`  schema: rule::1.0`), read line by line so a half-typed document counts.
#[must_use]
pub fn names_tide_schema(text: &str) -> bool {
    let mut in_metadata = false;
    for line in lines(text) {
        if !line.starts_with([' ', '\t']) {
            // A comment may follow the key, after a space.
            in_metadata = line
                .strip_prefix("metadata:")
                .is_some_and(is_blank_or_comment);
            continue;
        }
        if in_metadata && let Some(value) = line.trim_start().strip_prefix("schema:") {
            let value = value.trim().trim_matches(['"', '\'']);
            if ["rule::", "threat::", "objective::"]
                .iter()
                .any(|family| value.starts_with(family))
            {
                return true;
            }
        }
    }
    false
}

/// Whether `rest`, what follows a YAML key's colon, holds no value: blanks,
/// then nothing or a comment.
fn is_blank_or_comment(rest: &str) -> bool {
    let value = rest.trim_start_matches([' ', '\t']);
    value.is_empty() || (value.len() < rest.len() && value.starts_with('#'))
}

/// Whether YAML text reads as Sigma (sigma-1.0, "Files and document kinds"):
/// a document of the file has, at its top level, `detection` and `logsource`
/// (a detection rule), or `correlation`, or `filter`. Read line by line, as
/// [`names_tide_schema`] is, so a half-typed document counts; a key is a word
/// at column 0 before its colon, in no comment and no block scalar.
#[must_use]
pub fn names_sigma(text: &str) -> bool {
    let (mut detection, mut logsource) = (false, false);
    for line in lines(text) {
        if line.starts_with("---") || line.starts_with("...") {
            // A new document: its keys are its own.
            (detection, logsource) = (false, false);
            continue;
        }
        // A top-level key starts at column 0 and is followed by a colon.
        let Some((key, _)) = line.split_once(':') else {
            continue;
        };
        if key.starts_with([' ', '\t', '#', '-']) {
            continue;
        }
        match key.trim_end() {
            "correlation" | "filter" => return true,
            "detection" => detection = true,
            "logsource" => logsource = true,
            _ => {}
        }
        if detection && logsource {
            return true;
        }
    }
    false
}

/// The iterator [`lines`] gives.
#[derive(Clone, Debug)]
pub struct Lines<'a> {
    text: &'a str,
    next: usize,
}

impl<'a> Iterator for Lines<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<&'a str> {
        if self.next >= self.text.len() {
            return None;
        }
        let (end, next) = next_line(self.text, self.next);
        // `end` is at a `\r` or `\n` or the end, and `self.next` after a
        // break or 0: char boundaries, so `get` never gives `None`.
        let line = self.text.get(self.next..end)?;
        self.next = next;
        Some(line)
    }
}

/// `text` with `\r\n` and a lone `\r` read as `\n`, as a text-mode read
/// reads a file (universal newlines). Borrowed when `text` has no
/// `\r`. Proved: the text is `universal`'s, and has no `\r`.
#[must_use]
pub fn universal_newlines(text: &str) -> Cow<'_, str> {
    match universal_newlines_owned(text) {
        Some(text) => Cow::Owned(text),
        None => Cow::Borrowed(text),
    }
}

/// `items` each once, in the order each first came.
#[must_use]
pub fn unique<T: Hash + Eq>(items: impl IntoIterator<Item = T>) -> Vec<T> {
    items
        .into_iter()
        .collect::<IndexSet<T>>()
        .into_iter()
        .collect()
}

/// `word` as one POSIX shell word, quoted only when it needs it (the shlex
/// crate's quoting). A word no shell can carry, one with a NUL byte, is
/// written as Rust writes a string (`"a\0b"`): visibly not a word to paste,
/// never a different word or none.
#[cfg(feature = "shell")]
#[must_use]
pub fn shell_word(word: &str) -> Cow<'_, str> {
    shlex::try_quote(word).unwrap_or_else(|_| Cow::Owned(format!("{word:?}")))
}

/// `words` as one command line: each a [`shell_word`], space-separated.
#[cfg(feature = "shell")]
#[must_use]
pub fn shell_line<'a>(words: impl IntoIterator<Item = &'a str>) -> String {
    let mut line = String::new();
    for word in words {
        if !line.is_empty() {
            line.push(' ');
        }
        line.push_str(&shell_word(word));
    }
    line
}

/// What to say of the first character of `text` that looks like a space, or
/// like nothing, and that Elasticsearch's ES|QL and EQL do not take as white
/// space: theirs is space, tab, line feed and carriage return (#4808).
#[must_use]
pub fn foreign_space(text: &str) -> Option<String> {
    let c = text.chars().find(|&c| {
        (c.is_whitespace() && !matches!(c, ' ' | '\t' | '\n' | '\r'))
            || matches!(c, '\u{200B}' | '\u{2060}' | '\u{FEFF}')
    })?;
    let name = match c {
        '\u{A0}' => "a no-break space",
        '\u{0B}' => "a vertical tab",
        '\u{0C}' => "a form feed",
        _ => "an unusual space",
    };
    Some(format!(
        "{name} (U+{:04X}), which is no white space to Elasticsearch: replace it with a plain space",
        u32::from(c)
    ))
}

#[cfg(test)]
mod tests {
    /// A character that only looks like a space is named by its code point;
    /// the four that are white space to Elasticsearch are not.
    #[test]
    fn foreign_space_names_the_first_character_that_is_no_white_space() {
        let message = |name: &str, code: &str| {
            Some(format!(
                "{name} (U+{code}), which is no white space to Elasticsearch: \
                 replace it with a plain space"
            ))
        };
        for (text, name, code) in [
            ("a\u{A0}b", "a no-break space", "00A0"),
            ("a\u{0B}b", "a vertical tab", "000B"),
            ("a\u{0C}b", "a form feed", "000C"),
            ("a\u{2003}b", "an unusual space", "2003"),
            (" \u{200B}\u{A0}", "an unusual space", "200B"),
            ("\u{2060}", "an unusual space", "2060"),
            ("\u{FEFF}", "an unusual space", "FEFF"),
        ] {
            assert_eq!(super::foreign_space(text), message(name, code), "{text:?}");
        }
        assert_eq!(super::foreign_space("from a\t| limit 1\r\n"), None);
    }

    /// #3313: a lone `\r` ends the `metadata:` line, so its block is found.
    #[test]
    fn names_tide_schema_reads_lone_cr_lines() {
        assert!(super::names_tide_schema("metadata:\r  schema: rule::1.0\r"));
        assert!(super::names_tide_schema(
            "metadata:\r\n  schema: rule::1.0\r\n"
        ));
        assert!(!super::names_tide_schema("other:\r  schema: rule::1.0\r"));
    }

    /// A comment after `metadata:` leaves its block the block (#4685).
    #[test]
    fn names_tide_schema_reads_past_a_comment() {
        for text in [
            "metadata: # who owns it\n  schema: rule::1.0 # the model\n",
            "metadata: \t\n  schema: \"threat::1.0\"\n",
        ] {
            assert!(super::names_tide_schema(text), "{text:?}");
        }
        for text in [
            "metadata:# x\n  schema: rule::1.0\n",
            "metadata: x\n  schema: rule::1.0\n",
            "# metadata:\n  schema: rule::1.0\n",
        ] {
            assert!(!super::names_tide_schema(text), "{text:?}");
        }
    }

    /// sigma-1.0: a detection rule has `detection` and `logsource` at its top
    /// level, in one document; a correlation rule has `correlation`; a filter,
    /// `filter`.
    #[test]
    fn names_sigma_reads_the_top_level_keys_of_one_document() {
        assert!(super::names_sigma(
            "title: t\nlogsource:\n  a: b\ndetection:\n  c: d\n"
        ));
        assert!(super::names_sigma(
            "detection:\r  c: d\rlogsource:\r  a: b\r"
        ));
        assert!(super::names_sigma(
            "title: t\ncorrelation:\n  type: temporal\n"
        ));
        assert!(super::names_sigma("title: t\nfilter:\n  rules: any\n"));
        assert!(super::names_sigma("title: a\n---\ntitle: b\nfilter:\n"));
        assert!(!super::names_sigma(""));
        assert!(!super::names_sigma("detection:\n  condition: a\n"));
        assert!(!super::names_sigma("logsource:\n  product: w\n"));
        assert!(!super::names_sigma(
            "detection:\n  a: 1\n---\nlogsource:\n  b: 2\n"
        ));
        // Indented keys, comments, sequence items and keys that merely start
        // with the word are not top-level keys.
        assert!(!super::names_sigma("jobs:\n  filter:\n    x: 1\n"));
        assert!(!super::names_sigma(
            "# correlation:\n- filter: x\nfilters:\nfilter_x: 1\n"
        ));
        assert!(!super::names_sigma("key: |\n  detection:\n  logsource:\n"));
    }

    use std::borrow::Cow;

    use super::{
        cut, fill, hex, line_bounds, line_offset, lines, newline_of, unique, universal_newlines,
        with_newlines_of,
    };

    #[test]
    fn cut_reads_the_range_between_char_boundaries() {
        let text = "aé😀z";
        assert_eq!(cut(text, 0, text.len()), text);
        assert_eq!(cut(text, 1, 3), "é");
        assert_eq!(cut(text, 3, 7), "😀");
        assert_eq!(cut(text, 3, 3), "");
        assert_eq!(cut(text, text.len(), text.len()), "");
        assert_eq!(cut("", 0, 0), "");
    }

    #[test]
    fn every_char_boundary_range_of_a_text_is_its_slice() {
        let text = "a\u{e9}\u{20ac}\u{1f600}\r\n z";
        let at: Vec<usize> = (0..=text.len())
            .filter(|&i| text.is_char_boundary(i))
            .collect();
        for &start in &at {
            for &end in at.iter().filter(|&&e| e >= start) {
                assert_eq!(Some(cut(text, start, end)), text.get(start..end));
            }
        }
    }

    // A range that breaks the precondition (inside a character, backwards, past the end) fails
    // a debug assertion; a release build reads the empty text, as `str::get` did.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "1..2 in 3 bytes")]
    fn a_range_inside_a_char_fails_the_debug_assertion() {
        let _ = cut("é!", 1, 2);
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "3..1 in 3 bytes")]
    fn a_backwards_range_fails_the_debug_assertion() {
        let _ = cut("é!", 3, 1);
    }

    #[cfg(not(debug_assertions))]
    #[test]
    fn a_range_that_breaks_the_precondition_reads_as_empty_in_release() {
        assert_eq!(cut("é!", 1, 2), "");
        assert_eq!(cut("é!", 3, 1), "");
        assert_eq!(cut("é!", 0, 9), "");
    }

    /// #2928: a line ends at `\n`, `\r\n` (one break) or a lone `\r`, and the
    /// lines with their breaks tile the text.
    #[test]
    fn lines_end_at_each_line_break_and_tile_the_text() {
        let cases: [(&str, &[&str]); 12] = [
            ("", &[]),
            ("\n", &[""]),
            ("\r", &[""]),
            ("\r\n", &[""]),
            ("a", &["a"]),
            ("a\nb", &["a", "b"]),
            ("a\r\nb\r\n", &["a", "b"]),
            ("a\rb", &["a", "b"]),
            ("a\n\nb", &["a", "", "b"]),
            ("a\r\r\nb\n\r", &["a", "", "b", ""]),
            (
                "\u{1F600}\r\u{e9}\n\u{20ac}",
                &["\u{1F600}", "\u{e9}", "\u{20ac}"],
            ),
            ("a\n\r\nb\r\r", &["a", "", "b", ""]),
        ];
        for (text, want) in cases {
            assert_eq!(lines(text).collect::<Vec<_>>(), want, "{text:?}");
        }
        // Each line's content and break, in order, are the text.
        for text in ["a\r\nb\rc\n\r\n\u{1F600}\r", "\r\r\n\n"] {
            let mut at = 0;
            while at < text.len() {
                let (end, next) = super::next_line(text, at);
                assert!(at <= end && end < next && next <= text.len(), "{text:?}");
                assert!(
                    text.get(at..end)
                        .unwrap()
                        .bytes()
                        .all(|b| b != b'\n' && b != b'\r')
                );
                assert!(matches!(text.get(end..next).unwrap(), "\n" | "\r" | "\r\n"));
                at = next;
            }
        }
    }

    #[test]
    fn unique_keeps_the_first_of_each_in_order() {
        assert_eq!(
            unique(["é", "😀", "e", "é", "É", "😀", "e\u{301}"]),
            ["é", "😀", "e", "É", "e\u{301}"]
        );
        assert_eq!(unique(Vec::<String>::new()), Vec::<String>::new());
    }

    #[test]
    fn universal_newlines_reads_crlf_and_a_lone_cr_as_lf() {
        assert_eq!(universal_newlines("é\r\n😀\rü\n\r\r\nx"), "é\n😀\nü\n\n\nx");
        assert!(matches!(
            universal_newlines("é\n😀"),
            Cow::Borrowed("é\n😀")
        ));
        assert_eq!(universal_newlines(""), "");
    }

    #[test]
    fn one_crlf_makes_a_file_crlf() {
        assert_eq!(newline_of("é\n😀\r\n"), "\r\n");
        assert_eq!(newline_of("é\n😀\r"), "\n");
        assert_eq!(newline_of(""), "\n");
    }

    #[test]
    fn written_text_takes_the_original_line_ending() {
        assert_eq!(
            with_newlines_of("é\r\n😀\nü".to_owned(), "a\r\nb\n"),
            "é\r\n😀\r\nü"
        );
        // Every line break, a lone `\r` included, in either mode (#2606).
        assert_eq!(
            with_newlines_of("é\r😀\r\nü\n".to_owned(), "a\r\nb\n"),
            "é\r\n😀\r\nü\r\n"
        );
        assert_eq!(
            with_newlines_of("é\r\n😀\rü\n".to_owned(), "a\nb\r"),
            "é\n😀\nü\n"
        );
        assert_eq!(with_newlines_of("é\n😀".to_owned(), "a\n"), "é\n😀");
    }

    #[test]
    fn hex_is_two_lowercase_digits_per_byte() {
        assert_eq!(hex(&[]), "");
        assert_eq!(hex(&[0x00, 0x0f, 0xab, 0xff]), "000fabff");
        assert_eq!(hex("é😀".as_bytes()), "c3a9f09f9880");
    }

    #[cfg(feature = "digest")]
    #[test]
    fn the_digest_is_lowercase_hex() {
        use super::sha256_hex;
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex("é".as_bytes()),
            "4a99557e4033c3539de2eb65472017cad5f9557f7a0625a09f1c3f6e2ba69c4c"
        );
    }

    #[cfg(feature = "shell")]
    #[test]
    fn a_shell_word_is_quoted_only_when_it_needs_it() {
        use super::{shell_line, shell_word};
        assert_eq!(shell_word("--strict"), "--strict");
        assert_eq!(shell_word("é"), "'é'");
        assert_eq!(shell_word("😀"), "'😀'");
        assert_eq!(shell_word("a b"), "'a b'");
        assert_eq!(shell_word("it's"), "\"it's\"");
        assert_eq!(shell_word(""), "''");
        // No shell carries a NUL: shown, never dropped or passed raw.
        assert_eq!(shell_word("a\0b"), "\"a\\0b\"");
        assert_eq!(
            shell_line(["opentide", "validate", "--file", "é 😀.yaml", "a\0b"]),
            "opentide validate --file 'é 😀.yaml' \"a\\0b\""
        );
        assert_eq!(shell_line([]), "");
        // Without a NUL, the line is shlex's own join.
        let words = ["x", "é", "a b", "", "it's", "$HOME"];
        assert_eq!(
            shell_line(words),
            shlex::try_join(words).unwrap_or_default()
        );
    }

    #[test]
    fn templates_fill_in_one_pass() {
        assert_eq!(
            fill("a {x} {y} {z}", &[("x", "{y}"), ("y", "2")]),
            "a {y} 2 {z}"
        );
        assert_eq!(fill("a {", &[]), "a {");
        assert_eq!(fill("{a}{b}", &[("b", "B")]), "{a}B");
        // #1946: placeholders among multi-byte text.
        assert_eq!(
            fill("é{😀}é {nom} 😀{", &[("😀", "é"), ("x", "y")]),
            "ééé {nom} 😀{"
        );
        assert_eq!(fill("{é}😀}", &[("é", "{😀}")]), "{😀}😀}");
    }

    const BREAKS: [&str; 8] = [
        "",
        "\r",
        "a\rb",
        "a\r\nb\n",
        "a\r\r\nb",
        "\r\n\r\n",
        "x\r\n\u{e9}\r\u{1F600}\nz\r",
        "ab\n\r",
    ];

    /// The line table is the line iterator's lines, with the empty line a
    /// final break opens, and each bound is a char boundary.
    #[test]
    fn line_bounds_are_the_iterators_lines() {
        for text in BREAKS {
            let bounds = line_bounds(text);
            let mut want: Vec<&str> = lines(text).collect();
            if text.is_empty() || text.ends_with(['\n', '\r']) {
                want.push("");
            }
            let got: Vec<&str> = bounds
                .iter()
                .map(|&(s, e)| text.get(s..e).unwrap())
                .collect();
            assert_eq!(got, want, "{text:?}");
            assert_eq!(bounds[0].0, 0);
            for pair in bounds.windows(2) {
                let end = pair[0].1;
                let break_len = if text.get(end..).unwrap().starts_with("\r\n") {
                    2
                } else {
                    1
                };
                assert_eq!(pair[1].0, end + break_len, "{text:?}");
            }
            assert_eq!(bounds.last().unwrap().1, text.len());
        }
    }

    /// An offset is on its line, before its break, on a char boundary.
    #[test]
    fn line_offset_stays_on_the_line_and_on_a_char_boundary() {
        for text in BREAKS {
            let bounds = line_bounds(text);
            for line in 0..bounds.len() + 2 {
                for column in 0..8 {
                    let at = line_offset(text, &bounds, line, column);
                    let (start, end) = bounds[line.min(bounds.len() - 1)];
                    assert!(
                        start <= at && at <= end && text.is_char_boundary(at),
                        "{text:?}"
                    );
                    let chars = text.get(start..end).unwrap().chars().count();
                    if column >= chars {
                        assert_eq!(at, end, "{text:?} {line} {column}");
                    } else {
                        assert_eq!(text.get(start..at).unwrap().chars().count(), column);
                    }
                }
            }
        }
    }
}
