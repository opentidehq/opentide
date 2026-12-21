//! What `markdown_text` writes, proved (#2923): the CommonMark reading it
//! is held to, the writer's steps, and the code that follows them.
//!
//! [`markdown_text`](super::markdown_text) turns a name into Markdown that
//! renders as itself. This module holds it to two facts for every text, one
//! for each way it has gone wrong (#2800, #2801, #2802, #2873):
//!
//! - **It reads back as the text.** `unesc` removes the escapes of what is
//!   written the way CommonMark reads them (2.4: a backslash before ASCII
//!   punctuation; 6.1: a code span, or a backtick run that nothing closes,
//!   is kept as it is), and gives the text back.
//! - **Nothing is left to open markup.** No `[ ] < > * ~`, and no `_` that is
//!   not between two word characters, is read as plain text (`plain_at`):
//!   each one is escaped or in a code span, which is on one line.
//!
//! What of CommonMark is modelled, and what is not. The reading is the one of
//! inline text, a left-to-right scan whose tokens bind tighter than every other
//! inline construct (6.1: "code span backticks have higher precedence than
//! any other inline constructs"; 2.4: backslash escapes): a backslash and the
//! ASCII punctuation after it (`is_punct`), a code span (a backtick run, the
//! text, the first later run of exactly the same length: `close_end`, which
//! reads past a backslash as CommonMark does, 6.1), a backtick run that nothing
//! closes, one byte of any other text. `lines_ok` states that every code span
//! it finds is on one line, so a blank line or a line that starts a block
//! cannot end the paragraph inside one (what #2800 was); the block structure
//! itself (a line that starts with `#`, `>` or a list marker) is not
//! modelled, as `markdown_text` takes one line of text. The flanking rules of
//! emphasis (6.2) are not modelled: a `_` is left alone when a word character
//! stands on each side (`word_before`, `word_after`), and a word character is
//! an ASCII letter or digit (`is_word`), the characters whose `_` neighbours
//! CommonMark never reads as emphasis (tested by `a_name_is_never_emphasis`
//! and, for `Ⓐ_a_Ⓐ`, by `an_alphabetic_symbol_around_an_underscore_is_not_emphasis`).
//! Any other character leaves its `_` escaped, since 6.2's flanking is about
//! punctuation and white space only. Entity
//! references, autolinks, raw HTML and the reference definitions of 4.7 are
//! not read: none of them can start without a marker, which is escaped.
//!
//! A single backtick that no later single run closes is written `` \` `` when
//! the text has a line break after it. Before the proof it was written as it
//! was, and a later run written escaped (a span across a line break) made a
//! single backtick (`` \` ``) of its own that CommonMark pairs with it (6.1
//! does not let a backslash hide a backtick from the search for the closing
//! run), so a code span with a backslash in it showed up in the page.

use opentide_core::text::cut;
#[cfg(verus_keep_ghost)]
use opentide_spec::{ascii_alnum, lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{
    string::StringSliceAdditionalSpecFns,
    utf8::{
        encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq, valid_utf8,
    },
};

#[cfg(verus_keep_ghost)]
use super::close_end;
use super::closing_cut;

// ---- the writer's code ----

/// The width of the UTF-8 character whose lead byte is `b`.
#[verus_spec(r => ensures r == lead_width(b))]
fn lead_len(b: u8) -> usize {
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

/// Whether the character at bytes `a..b` of `text` is a word character.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of RangeInclusive::contains"
)]
#[verus_spec(r =>
    requires
        valid_utf8(text.spec_bytes()),
        a < b <= text.spec_bytes().len(),
        b - a == lead_width(text.spec_bytes()[a as int]),
    ensures
        r == is_word(text.spec_bytes().subrange(a as int, b as int)),
)]
fn word_at(text: &str, a: usize, b: usize) -> bool {
    let bytes = text.as_bytes();
    if b - a == 1 {
        let c = bytes[a];
        proof! { assert(c < 0x80u8); }
        proof! { assert(text.spec_bytes().subrange(a as int, b as int) =~= seq![c]); }
        (0x30 <= c && c <= 0x39) || (0x41 <= c && c <= 0x5a) || (0x61 <= c && c <= 0x7a)
    } else {
        false
    }
}

/// Whether a line break stands in `bytes[a..b]`.
#[verus_spec(r =>
    requires
        a <= b <= bytes.len(),
    ensures
        r == has_break(bytes@.subrange(a as int, b as int)),
)]
fn break_in(bytes: &[u8], a: usize, b: usize) -> bool {
    let mut i = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= i <= b <= bytes.len(),
            no_break(bytes@.subrange(a as int, i as int)),
        decreases b - i,
    ))]
    while i < b {
        let c = bytes[i];
        if c == b'\n' || c == b'\r' {
            proof! { assert(bytes@.subrange(a as int, b as int)[i - a] == c); }
            return true;
        }
        proof! {
            let nxt = bytes@.subrange(a as int, (i + 1) as int);
            let cur = bytes@.subrange(a as int, i as int);
            assert forall|k: int| 0 <= k < nxt.len() implies nxt[k] != 10u8 && nxt[k] != 13u8 by {
                if k < cur.len() {
                    assert(cur[k] == nxt[k]);
                } else {
                    assert(nxt[k] == c);
                }
            }
        }
        i += 1;
    }
    proof! { assert(bytes@.subrange(a as int, b as int) == bytes@.subrange(a as int, i as int)); }
    false
}

/// Whether the character after the byte at `i` is a word character.
#[verus_spec(r =>
    requires
        valid_utf8(text.spec_bytes()),
        i < text.spec_bytes().len(),
        text.spec_bytes()[i as int] < 0x80u8,
    ensures
        r == word_after(text.spec_bytes().skip(i as int), 1),
)]
fn next_is_word(text: &str, i: usize) -> bool {
    let bytes = text.as_bytes();
    let len = bytes.len();
    if i + 1 >= len {
        return false;
    }
    proof_decl! { let ghost x = text.spec_bytes(); }
    proof_decl! { let ghost xs = x.skip(i as int); }
    proof_decl! { let ghost y = x.skip(i as int + 1); }
    proof! {
        lemma_ascii_char(x, i as int);
        lemma_boundary_valid(x, i as int + 1);
        lemma_char_bytes(y);
        assert(y[0] == x[i as int + 1]);
    }
    let w = lead_len(bytes[i + 1]);
    proof! {
        assert(w == lead_width(y[0]));
        assert(i + 1 + w <= len);
        assert(xs[1] == y[0]);
        assert(xs.subrange(1, 1 + w as int) =~= x.subrange(i as int + 1, i as int + 1 + w as int));
        assert forall|j: int| 1 < j < 1 + w implies !lead_byte(#[trigger] xs[j]) by {
            assert(xs[j] == y[j - 1]);
        }
    }
    word_at(text, i + 1, i + 1 + w)
}

/// Writes the backtick run at `i`, and the span it opens on one line (the
/// writer's step for a backtick): `step_piece`, ending at `step_len`.
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one proof-carrying function: the loop invariants and the ghost `proof` blocks (Verus has no `proof {}` statement with a `;`) are its length"
)]
#[verus_spec(r =>
    with
        Ghost(prev): Ghost<bool>
    requires
        valid_utf8(text.spec_bytes()),
        i < text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), i as int),
        text.spec_bytes()[i as int] == 96u8,
    ensures
        final(out)@ == old(out)@ + step_piece(prev, text.spec_bytes().skip(i as int)),
        r as int == i + step_len(prev, text.spec_bytes().skip(i as int)),
        r <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), r as int),
)]
fn write_ticks(text: &str, i: usize, out: &mut Vec<u8>) -> usize {
    let bytes = text.as_bytes();
    let len = bytes.len();
    proof_decl! { let ghost x = text.spec_bytes(); }
    proof_decl! { let ghost xs = x.skip(i as int); }
    proof! {
        lemma_boundary_valid(x, i as int);
        lemma_bt_run(xs);
        assert(xs[0] == x[i as int]);
    }
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == x,
            len == x.len(),
            i <= j <= len,
            forall|m: int| i <= m < j ==> x[m] == 96u8,
        decreases len - j,
    ))]
    while j < len && bytes[j] == b'`' {
        j += 1;
    }
    let n = j - i;
    proof! {
        assert(n >= 1);
        assert forall|m: int| 0 <= m < n implies xs[m] == 96u8 by {
            assert(xs[m] == x[i as int + m]);
        }
        if j < len {
            assert(xs[n as int] == x[j as int]);
        }
        lemma_bt_run_is(xs, n as int);
        lemma_ascii_char(x, j as int - 1);
        is_char_boundary_start_end_of_seq(x);
    }
    let tail = cut(text, j, len);
    proof! {
        assert(tail.spec_bytes() =~= xs.skip(n as int));
        lemma_close_shift(xs, n as int, 0, 0, n as int);
        assert(kind(prev, xs) == 0);
    }
    proof_decl! { let ghost old_out = out@; }
    match closing_cut(tail, n) {
        Some(c) => {
            let e = j + c;
            proof! {
                assert(close_end(xs, n as int, 0, n as int) == Some(n as int + c as int));
                lemma_close_some(xs, n as int, 0, n as int);
                assert(x[e as int - 1] == 96u8) by {
                    assert(tail.spec_bytes()[c as int - 1] == 96u8);
                    assert(tail.spec_bytes()[c as int - 1] == x[j as int + c as int - 1]);
                }
                lemma_ascii_char(x, e as int - 1);
                assert(x.subrange(j as int, e as int) =~= xs.subrange(n as int, n as int + c as int));
            }
            let broke = break_in(bytes, j, e);
            if broke {
                let mut m: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        m <= n,
                        out@ == old_out + esc_run(m as nat),
                    decreases n - m,
                ))]
                while m < n {
                    proof! {
                        lemma_esc_run_push(m as nat);
                    }
                    out.push(b'\\');
                    out.push(b'`');
                    m += 1;
                    proof! {
                        assert(out@ =~= old_out + esc_run(m as nat));
                    }
                }
                j
            } else {
                let piece = cut(text, i, e);
                out.extend_from_slice(piece.as_bytes());
                proof! {
                    assert(piece.spec_bytes() =~= xs.take(n as int + c as int));
                }
                e
            }
        }
        None => {
            let escaped = n == 1 && break_in(bytes, j, len);
            if escaped {
                out.push(b'\\');
                out.push(b'`');
                proof! {
                    lemma_esc_run_push(0);
                    assert(esc_run(0) == seq![]);
                    assert(out@ =~= old_out + esc_run(1));
                    assert(x.subrange(j as int, len as int) =~= xs.skip(1));
                }
            } else {
                let piece = cut(text, i, j);
                out.extend_from_slice(piece.as_bytes());
                proof! {
                    assert(piece.spec_bytes() =~= xs.take(n as int));
                }
            }
            j
        }
    }
}

/// Writes a character whose first byte is `b`, copied: `step_piece`.
#[verus_spec(r =>
    with
        Ghost(prev): Ghost<bool>
    requires
        valid_utf8(text.spec_bytes()),
        i < text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), i as int),
        kind(prev, text.spec_bytes().skip(i as int)) == 2,
    ensures
        final(out)@ == old(out)@ + step_piece(prev, text.spec_bytes().skip(i as int)),
        r.0 as int == i + step_len(prev, text.spec_bytes().skip(i as int)),
        r.0 <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), r.0 as int),
        r.1 == step_prev(prev, text.spec_bytes().skip(i as int)),
)]
fn write_char(text: &str, i: usize, out: &mut Vec<u8>) -> (usize, bool) {
    let bytes = text.as_bytes();
    proof_decl! { let ghost x = text.spec_bytes(); }
    proof_decl! { let ghost xs = x.skip(i as int); }
    proof! {
        lemma_boundary_valid(x, i as int);
        lemma_char_end(x, i as int);
        lemma_char_bytes(xs);
        assert(xs[0] == x[i as int]);
    }
    let w = lead_len(bytes[i]);
    let piece = cut(text, i, i + w);
    out.extend_from_slice(piece.as_bytes());
    let word = word_at(text, i, i + w);
    proof! {
        assert(xs.take(w as int) =~= x.subrange(i as int, i as int + w as int));
        assert(piece.spec_bytes() =~= xs.take(w as int));
    }
    (i + w, word)
}

/// What `markdown_text` writes, as bytes. Proved: each of the three facts
/// below, whatever the text.
#[verus_spec(out =>
    ensures
        out@ == md(false, text.spec_bytes()),
        unesc(out@) == text.spec_bytes(),
        lines_ok(out@),
        nothing_bare(false, out@),
)]
pub(crate) fn markdown_bytes(text: &str) -> Vec<u8> {
    let bytes = text.as_bytes();
    let len = bytes.len();
    proof_decl! { let ghost x = text.spec_bytes(); }
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(x);
        lemma_md(false, x);
    }
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let mut i: usize = 0;
    let mut prev = false;
    proof! { assert(x.skip(0) =~= x); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == x,
            x == text.spec_bytes(),
            valid_utf8(x),
            len == x.len(),
            i <= len,
            is_char_boundary(x, i as int),
            out@ + md(prev, x.skip(i as int)) == md(false, x),
        decreases len - i,
    ))]
    while i < len {
        proof_decl! { let ghost xs = x.skip(i as int); }
        proof! {
            lemma_boundary_valid(x, i as int);
            lemma_unfold(prev, xs);
            lemma_step(prev, xs);
            assert(xs[0] == x[i as int]);
        }
        let b = bytes[i];
        proof_decl! { let ghost old_out = out@; }
        let (next, next_prev) = if b == b'`' {
            proof_with! { Ghost(prev) }
            let call_1 = write_ticks(text, i, &mut out);
            (call_1, false)
        } else if b == b'\\'
            || b == b'['
            || b == b']'
            || b == b'<'
            || b == b'>'
            || b == b'*'
            || b == b'~'
            || (b == b'_' && !(prev && next_is_word(text, i)))
        {
            out.push(b'\\');
            out.push(b);
            proof! {
                lemma_ascii_char(x, i as int);
            }
            (i + 1, false)
        } else {
            proof_with! { Ghost(prev) }
            write_char(text, i, &mut out)
        };
        proof! {
            let k = step_len(prev, xs);
            assert(next as int == i + k);
            assert(next_prev == step_prev(prev, xs));
            assert(out@ == old_out + step_piece(prev, xs));
            assert(xs.skip(k) =~= x.skip(next as int));
        }
        i = next;
        prev = next_prev;
    }
    proof! {
        assert(md(prev, x.skip(len as int)) == Seq::<u8>::empty()) by {
            assert(x.skip(len as int) =~= Seq::<u8>::empty());
        }
    }
    proof! { assert(out@ + Seq::<u8>::empty() =~= out@); }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A run of exactly `n` backticks starts at `a`.
pub(crate) open spec fn exact_run(s: Seq<u8>, a: int, n: int) -> bool {
    &&& 0 <= a
    &&& a + n <= s.len()
    &&& n > 0
    &&& forall|k: int| a <= k < a + n ==> s[k] == 96u8
    &&& a == 0 || s[a - 1] != 96u8
    &&& a + n == s.len() || s[a + n] != 96u8
}

/// What a closing scan found is where it says.
pub(crate) proof fn lemma_close_some(s: Seq<u8>, i: int, run: int, n: int)
    requires
        0 <= run <= i <= s.len(),
        n > 0,
        forall|k: int| i - run <= k < i ==> s[k] == 96u8,
    ensures
        close_end(s, i, run, n) matches Some(e) ==> {
            &&& i <= e <= s.len()
            &&& e >= n
            &&& forall|k: int| e - n <= k < e ==> s[k] == 96u8
            &&& e == s.len() || s[e] != 96u8
        },
    decreases s.len() - i,
{
    if i < s.len() {
        if s[i] == 96u8 {
            lemma_close_some(s, i + 1, run + 1, n);
        } else if run == n {
        } else {
            lemma_close_some(s, i + 1, 0, n);
        }
    }
}

/// The closing scan, an exact run exists exactly when it finds one.
pub(crate) proof fn lemma_close_none(s: Seq<u8>, i: int, run: int, n: int)
    requires
        0 <= run <= i <= s.len(),
        n > 0,
        forall|k: int| i - run <= k < i ==> s[k] == 96u8,
        i - run == 0 || s[i - run - 1] != 96u8,
    ensures
        (close_end(s, i, run, n) is None) == !(exists|a: int|
            a >= i - run && #[trigger] exact_run(s, a, n)),
    decreases s.len() - i,
{
    if i >= s.len() {
        if run == n {
            assert(exact_run(s, i - n, n));
        } else {
            assert forall|a: int| a >= i - run implies !exact_run(s, a, n) by {
                if exact_run(s, a, n) {
                    assert(a + n <= i);
                    if a + n < i {
                        assert(s[a + n] == 96u8);
                    }
                    if a > i - run {
                        assert(s[a - 1] == 96u8);
                    }
                }
            }
        }
    } else if s[i] == 96u8 {
        lemma_close_none(s, i + 1, run + 1, n);
    } else if run == n {
        assert(exact_run(s, i - n, n));
    } else {
        lemma_close_none(s, i + 1, 0, n);
        assert forall|a: int| a >= i - run && exact_run(s, a, n) implies a >= i + 1 by {
            if a < i + 1 {
                if a == i {
                    assert(s[a] == 96u8);
                } else {
                    assert(a + n <= s.len());
                    if a > i - run {
                        assert(s[a - 1] == 96u8);
                    }
                    if a + n < i {
                        assert(s[a + n] == 96u8);
                    }
                    assert(a + n <= i);
                    assert(a == i - run);
                    assert(a + n == i);
                }
            }
        }
    }
}

pub(crate) open spec fn shift_opt(o: Option<int>, d: int) -> Option<int> {
    match o {
        Some(e) => Some(e + d),
        None => None,
    }
}

/// The scan reads from a suffix as it reads from the whole text.
pub(crate) proof fn lemma_close_shift(s: Seq<u8>, k: int, i: int, run: int, n: int)
    requires
        0 <= k <= s.len(),
        0 <= i,
    ensures
        close_end(s.skip(k), i, run, n) == shift_opt(close_end(s, k + i, run, n), -k),
    decreases s.len() - k - i,
{
    if i < s.len() - k {
        assert(s.skip(k)[i] == s[k + i]);
        if s[k + i] == 96u8 {
            lemma_close_shift(s, k, i + 1, run + 1, n);
        } else if run == n && n > 0 {
        } else {
            lemma_close_shift(s, k, i + 1, 0, n);
        }
    }
}

/// A scan closes at or after where it starts, and a close where it starts
/// is a run of exactly `n` just before.
pub(crate) proof fn lemma_close_ge(s: Seq<u8>, i: int, run: int, n: int)
    requires
        0 <= i,
    ensures
        close_end(s, i, run, n) matches Some(e) ==> e >= i,
        close_end(s, i, run, n) == Some(i) ==> run == n && n > 0,
    decreases s.len() - i,
{
    if i < s.len() {
        if s[i] == 96u8 {
            lemma_close_ge(s, i + 1, run + 1, n);
        } else if run == n && n > 0 {
        } else {
            lemma_close_ge(s, i + 1, 0, n);
        }
    }
}

/// Two texts that agree up to where one scan closes, and neither goes on
/// with a backtick there, close the same scan at the same place.
pub(crate) proof fn lemma_close_agree(u1: Seq<u8>, u2: Seq<u8>, k: int, r: int, n: int, m: int)
    requires
        0 <= k <= m,
        n > 0,
        close_end(u1, k, r, n) == Some(m),
        m <= u1.len(),
        m <= u2.len(),
        forall|j: int| k <= j < m ==> u1[j] == u2[j],
        m == u2.len() || u2[m] != 96u8,
    ensures
        close_end(u2, k, r, n) == Some(m),
    decreases m - k,
{
    lemma_close_ge(u1, k, r, n);
    if k < m {
        if u1[k] == 96u8 {
            lemma_close_agree(u1, u2, k + 1, r + 1, n, m);
        } else {
            lemma_close_agree(u1, u2, k + 1, 0, n, m);
        }
    }
}

// ---- the reading ----
/// ASCII punctuation: what a backslash escapes (CommonMark 2.4).
pub(crate) open spec fn is_punct(b: u8) -> bool {
    (33u8 <= b <= 47u8) || (58u8 <= b <= 64u8) || (91u8 <= b <= 96u8) || (123u8 <= b <= 126u8)
}

/// The bytes that open or close inline markup, link or HTML: `[ ] < > * ~`.
pub(crate) open spec fn is_marker(b: u8) -> bool {
    b == 91u8 || b == 93u8 || b == 60u8 || b == 62u8 || b == 42u8 || b == 126u8
}

/// The bytes the writer puts a backslash before: the markers and the backslash.
pub(crate) open spec fn is_special(b: u8) -> bool {
    b == 92u8 || is_marker(b)
}

/// The run of backticks a text starts with.
pub(crate) open spec fn bt_run(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 || s[0] != 96u8 {
        0
    } else {
        1 + bt_run(s.skip(1))
    }
}

pub(crate) proof fn lemma_bt_run(s: Seq<u8>)
    ensures
        0 <= bt_run(s) <= s.len(),
        forall|k: int| 0 <= k < bt_run(s) ==> s[k] == 96u8,
        bt_run(s) == s.len() || s[bt_run(s)] != 96u8,
        s.len() > 0 && s[0] == 96u8 ==> bt_run(s) >= 1,
    decreases s.len(),
{
    if s.len() > 0 && s[0] == 96u8 {
        lemma_bt_run(s.skip(1));
        assert forall|k: int| 0 <= k < bt_run(s) implies s[k] == 96u8 by {
            if k > 0 {
                assert(s.skip(1)[k - 1] == s[k]);
            }
        }
        if bt_run(s) < s.len() {
            assert(s.skip(1)[bt_run(s) - 1] == s[bt_run(s)]);
        }
    }
}

/// A backslash and the ASCII punctuation after it: one escape.
pub(crate) open spec fn is_esc(s: Seq<u8>) -> bool {
    s.len() >= 2 && s[0] == 92u8 && is_punct(s[1])
}

/// The length of the first token of `s`: an escape (two bytes), a code span
/// or a backtick run with no closing run (CommonMark 6.1), or one byte.
pub(crate) open spec fn tok_len(s: Seq<u8>) -> int {
    if is_esc(s) {
        2
    } else if s.len() > 0 && s[0] == 96u8 {
        match close_end(s, bt_run(s), 0, bt_run(s)) {
            Some(e) => e,
            None => bt_run(s),
        }
    } else {
        1
    }
}

/// The first token is a code span.
pub(crate) open spec fn is_code(s: Seq<u8>) -> bool {
    !is_esc(s) && s.len() > 0 && s[0] == 96u8 && close_end(s, bt_run(s), 0, bt_run(s)) is Some
}

proof fn lemma_tok_len(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        1 <= tok_len(s) <= s.len(),
{
    lemma_bt_run(s);
    if !is_esc(s) && s[0] == 96u8 {
        let n = bt_run(s);
        lemma_close_some(s, n, 0, n);
    }
}

#[verifier::decreases_by]
proof fn unesc_dec(s: Seq<u8>) {
    if s.len() > 0 {
        lemma_tok_len(s);
    }
}

#[verifier::decreases_by]
proof fn plain_dec(s: Seq<u8>, p: int) {
    if s.len() > 0 {
        lemma_tok_len(s);
    }
}

#[verifier::decreases_by]
proof fn lines_dec(s: Seq<u8>) {
    if s.len() > 0 {
        lemma_tok_len(s);
    }
}

/// The text with its backslash escapes removed, read as CommonMark reads it
/// (2.4, 6.1): a backslash before ASCII punctuation is dropped; a code
/// span, or a backtick run with no closing run, is kept as it is.
pub(crate) open spec fn unesc(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
    via unesc_dec
{
    if s.len() == 0 {
        Seq::empty()
    } else if is_esc(s) {
        seq![s[1]] + unesc(s.skip(2))
    } else {
        s.take(tok_len(s)) + unesc(s.skip(tok_len(s)))
    }
}

/// Byte `p` of `s` is plain text: no escape takes it and no code span holds it.
pub(crate) open spec fn plain_at(s: Seq<u8>, p: int) -> bool
    decreases s.len(),
    via plain_dec
{
    if s.len() == 0 || p < 0 {
        false
    } else if p < tok_len(s) {
        !is_esc(s) && !is_code(s)
    } else {
        plain_at(s.skip(tok_len(s)), p - tok_len(s))
    }
}

pub(crate) open spec fn no_break(s: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> s[k] != 10u8 && s[k] != 13u8
}

/// Every code span of `s` is on one line.
pub(crate) open spec fn lines_ok(s: Seq<u8>) -> bool
    decreases s.len(),
    via lines_dec
{
    if s.len() == 0 {
        true
    } else {
        (is_code(s) ==> no_break(s.take(tok_len(s)))) && lines_ok(s.skip(tok_len(s)))
    }
}

// ---- tokens ----
/// A byte that is neither a backslash nor a backtick is a token of its own.
proof fn lemma_plain_byte(s: Seq<u8>)
    requires
        s.len() > 0,
        s[0] != 92u8,
        s[0] != 96u8,
    ensures
        tok_len(s) == 1,
        !is_esc(s),
        !is_code(s),
        unesc(s) == seq![s[0]] + unesc(s.skip(1)),
        plain_at(s, 0),
        forall|p: int| p >= 1 ==> plain_at(s, p) == plain_at(s.skip(1), p - 1),
        lines_ok(s) == lines_ok(s.skip(1)),
{
    assert(s.take(1) =~= seq![s[0]]);
}

/// Bytes with no backslash and no backtick, read one at a time.
proof fn lemma_plain_bytes(q: Seq<u8>, r: Seq<u8>)
    requires
        forall|k: int| 0 <= k < q.len() ==> q[k] != 92u8 && q[k] != 96u8,
    ensures
        unesc(q + r) == q + unesc(r),
        lines_ok(q + r) == lines_ok(r),
        forall|p: int| 0 <= p < q.len() ==> plain_at(q + r, p),
        forall|p: int| p >= q.len() ==> plain_at(q + r, p) == plain_at(r, p - q.len()),
    decreases q.len(),
{
    if q.len() > 0 {
        let s = q + r;
        assert(s[0] == q[0]);
        lemma_plain_byte(s);
        assert(s.skip(1) =~= q.skip(1) + r);
        lemma_plain_bytes(q.skip(1), r);
        assert(q =~= seq![q[0]] + q.skip(1));
        assert(unesc(s) =~= q + unesc(r));
        assert forall|p: int| 0 <= p < q.len() implies plain_at(s, p) by {
            if p >= 1 {
                assert(q.skip(1)[p - 1] == q[p]);
            }
        }
        assert forall|p: int| p >= q.len() implies plain_at(s, p) == plain_at(r, p - q.len()) by {
            assert(plain_at(s, p) == plain_at(s.skip(1), p - 1));
        }
    } else {
        assert(q + r =~= r);
    }
}

/// A backslash and the punctuation after it: one token, the punctuation.
proof fn lemma_esc_pair(s: Seq<u8>)
    requires
        is_esc(s),
    ensures
        tok_len(s) == 2,
        !is_code(s),
        unesc(s) == seq![s[1]] + unesc(s.skip(2)),
        !plain_at(s, 0),
        !plain_at(s, 1),
        forall|p: int| p >= 2 ==> plain_at(s, p) == plain_at(s.skip(2), p - 2),
        lines_ok(s) == lines_ok(s.skip(2)),
{
}

/// `n` backticks.
pub(crate) open spec fn ticks(n: nat) -> Seq<u8> {
    Seq::new(n, |k: int| 96u8)
}

/// `n` backslash-escaped backticks.
pub(crate) open spec fn esc_run(n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        seq![]
    } else {
        seq![92u8, 96u8] + esc_run((n - 1) as nat)
    }
}

proof fn lemma_esc_run_shape(n: nat)
    ensures
        esc_run(n).len() == 2 * n,
        forall|k: int|
            0 <= k < 2 * n ==> esc_run(n)[k] == if k % 2 == 0 {
                92u8
            } else {
                96u8
            },
    decreases n,
{
    if n > 0 {
        lemma_esc_run_shape((n - 1) as nat);
        assert forall|k: int| 0 <= k < 2 * n implies esc_run(n)[k] == if k % 2 == 0 {
            92u8
        } else {
            96u8
        } by {
            if k >= 2 {
                assert(esc_run(n)[k] == esc_run((n - 1) as nat)[k - 2]);
            }
        }
    }
}

/// Escaped backticks are escapes, one after another.
proof fn lemma_esc_run(n: nat, t: Seq<u8>)
    ensures
        unesc(esc_run(n) + t) == ticks(n) + unesc(t),
        lines_ok(esc_run(n) + t) == lines_ok(t),
        forall|p: int| 0 <= p < 2 * n ==> !plain_at(esc_run(n) + t, p),
        forall|p: int| p >= 2 * n ==> plain_at(esc_run(n) + t, p) == plain_at(t, p - 2 * n),
    decreases n,
{
    if n == 0 {
        assert(esc_run(0) + t =~= t);
        assert(ticks(0) + unesc(t) =~= unesc(t));
    } else {
        let s = esc_run(n) + t;
        let m = (n - 1) as nat;
        lemma_esc_run_shape(n);
        assert(s[0] == 92u8 && s[1] == 96u8);
        assert(is_punct(96u8));
        lemma_esc_pair(s);
        assert(s.skip(2) =~= esc_run(m) + t);
        lemma_esc_run(m, t);
        assert(esc_run(m).len() == 2 * m) by {
            lemma_esc_run_shape(m);
        }
        assert(unesc(s) =~= ticks(n) + unesc(t));
    }
}

/// A run of backticks that no run closes is read as the text it is.
proof fn lemma_raw_run(s: Seq<u8>, n: int)
    requires
        1 <= n <= s.len(),
        forall|k: int| 0 <= k < n ==> s[k] == 96u8,
        s.len() == n || s[n] != 96u8,
        close_end(s.skip(n), 0, 0, n) is None,
    ensures
        tok_len(s) == n,
        !is_code(s),
        unesc(s) == s.take(n) + unesc(s.skip(n)),
        forall|p: int| 0 <= p < n ==> plain_at(s, p),
        forall|p: int| p >= n ==> plain_at(s, p) == plain_at(s.skip(n), p - n),
        lines_ok(s) == lines_ok(s.skip(n)),
{
    lemma_bt_run(s);
    assert(bt_run(s) == n);
    lemma_close_shift(s, n, 0, 0, n);
}

/// A code span is read as the text it is.
proof fn lemma_code_span(s: Seq<u8>, e: int)
    requires
        s.len() > 0,
        s[0] == 96u8,
        close_end(s, bt_run(s), 0, bt_run(s)) == Some(e),
    ensures
        tok_len(s) == e,
        is_code(s),
        1 <= e <= s.len(),
        unesc(s) == s.take(e) + unesc(s.skip(e)),
        forall|p: int| 0 <= p < e ==> !plain_at(s, p),
        forall|p: int| p >= e ==> plain_at(s, p) == plain_at(s.skip(e), p - e),
        lines_ok(s) == (no_break(s.take(e)) && lines_ok(s.skip(e))),
{
    lemma_tok_len(s);
}

// ---- words ----
/// Whether a character, as its UTF-8 bytes, is a word character: an ASCII
/// letter or digit, and no other character. CommonMark's flanking rule (6.2)
/// is about punctuation and white space, so a `_` between two characters it
/// does not name (`Ⓐ`, an alphabetic symbol) can open emphasis: only an ASCII
/// letter or digit is known to keep it intraword.
pub(crate) open spec fn is_word(c: Seq<u8>) -> bool {
    c.len() == 1 && c[0] < 0x80u8 && ascii_alnum(c[0])
}

/// A byte that starts a character (not a continuation byte).
pub(crate) open spec fn lead_byte(b: u8) -> bool {
    !vstd::utf8::is_continuation_byte(b)
}

/// The character that ends at `p` of `s` is a word character: a lead byte
/// at `a`, continuation bytes up to `p`, and the bytes between a word.
pub(crate) open spec fn word_before(s: Seq<u8>, p: int) -> bool {
    exists|a: int|
        0 <= a < p <= s.len() && #[trigger] lead_byte(s[a]) && a + lead_width(s[a]) == p && (forall|
            j: int,
        |
            a < j < p ==> !lead_byte(#[trigger] s[j])) && is_word(s.subrange(a, p))
}

/// The character that starts at `p` of `s` is a word character.
pub(crate) open spec fn word_after(s: Seq<u8>, p: int) -> bool {
    &&& 0 <= p < s.len()
    &&& lead_byte(s[p])
    &&& p + lead_width(s[p]) <= s.len()
    &&& forall|j: int| p < j < p + lead_width(s[p]) ==> !lead_byte(#[trigger] s[j])
    &&& is_word(s.subrange(p, p + lead_width(s[p])))
}

/// The CommonMark reading of `s` leaves byte `p` as text that could open or
/// close markup: a marker (`[ ] < > * ~`), or a `_` that is not between two
/// word characters (6.2: the flanking rules; modelled by this condition
/// alone).
pub(crate) open spec fn marker_bare(prev: bool, s: Seq<u8>, p: int) -> bool {
    is_marker(s[p]) || (s[p] == 95u8 && !((if p == 0 {
        prev
    } else {
        word_before(s, p)
    }) && word_after(s, p + 1)))
}

/// No marker of `s` is read as plain text: each is escaped or in a code span.
/// `prev` says whether a word character stands before `s`.
pub(crate) open spec fn nothing_bare(prev: bool, s: Seq<u8>) -> bool {
    forall|p: int| 0 <= p < s.len() && #[trigger] marker_bare(prev, s, p) ==> !plain_at(s, p)
}

// ---- the writer ----
pub(crate) open spec fn has_break(s: Seq<u8>) -> bool {
    !no_break(s)
}

/// How `markdown_text` treats the byte at the start of `x`, which follows a
/// word character when `prev`: 0 a backtick run, 1 an escape, 2 a character
/// copied.
pub(crate) open spec fn kind(prev: bool, x: Seq<u8>) -> int {
    if x[0] == 96u8 {
        0
    } else if is_special(x[0]) || (x[0] == 95u8 && !(prev && word_after(x, 1))) {
        1
    } else {
        2
    }
}

/// The bytes a copied character takes (all of them, for valid UTF-8).
pub(crate) open spec fn char_len(x: Seq<u8>) -> int {
    if lead_width(x[0]) <= x.len() {
        lead_width(x[0])
    } else {
        x.len() as int
    }
}

/// What a backtick run at the start of `x` takes: the run, and with it the
/// span it opens when that span is on one line.
pub(crate) open spec fn tick_len(x: Seq<u8>) -> int {
    let n = bt_run(x);
    match close_end(x, n, 0, n) {
        Some(e) => if has_break(x.subrange(n, e)) {
            n
        } else {
            e
        },
        None => n,
    }
}

/// Whether the backtick run at the start of `x` is written with a backslash
/// before each backtick.
pub(crate) open spec fn tick_escaped(x: Seq<u8>) -> bool {
    let n = bt_run(x);
    match close_end(x, n, 0, n) {
        Some(e) => has_break(x.subrange(n, e)),
        None => n == 1 && has_break(x.skip(1)),
    }
}

/// How many bytes of `x` the first step of the writer takes.
pub(crate) open spec fn step_len(prev: bool, x: Seq<u8>) -> int {
    if kind(prev, x) == 0 {
        tick_len(x)
    } else if kind(prev, x) == 1 {
        1
    } else {
        char_len(x)
    }
}

/// What the first step writes.
pub(crate) open spec fn step_piece(prev: bool, x: Seq<u8>) -> Seq<u8> {
    if kind(prev, x) == 0 {
        if tick_escaped(x) {
            esc_run(bt_run(x) as nat)
        } else {
            x.take(tick_len(x))
        }
    } else if kind(prev, x) == 1 {
        seq![92u8, x[0]]
    } else {
        x.take(char_len(x))
    }
}

/// Whether the character the first step consumed last is a word character.
pub(crate) open spec fn step_prev(prev: bool, x: Seq<u8>) -> bool {
    kind(prev, x) == 2 && is_word(x.take(char_len(x)))
}

proof fn lemma_step_len(prev: bool, x: Seq<u8>)
    requires
        x.len() > 0,
    ensures
        1 <= step_len(prev, x) <= x.len(),
{
    lemma_bt_run(x);
    if x[0] == 96u8 {
        let n = bt_run(x);
        lemma_close_some(x, n, 0, n);
        lemma_close_ge(x, n, 0, n);
    }
}

#[verifier::decreases_by]
proof fn md_dec(prev: bool, x: Seq<u8>) {
    if x.len() > 0 {
        lemma_step_len(prev, x);
    }
}

/// What `markdown_text` writes for `x`: one step at a time, each a token.
pub(crate) open spec fn md(prev: bool, x: Seq<u8>) -> Seq<u8>
    decreases x.len(),
    via md_dec
{
    if x.len() == 0 {
        seq![]
    } else {
        step_piece(prev, x) + md(step_prev(prev, x), x.skip(step_len(prev, x)))
    }
}

// ---- the writer's steps ----
pub(crate) proof fn lemma_bt_run_is(s: Seq<u8>, n: int)
    requires
        0 <= n <= s.len(),
        forall|k: int| 0 <= k < n ==> s[k] == 96u8,
        s.len() == n || s[n] != 96u8,
    ensures
        bt_run(s) == n,
{
    lemma_bt_run(s);
    let m = bt_run(s);
    if m < n {
        assert(s[m] == 96u8);
    }
    if m > n {
        assert(s[n] == 96u8);
    }
}

/// The character at the start of valid UTF-8: `lead_width` bytes, a lead byte
/// and continuation bytes.
proof fn lemma_char_bytes(x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
    ensures
        lead_byte(x[0]),
        lead_width(x[0]) <= x.len(),
        vstd::utf8::is_char_boundary(x, lead_width(x[0])),
        forall|j: int| 0 < j < lead_width(x[0]) ==> !lead_byte(#[trigger] x[j]),
{
    vstd::utf8::is_char_boundary_start_end_of_seq(x);
    vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(x, 0);
    lemma_char_end(x, 0);
    assert forall|j: int| 0 < j < lead_width(x[0]) implies !lead_byte(#[trigger] x[j]) by {
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(x, j);
        if vstd::utf8::is_char_boundary(x, j) {
            lemma_char_within(x, 0, j);
        }
    }
}

proof fn lemma_boundary_valid(x: Seq<u8>, k: int)
    requires
        vstd::utf8::valid_utf8(x),
        0 <= k <= x.len(),
        vstd::utf8::is_char_boundary(x, k),
    ensures
        vstd::utf8::valid_utf8(x.skip(k)),
{
    vstd::utf8::valid_utf8_split(x, k);
    assert(x[k..] =~= x.skip(k));
}

/// What the first step of the writer takes and writes, and how it ends.
proof fn lemma_step(prev: bool, x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
    ensures
        1 <= step_len(prev, x) <= x.len(),
        vstd::utf8::valid_utf8(x.skip(step_len(prev, x))),
        step_piece(prev, x).len() >= 1,
        step_piece(prev, x).last() == 96u8 ==> x[step_len(prev, x) - 1] == 96u8,
        x[step_len(prev, x) - 1] == 96u8 ==> step_len(prev, x) == x.len() || x[step_len(prev, x)]
            != 96u8,
        x[0] != 96u8 ==> step_piece(prev, x)[0] != 96u8,
{
    lemma_step_len(prev, x);
    lemma_bt_run(x);
    let k = step_len(prev, x);
    if x[0] == 96u8 {
        let n = bt_run(x);
        match close_end(x, n, 0, n) {
            Some(e) => {
                lemma_close_some(x, n, 0, n);
                lemma_close_ge(x, n, 0, n);
                lemma_ascii_char(x, e - 1);
                lemma_ascii_char(x, n - 1);
                assert(x[e - 1] == 96u8);
            },
            None => {
                lemma_ascii_char(x, n - 1);
            },
        }
        lemma_boundary_valid(x, k);
        if tick_escaped(x) {
            let m = bt_run(x) as nat;
            lemma_esc_run_shape(m);
            assert(step_piece(prev, x).last() == 96u8);
        }
    } else if kind(prev, x) == 1 {
        lemma_ascii_char(x, 0);
        lemma_boundary_valid(x, 1);
    } else {
        lemma_char_bytes(x);
        lemma_boundary_valid(x, k);
        assert(step_piece(prev, x).len() >= 1);
    }
}

/// A text with none of the writer's first bytes: the first byte of the
/// writer's text is not a backtick when the text's is not.
proof fn lemma_md_first(prev: bool, x: Seq<u8>)
    requires
        x.len() > 0,
        x[0] != 96u8,
    ensures
        md(prev, x).len() > 0,
        md(prev, x)[0] != 96u8,
{
    lemma_step_len(prev, x);
    let p = step_piece(prev, x);
    assert(p.len() >= 1);
    assert(p[0] != 96u8);
}

/// An exact run of the two texts together is one of them: the first, or the
/// second where it stands, when the first does not end in the backticks the
/// second begins with.
proof fn lemma_exact_concat(a: Seq<u8>, b: Seq<u8>, i: int, n: int)
    requires
        exact_run(a + b, i, n),
        a.len() == 0 || b.len() == 0 || a.last() != 96u8 || b[0] != 96u8,
    ensures
        exact_run(a, i, n) || (i >= a.len() && exact_run(b, i - a.len(), n)),
{
    let s = a + b;
    if i < a.len() {
        if i + n > a.len() {
            assert(s[a.len() - 1] == 96u8);
            assert(s[a.len() as int] == 96u8);
        } else {
            assert forall|k: int| i <= k < i + n implies a[k] == 96u8 by {
                assert(s[k] == a[k]);
            }
            if i > 0 {
                assert(s[i - 1] == a[i - 1]);
            }
            if i + n < a.len() {
                assert(s[i + n] == a[i + n]);
            } else {
                assert(i + n == a.len());
                if b.len() > 0 {
                    assert(s[a.len() as int] == b[0]);
                }
            }
            assert(exact_run(a, i, n));
        }
    } else {
        let j = i - a.len();
        assert forall|k: int| j <= k < j + n implies b[k] == 96u8 by {
            assert(s[a.len() + k] == b[k]);
        }
        if j > 0 {
            assert(s[i - 1] == b[j - 1]);
        }
        if j + n < b.len() {
            assert(s[i + n] == b[j + n]);
        }
        assert(exact_run(b, j, n));
    }
}

/// The rest of a text after a step has no run of exactly `n` backticks if
/// the text has none, and no line break if the text has none.
proof fn lemma_rest_runs(prev: bool, x: Seq<u8>, n: int)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
        n >= 1,
        !exists|a: int| #[trigger] exact_run(x, a, n),
        n >= 2 || !has_break(x),
    ensures
        !exists|a: int| #[trigger] exact_run(x.skip(step_len(prev, x)), a, n),
        n >= 2 || !has_break(x.skip(step_len(prev, x))),
{
    lemma_step(prev, x);
    let k = step_len(prev, x);
    let xr = x.skip(k);
    assert forall|b: int| !exact_run(xr, b, n) by {
        if exact_run(xr, b, n) {
            assert forall|j: int| b + k <= j < b + k + n implies x[j] == 96u8 by {
                assert(xr[j - k] == x[j]);
            }
            if b > 0 {
                assert(xr[b - 1] == x[b + k - 1]);
            } else {
                assert(xr[0] == 96u8);
                assert(x[k] == 96u8);
            }
            if b + n < xr.len() {
                assert(xr[b + n] == x[b + k + n]);
            }
            assert(exact_run(x, b + k, n));
        }
    }
    assert(n >= 2 || !has_break(xr)) by {
        if n < 2 && has_break(xr) {
            let j = choose|j: int| 0 <= j < xr.len() && (xr[j] == 10u8 || xr[j] == 13u8);
            assert(x[k + j] == xr[j]);
        }
    }
}

/// What a step writes has no run of exactly `n` backticks, if the text has
/// none, and no line break if it has none.
proof fn lemma_piece_runs(prev: bool, x: Seq<u8>, n: int, a: int)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
        n >= 1,
        !exists|a: int| #[trigger] exact_run(x, a, n),
        n >= 2 || !has_break(x),
    ensures
        !exact_run(step_piece(prev, x), a, n),
{
    lemma_step(prev, x);
    let p = step_piece(prev, x);
    lemma_bt_run(x);
    if exact_run(p, a, n) {
        if kind(prev, x) == 0 {
            let n0 = bt_run(x);
            match close_end(x, n0, 0, n0) {
                Some(e) => {
                    lemma_close_some(x, n0, 0, n0);
                    if has_break(x.subrange(n0, e)) {
                        let j = choose|j: int|
                            0 <= j < e - n0 && (x.subrange(n0, e)[j] == 10u8 || x.subrange(n0, e)[j]
                                == 13u8);
                        assert(x[n0 + j] == x.subrange(n0, e)[j]);
                        lemma_esc_run_shape(n0 as nat);
                        assert(n >= 2);
                        assert(p[a] == 96u8 && p[a + 1] == 96u8);
                    } else {
                        assert forall|j: int| 0 <= j < e implies p[j] == x[j] by {}
                        if a + n < e {
                            assert(p[a + n] == x[a + n]);
                        }
                        if a > 0 {
                            assert(p[a - 1] == x[a - 1]);
                        }
                        assert(exact_run(x, a, n));
                    }
                },
                None => {
                    if tick_escaped(x) {
                        let j = choose|j: int|
                            0 <= j < x.skip(1).len() && (x.skip(1)[j] == 10u8 || x.skip(1)[j]
                                == 13u8);
                        assert(x[1 + j] == x.skip(1)[j]);
                        lemma_esc_run_shape(1);
                        assert(n >= 2);
                        assert(p[a] == 96u8 && p[a + 1] == 96u8);
                    } else {
                        // the run itself: exact in the text
                        assert(p =~= x.take(n0));
                        assert(a == 0) by {
                            if a > 0 {
                                assert(p[a - 1] == 96u8);
                            }
                        }
                        assert(a + n == n0) by {
                            if a + n < n0 {
                                assert(p[a + n] == 96u8);
                            }
                        }
                        assert(exact_run(x, 0, n));
                    }
                },
            }
        } else if kind(prev, x) == 1 {
            assert(p[a] == 96u8);
            assert(is_special(x[0]) || x[0] == 95u8);
        } else {
            lemma_char_bytes(x);
            assert(p[a] == 96u8);
            if a == 0 {
                assert(p[0] == x[0]);
            } else {
                assert(p[a] == x[a]);
                assert(!lead_byte(#[trigger] x[a]));
                assert(vstd::utf8::is_continuation_byte(x[a]));
            }
        }
    }
}

/// No run of exactly `n` backticks in the text, none in what is written for
/// it, except the single backticks of the escapes written for a text that
/// has a line break.
proof fn lemma_md_runs(prev: bool, x: Seq<u8>, n: int)
    requires
        vstd::utf8::valid_utf8(x),
        n >= 1,
        !exists|a: int| #[trigger] exact_run(x, a, n),
        n >= 2 || !has_break(x),
    ensures
        !exists|a: int| #[trigger] exact_run(md(prev, x), a, n),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(md(prev, x) =~= seq![]);
    } else {
        lemma_step(prev, x);
        let k = step_len(prev, x);
        let p = step_piece(prev, x);
        let xr = x.skip(k);
        let t = md(step_prev(prev, x), xr);
        assert(md(prev, x) == p + t);
        lemma_rest_runs(prev, x, n);
        lemma_md_runs(step_prev(prev, x), xr, n);
        if xr.len() > 0 && p.last() == 96u8 {
            assert(xr[0] != 96u8);
        }
        if xr.len() > 0 && xr[0] != 96u8 {
            lemma_md_first(step_prev(prev, x), xr);
        }
        assert forall|a: int| !exact_run(p + t, a, n) by {
            if exact_run(p + t, a, n) {
                lemma_exact_concat(p, t, a, n);
                lemma_piece_runs(prev, x, n, a);
            }
        }
    }
}

/// A marker read bare after a written piece is one the rest's reading calls
/// bare too, when the rest's word before it is the piece's last character.
proof fn lemma_shift(prev: bool, prev2: bool, a: Seq<u8>, t2: Seq<u8>, p: int)
    requires
        a.len() >= 1,
        a.len() <= p < a.len() + t2.len(),
        prev2 ==> word_before(a + t2, a.len() as int),
        marker_bare(prev, a + t2, p),
    ensures
        marker_bare(prev2, t2, p - a.len()),
{
    let s = a + t2;
    let q = p - a.len();
    assert(s[p] == t2[q]);
    if !is_marker(s[p]) {
        if (if q == 0 {
            prev2
        } else {
            word_before(t2, q)
        }) && word_after(t2, q + 1) {
            let before = if q == 0 {
                prev2
            } else {
                word_before(t2, q)
            };
            assert(word_after(s, p + 1)) by {
                let lw = lead_width(t2[q + 1]);
                assert(s[p + 1] == t2[q + 1]);
                assert forall|j: int| p + 1 < j < p + 1 + lw implies !lead_byte(
                    #[trigger] s[j],
                ) by {
                    assert(s[j] == t2[j - a.len()]);
                }
                assert(s.subrange(p + 1, p + 1 + lw) =~= t2.subrange(q + 1, q + 1 + lw));
            }
            assert(word_before(s, p)) by {
                if q == 0 {
                } else {
                    let w = choose|w: int|
                        0 <= w < q <= t2.len() && #[trigger] lead_byte(t2[w]) && w + lead_width(
                            t2[w],
                        ) == q && (forall|j: int| w < j < q ==> !lead_byte(#[trigger] t2[j]))
                            && is_word(t2.subrange(w, q));
                    let aw = w + a.len();
                    assert(s[aw] == t2[w]);
                    assert forall|j: int| aw < j < p implies !lead_byte(#[trigger] s[j]) by {
                        assert(s[j] == t2[j - a.len()]);
                    }
                    assert(s.subrange(aw, p) =~= t2.subrange(w, q));
                    assert(lead_byte(s[aw]) && aw + lead_width(s[aw]) == p);
                }
            }
        }
    }
}

/// A word character after a `_`: the first step of the rest copies it.
proof fn lemma_word_copied(prev: bool, y: Seq<u8>)
    requires
        word_after(y, 0),
    ensures
        kind(prev, y) == 2,
        char_len(y) == lead_width(y[0]),
        md(prev, y).len() >= lead_width(y[0]),
        md(prev, y).take(lead_width(y[0])) == y.take(lead_width(y[0])),
{
    let lw = lead_width(y[0]);
    let c = y.subrange(0, lw);
    assert(c =~= y.take(lw));
    if lw == 1 {
        assert(y[0] < 0x80u8);
        assert(c.len() == 1);
        assert(ascii_alnum(y[0]));
    } else {
        assert(y[0] >= 0x80u8);
    }
    assert(y.len() > 0);
    assert(md(prev, y) == step_piece(prev, y) + md(step_prev(prev, y), y.skip(step_len(prev, y))))
        by {
        lemma_step_len(prev, y);
    }
}

/// The proved facts about what is written for a text.
pub(crate) open spec fn md_ok(prev: bool, x: Seq<u8>) -> bool {
    &&& unesc(md(prev, x)) == x
    &&& lines_ok(md(prev, x))
    &&& nothing_bare(prev, md(prev, x))
}

/// What is written for the rest of the text, read back (the induction
/// hypothesis of every case).
pub(crate) open spec fn rest_ok(prev: bool, x: Seq<u8>) -> bool {
    md_ok(step_prev(prev, x), x.skip(step_len(prev, x)))
}

proof fn lemma_unfold(prev: bool, x: Seq<u8>)
    requires
        x.len() > 0,
    ensures
        md(prev, x) == step_piece(prev, x) + md(step_prev(prev, x), x.skip(step_len(prev, x))),
{
    lemma_step_len(prev, x);
}

/// A character copied.
proof fn lemma_md_copy(prev: bool, x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
        kind(prev, x) == 2,
        rest_ok(prev, x),
    ensures
        md_ok(prev, x),
{
    lemma_unfold(prev, x);
    lemma_step(prev, x);
    let k = step_len(prev, x);
    let p = step_piece(prev, x);
    let prev2 = step_prev(prev, x);
    let xr = x.skip(k);
    let t = md(prev2, xr);
    let s = p + t;
    lemma_char_bytes(x);
    assert(k == lead_width(x[0]));
    assert(p =~= x.take(k));
    assert forall|j: int| 0 <= j < p.len() implies p[j] != 92u8 && p[j] != 96u8 by {
        if j > 0 {
            assert(p[j] == x[j]);
            assert(vstd::utf8::is_continuation_byte(x[j]));
        }
    }
    lemma_plain_bytes(p, t);
    assert(x =~= x.take(k) + xr);
    assert(unesc(s) =~= x);
    assert forall|q: int| 0 <= q < s.len() && #[trigger] marker_bare(prev, s, q) implies !plain_at(
        s,
        q,
    ) by {
        if q < k {
            assert(s[q] == x[q]);
            if q >= 1 {
                assert(vstd::utf8::is_continuation_byte(x[q]));
            } else {
                assert(!is_special(x[0]));
                if x[0] == 95u8 {
                    assert(prev && word_after(x, 1));
                    assert(k == 1);
                    assert(word_after(xr, 0)) by {
                        let lw = lead_width(x[1]);
                        assert(xr[0] == x[1]);
                        assert forall|j: int| 0 < j < lw implies !lead_byte(#[trigger] xr[j]) by {
                            assert(xr[j] == x[1 + j]);
                        }
                        assert(xr.subrange(0, lw) =~= x.subrange(1, 1 + lw));
                    }
                    lemma_word_copied(prev2, xr);
                    assert(word_after(s, 1)) by {
                        let lw = lead_width(xr[0]);
                        assert(s[1] == xr[0]);
                        assert(t.take(lw) == xr.take(lw));
                        assert forall|j: int| 1 < j < 1 + lw implies !lead_byte(
                            #[trigger] s[j],
                        ) by {
                            assert(s[j] == t[j - 1]);
                            assert(t[j - 1] == xr[j - 1]);
                        }
                        assert(s.subrange(1, 1 + lw) =~= x.subrange(1, 1 + lw));
                        assert(s.subrange(1, 1 + lw) =~= xr.take(lw));
                    }
                }
            }
        } else {
            assert(prev2 ==> word_before(s, k)) by {
                if prev2 {
                    assert(is_word(x.take(k)));
                    assert(lead_byte(s[0]) && 0 + lead_width(s[0]) == k);
                    assert forall|j: int| 0 < j < k implies !lead_byte(#[trigger] s[j]) by {
                        assert(s[j] == x[j]);
                    }
                    assert(s.subrange(0, k) =~= x.take(k));
                }
            }
            lemma_shift(prev, prev2, p, t, q);
        }
    }
}

/// An escape: a backslash before a marker, a backslash or an underscore.
proof fn lemma_md_escape(prev: bool, x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
        kind(prev, x) == 1,
        rest_ok(prev, x),
    ensures
        md_ok(prev, x),
{
    lemma_unfold(prev, x);
    lemma_step(prev, x);
    let k = step_len(prev, x);
    let p = step_piece(prev, x);
    let prev2 = step_prev(prev, x);
    let xr = x.skip(k);
    let t = md(prev2, xr);
    let s = p + t;
    assert(k == 1);
    assert(p =~= seq![92u8, x[0]]);
    assert(is_punct(x[0]));
    assert(s[0] == 92u8 && s[1] == x[0]);
    lemma_esc_pair(s);
    assert(s.skip(2) =~= t);
    assert(x =~= seq![x[0]] + xr);
    assert(unesc(s) =~= x);
    assert forall|q: int| 0 <= q < s.len() && #[trigger] marker_bare(prev, s, q) implies !plain_at(
        s,
        q,
    ) by {
        if q >= 2 {
            lemma_shift(prev, prev2, p, t, q);
        }
    }
}

/// A backtick run written with a backslash before each backtick.
proof fn lemma_md_ticks_escaped(prev: bool, x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
        kind(prev, x) == 0,
        tick_escaped(x),
        rest_ok(prev, x),
    ensures
        md_ok(prev, x),
{
    lemma_unfold(prev, x);
    lemma_step(prev, x);
    lemma_bt_run(x);
    let k = step_len(prev, x);
    let p = step_piece(prev, x);
    let prev2 = step_prev(prev, x);
    let xr = x.skip(k);
    let t = md(prev2, xr);
    let s = p + t;
    let n = bt_run(x);
    assert(n >= 1);
    match close_end(x, n, 0, n) {
        Some(e) => {
            lemma_close_some(x, n, 0, n);
        },
        None => {},
    }
    assert(k == n);
    assert(p == esc_run(n as nat));
    assert(x.take(n) =~= ticks(n as nat));
    assert(x =~= x.take(n) + xr);
    lemma_esc_run(n as nat, t);
    lemma_esc_run_shape(n as nat);
    assert(unesc(s) =~= x);
    assert forall|q: int| 0 <= q < s.len() && #[trigger] marker_bare(prev, s, q) implies !plain_at(
        s,
        q,
    ) by {
        if q >= 2 * n {
            lemma_shift(prev, prev2, p, t, q);
        }
    }
}

/// A code span on one line, kept as it is.
proof fn lemma_md_kept(prev: bool, x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
        kind(prev, x) == 0,
        !tick_escaped(x),
        close_end(x, bt_run(x), 0, bt_run(x)) is Some,
        rest_ok(prev, x),
    ensures
        md_ok(prev, x),
{
    lemma_unfold(prev, x);
    lemma_step(prev, x);
    lemma_bt_run(x);
    let k = step_len(prev, x);
    let p = step_piece(prev, x);
    let prev2 = step_prev(prev, x);
    let xr = x.skip(k);
    let t = md(prev2, xr);
    let s = p + t;
    let n = bt_run(x);
    let e = close_end(x, n, 0, n)->Some_0;
    lemma_close_some(x, n, 0, n);
    lemma_close_ge(x, n, 0, n);
    assert(e > n);
    assert(k == e);
    assert(p =~= x.take(e));
    if xr.len() > 0 {
        assert(xr[0] == x[e]);
        lemma_md_first(prev2, xr);
    }
    assert(s.len() == e || s[e as int] != 96u8) by {
        if s.len() > e {
            assert(s[e as int] == t[0]);
        }
    }
    assert(x[n as int] != 96u8);
    assert forall|j: int| n <= j < e implies x[j] == s[j] by {}
    lemma_close_agree(x, s, n, 0, n, e);
    assert forall|j: int| 0 <= j < n implies s[j] == 96u8 by {}
    lemma_bt_run_is(s, n);
    lemma_code_span(s, e);
    assert(s.take(e) =~= x.take(e));
    assert(s.skip(e) =~= t);
    assert(x =~= x.take(e) + xr);
    assert(unesc(s) =~= x);
    assert(no_break(s.take(e))) by {
        assert forall|j: int| 0 <= j < e implies s.take(e)[j] != 10u8 && s.take(e)[j] != 13u8 by {
            if j >= n {
                assert(x.subrange(n, e)[j - n] == x[j]);
            }
        }
    }
    assert forall|q: int| 0 <= q < s.len() && #[trigger] marker_bare(prev, s, q) implies !plain_at(
        s,
        q,
    ) by {
        if q >= e {
            lemma_shift(prev, prev2, p, t, q);
        }
    }
}

/// A backtick run no run closes, written as it is.
proof fn lemma_md_raw(prev: bool, x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
        x.len() > 0,
        kind(prev, x) == 0,
        !tick_escaped(x),
        close_end(x, bt_run(x), 0, bt_run(x)) is None,
        rest_ok(prev, x),
    ensures
        md_ok(prev, x),
{
    lemma_unfold(prev, x);
    lemma_step(prev, x);
    lemma_bt_run(x);
    let k = step_len(prev, x);
    let p = step_piece(prev, x);
    let prev2 = step_prev(prev, x);
    let xr = x.skip(k);
    let t = md(prev2, xr);
    let s = p + t;
    let n = bt_run(x);
    assert(k == n);
    assert(p =~= x.take(n));
    assert(x =~= x.take(n) + xr);
    assert(xr.len() == 0 || xr[0] != 96u8);
    lemma_close_shift(x, n, 0, 0, n);
    assert(close_end(xr, 0, 0, n) is None);
    lemma_close_none(xr, 0, 0, n);
    assert(n >= 2 || !has_break(xr));
    lemma_md_runs(prev2, xr, n);
    lemma_close_none(t, 0, 0, n);
    if xr.len() > 0 {
        lemma_md_first(prev2, xr);
    }
    assert(s.skip(n) =~= t);
    assert forall|j: int| 0 <= j < n implies s[j] == 96u8 by {}
    assert(s.len() == n || s[n as int] != 96u8) by {
        if s.len() > n {
            assert(s[n as int] == t[0]);
        }
    }
    lemma_raw_run(s, n);
    assert(s.take(n) =~= x.take(n));
    assert(unesc(s) =~= x);
    assert forall|q: int| 0 <= q < s.len() && #[trigger] marker_bare(prev, s, q) implies !plain_at(
        s,
        q,
    ) by {
        if q >= n {
            lemma_shift(prev, prev2, p, t, q);
        }
    }
}

/// What `markdown_text` writes reads back as the text, with its code spans
/// on one line and no marker bare.
pub(crate) proof fn lemma_md(prev: bool, x: Seq<u8>)
    requires
        vstd::utf8::valid_utf8(x),
    ensures
        md_ok(prev, x),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(md(prev, x) =~= seq![]);
        assert(unesc(seq![]) =~= x);
    } else {
        lemma_step(prev, x);
        lemma_md(step_prev(prev, x), x.skip(step_len(prev, x)));
        if kind(prev, x) == 2 {
            lemma_md_copy(prev, x);
        } else if kind(prev, x) == 1 {
            lemma_md_escape(prev, x);
        } else if tick_escaped(x) {
            lemma_md_ticks_escaped(prev, x);
        } else {
            lemma_bt_run(x);
            let n = bt_run(x);
            lemma_close_some(x, n, 0, n);
            if close_end(x, n, 0, n) is Some {
                lemma_md_kept(prev, x);
            } else {
                lemma_md_raw(prev, x);
            }
        }
    }
}

proof fn lemma_esc_run_push(m: nat)
    ensures
        esc_run(m + 1) == esc_run(m) + seq![92u8, 96u8],
    decreases m,
{
    if m > 0 {
        lemma_esc_run_push((m - 1) as nat);
        assert(esc_run(m + 1) =~= seq![92u8, 96u8] + esc_run(m)) by {}
        assert(esc_run(m + 1) =~= esc_run(m) + seq![92u8, 96u8]);
    } else {
        assert(esc_run(0) == seq![]);
        assert(esc_run(1) =~= seq![92u8, 96u8]);
    }
}

} // verus!
