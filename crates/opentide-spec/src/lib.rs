//! The ghost specifications and lemmas opentide's Verus proofs share (#2588,
//! `.agents/skills/verus/SKILL.md`): the UTF-8 and UTF-16 lengths of text as
//! a `Seq<char>` (what a byte offset and an LSP column count), splices (an
//! edit: a range replaced by new text), sorted disjoint spans, where a
//! nested block comment ends as Elasticsearch's lexer reads it, where a
//! UTF-8 character ends, the value of decimal digits, and edits applied
//! right to left (`applied`, `cut_from`, #2619).
//!
//! Ghost code only: a normal build erases the whole crate, so depending on it
//! costs a build nothing but `vstd`. A proof in any crate states its contract
//! in these terms (`utf16_len(s.take(i))` is the column of char `i`), so that
//! two crates' contracts about one text compose. It sits below every other
//! crate (`xtask/layers.toml`): a parser's proof uses it without depending on
//! `opentide-core`.
//!
//! Positions: `pos_of` is the (line, UTF-16 column) after a text, the
//! reference scan every converter is proved against (#2604), and
//! `chars_within` the chars a byte offset covers; the lemmas tie a text's
//! UTF-8 bytes (`vstd::utf8::encode_utf8`) to its chars.

// `Arc`'s allocator parameter, which `std_specs` must name; a proof run's compiler only.
#![cfg_attr(verus_keep_ghost, feature(allocator_ext))]

pub mod std_specs;
mod work;
pub use work::*;

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_scalar, encode_utf8, is_char_boundary, is_continuation_byte};

/// One edit of a text: `[start, end)` replaced by `insert` (`--fix`'s edits
/// as byte ranges, #2619).
#[verus_verify]
pub struct SpliceEdit<T> {
    /// The first element replaced.
    pub start: int,
    /// One past the last element replaced.
    pub end: int,
    /// What takes its place.
    pub insert: Seq<T>,
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The UTF-8 length of `c`, as [`char::len_utf8`] counts it.
pub open spec fn char_utf8_len(c: char) -> nat {
    let v = c as u32;
    if v < 0x80 {
        1
    } else if v < 0x800 {
        2
    } else if v < 0x1_0000 {
        3
    } else {
        4
    }
}

/// The UTF-16 length of `c`, as [`char::len_utf16`] counts it.
pub open spec fn char_utf16_len(c: char) -> nat {
    if (c as u32) < 0x1_0000 {
        1
    } else {
        2
    }
}

/// The UTF-8 length of `s`: the byte offset of its end.
pub open spec fn utf8_len(s: Seq<char>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        utf8_len(s.drop_last()) + char_utf8_len(s.last())
    }
}

/// The UTF-16 length of `s`: the LSP column of its end on one line.
pub open spec fn utf16_len(s: Seq<char>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        utf16_len(s.drop_last()) + char_utf16_len(s.last())
    }
}

/// A char is one to four UTF-8 bytes, one or two UTF-16 units, and never
/// more units than bytes.
pub proof fn lemma_char_lengths(c: char)
    ensures
        1 <= char_utf16_len(c) <= char_utf8_len(c) <= 4,
        char_utf16_len(c) <= 2,
{
}

/// The UTF-8 length of a concatenation is the sum of the lengths.
pub proof fn lemma_utf8_len_concat(a: Seq<char>, b: Seq<char>)
    ensures
        utf8_len(a + b) == utf8_len(a) + utf8_len(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_utf8_len_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// The UTF-16 length of a concatenation is the sum of the lengths.
pub proof fn lemma_utf16_len_concat(a: Seq<char>, b: Seq<char>)
    ensures
        utf16_len(a + b) == utf16_len(a) + utf16_len(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_utf16_len_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// The text bound (#2713, #843): a text of `len` bytes is within it when
/// `len < u32::MAX`. Every offset into such a text (`0..=len`) is a `u32`
/// below `u32::MAX`, so a rowan `TextSize` or an LSP `u32` offset made from
/// it is exact, never clamped or wrapped; the lexers' and position kernels'
/// "text under 4 GiB" preconditions are this. `opentide_core::text_bound`
/// is the one exec check that decides it, at every edge text enters.
pub open spec fn text_within_bound(len: nat) -> bool {
    len < u32::MAX
}

/// Every offset into a text within the bound is exact as a `u32`.
pub proof fn lemma_offsets_exact(len: nat, offset: nat)
    requires
        text_within_bound(len),
        offset <= len,
    ensures
        offset < u32::MAX,
{
}

/// Text has at least one UTF-16 unit per char, no more units than bytes, and
/// at most four bytes per char.
pub proof fn lemma_lengths_bounded(s: Seq<char>)
    ensures
        s.len() <= utf16_len(s) <= utf8_len(s) <= 4 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_lengths_bounded(s.drop_last());
        lemma_char_lengths(s.last());
    }
}

/// A longer prefix is never shorter, in bytes or in UTF-16 units: offsets are
/// monotonic in the char index.
pub proof fn lemma_prefix_monotonic(s: Seq<char>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        utf8_len(s.take(i)) <= utf8_len(s.take(j)),
        utf16_len(s.take(i)) <= utf16_len(s.take(j)),
{
    assert(s.take(j) =~= s.take(i) + s.subrange(i, j));
    lemma_utf8_len_concat(s.take(i), s.subrange(i, j));
    lemma_utf16_len_concat(s.take(i), s.subrange(i, j));
}

/// `s` with `s[start..end]` replaced by `insert`: an edit.
pub open spec fn splice<T>(s: Seq<T>, start: int, end: int, insert: Seq<T>) -> Seq<T>
    recommends
        0 <= start <= end <= s.len(),
{
    s.take(start) + insert + s.skip(end)
}

/// A splice's length, and its undo: splicing the replaced range back over
/// the inserted text gives the original.
pub proof fn lemma_splice_undo<T>(s: Seq<T>, start: int, end: int, insert: Seq<T>)
    requires
        0 <= start <= end <= s.len(),
    ensures
        splice(s, start, end, insert).len() == s.len() - (end - start) + insert.len(),
        splice(splice(s, start, end, insert), start, start + insert.len(), s.subrange(start, end))
            == s,
{
    let t = splice(s, start, end, insert);
    assert(t.take(start) =~= s.take(start));
    assert(t.skip(start + insert.len()) =~= s.skip(end));
    assert(splice(t, start, start + insert.len(), s.subrange(start, end)) =~= s);
}

/// One reading of a block comment's text, as Elasticsearch's ANTLR lexer
/// explores it: a nesting depth, and a phase (`0` plain text, `1` a `*` just
/// seen, `2` a `/` just seen). Depths are unbounded here.
pub type CommentReading = (int, u8);

/// `next` with `r` added, unless a reading of higher preference holds it.
pub open spec fn push_reading(next: Seq<CommentReading>, r: CommentReading) -> Seq<CommentReading> {
    if next.contains(r) {
        next
    } else {
        next.push(r)
    }
}

/// The readings after byte `c`, from reading `k` of `readings` on, in order
/// of preference (close, then open a nested comment, then plain text), and
/// whether one of them closed the outermost comment. The first to close
/// drops the readings of lower preference.
pub open spec fn comment_step(
    readings: Seq<CommentReading>,
    c: u8,
    k: int,
    next: Seq<CommentReading>,
) -> (Seq<CommentReading>, bool)
    decreases readings.len() - k,
{
    if k < 0 || k >= readings.len() {
        (next, false)
    } else {
        let (depth, phase) = readings[k];
        if phase == 0u8 {
            let half = if c == 42u8 {
                push_reading(next, (depth, 1u8))
            } else if c == 47u8 {
                push_reading(next, (depth, 2u8))
            } else {
                next
            };
            comment_step(readings, c, k + 1, push_reading(half, (depth, 0u8)))
        } else if phase == 1u8 && c == 47u8 {
            if depth == 1 {
                (next, true)
            } else {
                comment_step(readings, c, k + 1, push_reading(next, (depth - 1, 0u8)))
            }
        } else if phase == 2u8 && c == 42u8 {
            comment_step(readings, c, k + 1, push_reading(next, (depth + 1, 0u8)))
        } else {
            comment_step(readings, c, k + 1, next)
        }
    }
}

/// The comment's end read from byte `pos` on, with `readings` alive and
/// `best` the end found so far: each close records its end, and the readings
/// of higher preference read on for a longer comment.
pub open spec fn comment_run(
    bytes: Seq<u8>,
    pos: int,
    readings: Seq<CommentReading>,
    best: Option<int>,
) -> Option<int>
    decreases bytes.len() - pos,
{
    if pos < 0 || pos >= bytes.len() || readings.len() == 0 {
        best
    } else {
        let (next, closed) = comment_step(readings, bytes[pos], 0, Seq::empty());
        comment_run(
            bytes,
            pos + 1,
            next,
            if closed {
                Some(pos + 1)
            } else {
                best
            },
        )
    }
}

/// Where Elasticsearch's lexer ends the block comment that opens (`/*`) at
/// `start`: the rule `'/*' (BLOCK_COMMENT | .)*? '*/'` read as ANTLR reads
/// it, with no bound on the depth, the number of readings or the work
/// (#2667). `None` when no reading closes it.
///
/// Not the count of `/*` and `*/`: `/* x /* y */ b` is a comment up to its
/// `*/` (the reading that took the inner `/*` as text closes there), where a
/// count leaves it open; ANTLR's own lexer agrees (the EQL lexer's tests).
pub open spec fn comment_end(bytes: Seq<u8>, start: int) -> Option<int> {
    comment_run(bytes, start + 2, seq![(1int, 0u8)], None)
}

/// Spans `[start, end)` in order, none overlapping the next.
pub open spec fn sorted_disjoint(spans: Seq<(nat, nat)>) -> bool {
    &&& forall|i: int| 0 <= i < spans.len() ==> #[trigger] spans[i].0 <= spans[i].1
    &&& forall|i: int, j: int|
        0 <= i < j < spans.len() ==> #[trigger] spans[i].1 <= #[trigger] spans[j].0
}

/// Each span well formed and ending where the next may start is enough:
/// sorted and disjoint follow for every pair.
pub proof fn lemma_sorted_disjoint_from_neighbours(spans: Seq<(nat, nat)>)
    requires
        forall|i: int| 0 <= i < spans.len() ==> #[trigger] spans[i].0 <= spans[i].1,
        forall|i: int| 0 <= i < spans.len() - 1 ==> #[trigger] spans[i].1 <= spans[i + 1].0,
    ensures
        sorted_disjoint(spans),
    decreases spans.len(),
{
    if spans.len() > 0 {
        let init = spans.drop_last();
        assert forall|i: int| 0 <= i < init.len() - 1 implies #[trigger] init[i].1 <= init[i
            + 1].0 by {
            assert(init[i] == spans[i] && init[i + 1] == spans[i + 1]);
        }
        lemma_sorted_disjoint_from_neighbours(init);
        assert forall|i: int, j: int| 0 <= i < j < spans.len() implies #[trigger] spans[i].1
            <= #[trigger] spans[j].0 by {
            if j < spans.len() - 1 {
                assert(init[i] == spans[i] && init[j] == spans[j]);
            } else if i < j - 1 {
                assert(init[i] == spans[i] && init[j - 1] == spans[j - 1]);
                assert(spans[j - 1].0 <= spans[j - 1].1);
            }
        }
    }
}

/// The bytes `char::len_utf8` reads from a lead byte: what a UTF-8 decoder
/// steps over.
pub open spec fn lead_len(b: u8) -> nat {
    if b < 0x80 {
        1
    } else if b < 0xE0 {
        2
    } else if b < 0xF0 {
        3
    } else {
        4
    }
}

/// The UTF-8 bytes of a char: its length, a lead byte that says it (and is
/// ASCII exactly when the char is, the char itself then), then continuation
/// bytes. No byte but a `\n`'s own is `\n`.
pub proof fn lemma_encode_scalar(c: char)
    ensures
        encode_scalar(c as u32).len() == char_utf8_len(c),
        !is_continuation_byte(encode_scalar(c as u32)[0]),
        lead_len(encode_scalar(c as u32)[0]) == char_utf8_len(c),
        (encode_scalar(c as u32)[0] < 0x80) == ((c as u32) < 0x80),
        (c as u32) < 0x80 ==> encode_scalar(c as u32)[0] as u32 == c as u32,
        forall|i: int|
            1 <= i < encode_scalar(c as u32).len() ==> is_continuation_byte(
                #[trigger] encode_scalar(c as u32)[i],
            ),
        forall|i: int|
            0 <= i < encode_scalar(c as u32).len() ==> (#[trigger] encode_scalar(c as u32)[i]
                == 10u8) == (i == 0 && c == '\n'),
{
    let v = c as u32;
    let e = encode_scalar(v);
    if v < 0x80 {
        assert((v & 0x7F) as u8 as u32 == v) by (bit_vector)
            requires
                v < 0x80,
        ;
    } else if v < 0x800 {
        assert(0xC0 <= (0xC0u8 | ((v >> 6u32) & 0x1Fu32) as u8) <= 0xDF) by (bit_vector)
            requires
                0x80 <= v < 0x800,
        ;
        assert(0x80 <= (0x80u8 | (v & 0x3Fu32) as u8) <= 0xBF) by (bit_vector);
    } else if v < 0x1_0000 {
        assert(0xE0 <= (0xE0u8 | ((v >> 12u32) & 0x0Fu32) as u8) <= 0xEF) by (bit_vector);
        assert(0x80 <= (0x80u8 | ((v >> 6u32) & 0x3Fu32) as u8) <= 0xBF) by (bit_vector);
        assert(0x80 <= (0x80u8 | (v & 0x3Fu32) as u8) <= 0xBF) by (bit_vector);
    } else {
        assert(0xF0 <= (0xF0u8 | ((v >> 18u32) & 0x7u32) as u8) <= 0xF7) by (bit_vector);
        assert(0x80 <= (0x80u8 | ((v >> 12u32) & 0x3Fu32) as u8) <= 0xBF) by (bit_vector);
        assert(0x80 <= (0x80u8 | ((v >> 6u32) & 0x3Fu32) as u8) <= 0xBF) by (bit_vector);
        assert(0x80 <= (0x80u8 | (v & 0x3Fu32) as u8) <= 0xBF) by (bit_vector);
    }
}

/// The UTF-8 bytes of a text are `utf8_len` of them.
pub proof fn lemma_encode_utf8_len(s: Seq<char>)
    ensures
        encode_utf8(s).len() == utf8_len(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_encode_utf8_len(s.drop_last());
        assert(s =~= s.drop_last().push(s.last()));
        vstd::utf8::encode_utf8_push(s.drop_last(), s.last());
        lemma_encode_scalar(s.last());
    }
}

/// The bytes of a text's first `k` chars are its first `utf8_len` bytes,
/// and char `k`'s bytes follow them.
pub proof fn lemma_encode_utf8_take(t: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        encode_utf8(t.take(k)) == encode_utf8(t).take(utf8_len(t.take(k)) as int),
        encode_utf8(t).len() == utf8_len(t),
        k < t.len() ==> forall|i: int|
            0 <= i < char_utf8_len(t[k]) ==> encode_utf8(t)[utf8_len(t.take(k)) + i]
                == #[trigger] encode_scalar(t[k] as u32)[i],
        k < t.len() ==> utf8_len(t.take(k + 1)) == utf8_len(t.take(k)) + char_utf8_len(t[k]),
{
    assert(t =~= t.take(k) + t.skip(k));
    vstd::utf8::encode_utf8_concat(t.take(k), t.skip(k));
    lemma_encode_utf8_len(t.take(k));
    lemma_encode_utf8_len(t);
    assert(encode_utf8(t).take(utf8_len(t.take(k)) as int) =~= encode_utf8(t.take(k)));
    if k < t.len() {
        let r = t.skip(k);
        assert(r =~= seq![t[k]] + r.skip(1));
        vstd::utf8::encode_utf8_concat(seq![t[k]], r.skip(1));
        assert(seq![t[k]].drop_first() =~= Seq::<char>::empty());
        assert(encode_utf8(seq![t[k]]) =~= encode_scalar(t[k] as u32));
        lemma_encode_scalar(t[k]);
        assert(t.take(k + 1).drop_last() =~= t.take(k));
    }
}

/// The byte where char `k` starts is a lead byte that says the char's
/// length.
pub proof fn lemma_lead_byte(t: Seq<char>, k: int)
    requires
        0 <= k < t.len(),
    ensures
        encode_utf8(t).len() == utf8_len(t),
        utf8_len(t.take(k + 1)) == utf8_len(t.take(k)) + char_utf8_len(t[k]),
        utf8_len(t.take(k + 1)) <= utf8_len(t),
        lead_len(encode_utf8(t)[utf8_len(t.take(k)) as int]) == char_utf8_len(t[k]),
{
    lemma_encode_utf8_take(t, k);
    lemma_encode_scalar(t[k]);
    lemma_prefix_monotonic(t, k + 1, t.len() as int);
    assert(t.take(t.len() as int) =~= t);
    assert(encode_utf8(t)[utf8_len(t.take(k)) as int + 0] == encode_scalar(t[k] as u32)[0]);
}

/// A prefix one char longer is that char's bytes longer: `utf8_len` is
/// strictly increasing in the char count.
pub proof fn lemma_prefix_strict(s: Seq<char>, i: int, j: int)
    requires
        0 <= i < j <= s.len(),
    ensures
        utf8_len(s.take(i)) < utf8_len(s.take(j)),
        utf16_len(s.take(i)) < utf16_len(s.take(j)),
{
    lemma_prefix_monotonic(s, i, j - 1);
    assert(s.take(j).drop_last() =~= s.take(j - 1));
    lemma_char_lengths(s[j - 1]);
}

/// The length, in chars, of the line break that starts at char `k` of `t`
/// (LSP 3.17's end-of-line sequences, #2849): 2 for `\r\n` (one break, never
/// two), 1 for a lone `\r` or a `\n`, 0 where none starts. The bytes' twin is
/// `opentide_core::text::line_break_len`, which the line reader is proved
/// against (`opentide_core::lemma_break_bytes` ties the two).
pub open spec fn line_break_at(t: Seq<char>, k: int) -> int {
    if k < 0 || k >= t.len() {
        0
    } else if t[k] == '\r' && k + 1 < t.len() && t[k + 1] == '\n' {
        2
    } else if t[k] == '\r' || t[k] == '\n' {
        1
    } else {
        0
    }
}

/// A char that can be part of a line break.
pub open spec fn is_break_char(c: char) -> bool {
    c == '\n' || c == '\r'
}

/// Char `q` ends a line break in the first `end` chars of `t`: a `\n`, or a
/// `\r` that no `\n` follows within them (a `\r` at the end of the text is a
/// lone one). The next line starts at `q + 1`.
pub open spec fn ends_break(t: Seq<char>, q: int, end: int) -> bool {
    t[q] == '\n' || (t[q] == '\r' && !(q + 1 < end && t[q + 1] == '\n'))
}

/// Where the line break that ends just before char `p` starts: two chars back
/// for a `\r\n`, else one.
pub open spec fn break_start(t: Seq<char>, p: int) -> int {
    if p >= 2 && t[p - 2] == '\r' && t[p - 1] == '\n' {
        p - 2
    } else {
        p - 1
    }
}

/// Offset `k` of `t` is between the `\r` and the `\n` of a `\r\n`: no
/// position (LSP: "positions are line end character agnostic"), read as the
/// end of the line, where the `\r` starts.
pub open spec fn in_crlf(t: Seq<char>, k: int) -> bool {
    0 < k && k < t.len() && t[k - 1] == '\r' && t[k] == '\n'
}

/// The (line, UTF-16 column) after `s`, both from 0: `offset_to_position`'s
/// scan, written once as a spec. A line ends at a `\n`, at a `\r\n` (the
/// `\n` after a `\r` belongs to its break, and starts no line of its own) or
/// at a lone `\r`; every other char moves the column by its UTF-16 length. A
/// `\r` at the end of `s` has ended its line, as `s` is the whole text.
pub open spec fn pos_of(s: Seq<char>) -> (nat, nat)
    decreases s.len(),
{
    if s.len() == 0 {
        (0, 0)
    } else if s.last() == '\n' {
        if s.len() >= 2 && s[s.len() - 2] == '\r' {
            pos_of(s.drop_last())
        } else {
            (pos_of(s.drop_last()).0 + 1, 0)
        }
    } else if s.last() == '\r' {
        (pos_of(s.drop_last()).0 + 1, 0)
    } else {
        (pos_of(s.drop_last()).0, pos_of(s.drop_last()).1 + char_utf16_len(s.last()))
    }
}

/// The position after the first `k` chars of `t`: that of the prefix as a
/// text, except between the `\r` and the `\n` of a `\r\n`, which is no
/// position and reads as the end of its line (`in_crlf`).
pub open spec fn pos_after(t: Seq<char>, k: int) -> (nat, nat) {
    if in_crlf(t, k) {
        pos_of(t.take(k - 1))
    } else {
        pos_of(t.take(k))
    }
}

/// How many chars of `t`, from its start, fit whole in its first `o` bytes:
/// the char a byte offset falls in counts from its start.
pub open spec fn chars_within(t: Seq<char>, o: nat) -> nat
    decreases t.len(),
{
    if t.len() == 0 || utf8_len(t) <= o {
        t.len()
    } else {
        chars_within(t.drop_last(), o)
    }
}

/// [`chars_within`] is the one `k` whose prefix fits and whose next char
/// does not.
pub proof fn lemma_chars_within(t: Seq<char>, o: nat)
    ensures
        chars_within(t, o) <= t.len(),
        utf8_len(t.take(chars_within(t, o) as int)) <= o,
        chars_within(t, o) < t.len() ==> utf8_len(t.take(chars_within(t, o) as int + 1)) > o,
    decreases t.len(),
{
    if t.len() == 0 || utf8_len(t) <= o {
        assert(t.take(t.len() as int) =~= t);
    } else {
        let d = t.drop_last();
        lemma_chars_within(d, o);
        let k = chars_within(d, o) as int;
        assert(t.take(k) =~= d.take(k));
        if k < d.len() {
            assert(t.take(k + 1) =~= d.take(k + 1));
        } else {
            assert(t.take(k + 1) =~= t);
        }
    }
}

/// Any `k` whose prefix fits in `o` bytes and whose next char does not is
/// [`chars_within`].
pub proof fn lemma_chars_within_unique(t: Seq<char>, o: nat, k: int)
    requires
        0 <= k <= t.len(),
        utf8_len(t.take(k)) <= o,
        k < t.len() ==> utf8_len(t.take(k + 1)) > o,
    ensures
        chars_within(t, o) == k,
{
    lemma_chars_within(t, o);
    let c = chars_within(t, o) as int;
    if c < k {
        lemma_prefix_monotonic(t, c + 1, k);
    } else if k < c {
        lemma_prefix_monotonic(t, k + 1, c);
    }
}

/// `a` is at or before `b`: an earlier line, or the same line and a column
/// no later.
pub open spec fn pos_le(a: (nat, nat), b: (nat, nat)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
}

/// One more char never moves `pos_of` back.
pub proof fn lemma_pos_of_push(s: Seq<char>, c: char)
    ensures
        pos_le(pos_of(s), pos_of(s.push(c))),
{
    let n = s.push(c);
    assert(n.drop_last() =~= s);
    assert(n.last() == c);
}

/// The next offset's position is no earlier: one step of
/// `lemma_pos_after_monotone`.
proof fn lemma_pos_after_step(t: Seq<char>, j: int)
    requires
        1 <= j <= t.len(),
    ensures
        pos_le(pos_after(t, j - 1), pos_after(t, j)),
{
    assert(t.take(j - 1).push(t[j - 1]) =~= t.take(j));
    lemma_pos_of_push(t.take(j - 1), t[j - 1]);
    if in_crlf(t, j - 1) {
        assert(t.take(j - 2).push(t[j - 2]) =~= t.take(j - 1));
        lemma_pos_of_push(t.take(j - 2), t[j - 2]);
    }
    if in_crlf(t, j) {
        assert(!in_crlf(t, j - 1));
    }
}

/// A longer prefix ends no earlier: [`pos_after`] never moves back.
pub proof fn lemma_pos_after_monotone(t: Seq<char>, i: int, j: int)
    requires
        0 <= i <= j <= t.len(),
    ensures
        pos_le(pos_after(t, i), pos_after(t, j)),
    decreases j - i,
{
    if i < j {
        lemma_pos_after_monotone(t, i, j - 1);
        lemma_pos_after_step(t, j);
    }
}

/// A larger byte offset covers no fewer chars.
pub proof fn lemma_chars_within_monotone(t: Seq<char>, a: nat, b: nat)
    requires
        a <= b,
    ensures
        chars_within(t, a) <= chars_within(t, b),
    decreases t.len(),
{
    if t.len() > 0 && utf8_len(t) > a {
        let d = t.drop_last();
        lemma_chars_within_monotone(d, a, b);
        lemma_chars_within(d, b);
    }
}

/// The position of a byte offset (`offset_to_position`'s: [`pos_after`] the
/// chars it covers) never moves back as the offset grows. So tokens sorted by
/// their byte start are sorted by their position, which the semantic-token
/// encoding needs (#2949).
pub proof fn lemma_position_monotone(t: Seq<char>, a: nat, b: nat)
    requires
        a <= b,
    ensures
        pos_le(pos_after(t, chars_within(t, a) as int), pos_after(t, chars_within(t, b) as int)),
{
    lemma_chars_within_monotone(t, a, b);
    lemma_chars_within(t, a);
    lemma_chars_within(t, b);
    lemma_pos_after_monotone(t, chars_within(t, a) as int, chars_within(t, b) as int);
}

/// On a text without a line break char after `a`, the line stays and the
/// column grows by the UTF-16 length of what follows.
pub proof fn lemma_pos_of_line(t: Seq<char>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|i: int| a <= i < b ==> !is_break_char(#[trigger] t[i]),
    ensures
        pos_of(t.take(b)) == (
            pos_of(t.take(a)).0,
            pos_of(t.take(a)).1 + utf16_len(t.subrange(a, b)),
        ),
    decreases b - a,
{
    if b > a {
        lemma_pos_of_line(t, a, b - 1);
        assert(t.take(b).drop_last() =~= t.take(b - 1));
        assert(t.subrange(a, b).drop_last() =~= t.subrange(a, b - 1));
    } else {
        assert(t.subrange(a, b) =~= Seq::<char>::empty());
    }
}

/// UTF-16 units after the first `a` chars: the column moves by them.
pub proof fn lemma_utf16_split(t: Seq<char>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
    ensures
        utf16_len(t.take(b)) == utf16_len(t.take(a)) + utf16_len(t.subrange(a, b)),
        utf8_len(t.take(b)) == utf8_len(t.take(a)) + utf8_len(t.subrange(a, b)),
{
    assert(t.take(b) =~= t.take(a) + t.subrange(a, b));
    lemma_utf16_len_concat(t.take(a), t.subrange(a, b));
    lemma_utf8_len_concat(t.take(a), t.subrange(a, b));
}

/// ASCII text is one byte and one UTF-16 unit a char.
pub proof fn lemma_ascii_lengths(s: Seq<char>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (s[i] as u32) < 0x80,
    ensures
        utf8_len(s) == s.len(),
        utf16_len(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ascii_lengths(s.drop_last());
    }
}

/// Byte offset `o` of `t` is a char boundary: the chars [`chars_within`] it
/// covers end exactly there.
pub open spec fn char_boundary(t: Seq<char>, o: nat) -> bool {
    utf8_len(t.take(chars_within(t, o) as int)) == o
}

/// The start and the end of a text are char boundaries.
pub proof fn lemma_boundary_ends(t: Seq<char>)
    ensures
        char_boundary(t, 0),
        chars_within(t, 0) == 0,
        char_boundary(t, utf8_len(t)),
        chars_within(t, utf8_len(t)) == t.len(),
{
    assert(t.take(0) =~= Seq::<char>::empty());
    if t.len() > 0 {
        lemma_prefix_strict(t, 0, 1);
    }
    lemma_chars_within_unique(t, 0, 0);
    assert(t.take(t.len() as int) =~= t);
    lemma_chars_within_unique(t, utf8_len(t), t.len() as int);
}

/// Byte `p` of a text is in the char [`chars_within`] counts up to it: the
/// byte `p` less that char's start of its encoding.
pub proof fn lemma_byte_in_char(t: Seq<char>, p: int)
    requires
        0 <= p < utf8_len(t),
    ensures
        chars_within(t, p as nat) < t.len(),
        utf8_len(t.take(chars_within(t, p as nat) as int)) <= p,
        p < utf8_len(t.take(chars_within(t, p as nat) as int + 1)),
        encode_utf8(t).len() == utf8_len(t),
        encode_utf8(t)[p] == encode_scalar(t[chars_within(t, p as nat) as int] as u32)[p - utf8_len(
            t.take(chars_within(t, p as nat) as int),
        )],
{
    lemma_chars_within(t, p as nat);
    let k = chars_within(t, p as nat) as int;
    if k == t.len() {
        assert(t.take(k) =~= t);
    }
    lemma_encode_utf8_take(t, k);
    let s = utf8_len(t.take(k)) as int;
    assert(encode_utf8(t)[s + (p - s)] == encode_scalar(t[k] as u32)[p - s]);
}

/// A byte below `0x80` is a whole char: a boundary before it and after it,
/// and the char is the byte.
pub proof fn lemma_ascii_byte(t: Seq<char>, p: int)
    requires
        0 <= p < utf8_len(t),
        encode_utf8(t)[p] < 0x80,
    ensures
        char_boundary(t, p as nat),
        char_boundary(t, (p + 1) as nat),
        chars_within(t, (p + 1) as nat) == chars_within(t, p as nat) + 1,
        t[chars_within(t, p as nat) as int] as u32 == encode_utf8(t)[p] as u32,
{
    lemma_byte_in_char(t, p);
    let k = chars_within(t, p as nat) as int;
    let s = utf8_len(t.take(k)) as int;
    lemma_encode_scalar(t[k]);
    lemma_encode_utf8_take(t, k);
    if p > s {
        assert(1 <= p - s < encode_scalar(t[k] as u32).len());
        assert(is_continuation_byte(encode_scalar(t[k] as u32)[p - s]));
    }
    assert(p == s);
    if k + 1 < t.len() {
        lemma_prefix_strict(t, k + 1, k + 2);
    }
    lemma_chars_within_unique(t, (p + 1) as nat, k + 1);
}

/// The end of a text's first `k` chars is a char boundary, and the chars it
/// covers are those `k`.
pub proof fn lemma_prefix_boundary(t: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        chars_within(t, utf8_len(t.take(k))) == k,
        char_boundary(t, utf8_len(t.take(k))),
{
    if k < t.len() {
        lemma_prefix_strict(t, k, k + 1);
    }
    lemma_chars_within_unique(t, utf8_len(t.take(k)), k);
}

/// How many bytes the UTF-8 character whose lead byte is `b` takes: 1 to 4.
pub open spec fn lead_width(b: u8) -> int {
    if b < 0x80u8 {
        1
    } else if b < 0xe0u8 {
        2
    } else if b < 0xf0u8 {
        3
    } else {
        4
    }
}

/// The character that starts at char boundary `at` of valid UTF-8 `bytes` ends
/// `lead_width` of its first byte later, inside `bytes`, on a char boundary: a
/// span that ends there never splits a character.
pub proof fn lemma_char_end(bytes: Seq<u8>, at: int)
    requires
        vstd::utf8::valid_utf8(bytes),
        0 <= at < bytes.len(),
        vstd::utf8::is_char_boundary(bytes, at),
    ensures
        at + lead_width(bytes[at]) <= bytes.len(),
        vstd::utf8::is_char_boundary(bytes, at + lead_width(bytes[at])),
{
    use vstd::utf8::*;
    let s = bytes.subrange(at, bytes.len() as int);
    valid_utf8_split(bytes, at);
    assert(bytes[at..] =~= s);
    assert(s[0] == bytes[at]);
    reveal_with_fuel(valid_utf8, 1);
    assert(valid_first_scalar(s));
    let w = length_of_first_scalar(s);
    assert(w == lead_width(bytes[at]));
    assert(w <= s.len());
    assert(is_char_boundary(s, w)) by {
        reveal_with_fuel(is_char_boundary, 2);
        is_char_boundary_start_end_of_seq(pop_first_scalar(s));
    }
    if at + w == bytes.len() {
        is_char_boundary_start_end_of_seq(bytes);
    } else {
        is_char_boundary_iff_not_is_continuation_byte(s, w);
        assert(s[w] == bytes[at + w]);
        is_char_boundary_iff_not_is_continuation_byte(bytes, at + w);
    }
}

/// No char boundary falls inside a character: the character that starts at
/// char boundary `at` ends at or before any later boundary `end`.
pub proof fn lemma_char_within(bytes: Seq<u8>, at: int, end: int)
    requires
        vstd::utf8::valid_utf8(bytes),
        0 <= at < end <= bytes.len(),
        vstd::utf8::is_char_boundary(bytes, at),
        vstd::utf8::is_char_boundary(bytes, end),
    ensures
        at + lead_width(bytes[at]) <= end,
{
    use vstd::utf8::*;
    lemma_char_end(bytes, at);
    if end < at + lead_width(bytes[at]) {
        let s = bytes.subrange(at, bytes.len() as int);
        valid_utf8_split(bytes, at);
        assert(bytes[at..] =~= s);
        reveal_with_fuel(valid_utf8, 1);
        assert(valid_first_scalar(s));
        assert(s[end - at] == bytes[end]);
        assert(is_continuation_byte(bytes[end]));
        is_char_boundary_iff_not_is_continuation_byte(bytes, end);
    }
}

/// An ASCII byte of valid UTF-8 is a character of its own: char boundaries
/// fall before and after it.
pub proof fn lemma_ascii_char(bytes: Seq<u8>, at: int)
    requires
        vstd::utf8::valid_utf8(bytes),
        0 <= at < bytes.len(),
        bytes[at] < 0x80u8,
    ensures
        vstd::utf8::is_char_boundary(bytes, at),
        vstd::utf8::is_char_boundary(bytes, at + 1),
{
    vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(bytes, at);
    lemma_char_end(bytes, at);
}

/// The run of backslashes just before byte `i` of `b`: none before the start
/// or past the end.
pub open spec fn backslashes_before(b: Seq<u8>, i: int) -> nat
    decreases i,
{
    if i <= 0 || i > b.len() {
        0
    } else if b[i - 1] == 0x5c {
        backslashes_before(b, i - 1) + 1
    } else {
        0
    }
}

/// Byte `i` of `b` starts a backslash escape: a `\` that no escape before it
/// takes, the escapes read as pairs from the start (an even run of
/// backslashes ends just before it). Kibana KQL, CrowdStrike CQL and Lucene
/// read their escapes so.
pub open spec fn starts_escape(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && b[i] == 0x5cu8 && backslashes_before(b, i) % 2 == 0
}

/// An ASCII letter or digit (`u8::is_ascii_alphanumeric`).
pub open spec fn ascii_alnum(c: u8) -> bool {
    (0x30u8 <= c <= 0x39u8) || (0x41u8 <= c <= 0x5au8) || (0x61u8 <= c <= 0x7au8)
}

/// `c` in ASCII lower case (`u8::to_ascii_lowercase`).
pub open spec fn ascii_lower(c: u8) -> u8 {
    if 0x41u8 <= c <= 0x5au8 {
        (c + 32) as u8
    } else {
        c
    }
}

/// Whether a white-space character starts at `i` of `b`: Unicode's
/// `White_Space` (`char::is_whitespace`), as UTF-8 bytes. U+0009 to U+000D,
/// U+0020, U+0085, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F,
/// U+205F and U+3000. A lexer that reads it from bytes holds its reader to
/// `char::is_whitespace` with a test over every `char`.
pub open spec fn white_space_at(b: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < b.len()
    &&& {
        let c = b[i];
        ||| 0x09u8 <= c <= 0x0Du8
        ||| c == 0x20u8
        ||| c == 0xC2u8 && i + 1 < b.len() && (b[i + 1] == 0x85u8 || b[i + 1] == 0xA0u8)
        ||| c == 0xE1u8 && i + 2 < b.len() && b[i + 1] == 0x9Au8 && b[i + 2] == 0x80u8
        ||| c == 0xE2u8 && i + 2 < b.len() && b[i + 1] == 0x80u8 && (0x80u8 <= b[i + 2] <= 0x8Au8
            || b[i + 2] == 0xA8u8 || b[i + 2] == 0xA9u8 || b[i + 2] == 0xAFu8)
        ||| c == 0xE2u8 && i + 2 < b.len() && b[i + 1] == 0x81u8 && b[i + 2] == 0x9Fu8
        ||| c == 0xE3u8 && i + 2 < b.len() && b[i + 1] == 0x80u8 && b[i + 2] == 0x80u8
    }
}

/// The value of an ASCII hex digit (`0`-`9`, `a`-`f`, `A`-`F`), and `None`
/// for any other byte: no sign, no blank, no `0x`.
pub open spec fn hex_digit(b: u8) -> Option<u8> {
    if 0x30 <= b <= 0x39 {
        Some((b - 0x30) as u8)
    } else if 0x61 <= b <= 0x66 {
        Some((b - 0x61 + 10) as u8)
    } else if 0x41 <= b <= 0x46 {
        Some((b - 0x41 + 10) as u8)
    } else {
        None
    }
}

/// Two hex digits `h1 h2` read as one byte, `16·h1 + h2`; `None` unless both
/// are hex digits (an escape such as `\xHH`).
pub open spec fn hex_pair(a: u8, b: u8) -> Option<u8> {
    match (hex_digit(a), hex_digit(b)) {
        (Some(x), Some(y)) => Some((16 * x + y) as u8),
        _ => None,
    }
}

/// Whether `b` is an ASCII digit, `0` to `9`.
pub open spec fn is_digit(b: u8) -> bool {
    48u8 <= b <= 57u8
}

/// The value of the ASCII digit `b` (0 for any other byte).
pub open spec fn digit_value(b: u8) -> nat {
    if is_digit(b) {
        (b - 48u8) as nat
    } else {
        0
    }
}

/// The value of the decimal digits `s`, unbounded: what a number written in
/// the text means, before any type has to hold it.
pub open spec fn decimal(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        decimal(s.drop_last()) * 10 + digit_value(s.last())
    }
}

/// One more digit: ten times the value, plus the digit's.
pub proof fn lemma_decimal_push(s: Seq<u8>, b: u8)
    ensures
        decimal(s.push(b)) == decimal(s) * 10 + digit_value(b),
{
    assert(s.push(b).drop_last() =~= s);
}

/// `t` with `e` applied.
pub open spec fn apply_edit<T>(t: Seq<T>, e: SpliceEdit<T>) -> Seq<T> {
    splice(t, e.start, e.end, e.insert)
}

/// Edits listed right to left, each well formed and ending where or before
/// the one before it starts: two never overlap, and spans that only touch
/// (`end == start`) are not overlapping.
pub open spec fn descending_apart<T>(es: Seq<SpliceEdit<T>>) -> bool {
    &&& forall|i: int| 0 <= i < es.len() ==> 0 <= (#[trigger] es[i]).start <= es[i].end
    &&& forall|i: int| 0 <= i < es.len() - 1 ==> (#[trigger] es[i + 1]).end <= es[i].start
}

/// The edits one by one, in list order: each applied to the text the
/// ones before it left.
pub open spec fn applied<T>(t: Seq<T>, es: Seq<SpliceEdit<T>>) -> Seq<T>
    decreases es.len(),
{
    if es.len() == 0 {
        t
    } else {
        apply_edit(applied(t, es.drop_last()), es.last())
    }
}

/// The edits all at once, cut out of the original: the text between them
/// (the gaps, read from the original) with each edit's insert in its place.
/// `from` is where the next gap starts; the edits are right to left.
pub open spec fn cut_from<T>(t: Seq<T>, es: Seq<SpliceEdit<T>>, from: int) -> Seq<T>
    decreases es.len(),
{
    if es.len() == 0 {
        t.skip(from)
    } else {
        let e = es.last();
        t.subrange(from, e.start) + e.insert + cut_from(t, es.drop_last(), e.end)
    }
}

/// How much longer the text gets with all of `es` applied.
pub open spec fn growth<T>(es: Seq<SpliceEdit<T>>) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        growth(es.drop_last()) + es.last().insert.len() - (es.last().end - es.last().start)
    }
}

/// How far the original's position `p` moves: by the growth of every edit
/// that ends at or before it.
pub open spec fn shift<T>(es: Seq<SpliceEdit<T>>, p: int) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        shift(es.drop_last(), p) + if es.last().end <= p {
            es.last().insert.len() - (es.last().end - es.last().start)
        } else {
            0
        }
    }
}

/// Whether edit `e` replaces the element at `p`.
pub open spec fn covers<T>(e: SpliceEdit<T>, p: int) -> bool {
    e.start <= p < e.end
}

/// Right to left, every edit ends where or before every edit before it
/// starts.
pub proof fn lemma_apart_all<T>(es: Seq<SpliceEdit<T>>)
    requires
        descending_apart(es),
    ensures
        forall|i: int, j: int|
            0 <= i < j < es.len() ==> (#[trigger] es[j]).end <= (#[trigger] es[i]).start,
    decreases es.len(),
{
    if es.len() > 0 {
        let init = es.drop_last();
        assert forall|i: int| 0 <= i < init.len() implies 0 <= (#[trigger] init[i]).start
            <= init[i].end by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() - 1 implies (#[trigger] init[i + 1]).end
            <= init[i].start by {
            assert(init[i] == es[i] && init[i + 1] == es[i + 1]);
        }
        lemma_apart_all(init);
        assert forall|i: int, j: int| 0 <= i < j < es.len() implies (#[trigger] es[j]).end <= (
        #[trigger] es[i]).start by {
            if j < es.len() - 1 {
                assert(init[i] == es[i] && init[j] == es[j]);
            } else if i < j - 1 {
                assert(init[i] == es[i] && init[j - 1] == es[j - 1]);
                assert(es[(j - 1) + 1].end <= es[j - 1].start);
                assert(es[j - 1].start <= es[j - 1].end);
                assert(es[j - 1].end <= es[i].start);
            }
        }
    }
}

/// No element is replaced by two edits.
pub proof fn lemma_no_overlap<T>(es: Seq<SpliceEdit<T>>, i: int, j: int, p: int)
    requires
        descending_apart(es),
        0 <= i < j < es.len(),
    ensures
        !(covers(es[i], p) && covers(es[j], p)),
{
    lemma_apart_all(es);
}

/// Applying the edits one by one, right to left, is cutting them all out of
/// the original at once. `from` bounds the text left alone below the edits.
pub proof fn lemma_applied_is_cut<T>(t: Seq<T>, es: Seq<SpliceEdit<T>>, from: int)
    requires
        descending_apart(es),
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).end <= t.len(),
        0 <= from <= t.len(),
        forall|i: int| 0 <= i < es.len() ==> from <= (#[trigger] es[i]).start,
    ensures
        applied(t, es) == t.take(from) + cut_from(t, es, from),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(t =~= t.take(from) + t.skip(from));
    } else {
        let init = es.drop_last();
        let e = es.last();
        assert forall|i: int| 0 <= i < init.len() implies 0 <= (#[trigger] init[i]).start
            <= init[i].end by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() - 1 implies (#[trigger] init[i + 1]).end
            <= init[i].start by {
            assert(init[i] == es[i] && init[i + 1] == es[i + 1]);
        }
        lemma_apart_all(es);
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).end <= t.len() by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies e.end <= (#[trigger] init[i]).start by {
            assert(init[i] == es[i]);
            assert(es[es.len() - 1].end <= es[i].start);
        }
        lemma_applied_is_cut(t, init, e.end);
        let rest = cut_from(t, init, e.end);
        let before = applied(t, init);
        assert(before == t.take(e.end) + rest);
        assert(before.take(e.start) =~= t.take(e.start));
        assert(before.skip(e.end) =~= rest);
        assert(applied(t, es) =~= t.take(e.start) + e.insert + rest);
        assert(t.take(from) + t.subrange(from, e.start) =~= t.take(e.start));
        assert(t.take(from) + cut_from(t, es, from) =~= t.take(e.start) + e.insert + rest);
    }
}

/// The length of the cut: the text less the part before `from`, plus the
/// edits' growth.
pub proof fn lemma_cut_len<T>(t: Seq<T>, es: Seq<SpliceEdit<T>>, from: int)
    requires
        descending_apart(es),
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).end <= t.len(),
        0 <= from <= t.len(),
        forall|i: int| 0 <= i < es.len() ==> from <= (#[trigger] es[i]).start,
    ensures
        cut_from(t, es, from).len() == t.len() - from + growth(es),
    decreases es.len(),
{
    if es.len() > 0 {
        let init = es.drop_last();
        let e = es.last();
        assert forall|i: int| 0 <= i < init.len() implies 0 <= (#[trigger] init[i]).start
            <= init[i].end by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() - 1 implies (#[trigger] init[i + 1]).end
            <= init[i].start by {
            assert(init[i] == es[i] && init[i + 1] == es[i + 1]);
        }
        lemma_apart_all(es);
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).end <= t.len() by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies e.end <= (#[trigger] init[i]).start by {
            assert(init[i] == es[i]);
            assert(es[es.len() - 1].end <= es[i].start);
        }
        lemma_cut_len(t, init, e.end);
    }
}

/// Every element outside every edit is kept, in order: it is in the cut at
/// its own position moved by the growth of the edits before it.
pub proof fn lemma_outside_kept<T>(t: Seq<T>, es: Seq<SpliceEdit<T>>, from: int, p: int)
    requires
        descending_apart(es),
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).end <= t.len(),
        0 <= from <= p < t.len(),
        forall|i: int| 0 <= i < es.len() ==> from <= (#[trigger] es[i]).start,
        forall|i: int| 0 <= i < es.len() ==> !covers(#[trigger] es[i], p),
    ensures
        0 <= p - from + shift(es, p) < cut_from(t, es, from).len(),
        cut_from(t, es, from)[p - from + shift(es, p)] == t[p],
    decreases es.len(),
{
    lemma_cut_len(t, es, from);
    if es.len() == 0 {
    } else {
        let init = es.drop_last();
        let e = es.last();
        assert forall|i: int| 0 <= i < init.len() implies 0 <= (#[trigger] init[i]).start
            <= init[i].end by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() - 1 implies (#[trigger] init[i + 1]).end
            <= init[i].start by {
            assert(init[i] == es[i] && init[i + 1] == es[i + 1]);
        }
        lemma_apart_all(es);
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).end <= t.len() by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies e.end <= (#[trigger] init[i]).start by {
            assert(init[i] == es[i]);
            assert(es[es.len() - 1].end <= es[i].start);
        }
        if p < e.start {
            lemma_shift_zero(init, p);
        } else {
            assert(e.end <= p);
            assert forall|i: int| 0 <= i < init.len() implies !covers(#[trigger] init[i], p) by {
                assert(init[i] == es[i]);
            }
            lemma_outside_kept(t, init, e.end, p);
            lemma_cut_len(t, init, e.end);
        }
    }
}

/// Edits all starting past `p` do not move it.
proof fn lemma_shift_zero<T>(es: Seq<SpliceEdit<T>>, p: int)
    requires
        forall|i: int| 0 <= i < es.len() ==> p < (#[trigger] es[i]).start,
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).start <= es[i].end,
    ensures
        shift(es, p) == 0,
    decreases es.len(),
{
    if es.len() > 0 {
        let init = es.drop_last();
        assert forall|i: int| 0 <= i < init.len() implies p < (#[trigger] init[i]).start by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).start
            <= init[i].end by {
            assert(init[i] == es[i]);
        }
        lemma_shift_zero(init, p);
    }
}

// Spans tiling a stretch of a text (#2639): the lexers' post-passes keep
// the tiling they are given.
/// Spans that tile `b[from..to]`: in order, contiguous, non-empty, from `from`
/// to `to`, each ending on a char boundary of `b`.
pub open spec fn tiles_between(spans: Seq<(int, int)>, b: Seq<u8>, from: int, to: int) -> bool {
    &&& spans.len() == 0 ==> from == to
    &&& spans.len() > 0 ==> spans[0].0 == from && spans.last().1 == to
    &&& forall|k: int|
        0 <= k < spans.len() ==> #[trigger] spans[k].0 < spans[k].1 && is_char_boundary(
            b,
            spans[k].1,
        )
    &&& forall|k: int| 0 <= k < spans.len() - 1 ==> #[trigger] spans[k].1 == spans[k + 1].0
}

/// Two tilings, one after the other, tile both.
pub proof fn lemma_tiles_between_append(
    a: Seq<(int, int)>,
    c: Seq<(int, int)>,
    b: Seq<u8>,
    x: int,
    y: int,
    z: int,
)
    requires
        tiles_between(a, b, x, y),
        tiles_between(c, b, y, z),
    ensures
        tiles_between(a + c, b, x, z),
{
    let s = a + c;
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k].0 < s[k].1 && is_char_boundary(
        b,
        s[k].1,
    ) by {
        if k < a.len() {
            assert(s[k] == a[k]);
            assert(a[k].0 < a[k].1 && is_char_boundary(b, a[k].1));
        } else {
            assert(s[k] == c[k - a.len()]);
            assert(c[k - a.len()].0 < c[k - a.len()].1 && is_char_boundary(b, c[k - a.len()].1));
        }
    }
    assert forall|k: int| 0 <= k < s.len() - 1 implies #[trigger] s[k].1 == s[k + 1].0 by {
        if k + 1 < a.len() {
            assert(s[k] == a[k] && s[k + 1] == a[k + 1]);
        } else if k + 1 == a.len() {
            assert(s[k] == a[k] && s[k + 1] == c[0]);
        } else {
            assert(s[k] == c[k - a.len()] && s[k + 1] == c[k + 1 - a.len()]);
        }
    }
    if c.len() > 0 {
        assert(s.last() == c.last());
    }
    if a.len() > 0 {
        assert(s[0] == a[0]);
    }
    if a.len() == 0 {
        assert(s =~= c);
    }
}

/// One span tiles itself.
pub proof fn lemma_tiles_between_one(b: Seq<u8>, x: int, y: int)
    requires
        x < y,
        is_char_boundary(b, y),
    ensures
        tiles_between(seq![(x, y)], b, x, y),
{
}

/// A span of a tiling is inside it, its start a char boundary.
pub proof fn lemma_tiles_between_bounds(
    spans: Seq<(int, int)>,
    b: Seq<u8>,
    from: int,
    to: int,
    k: int,
)
    requires
        tiles_between(spans, b, from, to),
        is_char_boundary(b, from),
        0 <= k < spans.len(),
    ensures
        from <= spans[k].0 < spans[k].1 <= to,
        is_char_boundary(b, spans[k].0),
    decreases spans.len() - k,
{
    if k + 1 < spans.len() {
        lemma_tiles_between_bounds(spans, b, from, to, k + 1);
        assert(spans[k].1 == spans[k + 1].0);
    } else {
        assert(spans.last() == spans[k]);
    }
    lemma_tiles_between_starts(spans, b, from, to, k);
}

/// A span of a tiling starts at or after the tiling does, on a char
/// boundary.
pub proof fn lemma_tiles_between_starts(
    spans: Seq<(int, int)>,
    b: Seq<u8>,
    from: int,
    to: int,
    k: int,
)
    requires
        tiles_between(spans, b, from, to),
        is_char_boundary(b, from),
        0 <= k < spans.len(),
    ensures
        from <= spans[k].0,
        is_char_boundary(b, spans[k].0),
    decreases k,
{
    if k > 0 {
        lemma_tiles_between_starts(spans, b, from, to, k - 1);
        assert(spans[k - 1].1 == spans[k].0);
    }
}

} // verus!
