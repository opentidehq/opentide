//! The ghost specifications and lemmas opentide's Verus proofs share (#2588,
//! `.agents/skills/verus/SKILL.md`): the UTF-8 and UTF-16 lengths of text as
//! a `Seq<char>` (what a byte offset and an LSP column count), splices (an
//! edit: a range replaced by new text), sorted disjoint spans, where a
//! nested block comment ends as Elasticsearch's lexer reads it, where a
//! UTF-8 character ends, and the value of decimal digits.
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

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_scalar, encode_utf8, is_continuation_byte};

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
pub open spec fn push_reading(next: Seq<CommentReading>, r: CommentReading) -> Seq<
    CommentReading,
> {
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

/// The (line, UTF-16 column) after `s`, both from 0: `offset_to_position`'s
/// scan, written once as a spec. A `\n` starts a line; every other char
/// moves the column by its UTF-16 length.
pub open spec fn pos_of(s: Seq<char>) -> (nat, nat)
    decreases s.len(),
{
    if s.len() == 0 {
        (0, 0)
    } else if s.last() == '\n' {
        (pos_of(s.drop_last()).0 + 1, 0)
    } else {
        (pos_of(s.drop_last()).0, pos_of(s.drop_last()).1 + char_utf16_len(s.last()))
    }
}

/// The position after the first `k` chars of `t`.
pub open spec fn pos_after(t: Seq<char>, k: int) -> (nat, nat) {
    pos_of(t.take(k))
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

/// On a text without `\n` after `a`, the line stays and the column grows by
/// the UTF-16 length of what follows.
pub proof fn lemma_pos_of_line(t: Seq<char>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|i: int| a <= i < b ==> t[i] != '\n',
    ensures
        pos_of(t.take(b)) == (pos_of(t.take(a)).0, pos_of(t.take(a)).1 + utf16_len(
            t.subrange(a, b),
        )),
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
        encode_utf8(t)[p] == encode_scalar(t[chars_within(t, p as nat) as int] as u32)[p
            - utf8_len(t.take(chars_within(t, p as nat) as int))],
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

} // verus!
