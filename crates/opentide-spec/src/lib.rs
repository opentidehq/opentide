//! The ghost specifications and lemmas opentide's Verus proofs share (#2588,
//! `.agents/skills/verus/SKILL.md`): the UTF-8 and UTF-16 lengths of text as
//! a `Seq<char>` (what a byte offset and an LSP column count), splices (an
//! edit: a range replaced by new text), sorted disjoint spans, where a
//! nested block comment ends as Elasticsearch's lexer reads it, and where a
//! UTF-8 character ends.
//!
//! Ghost code only: a normal build erases the whole crate, so depending on it
//! costs a build nothing but `vstd`. A proof in any crate states its contract
//! in these terms (`utf16_len(s.take(i))` is the column of char `i`), so that
//! two crates' contracts about one text compose. It sits below every other
//! crate (`xtask/layers.toml`): a parser's proof uses it without depending on
//! `opentide-core`.

use vstd::prelude::*;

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

} // verus!
