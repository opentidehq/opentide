//! The ghost specifications and lemmas opentide's Verus proofs share (#2588,
//! `.agents/skills/verus/SKILL.md`): the UTF-8 and UTF-16 lengths of text as
//! a `Seq<char>` (what a byte offset and an LSP column count), splices (an
//! edit: a range replaced by new text), and sorted disjoint spans.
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


/// One edit of a text: `[start, end)` replaced by `insert` (`--fix`'s edits
/// as byte ranges, #2619).
pub struct SpliceEdit<T> {
    /// The first element replaced.
    pub start: int,
    /// One past the last element replaced.
    pub end: int,
    /// What takes its place.
    pub insert: Seq<T>,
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
        assert forall|i: int, j: int| 0 <= i < j < es.len() implies (#[trigger] es[j]).end
            <= (#[trigger] es[i]).start by {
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
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).end <= t.len()
            by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies e.end <= (#[trigger] init[i]).start
            by {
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
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).end <= t.len()
            by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies e.end <= (#[trigger] init[i]).start
            by {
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
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).end <= t.len()
            by {
            assert(init[i] == es[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies e.end <= (#[trigger] init[i]).start
            by {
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

} // verus!
