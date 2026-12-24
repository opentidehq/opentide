//! The map from a decoded scalar's bytes back to the source, and what is
//! done with it: [`ScalarBuf`] builds it, [`query_map`] cuts a query out of
//! it, [`remap`] and [`host_end`] read it.
//!
//! Proved with Verus (#2617, `.agents/skills/verus/SKILL.md`):
//!
//! - **Every decoder's map is well formed.** A [`ScalarBuf`] is the only
//!   way a decoder (`block_scalar`, `plain_scalar`, `quoted_scalar` and
//!   `fold_break` of `yaml_scalar`) makes a scalar's text and map, and it
//!   holds `map_wf` as a type invariant, for every sequence of pushes: one
//!   map entry per text byte, a later byte never mapped before an earlier
//!   one, every mapped byte inside the scalar, and the escapes sorted,
//!   disjoint and inside the scalar. The scalar ends at its limit at the
//!   latest, fixed where the buffer is made (`at + tail.len()`, the end of
//!   the source the decoder reads), so "inside" is not just "where the
//!   pushes went". A position a decoder gives that would break it (none
//!   does) is moved to the nearest one that does not, and the move is
//!   counted (`crate::tide::repair`): the decoder tests and the fuzz
//!   targets hold the count at zero.
//! - **A remapped span stays where it should.** [`remap`] never returns a
//!   reversed span; one that starts at or past the text's end starts right
//!   after the last byte's source (#1431: it landed on the first); one that
//!   starts inside the text starts at its byte; and on a well formed map it
//!   is inside the scalar.
//! - **A query's map is well formed too.** [`query_map`], which cuts the
//!   query out of the scalar (without its line breaks at both ends),
//!   returns a map, escapes and span that satisfy `map_wf`, inside the
//!   scalar's limit, and drops no escape that matters: at each byte of
//!   the query, `host_escape_end` of its escapes is the scalar's.
//!
//! A map that is not a scalar's, an assembled injection's (HarfangLab's
//! decomposed YARA rule: text from several fields, so a later byte can map
//! before an earlier one), is [`crate::tide::parts`]'s: [`remap`] needs
//! nothing of it, and gives the same answers there as before.
//!
//! Positions are kept at most [`MAX_POS`]: a source that long does not
//! exist (it is a quarter of the address space), and this is what keeps
//! every sum below from overflowing, for any input.

use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::tide::repair::note_repair;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8, encode_utf8_concat, encode_utf8_push, is_char_boundary};

// opentide-core's `ByteSpan`: two public offsets, read through its fields. Declared once,
// in opentide-core (`ExByteSpan`; Verus refuses a second declaration in a crate
// that depends on it). Trusted: docs/internal/proofs.md.

/// The largest position a map holds.
#[verus_verify]
pub const MAX_POS: usize = usize::MAX / 4;

/// `at`, or [`MAX_POS`] when it is past it.
#[verus_spec(r => ensures r <= MAX_POS, at <= MAX_POS ==> r == at, at > MAX_POS ==> r == MAX_POS)]
fn clamp_pos(at: usize) -> usize {
    if at > MAX_POS { MAX_POS } else { at }
}

/// The first escape of `escapes` whose start is after `at`, or their
/// number: the escapes before it start at or before `at`. A binary search;
/// on escapes that are not in order, any index.
#[verus_spec(r =>
    ensures
        r <= escapes@.len(),
        escapes_sorted(escapes@) && (forall|i: int|
            0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start <= escapes@[i].end) ==> {
            &&& forall|i: int| 0 <= i < r ==> (#[trigger] escapes@[i]).start <= at
            &&& forall|i: int| r <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start > at
        },
)]
fn escapes_up_to(escapes: &[ByteSpan], at: usize) -> usize {
    let mut lo: usize = 0;
    let mut hi: usize = escapes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= escapes@.len(),
            escapes_sorted(escapes@) && (forall|i: int|
                0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start <= escapes@[i].end)
                ==> {
                &&& forall|i: int| 0 <= i < lo ==> (#[trigger] escapes@[i]).start <= at
                &&& forall|i: int| hi <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start > at
            },
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if escapes[mid].start <= at {
            proof! {
                if escapes_sorted(escapes@) && (forall|i: int|
                    0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start
                        <= escapes@[i].end) {
                    assert forall|i: int| 0 <= i < mid + 1 implies (#[trigger] escapes@[i]).start
                        <= at by {
                        if i < mid {
                            assert(escapes@[i].end <= escapes@[mid as int].start);
                            assert(escapes@[i].start <= escapes@[i].end);
                        }
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof! {
                if escapes_sorted(escapes@) && (forall|i: int|
                    0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start
                        <= escapes@[i].end) {
                    assert forall|i: int| mid <= i < escapes@.len() implies (
                    #[trigger] escapes@[i]).start > at by {
                        if i > mid {
                            assert(escapes@[mid as int].end <= escapes@[i].start);
                            assert(escapes@[mid as int].start <= escapes@[mid as int].end);
                        }
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// The source byte right after what produced the text byte read from `at`:
/// the end of the escape `at` is in, else the one byte `at` is
/// (`at + 1`, at the largest position `at`). `escapes` is sorted by start.
///
/// Proved: it is never before `at`, and past it unless `at` is the largest
/// position; on well formed escapes it is `escape_end_spec`.
#[verus_spec(r =>
    ensures
        r >= at,
        at < usize::MAX ==> r > at,
        esc_ok(escapes@) ==> r as int == ee(escapes@, at),
)]
pub fn host_escape_end(escapes: &[ByteSpan], at: usize) -> usize {
    let before = escapes_up_to(escapes, at);
    let past = if at == usize::MAX { at } else { at + 1 };
    if before > 0 {
        let end = escapes[before - 1].end;
        if at < end {
            proof! {
                // The escape before the partition point covers `at`; none other does.
                if escapes_sorted(escapes@) && (forall|i: int|
                    0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start
                        <= escapes@[i].end) {
                    let k = (before - 1) as int;
                    assert(escapes@[k].start <= at && at < escapes@[k].end);
                    assert(exists|i: int|
                        0 <= i < escapes@.len() && (#[trigger] escapes@[i]).start <= at && at
                            < escapes@[i].end);
                    let c = choose|i: int|
                        0 <= i < escapes@.len() && (#[trigger] escapes@[i]).start <= at && at
                            < escapes@[i].end;
                    if c != k {
                        if c < k {
                            assert(escapes@[c].end <= escapes@[k].start);
                        } else {
                            assert(escapes@[k].end <= escapes@[c].start);
                        }
                    }
                }
            }
            return end;
        }
    }
    proof! {
        if escapes_sorted(escapes@) && (forall|i: int|
            0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start <= escapes@[i].end) {
            // No escape covers `at`: those before the partition point end at or before it,
            // the others start after it.
            assert(!exists|i: int|
                0 <= i < escapes@.len() && (#[trigger] escapes@[i]).start <= at && at
                    < escapes@[i].end) by {
                if exists|i: int|
                    0 <= i < escapes@.len() && (#[trigger] escapes@[i]).start <= at && at
                        < escapes@[i].end {
                    let c = choose|i: int|
                        0 <= i < escapes@.len() && (#[trigger] escapes@[i]).start <= at && at
                            < escapes@[i].end;
                    if c >= before {
                        assert(escapes@[c].start > at);
                    } else {
                        let k = (before - 1) as int;
                        if c < k {
                            assert(escapes@[c].end <= escapes@[k].start);
                        }
                        assert(escapes@[k].start <= at);
                    }
                }
            }
        }
    }
    past
}

/// Appends `n` entries to `map`, a map of a scalar `[start, end)` that ends
/// at `limit` at the latest: entry `k` is `at + min(k, cap)`, kept below
/// `limit`, `at` first moved up to the last entry if it is before it.
/// Returns the map and the scalar's end, which grows to cover every entry,
/// never past `limit`. A move is counted ([`note_repair`]).
///
/// Proved: the map is well formed again, whatever `at` is.
#[verus_spec(r =>
    requires
        map_ok(map@, ByteSpan { start, end }),
        start < limit,
        end <= limit,
    ensures
        r.0@.len() == map@.len() + n,
        end <= r.1 <= limit,
        map_ok(r.0@, ByteSpan { start, end: r.1 }),
        forall|i: int| 0 <= i < map@.len() ==> #[trigger] r.0@[i] == map@[i],
        forall|i: int|
            map@.len() <= i < map@.len() + n ==> #[trigger] r.0@[i] >= below(
                at_in,
                (limit - 1) as usize,
            ),
)]
fn extend_map(
    map: Vec<usize>,
    start: usize,
    end: usize,
    limit: usize,
    at_in: usize,
    n: usize,
    cap: usize,
) -> (Vec<usize>, usize) {
    proof_decl! { let ghost old_map = map@; }
    proof_decl! { let ghost old_end = end; }
    let mut map = map;
    let count = map.len();
    let top = limit - 1;
    let floor = if count == 0 { start } else { map[count - 1] };
    proof! {
        if old_map.len() > 0 {
            assert(old_map[old_map.len() - 1] < end);
        }
    }
    let at0 = if at_in > top { top } else { at_in };
    let at = if at0 < floor { floor } else { at0 };
    if at != at_in {
        // out of order, or past the scalar's limit: moved
        note_repair();
    }
    let mut end = end;
    map.reserve(n);
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            map@.len() == old_map.len() + k,
            top == limit - 1,
            start <= floor <= at <= top,
            old_end <= end <= limit,
            start <= end,
            map_ok(old_map, ByteSpan { start, end: old_end }),
            old_map.len() == 0 ==> floor == start,
            old_map.len() > 0 ==> floor == old_map[old_map.len() - 1],
            forall|i: int| 0 <= i < old_map.len() ==> #[trigger] map@[i] == old_map[i],
            below(at_in, top) <= at,
            forall|i: int|
                old_map.len() <= i < old_map.len() + k ==> #[trigger] map@[i] == bump(
                    at,
                    step_spec(i - old_map.len(), cap),
                    top,
                ) && map@[i] < end,
        decreases n - k,
    ))]
    while k < n {
        let step = if k < cap { k } else { cap };
        let v = if step > top - at {
            // past the scalar's limit: kept at its last byte
            note_repair();
            top
        } else {
            at + step
        };
        map.push(v);
        if end <= v {
            end = v + 1;
        }
        k += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < map@.len() implies start <= #[trigger] map@[i] < end by {
            if i < old_map.len() {
                assert(map@[i] == old_map[i]);
                assert(start <= old_map[i] < old_end);
            } else {
                assert(map@[i] == bump(at, step_spec(i - old_map.len(), cap), top));
                assert(map@[i] >= at);
            }
        }
        assert forall|i: int, j: int| 0 <= i <= j < map@.len() implies #[trigger] map@[i]
            <= #[trigger] map@[j] by {
            if j < old_map.len() {
                assert(old_map[i] <= old_map[j]);
            } else if i < old_map.len() {
                if old_map.len() > 0 {
                    assert(old_map[i] <= old_map[old_map.len() - 1]);
                }
                assert(map@[i] == old_map[i]);
                assert(old_map[i] <= floor);
                assert(map@[j] == bump(at, step_spec(j - old_map.len(), cap), top));
                assert(map@[j] >= at);
            } else {
                assert(map@[i] == bump(at, step_spec(i - old_map.len(), cap), top));
                assert(map@[j] == bump(at, step_spec(j - old_map.len(), cap), top));
            }
        }
    }
    (map, end)
}

/// A scalar's decoded text and its map: the buffer a decoder fills, one
/// character, string or escape at a time, in source order.
///
/// The scalar ends at its `limit` at the latest, fixed where the buffer is
/// made (the end of the source the decoder reads): every mapped byte, every
/// escape and the scalar's end are before it, so "inside the scalar" is
/// inside a range the decoder's input sets, not one the pushes widen.
/// Every push is clamped to keep the map well formed (`map_wf`, a type
/// invariant), for any positions: a position before the one the last byte
/// came from is moved up to it, an escape before the one before it ends is
/// moved up to that, and nothing at or past the limit is kept. The decoders
/// push in source order and inside their source, so for them nothing
/// moves: each move is counted ([`note_repair`]) and the tests hold the
/// count at zero.
///
/// Each push takes the buffer and gives it back: the type invariant is
/// checked where the buffer is made, so a push is one function from a
/// well formed buffer to a well formed buffer.
#[verus_verify]
#[derive(Debug)]
pub struct ScalarBuf {
    text: String,
    map: Vec<usize>,
    escapes: Vec<ByteSpan>,
    start: usize,
    end: usize,
    limit: usize,
}

#[verus_verify]
impl ScalarBuf {
    /// An empty buffer for the scalar that starts at source byte `start` (at
    /// most [`MAX_POS`]) and ends before `limit` (at most `MAX_POS + 1`, and
    /// at least a byte after `start`): a decoder's `at + tail.len()`, the
    /// end of the source it reads.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.map_view().len() == 0,
            r.escapes_view().len() == 0,
            r.text_len() == 0,
            r.span_view().start == clamp_spec(start),
            r.span_view().end == r.span_view().start,
            r.span_view().start < r.limit_view() <= MAX_POS + 1,
            clamp_spec(start) < limit <= MAX_POS + 1 ==> r.limit_view() == limit,
    )]
    pub fn new(start: usize, limit: usize) -> Self {
        if start > MAX_POS {
            note_repair();
        }
        let start = clamp_pos(start);
        let limit = if limit > MAX_POS + 1 {
            MAX_POS + 1
        } else if limit <= start {
            start + 1
        } else {
            limit
        };
        let r = Self {
            text: String::new(),
            map: Vec::new(),
            escapes: Vec::new(),
            start,
            end: start,
            limit,
        };
        proof! {
            assert(encode_utf8(r.text@) =~= Seq::<u8>::empty());
        }
        r
    }

    /// The decoded text.
    #[must_use]
    #[verus_spec(r => ensures r@ == self.text_view())]
    pub fn text(&self) -> &str {
        self.text.as_str()
    }

    /// The decoded text, by value.
    #[must_use]
    pub fn into_text(self) -> String {
        self.text
    }

    /// The text, its map and its escapes, by value: one map entry per byte
    /// of the text.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.0@ == self.text_view(),
            r.1@ == self.map_view(),
            r.2@ == self.escapes_view(),
            r.1@.len() == encode_utf8(r.0@).len(),
    )]
    pub fn into_parts(self) -> (String, Vec<usize>, Vec<ByteSpan>) {
        proof! {
            use_type_invariant(&self);
        }
        (self.text, self.map, self.escapes)
    }

    /// The source byte of each byte of the text.
    #[must_use]
    #[verus_spec(r => ensures r@ == self.map_view())]
    pub fn map(&self) -> &[usize] {
        self.map.as_slice()
    }

    /// The source text of each escape the text decodes, in source order.
    #[must_use]
    #[verus_spec(r => ensures r@ == self.escapes_view())]
    pub fn escapes(&self) -> &[ByteSpan] {
        self.escapes.as_slice()
    }

    /// Where the scalar ends in the source: never before a byte it maps,
    /// never past its limit.
    #[must_use]
    #[verus_spec(r => ensures r == self.span_view().end, r <= self.limit_view())]
    pub fn end(&self) -> usize {
        proof! {
            use_type_invariant(self);
        }
        self.end
    }

    /// Where the scalar ends at the latest (the tests read it; the decoders
    /// need it only in the proofs).
    #[cfg(test)]
    #[must_use]
    #[verus_spec(r => ensures r == self.limit_view())]
    pub fn limit(&self) -> usize {
        self.limit
    }

    /// The character `c`, from source byte `at`: each of its bytes maps onto
    /// one byte from `at`, the next after the last.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.text_len() == self.text_len() + encode_scalar_len(c),
            r.span_view().start == self.span_view().start,
            r.limit_view() == self.limit_view(),
    )]
    pub fn push(self, c: char, at: usize) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! { let ghost before = self.text@; }
        let n = c.len_utf8();
        let mut text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let end = self.end;
        let limit = self.limit;
        text.push(c);
        proof! {
            encode_utf8_push(before, c);
        }
        let (map, end) = extend_map(map, start, end, limit, at, n, usize::MAX);
        Self {
            text,
            map,
            escapes,
            start,
            end,
            limit,
        }
    }

    /// The text `s`, from source byte `at`: byte `k` maps onto `at + k`.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.text_len() == self.text_len() + encode_utf8(s@).len(),
            r.span_view().start == self.span_view().start,
            r.limit_view() == self.limit_view(),
    )]
    pub fn push_str(self, s: &str, at: usize) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! { let ghost before = self.text@; }
        #[expect(
            clippy::needless_as_bytes,
            reason = "`s.len()` has no exact spec in vstd, the slice's does"
        )]
        let n = s.as_bytes().len();
        let mut text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let end = self.end;
        let limit = self.limit;
        text.push_str(s);
        proof! {
            encode_utf8_concat(before, s@);
            assert(s.spec_bytes() == encode_utf8(s@));
            assert(text@ == before + s@);
        }
        let (map, end) = extend_map(map, start, end, limit, at, n, usize::MAX);
        Self {
            text,
            map,
            escapes,
            start,
            end,
            limit,
        }
    }

    /// The character `c`, decoded from the escape of `len` bytes at `at`:
    /// each byte of `c` maps onto the escape, the bytes past its end onto
    /// its last byte (`\L` decodes to three bytes from two), so no byte
    /// maps onto the next character. The escape's span is kept in
    /// `escapes`, after the one before it ends and before the limit.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.text_len() == self.text_len() + encode_scalar_len(c),
            r.span_view().start == self.span_view().start,
            r.limit_view() == self.limit_view(),
    )]
    pub fn push_escape(self, c: char, at: usize, len: usize) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! { let ghost before = self.text@; }
        let n = c.len_utf8();
        let mut text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let end = self.end;
        let limit = self.limit;
        text.push(c);
        proof! {
            encode_utf8_push(before, c);
        }
        let cap = if len == 0 { 0 } else { len - 1 };
        // Where the escape may start: not before the one before it ends.
        let seen = escapes.len();
        let esc_floor = if seen == 0 {
            start
        } else {
            escapes[seen - 1].end
        };
        if at < esc_floor {
            // an escape that would overlap the one before it: moved after it
            note_repair();
        }
        let at = if at < esc_floor { esc_floor } else { at };
        let old_len = map.len();
        proof_decl! { let ghost old_end = end; }
        let (map, end) = extend_map(map, start, end, limit, at, n, cap);
        // The escape starts where its first byte mapped.
        let from = if n > 0 { map[old_len] } else { limit - 1 };
        let from_at = if from < esc_floor { esc_floor } else { from };
        let to = if len > limit - from {
            // an escape past the scalar's limit: cut at it
            note_repair();
            limit
        } else {
            from + len
        };
        let to = if to < from_at { from_at } else { to };
        let mut escapes = escapes;
        proof_decl! { let ghost old_escapes = escapes@; }
        proof! {
            if seen > 0 {
                assert(old_escapes[seen - 1].end <= old_end);
            }
            assert(esc_floor <= limit);
        }
        escapes.push(ByteSpan {
            start: from_at,
            end: to,
        });
        let end = if end < to { to } else { end };
        proof! {
            assert(from < limit);
            let last = escapes@.len() - 1;
            assert(escapes@[last] == ByteSpan { start: from_at, end: to });
            assert forall|i: int| 0 <= i < escapes@.len() implies start <= (#[trigger] escapes@[i]).start
                <= escapes@[i].end <= end by {
                if i < last {
                    assert(escapes@[i] == old_escapes[i]);
                    assert(old_end <= end);
                }
            }
            assert forall|i: int, j: int|
                0 <= i < j < escapes@.len() implies (#[trigger] escapes@[i]).end
                <= (#[trigger] escapes@[j]).start by {
                if j == last {
                    assert(escapes@[i] == old_escapes[i]);
                    if old_escapes.len() > 0 {
                        let l = old_escapes.len() - 1;
                        assert(old_escapes[l].start <= old_escapes[l].end);
                        if i < l {
                            assert(old_escapes[i].end <= old_escapes[l].start);
                        }
                        assert(esc_floor == old_escapes[l].end);
                    }
                } else {
                    assert(escapes@[i] == old_escapes[i]);
                    assert(escapes@[j] == old_escapes[j]);
                }
            }
            assert forall|i: int| 0 <= i < map@.len() implies start <= #[trigger] map@[i] < end by {
            }
        }
        Self {
            text,
            map,
            escapes,
            start,
            end,
            limit,
        }
    }

    /// Removes the last character of the text with its map entries: the
    /// character and the buffer, `None` for empty text.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.0 is None ==> r.1.text_len() == 0 && self.text_len() == 0,
            r.0 matches Some(c) ==> r.1.text_len() + encode_scalar_len(c) == self.text_len(),
            r.1.span_view() == self.span_view(),
            r.1.limit_view() == self.limit_view(),
    )]
    pub fn pop(self) -> (Option<char>, Self) {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! { let ghost before = self.text@; }
        let mut text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let end = self.end;
        let limit = self.limit;
        let popped = text.pop();
        match popped {
            None => (
                None,
                Self {
                    text,
                    map,
                    escapes,
                    start,
                    end,
                    limit,
                },
            ),
            Some(c) => {
                let n = c.len_utf8();
                proof! {
                    assert(before =~= before.drop_last().push(before.last()));
                    encode_utf8_push(before.drop_last(), before.last());
                }
                proof_decl! { let ghost old_map = map@; }
                let mut map = map;
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= n,
                        n <= old_map.len(),
                        map@.len() + k == old_map.len(),
                        forall|i: int| 0 <= i < map@.len() ==> #[trigger] map@[i] == old_map[i],
                    decreases n - k,
                ))]
                while k < n {
                    let _ = map.pop();
                    k += 1;
                }
                proof! {
                    assert forall|i: int, j: int| 0 <= i <= j < map@.len() implies #[trigger] map@[i]
                        <= #[trigger] map@[j] by {
                        assert(old_map[i] <= old_map[j]);
                    }
                    assert forall|i: int| 0 <= i < map@.len() implies start <= #[trigger] map@[i]
                        < end by {
                        assert(map@[i] == old_map[i]);
                    }
                }
                (
                    Some(c),
                    Self {
                        text,
                        map,
                        escapes,
                        start,
                        end,
                        limit,
                    },
                )
            }
        }
    }

    /// The scalar ends no earlier than source byte `end`, and at its limit
    /// at the latest: an `end` past it is cut there (a repair).
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.span_view().start == self.span_view().start,
            r.limit_view() == self.limit_view(),
            r.map_view() == self.map_view(),
            r.escapes_view() == self.escapes_view(),
            r.text_len() == self.text_len(),
            r.span_view().end >= self.span_view().end,
            end <= self.limit_view() ==> r.span_view().end >= end,
            r.span_view().end <= r.limit_view(),
    )]
    pub fn finish(self, end: usize) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        let limit = self.limit;
        let to = if end > limit {
            note_repair();
            limit
        } else {
            end
        };
        let text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let old_end = self.end;
        let end = if old_end < to { to } else { old_end };
        Self {
            text,
            map,
            escapes,
            start,
            end,
            limit,
        }
    }
}

/// A query cut out of a scalar: the map of its text, the source text of the
/// escapes it holds, and its span.
#[verus_verify]
pub struct QueryMap {
    /// The source byte of each byte of the query's text.
    pub map: Vec<usize>,
    /// The escapes inside the query's span.
    pub escapes: Vec<ByteSpan>,
    /// From the query's first byte to where the scalar ends, at least after
    /// its last.
    pub span: ByteSpan,
}

/// The query inside `buf`'s text once `lead` bytes at its start and `trail`
/// bytes at its end (the line breaks around it) are cut off: its map, its
/// span (from its first byte, to the scalar's end or after its last byte)
/// and the escapes that end inside that span, each from the span's start
/// on. `None` exactly when nothing is left (`something_left`).
///
/// Proved: the map is the scalar's from `lead` to `len - trail`, and map,
/// escapes and span are well formed (`map_wf`), inside the scalar's limit.
/// No escape that matters to the query is dropped: at every byte of the
/// query, `host_escape_end` of the query's escapes is `host_escape_end` of the
/// scalar's (the escapes dropped end at or before the query's first byte:
/// a leading line break written as `\n`).
#[expect(
    clippy::too_many_lines,
    reason = "two loops, each with the proof that it keeps the map well formed"
)]
#[verus_spec(r =>
    ensures
        r is Some <==> something_left(buf.map_view().len(), lead, trail),
        r matches Some(q) ==> {
            &&& q.map@.len() > 0
            &&& lead < buf.map_view().len() && trail < buf.map_view().len() - lead
            &&& q.map@ == buf.map_view().subrange(lead as int, buf.map_view().len() - trail)
            &&& map_wf(q.map@, q.escapes@, q.span)
            &&& q.span.start == q.map@[0]
            &&& q.span.end <= buf.limit_view()
            &&& forall|i: int|
                0 <= i < q.map@.len() ==> ee(q.escapes@, #[trigger] q.map@[i]) == ee(
                    buf.escapes_view(),
                    q.map@[i],
                )
        },
)]
pub fn query_map(buf: &ScalarBuf, lead: usize, trail: usize) -> Option<QueryMap> {
    proof! {
        use_type_invariant(buf);
    }
    let all = buf.map();
    let n = all.len();
    if lead >= n || trail >= n - lead {
        return None;
    }
    let to = n - trail;
    let mut map: Vec<usize> = Vec::with_capacity(to - lead);
    let mut i = lead;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lead <= i <= to <= n,
            n == all@.len(),
            map@ == all@.subrange(lead as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        map.push(all[i]);
        i += 1;
        proof! {
            assert(map@ =~= all@.subrange(lead as int, i as int));
        };
    }
    let first = map[0];
    let last = map[map.len() - 1];
    proof! {
        assert(map@[0] == all@[lead as int]);
        assert(map@[map@.len() - 1] == all@[to - 1]);
        assert(last < buf.span_view().end);
    }
    let scalar_end = buf.end();
    let mut end = if last < usize::MAX { last + 1 } else { last };
    if end < scalar_end {
        end = scalar_end;
    }
    let span = ByteSpan { start: first, end };
    let all_escapes = buf.escapes();
    let mut escapes: Vec<ByteSpan> = Vec::new();
    let mut j = 0;
    proof_decl! { let ghost mut src = Seq::<int>::empty(); }
    proof_decl! { let ghost mut dst = Seq::<int>::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= all_escapes@.len(),
            all_escapes@ == buf.escapes_view(),
            map_wf(buf.map_view(), buf.escapes_view(), buf.span_view()),
            buf.span_view().end <= end,
            span == (ByteSpan { start: first, end }),
            forall|a: int|
                0 <= a < escapes@.len() ==> span.start <= (#[trigger] escapes@[a]).start
                    <= escapes@[a].end <= span.end,
            kept_from(escapes@, all_escapes@, src, j as int, first),
            keeps_all(escapes@, all_escapes@, dst, j as int, first),
            escapes_sorted(escapes@),
        decreases all_escapes.len() - j,
    ))]
    while j < all_escapes.len() {
        let e_start = all_escapes[j].start;
        let e_end = all_escapes[j].end;
        proof! {
            assert(all_escapes@[j as int].start <= all_escapes@[j as int].end);
            assert(all_escapes@[j as int].end <= buf.span_view().end);
        }
        proof_decl! { let ghost old_kept = escapes@; }
        if e_end > first {
            let from = if e_start < first { first } else { e_start };
            proof! {
                // sorted with every escape kept before it: it starts where they end or later
                assert forall|a: int| 0 <= a < old_kept.len() implies (#[trigger] old_kept[a]).end
                    <= from by {
                    assert(all_escapes@[src[a]].end <= all_escapes@[j as int].start);
                }
            }
            escapes.push(ByteSpan {
                start: from,
                end: e_end,
            });
            proof! {
                let last = old_kept.len() as int;
                let old_src = src;
                let old_dst = dst;
                src = src.push(j as int);
                dst = dst.push(last);
                assert(escapes@[last] == clip(all_escapes@[j as int], first));
                assert forall|a: int| 0 <= a < escapes@.len() implies span.start
                    <= (#[trigger] escapes@[a]).start <= escapes@[a].end <= span.end by {
                    if a < last {
                        assert(escapes@[a] == old_kept[a]);
                    }
                }
                assert forall|a: int| 0 <= a < escapes@.len() implies 0 <= #[trigger] src[a] < j + 1
                    && all_escapes@[src[a]].end > first && escapes@[a] == clip(
                    all_escapes@[src[a]],
                    first,
                ) by {
                    if a < last {
                        assert(src[a] == old_src[a]);
                        assert(escapes@[a] == old_kept[a]);
                    }
                }
                assert forall|b: int|
                    0 <= b < j + 1 && all_escapes@[b].end > first implies 0 <= #[trigger] dst[b]
                    < escapes@.len() && escapes@[dst[b]] == clip(all_escapes@[b], first) by {
                    if b < j {
                        assert(dst[b] == old_dst[b]);
                        assert(escapes@[old_dst[b]] == old_kept[old_dst[b]]);
                    }
                }
                assert forall|a: int, b: int| 0 <= a < b < escapes@.len() implies (
                #[trigger] escapes@[a]).end <= (#[trigger] escapes@[b]).start by {
                    assert(escapes@[a] == old_kept[a]);
                    if b != last {
                        assert(escapes@[b] == old_kept[b]);
                    }
                }
            };
        } else {
            proof! {
                let old_dst = dst;
                dst = dst.push(-1);
                assert forall|b: int|
                    0 <= b < j + 1 && all_escapes@[b].end > first implies 0 <= #[trigger] dst[b]
                    < escapes@.len() && escapes@[dst[b]] == clip(all_escapes@[b], first) by {
                    assert(b < j);
                    assert(dst[b] == old_dst[b]);
                }
            };
        }
        j += 1;
    }
    proof! {
        let bm = buf.map_view();
        assert forall|i: int| 0 <= i < map@.len() implies ee(escapes@, #[trigger] map@[i]) == ee(
            buf.escapes_view(),
            map@[i],
        ) by {
            assert(map@[i] == bm[lead + i]);
            assert(bm[lead as int] <= bm[lead + i]);
            assert(bm[lead + i] < buf.span_view().end);
            lemma_kept_ee(all_escapes@, escapes@, src, dst, first, map@[i]);
        }
    }
    Some(QueryMap { map, escapes, span })
}

/// `text`'s bytes from `from` to `to`, as a `String`: `None` when the range
/// is not inside the text or does not fall on character boundaries.
/// Trusted (docs/internal/proofs.md): `str::get` with a byte range returns
/// exactly those bytes, and `None` in those cases alone, as `str` documents.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some <==> from <= to <= encode_utf8(text@).len() && is_char_boundary(
            encode_utf8(text@),
            from as int,
        ) && is_char_boundary(encode_utf8(text@), to as int),
        r matches Some(s) ==> from <= to <= encode_utf8(text@).len() && encode_utf8(s@)
            == encode_utf8(text@).subrange(from as int, to as int),
)]
fn byte_range(text: &str, from: usize, to: usize) -> Option<String> {
    text.get(from..to).map(str::to_owned)
}

/// The query inside `buf`'s text once `lead` bytes at its start and `trail`
/// at its end are cut off: its text and its [`query_map`]. `None` when
/// nothing is left (or, never for a decoder's cut, the cut is not on
/// character boundaries).
///
/// Proved: the text is the scalar's bytes from `lead` to `len - trail`, the
/// same range as the map, so it has one map entry per byte: an
/// `InjectedQuery`'s `inner` and `host_map` are made here, together. There is
/// one whenever something is left between two character boundaries: a query
/// is never passed over unsaid.
#[verus_spec(r =>
    ensures
        r is Some <==> something_left(buf.map_view().len(), lead, trail) && is_char_boundary(
            encode_utf8(buf.text_view()),
            lead as int,
        ) && is_char_boundary(encode_utf8(buf.text_view()), buf.map_view().len() - trail),
        r matches Some(p) ==> {
            &&& encode_utf8(p.0@).len() == p.1.map@.len()
            &&& encode_utf8(p.0@) == encode_utf8(buf.text_view()).subrange(
                lead as int,
                buf.map_view().len() - trail,
            )
        },
)]
pub fn query_text(buf: &ScalarBuf, lead: usize, trail: usize) -> Option<(String, QueryMap)> {
    proof! {
        use_type_invariant(buf);
    }
    let q = query_map(buf, lead, trail)?;
    let n = buf.map().len();
    let text = byte_range(buf.text(), lead, n - trail)?;
    Some((text, q))
}

/// The host byte right after what produced text byte `inner`: the end of
/// the whole escape for a decoded one (`\u00e9` is six bytes, though `é`
/// maps onto its first two), else one past the map's byte. `None` past the
/// text's end.
#[verus_spec(r =>
    ensures
        (inner < map@.len()) == (r is Some),
        r matches Some(e) ==> e >= map@[inner as int] && (map@[inner as int] < usize::MAX ==> e
            > map@[inner as int]),
        r matches Some(e) ==> esc_ok(escapes@) ==> e as int == ee(escapes@, map@[inner as int]),
)]
pub fn host_end(map: &[usize], escapes: &[ByteSpan], inner: usize) -> Option<usize> {
    if inner < map.len() {
        Some(host_escape_end(escapes, map[inner]))
    } else {
        None
    }
}

/// The host span of `inner`, a span of the text `map` maps (`map` has one
/// entry per byte of the text). An offset at or past the text's end is the
/// host offset right after its last byte, where an engine's "missing `)`"
/// points (#1431: a span starting there landed at the query's start, and its
/// frame took the whole query). A decoded escape maps its character onto the
/// escape's first bytes, so a span that starts on it starts at the escape,
/// and one that ends on it ends after the whole escape, also after a
/// query's last one.
///
/// Proved: for any map and any span, the result is never reversed; a span
/// starting past the text's end starts right after the last byte's source;
/// one starting inside starts at its byte. On a well formed map (`map_wf`:
/// every scalar's, [`query_map`]'s) it is inside `host_span`, and its start
/// and end are exactly `escape_end_spec` of the bytes they stand on.
#[verus_spec(r =>
    ensures
        r.start <= r.end,
        map@.len() == 0 ==> r.start == host_span.start,
        map@.len() > 0 && inner.start >= map@.len() ==> r.start >= map@[map@.len() - 1] && (
        map@[map@.len() - 1] < usize::MAX ==> r.start > map@[map@.len() - 1]),
        inner.start < map@.len() ==> r.start == map@[inner.start as int],
        map_wf(map@, escapes@, host_span) ==> {
            &&& host_span.start <= r.start <= r.end <= host_span.end
            &&& map@.len() > 0 && inner.start >= map@.len() ==> r.start as int == ee(
                escapes@,
                map@[map@.len() - 1],
            )
            &&& map@.len() > 0 && 0 < inner.end <= map@.len() && inner.start < inner.end
                ==> r.end as int == ee(escapes@, map@[inner.end - 1])
        },
)]
pub fn remap(
    map: &[usize],
    escapes: &[ByteSpan],
    host_span: ByteSpan,
    inner: ByteSpan,
) -> ByteSpan {
    let n = map.len();
    if n == 0 {
        let s = host_span.start;
        let e = host_span.end;
        return ByteSpan {
            start: s,
            end: if e < s { s } else { e },
        };
    }
    let after_last = host_escape_end(escapes, map[n - 1]);
    let start = if inner.start < n {
        map[inner.start]
    } else {
        after_last
    };
    let last_in = if inner.end == 0 { 0 } else { inner.end - 1 };
    let end = if last_in < n {
        host_escape_end(escapes, map[last_in])
    } else {
        after_last
    };
    let end = if end < start { start } else { end };
    proof! {
        if map_wf(map@, escapes@, host_span) {
            let last = (n - 1) as int;
            assert(host_span.start <= map@[last] < host_span.end);
            assert(map_wf(Seq::<usize>::empty(), escapes@, host_span));
            lemma_ee_inside(escapes@, host_span, map@[last]);
            if inner.start < n {
                assert(host_span.start <= map@[inner.start as int] < host_span.end);
            }
            if last_in < n {
                assert(host_span.start <= map@[last_in as int] < host_span.end);
                lemma_ee_inside(escapes@, host_span, map@[last_in as int]);
            }
            if inner.start < inner.end && 0 < inner.end <= n {
                assert(last_in == inner.end - 1);
            }
        }
    }
    ByteSpan { start, end }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether a text of `len` bytes has any left once `lead` at its start and
/// `trail` at its end are cut off.
pub open spec fn something_left(len: nat, lead: usize, trail: usize) -> bool {
    lead + trail < len
}

/// `map` is a scalar's map: for the scalar `[span.start, span.end)`, the
/// text's byte `i` comes from the source byte `map[i]`, and the source text
/// of each escape the scalar decodes is `escapes[j]`.
pub open spec fn map_wf(map: Seq<usize>, escapes: Seq<ByteSpan>, span: ByteSpan) -> bool {
    &&& map_ok(map, span)
    &&& esc_in(escapes, span)
}

/// The bytes of a scalar `span`: it is a span, every mapped byte is inside
/// it, and a later byte never maps before an earlier one.
pub open spec fn map_ok(map: Seq<usize>, span: ByteSpan) -> bool {
    // the scalar is a span
    &&& span.start <= span.end
    // every mapped byte is inside the scalar
    &&& forall|i: int|
        0 <= i < map.len() ==> span.start <= #[trigger] map[i]
            < span.end
    // monotone: a later byte never maps before an earlier one
    &&& forall|i: int, j: int| 0 <= i <= j < map.len() ==> #[trigger] map[i] <= #[trigger] map[j]
}

/// The escapes of a scalar `span`: each is a span inside it, and they are
/// sorted by start and disjoint.
pub open spec fn esc_in(escapes: Seq<ByteSpan>, span: ByteSpan) -> bool {
    // each escape is a span inside the scalar
    &&& forall|i: int|
        0 <= i < escapes.len() ==> span.start <= (#[trigger] escapes[i]).start <= escapes[i].end
            <= span.end
    // escapes: sorted by start and disjoint
    &&& forall|i: int, j: int|
        0 <= i < j < escapes.len() ==> (#[trigger] escapes[i]).end <= (#[trigger] escapes[j]).start
}

/// The source byte right after what produced the text byte read from `at`,
/// as a map of well formed escapes says it: the end of the escape `at` is in,
/// else the one byte `at` is.
pub open spec fn escape_end_spec(escapes: Seq<ByteSpan>, at: int) -> int {
    if exists|i: int|
        0 <= i < escapes.len() && (#[trigger] escapes[i]).start <= at && at < escapes[i].end {
        escapes[choose|i: int|
            0 <= i < escapes.len() && (#[trigger] escapes[i]).start <= at && at
                < escapes[i].end].end as int
    } else {
        at + 1
    }
}

/// Escapes in order and each a span: what `host_escape_end` reads.
pub open spec fn esc_ok(escapes: Seq<ByteSpan>) -> bool {
    &&& escapes_sorted(escapes)
    &&& forall|i: int| 0 <= i < escapes.len() ==> (#[trigger] escapes[i]).start <= escapes[i].end
}

/// What `host_escape_end` returns, on escapes in order: `escape_end_spec`, or
/// `at` itself at the largest position.
pub open spec fn ee(escapes: Seq<ByteSpan>, at: usize) -> int {
    if at < usize::MAX {
        escape_end_spec(escapes, at as int)
    } else {
        at as int
    }
}

/// Escapes in order: each starts where or after the one before it ends.
pub open spec fn escapes_sorted(escapes: Seq<ByteSpan>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < escapes.len() ==> (#[trigger] escapes[i]).end <= (#[trigger] escapes[j]).start
}

/// `at + step`, or `top` when that is past it.
pub open spec fn bump(at: usize, step: usize, top: usize) -> usize {
    if at + step > top {
        top
    } else {
        (at + step) as usize
    }
}

/// `at`, or `top` when it is past it.
pub open spec fn below(at: usize, top: usize) -> usize {
    if at > top {
        top
    } else {
        at
    }
}

/// The text's byte `k` of a push maps `min(k, cap)` bytes past where the
/// push starts.
pub open spec fn step_spec(k: int, cap: usize) -> usize {
    if k < cap {
        k as usize
    } else {
        cap
    }
}

impl ScalarBuf {
    /// The text has one map entry per byte, the map is well formed, and the
    /// scalar ends at its limit at the latest.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.start < self.limit
        &&& self.limit <= MAX_POS + 1
        &&& self.end <= self.limit
        &&& self.map@.len() == encode_utf8(self.text@).len()
        &&& map_wf(self.map@, self.escapes@, ByteSpan { start: self.start, end: self.end })
    }

    /// The text's UTF-8 length, which is also the map's.
    pub closed spec fn text_len(self) -> nat {
        encode_utf8(self.text@).len()
    }

    /// The text as a sequence of chars.
    pub closed spec fn text_view(self) -> Seq<char> {
        self.text@
    }

    /// The map, one source byte per text byte.
    pub closed spec fn map_view(self) -> Seq<usize> {
        self.map@
    }

    /// The scalar's span: from where it starts to where it ends.
    pub closed spec fn span_view(self) -> ByteSpan {
        ByteSpan { start: self.start, end: self.end }
    }

    /// Where the scalar ends at the latest: fixed when the buffer is made.
    pub closed spec fn limit_view(self) -> usize {
        self.limit
    }

    /// The escapes the text decodes.
    pub closed spec fn escapes_view(self) -> Seq<ByteSpan> {
        self.escapes@
    }
}

/// On well formed escapes inside a scalar, the end of what produced a byte
/// that maps inside it is inside it, and past that byte unless it is the
/// largest position.
proof fn lemma_ee_inside(escapes: Seq<ByteSpan>, span: ByteSpan, at: usize)
    requires
        map_wf(Seq::<usize>::empty(), escapes, span),
        span.start <= at < span.end,
    ensures
        ee(escapes, at) <= span.end,
        ee(escapes, at) > at,
{
    assert(at < usize::MAX);
    if exists|i: int|
        0 <= i < escapes.len() && (#[trigger] escapes[i]).start <= at && at < escapes[i].end {
        let c = choose|i: int|
            0 <= i < escapes.len() && (#[trigger] escapes[i]).start <= at && at < escapes[i].end;
        assert(escapes[c].end <= span.end);
    }
}

/// `e` from `first` on: its start moved up to `first` when it is before it.
pub open spec fn clip(e: ByteSpan, first: usize) -> ByteSpan {
    ByteSpan {
        start: if e.start < first {
            first
        } else {
            e.start
        },
        end: e.end,
    }
}

/// Each of `kept` is `clip` of one of the first `upto` of `all` that ends
/// after `first`: `kept[a]` of `all[src[a]]`.
pub open spec fn kept_from(
    kept: Seq<ByteSpan>,
    all: Seq<ByteSpan>,
    src: Seq<int>,
    upto: int,
    first: usize,
) -> bool {
    &&& src.len() == kept.len()
    &&& forall|a: int|
        0 <= a < kept.len() ==> 0 <= #[trigger] src[a] < upto && all[src[a]].end > first && kept[a]
            == clip(all[src[a]], first)
}

/// Each of the first `upto` of `all` that ends after `first` is kept:
/// `all[b]` as `kept[dst[b]]`.
pub open spec fn keeps_all(
    kept: Seq<ByteSpan>,
    all: Seq<ByteSpan>,
    dst: Seq<int>,
    upto: int,
    first: usize,
) -> bool {
    &&& dst.len() == upto
    &&& forall|b: int|
        0 <= b < upto && all[b].end > first ==> 0 <= #[trigger] dst[b] < kept.len() && kept[dst[b]]
            == clip(all[b], first)
}

/// Some escape of `es` holds source byte `p`.
pub open spec fn held(es: Seq<ByteSpan>, p: int) -> bool {
    exists|i: int| 0 <= i < es.len() && (#[trigger] es[i]).start <= p && p < es[i].end
}

/// On sorted escapes, each holding `p` is the one `escape_end_spec` chose.
proof fn lemma_held_unique(es: Seq<ByteSpan>, p: int, i: int)
    requires
        escapes_sorted(es),
        forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k]).start <= es[k].end,
        0 <= i < es.len(),
        es[i].start <= p < es[i].end,
    ensures
        escape_end_spec(es, p) == es[i].end,
{
    assert(held(es, p));
    let c = choose|k: int| 0 <= k < es.len() && (#[trigger] es[k]).start <= p && p < es[k].end;
    if c < i {
        assert(es[c].end <= es[i].start);
    } else if i < c {
        assert(es[i].end <= es[c].start);
    }
}

/// The escapes kept for a query that starts at `first` answer `host_escape_end`
/// as the scalar's do, at every position from `first` on.
proof fn lemma_kept_ee(
    all: Seq<ByteSpan>,
    kept: Seq<ByteSpan>,
    src: Seq<int>,
    dst: Seq<int>,
    first: usize,
    p: usize,
)
    requires
        escapes_sorted(all),
        escapes_sorted(kept),
        forall|b: int| 0 <= b < all.len() ==> (#[trigger] all[b]).start <= all[b].end,
        forall|b: int| 0 <= b < kept.len() ==> (#[trigger] kept[b]).start <= kept[b].end,
        first <= p < usize::MAX,
        kept_from(kept, all, src, all.len() as int, first),
        keeps_all(kept, all, dst, all.len() as int, first),
    ensures
        ee(kept, p) == ee(all, p),
{
    let pi = p as int;
    if held(all, pi) {
        let cb = choose|b: int|
            0 <= b < all.len() && (#[trigger] all[b]).start <= pi && pi < all[b].end;
        lemma_held_unique(all, pi, cb);
        let a = dst[cb];
        assert(kept[a] == clip(all[cb], first));
        lemma_held_unique(kept, pi, a);
    } else if held(kept, pi) {
        let ca = choose|i: int|
            0 <= i < kept.len() && (#[trigger] kept[i]).start <= pi && pi < kept[i].end;
        let b2 = src[ca];
        assert(all[b2].start <= pi && pi < all[b2].end);
        assert(held(all, pi));
    }
}

/// `clamp_pos`, in a contract.
pub open spec fn clamp_spec(at: usize) -> usize {
    if at > MAX_POS {
        MAX_POS
    } else {
        at
    }
}

/// The UTF-8 length of `c`.
pub open spec fn encode_scalar_len(c: char) -> nat {
    vstd::utf8::encode_scalar(c as u32).len()
}

} // verus!

impl Default for ScalarBuf {
    /// An empty buffer at source byte 0: what a push takes the place of while
    /// it gives the buffer back.
    fn default() -> Self {
        Self::new(0, 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A xorshift: the same pushes every run.
    struct Dice(u64);

    impl Dice {
        fn next(&mut self, below: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % below as u64).unwrap()
        }
    }

    /// `map_wf`, as a plain function, and the limit kept.
    fn well_formed(buf: &ScalarBuf, start: usize) -> bool {
        let (map, escapes, end) = (buf.map(), buf.escapes(), buf.end());
        end <= buf.limit()
            && map.len() == buf.text().len()
            && map.windows(2).all(|pair| pair[0] <= pair[1])
            && map.iter().all(|&at| start <= at && at < end)
            && escapes
                .iter()
                .all(|e| start <= e.start && e.start <= e.end && e.end <= end)
            && escapes.windows(2).all(|pair| pair[0].end <= pair[1].start)
    }

    /// Whatever positions are pushed, in whatever order, the buffer's map is
    /// well formed: the proof says so for every sequence of pushes, and this
    /// checks the spec (`map_wf`) against a plain reading of it.
    #[test]
    fn a_buffer_is_well_formed_for_any_pushes() {
        let mut dice = Dice(0x9e37_79b9_7f4a_7c15);
        for round in 0..200 {
            let start = dice.next(50);
            // Positions up to 120 and ends up to 200: past the limit too.
            let mut buf = ScalarBuf::new(start, start + 1 + dice.next(100));
            for _ in 0..40 {
                let at = dice.next(120);
                buf = match dice.next(6) {
                    0 => buf.push('a', at),
                    1 => buf.push('é', at),
                    2 => buf.push_str("αβγ", at),
                    3 => buf.push_escape('\u{2028}', at, dice.next(7)),
                    4 => buf.pop().1,
                    _ => buf.finish(dice.next(200)),
                };
                assert!(well_formed(&buf, start), "round {round}: {buf:?}");
            }
        }
        // A position past MAX_POS is kept at it, never overflowing.
        let buf = ScalarBuf::new(usize::MAX, usize::MAX)
            .push_str("ab", usize::MAX)
            .push_escape('x', usize::MAX, usize::MAX)
            .finish(usize::MAX);
        assert!(well_formed(&buf, MAX_POS));
    }

    /// A decoder's pushes are in source order, so nothing is moved: the map is
    /// the positions given, and no repair is counted.
    #[test]
    fn in_order_pushes_map_where_they_say() {
        let repairs = crate::tide::repair::thread_repairs();
        let buf = ScalarBuf::new(10, 20)
            .push('a', 10)
            .push_str("bc", 11)
            .push_escape('é', 13, 6)
            .push('d', 19)
            .finish(20);
        assert_eq!(buf.text(), "abcéd");
        assert_eq!(buf.map(), [10, 11, 12, 13, 14, 19]);
        assert_eq!(buf.escapes(), [ByteSpan::new(13, 19)]);
        assert_eq!(buf.end(), 20);
        assert_eq!(host_escape_end(buf.escapes(), 13), 19);
        assert_eq!(host_escape_end(buf.escapes(), 12), 13);
        assert_eq!(host_escape_end(buf.escapes(), 19), 20);
        assert_eq!(host_escape_end(&[], usize::MAX), usize::MAX);
        assert_eq!(crate::tide::repair::thread_repairs(), repairs);
    }

    /// A position out of order is moved, and the move is counted: what the
    /// decoder tests and the fuzz targets hold at zero.
    #[test]
    fn a_moved_position_is_a_repair() {
        let count = crate::tide::repair::thread_repairs;
        let before = count();
        let buf = ScalarBuf::new(10, 30).push('a', 12).push('b', 11);
        assert_eq!(buf.map(), [12, 12]);
        assert_eq!(count(), before + 1);
        let buf = buf.push_escape('c', 14, 4).push_escape('d', 15, 2);
        assert_eq!(
            buf.escapes(),
            [ByteSpan::new(14, 18), ByteSpan::new(18, 20)]
        );
        assert_eq!(count(), before + 2);
    }

    /// `host_escape_end` is `partition_point`'s answer, which it replaces, on
    /// escapes in order, and `remap` the old `remap_span`'s.
    #[test]
    fn escape_end_and_remap_are_what_they_replace() {
        let reference = |escapes: &[ByteSpan], at: usize| {
            let before = escapes.partition_point(|e| e.start <= at);
            before
                .checked_sub(1)
                .map(|i| escapes[i])
                .filter(|e| at < e.end)
                .map_or(at + 1, |e| e.end)
        };
        let old_remap = |map: &[usize], escapes: &[ByteSpan], span: ByteSpan, inner: ByteSpan| {
            let host_end = |i: usize| map.get(i).map(|&h| reference(escapes, h));
            let Some(last) = map.len().checked_sub(1) else {
                return span;
            };
            let after_last = host_end(last).unwrap();
            let start = map.get(inner.start).copied().unwrap_or(after_last);
            let end = host_end(inner.end.saturating_sub(1)).unwrap_or(after_last);
            ByteSpan::new(start, end.max(start))
        };
        let mut dice = Dice(0xdead_beef_cafe_f00d);
        for _ in 0..300 {
            let mut buf = ScalarBuf::new(3, 3 + 70);
            for _ in 0..dice.next(12) {
                let at = 3 + dice.next(60);
                buf = match dice.next(3) {
                    0 => buf.push('a', at),
                    1 => buf.push_escape('é', at, 2 + dice.next(5)),
                    _ => buf.push_str("xyz", at),
                };
            }
            let span = ByteSpan::new(3, buf.end());
            for _ in 0..20 {
                let from = dice.next(buf.map().len() + 3);
                let inner = ByteSpan::new(from, from + dice.next(6));
                let got = remap(buf.map(), buf.escapes(), span, inner);
                assert_eq!(got, old_remap(buf.map(), buf.escapes(), span, inner));
                // Never reversed, and inside the scalar.
                assert!(got.start <= got.end);
                assert!(span.start <= got.start && got.end <= span.end, "{got:?}");
                // #1431: past the text's end is right after its last byte.
                if let Some(&last) = buf.map().last()
                    && inner.start >= buf.map().len()
                {
                    assert_eq!(got.start, reference(buf.escapes(), last));
                    assert!(got.start > last);
                }
            }
        }
    }

    /// A query cut out of a scalar keeps the scalar's map between the line
    /// breaks, and drops the escapes the cut-off breaks were written as.
    #[test]
    fn a_query_is_cut_out_of_its_scalar() {
        let buf = ScalarBuf::new(0, 13)
            .push_escape('\n', 0, 2)
            .push_str("ab", 2)
            .push_escape('é', 4, 6)
            .push_escape('\n', 10, 2)
            .finish(13);
        let query = query_map(&buf, 1, 1).unwrap();
        assert_eq!(query.map, [2, 3, 4, 5]);
        assert_eq!(query.span, ByteSpan::new(2, 13));
        // The leading `\n` escape lies before the query; the trailing one is inside the span.
        assert_eq!(query.escapes, [ByteSpan::new(4, 10), ByteSpan::new(10, 12)]);
        assert!(query_map(&buf, 3, 3).is_none());
        assert!(query_map(&buf, usize::MAX, 1).is_none());
        assert!(query_map(&ScalarBuf::new(0, 1), 0, 0).is_none());
    }

    /// The scalar ends at its limit at the latest, whatever is pushed: a
    /// position, an escape or an end past it is cut there, and counted.
    #[test]
    fn nothing_passes_the_limit() {
        let count = crate::tide::repair::thread_repairs;
        let before = count();
        let buf = ScalarBuf::new(5, 8).push_str("ab", 6);
        assert_eq!((buf.map(), buf.end(), count()), (&[6, 7][..], 8, before));
        let buf = buf.push('c', 9);
        assert_eq!(
            (buf.map(), buf.end(), count()),
            (&[6, 7, 7][..], 8, before + 1)
        );
        let buf = ScalarBuf::new(5, 8).push_escape('é', 6, 6);
        assert_eq!(buf.escapes(), [ByteSpan::new(6, 8)]);
        assert_eq!(buf.end(), 8);
        let buf = buf.finish(30);
        assert_eq!(buf.end(), 8);
        assert_eq!(count(), before + 3);
        // An empty source still has room for the scalar's first byte.
        assert_eq!(ScalarBuf::new(4, 4).limit(), 5);
    }

    /// A query cut inside an escape keeps it from its first byte on, so
    /// `host_escape_end` of its bytes is the scalar's.
    #[test]
    fn a_query_keeps_the_escape_it_starts_in() {
        let buf = ScalarBuf::new(0, 20)
            .push('a', 0)
            .push_escape('é', 1, 6)
            .push('b', 7)
            .finish(8);
        // Cut after the first byte of `é`'s two: the query starts on its second.
        let query = query_map(&buf, 2, 0).unwrap();
        assert_eq!(query.map, [2, 7]);
        assert_eq!(query.escapes, [ByteSpan::new(2, 7)]);
        for &at in &query.map {
            assert_eq!(
                host_escape_end(&query.escapes, at),
                host_escape_end(buf.escapes(), at)
            );
        }
    }

    /// An empty map has the span of the scalar, and a reversed one is not
    /// returned reversed.
    #[test]
    fn remap_of_no_text_is_the_span() {
        let span = ByteSpan::new(4, 9);
        assert_eq!(remap(&[], &[], span, ByteSpan::new(0, 3)), span);
        assert_eq!(
            remap(&[], &[], ByteSpan::new(9, 4), ByteSpan::new(0, 3)),
            ByteSpan::new(9, 9)
        );
    }
}
