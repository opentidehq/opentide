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
//!   disjoint and inside the scalar. A position a decoder gives that
//!   would break it (none does: the unit tests and the corpus check it) is
//!   moved to the nearest one that does not.
//! - **A remapped span stays where it should.** [`remap`] never returns a
//!   reversed span; one that starts at or past the text's end starts right
//!   after the last byte's source (#1431: it landed on the first); one that
//!   starts inside the text starts at its byte; and on a well formed map it
//!   is inside the scalar.
//! - **A query's map is well formed too.** [`query_map`], which cuts the
//!   query out of the scalar (without its line breaks at both ends),
//!   returns a map, escapes and span that satisfy `map_wf`.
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
use vstd::utf8::{encode_utf8, encode_utf8_concat, encode_utf8_push};

verus! {

// opentide-core's `ByteSpan`: two public offsets, read through its fields.
// Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExByteSpan(ByteSpan);

/// The largest position a map holds.
pub const MAX_POS: usize = usize::MAX / 4;

/// `at`, or [`MAX_POS`] when it is past it.
fn clamp_pos(at: usize) -> (r: usize)
    ensures
        r <= MAX_POS,
        at <= MAX_POS ==> r == at,
        at > MAX_POS ==> r == MAX_POS,
{
    if at > MAX_POS { MAX_POS } else { at }
}

/// `a + b`, or [`MAX_POS`] when that is past it.
fn plus(a: usize, b: usize) -> (r: usize)
    requires
        a <= MAX_POS,
    ensures
        r <= MAX_POS,
        a + b <= MAX_POS ==> r == a + b,
        a + b > MAX_POS ==> r == MAX_POS,
        r == plus_spec(a, b),
        a <= r,
{
    if b > MAX_POS - a { MAX_POS } else { a + b }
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
    &&& forall|i: int| 0 <= i < map.len() ==> span.start <= #[trigger] map[i] < span.end
    // monotone: a later byte never maps before an earlier one
    &&& forall|i: int, j: int|
        0 <= i <= j < map.len() ==> #[trigger] map[i] <= #[trigger] map[j]
}

/// The escapes of a scalar `span`: each is a span inside it, and they are
/// sorted by start and disjoint.
pub open spec fn esc_in(escapes: Seq<ByteSpan>, span: ByteSpan) -> bool {
    // each escape is a span inside the scalar
    &&& forall|i: int|
        0 <= i < escapes.len() ==> span.start <= (#[trigger] escapes[i]).start
            <= escapes[i].end <= span.end
    // escapes: sorted by start and disjoint
    &&& forall|i: int, j: int|
        0 <= i < j < escapes.len() ==> (#[trigger] escapes[i]).end <= (#[trigger] escapes[j]).start
}

/// The source byte right after what produced the text byte read from `at`,
/// as a map of well formed escapes says it: the end of the escape `at` is in,
/// else the one byte `at` is.
pub open spec fn escape_end_spec(escapes: Seq<ByteSpan>, at: int) -> int {
    if exists|i: int| 0 <= i < escapes.len() && (#[trigger] escapes[i]).start <= at && at
        < escapes[i].end {
        escapes[choose|i: int|
            0 <= i < escapes.len() && (#[trigger] escapes[i]).start <= at && at
                < escapes[i].end].end as int
    } else {
        at + 1
    }
}

/// Escapes in order and each a span: what `escape_end` reads.
pub open spec fn esc_ok(escapes: Seq<ByteSpan>) -> bool {
    &&& escapes_sorted(escapes)
    &&& forall|i: int| 0 <= i < escapes.len() ==> (#[trigger] escapes[i]).start <= escapes[i].end
}

/// What `escape_end` returns, on escapes in order: `escape_end_spec`, or
/// `at` itself at the largest position.
pub open spec fn ee(escapes: Seq<ByteSpan>, at: usize) -> int {
    if at < usize::MAX { escape_end_spec(escapes, at as int) } else { at as int }
}

/// Escapes in order: each starts where or after the one before it ends.
pub open spec fn escapes_sorted(escapes: Seq<ByteSpan>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < escapes.len() ==> (#[trigger] escapes[i]).end <= (#[trigger] escapes[j]).start
}

/// The first escape of `escapes` whose start is after `at`, or their
/// number: the escapes before it start at or before `at`. A binary search;
/// on escapes that are not in order, any index.
fn escapes_up_to(escapes: &[ByteSpan], at: usize) -> (r: usize)
    ensures
        r <= escapes@.len(),
        escapes_sorted(escapes@) && (forall|i: int|
            0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start <= escapes@[i].end) ==> {
            &&& forall|i: int| 0 <= i < r ==> (#[trigger] escapes@[i]).start <= at
            &&& forall|i: int| r <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start > at
        },
{
    let mut lo: usize = 0;
    let mut hi: usize = escapes.len();
    while lo < hi
        invariant
            lo <= hi <= escapes@.len(),
            escapes_sorted(escapes@) && (forall|i: int|
                0 <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start <= escapes@[i].end)
                ==> {
                &&& forall|i: int| 0 <= i < lo ==> (#[trigger] escapes@[i]).start <= at
                &&& forall|i: int| hi <= i < escapes@.len() ==> (#[trigger] escapes@[i]).start > at
            },
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if escapes[mid].start <= at {
            proof {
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
            proof {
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
pub fn escape_end(escapes: &[ByteSpan], at: usize) -> (r: usize)
    ensures
        r >= at,
        at < usize::MAX ==> r > at,
        esc_ok(escapes@) ==> r as int == ee(escapes@, at),
{
    let before = escapes_up_to(escapes, at);
    let past = if at == usize::MAX { at } else { at + 1 };
    if before > 0 {
        let end = escapes[before - 1].end;
        if at < end {
            proof {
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
    proof {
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

/// `plus`, in a contract.
pub open spec fn plus_spec(a: usize, b: usize) -> usize {
    if a + b > MAX_POS { MAX_POS } else { (a + b) as usize }
}

/// The text's byte `k` of a push maps `min(k, cap)` bytes past where the
/// push starts.
pub open spec fn step_spec(k: int, cap: usize) -> usize {
    if k < cap { k as usize } else { cap }
}

/// Appends `n` entries to `map`, a map of a scalar `[start, end)`: entry
/// `k` is `at + min(k, cap)` (kept at most [`MAX_POS`]), `at` first moved up
/// to the last entry if it is before it. Returns the map and the scalar's
/// end, which grows to cover every entry.
///
/// Proved: the map is well formed again, whatever `at` is.
fn extend_map(map: Vec<usize>, start: usize, end: usize, at_in: usize, n: usize, cap: usize) -> (r: (
    Vec<usize>,
    usize,
))
    requires
        map_ok(map@, ByteSpan { start, end }),
        end <= MAX_POS + 1,
        start <= MAX_POS,
    ensures
        r.0@.len() == map@.len() + n,
        r.1 <= MAX_POS + 1,
        end <= r.1,
        map_ok(r.0@, ByteSpan { start, end: r.1 }),
        forall|i: int| 0 <= i < map@.len() ==> #[trigger] r.0@[i] == map@[i],
        forall|i: int|
            map@.len() <= i < map@.len() + n ==> #[trigger] r.0@[i] >= clamp_spec(at_in),
{
    let ghost old_map = map@;
    let ghost old_end = end;
    let mut map = map;
    let count = map.len();
    let floor = if count == 0 { start } else { map[count - 1] };
    proof {
        if old_map.len() > 0 {
            assert(old_map[old_map.len() - 1] < end);
        }
    }
    let at0 = clamp_pos(at_in);
    let at = if at0 < floor { floor } else { at0 };
    if at != at_in {
        // out of order, or past the largest position: moved
        note_repair();
    }
    let mut end = end;
    map.reserve(n);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            map@.len() == old_map.len() + k,
            start <= floor <= at <= MAX_POS,
            end <= MAX_POS + 1,
            old_end <= end,
            start <= end,
            map_ok(old_map, ByteSpan { start, end: old_end }),
            old_map.len() == 0 ==> floor == start,
            old_map.len() > 0 ==> floor == old_map[old_map.len() - 1],
            forall|i: int| 0 <= i < old_map.len() ==> #[trigger] map@[i] == old_map[i],
            clamp_spec(at_in) <= at,
            forall|i: int|
                old_map.len() <= i < old_map.len() + k ==> #[trigger] map@[i] == plus_spec(
                    at,
                    step_spec(i - old_map.len(), cap),
                ) && map@[i] < end,
        decreases n - k,
    {
        let step = if k < cap { k } else { cap };
        if step > MAX_POS - at {
            // past the largest position: kept at it
            note_repair();
        }
        let v = plus(at, step);
        map.push(v);
        if end <= v {
            end = v + 1;
        }
        k += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < map@.len() implies start <= #[trigger] map@[i] < end by {
            if i < old_map.len() {
                assert(map@[i] == old_map[i]);
                assert(start <= old_map[i] < old_end);
            } else {
                assert(map@[i] == plus_spec(at, step_spec(i - old_map.len(), cap)));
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
                assert(map@[j] == plus_spec(at, step_spec(j - old_map.len(), cap)));
                assert(map@[j] >= at);
            } else {
                assert(map@[i] == plus_spec(at, step_spec(i - old_map.len(), cap)));
                assert(map@[j] == plus_spec(at, step_spec(j - old_map.len(), cap)));
            }
        }
    }
    (map, end)
}

/// A scalar's decoded text and its map: the buffer a decoder fills, one
/// character, string or escape at a time, in source order.
///
/// Every push is clamped to keep the map well formed (`map_wf`, a type
/// invariant), for any positions: a position before the one the last byte
/// came from is moved up to it, an escape before the one before it ends is
/// moved up to that, and nothing past [`MAX_POS`] is kept. The decoders
/// push in source order, so for them nothing moves.
///
/// Each push takes the buffer and gives it back: the type invariant is
/// checked where the buffer is made, so a push is one function from a
/// well formed buffer to a well formed buffer.
#[derive(Debug)]
pub struct ScalarBuf {
    text: String,
    map: Vec<usize>,
    escapes: Vec<ByteSpan>,
    start: usize,
    end: usize,
}

impl ScalarBuf {
    /// The text has one map entry per byte, and the map is well formed.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.start <= MAX_POS
        &&& self.end <= MAX_POS + 1
        &&& self.map@.len() == encode_utf8(self.text@).len()
        &&& map_wf(self.map@, self.escapes@, ByteSpan { start: self.start, end: self.end })
        &&& forall|i: int| 0 <= i < self.escapes@.len() ==> (#[trigger] self.escapes@[i]).end <= MAX_POS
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

    /// The escapes the text decodes.
    pub closed spec fn escapes_view(self) -> Seq<ByteSpan> {
        self.escapes@
    }

    /// An empty buffer for the scalar that starts at source byte `start`
    /// (at most [`MAX_POS`]).
    #[must_use]
    pub fn new(start: usize) -> (r: Self)
        ensures
            r.map_view().len() == 0,
            r.escapes_view().len() == 0,
            r.text_len() == 0,
            r.span_view().start == clamp_spec(start),
    {
        if start > MAX_POS {
            note_repair();
        }
        let start = clamp_pos(start);
        let r = Self {
            text: String::new(),
            map: Vec::new(),
            escapes: Vec::new(),
            start,
            end: start,
        };
        proof {
            assert(encode_utf8(r.text@) =~= Seq::<u8>::empty());
        }
        r
    }

    /// The decoded text.
    #[must_use]
    pub fn text(&self) -> (r: &str)
        ensures
            r@ == self.text_view(),
    {
        self.text.as_str()
    }

    /// The decoded text, by value.
    #[must_use]
    pub fn into_text(self) -> String {
        self.text
    }

    /// The text, its map and its escapes, by value.
    #[must_use]
    pub fn into_parts(self) -> (r: (String, Vec<usize>, Vec<ByteSpan>))
        ensures
            r.1@ == self.map_view(),
            r.2@ == self.escapes_view(),
    {
        (self.text, self.map, self.escapes)
    }

    /// The source byte of each byte of the text.
    #[must_use]
    pub fn map(&self) -> (r: &[usize])
        ensures
            r@ == self.map_view(),
    {
        self.map.as_slice()
    }

    /// The source text of each escape the text decodes, in source order.
    #[must_use]
    pub fn escapes(&self) -> (r: &[ByteSpan])
        ensures
            r@ == self.escapes_view(),
    {
        self.escapes.as_slice()
    }

    /// Where the scalar ends in the source, never before a byte it maps.
    #[must_use]
    pub fn end(&self) -> (r: usize)
        ensures
            r == self.span_view().end,
    {
        self.end
    }

    /// The character `c`, from source byte `at`: each of its bytes maps onto
    /// one byte from `at`, the next after the last.
    #[must_use]
    pub fn push(self, c: char, at: usize) -> (r: Self)
        ensures
            r.text_len() == self.text_len() + encode_scalar_len(c),
            r.span_view().start == self.span_view().start,
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost before = self.text@;
        let n = c.len_utf8();
        let mut text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let end = self.end;
        text.push(c);
        proof {
            encode_utf8_push(before, c);
        }
        let (map, end) = extend_map(map, start, end, at, n, usize::MAX);
        Self { text, map, escapes, start, end }
    }

    /// The text `s`, from source byte `at`: byte `k` maps onto `at + k`.
    #[must_use]
    pub fn push_str(self, s: &str, at: usize) -> (r: Self)
        ensures
            r.text_len() == self.text_len() + encode_utf8(s@).len(),
            r.span_view().start == self.span_view().start,
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost before = self.text@;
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
        text.push_str(s);
        proof {
            encode_utf8_concat(before, s@);
            assert(s.spec_bytes() == encode_utf8(s@));
            assert(text@ == before + s@);
        }
        let (map, end) = extend_map(map, start, end, at, n, usize::MAX);
        Self { text, map, escapes, start, end }
    }

    /// The character `c`, decoded from the escape of `len` bytes at `at`:
    /// each byte of `c` maps onto the escape, the bytes past its end onto
    /// its last byte (`\L` decodes to three bytes from two), so no byte
    /// maps onto the next character. The escape's span is kept in
    /// `escapes`, after the one before it ends.
    #[must_use]
    pub fn push_escape(self, c: char, at: usize, len: usize) -> (r: Self)
        ensures
            r.text_len() == self.text_len() + encode_scalar_len(c),
            r.span_view().start == self.span_view().start,
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost before = self.text@;
        let n = c.len_utf8();
        let mut text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let end = self.end;
        text.push(c);
        proof {
            encode_utf8_push(before, c);
        }
        let cap = if len == 0 { 0 } else { len - 1 };
        // Where the escape may start: not before the one before it ends.
        let seen = escapes.len();
        let esc_floor = if seen == 0 { start } else { escapes[seen - 1].end };
        if at < esc_floor {
            // an escape that would overlap the one before it: moved after it
            note_repair();
        }
        let at = if at < esc_floor { esc_floor } else { at };
        let at = clamp_pos(at);
        let old_len = map.len();
        let ghost old_end = end;
        let (map, end) = extend_map(map, start, end, at, n, cap);
        // The escape starts where its first byte mapped.
        let from = if n > 0 { map[old_len] } else { at };
        if len > MAX_POS - from {
            note_repair();
        }
        let to = plus(from, len);
        let mut escapes = escapes;
        let ghost old_escapes = escapes@;
        escapes.push(ByteSpan { start: from, end: to });
        let end = if end < to { to } else { end };
        proof {
            assert(from >= at);
            assert(from <= MAX_POS);
            let last = escapes@.len() - 1;
            assert(escapes@[last] == ByteSpan { start: from, end: to });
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
        Self { text, map, escapes, start, end }
    }

    /// Removes the last character of the text with its map entries: the
    /// character and the buffer, `None` for empty text.
    #[must_use]
    pub fn pop(self) -> (r: (Option<char>, Self))
        ensures
            r.0 is None ==> r.1.text_len() == 0 && self.text_len() == 0,
            r.0 matches Some(c) ==> r.1.text_len() + encode_scalar_len(c) == self.text_len(),
            r.1.span_view() == self.span_view(),
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost before = self.text@;
        let mut text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let end = self.end;
        let popped = text.pop();
        match popped {
            None => (None, Self { text, map, escapes, start, end }),
            Some(c) => {
                let n = c.len_utf8();
                proof {
                    assert(before =~= before.drop_last().push(before.last()));
                    encode_utf8_push(before.drop_last(), before.last());
                }
                let ghost old_map = map@;
                let mut map = map;
                let mut k = 0;
                while k < n
                    invariant
                        k <= n,
                        n <= old_map.len(),
                        map@.len() + k == old_map.len(),
                        forall|i: int| 0 <= i < map@.len() ==> #[trigger] map@[i] == old_map[i],
                    decreases n - k,
                {
                    let _ = map.pop();
                    k += 1;
                }
                proof {
                    assert forall|i: int, j: int| 0 <= i <= j < map@.len() implies #[trigger] map@[i]
                        <= #[trigger] map@[j] by {
                        assert(old_map[i] <= old_map[j]);
                    }
                    assert forall|i: int| 0 <= i < map@.len() implies start <= #[trigger] map@[i]
                        < end by {
                        assert(map@[i] == old_map[i]);
                    }
                }
                (Some(c), Self { text, map, escapes, start, end })
            },
        }
    }

    /// The scalar ends no earlier than source byte `end`.
    #[must_use]
    pub fn finish(self, end: usize) -> (r: Self)
        ensures
            r.span_view().start == self.span_view().start,
            r.map_view() == self.map_view(),
            r.escapes_view() == self.escapes_view(),
            r.text_len() == self.text_len(),
            end <= MAX_POS ==> r.span_view().end >= end,
    {
        proof {
            use_type_invariant(&self);
        }
        if end > MAX_POS {
            note_repair();
        }
        let to = clamp_pos(end);
        let text = self.text;
        let map = self.map;
        let escapes = self.escapes;
        let start = self.start;
        let old_end = self.end;
        let end = if old_end < to { to } else { old_end };
        Self { text, map, escapes, start, end }
    }
}

/// The host byte right after what produced text byte `inner`: the end of
/// the whole escape for a decoded one (`\u00e9` is six bytes, though `é`
/// maps onto its first two), else one past the map's byte. `None` past the
/// text's end.
pub fn host_end(map: &[usize], escapes: &[ByteSpan], inner: usize) -> (r: Option<usize>)
    ensures
        (inner < map@.len()) == (r is Some),
        r matches Some(e) ==> e >= map@[inner as int] && (map@[inner as int] < usize::MAX ==> e
            > map@[inner as int]),
        r matches Some(e) ==> esc_ok(escapes@) ==> e as int == ee(escapes@, map@[inner as int]),
{
    if inner < map.len() {
        Some(escape_end(escapes, map[inner]))
    } else {
        None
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
pub fn remap(map: &[usize], escapes: &[ByteSpan], host_span: ByteSpan, inner: ByteSpan) -> (r:
    ByteSpan)
    ensures
        r.start <= r.end,
        map@.len() == 0 ==> r.start == host_span.start,
        map@.len() > 0 && inner.start >= map@.len() ==> r.start >= map@[map@.len() - 1]
            && (map@[map@.len() - 1] < usize::MAX ==> r.start > map@[map@.len() - 1]),
        inner.start < map@.len() ==> r.start == map@[inner.start as int],
        map_wf(map@, escapes@, host_span) ==> {
            &&& host_span.start <= r.start <= r.end <= host_span.end
            &&& map@.len() > 0 && inner.start >= map@.len() ==> r.start as int == ee(
                escapes@,
                map@[map@.len() - 1],
            )
            &&& map@.len() > 0 && 0 < inner.end <= map@.len() && inner.start < inner.end ==> r.end
                as int == ee(escapes@, map@[inner.end - 1])
        },
{
    let n = map.len();
    if n == 0 {
        let s = host_span.start;
        let e = host_span.end;
        return ByteSpan { start: s, end: if e < s { s } else { e } };
    }
    let after_last = escape_end(escapes, map[n - 1]);
    let start = if inner.start < n { map[inner.start] } else { after_last };
    let last_in = if inner.end == 0 { 0 } else { inner.end - 1 };
    let end = if last_in < n { escape_end(escapes, map[last_in]) } else { after_last };
    let end = if end < start { start } else { end };
    proof {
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

/// A query cut out of a scalar: the map of its text, the source text of the
/// escapes it holds, and its span.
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
/// and the escapes inside that span. `None` when nothing is left.
///
/// Proved: the map is the scalar's from `lead` to `len - trail`, and map,
/// escapes and span are well formed (`map_wf`). The escapes dropped
/// are before the span's start (a leading line break written as `\n`) or after
/// its end: no byte of the query maps onto one or into one.
#[expect(
    clippy::too_many_lines,
    reason = "two loops, each with the proof that it keeps the map well formed"
)]
pub fn query_map(buf: &ScalarBuf, lead: usize, trail: usize) -> (r: Option<QueryMap>)
    ensures
        r matches Some(q) ==> {
            &&& q.map@.len() > 0
            &&& lead < buf.map_view().len() && trail < buf.map_view().len() - lead
            &&& q.map@ == buf.map_view().subrange(lead as int, buf.map_view().len() - trail)
            &&& map_wf(q.map@, q.escapes@, q.span)
            &&& q.span.start == q.map@[0]
        },
{
    proof {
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
    while i < to
        invariant
            lead <= i <= to <= n,
            n == all@.len(),
            map@ == all@.subrange(lead as int, i as int),
        decreases to - i,
    {
        map.push(all[i]);
        i += 1;
        proof {
            assert(map@ =~= all@.subrange(lead as int, i as int));
        };
    }
    let first = map[0];
    let last = map[map.len() - 1];
    proof {
        assert(map@[0] == all@[lead as int]);
        assert(map@[map@.len() - 1] == all@[to - 1]);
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
    let ghost kept = Seq::<int>::empty();
    while j < all_escapes.len()
        invariant
            j <= all_escapes@.len(),
            all_escapes@ == buf.escapes_view(),
            map_wf(buf.map_view(), buf.escapes_view(), buf.span_view()),
            span == (ByteSpan { start: first, end }),
            escapes@.len() <= j,
            forall|a: int|
                0 <= a < escapes@.len() ==> span.start <= (#[trigger] escapes@[a]).start
                    <= escapes@[a].end <= span.end,
            // each kept escape is one of the first `j`, in order
            forall|a: int|
                #![trigger escapes@[a]]
                0 <= a < escapes@.len() ==> exists|b: int|
                    0 <= b < j && (#[trigger] all_escapes@[b]) == escapes@[a],
            forall|a: int, b: int|
                0 <= a < b < escapes@.len() ==> (#[trigger] escapes@[a]).end
                    <= (#[trigger] escapes@[b]).start,
        decreases all_escapes.len() - j,
    {
        let e_start = all_escapes[j].start;
        let e_end = all_escapes[j].end;
        proof {
            assert(all_escapes@[j as int].start <= all_escapes@[j as int].end);
        }
        if first <= e_start && e_end <= end {
            proof {
                // sorted with every escape kept before it: it starts where they end or later
                assert forall|a: int| 0 <= a < escapes@.len() implies (#[trigger] escapes@[a]).end
                    <= e_start by {
                    let b = choose|b: int| 0 <= b < j && (#[trigger] all_escapes@[b]) == escapes@[a];
                    assert(all_escapes@[b].end <= all_escapes@[j as int].start);
                }
            }
            let ghost old_kept = escapes@;
            escapes.push(ByteSpan { start: e_start, end: e_end });
            proof {
                let last = old_kept.len() as int;
                assert(escapes@[last] == ByteSpan { start: e_start, end: e_end });
                assert(all_escapes@[j as int] == escapes@[last]);
                assert(span.start == first && span.end == end);
                assert forall|a: int| 0 <= a < escapes@.len() implies span.start
                    <= (#[trigger] escapes@[a]).start <= escapes@[a].end <= span.end by {
                    if a < last {
                        assert(escapes@[a] == old_kept[a]);
                        assert(span.start <= old_kept[a].start <= old_kept[a].end <= span.end);
                    } else {
                        assert(escapes@[a].start == e_start && escapes@[a].end == e_end);
                    }
                }
                assert forall|a: int| #![trigger escapes@[a]] 0 <= a < escapes@.len() implies exists|b: int|
                    0 <= b < j + 1 && (#[trigger] all_escapes@[b]) == escapes@[a] by {
                    if a < last {
                        assert(escapes@[a] == old_kept[a]);
                        let b = choose|b: int|
                            0 <= b < j && (#[trigger] all_escapes@[b]) == old_kept[a];
                        assert(0 <= b < j + 1 && all_escapes@[b] == escapes@[a]);
                    } else {
                        assert(0 <= j < j + 1 && all_escapes@[j as int] == escapes@[a]);
                    }
                }
                assert forall|a: int, b: int| 0 <= a < b < escapes@.len() implies (
                #[trigger] escapes@[a]).end <= (#[trigger] escapes@[b]).start by {
                    if b == last {
                        assert(escapes@[a] == old_kept[a]);
                    } else {
                        assert(escapes@[a] == old_kept[a]);
                        assert(escapes@[b] == old_kept[b]);
                    }
                }
            };
        }
        j += 1;
    }
    Some(QueryMap { map, escapes, span })
}

/// `clamp_pos`, in a contract.
pub open spec fn clamp_spec(at: usize) -> usize {
    if at > MAX_POS { MAX_POS } else { at }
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
        Self::new(0)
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

    /// `map_wf`, as a plain function.
    fn well_formed(buf: &ScalarBuf, start: usize) -> bool {
        let (map, escapes, end) = (buf.map(), buf.escapes(), buf.end());
        map.len() == buf.text().len()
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
            let mut buf = ScalarBuf::new(start);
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
        let buf = ScalarBuf::new(usize::MAX)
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
        let buf = ScalarBuf::new(10)
            .push('a', 10)
            .push_str("bc", 11)
            .push_escape('é', 13, 6)
            .push('d', 19)
            .finish(20);
        assert_eq!(buf.text(), "abcéd");
        assert_eq!(buf.map(), [10, 11, 12, 13, 14, 19]);
        assert_eq!(buf.escapes(), [ByteSpan::new(13, 19)]);
        assert_eq!(buf.end(), 20);
        assert_eq!(escape_end(buf.escapes(), 13), 19);
        assert_eq!(escape_end(buf.escapes(), 12), 13);
        assert_eq!(escape_end(buf.escapes(), 19), 20);
        assert_eq!(escape_end(&[], usize::MAX), usize::MAX);
        assert_eq!(crate::tide::repair::thread_repairs(), repairs);
    }

    /// A position out of order is moved, and the move is counted: what the
    /// decoder tests and the fuzz targets hold at zero.
    #[test]
    fn a_moved_position_is_a_repair() {
        let count = crate::tide::repair::thread_repairs;
        let before = count();
        let buf = ScalarBuf::new(10).push('a', 12).push('b', 11);
        assert_eq!(buf.map(), [12, 12]);
        assert_eq!(count(), before + 1);
        let buf = buf.push_escape('c', 14, 4).push_escape('d', 15, 2);
        assert_eq!(
            buf.escapes(),
            [ByteSpan::new(14, 18), ByteSpan::new(18, 20)]
        );
        assert_eq!(count(), before + 2);
    }

    /// `escape_end` is `partition_point`'s answer, which it replaces, on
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
            let mut buf = ScalarBuf::new(3);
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
        let buf = ScalarBuf::new(0)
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
        assert!(query_map(&ScalarBuf::new(0), 0, 0).is_none());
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
