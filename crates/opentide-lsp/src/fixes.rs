//! "Fix all", proved with Verus (#2665, `.agents/skills/verus/SKILL.md`): which
//! of a document's suggestions are applied as one edit, and the range a
//! suggestion replaces.
//!
//! The editor refuses, or corrupts, a workspace edit whose text edits
//! overlap, so the edits `select_disjoint` keeps are, for every input:
//!
//! - **each a diagnostic's own**: indices into the suggestions, each valid,
//!   each at most once, so an edit is a suggestion's range with that
//!   suggestion's text;
//! - **sorted and pairwise disjoint**: each ends no later than the next one
//!   starts, and starts no later than it.
//!
//! The input is expected sorted by start (`handlers::fix_all` sorts it); the
//! proof does not rely on that: a suggestion that is out of order is dropped
//! like an overlapping one. `narrowed` is the range a suggestion replaces
//! when it keeps a stage's arguments (#887): inside the diagnostic's range,
//! and on its first line, unless it is the range itself. A normal build erases
//! the specs and proofs.

use crate::edit::Pos;
use vstd::prelude::*;

/// A range of an editor text: `start` up to, not including, `end`.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Span {
    /// Where it starts.
    pub start: Pos,
    /// Where it ends.
    pub end: Pos,
}

/// `a` is before `b`, as the code compares the pairs.
#[verus_spec(r => ensures r == pos_lt(a, b))]
fn before(a: Pos, b: Pos) -> bool {
    a.line < b.line || (a.line == b.line && a.character < b.character)
}

/// The suggestions kept as one edit, as indices into `spans`, in the order
/// they apply: each suggestion that starts at or after the end of the one
/// kept before it, and no earlier than it starts.
///
/// The contract holds for every `spans`, and it reads as "sorted and disjoint"
/// for spans whose start is at or before their end, as an LSP range's is (the
/// diagnostics' and quick fixes' ranges this is given). A span that ends before
/// it starts is not refused: the next kept one starts at or after its end, as
/// written, which does not make it a range.
#[expect(clippy::len_zero, reason = "Verus reasons about `len`, not `is_empty`")]
#[verus_spec(kept =>
    ensures
        forall|k: int| 0 <= k < kept.len() ==> #[trigger] kept@[k] < spans.len(),
        forall|a: int, b: int|
            0 <= a < b < kept.len() ==> #[trigger] kept@[a] < #[trigger] kept@[b],
        forall|a: int, b: int|
            0 <= a < b < kept.len() ==> pos_le(
                spans@[#[trigger] kept@[a] as int].end,
                spans@[#[trigger] kept@[b] as int].start,
            ),
        forall|a: int, b: int|
            0 <= a < b < kept.len() ==> pos_le(
                spans@[#[trigger] kept@[a] as int].start,
                spans@[#[trigger] kept@[b] as int].start,
            ),
)]
pub fn select_disjoint(spans: &[Span]) -> Vec<usize> {
    let mut kept: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= spans.len(),
            forall|k: int| 0 <= k < kept.len() ==> #[trigger] kept@[k] < i,
            forall|a: int, b: int|
                0 <= a < b < kept.len() ==> #[trigger] kept@[a] < #[trigger] kept@[b],
            forall|a: int, b: int|
                0 <= a < b < kept.len() ==> pos_le(
                    spans@[#[trigger] kept@[a] as int].end,
                    spans@[#[trigger] kept@[b] as int].start,
                ),
            forall|a: int, b: int|
                0 <= a < b < kept.len() ==> pos_le(
                    spans@[#[trigger] kept@[a] as int].start,
                    spans@[#[trigger] kept@[b] as int].start,
                ),
        decreases spans.len() - i,
    ))]
    while i < spans.len() {
        let start = spans[i].start;
        let fits = if kept.len() == 0 {
            true
        } else {
            let last = spans[kept[kept.len() - 1]];
            !before(start, last.end) && !before(start, last.start)
        };
        if fits {
            proof! {
                let n = kept.len() as int;
                if n > 0 {
                    let last = spans@[kept@[n - 1] as int];
                    assert(pos_le(last.end, start) && pos_le(last.start, start));
                    assert forall|a: int| 0 <= a < n implies pos_le(
                        spans@[#[trigger] kept@[a] as int].end,
                        start,
                    ) by {
                        if a < n - 1 {
                            assert(pos_le(
                                spans@[kept@[a] as int].end,
                                spans@[kept@[n - 1] as int].start,
                            ));
                        }
                    }
                    assert forall|a: int| 0 <= a < n implies pos_le(
                        spans@[#[trigger] kept@[a] as int].start,
                        start,
                    ) by {
                        if a < n - 1 {
                            assert(pos_le(
                                spans@[kept@[a] as int].start,
                                spans@[kept@[n - 1] as int].start,
                            ));
                        }
                    }
                }
            }
            kept.push(i);
        }
        i += 1;
    }
    kept
}

/// The range a suggestion replaces when it replaces the `units` UTF-16 units
/// of the word its stage starts with, on the stage's first line: from the
/// range's start, never past its end. The range itself when the word would
/// end after it.
#[expect(
    clippy::cast_possible_truncation,
    reason = "`units` is at most `u32::MAX` there"
)]
#[verus_spec(r =>
    ensures
        r.start == range.start,
        pos_le(r.end, range.end) || r == range,
        r == range || r.end.line == range.start.line,
)]
pub fn narrowed(range: Span, units: usize) -> Span {
    let units = if units > u32::MAX as usize {
        u32::MAX
    } else {
        units as u32
    };
    let character = if range.start.character > u32::MAX - units {
        u32::MAX
    } else {
        range.start.character + units
    };
    let end = Pos {
        line: range.start.line,
        character,
    };
    // Never past the diagnostic's own end.
    if before(range.end, end) {
        range
    } else {
        Span {
            start: range.start,
            end,
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `a` is at or before `b`: by line, then by column.
pub open spec fn pos_le(a: Pos, b: Pos) -> bool {
    a.line < b.line || (a.line == b.line && a.character <= b.character)
}

/// `a` is before `b`.
pub open spec fn pos_lt(a: Pos, b: Pos) -> bool {
    a.line < b.line || (a.line == b.line && a.character < b.character)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Pos, Span, narrowed, select_disjoint};

    /// `fix_all`'s selection before the proof: sorted by start, an edit that
    /// starts before the last kept one's end is left for another run.
    fn reference(spans: &[Span]) -> Vec<usize> {
        let mut order: Vec<usize> = (0..spans.len()).collect();
        order.sort_by_key(|&i| (spans[i].start.line, spans[i].start.character));
        let mut kept = Vec::new();
        let mut last_end: Option<Pos> = None;
        for i in order {
            if last_end.is_some_and(|end| {
                (spans[i].start.line, spans[i].start.character) < (end.line, end.character)
            }) {
                continue;
            }
            last_end = Some(spans[i].end);
            kept.push(i);
        }
        kept
    }

    fn pos(line: u32, character: u32) -> Pos {
        Pos { line, character }
    }

    /// A small deterministic generator (xorshift), so the cases repeat.
    fn spans(seed: u64, count: u64) -> Vec<Span> {
        let mut state = seed;
        let mut next = |below: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state % below).unwrap_or(0)
        };
        (0..count)
            .map(|_| {
                let start = pos(next(4), next(8));
                let end = pos(start.line + next(2), start.character + next(6));
                Span { start, end }
            })
            .collect()
    }

    #[test]
    fn the_selection_is_what_sorting_then_filtering_kept() {
        for seed in 1..2000u64 {
            let spans = spans(seed * 0x9E37_79B9 + 1, seed % 9);
            let mut sorted: Vec<Span> = spans.clone();
            sorted.sort_by_key(|s| (s.start.line, s.start.character));
            let order: Vec<usize> = {
                let mut order: Vec<usize> = (0..spans.len()).collect();
                order.sort_by_key(|&i| (spans[i].start.line, spans[i].start.character));
                order
            };
            let by_kernel: Vec<usize> = select_disjoint(&sorted)
                .into_iter()
                .map(|k| order[k])
                .collect();
            assert_eq!(by_kernel, reference(&spans), "{seed}");
        }
    }

    #[test]
    fn the_selection_is_sorted_and_disjoint_even_for_input_out_of_order() {
        for seed in 1..2000u64 {
            let spans = spans(seed * 0xD1B5_4A32 + 7, seed % 9);
            let kept = select_disjoint(&spans);
            for (a, &i) in kept.iter().enumerate() {
                for &j in &kept[a + 1..] {
                    assert!(i < j);
                    assert!(
                        (spans[i].end.line, spans[i].end.character)
                            <= (spans[j].start.line, spans[j].start.character)
                    );
                }
            }
        }
    }

    #[test]
    fn a_narrowed_range_is_the_word_or_the_range() {
        let range = Span {
            start: pos(2, 4),
            end: pos(2, 10),
        };
        let word = narrowed(range, 3);
        assert_eq!((word.end.line, word.end.character), (2, 7));
        // A word past the range's end, or past a line's width, keeps the range.
        let long = narrowed(range, 30);
        assert_eq!((long.end.line, long.end.character), (2, 10));
        let max = narrowed(range, usize::MAX);
        assert_eq!((max.end.line, max.end.character), (2, 10));
        let multi = Span {
            start: pos(2, 4),
            end: pos(5, 1),
        };
        let word = narrowed(multi, 3);
        assert_eq!((word.end.line, word.end.character), (2, 7));
    }
}
