//! The indented blocks of a text, proved with Verus (#2929,
//! `.agents/skills/verus/SKILL.md`): the folding ranges of `textDocument/foldingRange`
//! and the block that encloses a line for `textDocument/selectionRange`.
//!
//! Both read a text as its lines' indents (`None` for a blank line, which
//! belongs to the block around it). For every `indents`, the proof gives
//! what the handlers index with:
//!
//! - **`fold_ends`**: a fold ends on a line after its start and inside the
//!   text, `start < end < len`, so a fold can be sent as it is;
//! - **`enclosing`**: the enclosing block of a line `line` (clamped to the
//!   last line) is `parent <= line <= end < len`, so no `spans[...]` index
//!   can fall off the lines.
//!
//! `fold_ends` takes one pass over the lines with a stack of the open
//! blocks: each line is pushed once and popped once, so its work is linear in
//! the lines (the proof covers the bounds; the work is held by
//! `a_deepening_indent_folds_in_linear_time`). A normal build erases the
//! specs and proofs.

use vstd::prelude::*;

/// The folds of `indents`: for each line that starts one, the line it ends
/// on. A line starts a fold when a later line is indented deeper than it
/// before a line that is not (a blank line has no indent and is skipped); it
/// ends on the last such deeper line.
#[expect(
    clippy::too_many_lines,
    clippy::len_zero,
    clippy::manual_unwrap_or_default,
    reason = "Verus reasons about `len`, not `is_empty`, has no `unwrap_or_default`, and the loops carry their invariants"
)]
#[verus_spec(ends =>
    ensures
        ends.len() == indents.len(),
        forall|i: int| 0 <= i < ends.len() ==> end_ok(i, #[trigger] ends@[i], indents.len() as int),
)]
pub fn fold_ends(indents: &[Option<usize>]) -> Vec<Option<usize>> {
    let n = indents.len();
    let mut ends: Vec<Option<usize>> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            ends.len() == k,
            forall|i: int| 0 <= i < ends.len() ==> #[trigger] ends@[i].is_none(),
        decreases n - k,
    ))]
    while k < n {
        ends.push(None);
        k += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < ends.len() implies end_ok(i, #[trigger] ends@[i], n as int) by {
            assert(ends@[i].is_none());
        }
    }
    // The lines that start a block still open, from the shallowest: each is
    // indented deeper than the one below it.
    let mut open: Vec<usize> = Vec::new();
    // The last line with an indent seen so far.
    let mut last: usize = 0;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= n,
            n == indents.len(),
            ends.len() == n,
            n == 0 || last < n,
            forall|k: int| 0 <= k < open.len() ==> #[trigger] open@[k] < j,
            forall|i: int| 0 <= i < ends.len() ==> end_ok(i, #[trigger] ends@[i], n as int),
        decreases n - j,
    ))]
    while j < n {
        if let Some(indent) = indents[j] {
            // A line no deeper than a block's start ends that block.
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j < n,
                    n == indents.len(),
                    ends.len() == n,
                    n == 0 || last < n,
                    forall|k: int| 0 <= k < open.len() ==> #[trigger] open@[k] < j,
                    forall|i: int| 0 <= i < ends.len() ==> end_ok(i, #[trigger] ends@[i], n as int),
                decreases open.len(),
            ))]
            while open.len() > 0 {
                let top = open[open.len() - 1];
                let top_indent = match indents[top] {
                    Some(x) => x,
                    None => 0,
                };
                if top_indent < indent {
                    break;
                }
                open.pop();
                if top < last {
                    proof_decl! { let ghost before = ends@; }
                    ends.set(top, Some(last));
                    proof! {
                        assert forall|i: int| 0 <= i < ends.len() implies end_ok(
                            i,
                            #[trigger] ends@[i],
                            n as int,
                        ) by {
                            if i != top as int {
                                assert(ends@[i] == before[i]);
                            }
                        }
                    }
                }
            }
            open.push(j);
            last = j;
        }
        j += 1;
    }
    // The end of the text ends every block still open.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j == n,
            n == indents.len(),
            ends.len() == n,
            n == 0 || last < n,
            forall|k: int| 0 <= k < open.len() ==> #[trigger] open@[k] < j,
            forall|i: int| 0 <= i < ends.len() ==> end_ok(i, #[trigger] ends@[i], n as int),
        decreases open.len(),
    ))]
    while open.len() > 0 {
        let top = open[open.len() - 1];
        open.pop();
        if top < last {
            proof_decl! { let ghost before = ends@; }
            ends.set(top, Some(last));
            proof! {
                assert forall|i: int| 0 <= i < ends.len() implies end_ok(
                    i,
                    #[trigger] ends@[i],
                    n as int,
                ) by {
                    if i != top as int {
                        assert(ends@[i] == before[i]);
                    }
                }
            }
        }
    }
    ends
}

/// The block that encloses `line` (the last line, if it is past the end):
/// from the nearest line above it that is indented less (itself, if none) to
/// the last line indented deeper than that one before a line that is not, or
/// `line` if that comes first. `indents` is not empty.
#[expect(
    clippy::manual_unwrap_or_default,
    clippy::collapsible_if,
    reason = "Verus has no `unwrap_or_default` and no `let` chains"
)]
#[verus_spec(r =>
    requires
        indents.len() > 0,
    ensures
        r.0 < indents.len(),
        r.0 <= (if line < indents.len() { line } else { (indents.len() - 1) as usize }),
        (if line < indents.len() { line } else { (indents.len() - 1) as usize }) <= r.1,
        r.1 < indents.len(),
)]
pub fn enclosing(indents: &[Option<usize>], line: usize) -> (usize, usize) {
    let n = indents.len();
    let line = if line < n { line } else { n - 1 };
    let indent = match indents[line] {
        Some(x) => x,
        None => 0,
    };
    let mut parent = line;
    let mut i = line;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= line,
            line < n,
            n == indents.len(),
            parent <= line,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        if let Some(p) = indents[i] {
            if p < indent {
                parent = i;
                break;
            }
        }
    }
    let parent_indent = match indents[parent] {
        Some(x) => x,
        None => 0,
    };
    let mut end = line;
    let mut j = parent + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            parent < n,
            n == indents.len(),
            line <= end,
            end < n,
            j <= n,
        decreases n - j,
    ))]
    while j < n {
        if let Some(c) = indents[j] {
            if c <= parent_indent {
                break;
            }
            if j > end {
                end = j;
            }
        }
        j += 1;
    }
    (parent, end)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A fold of line `i` ends inside the text of `n` lines, after `i`.
pub open spec fn end_ok(i: int, end: Option<usize>, n: int) -> bool {
    match end {
        Some(e) => i < e && e < n,
        None => true,
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{enclosing, fold_ends};

    /// Every `indents` of `len` lines over a blank line and three indents.
    fn every(len: usize) -> Vec<Vec<Option<usize>>> {
        let mut all = vec![Vec::new()];
        for _ in 0..len {
            all = all
                .into_iter()
                .flat_map(|prefix| {
                    [None, Some(0), Some(1), Some(2)].map(|indent| {
                        let mut next = prefix.clone();
                        next.push(indent);
                        next
                    })
                })
                .collect();
        }
        all
    }

    /// The folds as the handler first wrote them: for each line, scan on
    /// until a line that is not deeper (quadratic).
    fn naive_ends(indents: &[Option<usize>]) -> Vec<Option<usize>> {
        let mut ends = vec![None; indents.len()];
        for (i, indent) in indents.iter().enumerate() {
            let Some(indent) = indent else { continue };
            for (j, child) in indents.iter().enumerate().skip(i + 1) {
                let Some(child) = child else { continue };
                if child > indent {
                    ends[i] = Some(j);
                } else {
                    break;
                }
            }
        }
        ends
    }

    /// The enclosing block as the handler first wrote it, then `max` with the line.
    fn naive_enclosing(indents: &[Option<usize>], line: usize) -> (usize, usize) {
        let line = line.min(indents.len() - 1);
        let indent = indents[line].unwrap_or(0);
        let mut parent = line;
        for i in (0..line).rev() {
            if let Some(p) = indents[i]
                && p < indent
            {
                parent = i;
                break;
            }
        }
        let parent_indent = indents[parent].unwrap_or(0);
        let mut end = parent;
        for (j, child) in indents.iter().enumerate().skip(parent + 1) {
            if let Some(child) = child {
                if *child <= parent_indent {
                    break;
                }
                end = j;
            }
        }
        (parent, end.max(line))
    }

    #[test]
    fn the_folds_are_those_of_the_quadratic_scan_for_every_short_text() {
        for len in 0..=7 {
            for indents in every(len) {
                assert_eq!(fold_ends(&indents), naive_ends(&indents), "{indents:?}");
            }
        }
    }

    #[test]
    fn the_enclosing_block_is_that_of_the_scan_for_every_short_text_and_line() {
        for len in 1..=6 {
            for indents in every(len) {
                for line in 0..len + 2 {
                    assert_eq!(
                        enclosing(&indents, line),
                        naive_enclosing(&indents, line),
                        "{indents:?} line {line}"
                    );
                }
            }
        }
    }
}
