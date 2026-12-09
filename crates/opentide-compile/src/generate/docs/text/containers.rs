//! The containers around a fence, as `escape_html`'s line rules read them (#3347).
//!
//! [`blocks`](super::blocks) proves that `escape_html` finds fences by a state
//! machine on bytes (`eh`: `fence_open`, `fence_close`) and puts every later fence
//! in doubt when a line outside a fence *could* open one (`lf`). This module states
//! how a renderer reads the container markers of a line before it reads a fence,
//! and proves that the line rules cover it. The renderer is not run here: its
//! reading is a spec written down on its own (`item_end`, `cstart`, `ropen`,
//! `rclose`), from CommonMark and GFM, and the proofs are about that reading.
//!
//! **The reading** (CommonMark 0.31, GFM 0.29):
//!
//! - *Fenced code* (4.5): a fence opens on a line of at most three spaces, then a
//!   run of at least three backticks or tildes (a backtick fence's info string has
//!   no backtick), and closes on a line of at most three spaces, a run of the same
//!   character at least as long, and only spaces and tabs.
//! - *Footnote definitions* (GFM, remark-gfm, pulldown-cmark's footnotes): a line
//!   that starts `[^label]:` holds the blocks that follow the label, a fence
//!   among them (`fn_item`: label bytes up to a `]` that no backslash escapes).
//! - *Block quotes* (5.1) and *list items* (5.2, 5.3): a block quote marker is a
//!   `>`; a list marker is a bullet (`-`, `+`, `*`) or one to nine digits and a
//!   `.` or `)`; the marker is followed by spaces, which with the indentation of a
//!   continuation line make up the item's content offset. A fence inside the
//!   container opens on what is left of the line once these markers and their
//!   white space are taken off (`cstart`), and a fenced block opened there is
//!   closed by the same reading of a later line.
//! - A fence at the start of the line is in no container: a line of a quote or a
//!   list item that goes on after it ends the container, and a fenced block that
//!   opened at column 0 holds every following line as it is (a `>` line is code)
//!   until the closing line, which is read with no container markers.
//!
//! The reading takes more than CommonMark does, which only makes the claims
//! below stronger: a space or a tab is an item on its own, however many (CommonMark
//! allows three before a fence and the content offset of a list item); a `>` or a
//! bullet is a marker whatever follows it (CommonMark wants a space after a bullet);
//! a list item may begin in the middle of a line, after any other marker (a nested
//! list). What it leaves out: definition lists (pulldown-cmark's extension,
//! which remark-gfm, the site's reader, does not read), HTML blocks, and front
//! matter. An HTML block holds no fence of its own only in `escape_html`'s
//! output, where `lt_free` stops one from starting; on the input a `<div>`
//! block does swallow a fence-like line, and the writer escapes that line like
//! any other. Front matter (`---` or `+++`) is a block only at the start of a
//! document, which the text `escape_html` reads, inside a page, never starts
//! (`text::escape_html`; held by `prose_never_starts_a_page`); `pulldown-cmark`'s
//! metadata option reads it after any block, so the property test leaves it
//! out.
//!
//! **Proved:**
//!
//! - *Container fences* (`lemma_ropen`): a renderer opens a fence after container
//!   markers (`cstart` past the start of the line) only on a line `lf` flags, and
//!   a line that opens a fence at its first byte is read the same, so `eh`'s
//!   `fence_open` is what the renderer finds there.
//! - *No doubt* (`lemma_quiet`): when `lf` flags no line `eh` reads outside a
//!   fence (`quiet`), the renderer's openings, closings and lines inside a fence
//!   (`rfl`) are the lines `fence_open` and `fence_close` found (`mfl`), and `eh`
//!   copies exactly those lines and escapes the others (`lemma_mfl_eh`).
//! - *Table rows* (`lemma_row`): a row is cut into cells at `|` (GFM 4.10; here at
//!   every `|`, escaped or not). A line with no `|` is one cell, the whole line,
//!   which is where `escape_html` keeps the spans of a line; a line with a `|` is
//!   written with no spans (`doubtful`), so no `<` of it depends on where the
//!   cells begin.
//!
//! What is not proved: that a renderer's block structure is this reading (the
//! `pulldown-cmark` property tests in `text::tests` hold it), and that the lines
//! after a line `lf` flags read as they do here: from the first flagged line the
//! writer trusts no fence, and `mfl` and `rfl` are not compared after it.

#[cfg(verus_keep_ghost)]
use super::blocks::{
    cand, doubtful, eh, esc_open, esc_out, fence_close, fence_open, fscan, ldig, lemma_cand_fscan,
    lemma_ldig, lemma_lf_cand, lemma_line_end, lemma_lrun, lf, lf_in, lf0, line_end, lrun, starts3,
};
#[cfg(verus_keep_ghost)]
use super::html::{et, lemma_et_free, lt_free};
use vstd::prelude::*;

verus! {

// ---- the container markers of a line ----

/// The first `]` of `s[i..e]` that no backslash escapes (a backslash and the byte
/// after it are one step), or `e`.
pub(crate) open spec fn lab_esc(s: Seq<u8>, i: int, e: int) -> int
    decreases e - i,
{
    if i >= e {
        e
    } else if s[i] == 93u8 {
        i
    } else if s[i] == 92u8 {
        if i + 1 >= e {
            e
        } else {
            lab_esc(s, i + 2, e)
        }
    } else {
        lab_esc(s, i + 1, e)
    }
}

/// A footnote definition's label starts at `s[j]` (GFM, remark-gfm,
/// pulldown-cmark): `[^`, label bytes up to a `]` that nothing escapes, and a
/// `:`. (The renderers refuse a label with white space or a `[`; taking any
/// bytes lets the reading take more.)
pub(crate) open spec fn fn_item(s: Seq<u8>, j: int, e: int) -> bool {
    s[j] == 91u8 && j + 1 < e && s[j + 1] == 94u8 && lab_esc(s, j + 2, e) + 1 < e && s[lab_esc(
        s,
        j + 2,
        e,
    ) + 1] == 58u8
}

/// The index after the label's `:`.
pub(crate) open spec fn fn_item_end(s: Seq<u8>, j: int, e: int) -> int {
    lab_esc(s, j + 2, e) + 2
}

proof fn lemma_lab_esc(s: Seq<u8>, i: int, e: int)
    requires
        i <= e,
    ensures
        i <= lab_esc(s, i, e) <= e,
        lab_esc(s, i, e) < e ==> s[lab_esc(s, i, e)] == 93u8,
    decreases e - i,
{
    if i < e && s[i] != 93u8 {
        if s[i] == 92u8 {
            if i + 1 < e {
                lemma_lab_esc(s, i + 2, e);
            }
        } else {
            lemma_lab_esc(s, i + 1, e);
        }
    }
}

/// The end of the container marker or the white space that starts at `j` in the
/// line `s[..e]`, or `j` when none does (CommonMark 5.1, 5.2, 5.3): a space or a
/// tab (indentation, the white space after a marker), a `>`, a bullet, or one to
/// nine digits and a `.` or `)`.
pub(crate) open spec fn item_end(s: Seq<u8>, j: int, e: int) -> int {
    if j < 0 || j >= e || j >= s.len() {
        j
    } else if s[j] == 32u8 || s[j] == 9u8 || s[j] == 62u8 || s[j] == 45u8 || s[j] == 42u8
        || s[j] == 43u8 {
        j + 1
    } else if fn_item(s, j, e) {
        fn_item_end(s, j, e)
    } else if 1 <= ldig(s, j, e) && ldig(s, j, e) <= 9 && j + ldig(s, j, e) < e && (s[j + ldig(
        s,
        j,
        e,
    )] == 46u8 || s[j + ldig(s, j, e)] == 41u8) {
        j + ldig(s, j, e) + 1
    } else {
        j
    }
}

/// Where the content of the line `s[..e]` starts, read from `j`: past every
/// marker and white space that follows one another.
pub(crate) open spec fn cstart(s: Seq<u8>, j: int, e: int) -> int
    decreases e - j,
{
    let m = item_end(s, j, e);
    if j < e && m > j && m <= e {
        cstart(s, m, e)
    } else {
        j
    }
}

/// The fence a renderer opens on the line `s[a..e]` outside a fence: the one the
/// content after the container markers opens.
pub(crate) open spec fn ropen(s: Seq<u8>, a: int, e: int) -> Option<(u8, int)> {
    fence_open(s, cstart(s, a, e), e)
}


/// The line `s[a..e]` closes the renderer's fence of `n` bytes `c`. A fence that
/// opened in no container is closed by a line read with no container markers
/// (the `>` lines inside it are code); one that opened in a container, by the
/// content of the line after its markers (the container ending, which also
/// closes it, is not modelled).
pub(crate) open spec fn rclose(s: Seq<u8>, a: int, e: int, c: u8, n: int, q: bool) -> bool {
    if q {
        fence_close(s, cstart(s, a, e), e, c, n)
    } else {
        fence_close(s, a, e, c, n)
    }
}

/// `item_end` stays in the line and moves on, or stays where it is.
proof fn lemma_item_end(s: Seq<u8>, j: int, e: int)
    requires
        0 <= j <= e <= s.len(),
    ensures
        item_end(s, j, e) == j || (j < e && j < item_end(s, j, e) <= e),
{
    lemma_ldig(s, j, e);
    if j + 1 < e {
        lemma_lab_esc(s, j + 2, e);
    }
}

/// The content starts in the line.
proof fn lemma_cstart_range(s: Seq<u8>, j: int, e: int)
    requires
        0 <= j <= e <= s.len(),
    ensures
        j <= cstart(s, j, e) <= e,
    decreases e - j,
{
    lemma_item_end(s, j, e);
    let m = item_end(s, j, e);
    if j < e && m > j && m <= e {
        lemma_cstart_range(s, m, e);
    }
}

/// A line whose content, after the container markers read from `j`, starts with
/// three backticks or tildes, is one `lf` flags from `j`: `lf` skips the same
/// markers and white space.
proof fn lemma_cstart_lf(s: Seq<u8>, j: int, e: int)
    requires
        0 <= j <= e <= s.len(),
        starts3(s, cstart(s, j, e), e),
    ensures
        lf_in(s, j, e),
    decreases e - j,
{
    lemma_item_end(s, j, e);
    lemma_ldig(s, j, e);
    let m = item_end(s, j, e);
    if j < e && m > j && m <= e {
        lemma_cstart_lf(s, m, e);
        if s[j] == 32u8 || s[j] == 9u8 || s[j] == 62u8 || s[j] == 45u8 || s[j] == 42u8 || s[j]
            == 43u8 {
            assert(m == j + 1);
        } else if fn_item(s, j, e) {
            // The label ends at `k`; `lf` from after the `:` holds by the
            // induction, so it holds from `[^`: a place `cand` at or after `k`.
            let k = lab_esc(s, j + 2, e);
            lemma_lab_esc(s, j + 2, e);
            assert(m == k + 2);
            lemma_lf_cand(s, m, e);
            if lf0(s, m, e) {
                assert(cand(s, k, e));
                lemma_cand_fscan(s, j + 2, k, e);
            } else {
                let k2 = choose|k2: int| m <= k2 < e && #[trigger] cand(s, k2, e);
                lemma_cand_fscan(s, j + 2, k2, e);
            }
        } else {
            assert(ldig(s, j, e) > 0);
            assert(m == j + ldig(s, j, e) + 1);
        }
    } else {
        assert(cstart(s, j, e) == j);
        assert(j + 3 <= e);
        assert(ldig(s, j, e) == 0);
    }
}

/// A line that opens a fence (`fence_open`) starts with three of its character.
proof fn lemma_open_starts3(s: Seq<u8>, a: int, e: int)
    requires
        0 <= a <= e <= s.len(),
        fence_open(s, a, e) is Some,
    ensures
        starts3(s, a, e),
{
    let c = s[a];
    lemma_lrun(s, c, a, e);
    let r = lrun(s, c, a, e);
    assert(r >= 3);
    assert(s[a + 1] == c);
    assert(s[a + 2] == c);
}

/// *Container fences.* A renderer that opens a fence after container markers
/// (the content starts past the start of the line) does it on a line `lf` flags;
/// and a line that opens a fence at its first byte is read the same by the
/// renderer and by `fence_open`, since no marker comes before a backtick or a
/// tilde. So `lf` not flagging a line is enough for the renderer to open no
/// fence on it.
proof fn lemma_ropen(s: Seq<u8>, a: int, e: int)
    requires
        0 <= a < e <= s.len(),
    ensures
        ropen(s, a, e) is Some && cstart(s, a, e) > a ==> lf(s, a, e),
        fence_open(s, a, e) is Some ==> ropen(s, a, e) == fence_open(s, a, e),
        !lf(s, a, e) ==> ropen(s, a, e) is None,
{
    lemma_item_end(s, a, e);
    lemma_cstart_range(s, a, e);
    lemma_ldig(s, a, e);
    if ropen(s, a, e) is Some {
        lemma_open_starts3(s, cstart(s, a, e), e);
        lemma_cstart_lf(s, a, e);
    }
    if fence_open(s, a, e) is Some {
        lemma_open_starts3(s, a, e);
        assert(ldig(s, a, e) == 0);
        assert(item_end(s, a, e) == a);
        assert(cstart(s, a, e) == a);
    }
}

// ---- the lines of a document ----

/// What the machine of `escape_html` reads each line as: `1` opens a fence, `2`
/// is inside one, `3` closes it, `0` is outside a fence (escaped). The same rules
/// as `eh`, with the line codes written instead of the bytes.
pub(crate) open spec fn mfl(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
) -> Seq<int>
    decreases s.len() - a,
    via mfl_dec
{
    if a < 0 || a >= s.len() {
        Seq::empty()
    } else {
        let b = line_end(s, a);
        match fence {
            Some((c, n)) => {
                if fence_close(s, a, b, c, n) {
                    seq![3int] + mfl(s, b, None, doubt)
                } else {
                    seq![2int] + mfl(s, b, fence, doubt)
                }
            },
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    seq![1int] + mfl(s, b, m, doubt)
                } else {
                    seq![0int] + mfl(s, b, None, doubt || lf(s, a, b))
                }
            },
        }
    }
}

#[verifier::decreases_by]
proof fn mfl_dec(s: Seq<u8>, a: int, fence: Option<(u8, int)>, doubt: bool) {
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
    }
}

/// What a renderer reads each line as, by the codes of `mfl`, from the fence it
/// holds open.
pub(crate) open spec fn rfl(s: Seq<u8>, a: int, fence: Option<(u8, int, bool)>) -> Seq<int>
    decreases s.len() - a,
    via rfl_dec
{
    if a < 0 || a >= s.len() {
        Seq::empty()
    } else {
        let b = line_end(s, a);
        match fence {
            Some((c, n, q)) => {
                if rclose(s, a, b, c, n, q) {
                    seq![3int] + rfl(s, b, None)
                } else {
                    seq![2int] + rfl(s, b, fence)
                }
            },
            None => {
                match ropen(s, a, b) {
                    Some((c, n)) => seq![1int] + rfl(s, b, Some((c, n, cstart(s, a, b) > a))),
                    None => seq![0int] + rfl(s, b, None),
                }
            },
        }
    }
}

#[verifier::decreases_by]
proof fn rfl_dec(s: Seq<u8>, a: int, fence: Option<(u8, int, bool)>) {
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
    }
}

/// `lf` flags no line the machine reads outside a fence (and not as the
/// opening of one) from `a`: the machine stays out of doubt.
pub(crate) open spec fn quiet(s: Seq<u8>, a: int, fence: Option<(u8, int)>) -> bool
    decreases s.len() - a,
    via quiet_dec
{
    if a < 0 || a >= s.len() {
        true
    } else {
        let b = line_end(s, a);
        match fence {
            Some((c, n)) => quiet(
                s,
                b,
                if fence_close(s, a, b, c, n) {
                    None
                } else {
                    fence
                },
            ),
            None => {
                let m = fence_open(s, a, b);
                if m is Some {
                    quiet(s, b, m)
                } else {
                    !lf(s, a, b) && quiet(s, b, None)
                }
            },
        }
    }
}

#[verifier::decreases_by]
proof fn quiet_dec(s: Seq<u8>, a: int, fence: Option<(u8, int)>) {
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
    }
}

/// A fence the machine holds, as the renderer holds it: opened in no container.
pub(crate) open spec fn rof(fence: Option<(u8, int)>) -> Option<(u8, int, bool)> {
    match fence {
        Some((c, n)) => Some((c, n, false)),
        None => None,
    }
}

/// *No doubt.* From a state where the renderer holds the machine's fence,
/// when `lf` flags no line outside a fence, the renderer opens, holds and closes
/// a fence on the lines the machine does: the openings are `fence_open`'s, the
/// closings `fence_close`'s.
proof fn lemma_quiet(s: Seq<u8>, a: int, fence: Option<(u8, int)>)
    requires
        quiet(s, a, fence),
    ensures
        mfl(s, a, fence, false) =~= rfl(s, a, rof(fence)),
    decreases s.len() - a,
{
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
        let b = line_end(s, a);
        lemma_ropen(s, a, b);
        match fence {
            Some((c, n)) => {
                let f2 = if fence_close(s, a, b, c, n) {
                    None
                } else {
                    fence
                };
                lemma_quiet(s, b, f2);
                assert(rof(f2) == if rclose(s, a, b, c, n, false) {
                    None
                } else {
                    rof(fence)
                });
            },
            None => {
                let m = fence_open(s, a, b);
                if m is Some {
                    lemma_quiet(s, b, m);
                    assert(cstart(s, a, b) == a);
                } else {
                    lemma_quiet(s, b, None);
                }
            },
        }
    }
}

/// The bytes written from the lines with the codes `codes`: a line of a fence
/// is copied, any other is escaped (`esc_out`) and leaves open runs.
pub(crate) open spec fn emit(s: Seq<u8>, a: int, codes: Seq<int>, open: Seq<int>) -> Seq<u8>
    decreases codes.len(),
{
    if a < 0 || a >= s.len() || codes.len() == 0 {
        Seq::empty()
    } else {
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        if codes[0] != 0 {
            line + emit(s, b, codes.skip(1), open)
        } else {
            esc_out(line, open) + emit(s, b, codes.skip(1), esc_open(line, open))
        }
    }
}

/// `eh` is `emit` of the codes `mfl` gives: the machine's lines are the lines it
/// copies, and every other line is escaped.
proof fn lemma_mfl_eh(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
    open: Seq<int>,
)
    ensures
        eh(s, a, fence, doubt, open) =~= emit(s, a, mfl(s, a, fence, doubt), open),
    decreases s.len() - a,
{
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        match fence {
            Some((c, n)) => {
                let f2 = if fence_close(s, a, b, c, n) {
                    None
                } else {
                    fence
                };
                lemma_mfl_eh(s, b, f2, doubt, open);
                if fence_close(s, a, b, c, n) {
                    let r = mfl(s, b, None, doubt);
                    assert((seq![3int] + r).skip(1) =~= r);
                } else {
                    let r = mfl(s, b, fence, doubt);
                    assert((seq![2int] + r).skip(1) =~= r);
                }
            },
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    lemma_mfl_eh(s, b, m, doubt, open);
                    let r = mfl(s, b, m, doubt);
                    assert((seq![1int] + r).skip(1) =~= r);
                } else {
                    lemma_mfl_eh(s, b, None, doubt || lf(s, a, b), esc_open(line, open));
                    let r = mfl(s, b, None, doubt || lf(s, a, b));
                    assert((seq![0int] + r).skip(1) =~= r);
                }
            },
        }
    }
}

/// *No doubt, written.* Over a document where `lf` flags no line outside a
/// fence, `escape_html` copies the lines the renderer reads as fenced code (its
/// opening, inside and closing lines) and escapes every other line.
proof fn lemma_containers(s: Seq<u8>)
    requires
        quiet(s, 0, None),
    ensures
        eh(s, 0, None, false, Seq::empty()) =~= emit(
            s,
            0,
            rfl(s, 0, None),
            Seq::empty(),
        ),
{
    lemma_quiet(s, 0, None);
    lemma_mfl_eh(s, 0, None, false, Seq::empty());
}

// ---- table rows ----

/// A table row is cut into cells at the `|` at `k` of the line (GFM 4.10). A
/// `|` after a backslash does not cut; the cut here takes it too.
pub(crate) open spec fn row_cut(line: Seq<u8>, k: int) -> bool {
    0 <= k < line.len() && line[k] == 124u8
}

/// The row is one cell: no `|` cuts it.
pub(crate) open spec fn one_cell(line: Seq<u8>) -> bool {
    forall|k: int| !(#[trigger] row_cut(line, k))
}

/// *Table rows.* A line `escape_html` keeps its code spans on is one cell, the
/// whole line, so a row is read as one line and a span of it is not cut by the
/// cell split. A line the row cuts is written with no spans, every tag-opening
/// `<` of it escaped, wherever the cells begin.
proof fn lemma_row(line: Seq<u8>, open: Seq<int>)
    ensures
        !doubtful(line, open) ==> one_cell(line),
        !one_cell(line) ==> esc_out(line, open) == et(false, line),
        !one_cell(line) ==> lt_free(false, esc_out(line, open)),
{
    assert forall|k: int| !doubtful(line, open) implies !(#[trigger] row_cut(line, k)) by {
        if row_cut(line, k) {
            assert(line[k] == 124u8);
        }
    }
    if !one_cell(line) {
        let k = choose|k: int| row_cut(line, k);
        assert(line[k] == 124u8);
        assert(doubtful(line, open));
        lemma_et_free(false, line);
    }
}

} // verus!
