//! What `escape_html` does to a whole document, on bytes and proved (#3318): which
//! lines are fenced code, which lines are escaped, and which backtick runs an
//! earlier line leaves open.
//!
//! [`escape_html`](super::escape_html) reads a document line by line. This
//! module is that loop, written on bytes with no `HashSet` (the runs an earlier
//! line leaves unpaired are a vector the loop searches), and held to a state
//! machine written down on its own (`eh`), whose rules are CommonMark's:
//!
//! - **A fence opens** (4.5) on a line whose first byte is a backtick or a
//!   tilde, with a run of at least three of it; a backtick fence's info string
//!   (the rest of the line) holds no backtick (`fence_open`). Only a fence at
//!   column 0 is trusted: one indented, or inside a list item or a quote, ends
//!   with its container, which the writer does not model.
//! - **A fence closes** (4.5) on a line of at most three spaces, a run of the
//!   fence's character at least as long as the opening run, and then only spaces
//!   and tabs (`fence_close`). A shorter run does not close it.
//! - **Doubt.** A line outside a fence that a renderer could read as opening
//!   one (white space, quote marks, list markers and numbers, footnote labels, then three
//!   backticks or tildes: `lf`) makes every later fence untrusted (`doubt`): no
//!   later line is copied as fenced code.
//! - **Every other line is escaped** (`esc_out`) with `escape_tags`: its code
//!   spans are kept (`spans`) unless the line is doubtful (`doubtful`: a `|`, a
//!   backslash before a backtick, or a backtick run of a length an earlier line
//!   left unpaired). A doubtful line adds its runs, and each one shorter by the
//!   backslash that could hide a backtick, to the open runs; any other adds the
//!   runs its spans leave unpaired.
//!
//! Proved: `escape_blocks` writes `eh` of the bytes, with every fenced line
//! copied as it is and every other line `esc_out`; `blk_free` holds of every
//! document (every line the state machine does not copy as fenced code reads
//! with no tag-opening `<`: `html::lt_free`, with or without code spans).
//! The bytes rewrite is held to the loop it replaced by a differential test
//! (`text::tests`).
//!
//! The output read as a document finds the same fences (`bfo`, `lemma_bfo`):
//! read with the same rules, line by line, the written text has the lines the
//! writer read (a line written has its line feed where the line had it, `simb`
//! relates each line to what is written of it: a byte copied, or a `<` written
//! `&lt;`), opens and closes its fences on those lines, and puts a fence in
//! doubt on them; and every line it finds outside a fence reads with no
//! tag-opening `<` (`lt_free`). So the whole document, read as a renderer reads
//! fenced code blocks (4.5), has no tag-opening `<` outside a fence or, on a
//! line the writer kept its spans on, outside the spans of that line.
//!
//! The whole document, read as one inline text (`edt`, `lemma_edt`, #3345): the
//! lines the writer writes outside a fence, one after the other, read as
//! CommonMark reads inline text, which `html::lt_free(true, ..)` is over any
//! text (a backslash and the byte after it; a backtick run closed by the next
//! run of exactly the same length *anywhere later*, so a span crosses lines;
//! a run alone when none closes). It has no tag-opening `<` at the start of a
//! token. The proof is an invariant of the open runs: `doc_ok(rest, open)` says
//! the rest reads free and that, for every length `open` holds, a span such a
//! run begins reads free after its closing run (`after_ok`). A line the writer
//! kept its spans on has no run of an open length, so no earlier span closes in
//! it (and its own spans close in it as `lt_free` read them: `lemma_cont`); its
//! runs no run of the line closes are recorded (`unpaired`), so a span that goes
//! on into a later line begins from a recorded length. A doubtful line is
//! written with no spans: a closing run in it ends a span just after a backtick,
//! where the reading with no spans has a token boundary too (a backslash pair
//! that ends on a backtick ends there, and the byte before a backtick that is
//! not a backslash is a token of its own: `html::lemma_lt_spans`, so the
//! backslash parity agrees with `lt_free(false, ..)`), and the runs it opens
//! have the length of a maximal run or one less (`elig`, `lemma_unp_elig`), which
//! are the lengths `dbl` records.
//!
//! What is not proved: that a renderer reads a line's spans as this inline
//! reading does inside its blocks. The reading lets a span cross a fenced
//! block and a blank line, which a renderer ends a paragraph at (the writer
//! keeps its open runs across both, so the invariant covers it). That is safe:
//! a kept line has no run of an open length (`lemma_close_in_bruns`), so no
//! earlier span closes in it, and a doubtful line is written with no spans. The
//! containers around a fence (quotes, list items, table rows) are read in
//! `containers` (#3347); that a renderer's block structure is that reading is
//! held by the `pulldown-cmark` property tests.

#[cfg(verus_keep_ghost)]
use super::close_end;
#[cfg(verus_keep_ghost)]
use super::html::{
    after_ok, all_in, amp_lt, et, lemma_cc1, lemma_cc2, lemma_cont, lemma_et_free, lemma_et_none,
    lemma_lt_sfx, lemma_lt_spans, lemma_skip_cat, lemma_tk, lt_free, none_at, opens_tag, piece, tk,
    unpaired,
};
use super::html::{copy_range, tags_bytes};
#[cfg(verus_keep_ghost)]
use super::markdown::{bt_run, exact_run, lemma_bt_run, lemma_close_none, lemma_close_some};
use vstd::prelude::*;

/// The end of the line that starts at `a`, line feed included.
#[verus_spec(r =>
    requires
        a < bytes.len(),
    ensures
        r as int == line_end(bytes@, a as int),
        a < r <= bytes.len(),
)]
fn line_end_pos(bytes: &[u8], a: usize) -> usize {
    let len = bytes.len();
    let mut k = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= k <= len == bytes@.len(),
            nl_from(bytes@, a as int) == nl_from(bytes@, k as int),
        decreases len - k,
    ))]
    while k < len && bytes[k] != 10 {
        k += 1;
    }
    proof! {
        lemma_nl_from(bytes@, a as int);
    }
    if k < len { k + 1 } else { len }
}

/// The number of bytes `c` that `bytes[i..e]` starts with.
#[verus_spec(r =>
    requires
        i <= e <= bytes.len(),
    ensures
        r as int == lrun(bytes@, c, i as int, e as int),
        i + r <= e,
)]
fn run_len(bytes: &[u8], c: u8, i: usize, e: usize) -> usize {
    let mut k = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k <= e <= bytes.len(),
            lrun(bytes@, c, i as int, e as int) == (k - i) + lrun(bytes@, c, k as int, e as int),
        decreases e - k,
    ))]
    while k < e && bytes[k] == c {
        k += 1;
    }
    k - i
}

/// A byte `x` stands in `bytes[i..e]`.
#[verus_spec(r =>
    requires
        i <= e <= bytes.len(),
    ensures
        r == has_byte(bytes@, x, i as int, e as int),
)]
fn find_byte(bytes: &[u8], x: u8, i: usize, e: usize) -> bool {
    let mut k = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k <= e <= bytes.len(),
            !has_byte(bytes@, x, i as int, k as int),
        decreases e - k,
    ))]
    while k < e {
        if bytes[k] == x {
            return true;
        }
        proof! {
            assert forall|j: int| i <= j < k + 1 implies #[trigger] bytes@[j] != x by {
                if j < k {
                    assert(!has_byte(bytes@, x, i as int, k as int));
                }
            }
        }
        k += 1;
    }
    false
}

/// Spaces and tabs, then only line feeds and carriage returns, make up
/// `bytes[i..e]` ([`close_tail`]).
#[verus_spec(r =>
    requires
        i <= e <= bytes.len(),
    ensures
        r == close_tail(bytes@, i as int, e as int),
)]
fn tail_ok(bytes: &[u8], i: usize, e: usize) -> bool {
    let mut k = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k <= e <= bytes.len(),
            close_tail(bytes@, i as int, e as int) == close_tail(bytes@, k as int, e as int),
        decreases e - k,
    ))]
    while k < e && (bytes[k] == 32 || bytes[k] == 9) {
        k += 1;
    }
    proof_decl! { let ghost start = k; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= k <= e <= bytes.len(),
            all_nl(bytes@, start as int, k as int),
            close_tail(bytes@, i as int, e as int) == close_tail(bytes@, start as int, e as int),
            start == e || !(bytes@[start as int] == 32u8 || bytes@[start as int] == 9u8),
        decreases e - k,
    ))]
    while k < e && (bytes[k] == 10 || bytes[k] == 13) {
        proof! {
            assert forall|j: int| start <= j < k + 1 implies #[trigger] bytes@[j] == 10u8
                || bytes@[j] == 13u8 by {
                if j < k {
                    assert(all_nl(bytes@, start as int, k as int));
                }
            }
        }
        k += 1;
    }
    k == e
}

/// The fence character and the length of its run when the line `bytes[a..b]`
/// opens a fenced code block ([`fence_open`]).
#[verus_spec(r =>
    requires
        a <= b <= bytes.len(),
    ensures
        fence_open(bytes@, a as int, b as int) == match r {
            Some((c, n)) => Some((c, n as int)),
            None => None::<(u8, int)>,
        },
)]
pub(crate) fn fence_marker(bytes: &[u8], a: usize, b: usize) -> Option<(u8, usize)> {
    if b > a && (bytes[a] == b'`' || bytes[a] == b'~') {
        let c = bytes[a];
        let r = run_len(bytes, c, a, b);
        if r >= 3 && !(c == b'`' && find_byte(bytes, b'`', a + r, b)) {
            Some((c, r))
        } else {
            None
        }
    } else {
        None
    }
}

/// Whether the line `bytes[a..b]` closes the fence of `n` bytes `c`
/// ([`fence_close`]).
#[expect(
    clippy::many_single_char_names,
    reason = "the positions of a line: start, end, bytes"
)]
#[verus_spec(r =>
    requires
        a <= b <= bytes.len(),
    ensures
        r == fence_close(bytes@, a as int, b as int, c, n as int),
)]
pub(crate) fn fence_closes(bytes: &[u8], a: usize, b: usize, c: u8, n: usize) -> bool {
    let sp = run_len(bytes, 32, a, b);
    if sp > 3 {
        return false;
    }
    let k = run_len(bytes, c, a + sp, b);
    k >= n && tail_ok(bytes, a + sp + k, b)
}

/// The number of ASCII digits `bytes[i..e]` starts with.
#[verus_spec(r =>
    requires
        i <= e <= bytes.len(),
    ensures
        r as int == ldig(bytes@, i as int, e as int),
        i + r <= e,
)]
fn digit_len(bytes: &[u8], i: usize, e: usize) -> usize {
    let mut k = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k <= e <= bytes.len(),
            ldig(bytes@, i as int, e as int) == (k - i) + ldig(bytes@, k as int, e as int),
        decreases e - k,
    ))]
    while k < e && 48 <= bytes[k] && bytes[k] <= 57 {
        k += 1;
    }
    k - i
}

/// Whether three backticks or three tildes start `bytes[j..b]` ([`starts3`]).
#[verus_spec(r => requires j < b <= bytes.len(), ensures r == starts3(bytes@, j as int, b as int))]
fn starts_fence(bytes: &[u8], j: usize, b: usize) -> bool {
    let c = bytes[j];
    b - j >= 3 && (c == b'`' || c == b'~') && bytes[j + 1] == c && bytes[j + 2] == c
}

/// Whether a renderer could read the line `bytes[a..b]` as opening a fence
/// with no footnote label ([`lf0`]).
#[expect(
    clippy::many_single_char_names,
    reason = "the positions of a line: start, end, bytes"
)]
#[verus_spec(r => requires a <= b <= bytes.len(), ensures r == lf0(bytes@, a as int, b as int))]
fn looks_like_fence_plain(bytes: &[u8], a: usize, b: usize) -> bool {
    let mut j = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= j <= b <= bytes.len(),
            lf0(bytes@, a as int, b as int) == lf0(bytes@, j as int, b as int),
        decreases b - j,
    ))]
    while j < b {
        let c = bytes[j];
        if c == 32 || c == 9 || c == 62 || c == 45 || c == 42 || c == 43 {
            j += 1;
            continue;
        }
        let d = digit_len(bytes, j, b);
        if d > 0 && j + d < b && (bytes[j + d] == 46 || bytes[j + d] == 41) {
            j = j + d + 1;
            continue;
        }
        return starts_fence(bytes, j, b);
    }
    false
}

/// Whether some `]:` of `bytes[i..e]` is followed by what a renderer could read
/// as opening a fence ([`fscan`]).
#[verus_spec(r => requires i <= e <= bytes.len(), ensures r == fscan(bytes@, i as int, e as int))]
fn footnote_scan(bytes: &[u8], i: usize, e: usize) -> bool {
    let mut k = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k <= e <= bytes.len(),
            fscan(bytes@, i as int, e as int) == fscan(bytes@, k as int, e as int),
        decreases e - k,
    ))]
    while k < e {
        if bytes[k] == 93
            && k + 1 < e
            && bytes[k + 1] == 58
            && looks_like_fence_plain(bytes, k + 2, e)
        {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether a renderer could read the line `bytes[a..b]` as opening a fence
/// from where a footnote label opens on it ([`lf_in`]).
#[expect(
    clippy::many_single_char_names,
    reason = "the positions of a line: start, end, bytes"
)]
#[verus_spec(r => requires a <= b <= bytes.len(), ensures r == lf_in(bytes@, a as int, b as int))]
fn looks_like_fence_in(bytes: &[u8], a: usize, b: usize) -> bool {
    let mut j = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= j <= b <= bytes.len(),
            lf_in(bytes@, a as int, b as int) == lf_in(bytes@, j as int, b as int),
        decreases b - j,
    ))]
    while j < b {
        let c = bytes[j];
        if c == 32 || c == 9 || c == 62 || c == 45 || c == 42 || c == 43 {
            j += 1;
            continue;
        }
        if c == 91 && j + 1 < b && bytes[j + 1] == 94 {
            return footnote_scan(bytes, j + 2, b);
        }
        let d = digit_len(bytes, j, b);
        if d > 0 && j + d < b && (bytes[j + d] == 46 || bytes[j + d] == 41) {
            j = j + d + 1;
            continue;
        }
        return starts_fence(bytes, j, b);
    }
    false
}

/// Whether a renderer could read the line `bytes[a..b]` as opening a fence
/// ([`lf`]).
#[verus_spec(r => requires a <= b <= bytes.len(), ensures r == lf(bytes@, a as int, b as int))]
pub(crate) fn looks_like_fence(bytes: &[u8], a: usize, b: usize) -> bool {
    looks_like_fence_in(bytes, a, b) || footnote_scan(bytes, a, b)
}

/// A backslash stands just before a backtick in `bytes[i..e]`.
#[verus_spec(r =>
    requires
        i <= e <= bytes.len(),
    ensures
        r == has_bstick(bytes@, i as int, e as int),
)]
fn find_bstick(bytes: &[u8], i: usize, e: usize) -> bool {
    let mut k = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k <= e <= bytes.len(),
            !has_bstick(bytes@, i as int, k as int + 1),
        decreases e - k,
    ))]
    while e - k > 1 {
        if bytes[k] == 92 && bytes[k + 1] == 96 {
            return true;
        }
        proof! {
            assert forall|j: int| i <= j && j + 1 < k + 2 implies !(#[trigger] bytes@[j] == 92u8
                && bytes@[j + 1] == 96u8) by {
                if j + 1 < k + 1 {
                    assert(!has_bstick(bytes@, i as int, k as int + 1));
                }
            }
        }
        k += 1;
    }
    false
}

/// The lengths of the maximal backtick runs of `bytes`.
#[verus_spec(r => ensures ints(r@) == bruns(bytes@, 0, bytes@.len() as int))]
fn backtick_runs(bytes: &[u8]) -> Vec<usize> {
    let len = bytes.len();
    let mut runs: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len == bytes@.len(),
            ints(runs@) + bruns(bytes@, i as int, len as int)
                == bruns(bytes@, 0, len as int),
        decreases len - i,
    ))]
    while i < len {
        proof_decl! { let ghost old_runs = ints(runs@); }
        if bytes[i] == b'`' {
            let r = run_len(bytes, b'`', i, len);
            proof! {
                lemma_lrun(bytes@, 96u8, i as int, len as int);
            }
            runs.push(r);
            proof! {
                assert(ints(runs@) =~= old_runs.push(r as int));
                assert(old_runs.push(r as int) + bruns(bytes@, (i + r) as int, len as int) =~= old_runs + (seq![r as int] + bruns(bytes@, (i + r) as int, len as int)));
            }
            i += r;
        } else {
            i += 1;
        }
    }
    proof! {
        assert(bruns(bytes@, len as int, len as int) == Seq::<int>::empty());
        assert(ints(runs@) + Seq::<int>::empty() =~= ints(runs@));
    }
    runs
}

/// A length stands among the open runs.
#[verus_spec(b => ensures b == open_has(ints(open@), r as int))]
fn contains_run(open: &[usize], r: usize) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= open.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] open@[j]) != r,
        decreases open.len() - k,
    ))]
    while k < open.len() {
        if open[k] == r {
            proof! {
                assert(ints(open@)[k as int] == r as int);
            }
            return true;
        }
        k += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < ints(open@).len() implies #[trigger] ints(open@)[j] != r as int by {
            assert(open@[j] != r);
        }
    }
    false
}

/// Some run of the line is open.
#[verus_spec(b => ensures b == any_open(ints(runs@), ints(open@)))]
fn any_run_open(runs: &[usize], open: &[usize]) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= runs.len(),
            forall|j: int| 0 <= j < k ==> !open_has(
                ints(open@),
                #[trigger] ints(runs@)[j],
            ),
        decreases runs.len() - k,
    ))]
    while k < runs.len() {
        if contains_run(open, runs[k]) {
            proof! {
                assert(ints(runs@)[k as int] == runs@[k as int] as int);
            }
            return true;
        }
        proof! {
            assert forall|j: int| 0 <= j < k + 1 implies !open_has(
                ints(open@),
                #[trigger] ints(runs@)[j],
            ) by {
                if j == k {
                    assert(ints(runs@)[j] == runs@[j] as int);
                }
            }
        }
        k += 1;
    }
    false
}

/// Appends `src` to `out`.
#[verus_spec(ensures final(out)@ == old(out)@ + src@)]
fn push_all(out: &mut Vec<u8>, src: &[u8]) {
    proof_decl! { let ghost start = out@; }
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= src.len(),
            out@ == start + src@.subrange(0, m as int),
        decreases src.len() - m,
    ))]
    while m < src.len() {
        out.push(src[m]);
        proof! {
            assert(src@.subrange(0, (m + 1) as int) =~= src@.subrange(0, m as int).push(src[m as int]));
        }
        m += 1;
    }
    proof! { assert(src@.subrange(0, src.len() as int) =~= src@); }
}

/// Appends each of `more` to `open`.
#[verus_spec(ensures ints(final(open)@) == ints(old(open)@) + ints(more@))]
fn push_runs(open: &mut Vec<usize>, more: &[usize]) {
    proof_decl! { let ghost start = ints(open@); }
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= more.len(),
            ints(open@) == start + ints(more@).subrange(0, m as int),
        decreases more.len() - m,
    ))]
    while m < more.len() {
        proof_decl! { let ghost before = ints(open@); }
        open.push(more[m]);
        proof! {
            let mm = ints(more@);
            assert(ints(open@) =~= before.push(more@[m as int] as int));
            assert(mm[m as int] == more@[m as int] as int);
            assert(mm.subrange(0, (m + 1) as int) =~= mm.subrange(0, m as int).push(mm[m as int]));
            assert(ints(open@) =~= start + mm.subrange(0, (m + 1) as int));
        }
        m += 1;
    }
    proof! { assert(ints(more@).subrange(0, more.len() as int) =~= ints(more@)); }
}

/// Appends each run of `runs` and one shorter to `open`.
#[verus_spec(ensures ints(final(open)@) == ints(old(open)@) + dbl(ints(runs@)))]
fn push_doubled(open: &mut Vec<usize>, runs: &[usize]) {
    proof_decl! { let ghost start = ints(open@); }
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= runs.len(),
            ints(open@) == start + dbl(ints(runs@).subrange(0, m as int)),
        decreases runs.len() - m,
    ))]
    while m < runs.len() {
        let r = runs[m];
        proof_decl! { let ghost before = ints(open@); }
        open.push(r);
        let r1 = if r > 0 { r - 1 } else { 0 };
        open.push(r1);
        proof! {
            let mm = ints(runs@);
            let t = mm.subrange(0, (m + 1) as int);
            assert(t.drop_last() =~= mm.subrange(0, m as int));
            assert(mm[m as int] == r as int);
            assert(t[t.len() - 1] == r as int);
            assert(ints(open@) =~= before.push(r as int).push(r1 as int));
            assert(dbl(t) == dbl(mm.subrange(0, m as int)) + seq![r as int, r1 as int]);
            assert(before.push(r as int).push(r1 as int) =~= before + seq![r as int, r1 as int]);
            assert(ints(open@) =~= start + dbl(t));
        }
        m += 1;
    }
    proof! { assert(ints(runs@).subrange(0, runs.len() as int) =~= ints(runs@)); }
}

/// `escape_html`'s work on a document's bytes (no lone carriage return): what
/// it writes. Proved: the bytes are `eh` of the document, and every line
/// outside a fence reads with no tag-opening `<` (`blk_free`).
#[verus_spec(r =>
    ensures
        r@ == eh(bytes@, 0, None, false, Seq::empty()),
        blk_free(bytes@, 0, None, false, Seq::empty()),
        bfo(r@, None, false),
        lt_free(true, edt(bytes@, 0, None, false, Seq::empty())),
)]
pub(crate) fn escape_blocks(bytes: &[u8]) -> Vec<u8> {
    let len = bytes.len();
    proof! {
        lemma_blk_free(bytes@, 0, None, false, Seq::empty());
        lemma_bfo(bytes@, 0, None, false, Seq::empty());
        lemma_edt(bytes@, 0, None, false, Seq::empty());
    }
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let mut open: Vec<usize> = Vec::new();
    proof! {
        assert(ints(open@) =~= Seq::<int>::empty());
    }
    let mut in_fence = false;
    let mut fence_c: u8 = 0;
    let mut fence_n: usize = 0;
    let mut doubt = false;
    let mut a: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            a <= len,
            out@ + eh(
                bytes@,
                a as int,
                if in_fence {
                    Some((fence_c, fence_n as int))
                } else {
                    None
                },
                doubt,
                ints(open@),
            ) == eh(bytes@, 0, None, false, Seq::empty()),
        decreases len - a,
    ))]
    while a < len {
        proof_decl! {
            let ghost fence = if in_fence {
                Some((fence_c, fence_n as int))
            } else {
                None::<(u8, int)>
            };
        }
        proof_decl! { let ghost ospec = ints(open@); }
        proof_decl! { let ghost old_out = out@; }
        let b = line_end_pos(bytes, a);
        proof_decl! { let ghost bi = b as int; }
        proof! {
            lemma_line_end(bytes@, a as int);
        }
        if in_fence {
            copy_range(bytes, a, b, &mut out);
            if fence_closes(bytes, a, b, fence_c, fence_n) {
                in_fence = false;
            }
        } else {
            let marker = if doubt {
                None
            } else {
                fence_marker(bytes, a, b)
            };
            if let Some((c, n)) = marker {
                copy_range(bytes, a, b, &mut out);
                in_fence = true;
                fence_c = c;
                fence_n = n;
            } else {
                let looks = looks_like_fence(bytes, a, b);
                doubt = doubt || looks;
                let line = vstd::slice::slice_subrange(bytes, a, b);
                let runs = backtick_runs(line);
                let doubtful_line = find_byte(line, b'|', 0, line.len())
                    || find_bstick(line, 0, line.len())
                    || any_run_open(runs.as_slice(), open.as_slice());
                let (bytes_out, unp) = tags_bytes(line, !doubtful_line);
                push_all(&mut out, bytes_out.as_slice());
                if doubtful_line {
                    push_doubled(&mut open, runs.as_slice());
                }
                push_runs(&mut open, unp.as_slice());
                proof! {
                    assert(line@ =~= bytes@.subrange(a as int, bi));
                }
            }
        }
        proof! {
            assert(out@ =~= old_out + bytes@.subrange(a as int, bi)
                || out@ =~= old_out + esc_out(bytes@.subrange(a as int, bi), ospec));
        }
        a = b;
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// ---- lines ----
/// The index of the first line feed at or after `i`, or the length.
pub(crate) open spec fn nl_from(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        s.len() as int
    } else if s[i] == 10u8 {
        i
    } else {
        nl_from(s, i + 1)
    }
}

/// The end of the line that starts at `a`, its line feed included
/// (`split_inclusive('\n')`).
pub(crate) open spec fn line_end(s: Seq<u8>, a: int) -> int {
    if nl_from(s, a) < s.len() {
        nl_from(s, a) + 1
    } else {
        s.len() as int
    }
}

proof fn lemma_nl_from(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= nl_from(s, i) <= s.len(),
        forall|k: int| i <= k < nl_from(s, i) ==> #[trigger] s[k] != 10u8,
        nl_from(s, i) < s.len() ==> s[nl_from(s, i)] == 10u8,
    decreases s.len() - i,
{
    if i < s.len() && s[i] != 10u8 {
        lemma_nl_from(s, i + 1);
    }
}

pub(crate) proof fn lemma_line_end(s: Seq<u8>, a: int)
    requires
        0 <= a < s.len(),
    ensures
        a < line_end(s, a) <= s.len(),
{
    lemma_nl_from(s, a);
}

// ---- the fence rules ----
/// The number of bytes `c` that `s[i..e]` starts with.
pub(crate) open spec fn lrun(s: Seq<u8>, c: u8, i: int, e: int) -> int
    decreases e - i,
{
    if i < e && s[i] == c {
        1 + lrun(s, c, i + 1, e)
    } else {
        0
    }
}

/// A byte `x` stands in `s[i..e]`.
pub(crate) open spec fn has_byte(s: Seq<u8>, x: u8, i: int, e: int) -> bool {
    exists|k: int| i <= k < e && #[trigger] s[k] == x
}

/// Only line feeds and carriage returns stand in `s[i..e]`.
pub(crate) open spec fn all_nl(s: Seq<u8>, i: int, e: int) -> bool {
    forall|k: int| i <= k < e ==> #[trigger] s[k] == 10u8 || s[k] == 13u8
}

/// Spaces and tabs, then only line feeds and carriage returns, make up
/// `s[i..e]`: what may follow a closing fence's run.
pub(crate) open spec fn close_tail(s: Seq<u8>, i: int, e: int) -> bool
    decreases e - i,
{
    if i >= e {
        true
    } else if s[i] == 32u8 || s[i] == 9u8 {
        close_tail(s, i + 1, e)
    } else if s[i] == 10u8 || s[i] == 13u8 {
        all_nl(s, i, e)
    } else {
        false
    }
}

/// The fence character and the length of its run when the line `s[a..b]` opens
/// a fenced code block (CommonMark 4.5): a run of at least three backticks or
/// tildes at the start of the line; a backtick fence's info string holds no
/// backtick.
pub(crate) open spec fn fence_open(s: Seq<u8>, a: int, b: int) -> Option<(u8, int)> {
    if b > a && (s[a] == 96u8 || s[a] == 126u8) {
        let c = s[a];
        let r = lrun(s, c, a, b);
        if r >= 3 && !(c == 96u8 && has_byte(s, 96u8, a + r, b)) {
            Some((c, r))
        } else {
            None
        }
    } else {
        None
    }
}

/// The line `s[a..b]` closes the fence of `n` bytes `c` (4.5): at most three
/// spaces, a run of `c` at least `n` long, then only spaces and tabs.
pub(crate) open spec fn fence_close(s: Seq<u8>, a: int, b: int, c: u8, n: int) -> bool {
    let sp = lrun(s, 32u8, a, b);
    sp <= 3 && lrun(s, c, a + sp, b) >= n && close_tail(s, a + sp + lrun(s, c, a + sp, b), b)
}

/// The number of ASCII digits `s[i..e]` starts with.
pub(crate) open spec fn ldig(s: Seq<u8>, i: int, e: int) -> int
    decreases e - i,
{
    if i < e && 48u8 <= s[i] <= 57u8 {
        1 + ldig(s, i + 1, e)
    } else {
        0
    }
}

/// Three backticks or three tildes start `s[j..e]`.
pub(crate) open spec fn starts3(s: Seq<u8>, j: int, e: int) -> bool {
    j + 3 <= e && s[j] == s[j + 1] && s[j + 1] == s[j + 2] && (s[j] == 96u8 || s[j] == 126u8)
}

/// A renderer could read the line `s[j..e]` as opening a fence, with no footnote
/// label: white space, quote marks and list markers (`>`, `-`, `*`, `+`, a number
/// and `.` or `)`) of any depth, then three backticks or tildes.
pub(crate) open spec fn lf0(s: Seq<u8>, j: int, e: int) -> bool
    decreases e - j,
{
    if j >= e {
        false
    } else if s[j] == 32u8 || s[j] == 9u8 || s[j] == 62u8 || s[j] == 45u8 || s[j] == 42u8 || s[j]
        == 43u8 {
        lf0(s, j + 1, e)
    } else if ldig(s, j, e) > 0 && j + ldig(s, j, e) < e && (s[j + ldig(s, j, e)] == 46u8 || s[j
        + ldig(s, j, e)] == 41u8) {
        lf0(s, j + ldig(s, j, e) + 1, e)
    } else {
        starts3(s, j, e)
    }
}

/// A `]:` at `k` of the line `s[..e]` after which a renderer could read a fence
/// (`lf0`): the end of a footnote definition's label and what follows it.
pub(crate) open spec fn cand(s: Seq<u8>, k: int, e: int) -> bool {
    s[k] == 93u8 && k + 1 < e && s[k + 1] == 58u8 && lf0(s, k + 2, e)
}

/// Some `]:` at or after `i` is such a place. A label is read by every
/// renderer as bytes up to a `]` that nothing escapes (a backslash escapes the
/// next byte in some, not in others, and a `[` ends the label in some), so any
/// `]:` is taken to end it.
pub(crate) open spec fn fscan(s: Seq<u8>, i: int, e: int) -> bool
    decreases e - i,
{
    if i >= e {
        false
    } else {
        cand(s, i, e) || fscan(s, i + 1, e)
    }
}

/// A renderer could read the line `s[j..e]` as opening a fence, from where a
/// footnote label opens on the line: white space,
/// quote marks, list markers (`>`, `-`, `*`, `+`, a number and `.` or `)`) of any
/// depth, then three backticks or tildes; or a footnote definition's label (`[^`
/// and a later `]:`, GFM, remark-gfm and pulldown-cmark's footnotes) and then
/// the same (`fscan`).
pub(crate) open spec fn lf_in(s: Seq<u8>, j: int, e: int) -> bool
    decreases e - j,
{
    if j >= e {
        false
    } else if s[j] == 32u8 || s[j] == 9u8 || s[j] == 62u8 || s[j] == 45u8 || s[j] == 42u8 || s[j]
        == 43u8 {
        lf_in(s, j + 1, e)
    } else if s[j] == 91u8 && j + 1 < e && s[j + 1] == 94u8 {
        fscan(s, j + 2, e)
    } else if ldig(s, j, e) > 0 && j + ldig(s, j, e) < e && (s[j + ldig(s, j, e)] == 46u8 || s[j
        + ldig(s, j, e)] == 41u8) {
        lf_in(s, j + ldig(s, j, e) + 1, e)
    } else {
        starts3(s, j, e)
    }
}

/// A renderer could read the line `s[j..e]` as opening a fence (`lf_in`), or
/// as ending a footnote label whose `[^` is on an earlier line (a renderer lets
/// a label go over a line break) and then opening one: some `]:` of the line
/// (`fscan`) is followed by white space, markers and a fence.
pub(crate) open spec fn lf(s: Seq<u8>, j: int, e: int) -> bool {
    lf_in(s, j, e) || fscan(s, j, e)
}

/// A place `fscan` finds is a place at or after where it began.
pub(crate) proof fn lemma_fscan_cand(s: Seq<u8>, i: int, e: int)
    requires
        fscan(s, i, e),
    ensures
        exists|k: int| i <= k < e && #[trigger] cand(s, k, e),
    decreases e - i,
{
    if i < e && !cand(s, i, e) {
        lemma_fscan_cand(s, i + 1, e);
    }
}

/// A place at or after `i` is found by `fscan` from `i`.
pub(crate) proof fn lemma_cand_fscan(s: Seq<u8>, i: int, k: int, e: int)
    requires
        i <= k < e,
        cand(s, k, e),
    ensures
        fscan(s, i, e),
    decreases k - i,
{
    if i < k {
        lemma_cand_fscan(s, i + 1, k, e);
    }
}

/// What `lf_in` flags is what `lf0` flags or has a place `cand` finds at or after
/// where it began: a footnote label only adds places.
pub(crate) proof fn lemma_lf_cand(s: Seq<u8>, x: int, e: int)
    requires
        lf_in(s, x, e),
    ensures
        lf0(s, x, e) || exists|k: int| x <= k < e && #[trigger] cand(s, k, e),
    decreases e - x,
{
    if x < e && (s[x] == 32u8 || s[x] == 9u8 || s[x] == 62u8 || s[x] == 45u8 || s[x] == 42u8 || s[x]
        == 43u8) {
        lemma_lf_cand(s, x + 1, e);
    } else if x < e && s[x] == 91u8 && x + 1 < e && s[x + 1] == 94u8 {
        lemma_fscan_cand(s, x + 2, e);
    } else if x < e && ldig(s, x, e) > 0 && x + ldig(s, x, e) < e && (s[x + ldig(s, x, e)] == 46u8
        || s[x + ldig(s, x, e)] == 41u8) {
        lemma_lf_cand(s, x + ldig(s, x, e) + 1, e);
    }
}

pub(crate) proof fn lemma_ldig(s: Seq<u8>, i: int, e: int)
    requires
        0 <= i <= e,
    ensures
        0 <= ldig(s, i, e) <= e - i,
        ldig(s, i, e) == 0 || i < e,
    decreases e - i,
{
    if i < e && 48u8 <= s[i] <= 57u8 {
        lemma_ldig(s, i + 1, e);
    }
}

// ---- the lines outside a fence ----
/// The lengths of the maximal backtick runs of `s[i..e]`.
pub(crate) open spec fn bruns(s: Seq<u8>, i: int, e: int) -> Seq<int>
    decreases e - i,
    via bruns_dec
{
    if i < 0 || i >= e || i >= s.len() {
        Seq::empty()
    } else if s[i] == 96u8 {
        seq![lrun(s, 96u8, i, e)] + bruns(s, i + lrun(s, 96u8, i, e), e)
    } else {
        bruns(s, i + 1, e)
    }
}

pub(crate) proof fn lemma_lrun(s: Seq<u8>, c: u8, i: int, e: int)
    requires
        0 <= i <= e,
    ensures
        0 <= lrun(s, c, i, e) <= e - i,
        i < e && s[i] == c ==> lrun(s, c, i, e) >= 1,
        i + lrun(s, c, i, e) < e ==> s[i + lrun(s, c, i, e)] != c,
        forall|k: int| i <= k < i + lrun(s, c, i, e) ==> #[trigger] s[k] == c,
    decreases e - i,
{
    if i < e && s[i] == c {
        lemma_lrun(s, c, i + 1, e);
        assert forall|k: int| i <= k < i + lrun(s, c, i, e) implies #[trigger] s[k] == c by {
            if k > i {
                assert(s[k] == c);
            }
        }
    }
}

#[verifier::decreases_by]
proof fn bruns_dec(s: Seq<u8>, i: int, e: int) {
    if i >= 0 && i < e && i < s.len() && s[i] == 96u8 {
        lemma_lrun(s, 96u8, i, e);
    }
}

/// A length stands among the open runs.
pub(crate) open spec fn open_has(open: Seq<int>, r: int) -> bool {
    exists|k: int| 0 <= k < open.len() && #[trigger] open[k] == r
}

/// Some run of the line is open.
pub(crate) open spec fn any_open(runs: Seq<int>, open: Seq<int>) -> bool {
    exists|j: int| 0 <= j < runs.len() && open_has(open, #[trigger] runs[j])
}

/// Each run, and one shorter (a backslash can hide the first backtick).
pub(crate) open spec fn dbl(runs: Seq<int>) -> Seq<int>
    decreases runs.len(),
{
    if runs.len() == 0 {
        Seq::empty()
    } else {
        let r = runs[runs.len() - 1];
        dbl(runs.drop_last()) + seq![
            r,
            if r > 0 {
                r - 1
            } else {
                0int
            },
        ]
    }
}

/// A backslash stands just before a backtick in `s[i..e]`.
pub(crate) open spec fn has_bstick(s: Seq<u8>, i: int, e: int) -> bool {
    exists|k: int| i <= k && k + 1 < e && #[trigger] s[k] == 92u8 && s[k + 1] == 96u8
}

/// The line's code spans are in doubt: a `|` (a table row splits cells there),
/// a backslash before a backtick, or a run an earlier line left open.
pub(crate) open spec fn doubtful(line: Seq<u8>, open: Seq<int>) -> bool {
    has_byte(line, 124u8, 0, line.len() as int) || has_bstick(line, 0, line.len() as int)
        || any_open(bruns(line, 0, line.len() as int), open)
}

/// What an escaped line is written as.
pub(crate) open spec fn esc_out(line: Seq<u8>, open: Seq<int>) -> Seq<u8> {
    et(!doubtful(line, open), line)
}

/// The open runs after an escaped line.
pub(crate) open spec fn esc_open(line: Seq<u8>, open: Seq<int>) -> Seq<int> {
    if doubtful(line, open) {
        open + dbl(bruns(line, 0, line.len() as int)) + unpaired(false, line)
    } else {
        open + unpaired(true, line)
    }
}

// ---- the document ----
#[verifier::decreases_by]
proof fn eh_dec(s: Seq<u8>, a: int, fence: Option<(u8, int)>, doubt: bool, open: Seq<int>) {
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
    }
}

#[verifier::decreases_by]
proof fn blk_dec(s: Seq<u8>, a: int, fence: Option<(u8, int)>, doubt: bool, open: Seq<int>) {
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
    }
}

/// What `escape_html` writes from the line starting at `a`, with the fence that
/// is open, whether a fence is in doubt, and the runs an earlier line left
/// open.
pub(crate) open spec fn eh(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
    open: Seq<int>,
) -> Seq<u8>
    decreases s.len() - a,
    via eh_dec
{
    if a < 0 || a >= s.len() {
        Seq::empty()
    } else {
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        match fence {
            Some((c, n)) => {
                line + eh(
                    s,
                    b,
                    if fence_close(s, a, b, c, n) {
                        None
                    } else {
                        fence
                    },
                    doubt,
                    open,
                )
            },
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    line + eh(s, b, m, doubt, open)
                } else {
                    esc_out(line, open) + eh(s, b, None, doubt || lf(s, a, b), esc_open(line, open))
                }
            },
        }
    }
}

/// Every line the writer does not copy as fenced code reads with no
/// tag-opening `<`, with code spans (`spans`) or without.
pub(crate) open spec fn blk_free(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
    open: Seq<int>,
) -> bool
    decreases s.len() - a,
    via blk_dec
{
    if a < 0 || a >= s.len() {
        true
    } else {
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        match fence {
            Some((c, n)) => blk_free(
                s,
                b,
                if fence_close(s, a, b, c, n) {
                    None
                } else {
                    fence
                },
                doubt,
                open,
            ),
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    blk_free(s, b, m, doubt, open)
                } else {
                    (lt_free(false, esc_out(line, open)) || lt_free(true, esc_out(line, open)))
                        && blk_free(s, b, None, doubt || lf(s, a, b), esc_open(line, open))
                }
            },
        }
    }
}

/// Any document, from any state, has every line outside a fence free of
/// tag-opening `<`: the per-line proof (`html::lemma_et_free`) at each line.
proof fn lemma_blk_free(s: Seq<u8>, a: int, fence: Option<(u8, int)>, doubt: bool, open: Seq<int>)
    ensures
        blk_free(s, a, fence, doubt, open),
    decreases s.len() - a,
{
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        match fence {
            Some((c, n)) => {
                lemma_blk_free(
                    s,
                    b,
                    if fence_close(s, a, b, c, n) {
                        None
                    } else {
                        fence
                    },
                    doubt,
                    open,
                );
            },
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    lemma_blk_free(s, b, m, doubt, open);
                } else {
                    lemma_et_free(!doubtful(line, open), line);
                    lemma_blk_free(s, b, None, doubt || lf(s, a, b), esc_open(line, open));
                }
            },
        }
    }
}

// ---- the output, read as a document ----
/// `l[i..e]` is written as `o[j..f]`: each byte is copied, or a `<` is written
/// `&lt;`.
pub(crate) open spec fn simb(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int) -> bool
    decreases e - i,
{
    if i >= e {
        j == f
    } else {
        (j < f && l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f)) || (l[i] == 60u8 && j + 4 <= f
            && o[j] == 38u8 && o[j + 1] == 108u8 && o[j + 2] == 116u8 && o[j + 3] == 59u8 && simb(
            l,
            i + 1,
            e,
            o,
            j + 4,
            f,
        ))
    }
}

/// The ranges lie in their sequences.
pub(crate) open spec fn wf(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int) -> bool {
    0 <= i <= e <= l.len() && 0 <= j <= f <= o.len()
}

proof fn lemma_sim_step_l(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
        i < e,
    ensures
        j < f,
        (l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f)) || (l[i] == 60u8 && j + 4 <= f && o[j]
            == 38u8 && simb(l, i + 1, e, o, j + 4, f)),
{
}

proof fn lemma_sim_step_o(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
        j < f,
    ensures
        i < e,
        (l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f)) || (l[i] == 60u8 && j + 4 <= f && o[j]
            == 38u8 && simb(l, i + 1, e, o, j + 4, f)),
{
}

/// The bytes of `l` that are not `<`, for `r` of them, are copied.
proof fn lemma_sim_adv(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int, r: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
        0 <= r,
        i + r <= e,
        forall|t: int| 0 <= t < r ==> #[trigger] l[i + t] != 60u8,
    ensures
        j + r <= f,
        simb(l, i + r, e, o, j + r, f),
        forall|t: int| 0 <= t < r ==> #[trigger] o[j + t] == l[i + t],
    decreases r,
{
    if r > 0 {
        lemma_sim_step_l(l, i, e, o, j, f);
        assert(l[i + 0] != 60u8);
        assert forall|t: int| 0 <= t < r - 1 implies #[trigger] l[i + 1 + t] != 60u8 by {
            assert(l[i + (t + 1)] != 60u8);
        }
        lemma_sim_adv(l, i + 1, e, o, j + 1, f, r - 1);
        assert forall|t: int| 0 <= t < r implies #[trigger] o[j + t] == l[i + t] by {
            if t > 0 {
                assert(o[j + 1 + (t - 1)] == l[i + 1 + (t - 1)]);
            }
        }
    }
}

/// `k` copied bytes in front of a writing of the rest are a writing.
proof fn lemma_sim_copy_then(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int, k: int)
    requires
        wf(l, i, e, o, j, f),
        0 <= k,
        i + k <= e,
        j + k <= f,
        forall|t: int| 0 <= t < k ==> #[trigger] l[i + t] == o[j + t],
        simb(l, i + k, e, o, j + k, f),
    ensures
        simb(l, i, e, o, j, f),
    decreases k,
{
    if k > 0 {
        assert forall|t: int| 0 <= t < k - 1 implies #[trigger] l[i + 1 + t] == o[j + 1 + t] by {
            assert(l[i + (t + 1)] == o[j + (t + 1)]);
        }
        lemma_sim_copy_then(l, i + 1, e, o, j + 1, f, k - 1);
        assert(l[i + 0] == o[j + 0]);
    }
}

/// Equal copies are a writing.
proof fn lemma_sim_copy(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int)
    requires
        0 <= i <= e <= l.len(),
        0 <= j,
        j + (e - i) <= o.len(),
        forall|t: int| 0 <= t < e - i ==> #[trigger] l[i + t] == o[j + t],
    ensures
        simb(l, i, e, o, j, j + (e - i)),
{
    lemma_sim_copy_then(l, i, e, o, j, j + (e - i), e - i);
}

/// A writing is a writing of the same bytes in other sequences.
proof fn lemma_sim_cong(
    l1: Seq<u8>,
    i1: int,
    e1: int,
    o1: Seq<u8>,
    j1: int,
    f1: int,
    l2: Seq<u8>,
    i2: int,
    e2: int,
    o2: Seq<u8>,
    j2: int,
    f2: int,
)
    requires
        wf(l1, i1, e1, o1, j1, f1),
        wf(l2, i2, e2, o2, j2, f2),
        simb(l1, i1, e1, o1, j1, f1),
        e1 - i1 == e2 - i2,
        f1 - j1 == f2 - j2,
        forall|t: int| 0 <= t < e1 - i1 ==> #[trigger] l1[i1 + t] == l2[i2 + t],
        forall|t: int| 0 <= t < f1 - j1 ==> #[trigger] o1[j1 + t] == o2[j2 + t],
    ensures
        simb(l2, i2, e2, o2, j2, f2),
    decreases e1 - i1,
{
    if i1 < e1 {
        lemma_sim_step_l(l1, i1, e1, o1, j1, f1);
        assert(l1[i1 + 0] == l2[i2 + 0]);
        if l1[i1] == o1[j1] && simb(l1, i1 + 1, e1, o1, j1 + 1, f1) {
            assert(o1[j1 + 0] == o2[j2 + 0]);
            assert forall|t: int| 0 <= t < e1 - (i1 + 1) implies #[trigger] l1[i1 + 1 + t] == l2[i2
                + 1 + t] by {
                assert(l1[i1 + (t + 1)] == l2[i2 + (t + 1)]);
            }
            assert forall|t: int| 0 <= t < f1 - (j1 + 1) implies #[trigger] o1[j1 + 1 + t] == o2[j2
                + 1 + t] by {
                assert(o1[j1 + (t + 1)] == o2[j2 + (t + 1)]);
            }
            lemma_sim_cong(l1, i1 + 1, e1, o1, j1 + 1, f1, l2, i2 + 1, e2, o2, j2 + 1, f2);
        } else {
            assert(o1[j1 + 0] == o2[j2 + 0]);
            assert(o1[j1 + 1] == o2[j2 + 1]);
            assert(o1[j1 + 2] == o2[j2 + 2]);
            assert(o1[j1 + 3] == o2[j2 + 3]);
            assert forall|t: int| 0 <= t < e1 - (i1 + 1) implies #[trigger] l1[i1 + 1 + t] == l2[i2
                + 1 + t] by {
                assert(l1[i1 + (t + 1)] == l2[i2 + (t + 1)]);
            }
            assert forall|t: int| 0 <= t < f1 - (j1 + 4) implies #[trigger] o1[j1 + 4 + t] == o2[j2
                + 4 + t] by {
                assert(o1[j1 + (t + 4)] == o2[j2 + (t + 4)]);
            }
            lemma_sim_cong(l1, i1 + 1, e1, o1, j1 + 4, f1, l2, i2 + 1, e2, o2, j2 + 4, f2);
        }
    }
}

/// What `escape_tags` writes is a writing of its input.
proof fn lemma_sim_et(spans: bool, x: Seq<u8>, i: int)
    requires
        0 <= i <= x.len(),
    ensures
        simb(x, i, x.len() as int, et(spans, x.skip(i)), 0, et(spans, x.skip(i)).len() as int),
    decreases x.len() - i,
{
    let y = x.skip(i);
    if y.len() == 0 {
        assert(et(spans, y) == Seq::<u8>::empty());
    } else {
        lemma_tk(spans, y);
        let k = tk(spans, y);
        let e1 = et(spans, x.skip(i + k));
        assert(y.skip(k) =~= x.skip(i + k));
        lemma_sim_et(spans, x, i + k);
        let big = et(spans, y);
        assert(big == piece(spans, y) + e1);
        if opens_tag(y) {
            assert(y[0] == 60u8);
            assert(k == 1);
            assert(piece(spans, y) == amp_lt());
            assert(big.len() == 4 + e1.len());
            assert(big[0] == 38u8 && big[1] == 108u8 && big[2] == 116u8 && big[3] == 59u8);
            assert(x[i] == 60u8);
            assert forall|t: int| 0 <= t < x.len() - (i + 1) implies #[trigger] x[i + 1 + t] == x[i
                + 1 + t] by {}
            assert forall|t: int| 0 <= t < e1.len() implies #[trigger] e1[0 + t] == big[4 + t] by {
                assert(big[4 + t] == e1[t]);
            }
            lemma_sim_cong(
                x,
                i + 1,
                x.len() as int,
                e1,
                0,
                e1.len() as int,
                x,
                i + 1,
                x.len() as int,
                big,
                4,
                big.len() as int,
            );
        } else {
            assert(piece(spans, y) == y.take(k));
            assert(big.len() == k + e1.len());
            assert forall|t: int| 0 <= t < k implies #[trigger] x[i + t] == big[0 + t] by {
                assert(big[t] == y.take(k)[t]);
                assert(y[t] == x[i + t]);
            }
            assert forall|t: int| 0 <= t < e1.len() implies #[trigger] e1[0 + t] == big[k + t] by {
                assert(big[k + t] == e1[t]);
            }
            lemma_sim_cong(
                x,
                i + k,
                x.len() as int,
                e1,
                0,
                e1.len() as int,
                x,
                i + k,
                x.len() as int,
                big,
                k,
                big.len() as int,
            );
            lemma_sim_copy_then(x, i, x.len() as int, big, 0, big.len() as int, k);
        }
    }
}

/// What a writing does to line feeds: none appear but at the end, where one
/// stays and none appears.
proof fn lemma_sim_nl(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
        forall|t: int| i <= t < e - 1 ==> #[trigger] l[t] != 10u8,
    ensures
        forall|t: int| j <= t < f - 1 ==> #[trigger] o[t] != 10u8,
        i < e ==> j < f,
        i < e ==> ((o[f - 1] == 10u8) == (l[e - 1] == 10u8)),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            lemma_sim_nl(l, i + 1, e, o, j + 1, f);
            if i + 1 < e {
                assert(l[i] != 10u8);
            } else {
                assert(j + 1 == f);
            }
        } else {
            lemma_sim_nl(l, i + 1, e, o, j + 4, f);
            if i + 1 >= e {
                assert(j + 4 == f);
            }
        }
    }
}

proof fn lemma_has_unf(s: Seq<u8>, x: u8, i: int, e: int)
    requires
        i < e,
    ensures
        has_byte(s, x, i, e) == (s[i] == x || has_byte(s, x, i + 1, e)),
{
    if has_byte(s, x, i, e) {
        let k = choose|k: int| i <= k < e && #[trigger] s[k] == x;
        if k > i {
            assert(i + 1 <= k < e && s[k] == x);
        }
    }
    if s[i] == x {
        assert(i <= i < e && s[i] == x);
    }
    if has_byte(s, x, i + 1, e) {
        let k = choose|k: int| i + 1 <= k < e && #[trigger] s[k] == x;
        assert(i <= k < e && s[k] == x);
    }
}

proof fn lemma_alln_unf(s: Seq<u8>, i: int, e: int)
    requires
        i < e,
    ensures
        all_nl(s, i, e) == ((s[i] == 10u8 || s[i] == 13u8) && all_nl(s, i + 1, e)),
{
    if all_nl(s, i, e) {
        assert(s[i] == 10u8 || s[i] == 13u8);
    }
    if (s[i] == 10u8 || s[i] == 13u8) && all_nl(s, i + 1, e) {
        assert forall|k: int| i <= k < e implies #[trigger] s[k] == 10u8 || s[k] == 13u8 by {
            if k > i {
                assert(s[k] == 10u8 || s[k] == 13u8);
            }
        }
    }
}

proof fn lemma_sim_lrun(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int, c: u8)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
        c != 60u8,
        c != 38u8,
    ensures
        lrun(l, c, i, e) == lrun(o, c, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            lemma_sim_lrun(l, i + 1, e, o, j + 1, f, c);
        }
    }
}

proof fn lemma_sim_ldig(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        ldig(l, i, e) == ldig(o, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            lemma_sim_ldig(l, i + 1, e, o, j + 1, f);
        }
    }
}

proof fn lemma_ldig_digits(s: Seq<u8>, i: int, e: int)
    requires
        0 <= i <= e,
    ensures
        forall|t: int| 0 <= t < ldig(s, i, e) ==> 48u8 <= #[trigger] s[i + t] <= 57u8,
    decreases e - i,
{
    if i < e && 48u8 <= s[i] <= 57u8 {
        lemma_ldig_digits(s, i + 1, e);
        assert forall|t: int| 0 <= t < ldig(s, i, e) implies 48u8 <= #[trigger] s[i + t]
            <= 57u8 by {
            if t > 0 {
                assert(48u8 <= s[i + 1 + (t - 1)] <= 57u8);
            }
        }
    }
}

proof fn lemma_sim_has(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int, x: u8)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
        x != 60u8,
        x != 38u8,
        x != 108u8,
        x != 116u8,
        x != 59u8,
    ensures
        has_byte(l, x, i, e) == has_byte(o, x, j, f),
    decreases e - i,
{
    if i >= e {
        assert(!has_byte(l, x, i, e));
        assert(!has_byte(o, x, j, f));
    } else {
        lemma_sim_step_l(l, i, e, o, j, f);
        lemma_has_unf(l, x, i, e);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            lemma_sim_has(l, i + 1, e, o, j + 1, f, x);
            lemma_has_unf(o, x, j, f);
        } else {
            lemma_sim_has(l, i + 1, e, o, j + 4, f, x);
            lemma_has_unf(o, x, j, f);
            lemma_has_unf(o, x, j + 1, f);
            lemma_has_unf(o, x, j + 2, f);
            lemma_has_unf(o, x, j + 3, f);
        }
    }
}

proof fn lemma_sim_alln(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        all_nl(l, i, e) == all_nl(o, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        lemma_alln_unf(l, i, e);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            lemma_sim_alln(l, i + 1, e, o, j + 1, f);
            lemma_alln_unf(o, j, f);
        } else {
            lemma_alln_unf(o, j, f);
        }
    }
}

proof fn lemma_sim_tail(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        close_tail(l, i, e) == close_tail(o, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            lemma_sim_tail(l, i + 1, e, o, j + 1, f);
            lemma_sim_alln(l, i, e, o, j, f);
        }
    }
}

/// A digit run and a `.` or `)` after it, the same in both.
pub(crate) open spec fn num_mark(s: Seq<u8>, j: int, e: int) -> bool {
    ldig(s, j, e) > 0 && j + ldig(s, j, e) < e && (s[j + ldig(s, j, e)] == 46u8 || s[j + ldig(
        s,
        j,
        e,
    )] == 41u8)
}

proof fn lemma_sim_num(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        num_mark(l, i, e) == num_mark(o, j, f),
        num_mark(l, i, e) ==> simb(l, i + ldig(l, i, e) + 1, e, o, j + ldig(l, i, e) + 1, f),
{
    lemma_sim_ldig(l, i, e, o, j, f);
    let d = ldig(l, i, e);
    lemma_ldig(l, i, e);
    lemma_ldig_digits(l, i, e);
    assert forall|t: int| 0 <= t < d implies #[trigger] l[i + t] != 60u8 by {
        assert(48u8 <= l[i + t] <= 57u8);
    }
    lemma_sim_adv(l, i, e, o, j, f, d);
    if i + d < e {
        lemma_sim_step_l(l, i + d, e, o, j + d, f);
    } else {
        assert(i + d == e);
    }
    if d > 0 && i + d < e && (l[i + d] == 46u8 || l[i + d] == 41u8) {
        assert(l[i + d] != 60u8);
    }
    if d > 0 && j + d < f && (o[j + d] == 46u8 || o[j + d] == 41u8) {
        lemma_sim_step_o(l, i + d, e, o, j + d, f);
    }
}

proof fn lemma_sim_s3(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        starts3(l, i, e) == starts3(o, j, f),
{
    if starts3(l, i, e) {
        assert forall|t: int| 0 <= t < 3 implies #[trigger] l[i + t] != 60u8 by {
            assert(l[i + t] == l[i]);
        }
        lemma_sim_adv(l, i, e, o, j, f, 3);
        assert(o[j + 0] == l[i + 0] && o[j + 1] == l[i + 1] && o[j + 2] == l[i + 2]);
    }
    if starts3(o, j, f) {
        lemma_sim_step_o(l, i, e, o, j, f);
        assert(l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f));
        lemma_sim_step_o(l, i + 1, e, o, j + 1, f);
        assert(l[i + 1] == o[j + 1] && simb(l, i + 2, e, o, j + 2, f));
        lemma_sim_step_o(l, i + 2, e, o, j + 2, f);
        assert(l[i + 2] == o[j + 2]);
    }
}

proof fn lemma_sim_lf0(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        lf0(l, i, e) == lf0(o, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            let x = l[i];
            if x == 32u8 || x == 9u8 || x == 62u8 || x == 45u8 || x == 42u8 || x == 43u8 {
                lemma_sim_lf0(l, i + 1, e, o, j + 1, f);
            } else {
                lemma_sim_num(l, i, e, o, j, f);
                lemma_sim_ldig(l, i, e, o, j, f);
                if num_mark(l, i, e) {
                    lemma_sim_lf0(l, i + ldig(l, i, e) + 1, e, o, j + ldig(l, i, e) + 1, f);
                } else {
                    lemma_sim_s3(l, i, e, o, j, f);
                }
            }
        } else {
            assert(l[i] == 60u8 && o[j] == 38u8);
            assert(ldig(l, i, e) == 0);
            assert(ldig(o, j, f) == 0);
        }
    }
}

/// A place a footnote label can end is a place in what is written of the line.
proof fn lemma_sim_fscan(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        fscan(l, i, e) == fscan(o, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            if l[i] == 93u8 && i + 1 < e {
                lemma_sim_step_l(l, i + 1, e, o, j + 1, f);
                if l[i + 1] == 58u8 {
                    assert(o[j + 1] == 58u8);
                    lemma_sim_lf0(l, i + 2, e, o, j + 2, f);
                }
            }
            lemma_sim_fscan(l, i + 1, e, o, j + 1, f);
        } else {
            assert(o[j + 1] == 108u8 && o[j + 2] == 116u8 && o[j + 3] == 59u8);
            lemma_sim_fscan(l, i + 1, e, o, j + 4, f);
            assert(!cand(o, j, f) && !cand(o, j + 1, f) && !cand(o, j + 2, f) && !cand(
                o,
                j + 3,
                f,
            ));
            assert(fscan(o, j + 3, f) == fscan(o, j + 4, f));
            assert(fscan(o, j + 2, f) == fscan(o, j + 3, f));
            assert(fscan(o, j + 1, f) == fscan(o, j + 2, f));
            assert(fscan(o, j, f) == fscan(o, j + 1, f));
        }
    }
}

proof fn lemma_sim_lf_in(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        lf_in(l, i, e) == lf_in(o, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            let x = l[i];
            if x == 32u8 || x == 9u8 || x == 62u8 || x == 45u8 || x == 42u8 || x == 43u8 {
                lemma_sim_lf_in(l, i + 1, e, o, j + 1, f);
            } else {
                if x == 91u8 && i + 1 < e {
                    lemma_sim_step_l(l, i + 1, e, o, j + 1, f);
                }
                if x == 91u8 && i + 1 < e && l[i + 1] == 94u8 {
                    assert(o[j + 1] == 94u8);
                    lemma_sim_fscan(l, i + 2, e, o, j + 2, f);
                } else {
                    if x == 91u8 {
                        assert(!(i + 1 < e && l[i + 1] == 94u8));
                        assert(!(j + 1 < f && o[j + 1] == 94u8));
                    }
                    lemma_sim_num(l, i, e, o, j, f);
                    lemma_sim_ldig(l, i, e, o, j, f);
                    if num_mark(l, i, e) {
                        lemma_sim_lf_in(l, i + ldig(l, i, e) + 1, e, o, j + ldig(l, i, e) + 1, f);
                    } else {
                        lemma_sim_s3(l, i, e, o, j, f);
                    }
                }
            }
        } else {
            assert(l[i] == 60u8 && o[j] == 38u8);
            assert(ldig(l, i, e) == 0);
            assert(ldig(o, j, f) == 0);
        }
    }
}

proof fn lemma_sim_lf(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        lf(l, i, e) == lf(o, j, f),
{
    lemma_sim_lf_in(l, i, e, o, j, f);
    lemma_sim_fscan(l, i, e, o, j, f);
}

/// The fence a line opens is the same in a writing of it.
proof fn lemma_sim_open(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        fence_open(l, i, e) == fence_open(o, j, f),
{
    if e > i && (l[i] == 96u8 || l[i] == 126u8) {
        lemma_sim_step_l(l, i, e, o, j, f);
        let c = l[i];
        lemma_sim_lrun(l, i, e, o, j, f, c);
        let r = lrun(l, c, i, e);
        lemma_lrun(l, c, i, e);
        assert forall|t: int| 0 <= t < r implies #[trigger] l[i + t] != 60u8 by {
            assert(l[i + t] == c);
        }
        lemma_sim_adv(l, i, e, o, j, f, r);
        lemma_sim_has(l, i + r, e, o, j + r, f, 96u8);
    } else if f > j && (o[j] == 96u8 || o[j] == 126u8) {
        lemma_sim_step_o(l, i, e, o, j, f);
    }
}

proof fn lemma_sim_close(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int, c: u8, n: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
        c == 96u8 || c == 126u8,
    ensures
        fence_close(l, i, e, c, n) == fence_close(o, j, f, c, n),
{
    lemma_sim_lrun(l, i, e, o, j, f, 32u8);
    let sp = lrun(l, 32u8, i, e);
    lemma_lrun(l, 32u8, i, e);
    assert forall|t: int| 0 <= t < sp implies #[trigger] l[i + t] != 60u8 by {
        assert(l[i + t] == 32u8);
    }
    lemma_sim_adv(l, i, e, o, j, f, sp);
    lemma_sim_lrun(l, i + sp, e, o, j + sp, f, c);
    let k = lrun(l, c, i + sp, e);
    lemma_lrun(l, c, i + sp, e);
    assert forall|t: int| 0 <= t < k implies #[trigger] l[i + sp + t] != 60u8 by {
        assert(l[i + sp + t] == c);
    }
    lemma_sim_adv(l, i + sp, e, o, j + sp, f, k);
    lemma_sim_tail(l, i + sp + k, e, o, j + sp + k, f);
}

// ---- the lines of the output ----
proof fn lemma_line_end_props(s: Seq<u8>, a: int)
    requires
        0 <= a < s.len(),
    ensures
        a < line_end(s, a) <= s.len(),
        forall|k: int| a <= k < line_end(s, a) - 1 ==> #[trigger] s[k] != 10u8,
        s[line_end(s, a) - 1] == 10u8 || line_end(s, a) == s.len(),
{
    lemma_nl_from(s, a);
}

/// A line followed by the rest is read as that line.
proof fn lemma_le_piece(p: Seq<u8>, r: Seq<u8>)
    requires
        p.len() > 0,
        forall|k: int| 0 <= k < p.len() - 1 ==> #[trigger] p[k] != 10u8,
        p[p.len() - 1] == 10u8 || r.len() == 0,
    ensures
        line_end(p + r, 0) == p.len(),
        (p + r).subrange(0, p.len() as int) =~= p,
        (p + r).skip(p.len() as int) =~= r,
{
    let o = p + r;
    lemma_nl_from(o, 0);
    assert forall|k: int| 0 <= k < p.len() - 1 implies #[trigger] o[k] != 10u8 by {
        assert(o[k] == p[k]);
    }
    if p[p.len() - 1] == 10u8 {
        assert(o[p.len() - 1] == 10u8);
        assert(nl_from(o, 0) <= p.len() - 1);
        assert(nl_from(o, 0) >= p.len() - 1);
    } else {
        assert forall|k: int| 0 <= k < p.len() implies #[trigger] o[k] != 10u8 by {
            assert(o[k] == p[k]);
        }
        assert(nl_from(o, 0) >= p.len());
        assert(r.len() == 0);
        assert(o =~= p);
    }
}

#[verifier::decreases_by]
proof fn bfo_dec(o: Seq<u8>, fence: Option<(u8, int)>, doubt: bool) {
    if o.len() > 0 {
        lemma_line_end(o, 0);
    }
}

/// `blk_free`, read off the output itself: its lines and fences are found in
/// the written document with the same rules.
pub(crate) open spec fn bfo(o: Seq<u8>, fence: Option<(u8, int)>, doubt: bool) -> bool
    decreases o.len(),
    via bfo_dec
{
    if o.len() == 0 {
        true
    } else {
        let b = line_end(o, 0);
        let line = o.subrange(0, b);
        let rest = o.skip(b);
        match fence {
            Some((c, n)) => bfo(
                rest,
                if fence_close(o, 0, b, c, n) {
                    None
                } else {
                    fence
                },
                doubt,
            ),
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(o, 0, b)
                };
                if m is Some {
                    bfo(rest, m, doubt)
                } else {
                    (lt_free(false, line) || lt_free(true, line)) && bfo(
                        rest,
                        None,
                        doubt || lf(o, 0, b),
                    )
                }
            },
        }
    }
}

/// The fence is one the rules open.
pub(crate) open spec fn fence_ok(fence: Option<(u8, int)>) -> bool {
    match fence {
        Some((c, n)) => c == 96u8 || c == 126u8,
        None => true,
    }
}

/// The document the writer writes, read by the same rules, has every line
/// outside a fence free of tag-opening `<`, and finds the fences the writer
/// found: the lines are the writer's lines, the fences close where it closed
/// them.
proof fn lemma_bfo(s: Seq<u8>, a: int, fence: Option<(u8, int)>, doubt: bool, open: Seq<int>)
    requires
        fence_ok(fence),
    ensures
        bfo(eh(s, a, fence, doubt, open), fence, doubt),
    decreases s.len() - a,
{
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
        lemma_line_end_props(s, a);
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        match fence {
            Some((c, n)) => {
                let fence2 = if fence_close(s, a, b, c, n) {
                    None
                } else {
                    fence
                };
                lemma_bfo(s, b, fence2, doubt, open);
                let rest = eh(s, b, fence2, doubt, open);
                if b == s.len() {
                    assert(rest == Seq::<u8>::empty());
                }
                assert forall|k: int| 0 <= k < line.len() - 1 implies #[trigger] line[k]
                    != 10u8 by {
                    assert(line[k] == s[a + k]);
                }
                assert(line[line.len() - 1] == s[b - 1]);
                lemma_le_piece(line, rest);
                let o = line + rest;
                lemma_sim_copy(s, a, b, o, 0);
                lemma_sim_close(s, a, b, o, 0, line.len() as int, c, n);
            },
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    lemma_bfo(s, b, m, doubt, open);
                    let rest = eh(s, b, m, doubt, open);
                    if b == s.len() {
                        assert(rest == Seq::<u8>::empty());
                    }
                    assert forall|k: int| 0 <= k < line.len() - 1 implies #[trigger] line[k]
                        != 10u8 by {
                        assert(line[k] == s[a + k]);
                    }
                    assert(line[line.len() - 1] == s[b - 1]);
                    lemma_le_piece(line, rest);
                    let o = line + rest;
                    lemma_sim_copy(s, a, b, o, 0);
                    lemma_sim_open(s, a, b, o, 0, line.len() as int);
                } else {
                    let doubt2 = doubt || lf(s, a, b);
                    let open2 = esc_open(line, open);
                    lemma_bfo(s, b, None, doubt2, open2);
                    let rest = eh(s, b, None, doubt2, open2);
                    let spans = !doubtful(line, open);
                    let p = et(spans, line);
                    assert(esc_out(line, open) == p);
                    // the line is a writing of itself, and what is written has its shape
                    lemma_sim_et(spans, line, 0);
                    assert(line.skip(0) =~= line);
                    assert forall|k: int| 0 <= k < line.len() - 1 implies #[trigger] line[k]
                        != 10u8 by {
                        assert(line[k] == s[a + k]);
                    }
                    lemma_sim_nl(line, 0, line.len() as int, p, 0, p.len() as int);
                    assert(line[line.len() - 1] == s[b - 1]);
                    assert(p.len() > 0);
                    if b == s.len() {
                        assert(rest == Seq::<u8>::empty());
                    }
                    assert(p[p.len() - 1] == 10u8 || rest.len() == 0);
                    lemma_le_piece(p, rest);
                    lemma_et_free(spans, line);
                    let o = p + rest;
                    assert forall|t: int| 0 <= t < line.len() implies #[trigger] line[0 + t] == s[a
                        + t] by {}
                    lemma_sim_cong(
                        line,
                        0,
                        line.len() as int,
                        p,
                        0,
                        p.len() as int,
                        s,
                        a,
                        b,
                        o,
                        0,
                        p.len() as int,
                    );
                    lemma_sim_open(s, a, b, o, 0, p.len() as int);
                    lemma_sim_lf(s, a, b, o, 0, p.len() as int);
                }
            },
        }
    }
}

// ---- the document, read as one inline text ----
/// The text a renderer reads inline: what `escape_html` writes for every line
/// outside a fence, one after the other (`eh` with the fenced lines left out).
/// Read as CommonMark reads inline text (`html::lt_free(true, ..)`: a backslash
/// and the byte after it, a code span from a backtick run to the next run of
/// exactly the same length *anywhere later*, or a run alone), a span can cross
/// a line break, and a line the writer kept its spans on is read from a
/// position a span of an earlier line may have taken over.
pub(crate) open spec fn edt(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
    open: Seq<int>,
) -> Seq<u8>
    decreases s.len() - a,
    via edt_dec
{
    if a < 0 || a >= s.len() {
        Seq::empty()
    } else {
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        match fence {
            Some((c, n)) => edt(
                s,
                b,
                if fence_close(s, a, b, c, n) {
                    None
                } else {
                    fence
                },
                doubt,
                open,
            ),
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    edt(s, b, m, doubt, open)
                } else {
                    esc_out(line, open) + edt(
                        s,
                        b,
                        None,
                        doubt || lf(s, a, b),
                        esc_open(line, open),
                    )
                }
            },
        }
    }
}

#[verifier::decreases_by]
proof fn edt_dec(s: Seq<u8>, a: int, fence: Option<(u8, int)>, doubt: bool, open: Seq<int>) {
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
    }
}

/// The text `z` reads with no tag-opening `<` outside a code span, and, for
/// each length `op` holds, a span that a run of that length opens before `z`
/// and closes in it leaves `z` reading free after its closing run.
pub(crate) open spec fn doc_ok(z: Seq<u8>, op: Seq<int>) -> bool {
    lt_free(true, z) && forall|n: int| n > 0 && open_has(op, n) ==> after_ok(n, z)
}

/// A length stands in the first or in the second.
proof fn lemma_has_cat(a: Seq<int>, b: Seq<int>, r: int)
    ensures
        open_has(a, r) ==> open_has(a + b, r),
        open_has(b, r) ==> open_has(a + b, r),
{
    if open_has(a, r) {
        let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == r;
        assert((a + b)[k] == r);
    }
    if open_has(b, r) {
        let k = choose|k: int| 0 <= k < b.len() && #[trigger] b[k] == r;
        assert((a + b)[a.len() + k] == r);
    }
}

/// Each run and one shorter are in `dbl`.
proof fn lemma_dbl_has(runs: Seq<int>, r: int)
    requires
        open_has(runs, r),
    ensures
        open_has(dbl(runs), r),
        r > 0 ==> open_has(dbl(runs), r - 1),
    decreases runs.len(),
{
    let m = runs.len() - 1;
    let q = runs[m];
    let pre = dbl(runs.drop_last());
    let k = choose|k: int| 0 <= k < runs.len() && #[trigger] runs[k] == r;
    if k == m {
        assert(dbl(runs) == pre + seq![
            q,
            if q > 0 {
                q - 1
            } else {
                0int
            },
        ]);
        assert(dbl(runs)[pre.len() as int] == r);
        if r > 0 {
            assert(dbl(runs)[pre.len() as int + 1] == r - 1);
        }
    } else {
        assert(runs.drop_last()[k] == r);
        lemma_dbl_has(runs.drop_last(), r);
        lemma_has_cat(
            pre,
            seq![
                q,
                if q > 0 {
                    q - 1
                } else {
                    0int
                },
            ],
            r,
        );
        if r > 0 {
            lemma_has_cat(
                pre,
                seq![
                    q,
                    if q > 0 {
                        q - 1
                    } else {
                        0int
                    },
                ],
                r - 1,
            );
        }
    }
}

/// The length of a maximal run of backticks that starts at `a` is one of
/// `bruns` of `y[i..]`.
proof fn lemma_bruns_has(y: Seq<u8>, i: int, a: int)
    requires
        0 <= i <= a,
        a < y.len(),
        y[a] == 96u8,
        a == 0 || y[a - 1] != 96u8,
    ensures
        open_has(bruns(y, i, y.len() as int), lrun(y, 96u8, a, y.len() as int)),
    decreases y.len() - i,
{
    let e = y.len() as int;
    if y[i] == 96u8 {
        lemma_lrun(y, 96u8, i, e);
        let r = lrun(y, 96u8, i, e);
        assert(bruns(y, i, e) == seq![r] + bruns(y, i + r, e));
        if a == i {
            assert(bruns(y, i, e)[0] == r);
        } else {
            assert(a >= i + r) by {
                if a < i + r {
                    assert(y[a - 1] == 96u8);
                }
            }
            lemma_bruns_has(y, i + r, a);
            lemma_has_cat(seq![r], bruns(y, i + r, e), lrun(y, 96u8, a, e));
        }
    } else {
        assert(a > i);
        lemma_bruns_has(y, i + 1, a);
    }
}

/// A position a token can start at inside a run of backticks: at the start of
/// the run, or just after its first backtick when a backslash stands before it.
pub(crate) open spec fn elig(y: Seq<u8>, k: int) -> bool {
    0 <= k < y.len() && y[k] == 96u8 && (k == 0 || y[k - 1] != 96u8 || (k >= 2 && y[k - 2] == 92u8))
}

/// The run read at such a position has the length of a maximal run, or one
/// less: one of `dbl(bruns(y))`.
proof fn lemma_elig_member(y: Seq<u8>, k: int)
    requires
        elig(y, k),
    ensures
        open_has(dbl(bruns(y, 0, y.len() as int)), lrun(y, 96u8, k, y.len() as int)),
{
    let e = y.len() as int;
    if k == 0 || y[k - 1] != 96u8 {
        lemma_bruns_has(y, 0, k);
        lemma_dbl_has(bruns(y, 0, e), lrun(y, 96u8, k, e));
    } else {
        assert(y[k - 2] == 92u8);
        lemma_bruns_has(y, 0, k - 1);
        lemma_lrun(y, 96u8, k - 1, e);
        let r = lrun(y, 96u8, k - 1, e);
        assert(r == 1 + lrun(y, 96u8, k, e));
        lemma_dbl_has(bruns(y, 0, e), r);
    }
}

/// The run `bt_run` reads at `p` is the run of `lrun` to the end of `y`.
proof fn lemma_bt_lrun(y: Seq<u8>, p: int)
    requires
        0 <= p <= y.len(),
    ensures
        bt_run(y.skip(p)) == lrun(y, 96u8, p, y.len() as int),
    decreases y.len() - p,
{
    if p < y.len() && y[p] == 96u8 {
        lemma_bt_lrun(y, p + 1);
        assert(y.skip(p).skip(1) =~= y.skip(p + 1));
    }
}

/// A reading of a line from a position where a token can start: every run it
/// opens that nothing in the line closes has the length of a maximal run, or
/// one less. The reading starts at `p`, and each token ends just after a
/// backslash pair, a byte, or a run of backticks, so the next is a position of
/// the same kind.
proof fn lemma_unp_elig(y: Seq<u8>, p: int)
    requires
        0 <= p <= y.len(),
        p == y.len() || y[p] != 96u8 || elig(y, p),
    ensures
        all_in(unpaired(true, y.skip(p)), dbl(bruns(y, 0, y.len() as int))),
    decreases y.len() - p,
{
    let e = y.len() as int;
    if p < e {
        let ys = y.skip(p);
        lemma_tk(true, ys);
        let t = tk(true, ys);
        let p2 = p + t;
        assert(ys.skip(t) =~= y.skip(p2));
        assert(ys[0] == y[p]);
        if ys[0] == 92u8 {
            if t == 2 {
                assert(p2 >= 2 && y[p2 - 2] == 92u8);
            }
        } else if ys[0] == 96u8 {
            let n = bt_run(ys);
            lemma_bt_run(ys);
            lemma_close_some(ys, n, 0, n);
            match close_end(ys, n, 0, n) {
                Some(m) => {
                    assert(ys[m - 1] == 96u8);
                    assert(m == ys.len() || ys[m] != 96u8);
                    assert(p2 == e || y[p2] != 96u8);
                },
                None => {
                    assert(p2 == e || y[p2] != 96u8);
                },
            }
        } else {
            assert(t == 1);
            assert(y[p2 - 1] != 96u8);
        }
        lemma_unp_elig(y, p2);
        if ys[0] != 92u8 && ys[0] == 96u8 && close_end(ys, bt_run(ys), 0, bt_run(ys)) is None {
            lemma_bt_lrun(y, p);
            lemma_elig_member(y, p);
            let u = unpaired(true, ys);
            let w = unpaired(true, y.skip(p2));
            assert(u == seq![bt_run(ys)] + w);
            let d = dbl(bruns(y, 0, e));
            assert forall|j: int| 0 <= j < u.len() implies open_has(d, #[trigger] u[j]) by {
                if j > 0 {
                    assert(u[j] == w[j - 1]);
                }
            }
        } else {
            assert(unpaired(true, ys) == unpaired(true, y.skip(p2)));
        }
    }
}

/// A writing of a line has the line's backtick runs.
proof fn lemma_sim_bruns(l: Seq<u8>, i: int, e: int, o: Seq<u8>, j: int, f: int)
    requires
        wf(l, i, e, o, j, f),
        simb(l, i, e, o, j, f),
    ensures
        bruns(l, i, e) == bruns(o, j, f),
    decreases e - i,
{
    if i < e {
        lemma_sim_step_l(l, i, e, o, j, f);
        if l[i] == o[j] && simb(l, i + 1, e, o, j + 1, f) {
            if l[i] == 96u8 {
                lemma_sim_lrun(l, i, e, o, j, f, 96u8);
                let r = lrun(l, 96u8, i, e);
                lemma_lrun(l, 96u8, i, e);
                assert forall|t: int| 0 <= t < r implies #[trigger] l[i + t] != 60u8 by {
                    assert(l[i + t] == 96u8);
                }
                lemma_sim_adv(l, i, e, o, j, f, r);
                lemma_sim_bruns(l, i + r, e, o, j + r, f);
                assert(bruns(l, i, e) == seq![r] + bruns(l, i + r, e));
                assert(bruns(o, j, f) == seq![r] + bruns(o, j + r, f));
            } else {
                lemma_sim_bruns(l, i + 1, e, o, j + 1, f);
                assert(bruns(l, i, e) == bruns(l, i + 1, e));
                assert(bruns(o, j, f) == bruns(o, j + 1, f));
            }
        } else {
            assert(o[j] == 38u8 && o[j + 1] == 108u8 && o[j + 2] == 116u8 && o[j + 3] == 59u8);
            lemma_sim_bruns(l, i + 1, e, o, j + 4, f);
            assert(bruns(l, i, e) == bruns(l, i + 1, e));
            assert(bruns(o, j, f) == bruns(o, j + 1, f));
            assert(bruns(o, j + 1, f) == bruns(o, j + 2, f));
            assert(bruns(o, j + 2, f) == bruns(o, j + 3, f));
            assert(bruns(o, j + 3, f) == bruns(o, j + 4, f));
        }
    }
}

/// A line the writer escaped without spans (a doubtful one) reads, from any
/// position a token can start at, with every run it leaves open among the
/// runs it recorded.
proof fn lemma_d_unp(line: Seq<u8>, op: Seq<int>, p: int)
    requires
        doubtful(line, op),
        0 <= p <= et(false, line).len(),
        p == et(false, line).len() || et(false, line)[p] != 96u8 || elig(et(false, line), p),
    ensures
        all_in(unpaired(true, et(false, line).skip(p)), esc_open(line, op)),
{
    let x = et(false, line);
    lemma_sim_et(false, line, 0);
    assert(line.skip(0) =~= line);
    lemma_sim_bruns(line, 0, line.len() as int, x, 0, x.len() as int);
    lemma_unp_elig(x, p);
    let u = unpaired(true, x.skip(p));
    let d = dbl(bruns(line, 0, line.len() as int));
    let o2 = esc_open(line, op);
    assert(o2 == op + d + unpaired(false, line));
    assert forall|j: int| 0 <= j < u.len() implies open_has(o2, #[trigger] u[j]) by {
        assert(open_has(d, u[j]));
        lemma_has_cat(op, d, u[j]);
        lemma_has_cat(op + d, unpaired(false, line), u[j]);
    }
}

/// The length a closing run has is the length of a maximal run of the line.
proof fn lemma_close_in_bruns(y: Seq<u8>, n: int)
    requires
        n > 0,
        close_end(y, 0, 0, n) is Some,
    ensures
        open_has(bruns(y, 0, y.len() as int), n),
{
    lemma_close_none(y, 0, 0, n);
    let a = choose|a: int| a >= 0 && #[trigger] exact_run(y, a, n);
    assert(y[a] == 96u8);
    let e = y.len() as int;
    lemma_lrun(y, 96u8, a, e);
    let r = lrun(y, 96u8, a, e);
    if r < n {
        assert(y[a + r] == 96u8);
    }
    if r > n {
        assert(y[a + n] == 96u8);
    }
    assert(r == n);
    lemma_bruns_has(y, 0, a);
}

/// One line of the document, written from `line` with the runs `op` open,
/// followed by the rest of the document: the text reads free, and a span that
/// an open run begins reads free after its closing run.
proof fn lemma_line_doc(line: Seq<u8>, op: Seq<int>, rest: Seq<u8>)
    requires
        line.len() > 0,
        forall|k: int| 0 <= k < line.len() - 1 ==> #[trigger] line[k] != 10u8,
        line[line.len() - 1] == 10u8 || rest.len() == 0,
        doc_ok(rest, esc_open(line, op)),
    ensures
        doc_ok(esc_out(line, op) + rest, op),
{
    let dbt = doubtful(line, op);
    let spans = !dbt;
    let x = et(spans, line);
    let op2 = esc_open(line, op);
    assert(esc_out(line, op) == x);
    lemma_et_free(spans, line);
    lemma_sim_et(spans, line, 0);
    assert(line.skip(0) =~= line);
    lemma_sim_nl(line, 0, line.len() as int, x, 0, x.len() as int);
    assert(x.len() > 0);
    assert(x[x.len() - 1] == 10u8 || rest.len() == 0);
    // every length op holds is held by op2
    assert forall|n: int| n > 0 && open_has(op2, n) implies after_ok(n, rest) by {}
    assert forall|n: int| open_has(op, n) implies open_has(op2, n) by {
        if dbt {
            lemma_has_cat(op, dbl(bruns(line, 0, line.len() as int)), n);
            lemma_has_cat(op + dbl(bruns(line, 0, line.len() as int)), unpaired(false, line), n);
        } else {
            lemma_has_cat(op, unpaired(true, line), n);
        }
    }
    // the line, read inside the document
    if dbt {
        lemma_lt_spans(x);
        lemma_d_unp(line, op, 0);
        assert(x.skip(0) =~= x);
    } else {
        assert forall|j: int| 0 <= j < unpaired(true, x).len() implies open_has(
            op2,
            #[trigger] unpaired(true, x)[j],
        ) by {
            assert(unpaired(true, x) == unpaired(true, line));
            assert(op2 == op + unpaired(true, line));
            assert(open_has(unpaired(true, line), unpaired(true, x)[j]));
            lemma_has_cat(op, unpaired(true, line), unpaired(true, x)[j]);
        }
    }
    lemma_cont(x, rest, op2);
    // a span an open run begins
    assert forall|n: int| n > 0 && #[trigger] open_has(op, n) implies after_ok(n, x + rest) by {
        assert(open_has(op2, n));
        assert(after_ok(n, rest));
        match close_end(x, 0, 0, n) {
            Some(e) => {
                // only a doubtful line has a run an open length closes on
                if !dbt {
                    lemma_et_none(true, line, 0, n);
                    assert(none_at(x, 0, n) == none_at(line, 0, n));
                    if close_end(line, 0, 0, n) is Some {
                        lemma_close_in_bruns(line, n);
                        let j = choose|j: int|
                            0 <= j < bruns(line, 0, line.len() as int).len() && #[trigger] bruns(
                                line,
                                0,
                                line.len() as int,
                            )[j] == n;
                        assert(open_has(op, bruns(line, 0, line.len() as int)[j]));
                        assert(any_open(bruns(line, 0, line.len() as int), op));
                    }
                    assert(false);
                }
                lemma_close_some(x, 0, 0, n);
                assert(e <= x.len());
                assert(x[e - 1] == 96u8);
                assert(e == x.len() || x[e] != 96u8);
                if e < x.len() {
                    lemma_cc1(x, rest, 0, 0, n, e);
                } else {
                    assert(rest.len() == 0);
                    assert(x + rest =~= x);
                }
                assert((x + rest).skip(e) =~= x.skip(e) + rest);
                lemma_lt_sfx(x, e);
                lemma_lt_spans(x.skip(e));
                lemma_d_unp(line, op, e);
                assert(x.skip(e).len() == 0 || x.skip(e)[x.skip(e).len() - 1] == 10u8 || rest.len()
                    == 0) by {
                    if x.skip(e).len() > 0 {
                        assert(x.skip(e)[x.skip(e).len() - 1] == x[x.len() - 1]);
                    }
                }
                lemma_cont(x.skip(e), rest, op2);
            },
            None => {
                if rest.len() > 0 {
                    assert(x[x.len() - 1] == 10u8);
                    lemma_cc2(x, rest, 0, 0, n);
                    match close_end(rest, 0, 0, n) {
                        Some(e2) => {
                            lemma_close_some(rest, 0, 0, n);
                            assert(close_end(x + rest, 0, 0, n) == Some(x.len() + e2));
                            lemma_skip_cat(x, rest, e2);
                        },
                        None => {},
                    }
                } else {
                    assert(x + rest =~= x);
                }
            },
        }
    }
}

/// The document `escape_html` writes, read as one inline text, has no
/// tag-opening `<` outside a code span, from any state.
proof fn lemma_edt(s: Seq<u8>, a: int, fence: Option<(u8, int)>, doubt: bool, open: Seq<int>)
    ensures
        doc_ok(edt(s, a, fence, doubt, open), open),
    decreases s.len() - a,
{
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
        lemma_line_end_props(s, a);
        let b = line_end(s, a);
        let line = s.subrange(a, b);
        match fence {
            Some((c, n)) => {
                lemma_edt(
                    s,
                    b,
                    if fence_close(s, a, b, c, n) {
                        None
                    } else {
                        fence
                    },
                    doubt,
                    open,
                );
            },
            None => {
                let m = if doubt {
                    None
                } else {
                    fence_open(s, a, b)
                };
                if m is Some {
                    lemma_edt(s, b, m, doubt, open);
                } else {
                    let doubt2 = doubt || lf(s, a, b);
                    let open2 = esc_open(line, open);
                    lemma_edt(s, b, None, doubt2, open2);
                    let rest = edt(s, b, None, doubt2, open2);
                    if b == s.len() {
                        assert(rest == Seq::<u8>::empty());
                    }
                    assert forall|k: int| 0 <= k < line.len() - 1 implies #[trigger] line[k]
                        != 10u8 by {
                        assert(line[k] == s[a + k]);
                    }
                    assert(line[line.len() - 1] == s[b - 1]);
                    lemma_line_doc(line, open, rest);
                }
            },
        }
    }
}

// ---- the code ----
/// The lengths a vector of `usize` holds, as integers.
pub(crate) open spec fn ints(v: Seq<usize>) -> Seq<int> {
    v.map_values(|x: usize| x as int)
}

} // verus!
