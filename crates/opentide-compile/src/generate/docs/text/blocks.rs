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
//!   one (white space, quote marks, list markers and numbers, then three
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
//! What is not proved: that the output, read as a document, has the fences the
//! state machine found (the reading of the output is not shown to equal the
//! reading of the input, though only a `<` changes), and that a line's code
//! spans, kept when its backtick runs pair with no earlier unpaired run, are
//! spans to a renderer. The `pulldown-cmark` property tests hold both.

use super::html::{copy_range, tags_bytes};
#[cfg(verus_keep_ghost)]
use super::html::{et, lemma_et_free, lt_free, unpaired};
use vstd::prelude::*;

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
    decreases s.len() - i,
{
    if i < s.len() && s[i] != 10u8 {
        lemma_nl_from(s, i + 1);
    }
}

proof fn lemma_line_end(s: Seq<u8>, a: int)
    requires
        0 <= a < s.len(),
    ensures
        a < line_end(s, a) <= s.len(),
{
    lemma_nl_from(s, a);
}

// ---- the fence rules ----

/// The end of `s[a..e]` without its trailing line feeds and carriage returns.
pub(crate) open spec fn trim_end(s: Seq<u8>, a: int, e: int) -> int
    decreases e - a,
{
    if e > a && (s[e - 1] == 10u8 || s[e - 1] == 13u8) {
        trim_end(s, a, e - 1)
    } else {
        e
    }
}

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

/// Only spaces and tabs stand in `s[i..e]`.
pub(crate) open spec fn all_st(s: Seq<u8>, i: int, e: int) -> bool {
    forall|k: int| i <= k < e ==> #[trigger] s[k] == 32u8 || s[k] == 9u8
}

/// The fence character and the length of its run when the line `s[a..b]` opens
/// a fenced code block (CommonMark 4.5): a run of at least three backticks or
/// tildes at the start of the line; a backtick fence's info string holds no
/// backtick.
pub(crate) open spec fn fence_open(s: Seq<u8>, a: int, b: int) -> Option<(u8, int)> {
    let e = trim_end(s, a, b);
    if e > a && (s[a] == 96u8 || s[a] == 126u8) {
        let c = s[a];
        let r = lrun(s, c, a, e);
        if r >= 3 && !(c == 96u8 && has_byte(s, 96u8, a + r, e)) {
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
    let e = trim_end(s, a, b);
    let sp = lrun(s, 32u8, a, e);
    sp <= 3 && lrun(s, c, a + sp, e) >= n && all_st(s, a + sp + lrun(s, c, a + sp, e), e)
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

/// A renderer could read the line `s[j..e]` as opening a fence: white space,
/// quote marks and list markers (`>`, `-`, `*`, `+`, a number and `.` or `)`)
/// of any depth, then three backticks or tildes.
pub(crate) open spec fn lf(s: Seq<u8>, j: int, e: int) -> bool
    decreases e - j,
{
    if j >= e {
        false
    } else if s[j] == 32u8 || s[j] == 9u8 || s[j] == 62u8 || s[j] == 45u8 || s[j] == 42u8
        || s[j] == 43u8 {
        lf(s, j + 1, e)
    } else if ldig(s, j, e) > 0 && j + ldig(s, j, e) < e && (s[j + ldig(s, j, e)] == 46u8
        || s[j + ldig(s, j, e)] == 41u8) {
        lf(s, j + ldig(s, j, e) + 1, e)
    } else {
        starts3(s, j, e)
    }
}

proof fn lemma_ldig(s: Seq<u8>, i: int, e: int)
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

proof fn lemma_lrun(s: Seq<u8>, c: u8, i: int, e: int)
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
        dbl(runs.drop_last()) + seq![r, if r > 0 { r - 1 } else { 0int }]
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
proof fn eh_dec(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
    open: Seq<int>,
) {
    if a >= 0 && a < s.len() {
        lemma_line_end(s, a);
    }
}

#[verifier::decreases_by]
proof fn blk_dec(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
    open: Seq<int>,
) {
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
proof fn lemma_blk_free(
    s: Seq<u8>,
    a: int,
    fence: Option<(u8, int)>,
    doubt: bool,
    open: Seq<int>,
)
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
                lemma_blk_free(s, b, if fence_close(s, a, b, c, n) { None } else { fence }, doubt, open);
            },
            None => {
                let m = if doubt { None } else { fence_open(s, a, b) };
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

// ---- the code ----

/// The lengths a vector of `usize` holds, as integers.
pub(crate) open spec fn ints(v: Seq<usize>) -> Seq<int> {
    v.map_values(|x: usize| x as int)
}


/// The end of the line that starts at `a`, line feed included.
fn line_end_pos(bytes: &[u8], a: usize) -> (r: usize)
    requires
        a < bytes.len(),
    ensures
        r as int == line_end(bytes@, a as int),
        a < r <= bytes.len(),
{
    let len = bytes.len();
    let mut k = a;
    while k < len && bytes[k] != 10
        invariant
            a <= k <= len == bytes@.len(),
            nl_from(bytes@, a as int) == nl_from(bytes@, k as int),
        decreases len - k,
    {
        k += 1;
    }
    proof {
        lemma_nl_from(bytes@, a as int);
    }
    if k < len {
        k + 1
    } else {
        len
    }
}

/// The end of `bytes[a..b]` without its trailing line feeds and carriage
/// returns.
fn trim_end_pos(bytes: &[u8], a: usize, b: usize) -> (r: usize)
    requires
        a <= b <= bytes.len(),
    ensures
        r as int == trim_end(bytes@, a as int, b as int),
        a <= r <= b,
{
    let mut e = b;
    while e > a && (bytes[e - 1] == 10 || bytes[e - 1] == 13)
        invariant
            a <= e <= b <= bytes.len(),
            trim_end(bytes@, a as int, b as int) == trim_end(bytes@, a as int, e as int),
        decreases e - a,
    {
        e -= 1;
    }
    e
}

/// The number of bytes `c` that `bytes[i..e]` starts with.
fn run_len(bytes: &[u8], c: u8, i: usize, e: usize) -> (r: usize)
    requires
        i <= e <= bytes.len(),
    ensures
        r as int == lrun(bytes@, c, i as int, e as int),
        i + r <= e,
{
    let mut k = i;
    while k < e && bytes[k] == c
        invariant
            i <= k <= e <= bytes.len(),
            lrun(bytes@, c, i as int, e as int) == (k - i) + lrun(bytes@, c, k as int, e as int),
        decreases e - k,
    {
        k += 1;
    }
    k - i
}

/// A byte `x` stands in `bytes[i..e]`.
fn find_byte(bytes: &[u8], x: u8, i: usize, e: usize) -> (r: bool)
    requires
        i <= e <= bytes.len(),
    ensures
        r == has_byte(bytes@, x, i as int, e as int),
{
    let mut k = i;
    while k < e
        invariant
            i <= k <= e <= bytes.len(),
            !has_byte(bytes@, x, i as int, k as int),
        decreases e - k,
    {
        if bytes[k] == x {
            return true;
        }
        proof {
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

/// Only spaces and tabs stand in `bytes[i..e]`.
fn only_st(bytes: &[u8], i: usize, e: usize) -> (r: bool)
    requires
        i <= e <= bytes.len(),
    ensures
        r == all_st(bytes@, i as int, e as int),
{
    let mut k = i;
    while k < e
        invariant
            i <= k <= e <= bytes.len(),
            all_st(bytes@, i as int, k as int),
        decreases e - k,
    {
        if bytes[k] != 32 && bytes[k] != 9 {
            return false;
        }
        proof {
            assert forall|j: int| i <= j < k + 1 implies #[trigger] bytes@[j] == 32u8
                || bytes@[j] == 9u8 by {
                if j < k {
                    assert(all_st(bytes@, i as int, k as int));
                }
            }
        }
        k += 1;
    }
    true
}

/// The fence character and the length of its run when the line `bytes[a..b]`
/// opens a fenced code block ([`fence_open`]).
#[expect(clippy::many_single_char_names, reason = "the positions of a line: start, end, bytes")]
pub(crate) fn fence_marker(bytes: &[u8], a: usize, b: usize) -> (r: Option<(u8, usize)>)
    requires
        a <= b <= bytes.len(),
    ensures
        fence_open(bytes@, a as int, b as int) == match r {
            Some((c, n)) => Some((c, n as int)),
            None => None::<(u8, int)>,
        },
{
    let e = trim_end_pos(bytes, a, b);
    if e > a && (bytes[a] == b'`' || bytes[a] == b'~') {
        let c = bytes[a];
        let r = run_len(bytes, c, a, e);
        if r >= 3 && !(c == b'`' && find_byte(bytes, b'`', a + r, e)) {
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
#[expect(clippy::many_single_char_names, reason = "the positions of a line: start, end, bytes")]
pub(crate) fn fence_closes(bytes: &[u8], a: usize, b: usize, c: u8, n: usize) -> (r: bool)
    requires
        a <= b <= bytes.len(),
    ensures
        r == fence_close(bytes@, a as int, b as int, c, n as int),
{
    let e = trim_end_pos(bytes, a, b);
    let sp = run_len(bytes, 32, a, e);
    if sp > 3 {
        return false;
    }
    let k = run_len(bytes, c, a + sp, e);
    k >= n && only_st(bytes, a + sp + k, e)
}

/// The number of ASCII digits `bytes[i..e]` starts with.
fn digit_len(bytes: &[u8], i: usize, e: usize) -> (r: usize)
    requires
        i <= e <= bytes.len(),
    ensures
        r as int == ldig(bytes@, i as int, e as int),
        i + r <= e,
{
    let mut k = i;
    while k < e && 48 <= bytes[k] && bytes[k] <= 57
        invariant
            i <= k <= e <= bytes.len(),
            ldig(bytes@, i as int, e as int) == (k - i) + ldig(bytes@, k as int, e as int),
        decreases e - k,
    {
        k += 1;
    }
    k - i
}

/// Whether a renderer could read the line `bytes[a..b]` as opening a fence
/// ([`lf`]).
#[expect(clippy::many_single_char_names, reason = "the positions of a line: start, end, bytes")]
pub(crate) fn looks_like_fence(bytes: &[u8], a: usize, b: usize) -> (r: bool)
    requires
        a <= b <= bytes.len(),
    ensures
        r == lf(bytes@, a as int, b as int),
{
    let mut j = a;
    while j < b
        invariant
            a <= j <= b <= bytes.len(),
            lf(bytes@, a as int, b as int) == lf(bytes@, j as int, b as int),
        decreases b - j,
    {
        let c = bytes[j];
        if c == 32 || c == 9 || c == 62 || c == 45 || c == 42 || c == 43 {
            j += 1;
            continue ;
        }
        let d = digit_len(bytes, j, b);
        if d > 0 && j + d < b && (bytes[j + d] == 46 || bytes[j + d] == 41) {
            j = j + d + 1;
            continue ;
        }
        return b - j >= 3 && bytes[j] == bytes[j + 1] && bytes[j + 1] == bytes[j + 2] && (c == 96
            || c == 126);
    }
    false
}

/// A backslash stands just before a backtick in `bytes[i..e]`.
fn find_bstick(bytes: &[u8], i: usize, e: usize) -> (r: bool)
    requires
        i <= e <= bytes.len(),
    ensures
        r == has_bstick(bytes@, i as int, e as int),
{
    let mut k = i;
    while e - k > 1
        invariant
            i <= k <= e <= bytes.len(),
            !has_bstick(bytes@, i as int, k as int + 1),
        decreases e - k,
    {
        if bytes[k] == 92 && bytes[k + 1] == 96 {
            return true;
        }
        proof {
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
fn backtick_runs(bytes: &[u8]) -> (r: Vec<usize>)
    ensures
        ints(r@) == bruns(bytes@, 0, bytes@.len() as int),
{
    let len = bytes.len();
    let mut runs: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len == bytes@.len(),
            ints(runs@) + bruns(bytes@, i as int, len as int)
                == bruns(bytes@, 0, len as int),
        decreases len - i,
    {
        let ghost old_runs = ints(runs@);
        if bytes[i] == b'`' {
            let r = run_len(bytes, b'`', i, len);
            proof {
                lemma_lrun(bytes@, 96u8, i as int, len as int);
            }
            runs.push(r);
            proof {
                assert(ints(runs@) =~= old_runs.push(r as int));
                assert(old_runs.push(r as int) + bruns(bytes@, (i + r) as int, len as int) =~= old_runs + (seq![r as int] + bruns(bytes@, (i + r) as int, len as int)));
            }
            i += r;
        } else {
            i += 1;
        }
    }
    proof {
        assert(bruns(bytes@, len as int, len as int) == Seq::<int>::empty());
        assert(ints(runs@) + Seq::<int>::empty() =~= ints(runs@));
    }
    runs
}

/// A length stands among the open runs.
fn contains_run(open: &[usize], r: usize) -> (b: bool)
    ensures
        b == open_has(ints(open@), r as int),
{
    let mut k = 0;
    while k < open.len()
        invariant
            k <= open.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] open@[j]) != r,
        decreases open.len() - k,
    {
        if open[k] == r {
            proof {
                assert(ints(open@)[k as int] == r as int);
            }
            return true;
        }
        k += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < ints(open@).len() implies #[trigger] ints(open@)[j] != r as int by {
            assert(open@[j] != r);
        }
    }
    false
}

/// Some run of the line is open.
fn any_run_open(runs: &[usize], open: &[usize]) -> (b: bool)
    ensures
        b == any_open(ints(runs@), ints(open@)),
{
    let mut k = 0;
    while k < runs.len()
        invariant
            k <= runs.len(),
            forall|j: int| 0 <= j < k ==> !open_has(
                ints(open@),
                #[trigger] ints(runs@)[j],
            ),
        decreases runs.len() - k,
    {
        if contains_run(open, runs[k]) {
            proof {
                assert(ints(runs@)[k as int] == runs@[k as int] as int);
            }
            return true;
        }
        proof {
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
fn push_all(out: &mut Vec<u8>, src: &[u8])
    ensures
        final(out)@ == old(out)@ + src@,
{
    let ghost start = out@;
    let mut m = 0;
    while m < src.len()
        invariant
            m <= src.len(),
            out@ == start + src@.subrange(0, m as int),
        decreases src.len() - m,
{
        out.push(src[m]);
        proof {
            assert(src@.subrange(0, (m + 1) as int) =~= src@.subrange(0, m as int).push(src[m as int]));
        }
        m += 1;
    }
    assert(src@.subrange(0, src.len() as int) =~= src@);
}

/// Appends each of `more` to `open`.
fn push_runs(open: &mut Vec<usize>, more: &[usize])
    ensures
        ints(final(open)@) == ints(old(open)@) + ints(more@),
{
    let ghost start = ints(open@);
    let mut m = 0;
    while m < more.len()
        invariant
            m <= more.len(),
            ints(open@) == start + ints(more@).subrange(0, m as int),
        decreases more.len() - m,
    {
        let ghost before = ints(open@);
        open.push(more[m]);
        proof {
            let mm = ints(more@);
            assert(ints(open@) =~= before.push(more@[m as int] as int));
            assert(mm[m as int] == more@[m as int] as int);
            assert(mm.subrange(0, (m + 1) as int) =~= mm.subrange(0, m as int).push(mm[m as int]));
            assert(ints(open@) =~= start + mm.subrange(0, (m + 1) as int));
        }
        m += 1;
    }
    assert(ints(more@).subrange(0, more.len() as int) =~= ints(more@));
}

/// Appends each run of `runs` and one shorter to `open`.
fn push_doubled(open: &mut Vec<usize>, runs: &[usize])
    ensures
        ints(final(open)@) == ints(old(open)@) + dbl(ints(runs@)),
{
    let ghost start = ints(open@);
    let mut m = 0;
    while m < runs.len()
        invariant
            m <= runs.len(),
            ints(open@) == start + dbl(ints(runs@).subrange(0, m as int)),
        decreases runs.len() - m,
    {
        let r = runs[m];
        let ghost before = ints(open@);
        open.push(r);
        let r1 = if r > 0 { r - 1 } else { 0 };
        open.push(r1);
        proof {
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
    assert(ints(runs@).subrange(0, runs.len() as int) =~= ints(runs@));
}

/// `escape_html`'s work on a document's bytes (no lone carriage return): what
/// it writes. Proved: the bytes are `eh` of the document, and every line
/// outside a fence reads with no tag-opening `<` (`blk_free`).
#[expect(
    clippy::semicolon_if_nothing_returned,
    reason = "one proof-carrying function: the loop invariants and the ghost `proof` blocks are its length"
)]
pub(crate) fn escape_blocks(bytes: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == eh(bytes@, 0, None, false, Seq::empty()),
        blk_free(bytes@, 0, None, false, Seq::empty()),
{
    let len = bytes.len();
    proof {
        lemma_blk_free(bytes@, 0, None, false, Seq::empty());
    }
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let mut open: Vec<usize> = Vec::new();
    proof {
        assert(ints(open@) =~= Seq::<int>::empty());
    }
    let mut in_fence = false;
    let mut fence_c: u8 = 0;
    let mut fence_n: usize = 0;
    let mut doubt = false;
    let mut a: usize = 0;
    while a < len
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
    {
        let ghost fence = if in_fence {
            Some((fence_c, fence_n as int))
        } else {
            None::<(u8, int)>
        };
        let ghost ospec = ints(open@);
        let ghost old_out = out@;
        let b = line_end_pos(bytes, a);
        let ghost bi = b as int;
        proof {
            lemma_line_end(bytes@, a as int);
        }
        if in_fence {
            copy_range(bytes, a, b, &mut out);
            if fence_closes(bytes, a, b, fence_c, fence_n) {
                in_fence = false;
            }
        } else {
            let marker = if doubt { None } else { fence_marker(bytes, a, b) };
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
                    || find_bstick(line, 0, line.len()) || any_run_open(runs.as_slice(), open.as_slice());
                let (bytes_out, unp) = tags_bytes(line, !doubtful_line);
                push_all(&mut out, bytes_out.as_slice());
                if doubtful_line {
                    push_doubled(&mut open, runs.as_slice());
                }
                push_runs(&mut open, unp.as_slice());
                proof {
                    assert(line@ =~= bytes@.subrange(a as int, bi));
                }
            }
        }
        proof {
            assert(out@ =~= old_out + bytes@.subrange(a as int, bi)
                || out@ =~= old_out + esc_out(bytes@.subrange(a as int, bi), ospec));
        }
        a = b;
    }
    out
}

} // verus!
