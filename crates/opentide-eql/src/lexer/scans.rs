//! The scans of the EQL lexer that read past their match, and the bound on what they read
//! (#2711, `.agents/skills/verus/SKILL.md`): numbers, `?` strings, names in backticks, `[0]`
//! indexes and comments. The strings' scans (`quote_end`, `double_end`) are proved in the
//! parent module and bound the same way.
//!
//! Every scan adds the bytes it reads to the ghost count in the lexer's [`Memo`] (`reads`;
//! the strings' memos count their own), and every scan is `paid` for ([`opentide_spec::paid`]):
//! it reads at most [`WORK_K`] bytes for each byte of the token it cuts, and otherwise only
//! bytes beyond a *front* it moves forward, which no scan reads again. A front is the
//! furthest byte a kind of scan has read to; the proof that a later scan starts at or beyond
//! it is the memo's invariant (`q_ok`, `tick_ok`, `bracket_ok`, the fuel's `spent`). So the
//! reads of a run over `n` bytes are at most `(WORK_K + WORK_F) * n + WORK_D`
//! ([`lex_reads_linear`]): the fronts add up to at most `WORK_F` times the source and the
//! fuel of the nested comments' simulation, `WORK_D` for any source.
//!
//! logos calls each callback with the token's start at or after the last token's end, so each
//! kernel `requires` that (`last`), and `ensures` where the token ends. That the callbacks
//! pass the lexer's own source and `extras` and extend the token by what the kernel returns is
//! the edge (docs/internal/proofs.md).

#[cfg(verus_keep_ghost)]
use super::{_VERUS_VERIFIED_comment_scan, _VERUS_VERIFIED_find_block_end};
#[cfg(verus_keep_ghost)]
use super::{
    DOUBLE, SINGLE, closes_at, double_ref, ends, first_end, line_break, opt, quoted_ref, triple_ok,
};
use super::{Memo, comment_scan, find_block_end};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    CommentReading, Work, chain_paid_slack, comment_end, comment_run, comment_step,
    lemma_chain_bound_slack, paid, push_reading,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

// The bytes the scans read on this thread (a work count, not a wall clock): the tests hold it
// to the proved bound.
#[cfg(test)]
thread_local! {
    pub(crate) static READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts `n` bytes read, for the tests. Trusted, and read by no proof.
#[verus_verify(external_body)]
pub(super) fn count_reads(n: usize) {
    #[cfg(test)]
    READS.with(|reads| reads.set(reads.get().saturating_add(n)));
    #[cfg(not(test))]
    let _ = n;
}

/// The fuel [`super::es_comment_end`] has for a whole source of `len` bytes.
#[verus_spec(r => ensures r == fuel_spec(len as int))]
pub(crate) fn comment_fuel(len: usize) -> usize {
    if len <= (usize::MAX - 4096) / 6 {
        6 * len + 4096
    } else {
        usize::MAX
    }
}

/// A token a `/` starts: the division, a line comment, a block comment.
#[verus_verify]
pub(super) const SLASH_PLAIN: u8 = 0;

/// See [`SLASH_PLAIN`].
#[verus_verify]
pub(super) const SLASH_LINE: u8 = 1;

/// See [`SLASH_PLAIN`].
#[verus_verify]
pub(super) const SLASH_BLOCK: u8 = 2;

// ---- Runs of bytes -------------------------------------------------------------------------
/// The end of the digits from `i`, counting the bytes read: the run and the byte after it.
#[verus_spec(r =>
    with
        Tracked(rd): Tracked<&mut Ghost<int>>
    requires
        i <= b@.len(),
    ensures
        i <= r <= b@.len(),
        r == run_end(b@, i as int, digit()),
        forall|k: int| i <= k < r ==> is_digit(#[trigger] b@[k]),
        r == b@.len() || !is_digit(b@[r as int]),
        final(rd)@ == old(rd)@ + (r - i) + if r < b@.len() {
            1int
        } else {
            0int
        },
)]
fn digits_end(b: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= b@.len(),
            forall|k: int| i <= k < j ==> is_digit(#[trigger] b@[k]),
        decreases b@.len() - j,
    ))]
    while j < b.len() && b[j] >= b'0' && b[j] <= b'9' {
        j += 1;
    }
    proof! {
        lemma_run_end(b@, i as int, j as int, digit());
    }
    count_reads(j - i);
    if j < b.len() {
        count_reads(1);
    }
    proof! {
        *rd =
        Ghost(
            rd@ + (j - i) + if j < b@.len() {
                1int
            } else {
                0int
            },
        );
    }
    j
}

/// The end of the exponent `[eE][+-]?[0-9]+` at `i`, or `i` when there is none, counting the
/// bytes read: at most three more than the exponent is long.
#[verus_spec(r =>
    with
        Tracked(rd): Tracked<&mut Ghost<int>>
    requires
        i <= b@.len(),
    ensures
        i <= r <= b@.len(),
        r == exponent_ref(b@, i as int),
        old(rd)@ <= final(rd)@ <= old(rd)@ + (r - i) + 3,
)]
fn exponent_end(b: &[u8], i: usize) -> usize {
    let len = b.len();
    if i >= len {
        return i;
    }
    count_reads(1);
    proof! { *rd = Ghost(rd@ + 1); }
    if b[i] != b'e' && b[i] != b'E' {
        return i;
    }
    let mut sign = i + 1;
    if sign < len {
        count_reads(1);
        proof! { *rd = Ghost(rd@ + 1); }
        if b[sign] == b'+' || b[sign] == b'-' {
            sign += 1;
        }
    }
    proof_with! { Tracked(rd) }
    let end = digits_end(b, sign);
    if end > sign { end } else { i }
}

// ---- Numbers -------------------------------------------------------------------------------
/// The end of the number that starts at the digit at `start`: `[0-9]+`,
/// `[0-9]+\.[0-9]*(exp)?` and `[0-9]+exp`. Paid: it reads at most three bytes more than the
/// number is long.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(end =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
        is_digit(s.spec_bytes()[start as int]),
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        start < end <= s.spec_bytes().len(),
        end == number_ref(s.spec_bytes(), start as int),
        final(memo).last@ == end,
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            end as int,
        ),
)]
pub(super) fn number_end(s: &str, start: usize, memo: &mut Memo) -> usize {
    let b = s.as_bytes();
    let _len = b.len();
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let tracked mut rd = Ghost(memo.scan_reads@); }
    proof_with! { Tracked(&mut rd) }
    let mut end = digits_end(b, start + 1);
    if end < b.len() && b[end] == b'.' {
        proof_with! { Tracked(&mut rd) }
        let after = digits_end(b, end + 1);
        proof_with! { Tracked(&mut rd) }
        let call_1 = exponent_end(b, after);
        end = call_1;
    } else {
        proof_with! { Tracked(&mut rd) }
        let call_2 = exponent_end(b, end);
        end = call_2;
    }
    proof! { memo.scan_reads = rd; }
    proof! { memo.last = Ghost(end as int); }
    proof! {
        lemma_mono(before, b@, end as int);
    }
    end
}

/// The end of the token a `.` at `start` starts: `start + 1` for the delimiter, or the number
/// `\.[0-9]+(exp)?`. Paid.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(end =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        start < end <= s.spec_bytes().len(),
        end == dot_ref(s.spec_bytes(), start as int),
        final(memo).last@ == end,
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            end as int,
        ),
)]
pub(super) fn dot_end(s: &str, start: usize, memo: &mut Memo) -> usize {
    let b = s.as_bytes();
    let _len = b.len();
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let tracked mut rd = Ghost(memo.scan_reads@); }
    proof_with! { Tracked(&mut rd) }
    let digits = digits_end(b, start + 1);
    let end = if digits == start + 1 {
        digits
    } else {
        proof_with! { Tracked(&mut rd) }
        exponent_end(b, digits)
    };
    proof! { memo.scan_reads = rd; }
    proof! { memo.last = Ghost(end as int); }
    proof! {
        lemma_mono(before, b@, end as int);
    }
    end
}

// ---- Strings -------------------------------------------------------------------------------
/// The scan of a `"` token at `start`: [`super::double_end`] on the lexer's memos, paid.
#[verus_spec(r =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x22u8,
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        opt(r) == double_ref(s.spec_bytes(), start as int),
        r matches Some(e) ==> start < e <= s.spec_bytes().len(),
        final(memo).last@ == (match r {
            Some(e) => e as int,
            None => start as int + 1,
        }),
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
)]
pub(super) fn double_scan(s: &str, start: usize, memo: &mut Memo) -> Option<usize> {
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let ghost bs = s.spec_bytes(); }
    let r = super::double_end(s, start, &mut memo.double, &mut memo.triple);
    proof! {
        memo.last = Ghost(
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        );
    }
    proof! {
        lemma_mono(before, bs, memo.last@);
    }
    r
}

/// The scan of a `'` token at `start`: [`super::quote_end`] on the lexer's memo, paid.
#[verus_spec(r =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x27u8,
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        opt(r) == match quoted_ref(s.spec_bytes(), 0x27u8, start as int + 1) {
            Ok(e) => Some(e),
            Err(_) => None,
        },
        r matches Some(e) ==> start < e <= s.spec_bytes().len(),
        final(memo).last@ == (match r {
            Some(e) => e as int,
            None => start as int + 1,
        }),
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
)]
pub(super) fn single_scan(s: &str, start: usize, memo: &mut Memo) -> Option<usize> {
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let ghost bs = s.spec_bytes(); }
    let r = super::quote_end(s, start, b'\'', &mut memo.single);
    proof! {
        memo.last = Ghost(
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        );
    }
    proof! {
        lemma_mono(before, bs, memo.last@);
    }
    r
}

// ---- Runs of bytes, again ------------------------------------------------------------------
/// The end of the white space from `i`, counting the bytes read.
#[verus_spec(r =>
    with
        Tracked(rd): Tracked<&mut Ghost<int>>
    requires
        i <= b@.len(),
    ensures
        i <= r <= b@.len(),
        r == run_end(b@, i as int, white()),
        forall|k: int| i <= k < r ==> is_ws(#[trigger] b@[k]),
        r == b@.len() || !is_ws(b@[r as int]),
        final(rd)@ == old(rd)@ + (r - i) + if r < b@.len() {
            1int
        } else {
            0int
        },
)]
fn ws_end(b: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= b@.len(),
            forall|k: int| i <= k < j ==> is_ws(#[trigger] b@[k]),
        decreases b@.len() - j,
    ))]
    while j < b.len() && (b[j] == 0x20 || b[j] == 0x09 || b[j] == 0x0A || b[j] == 0x0D) {
        j += 1;
    }
    proof! {
        lemma_run_end(b@, i as int, j as int, white());
    }
    count_reads(j - i);
    if j < b.len() {
        count_reads(1);
    }
    proof! {
        *rd =
        Ghost(
            rd@ + (j - i) + if j < b@.len() {
                1int
            } else {
                0int
            },
        );
    }
    j
}

/// The end of the run of backticks from `i`, counting the bytes read.
#[verus_spec(r =>
    with
        Tracked(rd): Tracked<&mut Ghost<int>>
    requires
        i <= b@.len(),
    ensures
        i <= r <= b@.len(),
        r == run_end(b@, i as int, tick()),
        forall|k: int| i <= k < r ==> (#[trigger] b@[k]) == 0x60u8,
        r == b@.len() || b@[r as int] != 0x60u8,
        final(rd)@ == old(rd)@ + (r - i) + if r < b@.len() {
            1int
        } else {
            0int
        },
)]
fn ticks_end(b: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= b@.len(),
            forall|k: int| i <= k < j ==> (#[trigger] b@[k]) == 0x60u8,
        decreases b@.len() - j,
    ))]
    while j < b.len() && b[j] == b'`' {
        j += 1;
    }
    proof! {
        lemma_run_end(b@, i as int, j as int, tick());
    }
    count_reads(j - i);
    if j < b.len() {
        count_reads(1);
    }
    proof! {
        *rd =
        Ghost(
            rd@ + (j - i) + if j < b@.len() {
                1int
            } else {
                0int
            },
        );
    }
    j
}

/// The offset of the next `\r` or `\n` at or after `i`, or the length of `b`, counting the
/// bytes read.
#[verus_spec(r =>
    with
        Tracked(rd): Tracked<&mut Ghost<int>>
    requires
        i <= b@.len(),
    ensures
        i <= r <= b@.len(),
        r == run_end(b@, i as int, in_line()),
        forall|k: int| i <= k < r ==> !line_break(#[trigger] b@[k]),
        r == b@.len() || line_break(b@[r as int]),
        final(rd)@ == old(rd)@ + (r - i) + if r < b@.len() {
            1int
        } else {
            0int
        },
)]
fn line_end(b: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= b@.len(),
            forall|k: int| i <= k < j ==> !line_break(#[trigger] b@[k]),
        decreases b@.len() - j,
    ))]
    while j < b.len() && b[j] != 13 && b[j] != 10 {
        j += 1;
    }
    proof! {
        lemma_run_end(b@, i as int, j as int, in_line());
    }
    count_reads(j - i);
    if j < b.len() {
        count_reads(1);
    }
    proof! {
        *rd =
        Ghost(
            rd@ + (j - i) + if j < b@.len() {
                1int
            } else {
                0int
            },
        );
    }
    j
}

/// Whether `b[from..to]` holds a `/*`, counting the bytes read.
#[verus_spec(r =>
    with
        Tracked(rd): Tracked<&mut Ghost<int>>
    requires
        from <= to <= b@.len(),
    ensures
        r <==> exists|j: int| from <= j < to - 1 && #[trigger] opens_at(b@, j),
        old(rd)@ <= final(rd)@ <= old(rd)@ + (to - from),
)]
fn find_open(b: &[u8], from: usize, to: usize) -> bool {
    let _len = b.len();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to,
            to <= b@.len(),
            rd@ == old(rd)@,
            forall|j: int| from <= j < i ==> !#[trigger] opens_at(b@, j),
        decreases to - i,
    ))]
    while to - i >= 2 {
        if b[i] == b'/' && b[i + 1] == b'*' {
            proof! {
                assert(opens_at(b@, i as int));
            }
            count_reads(i + 2 - from);
            proof! { *rd = Ghost(rd@ + (i + 2 - from)); }
            return true;
        }
        i += 1;
    }
    count_reads(to - from);
    proof! { *rd = Ghost(rd@ + (to - from)); }
    false
}

// ---- `?` strings ---------------------------------------------------------------------------
/// The end of the raw string a `?` at `start` opens, or none for the optional-field marker
/// (the token is then the `?`, so `start + 1`). The scan reads to the first quote not after a
/// backslash, else to the end of the line, and a scan that reads past its token ends at the
/// last quote of its kind on the line, so no `?` after it starts before where it stopped
/// (`q_ok`): the bytes past the token are read once by the scans of one quote.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(r =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x3Fu8,
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        opt(r) == question_ref(s.spec_bytes(), start as int),
        r matches Some(e) ==> start < e <= s.spec_bytes().len(),
        final(memo).last@ == (match r {
            Some(e) => e as int,
            None => start as int + 1,
        }),
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
)]
pub(super) fn question_end(s: &str, start: usize, memo: &mut Memo) -> Option<usize> {
    let b = s.as_bytes();
    let len = b.len();
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let ghost bs = b@; }
    if start + 1 >= len {
        proof! { memo.last = Ghost(start as int + 1); }
        proof! {
            lemma_mono(before, bs, start as int + 1);
        }
        return None;
    }
    let quote = b[start + 1];
    if quote != b'"' && quote != b'\'' {
        count_reads(1);
        proof_decl! { let ghost grown = memo.scan_reads@ + 1; }
        proof! { memo.scan_reads = Ghost(grown); }
        proof! { memo.last = Ghost(start as int + 1); }
        proof! {
            lemma_mono(before, bs, start as int + 1);
        }
        return None;
    }
    // The front of this quote's scans is not past the quote just after the `?`.

    proof! {
        if quote == 0x22u8 {
            if before.qd@ > start + 1 {
                assert(b@[start as int + 1] != 0x22u8);
            }
        } else {
            if before.qs@ > start + 1 {
                assert(b@[start as int + 1] != 0x27u8);
            }
        }
    }
    let mut i = start + 2;
    let mut last: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            start + 2 <= i <= len,
            b@[start as int + 1] == quote,
            quote == 0x22u8 || quote == 0x27u8,
            match last {
                None => forall|k: int| start + 2 <= k < i ==> (#[trigger] b@[k]) != quote,
                Some(e) => start + 3 <= e <= i && b@[e - 1] == quote && forall|k: int|
                    e <= k < i ==> (#[trigger] b@[k]) != quote,
            },
            raw_ref(b@, quote, start as int + 2, None) == raw_ref(b@, quote, i as int, opt(last)),
        decreases len - i,
    ))]
    while i < len && b[i] != 13 && b[i] != 10 && !(b[i] == quote && b[i - 1] != b'\\') {
        if b[i] == quote {
            last = Some(i + 1);
        }
        i += 1;
    }
    proof_decl! {
        let ghost ex: int = if i < len {
            i as int + 1
        } else {
            len as int
        };
    }
    let r = if i < len && b[i] == quote {
        Some(i + 1)
    } else {
        last
    };
    proof_decl! {
        let ghost end: int = match r {
            Some(e) => e as int,
            None => start as int + 1,
        };
    }
    proof! {
        // The bytes between the token's end and where the scan stopped hold no quote.
        assert forall|k: int| end + 1 <= k < ex implies (#[trigger] b@[k]) != quote by {
            if i < len && b@[i as int] == quote {
                assert(end == i + 1);
            }
        }
        lemma_mono(before, bs, end);
    }
    count_reads((if i < len { i + 1 } else { len }) - (start + 2));
    proof_decl! { let ghost reads = ex - (start as int + 2); }
    proof_decl! { let ghost grown = memo.scan_reads@ + reads; }
    proof! { memo.scan_reads = Ghost(grown); }
    proof! {
        if quote == b'"' {
            memo.qd = Ghost(ex);
        } else {
            memo.qs = Ghost(ex);
        }
    }
    proof! { memo.last = Ghost(end); }
    r
}

// ---- Names ---------------------------------------------------------------------------------
/// The end of the name in backticks that starts at the backtick at `start`: a doubled backtick
/// is one inside; of a run of backticks an odd run ends the name at its end, and an even one is
/// all content, unless nothing closes later, when the name ends one backtick before the run's
/// end. None when no run follows at all (the token is the backtick: `start + 1`). A scan that
/// reaches the end of the source without a close records, once, that no backtick follows the
/// last run (`tail`), so no later scan reads those bytes: the one scan paid for them reads at
/// most two bytes for each byte past `start`, which is the front it moves.
#[expect(
    clippy::many_single_char_names,
    clippy::too_many_lines,
    reason = "the loop invariants are the proof (#2711)"
)]
#[verus_spec(r =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x60u8,
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        opt(r) == name_ref(s.spec_bytes(), start as int + 1, 0, None),
        r matches Some(e) ==> start < e <= s.spec_bytes().len(),
        final(memo).last@ == (match r {
            Some(e) => e as int,
            None => start as int + 1,
        }),
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
)]
pub(super) fn quoted_name_end(s: &str, start: usize, memo: &mut Memo) -> Option<usize> {
    let b = s.as_bytes();
    let len = b.len();
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let ghost bs = b@; }
    let limit = match memo.tail {
        Some(t) => t,
        None => len,
    };
    proof! {
        // A tail is no further than the byte after the backtick that starts this scan.
        if before.tail is Some {
            let t = before.tail->Some_0;
            assert(t <= start + 1);
            if t <= start {
                assert(b@[start as int] != 0x60u8);
            }
        }
    }
    proof_decl! { let tracked mut rd = Ghost(memo.scan_reads@); }
    proof_decl! { let ghost rd0 = rd@; }
    let mut i = start + 1;
    let mut run: Option<usize> = None;
    let mut found: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            bs == b@,
            limit <= len,
            start + 1 <= i <= limit,
            before.last@ <= start,
            tick_ok(before.tail, bs, before.last@),
            (before.tail is Some) ==> limit == before.tail->Some_0,
            (before.tail is None) ==> limit == len,
            rd0 <= rd@,
            name_ref(bs, start as int + 1, 0, None) == match found {
                None => name_ref(bs, i as int, 0, opt(run)),
                Some(e) => Some(e as int),
            },
            match found {
                None => rd@ <= rd0 + 2 * (i - (start + 1)) && match run {
                    None => forall|k: int| start + 1 <= k < i ==> (#[trigger] b@[k]) != 0x60u8,
                    Some(re) => start + 2 <= re <= i && b@[re as int - 1] == 0x60u8 && forall|
                        k: int,
                    |
                        re <= k < i ==> (#[trigger] b@[k]) != 0x60u8,
                },
                Some(e) => rd@ <= rd0 + 2 * (e - (start + 1)) && start + 1 < e && e <= limit,
            },
        decreases
                limit - i,
                if found is None {
                    1int
                } else {
                    0int
                },
    ))]
    while i < limit && found.is_none() {
        if b[i] == b'`' {
            proof_decl! { let ghost here = rd@; }
            proof_with! { Tracked(&mut rd) }
            let re = ticks_end(b, i);
            proof! {
                // No backtick at or after the tail: a run does not pass it.
                if (before.tail is Some) && re > limit {
                    assert(b@[limit as int] == 0x60u8);
                }
            }
            proof! {
                lemma_name_run(bs, i as int, re as int, opt(run));
            }
            if (re - i) % 2 == 1 {
                found = Some(re);
            } else {
                run = Some(re);
                i = re;
            }
        } else {
            count_reads(1);
            proof! { rd = Ghost(rd@ + 1); }
            i += 1;
            proof! {
                if let Some(re) = run {
                    assert(forall|k: int| re <= k < i ==> (#[trigger] b@[k]) != 0x60u8);
                }
            };
        }
    }
    if let Some(e) = found {
        proof! { memo.scan_reads = rd; }
        proof! { memo.last = Ghost(e as int); }
        proof! {
            lemma_mono(before, bs, e as int);
        }
        return Some(e);
    }
    // No odd run: `i` reached the limit, which is the source's end unless a scan found that
    // no backtick follows.

    #[expect(clippy::manual_map, reason = "Verus reads a match, not a closure")]
    let r: Option<usize> = match run {
        Some(re) => Some(re - 1),
        None => None,
    };
    proof_decl! {
        let ghost end: int = match r {
            Some(e) => e as int,
            None => start as int + 1,
        };
    }
    proof! {
        if before.tail is Some {
            assert(i == limit);
            assert(run is None);
            lemma_name_none(bs, i as int);
        }
        lemma_mono(before, bs, end);
    }
    proof! { memo.scan_reads = rd; }
    proof! { memo.last = Ghost(end); }
    if memo.tail.is_none() {
        let t = match run {
            Some(re) => re,
            None => start + 1,
        };
        memo.tail = Some(t);
    }
    r
}

// ---- Indexes -------------------------------------------------------------------------------
/// The end of the index `[` (`WS*[0-9]+`)+ `WS*]` that the `[` at `start` opens, or none (the
/// token is the `[`: `start + 1`). The scan reads the white space and digits that follow and
/// the byte after them, and a scan that reads past its token holds no `[` in what it read, so no
/// `[` after it starts before where it stopped (`bracket_ok`): the bytes past the token are
/// read once.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(r =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x5Bu8,
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        opt(r) == index_ref(s.spec_bytes(), start as int + 1, false),
        r matches Some(e) ==> start < e <= s.spec_bytes().len(),
        final(memo).last@ == (match r {
            Some(e) => e as int,
            None => start as int + 1,
        }),
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
)]
pub(super) fn bracket_end(s: &str, start: usize, memo: &mut Memo) -> Option<usize> {
    let b = s.as_bytes();
    let len = b.len();
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let ghost bs = b@; }
    proof! {
        // The front of the index scans is not past this `[`.
        if before.bracket@ > start {
            assert(b@[start as int] != 0x5Bu8);
        }
    }
    proof_decl! { let tracked mut rd = Ghost(memo.scan_reads@); }
    proof_decl! { let ghost rd0 = rd@; }
    let mut i = start + 1;
    let mut any = false;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            start + 1 <= i <= len,
            forall|k: int| start + 1 <= k < i ==> is_ws(#[trigger] b@[k]) || is_digit(b@[k]),
            index_ref(b@, start as int + 1, false) == index_ref(b@, i as int, any),
            done ==> i == len || !(is_ws(b@[i as int]) || is_digit(b@[i as int])),
            rd0 <= rd@,
            rd@ <= rd0 + 3 * (i - (start + 1)) + if done {
                2int
            } else {
                0int
            },
        decreases
                len - i,
                if done {
                    0int
                } else {
                    1int
                },
    ))]
    while !done {
        proof_with! { Tracked(&mut rd) }
        let after_space = ws_end(b, i);
        proof_with! { Tracked(&mut rd) }
        let e = digits_end(b, after_space);
        proof! {
            lemma_index_run(b@, i as int, after_space as int, any);
            lemma_index_run(b@, after_space as int, e as int, any);
        }
        if e == after_space {
            i = after_space;
            done = true;
        } else {
            any = true;
            i = e;
        }
    }
    if any && i < len && b[i] == b']' {
        let e = i + 1;
        proof! { memo.scan_reads = rd; }
        proof! { memo.last = Ghost(e as int); }
        proof! {
            lemma_mono(before, bs, e as int);
        }
        Some(e)
    } else {
        proof! { memo.scan_reads = rd; }
        proof! { memo.bracket = Ghost(i as int); }
        proof! { memo.last = Ghost(start as int + 1); }
        proof! {
            lemma_mono(before, bs, start as int + 1);
        }
        None
    }
}

// ---- Comments ------------------------------------------------------------------------------
/// What the `/` at `start` starts: the token's end and its kind. `//` to the end of the line;
/// `/*` to where Elasticsearch ends the comment (`slash`'s account in the parent module); a
/// division otherwise. A `/*` with no `*/` after it reads the rest of the source once, and
/// every later `/*` is not scanned (`no_block_end`); a comment's reads are the first `*/`'s
/// search, the search for an inner `/*`, and the simulation's, which spends the source's fuel
/// (`spent`).
#[verus_spec(r =>
    requires
        memo_wf(*old(memo), s.spec_bytes()),
        old(memo).last@ <= start,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x2Fu8,
    ensures
        memo_wf(*final(memo), s.spec_bytes()),
        start < r.0 <= s.spec_bytes().len(),
        r.1 == SLASH_PLAIN || r.1 == SLASH_LINE || r.1 == SLASH_BLOCK,
        r.1 == SLASH_PLAIN ==> r.0 == start + 1,
        slash_ok(s.spec_bytes(), start as int, r.0 as int, r.1),
        final(memo).last@ == r.0,
        paid(
            work_k(),
            work(*old(memo), s.spec_bytes().len() as int),
            work(*final(memo), s.spec_bytes().len() as int),
            start as int,
            r.0 as int,
        ),
)]
pub(super) fn slash_end(s: &str, start: usize, memo: &mut Memo) -> (usize, u8) {
    let b = s.as_bytes();
    let len = b.len();
    proof_decl! { let ghost before = *memo; }
    proof_decl! { let ghost bs = b@; }
    proof_decl! { let tracked mut rd = Ghost(memo.scan_reads@); }
    if start + 1 >= len {
        proof! { memo.last = Ghost(start as int + 1); }
        proof! {
            lemma_mono(before, bs, start as int + 1);
        }
        return (start + 1, SLASH_PLAIN);
    }
    count_reads(1);
    proof! { rd = Ghost(rd@ + 1); }
    if b[start + 1] == b'/' {
        proof_with! { Tracked(&mut rd) }
        let le = line_end(b, start);
        proof! { memo.scan_reads = rd; }
        proof! { memo.last = Ghost(le as int); }
        proof! {
            lemma_mono(before, bs, le as int);
        }
        return (le, SLASH_LINE);
    }
    if b[start + 1] != b'*' || memo.no_block_end {
        proof! {
            if before.no_block_end {
                lemma_first_none(bs, start + 2);
            }
        }
        proof! { memo.scan_reads = rd; }
        proof! { memo.last = Ghost(start as int + 1); }
        proof! {
            lemma_mono(before, bs, start as int + 1);
        }
        return (start + 1, SLASH_PLAIN);
    }
    proof_decl! { let ghost rd1 = rd@; }
    proof_with! { Tracked(&mut rd) }
    let call_1 = find_block_end(b, start + 2);
    let Some(first) = call_1 else {
        // No `*/` follows: the rest of the source was read, once.
        memo.no_block_end = true;
        proof! { memo.scan_reads = rd; }
        proof! { memo.last = Ghost(start as int + 1); }
        proof! {
            lemma_mono(before, bs, start as int + 1);
        }
        return (start + 1, SLASH_PLAIN);
    };
    proof_decl! { let ghost rd2 = rd@; }
    proof_with! { Tracked(&mut rd) }
    let inner = find_open(b, start + 2, first - 1);
    if !inner {
        proof! {
            lemma_plain_comment(bs, start as int, first as int);
        }
        proof! { memo.scan_reads = rd; }
        proof! { memo.last = Ghost(first as int); }
        proof! {
            lemma_mono(before, bs, first as int);
        }
        return (first, SLASH_BLOCK);
    }
    let mut fuel = match memo.fuel {
        Some(f) => f,
        None => comment_fuel(len),
    };
    proof_decl! { let ghost fuel0 = fuel; }
    proof_decl! { let tracked mut steps: Ghost<nat> = Ghost(0); }
    proof_decl! { let ghost rd3 = rd@; }
    proof_with! { Tracked(&mut steps), Tracked(&mut rd) }
    let (end, _) = comment_scan(b, start, &mut fuel);
    let end = match end {
        Some(e) => e,
        None => first,
    };
    memo.fuel = Some(fuel);
    proof! { memo.spent = Ghost(fuel_spec(len as int) - fuel as int); }
    proof! { memo.scan_reads = rd; }
    proof! { memo.last = Ghost(end as int); }
    proof! {
        lemma_mono(before, bs, end as int);
    }
    (end, SLASH_BLOCK)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The fuel a source of `n` bytes gives the simulation of nested comments, whatever the
/// comments: 6 steps for each byte and 4096 more, saturating.
pub(crate) open spec fn fuel_spec(n: int) -> int {
    if 6 * n + 4096 <= usize::MAX {
        6 * n + 4096
    } else {
        usize::MAX as int
    }
}

// ---- The bound -----------------------------------------------------------------------------
/// The bytes a scan reads for each byte of its token.
pub(super) open spec fn work_k() -> int {
    4
}

/// The fronts add up to at most this many times the source.
pub(super) open spec fn work_f() -> int {
    17
}

/// The fronts add up to this much more, whatever the source: the simulation's fuel.
pub(super) open spec fn work_d() -> int {
    4096
}

/// A digit.
pub(super) open spec fn is_digit(c: u8) -> bool {
    0x30u8 <= c && c <= 0x39u8
}

/// The grammar's white space (`WS` in Elasticsearch's `EqlBase.g4`): space, tab, line feed
/// and carriage return. A form feed is an error (#4808, `crates/testdata/oracles/eql/`).
pub(super) open spec fn is_ws(c: u8) -> bool {
    c == 0x20u8 || c == 0x09u8 || c == 0x0Au8 || c == 0x0Du8
}

/// What `m`'s scans have read of a source of `n` bytes, and the fronts they have moved: the
/// strings' memos, each `?` quote's, the names' tail, the indexes', the comments' (a `/*`
/// with no `*/` after it, once; the fuel spent).
pub(super) open spec fn work(m: Memo, n: int) -> Work {
    Work {
        reads: m.double.work().reads + m.triple.bytes_read@ + m.single.work().reads + m.scan_reads@,
        front: m.double.work().front + m.triple.front@ + m.single.work().front + m.qd@ + m.qs@ + 2
            * (if m.tail is Some {
            n
        } else {
            0
        }) + 3 * m.bracket@ + (if m.no_block_end {
            n
        } else {
            0
        }) + m.spent@,
    }
}

/// The `?` scans of one quote have read to `front`, which holds no `q` from just after the
/// last token's end: a `?` that starts a scan has a `q` after it, so starts at or past it.
pub(super) open spec fn q_ok(front: int, q: u8, b: Seq<u8>, last: int) -> bool {
    &&& 0 <= front <= b.len()
    &&& forall|k: int| last + 1 <= k < front ==> #[trigger] b[k] != q
}

/// No backtick at or after `t`, which the last token (ending at `t - 1`, or after) is not
/// before.
pub(super) open spec fn tick_ok(tail: Option<usize>, b: Seq<u8>, last: int) -> bool {
    match tail {
        None => true,
        Some(t) => 1 <= t <= b.len() && last >= t - 1 && forall|k: int|
            t <= k < b.len() ==> #[trigger] b[k] != 0x60u8,
    }
}

/// The index scans have read to `front`, which holds no `[` from the last token's end.
pub(super) open spec fn bracket_ok(front: int, b: Seq<u8>, last: int) -> bool {
    &&& 0 <= front <= b.len()
    &&& forall|k: int| last <= k < front ==> #[trigger] b[k] != 0x5Bu8
}

/// The fuel spent and what is left of it make the source's fuel, once taken.
pub(super) open spec fn fuel_ok(fuel: Option<usize>, spent: int, n: int) -> bool {
    &&& 0 <= spent
    &&& match fuel {
        None => spent == 0,
        Some(f) => spent + f == fuel_spec(n),
    }
}

/// The memo holds for the source `b`: the strings' memos are true of it, and the fronts of
/// the scans below are where they say, behind the last token's end `last`.
pub(super) open spec fn memo_wf(m: Memo, b: Seq<u8>) -> bool {
    &&& m.double.wf(b, DOUBLE)
    &&& m.single.wf(b, SINGLE)
    &&& triple_ok(m.triple, b, m.double.last())
    &&& m.double.last() <= m.last@
    &&& m.single.last() <= m.last@
    &&& 0 <= m.last@ <= b.len()
    &&& 0 <= m.scan_reads@
    &&& q_ok(m.qd@, 0x22u8, b, m.last@)
    &&& q_ok(m.qs@, 0x27u8, b, m.last@)
    &&& tick_ok(m.tail, b, m.last@)
    &&& bracket_ok(m.bracket@, b, m.last@)
    &&& block_ok(m.no_block_end, b, m.last@)
    &&& fuel_ok(m.fuel, m.spent@, b.len() as int)
}

/// The fronts a memo holds are within the bound's share of the source.
pub(super) proof fn lemma_work_front(m: Memo, b: Seq<u8>)
    requires
        memo_wf(m, b),
    ensures
        0 <= work(m, b.len() as int).reads,
        0 <= work(m, b.len() as int).front <= work_f() * b.len() + work_d(),
{
    m.double.lemma_wf(b, DOUBLE);
    m.single.lemma_wf(b, SINGLE);
    assert(m.spent@ <= fuel_spec(b.len() as int));
    assert(fuel_spec(b.len() as int) <= 6 * b.len() + 4096);
}

/// The last token's end moving on keeps the fronts of the scans below true.
pub(super) proof fn lemma_mono(m: Memo, b: Seq<u8>, last: int)
    requires
        memo_wf(m, b),
        m.last@ <= last <= b.len(),
    ensures
        q_ok(m.qd@, 0x22u8, b, last),
        q_ok(m.qs@, 0x27u8, b, last),
        tick_ok(m.tail, b, last),
        bracket_ok(m.bracket@, b, last),
        block_ok(m.no_block_end, b, last),
{
}

// ---- What each scan finds ------------------------------------------------------------------
/// The end of the run of bytes from `i` that `f` holds for.
pub(super) open spec fn run_end(b: Seq<u8>, i: int, f: spec_fn(u8) -> bool) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && f(b[i]) {
        run_end(b, i + 1, f)
    } else {
        i
    }
}

/// [`is_digit`], for [`run_end`].
pub(super) open spec fn digit() -> spec_fn(u8) -> bool {
    |c: u8| is_digit(c)
}

/// [`is_ws`], for [`run_end`].
pub(super) open spec fn white() -> spec_fn(u8) -> bool {
    |c: u8| is_ws(c)
}

/// A backtick, for [`run_end`].
pub(super) open spec fn tick() -> spec_fn(u8) -> bool {
    |c: u8| c == 0x60u8
}

/// A byte that ends no line, for [`run_end`].
pub(super) open spec fn in_line() -> spec_fn(u8) -> bool {
    |c: u8| !line_break(c)
}

/// The run that starts at `i` ends at `r` when `f` holds up to `r` and not at `r`.
pub(super) proof fn lemma_run_end(b: Seq<u8>, i: int, r: int, f: spec_fn(u8) -> bool)
    requires
        0 <= i <= r <= b.len(),
        forall|k: int| i <= k < r ==> f(#[trigger] b[k]),
        r == b.len() || !f(b[r]),
    ensures
        run_end(b, i, f) == r,
    decreases r - i,
{
    if i < r {
        lemma_run_end(b, i + 1, r, f);
    }
}

/// The end of the exponent at `i` (`EXPONENT`: `[Ee] [+-]? DIGIT+`), or `i` when there is none.
pub(super) open spec fn exponent_ref(b: Seq<u8>, i: int) -> int {
    if 0 <= i < b.len() && (b[i] == 0x65u8 || b[i] == 0x45u8) {
        let sign = if i + 1 < b.len() && (b[i + 1] == 0x2Bu8 || b[i + 1] == 0x2Du8) {
            i + 2
        } else {
            i + 1
        };
        let end = run_end(b, sign, digit());
        if end > sign {
            end
        } else {
            i
        }
    } else {
        i
    }
}

/// The end of the number that starts with the digit at `start` (`INTEGER_VALUE` and the forms of
/// `DECIMAL_VALUE` that start with a digit).
pub(super) open spec fn number_ref(b: Seq<u8>, start: int) -> int {
    let whole = run_end(b, start + 1, digit());
    if whole < b.len() && b[whole] == 0x2Eu8 {
        exponent_ref(b, run_end(b, whole + 1, digit()))
    } else {
        exponent_ref(b, whole)
    }
}

/// The end of the token the `.` at `start` starts: a number (`DECIMAL_VALUE`: `DOT DIGIT+
/// EXPONENT?`) if a digit follows, else the `.` alone.
pub(super) open spec fn dot_ref(b: Seq<u8>, start: int) -> int {
    let digits = run_end(b, start + 1, digit());
    if digits > start + 1 {
        exponent_ref(b, digits)
    } else {
        start + 1
    }
}

/// The end of a raw string closed by `q`, read from `i`: after the first `q` with no backslash
/// before it, else after the last `q` before the line ends (`last`: the last one read so far).
pub(super) open spec fn raw_ref(b: Seq<u8>, q: u8, i: int, last: Option<int>) -> Option<int>
    decreases b.len() - i,
{
    if i < 1 || i >= b.len() || line_break(b[i]) {
        last
    } else if b[i] != q {
        raw_ref(b, q, i + 1, last)
    } else if b[i - 1] != 0x5Cu8 {
        Some(i + 1)
    } else {
        raw_ref(b, q, i + 1, Some(i + 1))
    }
}

/// The end of the raw string the `?` at `start` opens, if a quote follows it and it closes.
pub(super) open spec fn question_ref(b: Seq<u8>, start: int) -> Option<int> {
    if start + 1 < b.len() && (b[start + 1] == 0x22u8 || b[start + 1] == 0x27u8) {
        raw_ref(b, b[start + 1], start + 2, None)
    } else {
        None
    }
}

/// The end of a name in backticks, read from `i` with `count` backticks in a row just before it.
/// An odd run closes the name. An even one is content, and `fallback` is the end if nothing closes
/// it later: one backtick before the last run's end.
pub(super) open spec fn name_ref(b: Seq<u8>, i: int, count: int, fallback: Option<int>) -> Option<
    int,
>
    decreases b.len() - i,
{
    if 0 <= i < b.len() && b[i] == 0x60u8 {
        name_ref(b, i + 1, count + 1, fallback)
    } else if count % 2 == 1 {
        Some(i)
    } else {
        let after = if count > 0 {
            Some(i)
        } else {
            fallback
        };
        if 0 <= i < b.len() {
            name_ref(b, i + 1, 0, after)
        } else {
            match after {
                Some(e) => Some(e - 1),
                None => None,
            }
        }
    }
}

/// A run of backticks from `i` to `re`, read one by one.
proof fn lemma_name_count(b: Seq<u8>, i: int, re: int, count: int, fallback: Option<int>)
    requires
        0 <= i <= re <= b.len(),
        forall|k: int| i <= k < re ==> (#[trigger] b[k]) == 0x60u8,
    ensures
        name_ref(b, i, count, fallback) == name_ref(b, re, count + (re - i), fallback),
    decreases re - i,
{
    if i < re {
        lemma_name_count(b, i + 1, re, count + 1, fallback);
    }
}

/// A run of backticks closes the name when it is odd, and is the fallback when it is even.
proof fn lemma_name_run(b: Seq<u8>, i: int, re: int, fallback: Option<int>)
    requires
        0 <= i < re <= b.len(),
        forall|k: int| i <= k < re ==> (#[trigger] b[k]) == 0x60u8,
        re == b.len() || b[re] != 0x60u8,
    ensures
        name_ref(b, i, 0, fallback) == if (re - i) % 2 == 1 {
            Some(re)
        } else {
            name_ref(b, re, 0, Some(re))
        },
{
    lemma_name_count(b, i, re, 0, fallback);
}

/// With no backtick left, no name closes.
proof fn lemma_name_none(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
        forall|k: int| i <= k < b.len() ==> (#[trigger] b[k]) != 0x60u8,
    ensures
        name_ref(b, i, 0, None) is None,
    decreases b.len() - i,
{
    if i < b.len() {
        lemma_name_none(b, i + 1);
    }
}

/// The end of an index, read from `i` after its `[`: white space and digits, at least one digit
/// (`any`: one was read), then `]`.
pub(super) open spec fn index_ref(b: Seq<u8>, i: int, any: bool) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        None
    } else if is_digit(b[i]) {
        index_ref(b, i + 1, true)
    } else if is_ws(b[i]) {
        index_ref(b, i + 1, any)
    } else if b[i] == 0x5Du8 && any {
        Some(i + 1)
    } else {
        None
    }
}

/// A run of white space, or of digits, inside an index.
proof fn lemma_index_run(b: Seq<u8>, i: int, r: int, any: bool)
    requires
        0 <= i <= r <= b.len(),
        (forall|k: int| i <= k < r ==> is_ws(#[trigger] b[k])) || (forall|k: int|
            i <= k < r ==> is_digit(#[trigger] b[k])),
    ensures
        index_ref(b, i, any) == index_ref(b, r, any || (i < r && is_digit(b[i]))),
    decreases r - i,
{
    if i < r {
        lemma_index_run(b, i + 1, r, any || is_digit(b[i]));
    }
}

/// Whether a `/*` stands at `j`.
pub(super) open spec fn opens_at(b: Seq<u8>, j: int) -> bool {
    0 <= j && j + 1 < b.len() && b[j] == 0x2Fu8 && b[j + 1] == 0x2Au8
}

/// No `*/` can end a comment that opens at or after the last token's end, once a scan has read
/// to the end of the source and found none.
pub(super) open spec fn block_ok(none: bool, b: Seq<u8>, last: int) -> bool {
    none ==> forall|j: int| last + 1 <= j ==> !#[trigger] closes_at(b, j)
}

/// With no `*/` left, [`first_end`] finds none.
proof fn lemma_first_none(b: Seq<u8>, i: int)
    requires
        forall|j: int| i <= j ==> !#[trigger] closes_at(b, j),
    ensures
        first_end(b, i) is None,
    decreases b.len() - i,
{
    if 0 <= i && i + 1 < b.len() {
        lemma_first_none(b, i + 1);
    }
}

/// The token the `/` at `start` starts. `//` runs to the end of the line. `/*` is a comment when a
/// `*/` follows: up to where Elasticsearch ends it (`comment_end`), or, when the comments inside
/// it cost more than the source's fuel or need too many paths, to the first `*/`. Anything else is
/// the division.
pub(super) open spec fn slash_ok(b: Seq<u8>, start: int, end: int, kind: u8) -> bool {
    if start + 1 < b.len() && b[start + 1] == 0x2Fu8 {
        kind == SLASH_LINE && end == run_end(b, start, in_line())
    } else if start + 1 < b.len() && b[start + 1] == 0x2Au8 && first_end(b, start + 2) is Some {
        let first = first_end(b, start + 2)->Some_0;
        &&& kind == SLASH_BLOCK
        &&& comment_end(b, start) == Some(end) || (end == first && exists|j: int|
            start + 2 <= j < first - 2 && #[trigger] opens_at(b, j))
    } else {
        kind == SLASH_PLAIN && end == start + 1
    }
}

/// The readings of a comment with no `/*` inside, after the byte before `pos`: plain text, and
/// half of a delimiter when that byte is one.
spec fn plain_readings(b: Seq<u8>, start: int, pos: int) -> Seq<CommentReading> {
    if pos > start + 2 && b[pos - 1] == 0x2Au8 {
        seq![(1int, 1u8), (1int, 0u8)]
    } else if pos > start + 2 && b[pos - 1] == 0x2Fu8 {
        seq![(1int, 2u8), (1int, 0u8)]
    } else {
        seq![(1int, 0u8)]
    }
}

/// One byte of such a comment: the readings after it, or the close.
proof fn lemma_plain_step(b: Seq<u8>, start: int, pos: int)
    requires
        0 <= start,
        start + 2 <= pos < b.len(),
        pos > start + 2 ==> !opens_at(b, pos - 1),
    ensures
        comment_step(plain_readings(b, start, pos), b[pos], 0, Seq::empty()) == if pos > start + 2
            && closes_at(b, pos - 1) {
            (Seq::empty(), true)
        } else {
            (plain_readings(b, start, pos + 1), false)
        },
{
    reveal_with_fuel(comment_step, 4);
    let e = Seq::<CommentReading>::empty();
    let c = b[pos];
    let rs = plain_readings(b, start, pos);
    let half = if c == 0x2Au8 {
        push_reading(e, (1int, 1u8))
    } else if c == 0x2Fu8 {
        push_reading(e, (1int, 2u8))
    } else {
        e
    };
    let next = push_reading(half, (1int, 0u8));
    assert(!e.contains((1int, 0u8)) && !e.contains((1int, 1u8)) && !e.contains((1int, 2u8)));
    assert(!half.contains((1int, 0u8)));
    assert(next =~= plain_readings(b, start, pos + 1));
    let k = rs.len() - 1;
    assert(rs[k] == (1int, 0u8));
    assert(comment_step(rs, c, k, e) == comment_step(rs, c, k + 1, next));
}

/// Those readings, read on from `pos` to the first `*/`, end there.
proof fn lemma_plain_run(b: Seq<u8>, start: int, pos: int, first: int)
    requires
        0 <= start,
        start + 2 <= pos < first <= b.len(),
        closes_at(b, first - 2),
        start + 2 <= first - 2,
        forall|j: int| start + 2 <= j < first - 2 ==> !#[trigger] closes_at(b, j),
        forall|j: int| start + 2 <= j < first - 2 ==> !#[trigger] opens_at(b, j),
    ensures
        comment_run(b, pos, plain_readings(b, start, pos), None) == Some(first),
    decreases first - pos,
{
    assert(pos > start + 2 && pos == first - 1 ==> b[pos - 1] == 0x2Au8);
    lemma_plain_step(b, start, pos);
    if pos == first - 1 {
        reveal_with_fuel(comment_run, 3);
    } else {
        lemma_plain_run(b, start, pos + 1, first);
    }
}

/// A comment with no `/*` before its first `*/` ends there for Elasticsearch too.
proof fn lemma_plain_comment(b: Seq<u8>, start: int, first: int)
    requires
        0 <= start,
        start + 4 <= first <= b.len(),
        closes_at(b, first - 2),
        forall|j: int| start + 2 <= j < first - 2 ==> !#[trigger] closes_at(b, j),
        forall|j: int| start + 2 <= j < first - 2 ==> !#[trigger] opens_at(b, j),
    ensures
        comment_end(b, start) == Some(first),
{
    lemma_plain_run(b, start, start + 2, first);
}

/// A run of the lexer over `n` bytes reads at most `(WORK_K + WORK_F) * n + WORK_D` bytes:
/// `ends` are the ends of its tokens, `works[i]` the work before the token `i`, each token
/// cut from where the last ended and its scan paid for (the kernels' `paid`, with the memo's
/// fronts within bound, `lemma_work_front`). That logos runs the callbacks so, in order, once
/// each, with the source and the memo the kernels are given, is the edge
/// (docs/internal/proofs.md). Two things it says: a scan that fails cuts the one character
/// (`opentide_parse::lex_tokens` resumes after it, so what the DFA consumed is read again, by
/// the next token), so a failed scan is paid by its one byte token; and every regex's
/// lookahead is bounded: the longest is one byte (`name~` falls back to a name, `!` to
/// `!=` or `![`), and logos's DFA reads of words, white space and operators are charged to
/// their tokens, not counted.
pub(super) proof fn lex_reads_linear(n: int, ends: Seq<int>, works: Seq<Work>)
    requires
        0 <= n,
        chain_paid_slack(work_k(), work_f(), work_d(), n, ends, works),
        ends.len() == 0 ==> n == 0,
        ends.len() > 0 ==> ends.last() == n,
    ensures
        works.last().reads <= (work_k() + work_f()) * n + work_d(),
{
    lemma_chain_bound_slack(work_k(), work_f(), work_d(), n, ends, works);
}

} // verus!
