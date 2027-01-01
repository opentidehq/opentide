//! The Lucene lexer's scans, proved with Verus (#2711,
//! `.agents/skills/verus/SKILL.md`): each reads a bounded number of bytes per
//! byte it takes, so a hostile query cannot make the lexer quadratic.
//!
//! The lexer ([`crate::lexer`]) calls a kernel at its position and moves to
//! what it returns (trusted, docs/internal/proofs.md). The scans work on
//! bytes. A byte they stop at is ASCII, the lead byte of U+3000 (the one
//! non-ASCII character a scan tells apart: Lucene's white space), or past the
//! text, so a stop is a char boundary; the other bytes of a multi-byte
//! character are no delimiter, so a byte at a time reads what a character at a
//! time did (the tests hold the two equal).
//!
//! - [`ws_end`], [`sp_end`]: runs of white space (all of it; spaces only).
//! - [`term_end`]: a term, and the suffix after `~`, with backslash escapes.
//! - [`boost_end`]: `^` and its number. [`range_end`]: one bound of a range.
//! - [`phrase_end`]: a phrase's body, through a memo: a scan that finds no
//!   closing quote reads to the end once, and a later scan from a quote it
//!   passed fails without reading.
//! - [`regexp_end`]: a regular expression's body. A scan that finds no plain
//!   `/` reads to the end, and no `/` is left after where the lexer then
//!   moves, so no regular expression scan follows it.
//!
//! The reads over a whole lex are bounded by [`lemma_total`]: at most
//! `40 * len` bytes in all.

#[cfg(verus_keep_ghost)]
use opentide_spec::{lead_width, lemma_ascii_char, lemma_char_end};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    is_char_boundary_start_end_of_seq,
};

/// The white space character at `i` (`i < len`): its length, 0 for none, and
/// the bytes read.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        i < b@.len(),
    ensures
        r as int == ws_len(b@, i as int),
        r_ghost@ <= 3,
        r > 0 ==> r_ghost@ <= r,
        i + r <= b@.len(),
)]
fn ws_len_at(b: &[u8], i: usize) -> usize {
    let c = b[i];
    if c == 0x20 || c == 0x09 || c == 0x0D || c == 0x0A {
        proof_with! { |= Ghost(1) }
        1
    } else if c == 0xE3 {
        if b.len() - i >= 3 && b[i + 1] == 0x80 && b[i + 2] == 0x80 {
            proof_with! { |= Ghost(3) }
            3
        } else {
            proof_with! { |= Ghost(3) }
            0
        }
    } else {
        proof_with! { |= Ghost(1) }
        0
    }
}

/// The end of the run of white space from `pos`, a char boundary, and the
/// bytes read: those it takes and at most three more.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        pos <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), pos as int),
    ensures
        pos <= r <= text.spec_bytes().len(),
        r as int == ws_run(text.spec_bytes(), pos as int),
        r_ghost@ <= r - pos + 3,
        is_char_boundary(text.spec_bytes(), r as int),
)]
pub fn ws_end(text: &str, pos: usize) -> usize {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
    }
    let mut i = pos;
    proof_decl! { let ghost mut reads: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            is_char_boundary(b@, i as int),
            ws_run(b@, i as int) == ws_run(b@, pos as int),
            reads <= i - pos,
        decreases len - i,
    ))]
    while i < len {
        proof_with! { => Ghost(cost) }
        let n = ws_len_at(b, i);
        if n == 0 {
            return {
                proof_decl! { let ghost ghost_out = reads + cost; }
                proof_with! { |= Ghost(ghost_out) }
                i
            };
        }
        proof! {
            reads = reads + cost;
            if n == 1 {
                lemma_ascii_char(b@, i as int);
            } else {
                lemma_char_end(b@, i as int);
            }
        }
        i += n;
    }
    proof! {
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    proof_with! { |= Ghost(reads) }
    i
}

/// The end of the run of spaces from `pos`, and the bytes read: one for each
/// byte taken and the one after.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        pos <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), pos as int),
    ensures
        pos <= r <= text.spec_bytes().len(),
        r as int == sp_run(text.spec_bytes(), pos as int),
        r_ghost@ <= r - pos + 1,
        is_char_boundary(text.spec_bytes(), r as int),
)]
pub fn sp_end(text: &str, pos: usize) -> usize {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            is_char_boundary(b@, i as int),
            sp_run(b@, i as int) == sp_run(b@, pos as int),
        decreases len - i,
    ))]
    while i < len {
        if b[i] != 0x20 {
            return {
                proof_decl! { let ghost ghost_out = (i - pos + 1) as int; }
                proof_with! { |= Ghost(ghost_out) }
                i
            };
        }
        proof! {
            lemma_ascii_char(b@, i as int);
        }
        i += 1;
    }
    proof_decl! { let ghost ghost_out = (i - pos) as int; }
    proof_with! { |= Ghost(ghost_out) }
    i
}

/// The end of the term run from `start`, whether it holds an unescaped `*` or
/// `?`, and the bytes read: at most three for each byte taken, and three more.
/// The end is a char boundary: the run stops at an ASCII byte, a `\` that
/// ends the text, the lead of U+3000, or the end.
#[expect(
    clippy::too_many_lines,
    reason = "a proved function: its contract and loop invariants are most of its lines"
)]
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        start <= text.spec_bytes().len(),
    ensures
        start <= r.0 <= text.spec_bytes().len(),
        r.0 as int == term_go(text.spec_bytes(), start as int, sign, wild_stops, start as int),
        r_ghost@ <= 3 * (r.0 - start) + 3,
        is_char_boundary(text.spec_bytes(), r.0 as int),
)]
pub fn term_end(text: &str, start: usize, sign: bool, wild_stops: bool) -> (usize, bool) {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    let mut i = start;
    let mut wild = false;
    proof_decl! { let ghost mut reads: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            is_char_boundary(b@, len as int),
            term_go(b@, start as int, sign, wild_stops, i as int) == term_go(
                b@,
                start as int,
                sign,
                wild_stops,
                start as int,
            ),
            reads <= 3 * (i - start),
        decreases len - i,
    ))]
    while i < len {
        let c = b[i];
        if c == 0x5C {
            proof! {
                lemma_ascii_char(b@, i as int);
                reads = reads + 1;
            }
            if len - i < 2 {
                return {
                    proof_with! { |= Ghost(reads) }
                    (i, wild)
                };
            }
            i += 2;
            proof! {
                reads = reads + 1;
            }
            continue;
        }
        if c == 0x2A || c == 0x3F {
            proof! {
                lemma_ascii_char(b@, i as int);
                reads = reads + 1;
            }
            if wild_stops {
                return {
                    proof_with! { |= Ghost(reads) }
                    (i, wild)
                };
            }
            wild = true;
            i += 1;
            proof! {
                reads = reads + 2;
            }
            continue;
        }
        let ascii_stop = c == 0x20
            || c == 0x09
            || c == 0x0D
            || c == 0x0A
            || c == 0x21
            || c == 0x28
            || c == 0x29
            || c == 0x3A
            || c == 0x5E
            || c == 0x5B
            || c == 0x5D
            || c == 0x22
            || c == 0x7B
            || c == 0x7D
            || c == 0x7E
            || c == 0x2F;
        let sign_stop = sign && i == start && (c == 0x2B || c == 0x2D);
        if ascii_stop || sign_stop {
            proof! {
                lemma_ascii_char(b@, i as int);
                reads = reads + 1;
            }
            return {
                proof_with! { |= Ghost(reads) }
                (i, wild)
            };
        }
        if c == 0xE3 && len - i >= 3 && b[i + 1] == 0x80 && b[i + 2] == 0x80 {
            proof! {
                reads = reads + 3;
                is_char_boundary_iff_not_is_continuation_byte(b@, i as int);
            }
            return {
                proof_with! { |= Ghost(reads) }
                (i, wild)
            };
        }
        i += 1;
        proof! {
            reads = reads + 3;
        };
    }
    proof_with! { |= Ghost(reads) }
    (i, wild)
}

/// Whether `c` is an ASCII digit.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not ranges"
)]
#[verus_spec(r => ensures r == is_digit(c))]
fn digit(c: u8) -> bool {
    0x30 <= c && c <= 0x39
}

/// The end of the run of digits from `from`, and the bytes read.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        from <= b@.len(),
    ensures
        from <= r <= b@.len(),
        r as int == dig_end(b@, from as int),
        r_ghost@ <= r - from + 1,
        forall|k: int| from <= k < r ==> is_digit(#[trigger] b@[k]),
)]
fn digits_end(b: &[u8], from: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= b@.len(),
            dig_end(b@, i as int) == dig_end(b@, from as int),
            forall|k: int| from <= k < i ==> is_digit(#[trigger] b@[k]),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        if !digit(b[i]) {
            return {
                proof_decl! { let ghost ghost_out = (i - from + 1) as int; }
                proof_with! { |= Ghost(ghost_out) }
                i
            };
        }
        i += 1;
    }
    proof_decl! { let ghost ghost_out = (i - from) as int; }
    proof_with! { |= Ghost(ghost_out) }
    i
}

/// The end of the boost at `pos` (a `^`), and the bytes read: at most the bytes
/// it takes and three more.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        pos < text.spec_bytes().len(),
    ensures
        match r {
            Some(e) => boost_ref(text.spec_bytes(), pos as int) == Some(e as int) && pos < e
                <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), e as int),
            None => boost_ref(text.spec_bytes(), pos as int) is None,
        },
        r_ghost@ <= (match r {
            Some(e) => e - pos,
            None => 1,
        }) + 3,
)]
pub fn boost_end(text: &str, pos: usize) -> Option<usize> {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
    }
    proof_with! { => Ghost(c1) }
    let e1 = digits_end(b, pos + 1);
    if e1 == pos + 1 {
        return {
            proof_decl! { let ghost ghost_out = c1 + 1; }
            proof_with! { |= Ghost(ghost_out) }
            None
        };
    }
    proof! {
        assert(is_digit(b@[e1 as int - 1]));
        lemma_ascii_char(b@, e1 as int - 1);
    }
    if e1 < len && b[e1] == 0x2E {
        proof_with! { => Ghost(c2) }
        let e2 = digits_end(b, e1 + 1);
        if e2 > e1 + 1 {
            proof! {
                assert(is_digit(b@[e2 as int - 1]));
                lemma_ascii_char(b@, e2 as int - 1);
            }
            return {
                proof_decl! { let ghost ghost_out = 1 + c1 + 1 + c2; }
                proof_with! { |= Ghost(ghost_out) }
                Some(e2)
            };
        }
        return {
            proof_decl! { let ghost ghost_out = 1 + c1 + 1 + c2; }
            proof_with! { |= Ghost(ghost_out) }
            Some(e1)
        };
    }
    proof_decl! { let ghost ghost_out = 1 + c1 + 1; }
    proof_with! { |= Ghost(ghost_out) }
    Some(e1)
}

/// The end of the bound that starts at `pos`, and the bytes read: one for each
/// byte it takes.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        pos < text.spec_bytes().len(),
    ensures
        pos < r <= text.spec_bytes().len(),
        r as int == range_ref(text.spec_bytes(), pos as int),
        r_ghost@ <= r - pos,
        is_char_boundary(text.spec_bytes(), r as int),
)]
pub fn range_end(text: &str, pos: usize) -> usize {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    if b[pos] == 0x20 || b[pos] == 0x5D || b[pos] == 0x7D {
        proof! {
            lemma_ascii_char(b@, pos as int);
        }
        return {
            proof_with! { |= Ghost(1) }
            pos + 1
        };
    }
    let mut i = pos + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            !bound_stop(b@[pos as int]),
            bound_go(b@, i as int) == bound_go(b@, pos as int + 1),
        decreases len - i,
    ))]
    while i < len {
        if b[i] == 0x20 || b[i] == 0x5D || b[i] == 0x7D {
            proof! {
                lemma_ascii_char(b@, i as int);
            }
            return {
                proof_decl! { let ghost ghost_out = (i - pos) as int; }
                proof_with! { |= Ghost(ghost_out) }
                i
            };
        }
        i += 1;
    }
    proof_decl! { let ghost ghost_out = (i - pos) as int; }
    proof_with! { |= Ghost(ghost_out) }
    i
}

/// What a scan answers: where the phrase ends (after its closing quote), how
/// many bytes it read, and the memo after it.
#[verus_verify]
pub struct Scanned {
    /// The index after the close, or none.
    pub end: Option<usize>,
    /// The bytes the scan read.
    pub read: usize,
    /// The memo's `from` after the scan.
    pub from: usize,
    /// The memo's `stop` after the scan.
    pub stop: usize,
}

/// The scan that stopped at `at`, from `m`: nothing closed, and the memo is
/// now where it started and where it stopped.
#[verus_spec(r =>
    requires
        m <= at <= len,
    ensures
        r.end is None,
        r.read == at - m,
        r.from == len - m,
        r.stop == len - at,
)]
fn failed(len: usize, m: usize, at: usize) -> Scanned {
    Scanned {
        end: None,
        read: at - m,
        from: len - m,
        stop: len - at,
    }
}

/// The scan after the opening `"` that ends at `m`, through the memo.
/// Unclosed, it reads to where it stopped once and remembers where from and
/// to: a scan from a quote inside that range reaches the same stop, and
/// fails too. So `"\"\"\"…` without a closing quote is read once rather than
/// once per quote.
#[verus_spec(r =>
    requires
        1 <= m <= text.spec_bytes().len(),
        text.spec_bytes()[m as int - 1] == 0x22u8,
        memo_ok(text.spec_bytes(), from, stop),
    ensures
        memo_ok(text.spec_bytes(), r.from, r.stop),
        answers(
            text.spec_bytes().len() as int,
            m as int,
            from,
            stop,
            r,
            quote_ref(text.spec_bytes(), m as int),
        ),
        r.end matches Some(e) ==> is_char_boundary(text.spec_bytes(), e as int),
)]
pub fn phrase_end(text: &str, m: usize, from: usize, stop: usize) -> Scanned {
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= from && len - m > stop {
        proof! {
            assert(b@[m as int - 1] == 0x22u8);
        }
        return Scanned {
            end: None,
            read: 0,
            from,
            stop,
        };
    }
    let mut i = m;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            1 <= m,
            memo_ok(b@, from, stop),
            !covered(len as int, m as int, from, stop),
            lq(b@, i as int) == lq(b@, m as int),
        decreases len - i,
    ))]
    while i < len {
        let byte = b[i];
        if byte == b'"' {
            proof! {
                encode_utf8_valid_utf8(text@);
                lemma_ascii_char(b@, i as int);
                assert(lq(b@, i as int) == (true, i as int));
            }
            return Scanned {
                end: Some(i + 1),
                read: i + 1 - m,
                from,
                stop,
            };
        }
        if byte == b'\\' {
            if i + 1 >= len {
                proof! {
                    assert(lq(b@, i as int) == (false, len as int));
                    lemma_memo(b@, m as int, len as int);
                }
                return failed(len, m, len);
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    proof! {
        assert(lq(b@, i as int) == (false, len as int));
        lemma_memo(b@, m as int, len as int);
    }
    failed(len, m, len)
}

/// What a regular expression scan answers: whether a plain `/` closed it, the
/// end of the token (that `/`'s end, or the last `\/` pair's: none for
/// neither), and the bytes read.
#[verus_verify]
pub struct Regexp {
    /// A plain `/` closed it.
    pub closed: bool,
    /// Where the token ends.
    pub end: Option<usize>,
    /// The bytes the scan read.
    pub read: usize,
}

/// The regular expression scan after the opening `/` that ends at `m`: the
/// longest match, `/` closing it and `\/` not. It reads each byte once. When
/// no plain `/` closes it, it has read to the end, and no `/` is left at or
/// after the end of its token (the last `\/` pair's), or after `m`.
#[verus_spec(r =>
    requires
        1 <= m <= text.spec_bytes().len(),
        text.spec_bytes()[m as int - 1] == 0x2Fu8,
    ensures
        ({
            let want = rx_go(text.spec_bytes(), m as int, -1);
            &&& r.closed == want.0
            &&& match r.end {
                Some(e) => want.1 == e as int && m <= e <= text.spec_bytes().len()
                    && is_char_boundary(text.spec_bytes(), e as int),
                None => !want.0 && want.1 == -1,
            }
        }),
        r.closed ==> r.read == r.end->Some_0 - m,
        !r.closed ==> r.read == text.spec_bytes().len() - m,
        !r.closed ==> slash_free(
            text.spec_bytes(),
            match r.end {
                Some(e) => e as int,
                None => m as int,
            },
        ),
)]
pub fn regexp_end(text: &str, m: usize) -> Regexp {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    let mut i = m;
    let mut cand: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            is_char_boundary(b@, len as int),
            1 <= m,
            match cand {
                Some(c) => m <= c <= i && rx_go(b@, i as int, c as int) == rx_go(
                    b@,
                    m as int,
                    -1,
                ) && is_char_boundary(b@, c as int) && (forall|k: int|
                    c <= k < i ==> #[trigger] b@[k] != 0x2Fu8),
                None => rx_go(b@, i as int, -1) == rx_go(b@, m as int, -1) && (forall|k: int|
                    m <= k < i ==> #[trigger] b@[k] != 0x2Fu8),
            },
        decreases len - i,
    ))]
    while i < len {
        let byte = b[i];
        if byte == b'/' {
            proof! {
                lemma_ascii_char(b@, i as int);
            }
            return Regexp {
                closed: true,
                end: Some(i + 1),
                read: i + 1 - m,
            };
        }
        if byte == b'\\' && len - i >= 2 && b[i + 1] == b'/' {
            proof! {
                lemma_ascii_char(b@, i as int + 1);
            }
            cand = Some(i + 2);
            i += 2;
        } else {
            i += 1;
        }
    }
    proof! {
        // Every `/` from `cand` on was passed, and a `/` is only passed in a pair.
        match cand {
            Some(c) => {
                assert(slash_free(b@, c as int));
            },
            None => {
                assert(slash_free(b@, m as int));
            },
        }
    }
    Regexp {
        closed: false,
        end: cand,
        read: len - m,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The ASCII white space: space, tab, carriage return, line feed.
pub open spec fn ascii_ws(c: u8) -> bool {
    c == 0x20u8 || c == 0x09u8 || c == 0x0Du8 || c == 0x0Au8
}

/// U+3000 (`E3 80 80`) starts at `i`: the one non-ASCII white space.
pub open spec fn ideographic_space(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 3 <= b.len() && b[i] == 0xE3u8 && b[i + 1] == 0x80u8 && b[i + 2] == 0x80u8
}

/// The length of the white space character at `i`: 1, 3 or 0 for none.
pub open spec fn ws_len(b: Seq<u8>, i: int) -> int {
    if 0 <= i < b.len() && ascii_ws(b[i]) {
        1
    } else if ideographic_space(b, i) {
        3
    } else {
        0
    }
}

/// Where the run of white space from `i` ends.
pub open spec fn ws_run(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if ws_len(b, i) > 0 {
        ws_run(b, i + ws_len(b, i))
    } else {
        i
    }
}

/// Where the run of spaces from `i` ends.
pub open spec fn sp_run(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && b[i] == 0x20u8 {
        sp_run(b, i + 1)
    } else {
        i
    }
}

/// The ASCII characters that end a term, besides white space: `! ( ) : ^ [ ] " { } ~ /`.
pub open spec fn term_ascii_stop(c: u8) -> bool {
    c == 0x21u8 || c == 0x28u8 || c == 0x29u8 || c == 0x3Au8 || c == 0x5Eu8 || c == 0x5Bu8
        || c == 0x5Du8 || c == 0x22u8 || c == 0x7Bu8 || c == 0x7Du8 || c == 0x7Eu8 || c == 0x2Fu8
}

/// A character at `i` that cannot continue a term (`\`, `*` and `?` aside).
pub open spec fn term_stop(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && (ascii_ws(b[i]) || term_ascii_stop(b[i]) || ideographic_space(b, i))
}

/// Where the term run that started at `start` ends, from `i`: a backslash
/// takes the byte after it (the rest of its character is no delimiter); a `*`
/// or `?` is taken, or ends the run when `wild_stops` (the suffix after `~`);
/// a sign ends the run when it starts it and `sign` (an operator, not a term).
pub open spec fn term_go(b: Seq<u8>, start: int, sign: bool, wild_stops: bool, i: int) -> int
    decreases if 0 <= i < b.len() { b.len() - i } else { 0 },
{
    if i < 0 || i >= b.len() {
        i
    } else if b[i] == 0x5Cu8 {
        if i + 1 >= b.len() {
            i
        } else {
            term_go(b, start, sign, wild_stops, i + 2)
        }
    } else if b[i] == 0x2Au8 || b[i] == 0x3Fu8 {
        if wild_stops {
            i
        } else {
            term_go(b, start, sign, wild_stops, i + 1)
        }
    } else if term_stop(b, i) || (sign && i == start && (b[i] == 0x2Bu8 || b[i] == 0x2Du8)) {
        i
    } else {
        term_go(b, start, sign, wild_stops, i + 1)
    }
}

/// Whether `c` is an ASCII digit.
pub open spec fn is_digit(c: u8) -> bool {
    0x30u8 <= c && c <= 0x39u8
}

/// Where the run of digits from `i` ends.
pub open spec fn dig_end(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && is_digit(b[i]) {
        dig_end(b, i + 1)
    } else {
        i
    }
}

/// Where a boost that starts at `pos` ends: `^` and its digits, and a `.` and
/// digits after them when it has some; none without digits.
pub open spec fn boost_ref(b: Seq<u8>, pos: int) -> Option<int> {
    let e1 = dig_end(b, pos + 1);
    if e1 == pos + 1 {
        None
    } else if e1 < b.len() && b[e1] == 0x2Eu8 {
        let e2 = dig_end(b, e1 + 1);
        if e2 > e1 + 1 {
            Some(e2)
        } else {
            Some(e1)
        }
    } else {
        Some(e1)
    }
}

/// The ASCII bytes that end a range's bound: a space, `]` and `}`.
pub open spec fn bound_stop(c: u8) -> bool {
    c == 0x20u8 || c == 0x5Du8 || c == 0x7Du8
}

/// Where the first stop byte at or after `i` is, or the end.
pub open spec fn bound_go(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && !bound_stop(b[i]) {
        bound_go(b, i + 1)
    } else {
        i
    }
}

/// Where a range's bound that starts at `pos` ends: at its first stop byte,
/// after at least the first character.
pub open spec fn range_ref(b: Seq<u8>, pos: int) -> int {
    if bound_stop(b[pos]) {
        pos + 1
    } else {
        bound_go(b, pos + 1)
    }
}

/// The scan of a phrase's body from `i`: `(true, the closing quote's index)`;
/// unclosed, `(false, the end)`. A backslash takes the next byte, and an
/// unclosed phrase is one that ends on a backslash too.
pub open spec fn lq(b: Seq<u8>, i: int) -> (bool, int)
    decreases if 0 <= i < b.len() { b.len() - i + 1 } else { 0 },
{
    if i < 0 || i >= b.len() {
        (false, b.len() as int)
    } else if b[i] == 0x22u8 {
        (true, i)
    } else if b[i] == 0x5Cu8 {
        if i + 1 >= b.len() {
            (false, b.len() as int)
        } else {
            lq(b, i + 2)
        }
    } else {
        lq(b, i + 1)
    }
}

/// The scan with no memo, after an opening `"` at `m - 1`: where the phrase
/// ends (after its closing quote), or where the scan stopped.
pub open spec fn quote_ref(b: Seq<u8>, m: int) -> (bool, int) {
    let r = lq(b, m);
    if r.0 {
        (true, r.1 + 1)
    } else {
        r
    }
}

/// Whether the memo `(from, stop)` covers a scan from `m`: `from` and `stop`
/// are counts of bytes left to the end, and the scan starts within the last
/// `from` bytes and before the stop (`stop` bytes from the end).
pub open spec fn covered(len: int, m: int, from: usize, stop: usize) -> bool {
    len - m <= from && len - m > stop
}

/// What the memo says of the text: every scan it covers, from after a `"`,
/// finds no close. A quote the failed scan passed was an escaped one, after
/// which the scan was in the state a fresh scan starts in.
pub open spec fn memo_ok(b: Seq<u8>, from: usize, stop: usize) -> bool {
    forall|k: int|
        1 <= k <= b.len() && covered(b.len() as int, k, from, stop) && #[trigger] b[k - 1]
            == 0x22u8 ==> quote_ref(b, k).0 == false
}

/// A scan that stops at `s` from `m` and passes a `"` before `s` stops there
/// from the byte after it: the quote was skipped by an escape (a visited one
/// would have closed the scan), which lands on the next byte.
proof fn lemma_stop_from(b: Seq<u8>, m: int, k: int)
    requires
        0 <= m <= k,
        1 <= k,
        k <= b.len(),
        b[k - 1] == 0x22u8,
        lq(b, m).0 == false,
        k < lq(b, m).1,
    ensures
        lq(b, k) == lq(b, m),
    decreases k - m,
{
    if m < k {
        assert(m < b.len());
        if b[m] == 0x5Cu8 {
            if m + 1 == k {
                // `b[k - 1]` is this backslash, not the quote.
                assert(false);
            }
            lemma_stop_from(b, m + 2, k);
        } else {
            lemma_stop_from(b, m + 1, k);
        }
    }
}

/// A failed scan from `m`, stopped at `at`, leaves a true memo.
proof fn lemma_memo(b: Seq<u8>, m: int, at: int)
    requires
        b.len() <= usize::MAX,
        m <= at <= b.len(),
        0 <= m <= b.len(),
        quote_ref(b, m) == (false, at),
    ensures
        memo_ok(b, (b.len() - m) as usize, (b.len() - at) as usize),
{
    assert(lq(b, m) == (false, at));
    assert forall|k: int|
        1 <= k <= b.len() && covered(
            b.len() as int,
            k,
            (b.len() - m) as usize,
            (b.len() - at) as usize,
        ) && #[trigger] b[k - 1] == 0x22u8 implies quote_ref(b, k).0 == false by {
        lemma_stop_from(b, m, k);
    }
}

/// How a scan answers `r` the reference scan's `want`, through a memo
/// `(from, stop)`, from `m` in a text of `len` bytes.
pub open spec fn answers(
    len: int,
    m: int,
    from: usize,
    stop: usize,
    r: Scanned,
    want: (bool, int),
) -> bool {
    match r.end {
        Some(e) => {
            &&& want == (true, e as int)
            &&& m < e <= len
            &&& r.read == e - m
            &&& r.from == from
            &&& r.stop == stop
            &&& !covered(len, m, from, stop)
        },
        None => {
            &&& want.0 == false
            &&& if covered(len, m, from, stop) {
                r.read == 0 && r.from == from && r.stop == stop
            } else {
                m <= want.1 <= len && r.read == want.1 - m && r.from == len - m && r.stop == len
                    - want.1
            }
        },
    }
}

/// The phrase scanner's reads against where the lexer is. `pos` is where it
/// is, and `top`, where the memo's last failed scan stopped (none from
/// nothing): every scan the memo does not cover starts at or after `top` (the
/// lexer moves on, and the memo covers the bytes before it), so each byte is
/// read by one failed scan, or by the scan that closes a phrase and the lexer
/// then moves over.
pub open spec fn wf(reads: int, from: usize, stop: usize, pos: int, len: int) -> bool {
    &&& 0 <= pos <= len
    &&& from == 0 || (len - pos <= from <= len && stop <= from)
    &&& reads <= if from == 0 || pos >= len - stop {
        pos
    } else {
        len - stop
    }
}

/// A phrase scan keeps `wf` (the lexer moves on to the end of the token it
/// took, or past the opener it did not), as `answers` says.
pub proof fn lemma_phrase_step(
    reads: int,
    from: usize,
    stop: usize,
    pos: int,
    len: int,
    r: Scanned,
    want: (bool, int),
    pos_after: int,
)
    requires
        wf(reads, from, stop, pos, len),
        0 <= pos < len,
        answers(len, pos + 1, from, stop, r, want),
        pos_after == match r.end {
            Some(e) => e as int,
            None => pos + 1,
        },
    ensures
        wf(reads + r.read, r.from, r.stop, pos_after, len),
{
}

/// The lexer moving on keeps `wf`.
pub proof fn lemma_phrase_move(
    reads: int,
    from: usize,
    stop: usize,
    pos: int,
    pos_after: int,
    len: int,
)
    requires
        wf(reads, from, stop, pos, len),
        pos <= pos_after <= len,
    ensures
        wf(reads, from, stop, pos_after, len),
{
}

/// No `/` at or after `p`.
pub open spec fn slash_free(b: Seq<u8>, p: int) -> bool {
    forall|k: int| p <= k < b.len() ==> #[trigger] b[k] != 0x2Fu8
}

/// The scan of a regular expression's body from `i`, after the last `\/`
/// pair that ended at `cand` (none: -1): `(true, the closing `/`'s end)` at the
/// first plain `/`; else `(false, cand)` at the end. A `\` and a `/` are a
/// pair, and the `/` is not a close.
pub open spec fn rx_go(b: Seq<u8>, i: int, cand: int) -> (bool, int)
    decreases if 0 <= i < b.len() { b.len() - i + 1 } else { 0 },
{
    if i < 0 || i >= b.len() {
        (false, cand)
    } else if b[i] == 0x2Fu8 {
        (true, i + 1)
    } else if b[i] == 0x5Cu8 && i + 1 < b.len() && b[i + 1] == 0x2Fu8 {
        rx_go(b, i + 2, i + 2)
    } else {
        rx_go(b, i + 1, cand)
    }
}

/// A scan of one token keeps the bound that the lexer's scans have read at
/// most `k` bytes for each byte it has passed: the lexer was at `pos`, the
/// token ends at `end > pos`, and its scans read at most `k * (end - pos)`.
pub proof fn lemma_step(reads: int, pos: int, end: int, cost: int, k: int)
    requires
        reads <= k * pos,
        pos < end,
        0 <= k,
        cost <= k * (end - pos),
    ensures
        reads + cost <= k * end,
{
    assert(k * end == k * pos + k * (end - pos)) by (nonlinear_arith);
}

/// The lexer moving on keeps the bound.
pub proof fn lemma_move(reads: int, pos: int, pos_after: int, k: int)
    requires
        reads <= k * pos,
        pos <= pos_after,
        0 <= k,
    ensures
        reads <= k * pos_after,
{
    assert(k * pos <= k * pos_after) by (nonlinear_arith)
        requires
            0 <= k && pos <= pos_after,
    ;
}

/// The scans of one token of `tok >= 1` bytes: at most two term scans (a `TO`
/// check scans the run it then takes), each reading at most `3 * tok + 3`,
/// and the reads of the lexer's own dispatch, counted per path at most 24
/// bytes: the first character (`peek`: one byte for the boundary check, four
/// to decode), twice in a range's bound (10); on a `TO` check, the cut and the
/// comparison with `TO` (3) and then `term`'s (a cut, and the compares with
/// `*`, `AND`, `OR`, `NOT`, `&&`, `||`: at most 14), 22 in all; after a sign,
/// the cut and the next character (5). They read at most `36 * tok` in all.
pub proof fn lemma_token(scans: int, glue: int, tok: int)
    requires
        1 <= tok,
        scans <= 2 * (3 * tok + 3),
        glue <= 24,
    ensures
        scans + glue <= 36 * tok,
{
}

/// A regular expression scan keeps the bound `reads <= pos + len * dead`: one
/// that finds no plain `/` reads at most `len` bytes and leaves no `/` ahead,
/// so no other follows it (`dead` then holds); one that closes reads what it
/// takes.
pub open spec fn wf_rx(reads: int, pos: int, len: int, dead: bool) -> bool {
    &&& 0 <= pos <= len
    &&& reads <= pos + if dead {
        len
    } else {
        0
    }
}

/// A scan that closes keeps `wf_rx`.
pub proof fn lemma_rx_closed(reads: int, pos: int, len: int, dead: bool, m: int, end: int)
    requires
        wf_rx(reads, pos, len, dead),
        pos < m <= end <= len,
    ensures
        wf_rx(reads + (end - m), end, len, dead),
{
}

/// A scan that finds no plain `/` keeps `wf_rx` and ends the scans: it can
/// only start where a `/` is, and none is left (`slash_free`), so the lexer
/// never calls it again.
pub proof fn lemma_rx_open(
    reads: int,
    pos: int,
    len: int,
    dead: bool,
    m: int,
    pos_after: int,
)
    requires
        wf_rx(reads, pos, len, dead),
        !dead,
        pos < m <= len,
        m <= pos_after <= len,
    ensures
        wf_rx(reads + (len - m), pos_after, len, true),
{
}

/// The lexer moving on keeps `wf_rx`.
pub proof fn lemma_rx_move(reads: int, pos: int, pos_after: int, len: int, dead: bool)
    requires
        wf_rx(reads, pos, len, dead),
        pos <= pos_after <= len,
    ensures
        wf_rx(reads, pos_after, len, dead),
{
}

/// A scan that starts at a `/` of `b` after a scan that left none ahead cannot
/// happen: with the dead flag set, the lexer is where no `/` is.
pub proof fn lemma_rx_dead_no_scan(b: Seq<u8>, pos: int)
    requires
        slash_free(b, pos),
        0 <= pos < b.len(),
    ensures
        b[pos] != 0x2Fu8,
{
}

/// Over a whole lex the scans read at most `40 * len` bytes: the term, bound,
/// boost and white space scans, and the dispatch's own reads, at most `36` per byte, the phrase scan (with
/// its memo) at most one, the regular expression scan at most two.
pub proof fn lemma_total(
    scan_reads: int,
    phrase_reads: int,
    from: usize,
    stop: usize,
    rx_reads: int,
    len: int,
    dead: bool,
)
    requires
        scan_reads <= 36 * len,
        wf(phrase_reads, from, stop, len, len),
        wf_rx(rx_reads, len, len, dead),
    ensures
        scan_reads + phrase_reads + rx_reads <= 40 * len,
{
}

} // verus!
