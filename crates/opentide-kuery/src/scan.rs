//! The lexer's scans, proved with Verus (#2711, `.agents/skills/verus/SKILL.md`):
//! each reads a bounded number of bytes per byte of the text, so a hostile
//! query cannot make the lexer quadratic.
//!
//! The lexer's callbacks hand a kernel the text and the offset after what logos
//! matched, and bump by what it returns (trusted, docs/internal/proofs.md).
//! Both scans work on bytes. Every byte a scan stops at is ASCII, or the lead
//! byte of a no-break space, so a stop is a char boundary, and a multi-byte
//! character's other bytes are no delimiter, so a byte at a time reads what a
//! character at a time did.
//!
//! - [`word_end`] takes the units of a word after the first: a character that
//!   is not white space, a delimiter or a backslash, or one of Kibana's escapes.
//!   It reads at most two bytes for each byte it takes, and six more where it
//!   stops.
//! - [`quote_end`] takes the rest of a quoted string, through a memo: a scan
//!   that finds no closing quote reads to where it stopped once, and a later
//!   scan from a quote it passed fails without reading.
//!
//! Each scanner's reads over a whole lex are bounded by [`lemma_total`]: at most
//! `7 * len` bytes in all.

use crate::syntax::SyntaxKind as K;
use opentide_parse::Lexeme;
#[cfg(verus_keep_ghost)]
use opentide_parse::{lexeme_span, tiled};
#[cfg(verus_keep_ghost)]
use opentide_spec::lemma_ascii_char;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

verus! {

/// The ASCII bytes that end a word: white space, the delimiters, and `\`.
pub open spec fn ascii_stop(c: u8) -> bool {
    c == 0x20u8 || c == 0x09u8 || c == 0x0Du8 || c == 0x0Au8 || c == 0x5Cu8 || c == 0x28u8
        || c == 0x29u8 || c == 0x3Au8 || c == 0x3Cu8 || c == 0x3Eu8 || c == 0x22u8 || c == 0x7Bu8
        || c == 0x7Du8
}

/// The characters Kibana lets a backslash escape: `\ ( ) : < > " * { } t r n`.
pub open spec fn esc_char(e: u8) -> bool {
    e == 0x5Cu8 || e == 0x28u8 || e == 0x29u8 || e == 0x3Au8 || e == 0x3Cu8 || e == 0x3Eu8
        || e == 0x22u8 || e == 0x2Au8 || e == 0x7Bu8 || e == 0x7Du8 || e == 0x74u8 || e == 0x72u8
        || e == 0x6Eu8
}

/// An ASCII hexadecimal digit.
pub open spec fn is_hex(c: u8) -> bool {
    (0x30u8 <= c && c <= 0x39u8) || (0x41u8 <= c && c <= 0x46u8) || (0x61u8 <= c && c <= 0x66u8)
}

/// `c` is the lower-case ASCII letter `x`, or its upper-case one.
pub open spec fn ci(c: u8, x: u8) -> bool {
    (c | 0x20u8) == x
}

/// `and` (any case) from `i`.
pub open spec fn and_at(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 3 <= b.len() && ci(b[i], 0x61u8) && ci(b[i + 1], 0x6Eu8) && ci(b[i + 2], 0x64u8)
}

/// `or` (any case) from `i`.
pub open spec fn or_at(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 2 <= b.len() && ci(b[i], 0x6Fu8) && ci(b[i + 1], 0x72u8)
}

/// `not` (any case) from `i`.
pub open spec fn not_at(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 3 <= b.len() && ci(b[i], 0x6Eu8) && ci(b[i + 1], 0x6Fu8) && ci(b[i + 2], 0x74u8)
}

/// The length of the word unit at `i` (one character, or one of Kibana's
/// escapes), 0 when none starts there. A no-break space (`C2 A0`) is white
/// space; every other byte that is not a delimiter takes a character a byte
/// at a time.
pub open spec fn unit(b: Seq<u8>, i: int) -> int {
    if i < 0 || i >= b.len() {
        0
    } else if b[i] == 0xC2u8 && i + 1 < b.len() && b[i + 1] == 0xA0u8 {
        0
    } else if b[i] != 0x5Cu8 {
        if ascii_stop(b[i]) {
            0
        } else {
            1
        }
    } else if i + 1 >= b.len() {
        0
    } else if esc_char(b[i + 1]) {
        2
    } else if b[i + 1] == 0x75u8 && i + 6 <= b.len() && is_hex(b[i + 2]) && is_hex(b[i + 3])
        && is_hex(b[i + 4]) && is_hex(b[i + 5]) {
        6
    } else if and_at(b, i + 1) {
        4
    } else if or_at(b, i + 1) {
        3
    } else if not_at(b, i + 1) {
        4
    } else {
        0
    }
}

/// Where the run of units from `i` ends.
pub open spec fn wend(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && unit(b, i) > 0 && i + unit(b, i) <= b.len() {
        wend(b, i + unit(b, i))
    } else {
        i
    }
}

/// Whether `c` is an ASCII hexadecimal digit.
#[expect(clippy::manual_range_contains, reason = "Verus reads comparisons, not ranges")]
fn hex(c: u8) -> (r: bool)
    ensures
        r == is_hex(c),
{
    (0x30 <= c && c <= 0x39) || (0x41 <= c && c <= 0x46) || (0x61 <= c && c <= 0x66)
}

/// The unit at `i` of `b`, and the bytes it read: the length, 0 for none.
/// The reads are two for each byte taken at most, and six where no unit starts.
fn unit_at(b: &[u8], i: usize) -> (r: (usize, Ghost<int>))
    requires
        i < b@.len(),
    ensures
        r.0 as int == unit(b@, i as int),
        r.1@ <= 6,
        r.0 > 0 ==> r.1@ <= 2 * r.0,
        i + r.0 <= b@.len(),
{
    let len = b.len();
    let c = b[i];
    if c == 0xC2 && i + 1 < len && b[i + 1] == 0xA0 {
        return (0, Ghost(2));
    }
    if c != 0x5C {
        return if c == 0x20 || c == 0x09 || c == 0x0D || c == 0x0A || c == 0x28 || c == 0x29
            || c == 0x3A || c == 0x3C || c == 0x3E || c == 0x22 || c == 0x7B || c == 0x7D {
            (0, Ghost(1))
        } else {
            (1, Ghost(2))
        };
    }
    if i + 1 >= len {
        return (0, Ghost(1));
    }
    let e = b[i + 1];
    if e == 0x5C || e == 0x28 || e == 0x29 || e == 0x3A || e == 0x3C || e == 0x3E || e == 0x22
        || e == 0x2A || e == 0x7B || e == 0x7D || e == 0x74 || e == 0x72 || e == 0x6E {
        return (2, Ghost(2));
    }
    if e == 0x75 && len - i >= 6 && hex(b[i + 2]) && hex(b[i + 3]) && hex(b[i + 4])
        && hex(b[i + 5]) {
        return (6, Ghost(6));
    }
    if len - i >= 4 && (b[i + 1] | 0x20) == 0x61 && (b[i + 2] | 0x20) == 0x6E
        && (b[i + 3] | 0x20) == 0x64 {
        return (4, Ghost(4));
    }
    if len - i >= 3 && (b[i + 1] | 0x20) == 0x6F && (b[i + 2] | 0x20) == 0x72 {
        return (3, Ghost(3));
    }
    if len - i >= 4 && (b[i + 1] | 0x20) == 0x6E && (b[i + 2] | 0x20) == 0x6F
        && (b[i + 3] | 0x20) == 0x74 {
        return (4, Ghost(4));
    }
    (0, Ghost(6))
}

/// The end of the run of word units from `m` (the offset after the first
/// unit), and the bytes read: at most two for each byte taken, and six more.
/// The end is a char boundary: a unit that starts there is none, and a byte
/// that starts no unit is ASCII, the lead of a no-break space, or past the
/// text.
pub fn word_end(text: &str, m: usize) -> (r: (usize, Ghost<int>))
    requires
        m <= text.spec_bytes().len(),
    ensures
        m <= r.0 <= text.spec_bytes().len(),
        r.0 as int == wend(text.spec_bytes(), m as int),
        r.1@ <= 2 * (r.0 - m) + 6,
        is_char_boundary(text.spec_bytes(), r.0 as int),
{
    let b = text.as_bytes();
    let len = b.len();
    proof {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    let mut i = m;
    let ghost mut reads: int = 0;
    while i < len
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            wend(b@, i as int) == wend(b@, m as int),
            reads <= 2 * (i - m),
        decreases len - i,
    {
        let (n, Ghost(cost)) = unit_at(b, i);
        if n == 0 {
            proof {
                reads = reads + cost;
                // No unit starts at `i`: a stop at a delimiter, an escape or a no-break space.
                if b@[i as int] < 0x80u8 {
                    lemma_ascii_char(b@, i as int);
                } else {
                    // `C2 A0`: a lead byte, so a boundary.
                    vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(b@, i as int);
                }
            }
            return (i, Ghost(reads));
        }
        proof {
            reads = reads + cost;
        }
        i += n;
    }
    (i, Ghost(reads))
}

/// The scan of a quoted string's body from `i`: `(true, the closing quote's
/// index)`; unclosed, `(false, where it stopped)`. A backslash takes the next
/// character, and stops the scan at a line feed or the end after it.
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
        } else if b[i + 1] == 0x0Au8 {
            (false, i + 1)
        } else {
            lq(b, i + 2)
        }
    } else {
        lq(b, i + 1)
    }
}

/// The scan with no memo, after an opening `"` at `m - 1`: where the string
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

/// What a scan answers: where the string ends (after its closing quote), how
/// many bytes it read, and the memo after it.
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

/// The scan that stopped at `at`, from `m`: nothing closed, and the memo is
/// now where it started and where it stopped.
fn failed(len: usize, m: usize, at: usize) -> (r: Scanned)
    requires
        m <= at <= len,
    ensures
        r.end is None,
        r.read == at - m,
        r.from == len - m,
        r.stop == len - at,
{
    Scanned { end: None, read: at - m, from: len - m, stop: len - at }
}

/// The scan after the opening `"` that ends at `m`, through the memo.
/// Unclosed, it reads to where it stopped once and remembers where from and
/// to: a scan from a quote inside that range reaches the same stop, and
/// fails too. So `"\"\"\"…` without a closing quote is read once rather than
/// once per quote.
pub fn quote_end(text: &str, m: usize, from: usize, stop: usize) -> (r: Scanned)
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
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= from && len - m > stop {
        proof {
            assert(b@[m as int - 1] == 0x22u8);
        }
        return Scanned { end: None, read: 0, from, stop };
    }
    let mut i = m;
    while i < len
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            1 <= m,
            memo_ok(b@, from, stop),
            !covered(len as int, m as int, from, stop),
            lq(b@, i as int) == lq(b@, m as int),
        decreases len - i,
    {
        let byte = b[i];
        if byte == b'"' {
            proof {
                encode_utf8_valid_utf8(text@);
                lemma_ascii_char(b@, i as int);
                assert(lq(b@, i as int) == (true, i as int));
            }
            return Scanned { end: Some(i + 1), read: i + 1 - m, from, stop };
        }
        if byte == b'\\' {
            if i + 1 >= len {
                proof {
                    assert(lq(b@, i as int) == (false, len as int));
                    lemma_memo(b@, m as int, len as int);
                }
                return failed(len, m, len);
            }
            if b[i + 1] == b'\n' {
                proof {
                    assert(lq(b@, i as int) == (false, i as int + 1));
                    lemma_memo(b@, m as int, i as int + 1);
                }
                return failed(len, m, i + 1);
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    proof {
        assert(lq(b@, i as int) == (false, len as int));
        lemma_memo(b@, m as int, len as int);
    }
    failed(len, m, len)
}

/// The quote scanner's reads against where the lexer is. `pos` is where it
/// is, and `top`, where the memo's last failed scan stopped (none from
/// nothing): every scan the memo does not cover starts at or after `top` (the
/// lexer moves on, and the memo covers the bytes before it), so each byte is
/// read by one failed scan, or by the scan that closes a string and the lexer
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

/// A scan keeps `wf` (the lexer moves on to the end of the token it took, or
/// past the opener it did not), as `answers` says.
pub proof fn lemma_quote_step(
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

/// The lexer moving on, past bytes no quote scan starts in, keeps `wf`.
pub proof fn lemma_quote_move(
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

/// A word token keeps the word scanner's bound: the lexer was at `pos`, logos
/// matched the first unit (at least one byte, to `m`), and the scan took the
/// rest to `end`.
pub proof fn lemma_word_step(reads: int, pos: int, m: int, end: int, cost: int)
    requires
        reads <= 6 * pos,
        pos < m <= end,
        cost <= 2 * (end - m) + 6,
    ensures
        reads + cost <= 6 * end,
{
}

/// The lexer moving on keeps the word scanner's bound.
pub proof fn lemma_word_move(reads: int, pos: int, pos_after: int)
    requires
        reads <= 6 * pos,
        pos <= pos_after,
    ensures
        reads <= 6 * pos_after,
{
}

/// Over a whole lex the two scanners read at most `7 * len` bytes: the quote
/// scanner at most one per byte, the word scanner at most six.
pub proof fn lemma_total(
    word_reads: int,
    quote_reads: int,
    from: usize,
    stop: usize,
    len: int,
)
    requires
        word_reads <= 6 * len,
        wf(quote_reads, from, stop, len, len),
    ensures
        word_reads + quote_reads <= 7 * len,
{
}

// The mask pass changes a lexeme's kind and never its range: the lexemes that
// tile the source (`opentide_parse::lex`'s do, `lex_tokens`) still do. What
// kinds it gives, and where, only choose between kinds: the tiling holds
// whatever the adapters answer.

/// The lexeme `l` as a word: the same range. Trusted: rowan's
/// `TextRange` is outside the proof (docs/internal/proofs.md).
#[verifier::external_body]
fn as_word(l: &Lexeme) -> (r: Lexeme)
    ensures
        lexeme_span(r) == lexeme_span(*l),
{
    Lexeme { kind: K::Word.raw(), range: l.range }
}

/// `l` itself. Trusted: a `Lexeme` is `Copy`.
#[verifier::external_body]
fn copied(l: &Lexeme) -> (r: Lexeme)
    ensures
        r == *l,
{
    *l
}

/// Whether `l` is a keyword candidate that ends the query or sits directly
/// before `)` or `}`, which Kibana reads as value text. Trusted to return:
/// the tiling holds whatever it answers.
#[verifier::external_body]
fn is_masked(source: &str, l: &Lexeme) -> bool {
    let keyword = [K::OrKw, K::AndKw, K::NotKw].map(K::raw).contains(&l.kind);
    let next = source.as_bytes().get(usize::from(l.range.end())).copied();
    keyword && matches!(next, None | Some(b')' | b'}'))
}

/// A keyword candidate that ends the query or sits directly before `)` or `}`
/// stays a word. The lexemes keep their ranges, so they still tile `source`.
pub fn mask_keywords(source: &str, lexemes: &mut Vec<Lexeme>)
    requires
        tiled(old(lexemes)@, source.spec_bytes()),
    ensures
        tiled(final(lexemes)@, source.spec_bytes()),
{
    let n = lexemes.len();
    let mut i = 0;
    while i < n
        invariant
            n == lexemes@.len(),
            i <= n,
            forall|k: int|
                0 <= k < n ==> lexeme_span(#[trigger] lexemes@[k]) == lexeme_span(
                    old(lexemes)@[k],
                ),
        decreases n - i,
    {
        let l = copied(&lexemes[i]);
        if is_masked(source, &l) {
            let word = as_word(&l);
            lexemes.set(i, word);
        }
        i += 1;
    }
    proof {
        assert(final(lexemes)@.map_values(|l: Lexeme| lexeme_span(l)) =~= old(
            lexemes,
        )@.map_values(|l: Lexeme| lexeme_span(l)));
    };
}

} // verus!
