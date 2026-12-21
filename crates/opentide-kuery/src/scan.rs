//! The lexer's scans, proved with Verus (#2711, `.agents/skills/verus/SKILL.md`):
//! each reads a bounded number of bytes per byte of the text, so a hostile
//! query cannot make the lexer quadratic.
//!
//! The lexer's callbacks hand a kernel the text and where logos matched, and
//! bump by what it returns (trusted, docs/internal/proofs.md). Both scans work
//! on bytes. Every byte a scan stops at is ASCII, or the lead byte of a
//! no-break space, so a stop is a char boundary, and a multi-byte character's
//! other bytes are no delimiter, so a byte at a time reads what a character at
//! a time did.
//!
//! - [`word_end`] takes the units of a word after the first: a character that
//!   is not white space, a delimiter or a backslash, or one of Kibana's escapes.
//!   It reads at most two bytes for each byte it takes, and six more where it
//!   stops.
//! - [`quote_scan`] takes a quoted string: the toolkit's quote scanner
//!   ([`opentide_parse::quote_end`]) under Kibana's [`RULE`], through its memo:
//!   a scan that finds no closing quote reads to where it stopped once, and a
//!   later scan from a quote it passed fails without reading (#2910).
//!
//! Each scan is paid by the token it cuts (`opentide_spec::paid`), so over a
//! whole lex the scans read at most `7 * len` bytes (`lex_reads_linear`).

use opentide_parse::{ByteSet, Escape, QuoteRule, Skip, quote_end};
#[cfg(verus_keep_ghost)]
use opentide_parse::{closed, opt, quoted_ref, scan_end};
#[cfg(verus_keep_ghost)]
use opentide_spec::lemma_ascii_char;
#[cfg(verus_keep_ghost)]
use opentide_spec::{Work, chain_paid, lemma_chain_bound, no_work, paid};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

/// Whether `c` is an ASCII hexadecimal digit.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not ranges"
)]
#[verus_spec(r => ensures r == is_hex(c))]
fn hex(c: u8) -> bool {
    (0x30 <= c && c <= 0x39) || (0x41 <= c && c <= 0x46) || (0x61 <= c && c <= 0x66)
}

/// The unit at `i` of `b`, and the bytes it read: the length, 0 for none.
/// The reads are two for each byte taken at most, and six where no unit starts.
#[expect(
    clippy::bool_to_int_with_if,
    reason = "the proof reads the branches, as the comparisons they are"
)]
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        i < b@.len(),
    ensures
        r as int == unit(b@, i as int),
        0 <= r_ghost@ <= 6,
        r > 0 ==> r_ghost@ <= 2 * r,
        i + r <= b@.len(),
)]
fn unit_at(b: &[u8], i: usize) -> usize {
    let len = b.len();
    let c = b[i];
    if c == 0xC2 && i + 1 < len && b[i + 1] == 0xA0 {
        return {
            proof_with! { |= Ghost(2) }
            0
        };
    }
    if c != 0x5C {
        return if c == 0x20
            || c == 0x09
            || c == 0x0D
            || c == 0x0A
            || c == 0x28
            || c == 0x29
            || c == 0x3A
            || c == 0x3C
            || c == 0x3E
            || c == 0x22
            || c == 0x7B
            || c == 0x7D
        {
            proof_with! { |= Ghost(1) }
            0
        } else {
            proof_with! { |= Ghost(2) }
            1
        };
    }
    if i + 1 >= len {
        return {
            proof_with! { |= Ghost(1) }
            0
        };
    }
    let e = b[i + 1];
    if e == 0x5C
        || e == 0x28
        || e == 0x29
        || e == 0x3A
        || e == 0x3C
        || e == 0x3E
        || e == 0x22
        || e == 0x2A
        || e == 0x7B
        || e == 0x7D
        || e == 0x74
        || e == 0x72
        || e == 0x6E
    {
        return {
            proof_with! { |= Ghost(2) }
            2
        };
    }
    if e == 0x75 && len - i >= 6 && hex(b[i + 2]) && hex(b[i + 3]) && hex(b[i + 4]) && hex(b[i + 5])
    {
        return {
            proof_with! { |= Ghost(6) }
            6
        };
    }
    if len - i >= 4
        && (b[i + 1] | 0x20) == 0x61
        && (b[i + 2] | 0x20) == 0x6E
        && (b[i + 3] | 0x20) == 0x64
    {
        return {
            proof_with! { |= Ghost(4) }
            4
        };
    }
    if len - i >= 3 && (b[i + 1] | 0x20) == 0x6F && (b[i + 2] | 0x20) == 0x72 {
        return {
            proof_with! { |= Ghost(3) }
            3
        };
    }
    if len - i >= 4
        && (b[i + 1] | 0x20) == 0x6E
        && (b[i + 2] | 0x20) == 0x6F
        && (b[i + 3] | 0x20) == 0x74
    {
        return {
            proof_with! { |= Ghost(4) }
            4
        };
    }
    proof_with! { |= Ghost(6) }
    0
}

/// The end of the run of word units from `m` (the offset after the first
/// unit), and the bytes read: at most two for each byte taken, and six more.
/// The end is a char boundary: a unit that starts there is none, and a byte
/// that starts no unit is ASCII, the lead of a no-break space, or past the
/// text.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        m <= text.spec_bytes().len(),
    ensures
        m <= r <= text.spec_bytes().len(),
        r as int == wend(text.spec_bytes(), m as int),
        0 <= r_ghost@ <= 2 * (r - m) + 6,
        is_char_boundary(text.spec_bytes(), r as int),
)]
pub fn word_end(text: &str, m: usize) -> usize {
    let b = text.as_bytes();
    let len = b.len();
    proof! {
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }
    let mut i = m;
    proof_decl! { let ghost mut reads: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            wend(b@, i as int) == wend(b@, m as int),
            0 <= reads <= 2 * (i - m),
        decreases len - i,
    ))]
    while i < len {
        proof_with! { => Ghost(cost) }
        let n = unit_at(b, i);
        if n == 0 {
            proof! {
                reads = reads + cost;
                // No unit starts at `i`: a stop at a delimiter, an escape or a no-break space.
                if b@[i as int] < 0x80u8 {
                    lemma_ascii_char(b@, i as int);
                } else {
                    // `C2 A0`: a lead byte, so a boundary.
                    vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(b@, i as int);
                }
            }
            return {
                proof_with! { |= Ghost(reads) }
                i
            };
        }
        proof! {
            reads = reads + cost;
        }
        i += n;
    }
    proof_with! { |= Ghost(reads) }
    i
}

/// Kibana KQL's quoted string (`grammar.peggy`'s `QuotedString`): `"`, a
/// backslash taking any byte, and no byte that stops it. Kibana reads `\"`
/// and `\\` as escapes and a `\` before anything else as itself
/// (`QuotedCharacter`'s `[^"]`); for where the string ends the two are one
/// reading, a line break included: `"x\<LF>y"` closes (#3204).
#[verus_verify]
pub const RULE: QuoteRule = QuoteRule {
    delim: 0x22,
    escape: Escape::Backslash,
    stops: ByteSet(0),
    unescaped: ByteSet(0),
};

/// What the lexer's scans remember of the text (logos's `extras`, fresh for
/// each text): the quote memo, and the bytes the word scans read (a ghost).
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Memo {
    /// The quote scans' memo (`opentide_parse::Skip`) under [`RULE`].
    pub quote: Skip,
    /// The bytes the word scans have read.
    #[cfg(verus_keep_ghost_body)]
    pub words: Ghost<int>,
}

#[verus_verify]
impl Memo {
    /// The memo that says nothing: true of every text, nothing read.
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>| #[trigger] r.wf(b),
            r.quote.last() == 0,
            r.work() == no_work(),
    )]
    pub fn new() -> Self {
        proof_with! { words: Ghost(0) }
        let r = Memo { quote: Skip::new() };
        proof! {
            assert forall|b: Seq<u8>| #[trigger] r.wf(b) by {
                assert(r.quote.wf(b, RULE));
            }
        }
        r
    }
}

/// The scan of the quoted string whose `"` is at `start`, through the
/// lexer's memo: the kernel's [`quote_end`] under [`RULE`], so the end after
/// the closing quote, or none, as `opentide_parse::quoted_ref` reads it
/// without a memo, on a char boundary. Paid by the token it cuts: the string,
/// or the `"` alone when it is unclosed.
#[verus_spec(r =>
    requires
        old(memo).wf(text.spec_bytes()),
        start < text.spec_bytes().len(),
        text.spec_bytes()[start as int] == 0x22u8,
        old(memo).quote.last() <= start,
    ensures
        final(memo).wf(text.spec_bytes()),
        opt(r) == closed(quoted_ref(text.spec_bytes(), RULE, start as int + 1)),
        r matches Some(e) ==> start < e <= text.spec_bytes().len() && is_char_boundary(
            text.spec_bytes(),
            e as int,
        ),
        final(memo).quote.last() == scan_end(start as int, r),
        paid(work_k(), old(memo).work(), final(memo).work(), start as int, scan_end(start as int, r)),
)]
pub fn quote_scan(text: &str, start: usize, memo: &mut Memo) -> Option<usize> {
    proof! {
        lemma_rule();
    }
    quote_end(text, start, RULE, &mut memo.quote)
}

/// The end of the word whose first unit ends at `m` ([`word_end`]), its
/// reads added to the memo's: paid by the word, which starts at or before
/// `m - 1`.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(r =>
    requires
        old(memo).wf(text.spec_bytes()),
        1 <= m <= text.spec_bytes().len(),
    ensures
        final(memo).wf(text.spec_bytes()),
        final(memo).quote == old(memo).quote,
        r as int == wend(text.spec_bytes(), m as int),
        m <= r <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), r as int),
        paid(work_k(), old(memo).work(), final(memo).work(), m - 1, r as int),
)]
pub fn word_scan(text: &str, m: usize, memo: &mut Memo) -> usize {
    proof_with! { => Ghost(cost) }
    let end = word_end(text, m);
    proof! { memo.words = Ghost(memo.words@ + cost); }
    end
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The ASCII bytes that end a word: white space, the delimiters, and `\`.
pub open spec fn ascii_stop(c: u8) -> bool {
    c == 0x20u8 || c == 0x09u8 || c == 0x0Du8 || c == 0x0Au8 || c == 0x5Cu8 || c == 0x28u8 || c
        == 0x29u8 || c == 0x3Au8 || c == 0x3Cu8 || c == 0x3Eu8 || c == 0x22u8 || c == 0x7Bu8 || c
        == 0x7Du8
}

/// The characters Kibana lets a backslash escape: `\ ( ) : < > " * { } t r n`.
pub open spec fn esc_char(e: u8) -> bool {
    e == 0x5Cu8 || e == 0x28u8 || e == 0x29u8 || e == 0x3Au8 || e == 0x3Cu8 || e == 0x3Eu8 || e
        == 0x22u8 || e == 0x2Au8 || e == 0x7Bu8 || e == 0x7Du8 || e == 0x74u8 || e == 0x72u8 || e
        == 0x6Eu8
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

/// [`RULE`] is one the kernel scans by: its delimiter is ASCII, no `\`, and
/// nothing stops it; a backslash takes any byte.
pub proof fn lemma_rule()
    ensures
        RULE.wf(),
        RULE.stops@ == ISet::<u8>::empty(),
        RULE.unescaped@ == ISet::<u8>::empty(),
{
    assert forall|c: u8| !RULE.stops@.contains(c) by {
        let i = c as u128;
        assert((0u128 >> i) & 1u128 != 1u128) by (bit_vector);
    }
    assert(RULE.stops@ =~= ISet::<u8>::empty());
    assert forall|c: u8| !RULE.unescaped@.contains(c) by {
        let i = c as u128;
        assert((0u128 >> i) & 1u128 != 1u128) by (bit_vector);
    }
    assert(RULE.unescaped@ =~= ISet::<u8>::empty());
}

/// The bytes a lex reads per byte of its token, at most: the word scan's two
/// per byte and six where it stops, over a token of at least one byte.
pub open spec fn work_k() -> int {
    6
}

/// The memos' fronts within the source: the quote memo's, once.
pub open spec fn work_f() -> int {
    1
}

/// The bytes a lex's scans read per byte of the source, at most.
pub open spec fn work_c() -> int {
    work_k() + work_f()
}

impl Memo {
    /// The memo is true of the text `b`.
    pub open spec fn wf(self, b: Seq<u8>) -> bool {
        self.quote.wf(b, RULE) && 0 <= self.words@
    }

    /// The work of the scans so far: the quote scans' and the word scans'
    /// reads, and the quote memo's front.
    pub open spec fn work(self) -> Work {
        Work { reads: self.quote.work().reads + self.words@, front: self.quote.work().front }
    }
}

/// The work bound over a whole lex: logos runs the callbacks one token at a
/// time, each at its token's start (the `"`) or from the end of its first
/// unit (a word), in order (trusted, docs/internal/proofs.md); each scan is
/// paid for (the `ensures` of [`quote_scan`] and [`word_scan`]; the other
/// tokens read nothing past what logos matched), and the tokens tile the
/// source of `n` bytes (`opentide_parse::tiled`): then the scans read at most
/// `work_c() * n` bytes in all, however hostile the text.
pub proof fn lex_reads_linear(n: int, ends: Seq<int>, works: Seq<Work>)
    requires
        0 <= n,
        chain_paid(work_k(), work_f(), n, ends, works),
        ends.len() == 0 ==> n == 0,
        ends.len() > 0 ==> ends.last() == n,
    ensures
        works.last().reads <= work_c() * n,
{
    lemma_chain_bound(work_k(), work_f(), n, ends, works);
}

} // verus!

impl Default for Memo {
    fn default() -> Self {
        Self::new()
    }
}
