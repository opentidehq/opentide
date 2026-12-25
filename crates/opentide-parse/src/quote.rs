//! One quoted-string scanner for every lexer (#2903, #2910), proved with
//! Verus (`.agents/skills/verus/SKILL.md`).
//!
//! A lexer reads a quoted string from its opening delimiter a byte at a time:
//! an escape takes the byte after it, a stop byte (a line break, a NUL) or
//! the end of the text leaves it unclosed, and the delimiter closes it. A
//! [`QuoteRule`] says which bytes do what, and [`quote_end`] scans by it
//! through a [`Skip`] memo: a scan that finds no close remembers where it
//! started and where it stopped, and a later scan from a delimiter it passed
//! fails without reading, so `"\"\"\"…` with no closing quote is read once,
//! not once per quote.
//!
//! Proved, for every text, rule and memo the lexer holds:
//!
//! - [`quote_end`] answers as `quoted_ref`, the plain scan with no memo,
//!   whatever the memo holds, and leaves the memo true (`Skip::wf`).
//! - The end it returns is after the closing delimiter, which is ASCII, so on
//!   a char boundary, and inside the text.
//! - Its reads, counted in the loop as it reads ([`quoted_body`]), are paid
//!   (`opentide_spec::paid` with `k = 2`): a scan the memo does not answer
//!   starts at most one byte before the memo's front, reads the bytes up to
//!   where it answers and at most two more (a `\`'s next byte where it fails,
//!   and under [`Escape::Prev`] the byte before its start), and moves the
//!   front to where it stopped reading. The bound is per scan start: each
//!   scan is paid against any token of one byte at least from where it
//!   starts, whatever the lexer then cuts (a string it declines included).
//!   Over a lex, one memo's scans read at most the text once and two bytes
//!   per scan (`opentide_spec::lemma_chain_bound` with `k = 2`, `f = 1` per
//!   memo).
//!
//! A lexer whose scan must stop before the end of the text (Datadog's
//! template strings end with their tag) runs [`quoted_body`] over the slice
//! up to that end: it needs no memo, since its unclosed string takes the rest
//! of the slice. A lexer that declines a string the kernel closed (SPL's `'`
//! a word continues in a search) says so with [`Skip::decline`], and one that
//! cuts a token of its own over a delimiter (a triple-quoted string) moves
//! the memo on with [`Skip::pass`]. A language keeps what is its own around
//! the kernel: EQL's and ES|QL's triple quotes, SPL's continuation decision,
//! KQL's typed literals, and the trust in logos calling its callbacks at
//! increasing starts.

#[cfg(verus_keep_ghost)]
use opentide_spec::Work;
#[cfg(verus_keep_ghost)]
use opentide_spec::{lemma_ascii_char, no_work, paid};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary};

/// A set of ASCII bytes: byte `c` is bit `c` of the `u128`, so a line feed
/// alone is `ByteSet(0x400)` ([`ByteSet::none`] and [`ByteSet::with`] build
/// one a byte at a time).
#[verus_verify]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ByteSet(pub u128);

#[verus_verify]
impl ByteSet {
    /// No byte.
    #[must_use]
    #[inline]
    #[verus_spec(r => ensures r@ == ISet::<u8>::empty())]
    pub const fn none() -> Self {
        let r = Self(0);
        proof! {
            assert forall|c: u8| !r@.contains(c) by {
                let i = c as u128;
                assert((0u128 >> i) & 1u128 == 0u128) by (bit_vector);
            }
            assert(r@ =~= ISet::<u8>::empty());
        }
        r
    }

    /// This set and the ASCII byte `c`.
    #[must_use]
    #[inline]
    #[verus_spec(r => requires c < 128, ensures r@ == self@.insert(c))]
    pub const fn with(self, c: u8) -> Self {
        let r = Self(self.0 | (1u128 << c));
        proof! {
            assert forall|d: u8| #[trigger] r@.contains(d) == self@.insert(c).contains(d) by {
                if d < 128 {
                    lemma_set_bit(self.0, c as u128, d as u128);
                }
            }
            assert(r@ =~= self@.insert(c));
        }
        r
    }

    /// Whether the set holds `c`.
    #[must_use]
    #[inline]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "each cast keeps one 64-bit half of the set, on purpose"
    )]
    #[verus_spec(r => ensures r == self@.contains(c))]
    pub const fn contains(self, c: u8) -> bool {
        if c >= 128 {
            return false;
        }
        // The word that holds bit `c`, then one 64-bit shift: a 128-bit
        // shift by a variable costs several instructions a byte.
        let word = if c < 64 {
            self.0 as u64
        } else {
            (self.0 >> 64u32) as u64
        };
        let r = (word >> (c % 64)) & 1 == 1;
        proof! {
            lemma_word_bit(self.0, c);
        }
        r
    }
}

/// What a backslash does inside a quoted string.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Escape {
    /// A `\` takes the byte after it, unless the rule's `unescaped` holds that
    /// byte or the text ends after the `\`: then the string is unclosed, at
    /// the `\`. A multi-byte character's other bytes are never a delimiter, a
    /// stop or a `\`, so a byte at a time reads what a character at a time
    /// does.
    Backslash,
    /// libsinsp's (Falco): a `\` takes nothing; a delimiter right after a
    /// `\` does not close, every other one does, so `"\\"` stays open.
    Prev,
    /// YAML's single quote: a `\` is a byte of the body, and a delimiter right
    /// followed by another is one escaped delimiter (`'it''s'` is `it's`); the
    /// first delimiter that is not the first of such a pair closes, so `'C:\'`
    /// is a whole string. An unclosed scan fails where it stopped, and says
    /// nothing of the delimiters inside it (`'a''b` fails from its first
    /// delimiter and closes from its third), so the memo records no failure
    /// and the lexer goes on where the scan stopped, never after the opening
    /// delimiter (`resume_at`).
    Doubled,
    /// LEQL's: no escape at all. A `\` is a byte of the body and the first delimiter closes,
    /// so a string cannot hold its own delimiter.
    Verbatim,
}

/// How a language reads a quoted string's body: the delimiter that closes
/// it, what a backslash does, the bytes that leave it unclosed where they
/// stand (`stops`), and the bytes a backslash cannot take (`unescaped`).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuoteRule {
    /// The closing delimiter, the opening one too: ASCII, not `\`.
    pub delim: u8,
    /// What a backslash does.
    pub escape: Escape,
    /// The bytes that end the body unclosed, where they stand.
    pub stops: ByteSet,
    /// The bytes a [`Escape::Backslash`] cannot take: before one, the string
    /// is unclosed at the `\`.
    pub unescaped: ByteSet,
}

#[verus_verify]
impl Skip {
    /// The bytes the scans through this memo spanned after their opening
    /// delimiter, at run time: what the tests hold to the text's length (the
    /// proof counts every byte the scans read, `work()`). It only grows.
    #[must_use]
    #[verus_spec(r => ensures r == self.span_count())]
    pub fn spans(&self) -> usize {
        self.spans
    }
}

/// The plain scan of a body from `from`, a byte at a time: `quoted_ref`.
/// `reads` counts every byte the loop reads, as it reads it: each byte up to
/// how far it read (`reach`) once, under [`Escape::Prev`] the byte before
/// `from`, read once and then carried, and under [`Escape::Doubled`] the byte
/// after a delimiter, read to tell a pair from a close; so at most two more
/// than where it answers.
#[inline]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= b@.len(),
        rule.delim < 128,
    ensures
        res(r) == quoted_ref(b@, rule, from as int),
        old(reads)@ <= final(reads)@ <= old(reads)@ + (end_or(res(r)) - from) + 2,
        final(reads)@ <= old(reads)@ + (reach(b@.len() as int, res(r)) - from)
            + if rule.escape is Backslash {
            0int
        } else {
            1int
        },
)]
pub fn quoted_body(b: &[u8], from: usize, rule: QuoteRule) -> Result<usize, usize> {
    let (backslash, prev, doubled) = match rule.escape {
        Escape::Backslash => (true, false, false),
        Escape::Prev => (false, true, false),
        Escape::Doubled => (false, false, true),
        Escape::Verbatim => (false, false, false),
    };
    let len = b.len();
    // The bytes that are more than a byte of the body: a stop, the delimiter
    // and a backslash. Every other byte takes one membership test.
    let special = rule.stops.with(rule.delim).with(0x5C);
    // Under `Prev`, whether the byte before `i` is a `\`.
    let mut after_backslash = false;
    if prev && from > 0 {
        proof! { *reads = Ghost(reads@ + 1); }
        after_backslash = b[from - 1] == 0x5C;
    }
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from <= i <= len,
            backslash == (rule.escape is Backslash),
            prev == (rule.escape is Prev),
            doubled == (rule.escape is Doubled),
            rule.delim < 128,
            special@ == rule.stops@.insert(rule.delim).insert(0x5Cu8),
            quoted_ref(b@, rule, i as int) == quoted_ref(b@, rule, from as int),
            prev ==> after_backslash == (i > 0 && b@[i - 1] == 0x5Cu8),
            old(reads)@ <= reads@ <= old(reads)@ + (i - from) + if prev {
                1int
            } else {
                0int
            },
        decreases len - i,
    ))]
    while i < len {
        let c = b[i];
        proof! { *reads = Ghost(reads@ + 1); }
        if !special.contains(c) {
            // No stop, not the delimiter, no backslash: a byte of the body.
            proof! {
                assert(!rule.stops@.contains(c) && c != rule.delim && c != 0x5Cu8);
            }
            after_backslash = false;
            i += 1;
        } else if backslash && c == 0x5C {
            if i + 1 >= len {
                return Err(i);
            }
            let next = b[i + 1];
            proof! { *reads = Ghost(reads@ + 1); }
            if rule.unescaped.contains(next) {
                return Err(i);
            }
            i += 2;
        } else if rule.stops.contains(c) {
            return Err(i);
        } else if doubled && c == rule.delim {
            // A delimiter followed by another is one byte of the body; one
            // alone closes.
            if i + 1 >= len {
                return Ok(i + 1);
            }
            proof! { *reads = Ghost(reads@ + 1); }
            if b[i + 1] != rule.delim {
                return Ok(i + 1);
            }
            i += 2;
        } else if c == rule.delim && (!prev || !after_backslash) {
            return Ok(i + 1);
        } else {
            after_backslash = c == 0x5C;
            i += 1;
        }
    }
    Err(len)
}

/// The memo of one rule's scans over one text. Every scan from a delimiter
/// in `lo..hi` fails, `hi` being where a failed scan stopped; every scan from
/// one in `clo..chi` closes at `cend`, a string the lexer declined
/// ([`Skip::decline`]: SPL's quote a word continues in a search). It counts
/// the bytes its scans read (`reads`, a ghost, counted in the loop), where the
/// reading has got to (`front`, a ghost), where the last scan's token ended
/// (`last`, a ghost), and, at run time, the bytes its scans spanned after
/// their opening delimiter (`spans`, the tests' count). A lexer keeps one per
/// rule in its `extras`, fresh for each text.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Skip {
    lo: usize,
    hi: usize,
    clo: usize,
    chi: usize,
    cend: usize,
    spans: usize,
    #[cfg(verus_keep_ghost_body)]
    reads: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    front: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    last: Ghost<int>,
}

#[verus_verify]
impl Skip {
    /// The memo that says nothing: true of every text and rule, nothing read.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>, rule: QuoteRule| #[trigger] r.wf(b, rule),
            r.last() == 0,
            r.work() == no_work(),
    )]
    pub fn new() -> Self {
        proof_with! { reads: Ghost(0), front: Ghost(0), last: Ghost(0) }
        let r = Skip {
            lo: 0,
            hi: 0,
            clo: 0,
            chi: 0,
            cend: 0,
            spans: 0,
        };
        proof! {
            assert forall|b: Seq<u8>, rule: QuoteRule| #[trigger] r.wf(b, rule) by {
                reveal(fails);
                reveal(closes_at);
            }
        }
        r
    }

    /// The lexer moved on to `end` without a scan of this memo (a token of
    /// its own, such as a triple-quoted string): the memo stays true, and
    /// nothing is read.
    #[verus_spec(
        with
            Ghost(end): Ghost<int>
        requires
            old(self).last() <= end,
        ensures
            final(self).last() == end,
            final(self).work() == old(self).work(),
            final(self).span_count() == old(self).span_count(),
            forall|b: Seq<u8>, rule: QuoteRule|
                old(self).wf(b, rule) && end <= b.len() ==> #[trigger] final(self).wf(b, rule),
    )]
    pub fn pass(&mut self) {
        proof! { self.last = Ghost(end); }
    }

    /// The lexer declined the string whose delimiter is at `start`, which
    /// [`quote_end`] just closed at `end`: it goes on after the delimiter
    /// alone, `start + 1` (SPL's `'` that a word continues in a search). The
    /// memo remembers that every scan from a delimiter in `start..end - 1`
    /// closes at `end` (each escaped one inside the string), so the lexer's
    /// scans from them read nothing, and the one from the closing delimiter
    /// reads past the front. Nothing is read.
    #[verus_spec(
        with
            Ghost(b): Ghost<Seq<u8>>,
            Ghost(rule): Ghost<QuoteRule>
        requires
            rule.wf(),
            !(rule.escape is Doubled),
            old(self).wf(b, rule),
            start < b.len(),
            b[start as int] == rule.delim,
            quoted_ref(b, rule, start as int + 1) == Ok::<int, int>(end as int),
            old(self).declinable(start as int, end as int),
        ensures
            final(self).wf(b, rule),
            final(self).last() == start + 1,
            final(self).work() == old(self).work(),
            final(self).span_count() == old(self).span_count(),
    )]
    pub fn decline(&mut self, start: usize, end: usize) {
        proof! {
            lemma_quoted(b, rule, start as int + 1);
            lemma_closes_record(b, rule, start as int, end as int);
        }
        self.clo = start;
        self.chi = end - 1;
        self.cend = end;
        proof! { self.last = Ghost(start as int + 1); }
    }
}

/// The scan of the quoted string whose opening delimiter is at `start` of
/// `text`, under `rule`, through `memo`: the index after its closing
/// delimiter, or none when it is unclosed. It is `quoted_ref` from after
/// the delimiter whatever the memo says of the text, and the memo stays
/// true: a scan that fails records where, so a later start before it is not
/// scanned again, and one in a declined string answers its end. A scan the
/// memo does not answer starts at most one byte before the memo's front,
/// which then moves to where it stopped reading, and reads at most two bytes
/// more than it moves the front (`quoted_body`), so it is `paid` with two
/// bytes per byte of its token, one at least. The scans start at or after
/// the last one's token (`last`): logos calls a callback at each token's
/// start, in order, which the callback cannot state (trusted,
/// docs/internal/proofs.md). The end is after a delimiter, which is ASCII, so
/// a char boundary.
///
/// Under [`Escape::Doubled`] a failed scan records nothing (the delimiters
/// inside the failed string are not answered by it: `'a''b` fails from its
/// first delimiter, and closes from its third), so the lexer goes on where
/// the scan stopped (`resume_at`), and the scan's reads are paid by the
/// front it moves there.
#[expect(
    clippy::match_like_matches_macro,
    reason = "Verus reads the `match`, not the `matches!` macro, in exec code"
)]
#[verus_spec(r =>
    requires
        rule.wf(),
        old(memo).wf(text.spec_bytes(), rule),
        start < text.spec_bytes().len(),
        text.spec_bytes()[start as int] == rule.delim,
        old(memo).last() <= start,
    ensures
        final(memo).wf(text.spec_bytes(), rule),
        opt(r) == closed(quoted_ref(text.spec_bytes(), rule, start as int + 1)),
        r matches Some(e) ==> start + 1 < e <= text.spec_bytes().len() && text.spec_bytes()[e - 1]
            == rule.delim && is_char_boundary(text.spec_bytes(), e as int),
        r matches Some(e) ==> final(memo).declinable(start as int, e as int),
        final(memo).last() == resume_at(text.spec_bytes(), rule, start as int, r),
        !(rule.escape is Doubled) ==> final(memo).last() == scan_end(start as int, r),
        paid(
            2,
            old(memo).work(),
            final(memo).work(),
            start as int,
            resume_at(text.spec_bytes(), rule, start as int, r),
        ),
        !(rule.escape is Doubled) ==> paid(
            2,
            old(memo).work(),
            final(memo).work(),
            start as int,
            scan_end(start as int, r),
        ),
        // Paid against any token of one byte at least from `start`, whatever
        // the lexer cuts there (a declined string included).
        paid(2, old(memo).work(), final(memo).work(), start as int, start as int + 1),
        old(memo).span_count() <= final(memo).span_count(),
)]
pub fn quote_end(text: &str, start: usize, rule: QuoteRule, memo: &mut Skip) -> Option<usize> {
    let b = text.as_bytes();
    let len = b.len();
    let doubled = match rule.escape {
        Escape::Doubled => true,
        _ => false,
    };
    proof! {
        lemma_quoted(b@, rule, start as int + 1);
    }
    if memo.lo <= start && start < memo.hi {
        proof! {
            reveal(fails);
        }
        // Under `Doubled` the scan failed too (the memo is true), and the lexer
        // goes on where it stopped.
        proof! { memo.last = Ghost(resume_at(b@, rule, start as int, None::<usize>)); }
        return None;
    }
    if memo.clo <= start && start < memo.chi {
        proof! {
            reveal(closes_at);
            encode_utf8_valid_utf8(text@);
            lemma_ascii_char(b@, memo.cend as int - 1);
        }
        proof! { memo.last = Ghost(memo.cend as int); }
        return Some(memo.cend);
    }
    proof! {
        lemma_not_skipped(*memo, b@, rule, start as int);
    }
    proof_decl! { let tracked mut scanned: Ghost<int> = Ghost(0); }
    proof_with! { Tracked(&mut scanned) }
    let call_1 = quoted_body(b, start + 1, rule);
    match call_1 {
        Ok(end) => {
            proof! {
                encode_utf8_valid_utf8(text@);
                lemma_ascii_char(b@, end as int - 1);
            }
            proof! { memo.reads = Ghost(memo.reads@ + scanned@); }
            memo.spans += end - (start + 1);
            proof! { memo.front = Ghost(end as int); }
            proof! { memo.last = Ghost(end as int); }
            Some(end)
        }
        Err(failed) => {
            if doubled {
                // Nothing recorded of where it failed: the lexer goes on at
                // `failed`, and its next scan starts there or later.
                proof! { memo.reads = Ghost(memo.reads@ + scanned@); }
                memo.spans += failed - (start + 1);
                proof! { memo.front = Ghost(failed as int); }
                proof! { memo.last = Ghost(failed as int); }
                return None;
            }
            proof! {
                lemma_fails_record(b@, rule, start as int, failed as int);
            }
            let read = if failed < len { failed + 1 } else { len };
            proof! { memo.reads = Ghost(memo.reads@ + scanned@); }
            memo.spans += read - (start + 1);
            proof! { memo.front = Ghost(read as int); }
            proof! { memo.last = Ghost(start as int + 1); }
            memo.lo = start;
            memo.hi = failed;
            None
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether bit `i` of `w` is set.
pub open spec fn bit(w: u128, i: u128) -> bool {
    (w >> i) & 1u128 == 1u128
}

/// Setting bit `k` of `w` sets it and leaves every other bit as it was.
proof fn lemma_set_bit(w: u128, k: u128, i: u128)
    requires
        k < 128,
        i < 128,
    ensures
        bit(w | (1u128 << k), i) == (bit(w, i) || i == k),
{
    assert(((w | (1u128 << k)) >> i) & 1u128 == 1u128 <==> (((w >> i) & 1u128 == 1u128) || i == k))
        by (bit_vector)
        requires
            k < 128,
            i < 128,
    ;
}

/// Bit `c` of `x` is bit `c % 64` of the 64-bit word that holds it.
proof fn lemma_word_bit(x: u128, c: u8)
    requires
        c < 128,
    ensures
        bit(x, c as u128) == (((if c < 64 {
            x as u64
        } else {
            (x >> 64u128) as u64
        }) >> ((c % 64) as u64)) & 1u64 == 1u64),
{
    let i = c as u128;
    if c < 64 {
        assert(i < 64 ==> ((((x >> i) & 1u128) == 1u128) <==> ((((x as u64) >> (i as u64)) & 1u64)
            == 1u64))) by (bit_vector);
    } else {
        assert(64 <= i < 128 ==> ((((x >> i) & 1u128) == 1u128) <==> (((((x >> 64u128) as u64) >> ((
        i - 64) as u64)) & 1u64) == 1u64))) by (bit_vector);
    }
}

impl ByteSet {
    /// The bytes the set holds.
    pub open spec fn view(self) -> ISet<u8> {
        ISet::new(|c: u8| c < 128 && bit(self.0, c as u128))
    }
}

impl QuoteRule {
    /// A rule the kernel scans by: an ASCII delimiter, not `\` and no stop.
    pub open spec fn wf(self) -> bool {
        &&& self.delim < 128
        &&& self.delim != 0x5Cu8
        &&& !self.stops@.contains(self.delim)
    }
}

/// The plain scan of a quoted string's body from `i` under `rule`, with no
/// memo: `Ok` with the index after the closing delimiter, or `Err` with where
/// the string was left unclosed: a stop byte, a `\` before a byte it cannot
/// take or before the end, or the end.
pub open spec fn quoted_ref(b: Seq<u8>, rule: QuoteRule, i: int) -> Result<int, int>
    decreases b.len() - i,
{
    if i < 0 {
        Err(i)
    } else if i >= b.len() {
        Err(b.len() as int)
    } else if rule.escape is Backslash && b[i] == 0x5Cu8 {
        if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
            quoted_ref(b, rule, i + 2)
        } else {
            Err(i)
        }
    } else if rule.stops@.contains(b[i]) {
        Err(i)
    } else if rule.escape is Doubled && b[i] == rule.delim && i + 1 < b.len() && b[i + 1]
        == rule.delim {
        quoted_ref(b, rule, i + 2)
    } else if b[i] == rule.delim && !(rule.escape is Prev && i > 0 && b[i - 1] == 0x5Cu8) {
        Ok(i + 1)
    } else {
        quoted_ref(b, rule, i + 1)
    }
}

/// A scan's answer, as the `Result` `quoted_ref` gives.
pub open spec fn res(r: Result<usize, usize>) -> Result<int, int> {
    match r {
        Ok(e) => Ok(e as int),
        Err(f) => Err(f as int),
    }
}

/// An end, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// The end `quoted_ref` closes at, or none.
pub open spec fn closed(r: Result<int, int>) -> Option<int> {
    match r {
        Ok(e) => Some(e),
        Err(_) => None,
    }
}

/// Where the lexer goes on after the scan of the string whose delimiter is
/// at `start`: after the string, or after the delimiter alone (an error).
pub open spec fn scan_end(start: int, r: Option<usize>) -> int {
    match r {
        Some(e) => e as int,
        None => start + 1,
    }
}

/// A scan from `i` ends inside the text: after a delimiter it read, or where
/// it was left unclosed, which is no delimiter.
pub proof fn lemma_quoted(b: Seq<u8>, rule: QuoteRule, i: int)
    requires
        rule.wf(),
        0 <= i <= b.len(),
    ensures
        match quoted_ref(b, rule, i) {
            Ok(e) => i < e <= b.len() && b[e - 1] == rule.delim,
            Err(f) => i <= f <= b.len() && (f == b.len() || b[f] != rule.delim),
        },
    decreases b.len() - i,
{
    if i < b.len() {
        if rule.escape is Backslash && b[i] == 0x5Cu8 {
            if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
                lemma_quoted(b, rule, i + 2);
            }
        } else if !rule.stops@.contains(b[i]) && rule.escape is Doubled && b[i] == rule.delim && i
            + 1 < b.len() && b[i + 1] == rule.delim {
            lemma_quoted(b, rule, i + 2);
        } else if !rule.stops@.contains(b[i]) && !(b[i] == rule.delim && !(rule.escape is Prev && i
            > 0 && b[i - 1] == 0x5Cu8)) {
            lemma_quoted(b, rule, i + 1);
        }
    }
}

/// A scan that fails from `i` fails from after every delimiter at or after
/// `i` and before where it failed: the scan from `i` escaped that delimiter
/// (a `\` took it, or, under [`Escape::Prev`], it came right after a `\`) and
/// went on from the byte after it, as the scan from there does.
pub proof fn lemma_fails_from(b: Seq<u8>, rule: QuoteRule, i: int, f: int)
    requires
        rule.wf(),
        !(rule.escape is Doubled),
        0 <= i,
        quoted_ref(b, rule, i) == Result::<int, int>::Err(f),
    ensures
        forall|k: int|
            i <= k < f && #[trigger] b[k] == rule.delim ==> quoted_ref(b, rule, k + 1) is Err,
    decreases b.len() - i,
{
    if i < b.len() {
        if rule.escape is Backslash && b[i] == 0x5Cu8 {
            if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
                lemma_fails_from(b, rule, i + 2, f);
                assert forall|k: int|
                    i <= k < f && #[trigger] b[k] == rule.delim implies quoted_ref(
                    b,
                    rule,
                    k + 1,
                ) is Err by {
                    if k == i + 1 {
                        assert(quoted_ref(b, rule, i + 2) == quoted_ref(b, rule, k + 1));
                    }
                }
            }
        } else if !rule.stops@.contains(b[i]) {
            lemma_fails_from(b, rule, i + 1, f);
        }
    }
}

/// Where an answer of [`quoted_body`] is: the end after the close, or where
/// the string was left unclosed.
pub open spec fn end_or(r: Result<int, int>) -> int {
    match r {
        Ok(e) => e,
        Err(f) => f,
    }
}

/// How far an answer of [`quoted_body`] over `len` bytes read: to the end
/// after the close, or past where the string was left unclosed and the byte
/// after it (a `\`'s next byte), within the text.
pub open spec fn reach(len: int, r: Result<int, int>) -> int {
    match r {
        Ok(e) => e,
        Err(f) => if f + 2 <= len {
            f + 2
        } else {
            len
        },
    }
}

/// No scan from after a delimiter in `lo..hi` closes.
#[verifier::opaque]
pub open spec fn fails(b: Seq<u8>, rule: QuoteRule, lo: int, hi: int) -> bool {
    forall|k: int|
        lo <= k < hi && k < b.len() && #[trigger] b[k] == rule.delim ==> quoted_ref(
            b,
            rule,
            k + 1,
        ) is Err
}

/// Every scan from after a delimiter in `lo..hi` closes at `end`.
#[verifier::opaque]
pub open spec fn closes_at(b: Seq<u8>, rule: QuoteRule, lo: int, hi: int, end: int) -> bool {
    forall|k: int|
        lo <= k < hi && k < b.len() && #[trigger] b[k] == rule.delim ==> quoted_ref(b, rule, k + 1)
            == Ok::<int, int>(end)
}

/// A scan that fails from after the delimiter at `start`, at `f`, fails from
/// every delimiter in `start..f`.
proof fn lemma_fails_record(b: Seq<u8>, rule: QuoteRule, start: int, f: int)
    requires
        rule.wf(),
        !(rule.escape is Doubled),
        0 <= start,
        quoted_ref(b, rule, start + 1) == Result::<int, int>::Err(f),
    ensures
        fails(b, rule, start, f),
{
    lemma_fails_from(b, rule, start + 1, f);
    reveal(fails);
    assert forall|k: int|
        start <= k < f && k < b.len() && #[trigger] b[k] == rule.delim implies quoted_ref(
        b,
        rule,
        k + 1,
    ) is Err by {
        if k != start {
            assert(start + 1 <= k);
        }
    }
}

/// A scan that closes from `i` at `e` closes at `e` from after every
/// delimiter at or after `i` and before the closing one: the scan from `i`
/// escaped that delimiter and went on from the byte after it, as the scan
/// from there does.
pub proof fn lemma_closes_from(b: Seq<u8>, rule: QuoteRule, i: int, e: int)
    requires
        rule.wf(),
        !(rule.escape is Doubled),
        0 <= i,
        quoted_ref(b, rule, i) == Ok::<int, int>(e),
    ensures
        forall|k: int|
            i <= k < e - 1 && #[trigger] b[k] == rule.delim ==> quoted_ref(b, rule, k + 1) == Ok::<
                int,
                int,
            >(e),
    decreases b.len() - i,
{
    if i < b.len() {
        if rule.escape is Backslash && b[i] == 0x5Cu8 {
            if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
                lemma_closes_from(b, rule, i + 2, e);
                assert forall|k: int|
                    i <= k < e - 1 && #[trigger] b[k] == rule.delim implies quoted_ref(
                    b,
                    rule,
                    k + 1,
                ) == Ok::<int, int>(e) by {
                    if k == i + 1 {
                        assert(quoted_ref(b, rule, i + 2) == quoted_ref(b, rule, k + 1));
                    }
                }
            }
        } else if !rule.stops@.contains(b[i]) && !(b[i] == rule.delim && !(rule.escape is Prev && i
            > 0 && b[i - 1] == 0x5Cu8)) {
            lemma_closes_from(b, rule, i + 1, e);
        }
    }
}

/// A scan that closes from after the delimiter at `start`, at `e`, closes at
/// `e` from every delimiter in `start..e - 1`.
proof fn lemma_closes_record(b: Seq<u8>, rule: QuoteRule, start: int, e: int)
    requires
        rule.wf(),
        !(rule.escape is Doubled),
        0 <= start,
        quoted_ref(b, rule, start + 1) == Ok::<int, int>(e),
    ensures
        closes_at(b, rule, start, e - 1, e),
{
    lemma_closes_from(b, rule, start + 1, e);
    reveal(closes_at);
    assert forall|k: int|
        start <= k < e - 1 && k < b.len() && #[trigger] b[k] == rule.delim implies quoted_ref(
        b,
        rule,
        k + 1,
    ) == Ok::<int, int>(e) by {
        if k != start {
            assert(start + 1 <= k);
        }
    }
}

impl Skip {
    /// The bytes read and the front, as `opentide_spec::Work`.
    pub closed spec fn work(self) -> Work {
        Work { reads: self.reads@, front: self.front@ }
    }

    /// Where the last scan's token ended: the next scan starts there or later.
    pub closed spec fn last(self) -> int {
        self.last@
    }

    /// What the memo says of the text `b` is true, and its counts are in step:
    /// every scan from a delimiter in `lo..hi` fails, and every one from a
    /// delimiter in `clo..chi` closes at `cend`, inside the text; the front is
    /// inside the text and no further than the last token's end, or than one
    /// past `hi` or `chi`, so a scan the memo does not answer starts at most
    /// one byte before it (`lemma_not_skipped`).
    pub closed spec fn wf(self, b: Seq<u8>, rule: QuoteRule) -> bool {
        &&& self.lo <= self.hi <= b.len()
        &&& fails(b, rule, self.lo as int, self.hi as int)
        &&& self.clo <= self.chi
        &&& self.clo < self.chi ==> self.chi < self.cend <= b.len()
        &&& closes_at(b, rule, self.clo as int, self.chi as int, self.cend as int)
        &&& self.lo <= self.last@ <= b.len()
        &&& self.clo <= self.last@
        &&& 0 <= self.reads@
        &&& self.spans <= self.front@ <= b.len()
        &&& self.front@ <= self.last@ || self.front@ <= self.hi + 1 || self.front@ <= self.chi + 1
    }

    /// The string whose delimiter is at `start` just closed at `end` through
    /// this memo ([`quote_end`]), so the lexer may decline it.
    pub closed spec fn declinable(self, start: int, end: int) -> bool {
        &&& self.last@ == end
        &&& self.lo <= start
        &&& self.clo <= start
        &&& self.front@ <= end || self.front@ <= self.hi + 1
    }

    /// A true memo's counts: its reads, front and last end are inside the
    /// text.
    pub proof fn lemma_wf(self, b: Seq<u8>, rule: QuoteRule)
        requires
            self.wf(b, rule),
        ensures
            0 <= self.work().reads,
            0 <= self.work().front <= b.len(),
            0 <= self.last() <= b.len(),
    {
    }

    /// The bytes the scans through this memo spanned, as a number: it only
    /// grows ([`quote_end`] ensures so; `decline` and `pass` keep it).
    pub closed spec fn span_count(self) -> int {
        self.spans as int
    }
}

/// A scan the memo does not answer starts at most one byte before what the
/// last scan read: that was no further than the last token's end, or it
/// stopped at `hi` or `chi + 1`, and the scan starts at or past both.
proof fn lemma_not_skipped(m: Skip, b: Seq<u8>, rule: QuoteRule, start: int)
    requires
        m.wf(b, rule),
        0 <= start < b.len(),
        m.last@ <= start,
        !(m.lo <= start < m.hi),
        !(m.clo <= start < m.chi),
    ensures
        m.front@ <= start + 1,
{
}

/// Where the lexer goes on after the scan of the string whose delimiter is
/// at `start`: after the string; or, when it is unclosed, after the delimiter
/// alone (an error), but under [`Escape::Doubled`] where the scan stopped,
/// since the scans from the delimiters inside it are not answered by the one
/// that failed (`resume_at` is `scan_end` for every other rule).
pub open spec fn resume_at(b: Seq<u8>, rule: QuoteRule, start: int, r: Option<usize>) -> int {
    match r {
        Some(e) => e as int,
        None => if rule.escape is Doubled {
            end_or(quoted_ref(b, rule, start + 1))
        } else {
            start + 1
        },
    }
}

} // verus!

impl Default for Skip {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for Skip {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Skip")
            .field("lo", &self.lo)
            .field("hi", &self.hi)
            .field("clo", &self.clo)
            .field("chi", &self.chi)
            .field("cend", &self.cend)
            .field("spans", &self.spans)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Kibana KQL's: `"`, a `\` takes any byte but a line feed.
    fn kuery() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Backslash,
            stops: ByteSet::none(),
            unescaped: ByteSet::none().with(b'\n'),
        }
    }

    /// EQL's `'`: line breaks stop it, a `\` takes any byte but a line feed.
    fn eql_single() -> QuoteRule {
        QuoteRule {
            delim: b'\'',
            escape: Escape::Backslash,
            stops: ByteSet::none().with(b'\n').with(b'\r'),
            unescaped: ByteSet::none().with(b'\n'),
        }
    }

    /// Exabeam's: a NUL stops it, a `\` takes any byte but a NUL.
    fn exabeam() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Backslash,
            stops: ByteSet::none().with(0),
            unescaped: ByteSet::none().with(0),
        }
    }

    /// Falco's: a delimiter right after a `\` does not close, and a NUL stops it.
    fn falco() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Prev,
            stops: ByteSet::none().with(0),
            unescaped: ByteSet::none(),
        }
    }

    /// YAML's single quote (Sigma's): `''` is a quote, a `\` is a byte.
    fn yaml_single() -> QuoteRule {
        QuoteRule {
            delim: b'\'',
            escape: Escape::Doubled,
            stops: ByteSet::none(),
            unescaped: ByteSet::none(),
        }
    }

    /// A doubled delimiter with a stop byte: a line feed leaves the string unclosed.
    fn doubled_stopped() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Doubled,
            stops: ByteSet::none().with(b'\n'),
            unescaped: ByteSet::none(),
        }
    }

    /// LEQL's: no escape.
    fn verbatim() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Verbatim,
            stops: ByteSet::none(),
            unescaped: ByteSet::none(),
        }
    }

    fn rules() -> [QuoteRule; 7] {
        [
            kuery(),
            eql_single(),
            exabeam(),
            falco(),
            yaml_single(),
            doubled_stopped(),
            verbatim(),
        ]
    }

    /// Where a lexer goes on after the scan from `start` answered `got`: after the string, or
    /// after its delimiter alone; under [`Escape::Doubled`] where the scan stopped
    /// (`resume_at`).
    fn resume(text: &str, start: usize, rule: QuoteRule, got: Option<usize>) -> usize {
        match got {
            Some(end) => end,
            None if rule.escape == Escape::Doubled => {
                quoted_body(text.as_bytes(), start + 1, rule).unwrap_err()
            }
            None => start + 1,
        }
    }

    /// The scan of a body from `from`, by characters: what the rule says.
    fn plain(text: &str, from: usize, rule: QuoteRule) -> Option<usize> {
        let mut prev = text.get(..from)?.chars().next_back();
        let mut chars = text.get(from..)?.char_indices();
        while let Some((i, c)) = chars.next() {
            let byte = u8::try_from(c).ok();
            if rule.escape == Escape::Backslash && c == '\\' {
                match chars.next() {
                    Some((_, e)) if u8::try_from(e).is_ok_and(|e| rule.unescaped.contains(e)) => {
                        return None;
                    }
                    None => return None,
                    Some((_, e)) => prev = Some(e),
                }
                continue;
            }
            if byte.is_some_and(|c| rule.stops.contains(c)) {
                return None;
            }
            if rule.escape == Escape::Doubled && byte == Some(rule.delim) {
                // A delimiter right followed by another is one character of the body.
                match chars.clone().next() {
                    Some((_, next)) if byte == u8::try_from(next).ok() => {
                        chars.next();
                        prev = Some(next);
                        continue;
                    }
                    _ => return Some(from + i + 1),
                }
            }
            if byte == Some(rule.delim) && (rule.escape != Escape::Prev || prev != Some('\\')) {
                return Some(from + i + 1);
            }
            prev = Some(c);
        }
        None
    }

    /// Every string of up to `max` of these pieces.
    fn small_strings(alphabet: &[&str], max: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..max {
            layer = layer
                .iter()
                .flat_map(|s| alphabet.iter().map(move |a| format!("{s}{a}")))
                .collect();
            all.extend(layer.iter().cloned());
        }
        all
    }

    #[test]
    fn a_byte_set_holds_what_it_was_given() {
        let set = ByteSet::none().with(b'\n').with(0).with(127);
        for c in 0..=255u8 {
            assert_eq!(set.contains(c), matches!(c, b'\n' | 0 | 127), "{c}");
            assert!(!ByteSet::none().contains(c));
        }
    }

    #[test]
    fn the_byte_scan_reads_what_the_character_scan_reads() {
        let alphabet = ["\"", "'", "\\", "\n", "\r", "\0", "a", "é"];
        for rule in rules() {
            for text in small_strings(&alphabet, 5) {
                for from in (0..=text.len()).filter(|i| text.is_char_boundary(*i)) {
                    let byte = quoted_body(text.as_bytes(), from, rule);
                    assert_eq!(
                        byte.ok(),
                        plain(&text, from, rule),
                        "{rule:?} {text:?} from {from}"
                    );
                }
            }
        }
    }

    /// What a failing assertion prints of a lexer's memo: its spans and the
    /// scan's bounds, not an empty string.
    #[test]
    fn the_memo_prints_what_it_holds() {
        assert_eq!(
            format!("{:?}", Skip::new()),
            "Skip { lo: 0, hi: 0, clo: 0, chi: 0, cend: 0, spans: 0, .. }"
        );
        let rule = rules().into_iter().next().unwrap();
        let text = format!("{0}ab{0}", rule.delim as char);
        let mut memo = Skip::new();
        assert!(quote_end(&text, 0, rule, &mut memo).is_some());
        let shown = format!("{memo:?}");
        assert!(shown.starts_with("Skip { lo: "), "{shown}");
        assert!(shown.ends_with(", .. }"), "{shown}");
        assert_ne!(shown, format!("{:?}", Skip::new()));
    }

    #[test]
    fn the_memo_answers_as_the_scan_without_it_does() {
        let alphabet = ["\"", "'", "\\", "\n", "\0", "a", "é"];
        for rule in rules() {
            for text in small_strings(&alphabet, 6) {
                // A lexer that scans from each delimiter in turn, with one
                // memo, going on after each string it closes.
                let mut memo = Skip::new();
                let mut last = 0;
                for start in (0..text.len()).filter(|i| text.as_bytes()[*i] == rule.delim) {
                    if start < last {
                        continue;
                    }
                    let got = quote_end(&text, start, rule, &mut memo);
                    assert_eq!(
                        got,
                        quoted_body(text.as_bytes(), start + 1, rule).ok(),
                        "{rule:?} {text:?} from {start}"
                    );
                    last = resume(&text, start, rule, got);
                }
                assert!(memo.spans() <= text.len(), "{rule:?} {text:?}");
            }
        }
    }

    /// SPL's `'` in a search: a string a word continues is declined, and the
    /// lexer goes on after its opening quote, scanning again from the quotes
    /// inside it. The memo answers those as the scan without it does.
    #[test]
    fn a_declined_string_answers_its_quotes_as_the_scan_does() {
        let rule = eql_single();
        let alphabet = ["'", "\\", "\\'", "a", "\n", " "];
        for text in small_strings(&alphabet, 7) {
            let mut memo = Skip::new();
            let mut last = 0;
            for start in (0..text.len()).filter(|i| text.as_bytes()[*i] == b'\'') {
                if start < last {
                    continue;
                }
                let got = quote_end(&text, start, rule, &mut memo);
                let want = quoted_body(text.as_bytes(), start + 1, rule);
                assert_eq!(got, want.ok(), "{text:?} from {start}");
                // Decline every string followed by a letter, as a word continues it.
                last = match got {
                    Some(end) if text.as_bytes().get(end) == Some(&b'a') => {
                        memo.decline(start, end);
                        start + 1
                    }
                    Some(end) => end,
                    None => start + 1,
                };
            }
            assert!(memo.spans() <= text.len(), "{text:?}");
        }
    }

    /// A pair of delimiters is one byte of the body, and a failed scan says nothing of the
    /// delimiters inside it: `'a''b` is unclosed from its first delimiter and closed from its
    /// third.
    #[test]
    fn a_failed_doubled_scan_answers_nothing_of_the_quotes_inside_it() {
        let rule = yaml_single();
        let text = "'a''b";
        let mut memo = Skip::new();
        assert_eq!(quote_end(text, 0, rule, &mut memo), None);
        assert_eq!(quote_end(text, 2, rule, &mut memo), Some(4));
        // Nothing but the first scan's own text was read once.
        assert_eq!(memo.spans(), 4 + 1);
        assert_eq!(quote_end("'it''s'", 0, rule, &mut Skip::new()), Some(7));
        // A backslash is a byte of the body: `'C:\'` is a whole string.
        assert_eq!(quote_end("'C:\\'", 0, rule, &mut Skip::new()), Some(5));
        // A run of delimiters: pairs, then the one that closes.
        for (run, end) in [
            (1, Some(2)),
            (2, None),
            (3, Some(4)),
            (4, None),
            (5, Some(6)),
        ] {
            let text = format!("'{}", "'".repeat(run));
            assert_eq!(quote_end(&text, 0, rule, &mut Skip::new()), end, "{text}");
        }
    }

    #[test]
    fn an_unclosed_run_of_escaped_quotes_is_read_once() {
        let n = 100_000;
        for (rule, text) in [
            (kuery(), format!("\"{}", "\\\"".repeat(n))),
            (falco(), format!("\"{}", "\\\"".repeat(n))),
            (exabeam(), format!("\"{}\0", "\\\"".repeat(n))),
            (yaml_single(), format!("'{}", "''".repeat(n))),
            (doubled_stopped(), format!("\"{}\n", "\"\"".repeat(n))),
        ] {
            let mut memo = Skip::new();
            let mut start = 0;
            while start < text.len() {
                if text.as_bytes()[start] == rule.delim {
                    let got = quote_end(&text, start, rule, &mut memo);
                    start = resume(&text, start, rule, got);
                } else {
                    start += 1;
                }
            }
            assert!(memo.spans() <= text.len(), "{rule:?}: {}", memo.spans());
        }
    }
}
