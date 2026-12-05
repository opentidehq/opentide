//! The Exabeam Query Language's lexers: the scanners the grammar reads its
//! tokens with, and the context-free pieces of the text it does not read.
//!
//! Where a token ends depends on what the grammar expects there, as the
//! reference checker reads it: `abc*` is one free-text word, `abc` then `*` a
//! column and a star; `a-b` is a field before an operator, `a` then free text
//! elsewhere. So the grammar ([`crate::parser`]) asks a scanner below for the
//! token it expects at its cursor ([`string_end`], [`ident_end`],
//! [`bare_end`], ...), the reference checker's own reading of each.
//!
//! The text after the first error, and a query that starts with `/`, are cut
//! into context-free pieces ([`lex`]): letters, digits, closed strings and
//! each punctuation character, a run of letters cut after every keyword it
//! starts with. The highlighting still reads their strings and punctuation.

use logos::Logos;
use opentide_parse::Lexeme;
use opentide_parse::push_lexeme;
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_tiles_push, lexeme_span, tiled, tiles};
use opentide_spec::Work;
#[cfg(verus_keep_ghost)]
use opentide_spec::{chain_paid, lemma_ascii_char, lemma_chain_bound, no_work, paid};
#[cfg(test)]
use rowan::{TextRange, TextSize};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary};

use crate::syntax::SyntaxKind;
use SyntaxKind as K;

/// The pieces. Whitespace is the grammar's `extras` (`\s`, which its
/// generator reads as ASCII whitespace). No regex repeats a group: a class
/// repeated is a loop, a group repeated recurses per repetition (see the
/// crate's `tests/long_runs.rs`).
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Quotes)]
enum Piece {
    #[regex(r"[ \t\n\x0b\x0c\r]+")]
    Whitespace,
    #[token("\"", |lex| quoted(lex, b'"'))]
    #[token("'", |lex| quoted(lex, b'\''))]
    String,
    #[regex(r"[A-Za-z_]+")]
    Letters,
    #[regex(r"[0-9]+")]
    Digits,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBracket,
    #[token("]")]
    RBracket,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
    #[token(",")]
    Comma,
    #[token("|")]
    Pipe,
    #[token(":")]
    Colon,
    #[token("=")]
    Eq,
    #[token("<")]
    Lt,
    #[token(">")]
    Gt,
    #[token("!")]
    Bang,
    #[token(".")]
    Dot,
    #[token("*")]
    Star,
    #[token("-")]
    Minus,
    #[token("+")]
    Plus,
    /// One character: a run of non-ASCII ones would be a repeated group of
    /// UTF-8 sequences.
    #[regex("[^ \t\n\x0b\x0c\r\"'A-Za-z_0-9()\\[\\]{},|:=<>!.*+\\-]")]
    Other,
}

verus! {

/// The grammar's keywords, upper case; they match in any case.
pub(crate) const KEYWORDS: [&str; 16] = [
    "FOREACH", "SELECT", "DISTINCT", "AS", "FROM", "WHERE", "GROUP-BY", "ORDER-BY", "ASC", "DESC",
    "LIMIT", "OR", "AND", "NOT", "IN", "TO",
];

// The quote scan and its memo are proved with Verus (#2639,
// `.agents/skills/verus/SKILL.md`), over the lexer's text as bytes: the scan
// with the memo answers as the scan without it (`ex_step`), for every memo
// `memo_ok` holds of, and leaves a memo it holds of. logos is modelled at the
// edge: the callback hands the kernel the text, the offset after the opening
// quote and the memo, and bumps by what it returns. The delimiters, the NUL
// and the backslash are ASCII, which never occurs inside a longer character,
// so a byte at a time reads what a character at a time did.
//
// The work bound (#2711): every byte the lexer's scans read is counted in a
// ghost `Work` (`opentide_spec`), the quote scans' in `Quotes`, the keyword
// cuts' in `Keywords`, and each scan is `paid` by the token it cuts and the
// front of its memo. Over a whole text, `lex_reads_linear`: at most `work_c`
// reads per byte.

/// The bytes a quote scan reads per byte of its token, past what its memo's
/// front pays for.
pub open spec fn quote_k() -> int {
    1
}

/// The quote scans' fronts: one memo per delimiter, each within the text.
pub open spec fn quote_f() -> int {
    2
}

/// The bytes the keyword cuts read per byte of a run of letters: a window of
/// `KEYWORD_WINDOW` bytes at each start of a piece, and a run's pieces start
/// at different bytes of it.
pub open spec fn keyword_k() -> int {
    8
}

/// The bytes a lex reads per byte of its text, all scans counted: the quote
/// scans' `quote_k + quote_f`, and the keyword cuts' `keyword_k`.
pub open spec fn work_c() -> int {
    quote_k() + quote_f() + keyword_k()
}

/// The reference scan of a quoted string, from `i`, with no memo: a delimiter
/// closes it (`(true, its index)`); a NUL ends no string, nor does the end of
/// the text (`(false, where it stopped)`); a backslash takes the next
/// character, whatever it is but a NUL, so the scan goes on two bytes
/// further (skipping one byte lands inside a longer character, and a
/// continuation byte is never a delimiter).
pub open spec fn ex_step(b: Seq<u8>, d: u8, i: int) -> (bool, int)
    decreases if 0 <= i < b.len() { b.len() - i + 1 } else { 0 },
{
    if i < 0 || i >= b.len() {
        (false, b.len() as int)
    } else if b[i] == d {
        (true, i)
    } else if b[i] == 0u8 {
        (false, i)
    } else if b[i] == 0x5Cu8 && !(i + 1 < b.len() && b[i + 1] == 0u8) {
        ex_step(b, d, i + 2)
    } else {
        ex_step(b, d, i + 1)
    }
}

/// What the memo `(from, stop)` says of the text `b`: `from` and `stop` are
/// counts of bytes left to the end, and every scan that starts after a `d`
/// within the last `from` bytes and before the stop (`stop` bytes from the
/// end) stops there without a close: a quote byte the failed scan passed was
/// an escaped one, after which it was in the state a fresh scan starts in.
/// Lengths to the end: they mean the same whichever text the lexer was started on
/// (`opentide_parse::lex` now resumes over the same source after an error).
pub open spec fn memo_ok(b: Seq<u8>, d: u8, from: usize, stop: usize) -> bool {
    forall|k: int|
        1 <= k <= b.len() && b.len() - k <= from && b.len() - k > stop && #[trigger] b[k - 1] == d
            ==> ex_step(b, d, k) == (false, b.len() - stop)
}

/// A scan that stops at `s` from `m` and passes a quote byte before `s` stops
/// there from the byte after it: the byte was skipped by an escape (a visited
/// one would have closed it), which lands on the next.
proof fn lemma_stop_from(b: Seq<u8>, d: u8, m: int, k: int)
    requires
        0 <= m <= k,
        1 <= k,
        k <= b.len(),
        b[k - 1] == d,
        ex_step(b, d, m).0 == false,
        k < ex_step(b, d, m).1,
        d != 0u8,
        d != 0x5Cu8,
    ensures
        ex_step(b, d, k) == ex_step(b, d, m),
    decreases k - m,
{
    if m < k {
        // `m < k <= len`: so `m` is inside the text, and it did not close.
        assert(m < b.len());
        if b[m] == 0x5Cu8 && !(m + 1 < b.len() && b[m + 1] == 0u8) {
            // Two bytes on; `m + 1` is `k - 1` only if `b[m + 1] == d`.
            if m + 1 == k {
                // `b[k - 1]` is the delimiter and the backslash is at `m == k - 2`... no:
                // here `m + 1 == k`, so `b[k - 1] == b[m]` is a backslash, not `d`.
                assert(false);
            }
            lemma_stop_from(b, d, m + 2, k);
        } else {
            lemma_stop_from(b, d, m + 1, k);
        }
    }
}

/// What a scan answers: where the string ends (after its closing delimiter),
/// how many bytes it read, and the memo after it.
pub struct Scan {
    /// The index after the closing delimiter, or none.
    pub end: Option<usize>,
    /// The bytes the scan read.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "the proof reads it, a build does not")
    )]
    pub reads: Ghost<int>,
    /// The memo's `from` after the scan.
    pub from: usize,
    /// The memo's `stop` after the scan.
    pub stop: usize,
}

/// Whether the memo covers a scan from `m`.
pub open spec fn covered(len: int, m: int, from: usize, stop: usize) -> bool {
    len - m <= from && len - m > stop
}

/// The scan of the string whose body starts at `m`, after its opening `d` (a
/// quote), in the lexer's text, through the memo `(from, stop)`. Unclosed, it
/// reads to where it stopped once and remembers where from and to; a scan
/// from a quote inside that range reaches the same stop, and fails. So
/// `\"\"\"…` without a closing quote, an error at each quote, is read once
/// rather than once per quote. It reads each byte up to where it stopped
/// once: up to the closing quote, or up to and with the NUL that stopped it.
pub fn quote_end(text: &str, m: usize, d: u8, from: usize, stop: usize) -> (r: Scan)
    requires
        1 <= m <= text.spec_bytes().len(),
        text.spec_bytes()[m as int - 1] == d,
        d == 0x22u8 || d == 0x27u8,
        memo_ok(text.spec_bytes(), d, from, stop),
    ensures
        memo_ok(text.spec_bytes(), d, r.from, r.stop),
        r.end matches Some(e) ==> ex_step(text.spec_bytes(), d, m as int) == (true, e as int - 1)
            && m < e <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), e as int)
            && 0 <= r.reads@ <= e - m && r.from == from && r.stop == stop,
        r.end is None ==> ex_step(text.spec_bytes(), d, m as int).0 == false,
        // The memo covers no scan that closes a string.
        r.end is Some ==> !covered(text.spec_bytes().len() as int, m as int, from, stop),
        r.end is None && !covered(text.spec_bytes().len() as int, m as int, from, stop) ==> m
            <= ex_step(text.spec_bytes(), d, m as int).1 <= text.spec_bytes().len(),
        r.end is None ==> if covered(text.spec_bytes().len() as int, m as int, from, stop) {
            r.reads@ == 0 && r.from == from && r.stop == stop
        } else {
            &&& 0 <= r.reads@
            &&& r.reads@ <= ex_step(text.spec_bytes(), d, m as int).1 + 1 - m
            &&& r.reads@ <= text.spec_bytes().len() - m
            &&& r.from == text.spec_bytes().len() - m
            &&& r.stop == text.spec_bytes().len() - ex_step(text.spec_bytes(), d, m as int).1
        },
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= from && len - m > stop {
        proof {
            assert(b@[m as int - 1] == d);
        }
        return Scan { end: None, reads: Ghost(0), from, stop };
    }
    let mut i = m;
    let mut at = len;
    let ghost mut reads: int = 0;
    while i < len
        invariant_except_break
            at == len,
            reads <= i - m,
        invariant
            m <= i <= len,
            0 <= reads,
            len == b@.len(),
            b@ == text.spec_bytes(),
            d == 0x22u8 || d == 0x27u8,
            memo_ok(b@, d, from, stop),
            ex_step(b@, d, i as int) == ex_step(b@, d, m as int),
            1 <= m,
            b@[m as int - 1] == d,
        ensures
            m <= at <= len,
            ex_step(b@, d, m as int) == (false, at as int),
            0 <= reads,
            reads <= at + 1 - m,
            reads <= len - m,
        decreases len - i,
    {
        let byte = b[i];
        count_reads(1);
        proof {
            reads = reads + 1;
        }
        if byte == d {
            proof {
                encode_utf8_valid_utf8(text@);
                assert(b@[i as int] == d);
                assert(b@[i as int] < 0x80u8);
                lemma_ascii_char(b@, i as int);
            }
            return Scan { end: Some(i + 1), reads: Ghost(reads), from, stop };
        }
        if byte == 0 {
            at = i;
            break;
        }
        if byte == b'\\' {
            if i + 1 < len {
                let next = b[i + 1];
                count_reads(1);
                proof {
                    reads = reads + 1;
                }
                if next == 0 {
                    // A backslash takes no NUL: the scan stops at it.
                    proof {
                        assert(ex_step(b@, d, i as int) == ex_step(b@, d, i as int + 1));
                    }
                    at = i + 1;
                    break;
                }
                proof {
                    assert(ex_step(b@, d, i as int) == ex_step(b@, d, i as int + 2));
                }
                i += 2;
            } else {
                // Past the end, the scan stops at the end: where `i + 2` would.
                proof {
                    assert(ex_step(b@, d, i as int) == ex_step(b@, d, i as int + 2));
                    assert(ex_step(b@, d, i as int + 2) == (false, len as int));
                    assert(ex_step(b@, d, len as int) == (false, len as int));
                }
                i = len;
            }
        } else {
            proof {
                assert(ex_step(b@, d, i as int) == ex_step(b@, d, i as int + 1));
            }
            i += 1;
        }
    }
    proof {
        // The scan stopped at `at`.
        assert forall|k: int|
            1 <= k <= b@.len() && b@.len() - k <= (len - m) as usize && b@.len() - k > (len
                - at) as usize && #[trigger] b@[k - 1] == d implies ex_step(b@, d, k) == (
            false,
            b@.len() - (len - at) as usize,
        ) by {
            lemma_stop_from(b@, d, m as int, k);
        }
    }
    Scan { end: None, reads: Ghost(reads), from: len - m, stop: len - at }
}

/// One delimiter's memo `(from, stop)` and its front, the byte after the
/// furthest one its scans read, against the text `b` and `last`, where the
/// last scan of either delimiter started: the front is at most one past
/// `last`, or the memo's last failed scan started at or before `last` and
/// the front is at most one past where it stopped. Either way a scan from
/// `last` or later that the memo does not cover starts at most a byte before
/// the front, so what it reads moves the front.
pub open spec fn slot_ok(b: Seq<u8>, d: u8, memo: (usize, usize), front: int, last: int) -> bool {
    &&& memo_ok(b, d, memo.0, memo.1)
    &&& 0 <= front <= b.len()
    &&& front <= last + 1 || (b.len() - memo.0 <= last && front <= b.len() - memo.1 + 1)
}

/// The quote scans' memos, one per delimiter (`"`, `'`), as `(from, stop)`:
/// the last scan that found no closing quote (`quote_end`, `memo_ok`), the
/// bytes left after its opening quote, and where it stopped (bytes left; `0`
/// at the end of the text). They are the lexer's `extras`, which
/// `opentide_parse::lex` keeps over an error, and the work their scans did.
pub struct Quotes {
    double: (usize, usize),
    single: (usize, usize),
    work: Ghost<Work>,
    fronts: Ghost<(int, int)>,
    last: Ghost<int>,
}

impl Quotes {
    /// The work the quote scans did: the bytes they read, and the sum of
    /// the two memos' fronts.
    pub closed spec fn work(self) -> Work {
        self.work@
    }

    /// Where the last scan started (after its quote).
    pub closed spec fn last(self) -> int {
        self.last@
    }

    /// The memos hold of the text `b`, and the work is theirs.
    pub closed spec fn inv(self, b: Seq<u8>) -> bool {
        &&& slot_ok(b, 0x22u8, self.double, self.fronts@.0, self.last@)
        &&& slot_ok(b, 0x27u8, self.single, self.fronts@.1, self.last@)
        &&& self.work@.front == self.fronts@.0 + self.fronts@.1
        &&& 0 <= self.work@.reads
        &&& 0 <= self.last@
    }

    /// No scan made: it holds of every text.
    pub fn new() -> (r: Self)
        ensures
            r.work() == no_work(),
            r.last() == 0,
            forall|b: Seq<u8>| #[trigger] r.inv(b),
    {
        Quotes {
            double: (0, 0),
            single: (0, 0),
            work: Ghost(no_work()),
            fronts: Ghost((0, 0)),
            last: Ghost(0),
        }
    }

    /// The scan of the string whose body starts at `m`, after its opening
    /// `d`, through the delimiter's memo (`quote_end`), and the memo after it.
    /// It is paid for (`quote_k`): the string it closes, or the quote alone
    /// when it closes none (logos cuts the quote, one byte, as an error), and
    /// what the memo's front moved. The scans come in order (`last`), as logos
    /// runs them over a lex (`opentide_parse::lemma_tiles_ordered`).
    pub fn scan(&mut self, text: &str, m: usize, d: u8) -> (end: Option<usize>)
        requires
            1 <= m <= text.spec_bytes().len(),
            text.spec_bytes()[m as int - 1] == d,
            d == 0x22u8 || d == 0x27u8,
            old(self).inv(text.spec_bytes()),
            old(self).last() <= m,
        ensures
            final(self).inv(text.spec_bytes()),
            final(self).last() == m,
            paid(
                quote_k(),
                old(self).work(),
                final(self).work(),
                m - 1,
                match end {
                    Some(e) => e as int,
                    None => m as int,
                },
            ),
            0 <= final(self).work().front <= quote_f() * text.spec_bytes().len(),
            end matches Some(e) ==> ex_step(text.spec_bytes(), d, m as int) == (true, e as int - 1)
                && m < e <= text.spec_bytes().len() && is_char_boundary(
                text.spec_bytes(),
                e as int,
            ),
            end is None ==> ex_step(text.spec_bytes(), d, m as int).0 == false,
    {
        let ghost b = text.spec_bytes();
        let ghost len = b.len() as int;
        let double = d == b'"';
        let (from, stop) = if double {
            self.double
        } else {
            self.single
        };
        let scan = quote_end(text, m, d, from, stop);
        let ghost f_old: int = if double {
            self.fronts@.0
        } else {
            self.fronts@.1
        };
        let ghost fresh = scan.end is None && !covered(len, m as int, from, stop);
        let ghost f_new: int = if fresh {
            if ex_step(b, d, m as int).1 + 1 <= len {
                ex_step(b, d, m as int).1 + 1
            } else {
                len
            }
        } else {
            f_old
        };
        proof {
            // A scan the memo does not cover starts past where its last
            // failed scan stopped, or the front is no further than `last`.
            if !covered(len, m as int, from, stop) {
                assert(f_old <= m + 1);
            }
        }
        let ghost w = self.work@;
        self.work = Ghost(Work { reads: w.reads + scan.reads@, front: w.front - f_old + f_new });
        if double {
            self.double = (scan.from, scan.stop);
            self.fronts = Ghost((f_new, self.fronts@.1));
        } else {
            self.single = (scan.from, scan.stop);
            self.fronts = Ghost((self.fronts@.0, f_new));
        }
        self.last = Ghost(m as int);
        scan.end
    }
}

/// The longest keyword's length (`DISTINCT`, `GROUP-BY`, `ORDER-BY`): the
/// bytes of the text a start of a piece reads, into a window the keywords
/// are matched against.
pub const KEYWORD_WINDOW: usize = 8;

/// `c` in lower case, as `u8::to_ascii_lowercase`.
#[expect(clippy::manual_range_contains, reason = "Verus has no specification of `contains`")]
fn lower(c: u8) -> u8 {
    if 0x41u8 <= c && c <= 0x5Au8 {
        c + 32
    } else {
        c
    }
}

/// The `n` bytes from `p` (at most `KEYWORD_WINDOW`, fewer at the end of the
/// text), read once each.
fn window(b: &[u8], p: usize) -> (r: ([u8; 8], usize))
    requires
        p <= b@.len(),
    ensures
        r.1 <= KEYWORD_WINDOW,
        p + r.1 <= b@.len(),
        forall|t: int| 0 <= t < r.1 ==> #[trigger] r.0@[t] == b@[p + t],
{
    let mut w = [0u8; 8];
    let mut n: usize = 0;
    while n < KEYWORD_WINDOW && n < b.len() - p
        invariant
            n <= KEYWORD_WINDOW,
            p + n <= b@.len(),
            forall|t: int| 0 <= t < n ==> #[trigger] w@[t] == b@[p + t],
        decreases KEYWORD_WINDOW - n,
    {
        w[n] = b[p + n];
        n += 1;
    }
    count_reads(n);
    (w, n)
}

/// Counts `n` bytes a scan read, where the ghost `reads` counts them: the
/// tests' runtime work count (`READS`), nothing in a build. Claims nothing.
#[verifier::external_body]
fn count_reads(n: usize) {
    #[cfg(test)]
    READS.with(|r| r.set(r.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

/// The length of `keyword` when the window's `n` bytes start with it, in
/// any case, as `<[u8]>::eq_ignore_ascii_case` on as many bytes as it has.
/// The match ends on an ASCII byte of the window: always so of a keyword,
/// which is ASCII and not empty, and checked, so the cut after it is a char
/// boundary whatever the keywords are.
fn keyword_at(w: [u8; 8], n: usize, keyword: &[u8]) -> (r: Option<usize>)
    requires
        n <= KEYWORD_WINDOW,
    ensures
        r matches Some(l) ==> 0 < l <= n && w@[l - 1] < 0x80u8,
{
    let len = keyword.len();
    if len > n || len == 0 || w[len - 1] >= 0x80 {
        return None;
    }
    let mut t: usize = 0;
    while t < keyword.len()
        invariant
            t <= keyword@.len() <= n <= KEYWORD_WINDOW,
        decreases keyword@.len() - t,
    {
        if lower(w[t]) != lower(keyword[t]) {
            return None;
        }
        t += 1;
    }
    Some(len)
}

/// Whether `cuts` holds `c`.
fn holds(cuts: &[usize], c: usize) -> bool {
    let mut q: usize = 0;
    while q < cuts.len()
        invariant
            q <= cuts@.len(),
        decreases cuts@.len() - q,
    {
        if cuts[q] == c {
            return true;
        }
        q += 1;
    }
    false
}

/// The keyword cuts over a lex's pieces (`cut_after_keywords`): the cuts a
/// keyword that runs over a `-` (`GROUP-BY`) makes past the run of letters
/// it starts in, for a later run, and the work the cuts did.
pub struct Keywords {
    pending: Vec<usize>,
    work: Ghost<Work>,
}

impl Keywords {
    /// The work the cuts did: the bytes they read (no memo: no front).
    pub closed spec fn work(self) -> Work {
        self.work@
    }

    /// Every pending cut is a char boundary of the text `b`.
    pub closed spec fn pending_ok(self, b: Seq<u8>) -> bool {
        forall|k: int|
            0 <= k < self.pending@.len() ==> is_char_boundary(b, #[trigger] self.pending@[k] as int)
    }

    /// No run cut yet.
    pub fn new() -> (r: Self)
        ensures
            r.work() == no_work(),
            forall|b: Seq<u8>| #[trigger] r.pending_ok(b),
    {
        Keywords { pending: Vec::new(), work: Ghost(no_work()) }
    }

    /// The cuts of the run of letters `start..end` of the text `b`, one mark
    /// per byte of it: the run's start, the pending cuts inside it, and the
    /// end of every keyword that starts at a cut (each start of a piece, in
    /// order, so each once). A keyword that ends past the run is a pending
    /// cut for a later run. It reads `KEYWORD_WINDOW` bytes at most at each
    /// cut, so `keyword_k` per byte of the run (`paid`, with no front).
    /// Each cut it marks past the run's start is a char boundary: a
    /// keyword ends with an ASCII byte.
    #[expect(
        clippy::too_many_lines,
        reason = "the loops' invariants restate the same facts; the code is 50 lines"
    )]
    pub fn cuts(&mut self, text: &str, start: usize, end: usize) -> (marks: Vec<bool>)
        requires
            old(self).pending_ok(text.spec_bytes()),
        ensures
            final(self).pending_ok(text.spec_bytes()),
            start < end <= text.spec_bytes().len() ==> marks@.len() == end - start && marks@[0],
            !(start < end <= text.spec_bytes().len()) ==> marks@.len() == 0,
            forall|i: int|
                0 < i < marks@.len() && #[trigger] marks@[i] ==> is_char_boundary(
                    text.spec_bytes(),
                    start + i,
                ),
            paid(
                keyword_k(),
                old(self).work(),
                final(self).work(),
                start as int,
                if start < end {
                    end as int
                } else {
                    start as int
                },
            ),
            final(self).work().front == old(self).work().front,
    {
        let b = text.as_bytes();
        let blen = b.len();
        proof {
            encode_utf8_valid_utf8(text@);
        }
        if !(start < end && end <= blen) {
            return Vec::new();
        }
        let mut marks: Vec<bool> = Vec::new();
        while marks.len() < end - start
            invariant
                marks@.len() <= end - start,
                forall|i: int| 0 <= i < marks@.len() ==> !#[trigger] marks@[i],
            decreases end - start - marks@.len(),
        {
            marks.push(false);
        }
        marks.set(0, true);
        proof {
            assert forall|i: int| 0 < i < marks@.len() && #[trigger] marks@[i] implies is_char_boundary(
                b@,
                start + i,
            ) by {}
        }
        // The pending cuts past the run's start stay pending; those inside
        // it are cuts of it.
        let mut kept: Vec<usize> = Vec::new();
        let mut index: usize = 0;
        while index < self.pending.len()
            invariant
                start < end <= b@.len(),
                marks@.len() == end - start,
                marks@[0],
                self.work@ == old(self).work@,
                self.pending@ == old(self).pending@,
                old(self).pending_ok(b@),
                forall|k: int| 0 <= k < kept@.len() ==> is_char_boundary(b@, #[trigger] kept@[k] as int),
                b@ == text.spec_bytes(),
                vstd::utf8::valid_utf8(b@),
                forall|i: int|
                    0 < i < marks@.len() && #[trigger] marks@[i] ==> is_char_boundary(b@, start + i),
            decreases self.pending@.len() - index,
        {
            let c = self.pending[index];
            proof {
                assert(is_char_boundary(b@, old(self).pending@[index as int] as int));
            }
            if c > start {
                kept.push(c);
                if c < end {
                    marks.set(c - start, true);
                }
            }
            index += 1;
        }
        self.pending = kept;
        let mut p = start;
        let ghost mut reads: int = 0;
        while p < end
            invariant
                start <= p <= end <= b@.len(),
                marks@.len() == end - start,
                marks@[0],
                0 <= reads <= keyword_k() * (p - start),
                self.work@ == old(self).work@,
                blen == b@.len(),
                self.pending_ok(b@),
                b@ == text.spec_bytes(),
                vstd::utf8::valid_utf8(b@),
                forall|i: int|
                    0 < i < marks@.len() && #[trigger] marks@[i] ==> is_char_boundary(b@, start + i),
            decreases end - p,
        {
            if marks[p - start] {
                let read = window(b, p);
                let window_bytes = read.0;
                let n = read.1;
                proof {
                    reads = reads + n;
                }
                let mut j: usize = 0;
                while j < 16
                    invariant
                        start <= p < end <= b@.len(),
                        marks@.len() == end - start,
                        marks@[0],
                        n <= KEYWORD_WINDOW,
                        p + n <= b@.len(),
                        blen == b@.len(),
                        self.work@ == old(self).work@,
                        forall|t: int| 0 <= t < n ==> #[trigger] window_bytes@[t] == b@[p + t],
                        self.pending_ok(b@),
                        b@ == text.spec_bytes(),
                        vstd::utf8::valid_utf8(b@),
                        forall|i: int|
                            0 < i < marks@.len() && #[trigger] marks@[i] ==> is_char_boundary(
                                b@,
                                start + i,
                            ),
                    decreases 16 - j,
                {
                    let keyword = KEYWORDS[j].as_bytes();
                    if let Some(length) = keyword_at(window_bytes, n, keyword) {
                        // The byte before the cut is ASCII, so the cut is a
                        // char boundary.
                        proof {
                            assert(length <= n);
                            assert(p + n <= blen);
                            assert(b@[p + length - 1] == window_bytes@[length - 1]);
                            lemma_ascii_char(b@, p + length - 1);
                        }
                        let cut = p + length;
                        if cut < end {
                            marks.set(cut - start, true);
                        } else if cut > end && !holds(self.pending.as_slice(), cut) {
                            self.pending.push(cut);
                        }
                    }
                    j += 1;
                }
            }
            p += 1;
        }
        let ghost w = self.work@;
        self.work = Ghost(Work { reads: w.reads + reads, front: w.front });
        marks
    }
}

/// The work bound of a lex (#2711), the logos half with the proved half:
/// the quote scans over the text logos lexes (`n` bytes; `lex_bom` lexes the
/// whole text, a byte-order mark as the first token), each paid for as
/// `Quotes::scan` ensures, read at most `quote_k + quote_f` = 3 bytes per
/// byte; with the keyword cuts' `cut_reads`, which `lex_reading` ensures are
/// at most `keyword_k` = 8 per byte, a lex reads at most `work_c` = 11 per
/// byte of its text. The premise `chain_paid` is the driver model, trusted:
/// logos runs a callback once, at its token's start, the tokens in order and
/// tiling the text. A scan that fails is paid by its one-byte token, the
/// quote (`end = start + 1`): logos makes the quote an error and
/// `opentide_parse::lex_tokens` resumes one character on, re-reading what
/// the DFA had consumed past it (nothing: the quote is the whole match). A
/// token without a scan reads nothing past logos's own matching, and every
/// regex of `Piece` looks at most one byte past its token (a run of one
/// class of bytes ends at the first byte outside it; every other token is
/// one character), so no match falls back over a long prefix.
pub proof fn lex_reads_linear(
    n: int,
    ends: Seq<int>,
    works: Seq<Work>,
    cut_reads: int,
)
    requires
        0 <= n,
        chain_paid(quote_k(), quote_f(), n, ends, works),
        ends.len() == 0 ==> n == 0,
        ends.len() > 0 ==> ends.last() == n,
        cut_reads <= keyword_k() * n,
    ensures
        works.last().reads <= (quote_k() + quote_f()) * n,
        works.last().reads + cut_reads <= work_c() * n,
{
    lemma_chain_bound(quote_k(), quote_f(), n, ends, works);
}

} // verus!

impl Default for Quotes {
    fn default() -> Self {
        Self::new()
    }
}

/// The rest of a quoted string after its opening `delimiter`: the verified
/// kernel `Quotes::scan` over the lexer's text, on the lexer's memo. logos
/// is the edge: it gives the text and where the opening quote ended, and moves
/// on by what this bumps. Unclosed, the quote alone is an error.
fn quoted(lex: &mut logos::Lexer<'_, Piece>, delimiter: u8) -> bool {
    let text = lex.source();
    let after = text.len() - lex.remainder().len();
    match lex.extras.scan(text, after, delimiter) {
        Some(end) => {
            lex.bump(end - after);
            true
        }
        None => false,
    }
}

#[cfg(test)]
thread_local! {
    /// The bytes the scans read on this thread, as `count_reads` counts them
    /// where the ghost `reads` does: the tests' runtime work count.
    static READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

verus! {

// The logos piece, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExPiece(Piece);

/// The kind of a piece, or of logos's error. Claims nothing: the kind does
/// not move a lexeme's span.
#[verifier::external_body]
fn piece_kind(piece: Result<Piece, ()>) -> rowan::SyntaxKind {
    match piece {
        Ok(Piece::Whitespace) => K::Whitespace,
        Ok(Piece::String) => K::String,
        Ok(Piece::Letters) => K::Letters,
        Ok(Piece::Digits) => K::Digits,
        Ok(Piece::LParen) => K::LParen,
        Ok(Piece::RParen) => K::RParen,
        Ok(Piece::LBracket) => K::LBracket,
        Ok(Piece::RBracket) => K::RBracket,
        Ok(Piece::LBrace) => K::LBrace,
        Ok(Piece::RBrace) => K::RBrace,
        Ok(Piece::Comma) => K::Comma,
        Ok(Piece::Pipe) => K::Pipe,
        Ok(Piece::Colon) => K::Colon,
        Ok(Piece::Eq) => K::Eq,
        Ok(Piece::Lt) => K::Lt,
        Ok(Piece::Gt) => K::Gt,
        Ok(Piece::Bang) => K::Bang,
        Ok(Piece::Dot) => K::Dot,
        Ok(Piece::Star) => K::Star,
        Ok(Piece::Minus) => K::Minus,
        Ok(Piece::Plus) => K::Plus,
        Ok(Piece::Other) => K::Other,
        Err(()) => K::ErrorToken,
    }
    .raw()
}

/// The kind of a byte order mark at the start: whitespace.
#[verifier::external_body]
fn blank() -> rowan::SyntaxKind {
    K::Whitespace.raw()
}

/// The pieces of `source`, before the cuts after keywords: they tile it
/// (`tiled`). A byte-order mark at its start is one blank piece. The quote
/// memos are the lexer's `extras`, fresh for each lexer.
fn pieces(source: &str) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
{
    opentide_parse::lex_bom::<Piece>(source, blank(), |piece, _text| piece_kind(piece))
}

/// The span of `l`. Trusted: rowan's `TextRange` is outside the proof.
#[verifier::external_body]
fn lexeme_range(l: &Lexeme) -> (r: (usize, usize))
    ensures
        (r.0 as int, r.1 as int) == lexeme_span(*l),
{
    (usize::from(l.range.start()), usize::from(l.range.end()))
}

/// `l` itself. Trusted: a `Lexeme` is `Copy`.
#[verifier::external_body]
fn copied(l: &Lexeme) -> (r: Lexeme)
    ensures
        r == *l,
{
    *l
}

/// The kind of `l`. Claims nothing: the kind does not move a span.
#[verifier::external_body]
fn kind_of(l: &Lexeme) -> rowan::SyntaxKind {
    l.kind
}

/// Whether `l` is a run of letters, the pieces the keywords cut. Claims
/// nothing: the tiling and the work bound hold whatever it answers.
#[verifier::external_body]
fn is_letters(l: &Lexeme) -> bool {
    l.kind == K::Letters.raw()
}

/// Cuts each run of letters after every keyword it, or a piece of it, starts
/// with: `ASCx` is `AS`, `C`, `x` (after `GROUP-BY a`, `AS` then the table
/// `Cx`; after `ORDER-BY a`, `ASC` then nothing valid). A keyword that runs
/// over a `-` (`GROUP-BY`) cuts the run of letters it ends in. The cuts are
/// `Keywords::cuts`, a run at a time, in order. When `pieces` tile `source`,
/// so do the lexemes it returns, and the cuts read at most `keyword_k` bytes
/// per byte of the text (#2711), counted in `reads`.
#[expect(
    clippy::too_many_lines,
    reason = "the proof blocks of each push; the code is 40 lines"
)]
fn cut_reading(source: &str, pieces: Vec<Lexeme>, reads: &mut Ghost<int>) -> (r: Vec<Lexeme>)
    requires
        tiled(pieces@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + keyword_k() * source.spec_bytes().len(),
{
    let ghost b = source.spec_bytes();
    let ghost ins = pieces@.map_values(|l: Lexeme| lexeme_span(l));
    let mut out: Vec<Lexeme> = Vec::new();
    let mut keywords = Keywords::new();
    let ghost mut spans: Seq<(int, int)> = Seq::empty();
    let ghost mut pos: int = 0;
    let mut i: usize = 0;
    proof {
        encode_utf8_valid_utf8(source@);
        assert(ins =~= pieces@.map_values(|l: Lexeme| lexeme_span(l)));
    }
    while i < pieces.len()
        invariant
            b == source.spec_bytes(),
            vstd::utf8::valid_utf8(b),
            ins.len() == pieces@.len(),
            forall|k: int| 0 <= k < ins.len() ==> #[trigger] ins[k] == lexeme_span(pieces@[k]),
            tiles(ins, b, b.len() as int),
            i <= pieces@.len(),
            pos == if i == 0 {
                0
            } else {
                ins[i - 1].1
            },
            out@.len() == spans.len(),
            forall|k: int| 0 <= k < spans.len() ==> lexeme_span(#[trigger] out@[k]) == spans[k],
            tiles(spans, b, pos),
            0 <= keywords.work().reads <= keyword_k() * pos,
            keywords.pending_ok(b),
        decreases pieces@.len() - i,
    {
        let piece = copied(&pieces[i]);
        let (start, end) = lexeme_range(&piece);
        proof {
            assert(ins.len() == pieces@.len());
            assert(0 <= i < ins.len());
            assert(piece == pieces@[i as int]);
            assert(ins[i as int] == lexeme_span(pieces@[i as int]));
            assert((start as int, end as int) == ins[i as int]);
            if i > 0 {
                assert(ins[i - 1].1 == ins[i as int].0);
            }
            assert(ins[i as int].0 < ins[i as int].1 && is_char_boundary(b, ins[i as int].1));
            assert(is_char_boundary(b, end as int));
            assert(end <= b.len());
        }
        if is_letters(&piece) {
            let marks = keywords.cuts(source, start, end);
            let mut from = start;
            let mut at: usize = 1;
            while at < marks.len()
                invariant
                    b == source.spec_bytes(),
                    start < end <= b.len(),
                    marks@.len() == end - start,
                    1 <= at <= marks@.len(),
                    start <= from < start + at,
                    pos == start,
                    out@.len() == spans.len(),
                    forall|k: int|
                        0 <= k < spans.len() ==> lexeme_span(#[trigger] out@[k]) == spans[k],
                    tiles(spans, b, from as int),
                    forall|k: int|
                        0 < k < marks@.len() && #[trigger] marks@[k] ==> is_char_boundary(
                            b,
                            start + k,
                        ),
                decreases marks@.len() - at,
            {
                if marks[at] {
                    let ghost before = out@;
                    push_lexeme(&mut out, kind_of(&piece), from, start + at);
                    proof {
                        lemma_tiles_push(spans, b, from as int, (start + at) as int);
                        spans = spans.push((from as int, (start + at) as int));
                        assert forall|k: int| 0 <= k < spans.len() implies lexeme_span(
                            #[trigger] out@[k],
                        ) == spans[k] by {
                            if k < before.len() {
                                assert(out@[k] == before[k]);
                            }
                        }
                    }
                    from = start + at;
                }
                at += 1;
            }
            let ghost before = out@;
            push_lexeme(&mut out, kind_of(&piece), from, end);
            proof {
                lemma_tiles_push(spans, b, from as int, end as int);
                spans = spans.push((from as int, end as int));
                assert forall|k: int| 0 <= k < spans.len() implies lexeme_span(
                    #[trigger] out@[k],
                ) == spans[k] by {
                    if k < before.len() {
                        assert(out@[k] == before[k]);
                    }
                }
            };
        } else {
            let ghost before = out@;
            out.push(piece);
            proof {
                lemma_tiles_push(spans, b, pos, end as int);
                spans = spans.push((pos, end as int));
                assert forall|k: int| 0 <= k < spans.len() implies lexeme_span(
                    #[trigger] out@[k],
                ) == spans[k] by {
                    if k < before.len() {
                        assert(out@[k] == before[k]);
                    }
                }
            };
        }
        proof {
            pos = end as int;
        }
        i += 1;
    }
    proof {
        assert(out@.map_values(|l: Lexeme| lexeme_span(l)) =~= spans);
    }
    *reads = Ghost(reads@ + keywords.work().reads);
    out
}

/// The lexemes of `source`, counting what the keyword cuts read in `reads`:
/// they tile it, and the cuts read at most `keyword_k` bytes per byte of it.
/// What the quote scans read is `lex_reads_linear`'s, over the logos run.
fn lex_reading(source: &str, reads: &mut Ghost<int>) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + keyword_k() * source.spec_bytes().len(),
{
    let pieces = pieces(source);
    cut_reading(source, pieces, reads)
}

/// Lexes `source`: the lexemes tile it. A byte-order mark at its start is
/// whitespace: tree-sitter skips one there.
pub(crate) fn lex(source: &str) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
{
    let mut reads: Ghost<int> = Ghost(0);
    lex_reading(source, &mut reads)
}

} // verus!

/// A range of byte offsets, clamped to `u32` as opentide-parse clamps its
/// own (`TextSize`): the lexemes the tests' references build.
#[cfg(test)]
fn range(start: usize, end: usize) -> TextRange {
    let size = |n: usize| TextSize::from(u32::try_from(n).unwrap_or(u32::MAX));
    TextRange::new(size(start), size(end))
}

// ---------------------------------------------------------------------------
// The scanners: where a token of the grammar ends, read where the grammar
// expects one (`crate::parser`). Offsets are bytes; every scan moves over whole
// characters, so its ends are char boundaries.

/// The end of the quoted string at `at` (its quote, `"` or `'`, is the
/// character there): past its closing quote, a backslash escaping the
/// character after it. `None` when it never closes.
pub(crate) fn string_end(text: &str, at: usize) -> Option<usize> {
    let mut chars = tail(text, at).char_indices();
    let (_, quote) = chars.next()?;
    while let Some((i, c)) = chars.next() {
        if c == '\\' {
            chars.next();
            continue;
        }
        if c == quote {
            return Some(at + i + 1);
        }
    }
    None
}

pub(crate) fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

pub(crate) fn is_ident_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

pub(crate) fn is_ident_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

/// `IDENT` at `at`: `[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*`.
pub(crate) fn ident_end(text: &str, at: usize) -> Option<usize> {
    ident_like_end(text, at, false)
}

/// `FIELD` at `at`: as `IDENT`, with `-` inside a part.
pub(crate) fn field_end(text: &str, at: usize) -> Option<usize> {
    ident_like_end(text, at, true)
}

pub(crate) fn ident_like_end(text: &str, at: usize, hyphen: bool) -> Option<usize> {
    let b = text.as_bytes();
    let part = |mut i: usize| -> Option<usize> {
        if i >= b.len() || !is_ident_start(b[i]) {
            return None;
        }
        i += 1;
        while i < b.len() && (is_ident_char(b[i]) || (hyphen && b[i] == b'-')) {
            i += 1;
        }
        Some(i)
    };
    let mut end = part(at)?;
    while end < b.len() && b[end] == b'.' {
        match part(end + 1) {
            Some(next) => end = next,
            None => break,
        }
    }
    Some(end)
}

/// `(?i)(group|order)-by\b` at `at`.
pub(crate) fn hyphen_word_end(text: &str, at: usize) -> Option<usize> {
    let rest = text.get(at..)?;
    for word in ["group-by", "order-by"] {
        if let Some(after) = strip_prefix_ignore_case(rest, word)
            && after.chars().next().is_none_or(|c| !is_word_char(c))
        {
            return Some(at + word.len());
        }
    }
    None
}

/// `text[start..end]`, a span this checker cut: its cursor and scans move
/// past whole characters, so their positions are char boundaries. A span
/// that is not fails a debug assertion and reads as empty.
pub(crate) fn span(text: &str, start: usize, end: usize) -> &str {
    let span = text.get(start..end);
    debug_assert!(span.is_some(), "{start}..{end} in {} bytes", text.len());
    span.unwrap_or_default()
}

/// `text` from `at`, a position as [`span`] takes.
pub(crate) fn tail(text: &str, at: usize) -> &str {
    span(text, at, text.len())
}

/// `text` after `prefix`, an ASCII word, when `text` starts with it in any
/// case.
pub(crate) fn strip_prefix_ignore_case<'t>(text: &'t str, prefix: &str) -> Option<&'t str> {
    let (head, rest) = text.split_at_checked(prefix.len())?;
    head.eq_ignore_ascii_case(prefix).then_some(rest)
}

/// The first character of `text`, as text (empty for an empty `text`).
pub(crate) fn first_char(text: &str) -> &str {
    let len = text.chars().next().map_or(0, char::len_utf8);
    text.split_at_checked(len).map_or("", |(first, _)| first)
}

/// `BARE`: a run of anything but whitespace, `()[]{},"'|=<>!`.
pub(crate) fn bare_end(text: &str, at: usize) -> Option<usize> {
    let mut end = at;
    for (i, c) in tail(text, at).char_indices() {
        if c.is_whitespace() || "()[]{},\"'|=<>!".contains(c) {
            break;
        }
        end = at + i + c.len_utf8();
    }
    (end > at).then_some(end)
}

/// `[+-]?\d+(\.\d+)?` as the whole text.
pub(crate) fn is_number(text: &str) -> bool {
    let t = text.strip_prefix(['+', '-']).unwrap_or(text);
    let (whole, frac) = match t.split_once('.') {
        Some((i, f)) => (i, Some(f)),
        None => (t, None),
    };
    !whole.is_empty()
        && whole.bytes().all(|b| b.is_ascii_digit())
        && frac.is_none_or(|f| !f.is_empty() && f.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether `text` (already trimmed) starts with a comparison or match operator.
pub(crate) fn starts_with_operator(text: &str) -> bool {
    ["==", "!=", "<=", ">="]
        .iter()
        .any(|op| text.starts_with(op))
        || text.starts_with([':', '=', '<', '>'])
}

/// `(?i)in\b` at the start of `text`.
pub(crate) fn starts_with_in(text: &str) -> bool {
    strip_prefix_ignore_case(text, "in")
        .is_some_and(|rest| rest.chars().next().is_none_or(|c| !is_word_char(c)))
}

/// `(?i)as\s+name\s*` before the end, a pipe, GROUP-BY, ORDER-BY, or LIMIT:
/// a statement alias (`WHERE vendor:"x" AS t`).
pub(crate) fn statement_alias(text: &str) -> bool {
    let Some(rest) = strip_prefix_ignore_case(text, "as") else {
        return false;
    };
    let after_ws = rest.trim_start_matches(char::is_whitespace);
    if after_ws.len() == rest.len() {
        return false;
    }
    let Some(end) = ident_like_end(after_ws, 0, false) else {
        return false;
    };
    let (name, after_name) = (span(after_ws, 0, end), tail(after_ws, end));
    if name.contains('.') {
        return false;
    }
    let tail = after_name.trim_start_matches(char::is_whitespace);
    if tail.len() == after_name.len() && !tail.is_empty() && !tail.starts_with('|') {
        return false; // the name runs on: not a whole word
    }
    tail.is_empty()
        || tail.starts_with('|')
        || hyphen_word_end(tail, 0).is_some()
        || strip_prefix_ignore_case(tail, "limit")
            .is_some_and(|rest| rest.chars().next().is_none_or(|c| !is_word_char(c)))
}

/// `(?i)limit\s+\d+\s*\Z`: a trailing `LIMIT <n>`.
pub(crate) fn trailing_limit(text: &str) -> bool {
    let Some(rest) = strip_prefix_ignore_case(text, "limit") else {
        return false;
    };
    let after_ws = rest.trim_start_matches(char::is_whitespace);
    if after_ws.len() == rest.len() {
        return false;
    }
    let after_digits = after_ws.trim_start_matches(|c: char| c.is_ascii_digit());
    after_digits.len() < after_ws.len()
        && after_digits
            .trim_start_matches(char::is_whitespace)
            .is_empty()
}

/// `\s*([0-9A-Fa-f:.]+)/(\d{1,3})\s*\]` at `at`: the network's span.
pub(crate) fn cidr_at(text: &str, at: usize) -> Option<(usize, usize)> {
    let rest = tail(text, at);
    let lead = rest.len() - rest.trim_start_matches(char::is_whitespace).len();
    let start = at + lead;
    let b = text.as_bytes();
    let mut i = start;
    while i < b.len() && (b[i].is_ascii_hexdigit() || b[i] == b':' || b[i] == b'.') {
        i += 1;
    }
    if i == start || b.get(i) != Some(&b'/') {
        return None;
    }
    let digits_start = i + 1;
    let mut j = digits_start;
    while j < b.len() && b[j].is_ascii_digit() && j - digits_start < 3 {
        j += 1;
    }
    if j == digits_start {
        return None;
    }
    let after = tail(text, j);
    let close = j + (after.len() - after.trim_start_matches(char::is_whitespace).len());
    (b.get(close) == Some(&b']')).then_some((start, j))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The lexer as it was before `lex_bom` (#2712): the text after a byte order mark lexed
    /// on its own, its lexemes moved past the mark.
    fn lex_as_before(source: &str) -> Vec<Lexeme> {
        let bom = if source.starts_with('\u{feff}') {
            '\u{feff}'.len_utf8()
        } else {
            0
        };
        let mut pieces = Vec::new();
        if bom > 0 {
            pieces.push(Lexeme {
                kind: K::Whitespace.raw(),
                range: range(0, bom),
            });
        }
        let shift = TextSize::from(u32::try_from(bom).unwrap_or(0));
        let rest = opentide_parse::lex::<Piece>(source.get(bom..).unwrap_or(""), |piece, _| {
            match piece {
                Ok(Piece::Whitespace) => K::Whitespace,
                Ok(Piece::String) => K::String,
                Ok(Piece::Letters) => K::Letters,
                Ok(Piece::Digits) => K::Digits,
                Ok(Piece::LParen) => K::LParen,
                Ok(Piece::RParen) => K::RParen,
                Ok(Piece::LBracket) => K::LBracket,
                Ok(Piece::RBracket) => K::RBracket,
                Ok(Piece::LBrace) => K::LBrace,
                Ok(Piece::RBrace) => K::RBrace,
                Ok(Piece::Comma) => K::Comma,
                Ok(Piece::Pipe) => K::Pipe,
                Ok(Piece::Colon) => K::Colon,
                Ok(Piece::Eq) => K::Eq,
                Ok(Piece::Lt) => K::Lt,
                Ok(Piece::Gt) => K::Gt,
                Ok(Piece::Bang) => K::Bang,
                Ok(Piece::Dot) => K::Dot,
                Ok(Piece::Star) => K::Star,
                Ok(Piece::Minus) => K::Minus,
                Ok(Piece::Plus) => K::Plus,
                Ok(Piece::Other) => K::Other,
                Err(()) => K::ErrorToken,
            }
            .raw()
        });
        pieces.extend(rest.into_iter().map(|l| Lexeme {
            kind: l.kind,
            range: l.range + shift,
        }));
        cut_after_keywords_as_before(source, pieces)
    }

    /// The length of the keyword `source` starts with at `at`, in any case:
    /// the keyword cuts as they were before they were proved (#2711), kept
    /// as the tests' reference for `Keywords::cuts`.
    fn keyword_ends(source: &str, at: usize) -> impl Iterator<Item = usize> + '_ {
        let rest = source.as_bytes().get(at..).unwrap_or_default();
        KEYWORDS.iter().filter_map(move |k| {
            let head = rest.get(..k.len())?;
            head.eq_ignore_ascii_case(k.as_bytes())
                .then_some(at + k.len())
        })
    }

    /// The keyword cuts before they were proved (#2711): ordered sets of
    /// cuts, every keyword compared with the text itself.
    fn cut_after_keywords_as_before(source: &str, pieces: Vec<Lexeme>) -> Vec<Lexeme> {
        use std::collections::BTreeSet;
        let mut out = Vec::with_capacity(pieces.len());
        let mut pending: BTreeSet<usize> = BTreeSet::new();
        for piece in pieces {
            let (start, end) = (
                usize::from(piece.range.start()),
                usize::from(piece.range.end()),
            );
            pending = pending.split_off(&(start + 1));
            if piece.kind != K::Letters.raw() {
                out.push(piece);
                continue;
            }
            let mut cuts: BTreeSet<usize> = pending.range(..end).copied().collect();
            cuts.insert(start);
            let mut at = Some(start);
            while let Some(from) = at {
                for cut in keyword_ends(source, from) {
                    if cut < end {
                        cuts.insert(cut);
                    } else if cut > end {
                        pending.insert(cut);
                    }
                }
                at = cuts.range(from + 1..).next().copied();
            }
            cuts.insert(end);
            let mut from = start;
            for &cut in cuts.iter().skip(1) {
                out.push(Lexeme {
                    kind: piece.kind,
                    range: range(from, cut),
                });
                from = cut;
            }
        }
        out
    }

    fn spans(lexemes: Vec<Lexeme>) -> Vec<(u16, std::ops::Range<usize>)> {
        lexemes
            .into_iter()
            .map(|l| (l.kind.0, std::ops::Range::<usize>::from(l.range)))
            .collect()
    }

    /// The proved keyword cuts (an 8-byte window per start, a mark per byte,
    /// the pending cuts in a vector) cut as the ones before them did, over
    /// every text of up to six characters of an alphabet of keyword letters,
    /// `-`, a blank, a quote and a two-byte character, and over every
    /// sequence of up to four keyword fragments.
    #[test]
    fn the_proved_keyword_cuts_are_the_ones_before_them() {
        let check = |text: &str| {
            assert_eq!(
                spans(lex(text)),
                spans(cut_after_keywords_as_before(text, super::pieces(text))),
                "{text:?}"
            );
        };
        let alphabet = ['a', 'S', 'c', 'O', 'r', 'd', 'E', '-', 'b', ' ', '"', 'é'];
        let mut texts = vec![String::new()];
        for _ in 0..6 {
            let mut longer = Vec::new();
            for text in &texts {
                check(text);
                for c in alphabet {
                    let mut t = text.clone();
                    t.push(c);
                    longer.push(t);
                }
            }
            texts = longer;
        }
        for text in &texts {
            check(text);
        }
        let fragments = [
            "AS", "asc", "ORDER", "or", "der", "-", "BY", "by", "GROUP", "gro", "up", "DESC",
            "DISTINCT", "distinc", "FOREACH", "x", "In", "to", "LIMIT", "NOT", "and", " ", "é",
            "'",
        ];
        let mut texts = vec![String::new()];
        for _ in 0..4 {
            let mut longer = Vec::new();
            for text in &texts {
                for f in fragments {
                    let t = format!("{text}{f}");
                    check(&t);
                    longer.push(t);
                }
            }
            texts = longer;
        }
    }

    /// The bytes the scans read, counted at run time where the proof counts
    /// them (`count_reads`), over hostile texts: at most `work_c` = 11 per
    /// byte, and the quote scans alone at most `quote_k + quote_f` = 3. A memo
    /// that no longer holds, or a glue offset gone wrong, reads a text once
    /// per quote and fails here.
    #[test]
    fn the_scans_read_a_bounded_number_of_bytes_per_byte() {
        let reads = |text: &str| {
            READS.with(|r| r.set(0));
            let lexed = lex(text);
            assert_eq!(
                lexed.last().map(|l| usize::from(l.range.end())),
                Some(text.len())
            );
            READS.with(std::cell::Cell::get)
        };
        for (unit, per_byte) in [
            ("\\\"", 3),
            ("\\'", 3),
            ("\"'\\'\\\"", 3),
            ("\\\0\"'\0", 3),
            ("'\"\\\0", 3),
            ("\"", 3),
            ("\"\\\"\\'x", 3),
            ("ASASASASAS", 11),
            ("ORDER-BYGROUP-BYAS", 11),
            ("group-by-group-", 11),
            ("\"ORDER-BY '", 11),
            ("DISTINCTDESC\"", 11),
        ] {
            let text = unit.repeat(20_000 / unit.len());
            let read = reads(&text);
            assert!(
                read <= per_byte * text.len(),
                "{unit:?}: {read} bytes read for {}",
                text.len()
            );
        }
        // A string read once: the scan reads its body, once.
        assert_eq!(reads("\"abc\""), 4);
    }

    #[test]
    fn a_byte_order_mark_lexes_as_before() {
        let texts = [
            "",
            "\u{feff}",
            "\u{feff}\u{feff}",
            "\u{feff}a",
            "\u{feff}a = \"b\"",
            "\u{feff}\"open",
            "\u{feff}\"a\" \"b",
            "\u{feff}'x' 'y",
            "\u{feff}\\\"",
            "\u{feff}é \u{1} 😀 \"é😀\"",
            "x\u{feff}y",
            "\u{feff}where a and not b",
            "\u{feff}\"\"\"\"\"",
            "\u{feff}a:'\\'' | b",
        ];
        for text in texts {
            let now: Vec<_> = lex(text).into_iter().map(|l| (l.kind, l.range)).collect();
            let before: Vec<_> = lex_as_before(text)
                .into_iter()
                .map(|l| (l.kind, l.range))
                .collect();
            assert_eq!(now, before, "{text:?}");
        }
    }

    fn pieces(source: &str) -> Vec<(SyntaxKind, &str)> {
        lex(source)
            .iter()
            .map(|l| {
                (
                    SyntaxKind::from_raw(l.kind),
                    source.get(std::ops::Range::<usize>::from(l.range)).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn letters_digits_and_punctuation_are_pieces() {
        assert_eq!(
            pieces("a.b_c-1:<=@x é"),
            vec![
                (K::Letters, "a"),
                (K::Dot, "."),
                (K::Letters, "b_c"),
                (K::Minus, "-"),
                (K::Digits, "1"),
                (K::Colon, ":"),
                (K::Lt, "<"),
                (K::Eq, "="),
                (K::Other, "@"),
                (K::Letters, "x"),
                (K::Whitespace, " "),
                (K::Other, "é"),
            ]
        );
    }

    #[test]
    fn a_run_of_letters_is_cut_after_each_keyword_it_starts_with() {
        assert_eq!(
            pieces("ASCx"),
            vec![(K::Letters, "AS"), (K::Letters, "C"), (K::Letters, "x")]
        );
        assert_eq!(pieces("Android")[0], (K::Letters, "And"));
        assert_eq!(pieces("ASAS").len(), 2);
        assert_eq!(pieces("abc"), vec![(K::Letters, "abc")]);
        // `GROUP-BY` ends inside `BYx`.
        assert_eq!(
            pieces("group-byx"),
            vec![
                (K::Letters, "group"),
                (K::Minus, "-"),
                (K::Letters, "by"),
                (K::Letters, "x"),
            ]
        );
        // A keyword's start must be a piece's start.
        assert_eq!(pieces("xAND"), vec![(K::Letters, "xAND")]);
    }

    #[test]
    fn strings_close_unless_escaped() {
        assert_eq!(pieces(r#""a\"b" 'c'"#)[0], (K::String, r#""a\"b""#));
        assert_eq!(pieces(r#""a\\""#), vec![(K::String, r#""a\\""#)]);
        assert_eq!(pieces("\"\\é\""), vec![(K::String, "\"\\é\"")]);
        assert_eq!(pieces("\"abc")[0], (K::ErrorToken, "\""));
        assert_eq!(pieces("'it's'")[0], (K::String, "'it'"));
        assert_eq!(pieces("\"a\nb\"")[0], (K::String, "\"a\nb\""));
    }

    #[test]
    fn a_nul_ends_no_string() {
        assert_eq!(pieces("\"a\0b\"")[0], (K::ErrorToken, "\""));
        assert_eq!(pieces("\"a\\\0\"")[0], (K::ErrorToken, "\""));
        // A quote past the NUL opens a string of its own.
        let after = pieces("\"\0 'b'");
        assert_eq!(after.last(), Some(&(K::String, "'b'")));
        assert_eq!(pieces("'\0' \"x\"")[4], (K::String, "\"x\""));
    }

    /// An unclosed quote is an error and lexing restarts after it: without
    /// the memory of a failed scan, each of these quotes scanned to the end.
    #[test]
    fn escaped_quotes_never_closed_are_read_once() {
        for quote in ['"', '\''] {
            let source = format!("\\{quote}").repeat(500_000);
            let started = std::time::Instant::now();
            let lexed = lex(&source);
            assert!(
                started.elapsed() < std::time::Duration::from_secs(20),
                "{quote}: {:?}",
                started.elapsed()
            );
            assert_eq!(lexed.len(), 1_000_000);
            assert!(
                lexed
                    .iter()
                    .all(|l| SyntaxKind::from_raw(l.kind) != K::String)
            );
        }
        // The other delimiter's strings still close.
        assert_eq!(pieces("\\\" 'a'").last(), Some(&(K::String, "'a'")));
    }

    /// Hostile texts for the work bound (#2711): both delimiters unclosed
    /// and interleaved, each escaping a NUL or the other quote; runs of
    /// letters that are all keyword starts; keywords across a `-` on every
    /// run. A rescan per opener would read some 10^12 bytes of each.
    #[test]
    fn hostile_texts_lex_in_linear_time() {
        for unit in [
            "\"'\\'\\\"",
            "\\\0\"'\0",
            "'\"\\\0",
            "ASASASASAS",
            "ORDER-BYGROUP-BYAS",
            "group-by-group-",
            "\"ORDER-BY '",
        ] {
            let source = unit.repeat(1_000_000 / unit.len());
            let started = std::time::Instant::now();
            let lexed = lex(&source);
            assert!(
                started.elapsed() < std::time::Duration::from_secs(20),
                "{unit:?}: {:?}",
                started.elapsed()
            );
            let mut end = 0;
            for l in &lexed {
                assert_eq!(usize::from(l.range.start()), end);
                end = usize::from(l.range.end());
            }
            assert_eq!(end, source.len());
        }
    }

    #[test]
    fn keyword_cuts_follow_order_by_and_chain_across_runs() {
        assert_eq!(
            pieces("ORDER-BYDESC"),
            vec![
                (K::Letters, "OR"),
                (K::Letters, "DER"),
                (K::Minus, "-"),
                (K::Letters, "BY"),
                (K::Letters, "DESC"),
            ]
        );
        assert_eq!(
            pieces("group-byASx"),
            vec![
                (K::Letters, "group"),
                (K::Minus, "-"),
                (K::Letters, "by"),
                (K::Letters, "AS"),
                (K::Letters, "x"),
            ]
        );
    }

    #[test]
    fn the_pieces_tile_the_source() {
        let source = "é\u{a0}a:\"x\" 'y AND«ORDER-BY» \u{3000}1.5";
        let mut end = 0;
        for l in lex(source) {
            assert_eq!(usize::from(l.range.start()), end);
            end = usize::from(l.range.end());
        }
        assert_eq!(end, source.len());
    }

    #[test]
    fn a_byte_order_mark_at_the_start_is_whitespace() {
        assert_eq!(
            pieces("\u{feff}AS x"),
            vec![
                (K::Whitespace, "\u{feff}"),
                (K::Letters, "AS"),
                (K::Whitespace, " "),
                (K::Letters, "x"),
            ]
        );
        assert_eq!(pieces("a\u{feff}")[1], (K::Other, "\u{feff}"));
    }

    #[test]
    fn whitespace_is_ascii() {
        assert_eq!(pieces("\u{a0}")[0], (K::Other, "\u{a0}"));
        assert_eq!(pieces("\x0b\x0c")[0], (K::Whitespace, "\x0b\x0c"));
    }
}
