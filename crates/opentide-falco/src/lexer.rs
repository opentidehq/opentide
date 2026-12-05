//! Falco's lexer, on logos. It is context free: libsinsp and tree-sitter lex a
//! condition by what the grammar expects next (`<5` is an operator and a value
//! after a field, one word in a value), so the lexer cuts the source into
//! small pieces and the parser glues the ones that make a bare string or a
//! field argument.

use crate::syntax::SyntaxKind;
use SyntaxKind as K;
use logos::Logos;
use opentide_parse::{Lexeme, push_lexeme};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lexeme_span, tiled};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    Work, chain_paid, lemma_ascii_char, lemma_chain_bound, lemma_tiles_between_append,
    lemma_tiles_between_bounds, lemma_tiles_between_one, no_work, paid, tiles_between,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    is_char_boundary_start_end_of_seq, valid_utf8,
};

#[cfg(test)]
thread_local! {
    /// The bytes the lexer's scans read on this thread (`count_reads`).
    static READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The transformers libsinsp lexes together with their `(`: what
/// [`transformer`] answers, which a test holds to this list.
#[cfg(test)]
const TRANSFORMERS: [&str; 9] = [
    "tolower", "toupper", "b64", "basename", "len", "join", "concat", "getopt", "val",
];

/// The lexer. Whitespace is the grammar's `extras`: the blanks libsinsp
/// reads, plus the vertical tab and the form feed, POSIX spaces where
/// libsinsp's cursor stops (`cst.rs` follows it there).
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Memo)]
enum Token {
    #[regex(r"[ \t\r\n\x0b\x0c\x08]+")]
    Whitespace,
    #[token("\"", |lex| quoted(lex, b'"'))]
    #[token("'", |lex| quoted(lex, b'\''))]
    QuotedString,
    /// A name, its `.name` parts, and a transformer's `(`: scanned by a loop
    /// ([`word_end`]), not a repeated group (see the crate's `tests/long_runs.rs`).
    #[regex(r"[A-Za-z][A-Za-z0-9_]*", word)]
    Word,
    #[regex(r"0[xX][0-9a-fA-F]+")]
    #[regex(r"[+-]?[0-9]+(\.[0-9]*)?([eE][+-][0-9]+)?")]
    Number,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBracket,
    #[token("]")]
    RBracket,
    #[token(",")]
    Comma,
    #[token("=")]
    Eq,
    #[regex("[^ \t\r\n\x0b\x0c\x08\"'()\\[\\],=A-Za-z0-9]")]
    Other,
}

/// The rest of a name: the verified kernel [`word_end`] over the lexer's
/// text and memo. logos is the edge: it gives the text and the span its
/// regex matched, and moves on by what this bumps.
fn word(lex: &mut logos::Lexer<'_, Token>) {
    let (start, at) = (lex.span().start, lex.span().end);
    let end = word_end(lex.source(), start, at, &mut lex.extras);
    lex.bump(end.saturating_sub(at));
}

/// The rest of a quoted string after its opening `delimiter`: the verified
/// kernel [`quote_scan`] over the lexer's text and memo. logos is the edge:
/// it gives the text and where the opening quote is, and moves on by what
/// this bumps. Unclosed, the quote alone is an error.
fn quoted(lex: &mut logos::Lexer<'_, Token>, delimiter: u8) -> bool {
    let (start, at) = (lex.span().start, lex.span().end);
    match quote_scan(lex.source(), start, delimiter, &mut lex.extras) {
        Some(end) => {
            lex.bump(end.saturating_sub(at));
            true
        }
        None => false,
    }
}

impl Default for Memo {
    fn default() -> Self {
        Self::new()
    }
}

verus! {

// The lexer's scans are proved with Verus (#2639, #2711,
// `.agents/skills/verus/SKILL.md`), over the lexer's text as bytes: the
// quote scan with the memo returns the closing quote the scan without it
// finds (`first_close`), for every memo `memo_ok` holds of, and leaves a
// memo it holds of; and every scan a callback makes is paid for
// (`opentide_spec::paid`): it reads at most `work_k` bytes for each byte of
// its token, and bytes past the memo's front it never reads again. logos is
// modelled at the edge: the callbacks above hand the kernels the text, the
// token's start and the lexer's `extras`, and bump by what they return. The
// delimiters are ASCII, which never occurs inside a longer character, so a
// byte at a time reads what a character at a time did.

/// The bytes a callback's scan may read for each byte of its token: a word's
/// parts read each byte about twice, and its transformer check three times.
pub open spec fn work_k() -> int {
    8
}

/// The memos that pay for the reads past a token: one per delimiter.
pub open spec fn work_f() -> int {
    2
}

/// The bytes the logos run's callbacks read, at most, for each byte of the
/// source (`lex_reads_linear`).
pub open spec fn work_c() -> int {
    work_k() + work_f()
}

/// The bytes the post-pass reads, at most, for each byte of the source
/// (`lex_reading`'s ensures, through `split_glued`), the post-passes of the
/// words' rests it lexes again included: a lexeme's checks read at most 76
/// bytes, whatever its length (the glued `(`, the `<`, the four operators
/// and the transformer names), and a cut, one byte at least, pays them, the
/// rest paying for its own.
pub open spec fn post_c() -> int {
    80
}

/// The bytes a run of the callbacks and the post-pass read, at most, for each
/// byte of the source (`lex_reads_total`).
pub open spec fn lex_c() -> int {
    work_c() + post_c()
}

/// Whether the delimiter at `i` closes a string: no backslash comes right
/// before it (libsinsp's `prev`, which starts as the delimiter, so `""` is a
/// string and `"\"` is not).
pub open spec fn closes(b: Seq<u8>, d: u8, i: int) -> bool {
    b[i] == d && (i == 0 || b[i - 1] != 0x5Cu8)
}

/// The first delimiter at or after `j` that closes a string: the reference
/// scan, with no memo.
pub open spec fn first_close(b: Seq<u8>, d: u8, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        None
    } else if closes(b, d, j) {
        Some(j)
    } else {
        first_close(b, d, j + 1)
    }
}

/// A scan that finds no closing delimiter from `j` finds none from a later
/// start either: `closes` depends on the text alone.
proof fn lemma_none_from(b: Seq<u8>, d: u8, j: int, k: int)
    requires
        0 <= j <= k,
        first_close(b, d, j) is None,
    ensures
        first_close(b, d, k) is None,
    decreases k - j,
{
    if j < k && j < b.len() {
        lemma_none_from(b, d, j + 1, k);
    }
}

/// What the memo says of the text `b`: `left` is a count of bytes left to the
/// end, and every scan that starts after a `d` within the last `left` bytes
/// finds no closing delimiter. A scan starts right after a `d`, which is no
/// backslash, so it reads what the failed scan read from there. Lengths to the end: they mean the
/// same whichever text the lexer was started on (`opentide_parse::lex` now resumes over the same
/// source after an error).
pub open spec fn memo_ok(b: Seq<u8>, d: u8, left: usize) -> bool {
    forall|k: int|
        1 <= k <= b.len() && b.len() - k <= left && #[trigger] b[k - 1] == d ==> first_close(
            b,
            d,
            k,
        ) is None
}

/// What a scan answers: where the string ends (after its closing delimiter),
/// how many bytes it read, and the memo after it.
pub struct Scan {
    /// The index after the closing delimiter, or none.
    pub end: Option<usize>,
    /// The bytes the scan read.
    pub read: usize,
    /// The memo after the scan.
    pub left: usize,
}

/// The scan of the string whose body starts at `m`, after its opening `d` (a
/// quote), in the lexer's text, through the memo `left`. Unclosed, it reads to
/// the end once and remembers where from; a scan from a delimiter inside that
/// range sees the same bytes with the same `prev`, and fails too. So
/// `"\"\"\"…` without a closing quote, an error at each quote, is read once
/// rather than once per quote.
pub fn quote_end(text: &str, m: usize, d: u8, left: usize) -> (r: Scan)
    requires
        1 <= m <= text.spec_bytes().len(),
        text.spec_bytes()[m as int - 1] == d,
        d == 0x22u8 || d == 0x27u8,
        memo_ok(text.spec_bytes(), d, left),
    ensures
        memo_ok(text.spec_bytes(), d, r.left),
        r.end matches Some(e) ==> first_close(text.spec_bytes(), d, m as int) == Some(e as int - 1)
            && m < e <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), e as int)
            && r.read == e - m,
        r.end is None ==> first_close(text.spec_bytes(), d, m as int) is None,
        // A scan that reads is the first of its memo: from nothing it remembers
        // where it started, and one the memo covers reads nothing.
        r.end is None ==> if text.spec_bytes().len() - m <= left {
            r.read == 0 && r.left == left
        } else {
            r.read == text.spec_bytes().len() - m && r.left == text.spec_bytes().len() - m
        },
        r.end is Some ==> r.left == left,
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= left {
        proof {
            // The memo's fact at `m`.
            assert(b@[m as int - 1] == d);
        }
        return Scan { end: None, read: 0, left };
    }
    let mut i = m;
    while i < len
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            d == 0x22u8 || d == 0x27u8,
            memo_ok(b@, d, left),
            1 <= m,
            b@[m as int - 1] == d,
            first_close(b@, d, i as int) == first_close(b@, d, m as int),
            i > m ==> !closes(b@, d, i as int - 1),
        decreases len - i,
    {
        // `b[i - 1]` is the byte before: `prev`, which is the delimiter at `m`.
        if b[i] == d && b[i - 1] != b'\\' {
            proof {
                encode_utf8_valid_utf8(text@);
                assert(b@[i as int] == d);
                assert(b@[i as int] < 0x80u8);
                lemma_ascii_char(b@, i as int);
            }
            return Scan { end: Some(i + 1), read: i + 1 - m, left };
        }
        i += 1;
    }
    proof {
        lemma_none_from(b@, d, m as int, m as int);
        assert forall|k: int|
            1 <= k <= b@.len() && b@.len() - k <= (len - m) as usize && #[trigger] b@[k - 1]
                == d implies first_close(b@, d, k) is None by {
            lemma_none_from(b@, d, m as int, k);
        }
    }
    Scan { end: None, read: len - m, left: len - m }
}

/// The lexer's memo, logos's `extras`: per delimiter (`"`, `'`), the bytes
/// left after the opening quote of the last scan that found no closing quote
/// ([`quote_end`]'s `left`), and the bytes the callbacks' scans have read
/// (ghost). Lengths to the end: they mean the same whichever text the lexer
/// was started on (`opentide_parse::lex` resumes over the same source, with
/// the same `extras`, after an error).
pub struct Memo {
    /// The memo of the `"` scans.
    pub double: usize,
    /// The memo of the `'` scans.
    pub single: usize,
    /// The bytes the scans have read.
    pub reads: Ghost<int>,
}

impl Memo {
    /// No scan yet.
    pub fn new() -> (r: Self)
        ensures
            r.work() == no_work(),
            r.double == 0,
            r.single == 0,
    {
        Memo { double: 0, single: 0, reads: Ghost(0) }
    }

    /// The scans' work: the bytes read, and the front the memos pay for. A
    /// memo's front is the bytes it covers, which only grows (a scan it does
    /// not cover starts from nothing: `wf`).
    pub open spec fn work(&self) -> Work {
        Work { reads: self.reads@, front: self.double + self.single }
    }

    /// The memo of the delimiter `d`.
    pub open spec fn left(&self, d: u8) -> usize {
        if d == 0x22u8 {
            self.double
        } else {
            self.single
        }
    }

    /// The memo is sound for the text `b` (`memo_ok`), within it, and, read
    /// from `at` on, each delimiter's is nothing or covers every scan from
    /// there: the scans come in order, so one a memo does not cover is the
    /// first of its delimiter.
    pub open spec fn wf(&self, b: Seq<u8>, at: int) -> bool {
        &&& 0 <= at <= b.len()
        &&& memo_ok(b, 0x22u8, self.double)
        &&& memo_ok(b, 0x27u8, self.single)
        &&& self.double == 0 || b.len() - at <= self.double <= b.len()
        &&& self.single == 0 || b.len() - at <= self.single <= b.len()
    }
}

/// The quoted string whose opening `d` is at `start`, through the memo: the
/// end after its closing quote, or none when it is unclosed (logos then cuts
/// the quote alone, `start + 1`). Sound (`first_close`) and paid for: a
/// string reads its body, a failed scan the memo covers reads nothing, and
/// one it does not reads to the end, which the memo's front pays for.
pub fn quote_scan(text: &str, start: usize, d: u8, memo: &mut Memo) -> (r: Option<usize>)
    requires
        start < text.spec_bytes().len(),
        text.spec_bytes()[start as int] == d,
        d == 0x22u8 || d == 0x27u8,
        old(memo).wf(text.spec_bytes(), start as int),
    ensures
        r matches Some(e) ==> first_close(text.spec_bytes(), d, start + 1) == Some(e as int - 1)
            && start + 1 < e <= text.spec_bytes().len() && is_char_boundary(
            text.spec_bytes(),
            e as int,
        ),
        r is None ==> first_close(text.spec_bytes(), d, start + 1) is None,
        final(memo).wf(
            text.spec_bytes(),
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
        final(memo).work().front <= work_f() * text.spec_bytes().len(),
        paid(
            work_k(),
            old(memo).work(),
            final(memo).work(),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
{
    let left = if d == b'"' {
        memo.double
    } else {
        memo.single
    };
    // The text's length is a `usize`: `start + 1` does not overflow.
    #[expect(clippy::needless_as_bytes, reason = "Verus bounds the bytes' length, not the str's")]
    let _len = text.as_bytes().len();
    let scan = quote_end(text, start + 1, d, left);
    if d == b'"' {
        memo.double = scan.left;
    } else {
        memo.single = scan.left;
    }
    memo.reads = Ghost(memo.reads@ + scan.read);
    count_reads(scan.read);
    scan.end
}

/// Adds `n` bytes read to this thread's count, in tests: the run-time
/// twin of the ghost counts (`Memo::reads`, the post-pass's `read`), bumped
/// at the same places, so a test bounds the work a text costs.
#[verifier::external_body]
fn count_reads(n: usize) {
    #[cfg(test)]
    READS.set(READS.get() + n);
    #[cfg(not(test))]
    let _ = n;
}

/// A letter.
#[expect(clippy::manual_range_contains, reason = "Verus reads comparisons, not `contains`")]
fn is_letter(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
{
    (b'A' <= c && c <= b'Z') || (b'a' <= c && c <= b'z')
}

/// A letter, a digit or `_`.
#[expect(clippy::manual_range_contains, reason = "Verus reads comparisons, not `contains`")]
fn is_name_byte(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
{
    is_letter(c) || (b'0' <= c && c <= b'9') || c == b'_'
}

/// Where a word ends, its regex having matched `start..at`: then its
/// `.part` groups (a `.` and a letter, then letters, digits and `_`), then
/// the `(` of a transformer. Paid for: it reads each part's bytes about
/// twice, and the name three times to ask whether it is a transformer's.
pub fn word_end(text: &str, start: usize, at: usize, memo: &mut Memo) -> (end: usize)
    requires
        start < at <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), at as int),
        old(memo).wf(text.spec_bytes(), start as int),
    ensures
        at <= end <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), end as int),
        final(memo).double == old(memo).double,
        final(memo).single == old(memo).single,
        final(memo).wf(text.spec_bytes(), end as int),
        final(memo).work().front <= work_f() * text.spec_bytes().len(),
        paid(work_k(), old(memo).work(), final(memo).work(), start as int, end as int),
{
    let b = text.as_bytes();
    let len = b.len();
    proof {
        encode_utf8_valid_utf8(text@);
    }
    let ghost r0 = memo.reads@;
    let mut i = at;
    while len - i > 1 && b[i] == b'.' && is_letter(b[i + 1])
        invariant
            len == b@.len(),
            b@ == text.spec_bytes(),
            start < at <= i <= len,
            i == at || b@[i - 1] < 0x80u8,
            r0 <= memo.reads@ <= r0 + 2 * (i - at),
            memo.double == old(memo).double,
            memo.single == old(memo).single,
        decreases len - i,
    {
        let ghost ri = memo.reads@;
        // The `.` and the letter.
        memo.reads = Ghost(memo.reads@ + 2);
        count_reads(2);
        let mut j = i + 2;
        while j < len && is_name_byte(b[j])
            invariant
                len == b@.len(),
                i + 2 <= j <= len,
                b@[j - 1] < 0x80u8,
                memo.reads@ == ri + 2 + (j - (i + 2)),
                memo.double == old(memo).double,
                memo.single == old(memo).single,
            decreases len - j,
        {
            memo.reads = Ghost(memo.reads@ + 1);
            count_reads(1);
            j += 1;
        }
        // The byte that ends the part.
        memo.reads = Ghost(memo.reads@ + 1);
        count_reads(1);
        i = j;
    }
    // The bytes that end the parts.
    memo.reads = Ghost(memo.reads@ + 2);
    count_reads(2);
    let mut end = i;
    if i < len {
        memo.reads = Ghost(memo.reads@ + 1);
        count_reads(1);
        if b[i] == b'(' && transformer(b, start, i, &mut memo.reads) {
            end = i + 1;
        }
    }
    proof {
        if end == i + 1 {
            lemma_ascii_char(b@, i as int);
        } else if i > at {
            lemma_ascii_char(b@, i - 1);
        }
    }
    end
}

/// Whether `b[from..to]` is the name of a transformer libsinsp lexes with
/// its `(` (`TRANSFORMERS`). It compares the names of its length only, at
/// most three of them, so it reads at most three bytes for each of its own.
fn transformer(b: &[u8], from: usize, to: usize, read: &mut Ghost<int>) -> (r: bool)
    requires
        from <= to <= b@.len(),
    ensures
        old(read)@ <= final(read)@ <= old(read)@ + 3 * (to - from),
        final(read)@ <= old(read)@ + 24,
{
    let n = to - from;
    if n == 3 {
        if starts_with(b, from, to, b"b64", read) {
            return true;
        }
        if starts_with(b, from, to, b"len", read) {
            return true;
        }
        starts_with(b, from, to, b"val", read)
    } else if n == 4 {
        starts_with(b, from, to, b"join", read)
    } else if n == 6 {
        if starts_with(b, from, to, b"concat", read) {
            return true;
        }
        starts_with(b, from, to, b"getopt", read)
    } else if n == 7 {
        if starts_with(b, from, to, b"tolower", read) {
            return true;
        }
        starts_with(b, from, to, b"toupper", read)
    } else if n == 8 {
        starts_with(b, from, to, b"basename", read)
    } else {
        false
    }
}

/// Whether `b[at..end]` starts with `op`, ASCII. It reads at most `op`'s
/// bytes, none past `end`.
fn starts_with(b: &[u8], at: usize, end: usize, op: &[u8], read: &mut Ghost<int>) -> (r: bool)
    requires
        at <= end <= b@.len(),
    ensures
        r ==> at + op@.len() <= end && forall|j: int|
            0 <= j < op@.len() ==> #[trigger] b@[at + j] == op@[j],
        old(read)@ <= final(read)@ <= old(read)@ + (end - at),
        final(read)@ <= old(read)@ + op@.len(),
{
    if end - at < op.len() {
        return false;
    }
    let mut j = 0;
    while j < op.len()
        invariant
            at + op@.len() <= end <= b@.len(),
            j <= op@.len(),
            forall|i: int| 0 <= i < j ==> #[trigger] b@[at + i] == op@[i],
            read@ == old(read)@ + j,
        decreases op@.len() - j,
    {
        *read = Ghost(read@ + 1);
        count_reads(1);
        if b[at + j] != op[j] {
            return false;
        }
        j += 1;
    }
    true
}

/// A run of the lexer over a source of `n` bytes reads at most `work_c`
/// bytes for each, whatever its tokens: `ends` are where its tokens end and
/// `works[i]` the memo's work before token `i`, each scan paid for
/// (`chain_paid`, of `quote_scan` and `word_end`; a token no callback scans,
/// logos's regex alone, reads nothing the memo counts). The run is logos
/// calling each callback once at its token's start, in order, from where the
/// token before ended (`opentide_parse::lex`, the trusted driver model).
/// Two facts of the driver the model rests on: a scan that fails (an
/// unclosed quote) makes logos's error, which `lex_tokens` cuts to one
/// character and resumes after, so the failed scan is paid by its one-byte
/// token (`end = start + 1`), the quote the DFA consumed read again as the
/// next token's start; and every regex of `Token` looks at most three bytes
/// past the token it returns (the number's `1e+x`: `e`, `+` and the byte
/// that ends the failed exponent; `0x` then no hex digit reads two), so
/// logos's own matching is a constant per byte of its tokens, not counted.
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

/// A run of the callbacks over the source and the post-passes `lex_reading`
/// counts read at most `lex_c` bytes for each of the source: the run's reads
/// (`lex_reads_linear`) and the post-pass's (`post`, `lex_reading`). A rest
/// the post-pass lexes again is a run of its own over the rest, paid the
/// same way (`lex_reads_linear` of the rest); the rests of one post-pass are
/// disjoint pieces of its source.
pub proof fn lex_reads_total(n: int, ends: Seq<int>, works: Seq<Work>, post: int)
    requires
        0 <= n,
        chain_paid(work_k(), work_f(), n, ends, works),
        ends.len() == 0 ==> n == 0,
        ends.len() > 0 ==> ends.last() == n,
        post <= post_c() * n,
    ensures
        works.last().reads + post <= lex_c() * n,
{
    lex_reads_linear(n, ends, works);
}

} // verus!

verus! {

// The logos token, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExToken(Token);

/// The kind of a token, or of logos's error, and its text. Claims nothing:
/// the kind does not move a lexeme's span.
#[verifier::external_body]
fn token_kind(token: Result<Token, ()>, text: &str) -> rowan::SyntaxKind {
    match token {
        Ok(Token::Whitespace) => K::Whitespace,
        Ok(Token::QuotedString) => K::QuotedString,
        Ok(Token::Word) => {
            if text.ends_with('(') {
                K::TransformerName
            } else if text.contains('.') {
                K::FieldName
            } else {
                K::Identifier
            }
        }
        Ok(Token::Number) => K::Number,
        Ok(Token::LParen) => K::LParen,
        Ok(Token::RParen) => K::RParen,
        Ok(Token::LBracket) => K::LBracket,
        Ok(Token::RBracket) => K::RBracket,
        Ok(Token::Comma) => K::Comma,
        Ok(Token::Eq) => K::Eq,
        Ok(Token::Other) => K::Other,
        Err(()) => K::ErrorToken,
    }
    .raw()
}

/// Lexes `source`: the lexemes tile it (`tiled`).
pub(crate) fn lex(source: &str) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
{
    let mut reads: Ghost<int> = Ghost(0);
    lex_reading(source, &mut reads)
}

/// [`lex`], adding to `reads` the bytes of `source` its post-pass reads, the
/// post-passes of the words' rests it lexes again included: at most
/// `post_c` for each byte (#2711). The logos run's reads are its callbacks'
/// (`lex_reads_linear`).
fn lex_reading(source: &str, reads: &mut Ghost<int>) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + post_c() * source.spec_bytes().len(),
    decreases source.spec_bytes().len(), 3nat,
{
    split_glued_transformers(source, lex_unsplit(source), reads)
}

/// The lexemes of `source` logos and `opentide_parse::lex` give, before the
/// post-pass, on a memo of their own (logos's `extras`).
fn lex_unsplit(source: &str) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
{
    opentide_parse::lex::<Token>(source, token_kind)
}

/// The cuts the context-free lexer leaves to its caller, where libsinsp's
/// lexer reads on from the grammar's position:
///
/// - a transformer's name that touches a character of a bare string (`{val(`,
///   `5len(`) is the end of that string and a `(`: the grammar's bare string
///   stops at `(`, and a transformer's name starts a token. After the
///   operator `<` or `>` it is a transformer;
/// - a word right after a field or a transformer starts with the operator it
///   spells: `inv` is `in` and `v`, `existsand` is `exists` and `and`,
///   because libsinsp matches `exists` and the list operators as prefixes.
fn split_glued_transformers(source: &str, lexemes: Vec<Lexeme>, reads: &mut Ghost<int>) -> (r: Vec<Lexeme>)
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + post_c() * source.spec_bytes().len(),
    decreases source.spec_bytes().len(), 2nat,
{
    split_glued(source, &lexemes, reads)
}

} // verus!

/// The operators libsinsp lexes as a prefix of the word that starts where an
/// operator may stand (`lex_operator_list` without a trailing blank), in its
/// order: `exists`, then the list operators.
#[cfg(test)]
const PREFIX_OPERATORS: [&str; 4] = ["exists", "intersects", "in", "pmatch"];

verus! {

// The post-pass is proved with Verus (#2639, `.agents/skills/verus/SKILL.md`)
// over the lexemes' spans: when the lexemes it is given tile the source
// (in order, contiguous, non-empty, from 0 to its length, each ending on a
// char boundary), so do the ones it gives back. A split cuts a lexeme after
// ASCII bytes it read (an operator's letters, or before a transformer's
// `(`), so each cut is a char boundary; the rest of a word is lexed again on
// its own, and the lexer's lexemes of it tile it. Which kind a lexeme has
// and which word is a transformer only choose between cuts that each tile:
// the proof holds whatever they answer.

/// The spans of `ls`, in order.
pub open spec fn spans_of(ls: Seq<Lexeme>) -> Seq<(int, int)> {
    ls.map_values(|l: Lexeme| lexeme_span(l))
}

/// The span of `l`. Trusted: rowan's `TextRange` is outside the proof.
#[verifier::external_body]
fn span(l: &Lexeme) -> (r: (usize, usize))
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

/// The kind the post-pass gives a cut. Trusted to return; the tiling holds
/// whatever it answers.
#[verifier::external_body]
fn cut_kind(kind: Cut) -> rowan::SyntaxKind {
    match kind {
        Cut::Identifier => K::Identifier,
        Cut::LParen => K::LParen,
        Cut::TransformerName => K::TransformerName,
    }
    .raw()
}

/// The kinds the post-pass makes.
pub enum Cut {
    /// A name, or an operator cut off a word.
    Identifier,
    /// A transformer's `(`.
    LParen,
    /// A transformer's name and its `(`.
    TransformerName,
}

/// The kinds the post-pass asks about. Trusted to return; the proof holds
/// whatever they answer.
#[verifier::external_body]
fn kind_is(l: &Lexeme, kind: Asked) -> bool {
    let kinds: &[K] = match kind {
        Asked::TransformerName => &[K::TransformerName],
        Asked::Glues => &[K::Other, K::Number, K::LBracket, K::RBracket],
        Asked::Name => &[K::Identifier, K::FieldName],
        Asked::Identifier => &[K::Identifier],
        Asked::LParen => &[K::LParen],
        Asked::Whitespace => &[K::Whitespace],
        Asked::BeforeOperator => &[K::FieldName, K::RBracket, K::RParen],
        Asked::BeforeNumberOperator => &[K::Whitespace, K::FieldName, K::RBracket, K::RParen],
    };
    kinds.iter().any(|k| k.raw() == l.kind)
}

/// The kind questions of [`kind_is`].
pub enum Asked {
    /// A transformer's name with its `(`.
    TransformerName,
    /// A lexeme a transformer's name glues to: a bare string's piece.
    Glues,
    /// An identifier or a field.
    Name,
    /// An identifier.
    Identifier,
    /// A `(`.
    LParen,
    /// Blanks.
    Whitespace,
    /// What an operator may follow: a field, a `]` or a `)`.
    BeforeOperator,
    /// What a `<` or `>` that stands as an operator follows: blank, a field,
    /// a `]` or a `)`.
    BeforeNumberOperator,
}

/// Whether the last lexeme of `out`, whose spans tile `b[0..pos]`, is a `<`
/// or `>` that stands as an operator: after blank or a field, not in the
/// middle of a bare string. It reads one byte.
fn after_operator(b: &[u8], out: &[Lexeme], read: &mut Ghost<int>, Ghost(pos): Ghost<int>) -> (r: bool)
    requires
        tiles_between(spans_of(out@), b@, 0, pos),
        pos <= b@.len(),
        is_char_boundary(b@, 0),
    ensures
        old(read)@ <= final(read)@ <= old(read)@ + 1,
{
    let n = out.len();
    if n == 0 {
        return false;
    }
    let (s, e) = span(&out[n - 1]);
    proof {
        let sp = spans_of(out@);
        assert(sp[n - 1] == lexeme_span(out@[n - 1]));
        lemma_tiles_between_bounds(sp, b@, 0, pos, n - 1);
    }
    if e - s != 1 {
        return false;
    }
    *read = Ghost(read@ + 1);
    count_reads(1);
    if b[s] != b'<' && b[s] != b'>' {
        return false;
    }
    n == 1 || kind_is(&out[n - 2], Asked::BeforeNumberOperator)
}

/// Whether byte `k` of `p`, the bytes of `b` from `from` on, starts a
/// character is whether byte `from + k` of `b` does, inside the piece: both
/// are UTF-8, and a boundary is a byte that does not continue a character.
proof fn lemma_piece_boundary(b: Seq<u8>, p: Seq<u8>, from: int, k: int)
    requires
        valid_utf8(b),
        valid_utf8(p),
        0 <= from,
        from + p.len() <= b.len(),
        p =~= b.subrange(from, from + p.len()),
        0 < k < p.len(),
    ensures
        is_char_boundary(p, k) == is_char_boundary(b, from + k),
{
    is_char_boundary_iff_not_is_continuation_byte(p, k);
    is_char_boundary_iff_not_is_continuation_byte(b, from + k);
    assert(p[k] == b[from + k]);
}

/// The kind of `l`. Trusted to return; the lexeme it is copied to has the
/// span the proof gives it, whatever it answers.
#[verifier::external_body]
fn kind_of(l: &Lexeme) -> rowan::SyntaxKind {
    l.kind
}

/// The lexemes of `source[start..end]`, a word's rest, lexed on its own
/// (`lex`, whose lexemes tile the piece) and moved to `start`: they tile
/// `start..end`. The piece is shorter than the source (`start > 0`), so the
/// recursion through `lex` ends. Its post-pass reads at most `post_c` bytes
/// for each of the piece, added to `reads` (`lex_reading`).
fn relexed(source: &str, start: usize, end: usize, reads: &mut Ghost<int>) -> (r: Vec<Lexeme>)
    requires
        0 < start < end <= source.spec_bytes().len(),
        is_char_boundary(source.spec_bytes(), start as int),
        is_char_boundary(source.spec_bytes(), end as int),
    ensures
        tiles_between(spans_of(r@), source.spec_bytes(), start as int, end as int),
        old(reads)@ <= final(reads)@ <= old(reads)@ + post_c() * (end - start),
    decreases source.spec_bytes().len(), 0nat,
{
    let ghost bs = source.spec_bytes();
    proof {
        encode_utf8_valid_utf8(source@);
    }
    let (head, _) = source.split_at(end);
    proof {
        encode_utf8_valid_utf8(head@);
        lemma_piece_boundary(bs, head.spec_bytes(), 0, start as int);
    }
    let (_, piece) = head.split_at(start);
    let ghost ps = piece.spec_bytes();
    proof {
        encode_utf8_valid_utf8(piece@);
        is_char_boundary_start_end_of_seq(ps);
        assert(ps =~= bs.subrange(start as int, end as int));
    }
    let inner = lex_reading(piece, reads);
    let ghost is = spans_of(inner@);
    proof {
        assert(is =~= inner@.map_values(|l: Lexeme| lexeme_span(l)));
        assert(tiles_between(is, ps, 0, ps.len() as int));
    }
    let n = inner.len();
    let mut out: Vec<Lexeme> = Vec::new();
    let mut k: usize = 0;
    let ghost mut at: int = start as int;
    proof {
        assert(spans_of(out@) =~= Seq::<(int, int)>::empty());
    }
    while k < n
        invariant
            n == inner@.len(),
            is == spans_of(inner@),
            bs == source.spec_bytes(),
            ps =~= bs.subrange(start as int, end as int),
            valid_utf8(bs),
            valid_utf8(ps),
            0 < start < end <= bs.len(),
            is_char_boundary(bs, end as int),
            is_char_boundary(ps, 0),
            tiles_between(is, ps, 0, ps.len() as int),
            k <= n,
            tiles_between(spans_of(out@), bs, start as int, at),
            k < n ==> at == start + is[k as int].0,
            k == n ==> at == end,
        decreases n - k,
    {
        let lexeme = copied(&inner[k]);
        let (from, to) = span(&lexeme);
        proof {
            assert(is[k as int] == lexeme_span(inner@[k as int]));
            lemma_tiles_between_bounds(is, ps, 0, ps.len() as int, k as int);
            if to < ps.len() {
                lemma_piece_boundary(bs, ps, start as int, to as int);
            }
        }
        let ghost before = spans_of(out@);
        let ghost prev = out@;
        push_lexeme(&mut out, kind_of(&lexeme), start + from, start + to);
        proof {
            assert(out@ =~= prev.push(out@.last()));
            assert(spans_of(out@) =~= before + seq![(start + from as int, start + to as int)]);
            lemma_tiles_between_one(bs, at, start + to as int);
            lemma_tiles_between_append(
                before,
                seq![(start + from as int, start + to as int)],
                bs,
                start as int,
                at,
                start + to as int,
            );
            at = start + to as int;
            if k + 1 < n {
                assert(is[k as int].1 == is[k as int + 1].0);
            } else {
                assert(is.last() == is[k as int]);
            }
        }
        k += 1;
    }
    out
}

/// The length of the operator `b[at..end]` starts with, when the word goes
/// on after it: libsinsp matches `exists` and the list operators as
/// prefixes, the first of [`PREFIX_OPERATORS`] that is one, and a word that
/// is that operator alone is not cut. It reads at most 50 bytes: each
/// operator's (at most ten), and the check of the one it found.
#[expect(clippy::len_zero, reason = "Verus reads `len`, not `is_empty`")]
fn prefix_operator(b: &[u8], at: usize, end: usize, read: &mut Ghost<int>) -> (r: Option<usize>)
    requires
        at <= end <= b@.len(),
    ensures
        r matches Some(n) ==> 0 < n && at + n < end && forall|j: int|
            at <= j < at + n ==> #[trigger] b@[j] < 0x80u8,
        old(read)@ <= final(read)@ <= old(read)@ + 50,
{
    // libsinsp's order (`PREFIX_OPERATORS`; the differential test holds it).
    let ops: [&[u8]; 4] = [b"exists", b"intersects", b"in", b"pmatch"];
    let mut k: usize = 0;
    while k < 4
        invariant
            at <= end <= b@.len(),
            k <= 4,
            old(read)@ <= read@ <= old(read)@ + 10 * k,
        decreases 4 - k,
    {
        let op = ops[k];
        // The operators are at most ten bytes: the check is always true, and
        // says so.
        if op.len() <= 10 && starts_with(b, at, end, op, read) {
            // The operators are ASCII: the check is always true, and says so.
            if at + op.len() < end && op.len() > 0 && all_ascii(b, at, at + op.len(), read) {
                return Some(op.len());
            }
            return None;
        }
        k += 1;
    }
    None
}

/// Whether every byte of `b[from..to]` is ASCII. It reads each once.
fn all_ascii(b: &[u8], from: usize, to: usize, read: &mut Ghost<int>) -> (r: bool)
    requires
        from <= to <= b@.len(),
    ensures
        r ==> forall|j: int| from <= j < to ==> #[trigger] b@[j] < 0x80u8,
        old(read)@ <= final(read)@ <= old(read)@ + (to - from),
{
    let mut j = from;
    while j < to
        invariant
            from <= j <= to <= b@.len(),
            forall|i: int| from <= i < j ==> #[trigger] b@[i] < 0x80u8,
            read@ == old(read)@ + (j - from),
        decreases to - j,
    {
        *read = Ghost(read@ + 1);
        count_reads(1);
        if b[j] >= 0x80 {
            return false;
        }
        j += 1;
    }
    true
}

/// Pushes a new lexeme of `kind` over `pos..end` onto `out`, whose spans
/// tile `b[0..pos]`.
fn push_new(
    out: &mut Vec<Lexeme>,
    kind: Cut,
    pos: usize,
    end: usize,
    Ghost(b): Ghost<Seq<u8>>,
)
    requires
        tiles_between(spans_of(old(out)@), b, 0, pos as int),
        pos < end,
        is_char_boundary(b, end as int),
    ensures
        tiles_between(spans_of(final(out)@), b, 0, end as int),
{
    let ghost before = spans_of(out@);
    push_lexeme(out, cut_kind(kind), pos, end);
    proof {
        assert(out@ =~= old(out)@.push(out@.last()));
        assert(spans_of(out@) =~= before + seq![(pos as int, end as int)]);
        lemma_tiles_between_one(b, pos as int, end as int);
        lemma_tiles_between_append(before, seq![(pos as int, end as int)], b, 0, pos as int, end as int);
    };
}

/// Pushes `l` onto `out`, whose spans tile `b[0..pos]`, when `l` spans
/// `pos..end`.
fn push(out: &mut Vec<Lexeme>, l: Lexeme, Ghost(b): Ghost<Seq<u8>>, Ghost(pos): Ghost<int>)
    requires
        tiles_between(spans_of(old(out)@), b, 0, pos),
        lexeme_span(l).0 == pos,
        lexeme_span(l).0 < lexeme_span(l).1,
        is_char_boundary(b, lexeme_span(l).1),
    ensures
        tiles_between(spans_of(final(out)@), b, 0, lexeme_span(l).1),
{
    let ghost before = spans_of(out@);
    out.push(l);
    proof {
        assert(spans_of(out@) =~= before + seq![lexeme_span(l)]);
        lemma_tiles_between_one(b, lexeme_span(l).0, lexeme_span(l).1);
        lemma_tiles_between_append(before, seq![lexeme_span(l)], b, 0, pos, lexeme_span(l).1);
    };
}

/// The cuts the context-free lexer leaves to its caller (see the comment on
/// [`split_glued_transformers`]), over the lexemes' spans: when `lexemes`
/// tile `source`, so do the lexemes it returns.
#[verifier::rlimit(40)]
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    clippy::len_zero,
    reason = "one loop with the proof of each cut beside it; Verus reads `len`, not `is_empty`"
)]
fn split_glued(source: &str, lexemes: &[Lexeme], reads: &mut Ghost<int>) -> (r: Vec<Lexeme>)
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + post_c() * source.spec_bytes().len(),
    decreases source.spec_bytes().len(), 1nat,
{
    proof {
        assert(spans_of(lexemes@) =~= lexemes@.map_values(|l: Lexeme| lexeme_span(l)));
    }
    let b = source.as_bytes();
    let ghost bs = source.spec_bytes();
    proof {
        encode_utf8_valid_utf8(source@);
    }
    let n = lexemes.len();
    let mut out: Vec<Lexeme> = Vec::with_capacity(n);
    let mut k: usize = 0;
    // Where the lexemes taken end: `lexemes[k]` starts there.
    let ghost mut pos: int = 0;
    // The bytes of the source read.
    let mut read: Ghost<int> = Ghost(0);
    // Whether the last lexeme of `out` that is not blank is a field, a `]` or
    // a `)`: a word after one starts with the operator it spells.
    let mut operand = false;
    proof {
        assert(spans_of(out@) =~= Seq::<(int, int)>::empty());
    }
    while k < n
        invariant
            n == lexemes@.len(),
            b@ == bs,
            bs == source.spec_bytes(),
            vstd::utf8::valid_utf8(bs),
            k <= n,
            tiles_between(spans_of(lexemes@), bs, 0, bs.len() as int),
            tiles_between(spans_of(out@), bs, 0, pos),
            k < n ==> pos == lexeme_span(lexemes@[k as int]).0,
            k == n ==> pos == bs.len(),
            0 <= pos <= bs.len(),
            0 <= read@ <= post_c() * pos,
        decreases n - k,
    {
        let ghost read0 = read@;
        let l = copied(&lexemes[k]);
        let (start, end) = span(&l);
        proof {
            let sp = spans_of(lexemes@);
            assert(sp[k as int] == lexeme_span(lexemes@[k as int]));
            if k + 1 < n {
                assert(sp[k as int + 1] == lexeme_span(lexemes@[k as int + 1]));
                // Every span ends before the source does.
                lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, k as int);
            } else {
                assert(sp.last() == sp[k as int]);
            }
            lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, k as int);
        }
        let touching = out.len() > 0 && span(&out[out.len() - 1]).1 == start && kind_is(
            &out[out.len() - 1],
            Asked::Glues,
        );
        let mut taken = 1;
        let mut glued = kind_is(&l, Asked::TransformerName) && touching;
        if glued {
            glued = !after_operator(b, out.as_slice(), &mut read, Ghost(pos));
        }
        if glued && end - start >= 2 {
            read = Ghost(read@ + 1);
            count_reads(1);
            glued = b[end - 1] == b'(';
        } else {
            glued = false;
        }
        proof {
            assert(start < end);
            assert(0 <= read@ - read0 <= 2);
        }
        if glued {
            // `{val(`: the end of a bare string, and a `(`.
            let paren = end - 1;
            proof {
                lemma_ascii_char(bs, paren as int);
            }
            push_new(&mut out, Cut::Identifier, start, paren, Ghost(bs));
            push_new(&mut out, Cut::LParen, paren, end, Ghost(bs));
            operand = false;
        } else {
            let op = if kind_is(&l, Asked::Name) && operand {
                prefix_operator(b, start, end, &mut read)
            } else {
                None
            };
            proof {
                assert(0 <= read@ - read0 <= 52);
            }
            if let Some(op) = op {
                // `inv`: the operator `in`, then the rest of the word.
                let cut = start + op;
                proof {
                    lemma_ascii_char(bs, cut as int - 1);
                }
                push_new(&mut out, Cut::Identifier, start, cut, Ghost(bs));
                operand = false;
                // `inval(`: the operator and a transformer.
                let paren = k + 1 < n && kind_is(&l, Asked::Identifier) && kind_is(&lexemes[k + 1], Asked::LParen)
                    && span(&lexemes[k + 1]).0 == end;
                let ghost next_end: int = if k + 1 < n { lexeme_span(lexemes@[k as int + 1]).1 } else { 0 };
                proof {
                    if paren {
                        let sp = spans_of(lexemes@);
                        assert(sp[k as int + 1] == lexeme_span(lexemes@[k as int + 1]));
                        lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, k as int + 1);
                    }
                }
                let named = if paren {
                    transformer(b, cut, end, &mut read)
                } else {
                    false
                };
                proof {
                    assert(start < cut < end);
                    assert(0 <= read@ - read0 <= 76);
                }
                if named {
                    let paren_end = span(&lexemes[k + 1]).1;
                    push_new(&mut out, Cut::TransformerName, cut, paren_end, Ghost(bs));
                } else {
                    // The rest is lexed on its own: `x`, `x.y`, `1` and `e`,
                    // `_` and `a`.
                    let ghost before_rest = read@;
                    let rest = relexed(source, cut, end, &mut read);
                    proof {
                        // Each piece pays for its own post-pass; this lexeme's
                        // cut, one byte at least, pays for the 76 above.
                        assert(post_c() == 80);
                        assert(0 <= read@ - read0 <= 76 + 80 * (end - cut));
                        assert(read@ - read0 <= post_c() * (end - start));
                    }
                    let ghost rs = spans_of(rest@);
                    let ghost mut at: int = cut as int;
                    let mut r = 0;
                    while r < rest.len()
                        invariant
                            rs == spans_of(rest@),
                            tiles_between(rs, bs, cut as int, end as int),
                            r <= rest@.len(),
                            tiles_between(spans_of(out@), bs, 0, at),
                            r < rest@.len() ==> rs[r as int].0 == at,
                            r == rest@.len() ==> at == end,
                            0 <= read@ - read0 <= post_c() * (end - start),
                        decreases rest@.len() - r,
                    {
                        proof {
                            assert(rs[r as int] == lexeme_span(rest@[r as int]));
                            if r + 1 < rest@.len() {
                                assert(rs[r as int].1 == rs[r as int + 1].0);
                            } else {
                                assert(rs.last() == rs[r as int]);
                            }
                        }
                        operand = operand_after(operand, &rest[r]);
                        push(&mut out, copied(&rest[r]), Ghost(bs), Ghost(at));
                        proof {
                            at = rs[r as int].1;
                        }
                        r += 1;
                    }
                    if paren {
                        operand = operand_after(operand, &lexemes[k + 1]);
                        push(&mut out, copied(&lexemes[k + 1]), Ghost(bs), Ghost(end as int));
                    }
                }
                if paren {
                    taken = 2;
                }
            } else {
                operand = operand_after(operand, &l);
                push(&mut out, l, Ghost(bs), Ghost(pos));
            }
        }
        proof {
            // At most 76 reads for the lexeme's checks (2 for the glued
            // transformer, 50 for the operators, 24 for a transformer after
            // one), and `post_c` for each byte of the rest lexed again.
            assert(read@ - read0 <= post_c() * (end - start));
            pos = if taken == 2 { lexeme_span(lexemes@[k as int + 1]).1 } else { end as int };
            let sp = spans_of(lexemes@);
            let next = (k + taken) as int;
            if next < n {
                assert(sp[next] == lexeme_span(lexemes@[next]));
                assert(sp[next - 1].1 == sp[next].0);
                assert(sp[next - 1] == lexeme_span(lexemes@[next - 1]));
            } else {
                assert(sp.last() == sp[n - 1]);
                assert(sp[n - 1] == lexeme_span(lexemes@[n - 1]));
            }
        }
        k += taken;
    }
    proof {
        assert(spans_of(out@) =~= out@.map_values(|l: Lexeme| lexeme_span(l)));
    }
    *reads = Ghost(reads@ + read@);
    out
}

/// Whether, `l` pushed, the last lexeme not blank is a field, a `]` or a
/// `)`: `was` when `l` is blank. The post-pass keeps it as it pushes, where
/// it walked back over the blanks of its output before each name.
fn operand_after(was: bool, l: &Lexeme) -> bool {
    if kind_is(l, Asked::Whitespace) {
        was
    } else {
        kind_is(l, Asked::BeforeOperator)
    }
}

} // verus!

/// Whether the last lexeme of `out` is a `<` or `>` that stands as an
/// operator: after blank or a field, not in the middle of a bare string.
#[cfg(test)]
fn after_number_operator(source: &str, out: &[Lexeme]) -> bool {
    let Some((last, before)) = out.split_last().map(|(l, rest)| (l, rest.last())) else {
        return false;
    };
    let is = |l: &Lexeme, c: &str| source.get(std::ops::Range::<usize>::from(l.range)) == Some(c);
    (is(last, "<") || is(last, ">"))
        && before.is_none_or(|before| {
            [K::Whitespace, K::FieldName, K::RBracket, K::RParen]
                .map(K::raw)
                .contains(&before.kind)
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Reading a quoted string adds the bytes it read to the work count (`READS`), on top of
    /// what was read before: the count of a text with a string is the count of the text
    /// without it and the string's bytes, whatever the thread had counted already.
    #[test]
    fn quoted_strings_add_to_the_bytes_scanned() {
        let reading = |source: &str| {
            let before = READS.get();
            let _ = driven(source);
            READS.get() - before
        };
        let plain = reading("a = ");
        assert_eq!(reading("a = \"bc\"") - plain, 3, "one double-quoted string");
        assert_eq!(reading("a = 'bc'") - plain, 3, "one single-quoted string");
    }

    /// The lexemes logos and the driver give, before the post-pass.
    fn driven(source: &str) -> Vec<Lexeme> {
        lex_unsplit(source)
    }

    /// The post-pass as it was before the proof (#2639).
    fn split_glued_transformers_as_before(source: &str, lexemes: Vec<Lexeme>) -> Vec<Lexeme> {
        let glues = |kind: rowan::SyntaxKind| {
            [K::Other, K::Number, K::LBracket, K::RBracket]
                .map(K::raw)
                .contains(&kind)
        };
        let text = |l: &Lexeme| {
            source
                .get(std::ops::Range::<usize>::from(l.range))
                .unwrap_or("")
        };
        let mut out: Vec<Lexeme> = Vec::with_capacity(lexemes.len());
        let mut lexemes = lexemes.into_iter().peekable();
        while let Some(l) = lexemes.next() {
            let touching = out
                .last()
                .is_some_and(|prev| prev.range.end() == l.range.start() && glues(prev.kind));
            if l.kind == K::TransformerName.raw()
                && touching
                && !after_number_operator(source, &out)
            {
                let paren = l.range.end() - rowan::TextSize::from(1);
                out.push(Lexeme {
                    kind: K::Identifier.raw(),
                    range: rowan::TextRange::new(l.range.start(), paren),
                });
                out.push(Lexeme {
                    kind: K::LParen.raw(),
                    range: rowan::TextRange::new(paren, l.range.end()),
                });
            } else if (l.kind == K::Identifier.raw() || l.kind == K::FieldName.raw())
                && out
                    .iter()
                    .rev()
                    .find(|prev| prev.kind != K::Whitespace.raw())
                    .is_some_and(|prev| {
                        [K::FieldName, K::RBracket, K::RParen]
                            .map(K::raw)
                            .contains(&prev.kind)
                    })
                && let Some(op) = PREFIX_OPERATORS
                    .iter()
                    .find(|op| text(&l).starts_with(**op))
                && text(&l).len() > op.len()
            {
                let cut = l.range.start() + rowan::TextSize::try_from(op.len()).unwrap_or_default();
                out.push(Lexeme {
                    kind: K::Identifier.raw(),
                    range: rowan::TextRange::new(l.range.start(), cut),
                });
                let rest = rowan::TextRange::new(cut, l.range.end());
                // `inval(`: the operator and a transformer.
                let paren = lexemes.next_if(|next| {
                    l.kind == K::Identifier.raw()
                        && next.kind == K::LParen.raw()
                        && next.range.start() == l.range.end()
                });
                match paren {
                    Some(paren)
                        if TRANSFORMERS.contains(
                            &source
                                .get(std::ops::Range::<usize>::from(rest))
                                .unwrap_or(""),
                        ) =>
                    {
                        out.push(Lexeme {
                            kind: K::TransformerName.raw(),
                            range: rowan::TextRange::new(cut, paren.range.end()),
                        });
                    }
                    paren => {
                        // The rest is lexed on its own: `x`, `x.y`, `1` and `e`,
                        // `_` and `a`.
                        let piece = source
                            .get(std::ops::Range::<usize>::from(rest))
                            .unwrap_or("");
                        out.extend(lex(piece).into_iter().map(|inner| Lexeme {
                            kind: inner.kind,
                            range: inner.range + cut,
                        }));
                        out.extend(paren);
                    }
                }
            } else {
                out.push(l);
            }
        }
        out
    }

    #[test]
    fn the_proved_post_pass_is_the_one_before_it() {
        let alphabet = [
            "in",
            "inv",
            "exists",
            "intersects",
            "pmatch",
            "val",
            "len",
            "(",
            ")",
            "[",
            "]",
            "<",
            ">",
            " ",
            "a.b",
            "x",
            "1",
            "_",
            ".",
            "é",
            "{",
            "\"",
            ",",
        ];
        let mut all = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..4 {
            let mut next = Vec::new();
            for p in &frontier {
                for a in alphabet {
                    next.push(format!("{p}{a}"));
                }
            }
            all.extend(next.iter().cloned());
            frontier = next;
        }
        for source in &all {
            let lexemes = driven(source);
            assert_eq!(
                split_glued_transformers(source, lexemes.clone(), &mut Ghost::assume_new()),
                split_glued_transformers_as_before(source, lexemes),
                "{source:?}"
            );
        }
    }

    /// The lexer as it was before the work bound (#2711): the `word` callback
    /// as it was, over `remainder`, and the quote scan with no memo (the memo
    /// answers as the scan without it: `quote_end`'s proof, and
    /// `remembered_failures_agree_with_a_scan_from_each_quote`).
    #[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
    enum OldToken {
        #[regex(r"[ \t\r\n\x0b\x0c\x08]+")]
        Whitespace,
        #[token("\"", |lex| old_quoted(lex, b'"'))]
        #[token("'", |lex| old_quoted(lex, b'\''))]
        QuotedString,
        #[regex(r"[A-Za-z][A-Za-z0-9_]*", old_word)]
        Word,
        #[regex(r"0[xX][0-9a-fA-F]+")]
        #[regex(r"[+-]?[0-9]+(\.[0-9]*)?([eE][+-][0-9]+)?")]
        Number,
        #[token("(")]
        LParen,
        #[token(")")]
        RParen,
        #[token("[")]
        LBracket,
        #[token("]")]
        RBracket,
        #[token(",")]
        Comma,
        #[token("=")]
        Eq,
        #[regex("[^ \t\r\n\x0b\x0c\x08\"'()\\[\\],=A-Za-z0-9]")]
        Other,
    }

    fn old_word(lex: &mut logos::Lexer<'_, OldToken>) {
        let mut taken = 0;
        loop {
            let rest = lex.remainder().as_bytes();
            let Some((&b'.', after)) = rest.get(taken..).and_then(<[u8]>::split_first) else {
                break;
            };
            if !after.first().is_some_and(u8::is_ascii_alphabetic) {
                break;
            }
            let part = after
                .iter()
                .take_while(|b| b.is_ascii_alphanumeric() || **b == b'_')
                .count();
            taken += 1 + part;
        }
        lex.bump(taken);
        let name = lex.slice();
        if lex.remainder().starts_with('(') && TRANSFORMERS.contains(&name) {
            lex.bump(1);
        }
    }

    fn old_quoted(lex: &mut logos::Lexer<'_, OldToken>, delimiter: u8) -> bool {
        let mut prev = delimiter;
        let end = lex.remainder().bytes().enumerate().find_map(|(i, b)| {
            let closes = b == delimiter && prev != b'\\';
            prev = b;
            closes.then_some(i + 1)
        });
        end.is_some_and(|n| {
            lex.bump(n);
            true
        })
    }

    fn old_kind(token: Result<OldToken, ()>, text: &str) -> rowan::SyntaxKind {
        let new = match token {
            Ok(OldToken::Whitespace) => Ok(Token::Whitespace),
            Ok(OldToken::QuotedString) => Ok(Token::QuotedString),
            Ok(OldToken::Word) => Ok(Token::Word),
            Ok(OldToken::Number) => Ok(Token::Number),
            Ok(OldToken::LParen) => Ok(Token::LParen),
            Ok(OldToken::RParen) => Ok(Token::RParen),
            Ok(OldToken::LBracket) => Ok(Token::LBracket),
            Ok(OldToken::RBracket) => Ok(Token::RBracket),
            Ok(OldToken::Comma) => Ok(Token::Comma),
            Ok(OldToken::Eq) => Ok(Token::Eq),
            Ok(OldToken::Other) => Ok(Token::Other),
            Err(()) => Err(()),
        };
        token_kind(new, text)
    }

    /// Every text of up to `len` of `pieces`.
    fn texts(pieces: &[&str], len: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..len {
            let mut next = Vec::new();
            for p in &frontier {
                for a in pieces {
                    next.push(format!("{p}{a}"));
                }
            }
            all.extend(next.iter().cloned());
            frontier = next;
        }
        all
    }

    /// The proved scans (`word_end`, `transformer`, `quote_scan` with its
    /// memo in logos's `extras`) cut what the callbacks before them cut:
    /// every text of up to five of 13 pieces, about 400,000.
    #[test]
    fn the_proved_scans_are_the_ones_before_them() {
        let pieces = [
            "a", ".", "(", "len", "val", "tolower", "x1", "_", " ", "\"", "\\", "é", "'",
        ];
        let all = texts(&pieces, 5);
        assert!(all.len() > 390_000, "{}", all.len());
        for source in &all {
            assert_eq!(
                lex_unsplit(source),
                opentide_parse::lex::<OldToken>(source, old_kind),
                "{source:?}"
            );
        }
    }

    /// The run-time count of the bytes the scans read (`count_reads`, bumped
    /// where the ghost counts are) is within `lex_c`, 90, for each byte of
    /// hostile texts: a memo left out, or a scan from the wrong offset, reads
    /// each opener to the end, thousands of times the bound here.
    #[test]
    fn the_counted_reads_are_linear() {
        let n = 20_000;
        for source in [
            format!("a.b = \"{}", "\\\"".repeat(n)),
            format!("a.b = '{}", "\\'".repeat(n)),
            format!("a.b = '{} and c.d = 'x' and e.f = \"y\"", "\\'".repeat(n)),
            "\"".repeat(n),
            "'\"".repeat(n),
            "a.".repeat(n),
            "a.b".repeat(n),
            "len(".repeat(n),
            "tolowe(".repeat(n),
            format!("a.b {}", "inv ".repeat(n)),
            format!("a.b {}", "intersectsx.y ".repeat(n)),
            format!("a.b {}", "intolower( ".repeat(n)),
            format!("a.b {}", "inbasename( ".repeat(n)),
            format!("{{{}", "val(".repeat(n)),
            "< val(".repeat(n),
            format!("a.b in{}", "x".repeat(n)),
            format!("{}x", "a.".repeat(n)),
        ] {
            READS.set(0);
            let lexemes = lex(&source);
            let reads = READS.get();
            assert!(!lexemes.is_empty());
            assert!(
                reads <= 90 * source.len(),
                "{reads} bytes read for {} bytes: {:?}",
                source.len(),
                source.get(..20)
            );
        }
    }

    const MILLION: usize = 1_000_000;

    /// `tests/long_runs.rs`'s million openers, counted (`count_reads`).
    fn million_openers() -> Vec<String> {
        let mut all = Vec::new();
        for quote in ["\"", "'"] {
            all.push(format!(
                "a.b = {quote}{}",
                format!("\\{quote}").repeat(MILLION / 2)
            ));
            all.push(format!(
                "a.b = {quote}{} and c.d = 'x' and e.f = \"y\"",
                format!("\\{quote}").repeat(MILLION / 2)
            ));
            all.push(quote.repeat(MILLION));
        }
        all
    }

    /// `tests/long_runs.rs`'s million words, cuts and transformers, counted.
    fn million_words() -> Vec<String> {
        vec![
            "a.".repeat(MILLION / 2),
            "a.b".repeat(MILLION / 3),
            "len(".repeat(MILLION / 4),
            format!("a.b {}", "inv ".repeat(MILLION / 4)),
            format!("a.b {}", "existsin.x ".repeat(MILLION / 11)),
            format!("a.b {}", "intolower( ".repeat(MILLION / 11)),
            format!("{{{}", "val(".repeat(MILLION / 4)),
            "< val(".repeat(MILLION / 6),
        ]
    }

    /// The bytes `lex` reads of `source`, counted.
    fn counted(source: &str) -> usize {
        READS.set(0);
        assert!(!lex(source).is_empty());
        READS.get()
    }

    /// Found by review (#2366), #2377: each quote of an unterminated string
    /// of escaped quotes scanned to the end of the text for a closing one.
    /// The bytes the scans read are counted, not timed: a million openers
    /// are read about once (measured: at most 1.0 per byte; the bound is the
    /// old test's 2), each a scan to the end without the memo.
    #[test]
    fn a_million_unterminated_openers_are_read_once() {
        for source in million_openers() {
            let reads = counted(&source);
            assert!(
                reads <= 2 * source.len(),
                "{reads} bytes read for {}: {:?}",
                source.len(),
                source.get(..12)
            );
        }
    }

    /// A word's parts, a transformer's `(` and the post-pass's cuts, a
    /// million bytes of each: each reads its own bytes about twice (measured:
    /// at most 2.09 per byte, `existsin.x`; the bound is 2.25, the proved one
    /// 90).
    #[test]
    fn a_million_words_and_cuts_are_read_about_twice() {
        for source in million_words() {
            let reads = counted(&source);
            assert!(
                4 * reads <= 9 * source.len(),
                "{reads} bytes read for {}: {:?}",
                source.len(),
                source.get(..12)
            );
        }
    }

    /// The proved transformer check is the list's: every name, and every
    /// name with a letter changed, dropped or added.
    #[test]
    fn the_transformer_check_is_the_lists() {
        let mut names: Vec<String> = Vec::new();
        for t in TRANSFORMERS {
            names.push(t.to_owned());
            names.push(format!("{t}s"));
            names.push(t.get(1..).unwrap().to_owned());
            names.push(t.get(..t.len() - 1).unwrap().to_owned());
            for i in 0..t.len() {
                let mut v = t.as_bytes().to_vec();
                v[i] = b'x';
                names.push(String::from_utf8(v).unwrap());
            }
        }
        names.extend(["", "x", "in", "exists", "LEN", "Val"].map(str::to_owned));
        for name in &names {
            let text = format!(" {name} ");
            let mut read = Ghost::assume_new();
            assert_eq!(
                transformer(text.as_bytes(), 1, 1 + name.len(), &mut read),
                TRANSFORMERS.contains(&name.as_str()),
                "{name:?}"
            );
        }
    }

    fn kinds(source: &str) -> Vec<(SyntaxKind, &str)> {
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
    fn names_numbers_and_transformers() {
        assert_eq!(
            kinds("proc.aname[2] tolower(x) len a.b. 0x1F -1.5e+3"),
            vec![
                (K::FieldName, "proc.aname"),
                (K::LBracket, "["),
                (K::Number, "2"),
                (K::RBracket, "]"),
                (K::Whitespace, " "),
                (K::TransformerName, "tolower("),
                (K::Identifier, "x"),
                (K::RParen, ")"),
                (K::Whitespace, " "),
                (K::Identifier, "len"),
                (K::Whitespace, " "),
                (K::FieldName, "a.b"),
                (K::Other, "."),
                (K::Whitespace, " "),
                (K::Number, "0x1F"),
                (K::Whitespace, " "),
                (K::Number, "-1.5e+3"),
            ]
        );
        // `xtolower(` is one word, not a transformer.
        assert_eq!(kinds("xtolower(")[0], (K::Identifier, "xtolower"));
    }

    #[test]
    fn a_transformer_touching_a_string_is_its_end_and_a_paren() {
        assert_eq!(
            kinds("{val(x"),
            vec![
                (K::Other, "{"),
                (K::Identifier, "val"),
                (K::LParen, "("),
                (K::Identifier, "x"),
            ]
        );
        assert_eq!(kinds(" val(")[1], (K::TransformerName, "val("));
    }

    #[test]
    fn quotes_close_unless_escaped() {
        assert_eq!(kinds(r#""a\"b" 'c'"#)[0], (K::QuotedString, r#""a\"b""#));
        assert_eq!(kinds(r#""""#), vec![(K::QuotedString, r#""""#)]);
        // libsinsp: a quote after a backslash never closes, even `"\\"`.
        assert_eq!(kinds(r#""a\\""#)[0].0, K::ErrorToken);
        assert_eq!(kinds("\"abc")[0].0, K::ErrorToken);
        assert_eq!(kinds("'it's'")[0], (K::QuotedString, "'it'"));
    }

    /// The first byte of each quote's lexeme is judged as libsinsp's scan
    /// judges it, whatever the failed scans before it remembered: every text of
    /// up to seven bytes of quotes, backslashes and blanks.
    #[test]
    fn remembered_failures_agree_with_a_scan_from_each_quote() {
        // The scan with no memory: from the quote, to the first delimiter no
        // backslash comes before (the opening quote counts as the byte before
        // the first one).
        let naive = |rest: &str, delimiter: u8| {
            let mut prev = delimiter;
            rest.bytes().enumerate().find_map(|(i, b)| {
                let closes = b == delimiter && prev != b'\\';
                prev = b;
                closes.then_some(i + 1)
            })
        };
        let alphabet = ['"', '\'', '\\', 'a', ' '];
        let mut checked = 0;
        for len in 1..=7_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for l in lex(&source) {
                    let start = usize::from(l.range.start());
                    let end = usize::from(l.range.end());
                    let Some(&delimiter) = source.as_bytes().get(start) else {
                        continue;
                    };
                    if !matches!(delimiter, b'"' | b'\'') {
                        continue;
                    }
                    checked += 1;
                    let rest = source.get(start + 1..).unwrap_or_default();
                    match naive(rest, delimiter) {
                        Some(n) => assert_eq!(
                            (l.kind, end),
                            (K::QuotedString.raw(), start + 1 + n),
                            "{source:?} at {start}"
                        ),
                        None => assert_eq!(
                            (l.kind, end),
                            (K::ErrorToken.raw(), start + 1),
                            "{source:?} at {start}"
                        ),
                    }
                }
            }
        }
        assert!(checked > 100_000, "{checked}");
    }
}
