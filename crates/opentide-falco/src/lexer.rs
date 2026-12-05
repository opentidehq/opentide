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
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary};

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
/// (`split_glued`), the rest of a word it lexes again included.
pub open spec fn post_c() -> int {
    20
}

/// The bytes `lex` reads, at most, for each byte of the source: the run and
/// its post-pass (`lex_reads_total`).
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
    /// The bytes the scan read (ghost).
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "ghost: read by the proof alone")
    )]
    pub read: Ghost<int>,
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
            && r.read@ == e - m,
        r.end is None ==> first_close(text.spec_bytes(), d, m as int) is None,
        // A scan that reads is the first of its memo: from nothing it remembers
        // where it started, and one the memo covers reads nothing.
        r.end is None ==> if text.spec_bytes().len() - m <= left {
            r.read@ == 0 && r.left == left
        } else {
            r.read@ == text.spec_bytes().len() - m && r.left == text.spec_bytes().len() - m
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
        return Scan { end: None, read: Ghost(0), left };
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
            return Scan { end: Some(i + 1), read: Ghost(i + 1 - m), left };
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
    Scan { end: None, read: Ghost(len - m), left: len - m }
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
    memo.reads = Ghost(memo.reads@ + scan.read@);
    scan.end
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
            j += 1;
        }
        // The byte that ends the part.
        memo.reads = Ghost(memo.reads@ + 1);
        i = j;
    }
    // The bytes that end the parts.
    memo.reads = Ghost(memo.reads@ + 2);
    let mut end = i;
    if i < len {
        memo.reads = Ghost(memo.reads@ + 1);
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

/// `lex` reads at most `lex_c` bytes for each of the source: the run's reads
/// (`lex_reads_linear`) and the post-pass's (`split_glued`).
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

/// Lexes `source`.
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    split_glued_transformers(source, lex_unsplit(source))
}

/// The lexemes of `source` logos and `opentide_parse::lex` give, before the
/// post-pass, each run on a memo of its own.
fn lex_unsplit(source: &str) -> Vec<Lexeme> {
    opentide_parse::lex::<Token>(source, |token, text| {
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
    })
}

/// The operators libsinsp lexes as a prefix of the word that starts where an
/// operator may stand (`lex_operator_list` without a trailing blank), in its
/// order: `exists`, then the list operators.
#[cfg(test)]
const PREFIX_OPERATORS: [&str; 4] = ["exists", "intersects", "in", "pmatch"];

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
fn split_glued_transformers(source: &str, lexemes: Vec<Lexeme>) -> Vec<Lexeme> {
    split_glued(source, &lexemes).0
}

/// A byte offset as a [`rowan::TextSize`]; a source past 4 GiB is clamped.
fn offset(n: usize) -> rowan::TextSize {
    rowan::TextSize::from(u32::try_from(n).unwrap_or(u32::MAX))
}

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
    if b[s] != b'<' && b[s] != b'>' {
        return false;
    }
    n == 1 || kind_is(&out[n - 2], Asked::BeforeNumberOperator)
}

/// The bytes `relexed` reads: its run of the lexer over the piece.
pub uninterp spec fn relex_reads(b: Seq<u8>, start: int, end: int) -> int;

/// The lexemes of `source[start..end]`, a word's rest, lexed on its own by
/// logos's run (`lex_unsplit`: the rest of a word has no `(`, `)`, `]` or
/// blank, so the post-pass would cut nothing in it) and moved to `start`.
/// Trusted: they tile it, which `opentide_parse::lex` proves (`lex_tokens`),
/// and the run reads at most `work_c` bytes for each of the piece
/// (`lex_reads_linear`, under the driver model; docs/internal/proofs.md).
#[verifier::external_body]
fn relexed(source: &str, start: usize, end: usize) -> (r: Vec<Lexeme>)
    requires
        start < end <= source.spec_bytes().len(),
        is_char_boundary(source.spec_bytes(), start as int),
        is_char_boundary(source.spec_bytes(), end as int),
    ensures
        tiles_between(spans_of(r@), source.spec_bytes(), start as int, end as int),
        0 <= relex_reads(source.spec_bytes(), start as int, end as int) <= work_c() * (end - start),
{
    let shift = offset(start);
    lex_unsplit(source.get(start..end).unwrap_or(""))
        .into_iter()
        .map(|inner| Lexeme { kind: inner.kind, range: inner.range + shift })
        .collect()
}

/// The length of the operator `b[at..end]` starts with, when the word goes
/// on after it: libsinsp matches `exists` and the list operators as
/// prefixes, the first of [`PREFIX_OPERATORS`] that is one, and a word that
/// is that operator alone is not cut. It reads each byte of the word at
/// most five times: four operators, and the check of the one it found.
#[expect(clippy::len_zero, reason = "Verus reads `len`, not `is_empty`")]
fn prefix_operator(b: &[u8], at: usize, end: usize, read: &mut Ghost<int>) -> (r: Option<usize>)
    requires
        at <= end <= b@.len(),
    ensures
        r matches Some(n) ==> 0 < n && at + n < end && forall|j: int|
            at <= j < at + n ==> #[trigger] b@[j] < 0x80u8,
        old(read)@ <= final(read)@ <= old(read)@ + 5 * (end - at),
{
    // libsinsp's order (`PREFIX_OPERATORS`; the differential test holds it).
    let ops: [&[u8]; 4] = [b"exists", b"intersects", b"in", b"pmatch"];
    let ghost w = end - at;
    let mut k: usize = 0;
    while k < 4
        invariant
            at <= end <= b@.len(),
            w == end - at,
            k <= 4,
            old(read)@ <= read@ <= old(read)@ + (k as int) * w,
        decreases 4 - k,
    {
        let op = ops[k];
        let ghost before = read@;
        let found = starts_with(b, at, end, op, read);
        proof {
            assert((k as int + 1) * w == (k as int) * w + w) by (nonlinear_arith);
            assert((k as int) * w <= 3 * w) by (nonlinear_arith)
                requires k < 4, w >= 0;
        }
        if found {
            // The operators are ASCII: the check is always true, and says so.
            if at + op.len() < end && op.len() > 0 && all_ascii(b, at, at + op.len(), read) {
                return Some(op.len());
            }
            return None;
        }
        k += 1;
    }
    proof {
        assert((k as int) * w <= 4 * w) by (nonlinear_arith)
            requires k <= 4, w >= 0;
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
fn split_glued(source: &str, lexemes: &[Lexeme]) -> (r: (Vec<Lexeme>, Ghost<int>))
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(r.0@, source.spec_bytes()),
        0 <= r.1@ <= post_c() * source.spec_bytes().len(),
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
                assert(0 <= read@ - read0 <= 2 + 5 * (end - start));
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
                    assert(0 <= read@ - read0 <= 2 + 5 * (end - start) + 3 * (end - cut));
                }
                if named {
                    let paren_end = span(&lexemes[k + 1]).1;
                    push_new(&mut out, Cut::TransformerName, cut, paren_end, Ghost(bs));
                } else {
                    // The rest is lexed on its own: `x`, `x.y`, `1` and `e`,
                    // `_` and `a`.
                    let rest = relexed(source, cut, end);
                    let ghost before_rest = read@;
                    read = Ghost(read@ + relex_reads(bs, cut as int, end as int));
                    proof {
                        assert(work_c() == 10);
                        assert(0 <= relex_reads(bs, cut as int, end as int) <= 10 * (end - cut));
                        assert(read@ == before_rest + relex_reads(bs, cut as int, end as int));
                        assert(0 <= read@ - read0 <= 2 + 5 * (end - start) + 13 * (end - cut));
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
            // At most 20 reads for each byte of the lexeme: 2 for the glued
            // transformer, 5 for the operator, 3 for a transformer after it
            // and `work_c` for the rest lexed again.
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
    (out, read)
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
                split_glued_transformers(source, lexemes.clone()),
                split_glued_transformers_as_before(source, lexemes),
                "{source:?}"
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
