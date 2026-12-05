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
#[cfg(verus_keep_ghost)]
use opentide_spec::lemma_ascii_char;
use rowan::{TextRange, TextSize};
use std::cell::Cell;
use std::collections::BTreeSet;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary};

use crate::syntax::SyntaxKind;
use SyntaxKind as K;

/// The grammar's keywords, upper case; they match in any case.
pub(crate) const KEYWORDS: [&str; 16] = [
    "FOREACH", "SELECT", "DISTINCT", "AS", "FROM", "WHERE", "GROUP-BY", "ORDER-BY", "ASC", "DESC",
    "LIMIT", "OR", "AND", "NOT", "IN", "TO",
];

/// The pieces. Whitespace is the grammar's `extras` (`\s`, which its
/// generator reads as ASCII whitespace). No regex repeats a group: a class
/// repeated is a loop, a group repeated recurses per repetition (see the
/// crate's `tests/long_runs.rs`).
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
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

// The quote scan and its memo are proved with Verus (#2639,
// `.agents/skills/verus/SKILL.md`), over the lexer's text as bytes: the scan
// with the memo answers as the scan without it (`ex_step`), for every memo
// `memo_ok` holds of, and leaves a memo it holds of. logos is modelled at the
// edge: the callback hands the kernel the text, the offset after the opening
// quote and the memo, and bumps by what it returns. The delimiters, the NUL
// and the backslash are ASCII, which never occurs inside a longer character,
// so a byte at a time reads what a character at a time did.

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
    pub read: usize,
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
/// rather than once per quote.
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
            && r.read == e - m && r.from == from && r.stop == stop,
        r.end is None ==> ex_step(text.spec_bytes(), d, m as int).0 == false,
        // The memo covers no scan that closes a string.
        r.end is Some ==> !covered(text.spec_bytes().len() as int, m as int, from, stop),
        r.end is None && !covered(text.spec_bytes().len() as int, m as int, from, stop) ==> m
            <= ex_step(text.spec_bytes(), d, m as int).1 <= text.spec_bytes().len(),
        r.end is None ==> if covered(text.spec_bytes().len() as int, m as int, from, stop) {
            r.read == 0 && r.from == from && r.stop == stop
        } else {
            r.read == ex_step(text.spec_bytes(), d, m as int).1 - m
                && r.from == text.spec_bytes().len() - m
                && r.stop == text.spec_bytes().len() - ex_step(text.spec_bytes(), d, m as int).1
        },
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= from && len - m > stop {
        proof {
            assert(b@[m as int - 1] == d);
        }
        return Scan { end: None, read: 0, from, stop };
    }
    let mut i = m;
    while i < len
        invariant
            m <= i <= len + 1,
            len == b@.len(),
            b@ == text.spec_bytes(),
            d == 0x22u8 || d == 0x27u8,
            memo_ok(b@, d, from, stop),
            ex_step(b@, d, i as int) == ex_step(b@, d, m as int),
            1 <= m,
            b@[m as int - 1] == d,
        ensures
            i < len ==> b@[i as int] == 0u8,
        decreases len + 1 - i,
    {
        let byte = b[i];
        if byte == d {
            proof {
                encode_utf8_valid_utf8(text@);
                assert(b@[i as int] == d);
                assert(b@[i as int] < 0x80u8);
                lemma_ascii_char(b@, i as int);
            }
            return Scan { end: Some(i + 1), read: i + 1 - m, from, stop };
        }
        if byte == 0 {
            break;
        }
        if byte == b'\\' && !(i + 1 < len && b[i + 1] == 0) {
            // Past the end, the scan stops at the end: where `i + 2` would.
            proof {
                assert(ex_step(b@, d, i as int) == ex_step(b@, d, i as int + 2));
                assert(ex_step(b@, d, len as int) == (false, len as int));
                assert(i + 1 >= len ==> ex_step(b@, d, i as int + 2) == (false, len as int));
            }
            i = if i + 1 < len { i + 2 } else { len };
        } else {
            proof {
                assert(ex_step(b@, d, i as int) == ex_step(b@, d, i as int + 1));
            }
            i += 1;
        }
    }
    let at = if i < len { i } else { len };
    proof {
        // The scan stopped at `at`.
        assert(ex_step(b@, d, m as int) == (false, at as int));
        assert forall|k: int|
            1 <= k <= b@.len() && b@.len() - k <= (len - m) as usize && b@.len() - k > (len
                - at) as usize && #[trigger] b@[k - 1] == d implies ex_step(b@, d, k) == (
            false,
            b@.len() - (len - at) as usize,
        ) by {
            lemma_stop_from(b@, d, m as int, k);
        }
    }
    Scan { end: None, read: at - m, from: len - m, stop: len - at }
}

/// The bytes one delimiter's scans read (#1231), against where the lexer
/// is. `pos` is where it is, and `stop`, where the memo's last failed scan
/// stopped (none from nothing): every scan the memo does not cover starts at
/// or after it (the lexer moves on, and the memo covers the bytes before it),
/// so each byte is read by one failed scan, or by the scan that closes a
/// string and the lexer then moves over. The two delimiters keep a memo
/// each, so a lex reads at most two bytes per byte of its text.
pub open spec fn wf(reads: int, from: usize, stop: usize, pos: int, len: int) -> bool {
    &&& 0 <= pos <= len
    &&& from == 0 || (len - pos <= from <= len && stop <= from)
    &&& reads <= if from == 0 || pos >= len - stop {
        pos
    } else {
        len - stop
    }
}

/// A scan of the delimiter keeps `wf` (the lexer moves on to the end of the
/// string it took, or past the quote it did not), for `quote_end`'s answer
/// `r` from `pos + 1`, as its `ensures` give it.
proof fn lemma_reads_step(
    reads: int,
    from: usize,
    stop: usize,
    pos: int,
    len: int,
    r: Scan,
    want: (bool, int),
    pos_after: int,
)
    requires
        wf(reads, from, stop, pos, len),
        0 <= pos < len,
        match r.end {
            Some(e) => {
                &&& want == (true, e - 1)
                &&& pos + 1 < e <= len
                &&& r.read == e - (pos + 1)
                &&& r.from == from
                &&& r.stop == stop
                &&& !covered(len, pos + 1, from, stop)
            },
            None => {
                &&& want.0 == false
                &&& if covered(len, pos + 1, from, stop) {
                    r.read == 0 && r.from == from && r.stop == stop
                } else {
                    pos + 1 <= want.1 <= len && r.read == want.1 - (pos + 1) && r.from == len - (
                    pos + 1) && r.stop == len - want.1
                }
            },
        },
        pos_after == match r.end {
            Some(e) => e as int,
            None => pos + 1,
        },
    ensures
        wf(reads + r.read, r.from, r.stop, pos_after, len),
{
}

/// The lexer moving on, past bytes no scan of the delimiter starts in,
/// keeps `wf`.
proof fn lemma_reads_move(reads: int, from: usize, stop: usize, pos: int, pos_after: int, len: int)
    requires
        wf(reads, from, stop, pos, len),
        pos <= pos_after <= len,
    ensures
        wf(reads, from, stop, pos_after, len),
{
}

/// At the end of the text one delimiter's scans read at most one byte per
/// byte.
proof fn lemma_reads_total(reads: int, from: usize, stop: usize, len: int)
    requires
        wf(reads, from, stop, len, len),
    ensures
        reads <= len,
{
}

} // verus!

thread_local! {
    /// Per delimiter (`"`, `'`), the last scan that found no closing quote,
    /// as `(from, stop)`: the kernel's memo (`quote_end`, `memo_ok`), the
    /// bytes left after the opening quote, and where it stopped (bytes left;
    /// `0` at the end of the text). Lengths to the end: they mean the same whichever text the lexer
    /// was started on (`opentide_parse::lex` now resumes over the same source after an error).
    static UNCLOSED: Cell<[(usize, usize); 2]> = const { Cell::new([(0, 0); 2]) };
}

/// The rest of a quoted string after its opening `delimiter`: the verified
/// kernel `quote_end` over the lexer's text, on the memo of this thread. logos
/// is the edge: it gives the text and where the opening quote ended, and moves
/// on by what this bumps. Unclosed, the quote alone is an error.
fn quoted(lex: &mut logos::Lexer<'_, Piece>, delimiter: u8) -> bool {
    let text = lex.source();
    let after = text.len() - lex.remainder().len();
    let slot = usize::from(delimiter == b'\'');
    let mut all = UNCLOSED.with(Cell::get);
    let (from, stop) = all[slot];
    let scan = quote_end(text, after, delimiter, from, stop);
    all[slot] = (scan.from, scan.stop);
    UNCLOSED.with(|u| u.set(all));
    match scan.end {
        Some(end) => {
            lex.bump(end - after);
            true
        }
        None => false,
    }
}

/// Lexes `source`. A byte-order mark at its start is whitespace: tree-sitter
/// skips one there.
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    cut_after_keywords(source, pieces(source))
}

verus! {

// The logos piece, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExPiece(Piece);

/// Starts this thread's quote memo afresh, for a new text. Claims nothing:
/// the kernel's contract holds of any memo it is given (`memo_ok`).
#[verifier::external_body]
fn reset_memo() {
    UNCLOSED.with(|u| u.set([(0, 0); 2]));
}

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

/// The pieces of `source`, before the cuts after keywords, on a fresh memo:
/// they tile it (`tiled`). A byte-order mark at its start is one blank piece.
fn pieces(source: &str) -> (r: Vec<Lexeme>)
    ensures
        opentide_parse::tiled(r@, source.spec_bytes()),
{
    reset_memo();
    opentide_parse::lex_bom::<Piece>(source, blank(), |piece, _text| piece_kind(piece))
}

} // verus!

/// The length of the keyword `source` starts with at `at`, in any case: every
/// one, since the parser's state decides which of them it reads.
fn keyword_ends(source: &str, at: usize) -> impl Iterator<Item = usize> + '_ {
    let rest = source.as_bytes().get(at..).unwrap_or_default();
    KEYWORDS.iter().filter_map(move |k| {
        let head = rest.get(..k.len())?;
        head.eq_ignore_ascii_case(k.as_bytes())
            .then_some(at + k.len())
    })
}

/// Cuts each run of letters after every keyword it, or a piece of it, starts
/// with: `ASCx` is `AS`, `C`, `x` (after `GROUP-BY a`, `AS` then the table
/// `Cx`; after `ORDER-BY a`, `ASC` then nothing valid). A keyword that runs
/// over a `-` (`GROUP-BY`) cuts the run of letters it ends in.
fn cut_after_keywords(source: &str, pieces: Vec<Lexeme>) -> Vec<Lexeme> {
    let mut out = Vec::with_capacity(pieces.len());
    // Cuts that fall past the piece being split, in a later run of letters.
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
        // Every start of a piece is where a keyword may start: the run's,
        // and each cut's. They are visited in order, so each cut is a start
        // once.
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

/// A range of byte offsets, clamped to `u32` as opentide-parse clamps its
/// own (`TextSize`).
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
        UNCLOSED.with(|u| u.set([(0, 0); 2]));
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
        cut_after_keywords(source, pieces)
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
