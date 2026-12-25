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
use opentide_parse::push_lexeme;
use opentide_parse::{ByteSet, Escape, QuoteRule, Skip, quote_end, quoted_body};
use opentide_parse::{Lexeme, lexeme_copy};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_tiles_push, lexeme_span, quoted_ref, tiled, tiles};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    Work, ascii_lower, chain_paid, lemma_ascii_char, lemma_chain_bound, no_work, paid,
};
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

/// The grammar's keywords, upper case; they match in any case.
#[verus_verify]
pub(crate) const KEYWORDS: [&str; 16] = [
    "FOREACH", "SELECT", "DISTINCT", "AS", "FROM", "WHERE", "GROUP-BY", "ORDER-BY", "ASC", "DESC",
    "LIMIT", "OR", "AND", "NOT", "IN", "TO",
];

/// Exabeam's `"` string for the toolkit's quote scanner (#2912): a NUL stops
/// it where it stands, and a backslash takes any byte but a NUL (bit 0).
#[verus_verify]
pub const DOUBLE: QuoteRule = QuoteRule {
    delim: 0x22,
    escape: Escape::Backslash,
    stops: ByteSet(1),
    unescaped: ByteSet(1),
};

/// Exabeam's `'` string: as [`DOUBLE`], under `'`.
#[verus_verify]
pub const SINGLE: QuoteRule = QuoteRule {
    delim: 0x27,
    escape: Escape::Backslash,
    stops: ByteSet(1),
    unescaped: ByteSet(1),
};

/// The quote scans' memos, one per delimiter (`"`, `'`): the toolkit's
/// [`Skip`] under [`DOUBLE`] and [`SINGLE`]. They are the lexer's `extras`,
/// which `opentide_parse::lex` keeps over an error, and count the work their
/// scans did.
#[verus_verify]
pub struct Quotes {
    double: Skip,
    single: Skip,
}

#[verus_verify]
impl Quotes {
    /// No scan made: it holds of every text.
    #[verus_spec(r =>
        ensures
            r.work() == no_work(),
            r.last() == 0,
            forall|b: Seq<u8>| #[trigger] r.inv(b),
    )]
    pub fn new() -> Self {
        let r = Quotes {
            double: Skip::new(),
            single: Skip::new(),
        };
        proof! {
            assert forall|b: Seq<u8>| #[trigger] r.inv(b) by {
                assert(r.double.wf(b, DOUBLE));
                assert(r.single.wf(b, SINGLE));
            }
        }
        r
    }

    /// The scan of the string whose body starts at `m`, after its opening
    /// `d`, through the delimiter's memo: the kernel's `quote_end` under
    /// `d`'s rule, which answers as `ex_step` (`lemma_ex_kernel`). It is paid
    /// for (`quote_k`): the string it closes, or the quote alone when it
    /// closes none (logos cuts the quote, one byte, as an error), and what the
    /// memo's front moved. The scans come in order (`last`), as logos runs
    /// them over a lex (`opentide_parse::lemma_tiles_ordered`).
    #[verus_spec(end =>
        requires
            1 <= m <= text.spec_bytes().len(),
            text.spec_bytes()[m as int - 1] == d,
            d == 0x22u8 || d == 0x27u8,
            old(self).inv(text.spec_bytes()),
            old(self).last() <= m - 1,
        ensures
            final(self).inv(text.spec_bytes()),
            final(self).last() == match end {
                Some(e) => e as int,
                None => m as int,
            },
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
    )]
    pub fn scan(&mut self, text: &str, m: usize, d: u8) -> Option<usize> {
        proof! {
            lemma_rule(d);
            lemma_ex_kernel(text.spec_bytes(), d, m as int);
        }
        let end = if d == b'"' {
            let before = self.double.spans();
            let end = quote_end(text, m - 1, DOUBLE, &mut self.double);
            count_reads(self.double.spans() - before);
            end
        } else {
            let before = self.single.spans();
            let end = quote_end(text, m - 1, SINGLE, &mut self.single);
            count_reads(self.single.spans() - before);
            end
        };
        proof! {
            self.double.lemma_wf(text.spec_bytes(), DOUBLE);
            self.single.lemma_wf(text.spec_bytes(), SINGLE);
        }
        end
    }
}

/// The longest keyword's length (`DISTINCT`, `GROUP-BY`, `ORDER-BY`): the
/// bytes of the text a start of a piece reads, into a window the keywords
/// are matched against.
#[verus_verify]
pub const KEYWORD_WINDOW: usize = 8;

/// `c` in lower case, as `u8::to_ascii_lowercase`.
#[verus_spec(r => ensures r == ascii_lower(c))]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `contains`"
)]
fn lower(c: u8) -> u8 {
    if 0x41u8 <= c && c <= 0x5Au8 {
        c + 32
    } else {
        c
    }
}

/// The `n` bytes from `p` (at most `KEYWORD_WINDOW`, fewer at the end of the
/// text), read once each.
#[verus_spec(r =>
    requires
        p <= b@.len(),
    ensures
        r.1 <= KEYWORD_WINDOW,
        p + r.1 <= b@.len(),
        forall|t: int| 0 <= t < r.1 ==> #[trigger] r.0@[t] == b@[p + t],
)]
fn window(b: &[u8], p: usize) -> ([u8; 8], usize) {
    let mut w = [0u8; 8];
    let mut n: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= KEYWORD_WINDOW,
            p + n <= b@.len(),
            forall|t: int| 0 <= t < n ==> #[trigger] w@[t] == b@[p + t],
        decreases KEYWORD_WINDOW - n,
    ))]
    while n < KEYWORD_WINDOW && n < b.len() - p {
        w[n] = b[p + n];
        n += 1;
    }
    count_reads(n);
    (w, n)
}

/// Counts `n` bytes a scan read, where the ghost `reads` counts them: the
/// tests' runtime work count (`READS`), nothing in a build. Claims nothing.
#[verus_verify(external_body)]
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
#[verus_spec(r =>
    requires
        n <= KEYWORD_WINDOW,
    ensures
        r is Some <==> keyword@.len() <= n && starts_keyword(w@, keyword@),
        r matches Some(l) ==> l == keyword@.len(),
        r matches Some(l) ==> 0 < l <= n && w@[l - 1] < 0x80u8,
)]
fn keyword_at(w: [u8; 8], n: usize, keyword: &[u8]) -> Option<usize> {
    let len = keyword.len();
    if len > n || len == 0 || w[len - 1] >= 0x80 {
        return None;
    }
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= keyword@.len() <= n <= KEYWORD_WINDOW,
            forall|k: int| 0 <= k < t ==> ascii_lower(#[trigger] w@[k]) == ascii_lower(keyword@[k]),
        decreases keyword@.len() - t,
    ))]
    while t < keyword.len() {
        if lower(w[t]) != lower(keyword[t]) {
            return None;
        }
        t += 1;
    }
    Some(len)
}

/// Whether `cuts` holds `c`.
#[verus_verify]
fn holds(cuts: &[usize], c: usize) -> bool {
    let mut q: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant q <= cuts@.len(), decreases cuts@.len() - q))]
    while q < cuts.len() {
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
#[verus_verify]
pub struct Keywords {
    pending: Vec<usize>,
    #[cfg(verus_keep_ghost_body)]
    work: Ghost<Work>,
}

#[verus_verify]
impl Keywords {
    /// No run cut yet.
    #[verus_spec(r => ensures r.work() == no_work(), forall|b: Seq<u8>| #[trigger] r.pending_ok(b))]
    pub fn new() -> Self {
        proof_with! { work: Ghost(no_work()) }
        Keywords {
            pending: Vec::new(),
        }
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
    #[verus_spec(marks =>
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
    )]
    pub fn cuts(&mut self, text: &str, start: usize, end: usize) -> Vec<bool> {
        let b = text.as_bytes();
        let blen = b.len();
        proof! {
            encode_utf8_valid_utf8(text@);
        }
        if !(start < end && end <= blen) {
            return Vec::new();
        }
        let mut marks: Vec<bool> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                marks@.len() <= end - start,
                forall|i: int| 0 <= i < marks@.len() ==> !#[trigger] marks@[i],
            decreases end - start - marks@.len(),
        ))]
        while marks.len() < end - start {
            marks.push(false);
        }
        marks.set(0, true);
        proof! {
            assert forall|i: int| 0 < i < marks@.len() && #[trigger] marks@[i] implies is_char_boundary(
                b@,
                start + i,
            ) by {}
        }
        // The pending cuts past the run's start stay pending; those inside
        // it are cuts of it.
        let mut kept: Vec<usize> = Vec::new();
        let mut index: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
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
        ))]
        while index < self.pending.len() {
            let c = self.pending[index];
            proof! {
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
        proof_decl! { let ghost mut reads: int = 0; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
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
        ))]
        while p < end {
            if marks[p - start] {
                let read = window(b, p);
                let window_bytes = read.0;
                let n = read.1;
                proof! {
                    reads = reads + n;
                }
                let mut j: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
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
                ))]
                while j < 16 {
                    let keyword = KEYWORDS[j].as_bytes();
                    if let Some(length) = keyword_at(window_bytes, n, keyword) {
                        // The byte before the cut is ASCII, so the cut is a
                        // char boundary.
                        proof! {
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
        proof_decl! { let ghost w = self.work@; }
        proof! { self.work = Ghost(Work { reads: w.reads + reads, front: w.front }); }
        marks
    }
}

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

/// The kind of a piece, or of logos's error. Claims nothing: the kind does
/// not move a lexeme's span.
#[verus_verify(external_body)]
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
#[verus_verify(external_body)]
fn blank() -> rowan::SyntaxKind {
    K::Whitespace.raw()
}

/// The pieces of `source`, before the cuts after keywords: they tile it
/// (`tiled`). A byte-order mark at its start is one blank piece. The quote
/// memos are the lexer's `extras`, fresh for each lexer.
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
fn pieces(source: &str) -> Vec<Lexeme> {
    opentide_parse::lex_bom::<Piece>(source, blank(), |piece, _text| piece_kind(piece))
}

/// The span of `l`. Trusted: rowan's `TextRange` is outside the proof.
#[verus_verify(external_body)]
#[verus_spec(r => ensures (r.0 as int, r.1 as int) == lexeme_span(*l))]
fn lexeme_range(l: &Lexeme) -> (usize, usize) {
    (usize::from(l.range.start()), usize::from(l.range.end()))
}

/// The kind of `l`. Claims nothing: the kind does not move a span.
#[verus_verify(external_body)]
fn kind_of(l: &Lexeme) -> rowan::SyntaxKind {
    l.kind
}

/// Whether `l` is a run of letters, the pieces the keywords cut. Claims
/// nothing: the tiling and the work bound hold whatever it answers.
#[verus_verify(external_body)]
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
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        tiled(pieces@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + keyword_k() * source.spec_bytes().len(),
)]
fn cut_reading(source: &str, pieces: Vec<Lexeme>) -> Vec<Lexeme> {
    proof_decl! { let ghost b = source.spec_bytes(); }
    proof_decl! { let ghost ins = pieces@.map_values(|l: Lexeme| lexeme_span(l)); }
    let mut out: Vec<Lexeme> = Vec::new();
    let mut keywords = Keywords::new();
    proof_decl! { let ghost mut spans: Seq<(int, int)> = Seq::empty(); }
    proof_decl! { let ghost mut pos: int = 0; }
    let mut i: usize = 0;
    proof! {
        encode_utf8_valid_utf8(source@);
        assert(ins =~= pieces@.map_values(|l: Lexeme| lexeme_span(l)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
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
    ))]
    while i < pieces.len() {
        let piece = lexeme_copy(&pieces[i]);
        let (start, end) = lexeme_range(&piece);
        proof! {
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
            #[cfg_attr(verus_keep_ghost, verus_spec(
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
            ))]
            while at < marks.len() {
                if marks[at] {
                    proof_decl! { let ghost before = out@; }
                    push_lexeme(&mut out, kind_of(&piece), from, start + at);
                    proof! {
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
            proof_decl! { let ghost before = out@; }
            push_lexeme(&mut out, kind_of(&piece), from, end);
            proof! {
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
            proof_decl! { let ghost before = out@; }
            out.push(piece);
            proof! {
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
        proof! {
            pos = end as int;
        }
        i += 1;
    }
    proof! {
        assert(out@.map_values(|l: Lexeme| lexeme_span(l)) =~= spans);
    }
    proof! { *reads = Ghost(reads@ + keywords.work().reads); }
    out
}

/// The lexemes of `source`, counting what the keyword cuts read in `reads`:
/// they tile it, and the cuts read at most `keyword_k` bytes per byte of it.
/// What the quote scans read is `lex_reads_linear`'s, over the logos run.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + keyword_k() * source.spec_bytes().len(),
)]
fn lex_reading(source: &str) -> Vec<Lexeme> {
    let pieces = pieces(source);
    proof_with! { Tracked(reads) }
    cut_reading(source, pieces)
}

/// Lexes `source`: the lexemes tile it. A byte-order mark at its start is
/// whitespace: tree-sitter skips one there.
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    proof_decl! { let tracked mut reads: Ghost<int> = Ghost(0); }
    proof_with! { Tracked(&mut reads) }
    lex_reading(source)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The quote scan and its memo are proved with Verus (#2639,
// `.agents/skills/verus/SKILL.md`), over the lexer's text as bytes: the scan
// is the toolkit's (`opentide_parse::quote_end`, #2912) under Exabeam's rule,
// and answers as the scan without a memo (`ex_step`) whatever its memo holds. logos is modelled at the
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
/// front pays for: the kernel's two (`opentide_parse::quote_end`).
pub open spec fn quote_k() -> int {
    2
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

/// Whether the window starts with `keyword`, in any case, its last byte ASCII.
pub open spec fn starts_keyword(w: Seq<u8>, keyword: Seq<u8>) -> bool {
    &&& 0 < keyword.len() <= w.len()
    &&& w[keyword.len() - 1] < 0x80u8
    &&& forall|k: int| 0 <= k < keyword.len() ==> ascii_lower(#[trigger] w[k]) == ascii_lower(keyword[k])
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

/// The rule of the delimiter `d`.
pub open spec fn rule_of(d: u8) -> QuoteRule {
    if d == 0x22u8 {
        DOUBLE
    } else {
        SINGLE
    }
}

/// Exabeam's rules are ones the kernel scans by, and their sets hold a NUL
/// alone.
proof fn lemma_rule(d: u8)
    requires
        d == 0x22u8 || d == 0x27u8,
    ensures
        rule_of(d).wf(),
        rule_of(d).delim == d,
        rule_of(d).escape is Backslash,
        forall|c: u8| #[trigger] rule_of(d).stops@.contains(c) == (c == 0u8),
        forall|c: u8| #[trigger] rule_of(d).unescaped@.contains(c) == (c == 0u8),
{
    assert forall|c: u8| #[trigger] rule_of(d).stops@.contains(c) == (c == 0u8) by {
        let i = c as u128;
        assert(i < 128 ==> (((1u128 >> i) & 1u128 == 1u128) <==> i == 0)) by (bit_vector);
    }
    assert forall|c: u8| #[trigger] rule_of(d).unescaped@.contains(c) == (c == 0u8) by {
        let i = c as u128;
        assert(i < 128 ==> (((1u128 >> i) & 1u128 == 1u128) <==> i == 0)) by (bit_vector);
    }
}

/// The kernel's scan under `d`'s rule closes exactly where `ex_step` does,
/// after the same delimiter, and fails exactly when it fails (at a `\`
/// before a NUL the kernel stops at the `\`, `ex_step` at the NUL).
proof fn lemma_ex_kernel(b: Seq<u8>, d: u8, i: int)
    requires
        d == 0x22u8 || d == 0x27u8,
        0 <= i,
    ensures
        ex_step(b, d, i).0 ==> quoted_ref(b, rule_of(d), i) == Ok::<int, int>(ex_step(b, d, i).1 + 1),
        !ex_step(b, d, i).0 ==> quoted_ref(b, rule_of(d), i) is Err,
    decreases b.len() - i,
{
    lemma_rule(d);
    if i < b.len() && b[i] != d && b[i] != 0u8 {
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() && b[i + 1] != 0u8 {
                lemma_ex_kernel(b, d, i + 2);
            } else if i + 1 < b.len() {
                assert(ex_step(b, d, i + 1) == (false, i + 1));
            } else {
                assert(ex_step(b, d, i + 2) == (false, b.len() as int));
            }
        } else {
            lemma_ex_kernel(b, d, i + 1);
        }
    }
}

impl Quotes {
    /// The work the quote scans did: the bytes they read, and the sum of
    /// the two memos' fronts.
    pub closed spec fn work(self) -> Work {
        Work {
            reads: self.double.work().reads + self.single.work().reads,
            front: self.double.work().front + self.single.work().front,
        }
    }

    /// Where the last scan's token ended, of either delimiter.
    pub closed spec fn last(self) -> int {
        if self.double.last() >= self.single.last() {
            self.double.last()
        } else {
            self.single.last()
        }
    }

    /// The memos hold of the text `b`.
    pub closed spec fn inv(self, b: Seq<u8>) -> bool {
        &&& self.double.wf(b, DOUBLE)
        &&& self.single.wf(b, SINGLE)
    }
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
}

/// The work bound of a lex (#2711), the logos half with the proved half:
/// the quote scans over the text logos lexes (`n` bytes; `lex_bom` lexes the
/// whole text, a byte-order mark as the first token), each paid for as
/// `Quotes::scan` ensures, read at most `quote_k + quote_f` = 4 bytes per
/// byte; with the keyword cuts' `cut_reads`, which `lex_reading` ensures are
/// at most `keyword_k` = 8 per byte, a lex reads at most `work_c` = 12 per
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

// The logos piece, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExPiece(Piece);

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
/// character after it. `None` when it never closes, or a NUL comes first: the
/// lexer's own scan and rule (`quoted_body` under [`DOUBLE`] or [`SINGLE`]),
/// so the parser and the lexer read a string alike.
pub(crate) fn string_end(text: &str, at: usize) -> Option<usize> {
    let b = text.as_bytes();
    let rule = match b.get(at) {
        Some(b'"') => DOUBLE,
        Some(b'\'') => SINGLE,
        _ => return None,
    };
    quoted_body(b, at + 1, rule).ok()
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

/// Whether `c` after a word makes it part of a longer one: `from-host`, `and.x`
/// and `groups` hold no keyword (exabeam-1.0, "Profiles": a whole word).
pub(crate) fn runs_on(c: char) -> bool {
    is_word_char(c) || c == '.' || c == '-'
}

/// `(?i)(group|order)-by` at `at`, a whole word ([`runs_on`]).
pub(crate) fn hyphen_word_end(text: &str, at: usize) -> Option<usize> {
    let rest = text.get(at..)?;
    for word in ["group-by", "order-by"] {
        if let Some(after) = strip_prefix_ignore_case(rest, word)
            && !after.starts_with(runs_on)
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

/// `(?i)in` at the start of `text`, a whole word ([`runs_on`]).
pub(crate) fn starts_with_in(text: &str) -> bool {
    strip_prefix_ignore_case(text, "in").is_some_and(|rest| !rest.starts_with(runs_on))
}

/// The end of `TO` at `at`, between the bounds of a range: a whole word, but
/// that a `-` after it opens a negative number (`[-10 TO-5]`).
pub(crate) fn range_to_end(text: &str, at: usize) -> Option<usize> {
    strip_prefix_ignore_case(tail(text, at), "to")
        .is_some_and(|rest| !rest.starts_with(|c| c != '-' && runs_on(c)))
        .then_some(at + "to".len())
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
        || strip_prefix_ignore_case(tail, "limit").is_some_and(|rest| !rest.starts_with(runs_on))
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
    /// them (`count_reads`, the quote scans' bytes spanned), over hostile
    /// texts: within 11 per byte (the proof: `work_c` = 12), and the quote
    /// scans alone within 3 (the proof: `quote_k + quote_f` = 4). A memo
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

    /// The parser's string scan (`string_end`, behind `Reader::string`) ends
    /// a string where the lexer does, and refuses one the lexer leaves
    /// unclosed: a NUL ends no string for either (#2912).
    #[test]
    fn the_parser_reads_a_string_as_the_lexer_does() {
        assert_eq!(string_end("\"a\0b\"", 0), None);
        assert_eq!(string_end("\"a\\\0\"", 0), None);
        let alphabet = ["\"", "'", "\\", "\0", "a", "\n", "é"];
        let mut texts = vec![String::new()];
        for _ in 0..5 {
            let mut longer = Vec::new();
            for text in &texts {
                for piece in alphabet {
                    longer.push(format!("{text}{piece}"));
                }
            }
            texts.extend(longer.iter().cloned());
            texts = longer;
            for text in &texts {
                if !text.starts_with(['"', '\'']) {
                    continue;
                }
                let lexed = pieces(text)[0];
                let want = (lexed.0 == K::String).then_some(lexed.1.len());
                assert_eq!(string_end(text, 0), want, "{text:?}");
            }
        }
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
