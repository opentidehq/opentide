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
    lemma_ascii_char, lemma_tiles_between_append, lemma_tiles_between_bounds,
    lemma_tiles_between_one, tiles_between,
};
use std::cell::Cell;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    is_char_boundary_start_end_of_seq, valid_utf8,
};

/// The transformers libsinsp lexes together with their `(`.
const TRANSFORMERS: [&str; 9] = [
    "tolower", "toupper", "b64", "basename", "len", "join", "concat", "getopt", "val",
];

/// The lexer. Whitespace is the grammar's `extras`: the blanks libsinsp
/// reads, plus the vertical tab and the form feed, POSIX spaces where
/// libsinsp's cursor stops (`cst.rs` follows it there).
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Token {
    #[regex(r"[ \t\r\n\x0b\x0c\x08]+")]
    Whitespace,
    #[token("\"", |lex| quoted(lex, b'"'))]
    #[token("'", |lex| quoted(lex, b'\''))]
    QuotedString,
    /// A name, its `.name` parts, and a transformer's `(`: scanned by a loop
    /// ([`word`]), not a repeated group (see the crate's `tests/long_runs.rs`).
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

/// The rest of a name: `.part` groups, then the `(` of a transformer.
fn word(lex: &mut logos::Lexer<'_, Token>) {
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

verus! {

// The quote scan and its memo are proved with Verus (#2639,
// `.agents/skills/verus/SKILL.md`), over the lexer's text as bytes: the scan
// with the memo returns the closing quote the scan without it finds
// (`first_close`), for every memo `memo_ok` holds of, and leaves a memo it
// holds of. logos is modelled at the edge: the callback below hands the
// kernel the text, the offset after the opening quote and the memo, and bumps
// by what it returns. The delimiters are ASCII, which never occurs inside a
// longer character, so a byte at a time reads what a character at a time did.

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

/// The memo's potential and the reads it pays for (#1231). `left0 + left1`
/// is what the two delimiters' memos hold; `pos` is where the lexer is.
/// Every memo is zero or reaches the end from `pos` on (`wf`), so a scan
/// that reads from the end of an unclosed string is the first of its
/// delimiter: every read is paid by a byte the lexer moves over or by the
/// memo it writes.
pub open spec fn wf(reads: int, left0: usize, left1: usize, pos: int, len: int) -> bool {
    &&& 0 <= pos <= len
    &&& left0 == 0 || len - pos <= left0 <= len
    &&& left1 == 0 || len - pos <= left1 <= len
    &&& reads <= pos + left0 + left1
}

/// A scan keeps `wf` (the lexer moves to the end of the string it took, or
/// past the quote it did not): all the reads of a lex are at most three
/// times the text's length, and the first count of the final state is it.
proof fn lemma_reads_step(
    reads: int,
    left0: usize,
    left1: usize,
    pos: int,
    len: int,
    slot: int,
    r_end: Option<int>,
    read: int,
    left_after: usize,
    pos_after: int,
)
    requires
        wf(reads, left0, left1, pos, len),
        0 <= pos < len,
        slot == 0 || slot == 1,
        // The scan's answer, as `quote_end` gives it, for `m == pos + 1`.
        match r_end {
            Some(e) => read == e - (pos + 1) && pos + 1 < e <= len && pos_after == e,
            None => (if len - (pos + 1) <= (if slot == 0 { left0 } else { left1 }) {
                read == 0 && left_after == (if slot == 0 { left0 } else { left1 })
            } else {
                read == len - (pos + 1) && left_after == len - (pos + 1)
            }) && pos_after == pos + 1,
        },
        r_end is Some ==> left_after == (if slot == 0 { left0 } else { left1 }),
    ensures
        wf(
            reads + read,
            if slot == 0 { left_after } else { left0 },
            if slot == 1 { left_after } else { left1 },
            pos_after,
            len,
        ),
{
}

/// The lexer moving on, past bytes where no quote opens, keeps `wf`.
proof fn lemma_reads_move(reads: int, left0: usize, left1: usize, pos: int, pos_after: int, len: int)
    requires
        wf(reads, left0, left1, pos, len),
        pos <= pos_after <= len,
    ensures
        wf(reads, left0, left1, pos_after, len),
{
}

/// At the end of the text the reads are at most three per byte.
proof fn lemma_reads_total(reads: int, left0: usize, left1: usize, len: int)
    requires
        wf(reads, left0, left1, len, len),
    ensures
        reads <= 3 * len,
{
}

} // verus!

thread_local! {
    /// Per delimiter (`"`, `'`), the bytes left after the opening quote of the
    /// last scan that found no closing quote: the kernel's memo (`quote_end`,
    /// `memo_ok`). Lengths to the end: they mean the same whichever text the lexer was started on
    /// (`opentide_parse::lex` now resumes over the same source after an error).
    static UNCLOSED: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    /// The bytes [`quoted`] read on this thread: [`quoted_bytes_scanned`].
    static SCANNED: Cell<usize> = const { Cell::new(0) };
}

/// How many bytes the lexer read on this thread looking for a quote's
/// closing delimiter: a test bounds it by the input's length, so a scan per
/// quote to the end of the text cannot come back unnoticed (a work count, not
/// a wall clock).
pub(crate) fn quoted_bytes_scanned() -> usize {
    SCANNED.with(Cell::get)
}

/// The rest of a quoted string after its opening `delimiter`: the verified
/// kernel `quote_end` over the lexer's text, on the memo of this thread. logos
/// is the edge: it gives the text and where the opening quote ended, and moves
/// on by what this bumps. Unclosed, the quote alone is an error.
fn quoted(lex: &mut logos::Lexer<'_, Token>, delimiter: u8) -> bool {
    let text = lex.source();
    let after = text.len() - lex.remainder().len();
    let slot = usize::from(delimiter == b'\'');
    let mut all = UNCLOSED.with(Cell::get);
    let scan = quote_end(text, after, delimiter, all[slot]);
    all[slot] = scan.left;
    UNCLOSED.with(|u| u.set(all));
    SCANNED.with(|n| n.set(n.get() + scan.read));
    match scan.end {
        Some(end) => {
            lex.bump(end - after);
            true
        }
        None => false,
    }
}

verus! {

// The logos token, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExToken(Token);

/// Starts this thread's quote memo afresh, for a new text. Claims nothing:
/// the kernel's contract holds of any memo it is given (`memo_ok`).
#[verifier::external_body]
fn reset_memo() {
    UNCLOSED.with(|u| u.set([0; 2]));
}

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
    decreases source.spec_bytes().len(), 3nat,
{
    reset_memo();
    split_glued_transformers(source, lex_unsplit(source))
}

/// The lexemes of `source` logos and `opentide_parse::lex` give, before the
/// post-pass, on this thread's memo.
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
fn split_glued_transformers(source: &str, lexemes: Vec<Lexeme>) -> (r: Vec<Lexeme>)
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
    decreases source.spec_bytes().len(), 2nat,
{
    split_glued(source, &lexemes)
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
}

/// Whether `source[start..end]` is a transformer's name. Trusted to return;
/// the proof holds whatever it answers.
#[verifier::external_body]
fn is_transformer(source: &str, start: usize, end: usize) -> bool {
    TRANSFORMERS.contains(&source.get(start..end).unwrap_or(""))
}

/// Whether the last lexeme of `out` is a `<` or `>` that stands as an
/// operator. Trusted to return; the proof holds whatever it answers.
#[verifier::external_body]
fn after_operator(source: &str, out: &[Lexeme]) -> bool {
    after_number_operator(source, out)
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
/// recursion through `lex` ends.
fn relexed(source: &str, start: usize, end: usize) -> (r: Vec<Lexeme>)
    requires
        0 < start < end <= source.spec_bytes().len(),
        is_char_boundary(source.spec_bytes(), start as int),
        is_char_boundary(source.spec_bytes(), end as int),
    ensures
        tiles_between(spans_of(r@), source.spec_bytes(), start as int, end as int),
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
    let inner = lex(piece);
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

/// Whether `b[at..end]` starts with `op`, ASCII.
fn starts_with(b: &[u8], at: usize, end: usize, op: &[u8]) -> (r: bool)
    requires
        at <= end <= b@.len(),
    ensures
        r ==> at + op@.len() <= end && forall|j: int|
            0 <= j < op@.len() ==> #[trigger] b@[at + j] == op@[j],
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
        decreases op@.len() - j,
    {
        if b[at + j] != op[j] {
            return false;
        }
        j += 1;
    }
    true
}

/// The length of the operator `b[at..end]` starts with, when the word goes
/// on after it: libsinsp matches `exists` and the list operators as
/// prefixes, the first of [`PREFIX_OPERATORS`] that is one, and a word that
/// is that operator alone is not cut.
#[expect(clippy::len_zero, reason = "Verus reads `len`, not `is_empty`")]
fn prefix_operator(b: &[u8], at: usize, end: usize) -> (r: Option<usize>)
    requires
        at <= end <= b@.len(),
    ensures
        r matches Some(n) ==> 0 < n && at + n < end && forall|j: int|
            at <= j < at + n ==> #[trigger] b@[j] < 0x80u8,
{
    // libsinsp's order (`PREFIX_OPERATORS`; the differential test holds it).
    let ops: [&[u8]; 4] = [b"exists", b"intersects", b"in", b"pmatch"];
    let mut k = 0;
    while k < 4
        invariant
            at <= end <= b@.len(),
        decreases 4 - k,
    {
        let op = ops[k];
        if starts_with(b, at, end, op) {
            // The operators are ASCII: the check is always true, and says so.
            if at + op.len() < end && op.len() > 0 && all_ascii(b, at, at + op.len()) {
                return Some(op.len());
            }
            return None;
        }
        k += 1;
    }
    None
}

/// Whether every byte of `b[from..to]` is ASCII.
fn all_ascii(b: &[u8], from: usize, to: usize) -> (r: bool)
    requires
        from <= to <= b@.len(),
    ensures
        r ==> forall|j: int| from <= j < to ==> #[trigger] b@[j] < 0x80u8,
{
    let mut j = from;
    while j < to
        invariant
            from <= j <= to <= b@.len(),
            forall|i: int| from <= i < j ==> #[trigger] b@[i] < 0x80u8,
        decreases to - j,
    {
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
fn split_glued(source: &str, lexemes: &[Lexeme]) -> (out: Vec<Lexeme>)
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(out@, source.spec_bytes()),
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
        decreases n - k,
    {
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
        if kind_is(&l, Asked::TransformerName) && touching && !after_operator(source, out.as_slice()) && end
            - start >= 2 && b[end - 1] == b'(' {
            // `{val(`: the end of a bare string, and a `(`.
            let paren = end - 1;
            proof {
                lemma_ascii_char(bs, paren as int);
            }
            push_new(&mut out, Cut::Identifier, start, paren, Ghost(bs));
            push_new(&mut out, Cut::LParen, paren, end, Ghost(bs));
        } else {
            let op = if kind_is(&l, Asked::Name) && follows_operand(out.as_slice()) {
                prefix_operator(b, start, end)
            } else {
                None
            };
            if let Some(op) = op {
                // `inv`: the operator `in`, then the rest of the word.
                let cut = start + op;
                proof {
                    lemma_ascii_char(bs, cut as int - 1);
                }
                push_new(&mut out, Cut::Identifier, start, cut, Ghost(bs));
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
                if paren && is_transformer(source, cut, end) {
                    let paren_end = span(&lexemes[k + 1]).1;
                    push_new(&mut out, Cut::TransformerName, cut, paren_end, Ghost(bs));
                } else {
                    // The rest is lexed on its own: `x`, `x.y`, `1` and `e`,
                    // `_` and `a`.
                    let rest = relexed(source, cut, end);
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
                        push(&mut out, copied(&rest[r]), Ghost(bs), Ghost(at));
                        proof {
                            at = rs[r as int].1;
                        }
                        r += 1;
                    }
                    if paren {
                        push(&mut out, copied(&lexemes[k + 1]), Ghost(bs), Ghost(end as int));
                    }
                }
                if paren {
                    taken = 2;
                }
            } else {
                push(&mut out, l, Ghost(bs), Ghost(pos));
            }
        }
        proof {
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
    out
}

/// Whether the last lexeme of `out` that is not blank is a field, a `]` or
/// a `)`: a word after one starts with the operator it spells.
fn follows_operand(out: &[Lexeme]) -> bool {
    let mut k = out.len();
    while k > 0
        invariant
            k <= out@.len(),
        decreases k,
    {
        k -= 1;
        if !kind_is(&out[k], Asked::Whitespace) {
            return kind_is(&out[k], Asked::BeforeOperator);
        }
    }
    false
}

} // verus!

/// Whether the last lexeme of `out` is a `<` or `>` that stands as an
/// operator: after blank or a field, not in the middle of a bare string.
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

    /// Reading a quoted string adds the bytes it read to the work count
    /// (`quoted_bytes_scanned`), on top of what was read before: the count is
    /// the sum, whatever the thread had counted already.
    #[test]
    fn quoted_strings_add_to_the_bytes_scanned() {
        let start = quoted_bytes_scanned();
        let _ = driven("a = \"bc\"");
        let first = quoted_bytes_scanned();
        assert_eq!(first - start, 3, "one double-quoted string");
        let _ = driven("a = 'bc'");
        assert_eq!(
            quoted_bytes_scanned() - first,
            3,
            "one single-quoted string"
        );
    }

    /// The lexemes logos and the driver give, before the post-pass.
    fn driven(source: &str) -> Vec<Lexeme> {
        UNCLOSED.with(|u| u.set([0; 2]));
        let all = lex_unsplit(source);
        UNCLOSED.with(|u| u.set([0; 2]));
        all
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
