//! The KQL lexer on logos: lossless, context free, then three small fixes
//! that need the token before or after (#1230).
//!
//! The tree-sitter lexer read each word as a keyword only where the grammar
//! took one. This one reads every word as the kind its text names
//! ([`word_kind`]) and leaves it to the parser to take a keyword as a name
//! where a name is wanted (`SyntaxKind::is_word`). What the lexer cannot
//! know it decides from its neighbours, in [`fix_up`].
//!
//! Deliberate changes from the tree-sitter grammar (#1181), as Kusto reads
//! the text: `//` is the only comment (`/* */` is not one), and the
//! ```` ``` ```` and `~~~` multi-line strings are one string token.

use crate::syntax::{SyntaxKind as K, word_kind};
use crate::syntax_util::slice;
use logos::Logos;
use opentide_parse::{Lexeme, push_lexeme};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lexeme_span, tiled};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    lemma_ascii_char, lemma_tiles_between_append, lemma_tiles_between_bounds,
    lemma_tiles_between_one, tiles_between,
};
use rowan::{TextRange, TextSize};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

/// What logos reads, before a word is looked up.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = TypedMiss)]
enum Token {
    /// What tree-sitter's `\s` was: the Unicode white space. One character
    /// by the regex, the rest of the run by [`white_space_run`]: a repeated
    /// class with multi-byte members is a repeated group of byte sequences,
    /// which logos' generated code recurses on once per character.
    #[regex(r"[\t\n\x0B\x0C\r \u{85}\u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}]", white_space_run)]
    Whitespace,
    #[regex(r"//[^\n]*", allow_greedy = true)]
    Comment,
    /// A word, `$left` included; `true` for a typed literal
    /// (`datetime(2024-01-01 10:00)`: a type name, then raw text up to `)` on
    /// the same line, as Kusto's lexer reads it).
    #[regex(r"\$?[A-Za-z_][A-Za-z0-9_]*", typed_literal)]
    Word(bool),
    /// The keywords with a hyphen: read as one token, split by [`fix_up`]
    /// where they are not an operator.
    #[regex(
        r"(project-away|project-rename|project-keep|project-reorder|parse-where|parse-kv|mv-expand|mv-apply|make-series|sample-distinct|top-nested|make-graph|graph-match|graph-shortest-paths|graph-to-table|graph-mark-components|top-hitters|granny-asc|granny-desc)"
    )]
    HyphenWord,
    /// `!has`, `!in~`, ...: a `!` and a word.
    #[regex(r"![a-z_0-9]+~?")]
    BangWord,
    #[regex(r"hint\.[A-Za-z_][A-Za-z0-9_]*")]
    HintName,
    /// A decimal, or a hexadecimal integer (`0x1F`, `0X1f`: an `int` or a
    /// `long`, as Kusto reads it). Kusto also takes a bare `0x`.
    #[regex(r"[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?")]
    #[regex(r"0[xX][0-9A-Fa-f]*")]
    Number,
    #[regex(
        r"[0-9]+(\.[0-9]+)?(days?|d|hours?|hrs?|h|minutes?|min|m|seconds?|sec|s|milliseconds?|ms|microseconds?|tick|ticks)"
    )]
    Timespan,
    /// `"a\"b"`, `'a'`, `@"a""b"`, `@'a''b'`, and the multi-line
    /// ```` ```a``` ```` and `~~~a~~~`, which hold anything but their own
    /// closing fence. Each may be obfuscated, `h` or `H` before it
    /// (`h"secret"`, `H@'x'`, ```` h```x``` ````): one string token, the
    /// prefix included.
    /// `false` when it never closes: the rest of the input is one error
    /// token, so that a broken string costs one scan, not one per character.
    #[token("\"", |lex| quoted(lex, b'"'))]
    #[token("'", |lex| quoted(lex, b'\''))]
    #[token("@\"", |lex| verbatim(lex, b'"'))]
    #[token("@'", |lex| verbatim(lex, b'\''))]
    #[token("```", |lex| fenced(lex, b'`'))]
    #[token("~~~", |lex| fenced(lex, b'~'))]
    #[token("h\"", |lex| quoted(lex, b'"'))]
    #[token("H\"", |lex| quoted(lex, b'"'))]
    #[token("h'", |lex| quoted(lex, b'\''))]
    #[token("H'", |lex| quoted(lex, b'\''))]
    #[token("h@\"", |lex| verbatim(lex, b'"'))]
    #[token("H@\"", |lex| verbatim(lex, b'"'))]
    #[token("h@'", |lex| verbatim(lex, b'\''))]
    #[token("H@'", |lex| verbatim(lex, b'\''))]
    #[token("h```", |lex| fenced(lex, b'`'))]
    #[token("H```", |lex| fenced(lex, b'`'))]
    #[token("h~~~", |lex| fenced(lex, b'~'))]
    #[token("H~~~", |lex| fenced(lex, b'~'))]
    String(bool),
    #[regex(r"==|!=|<>|<=|>=|<|>|=~|!~")]
    CmpOp,
    #[token("in~")]
    InTilde,
    #[token("=")]
    Eq,
    #[token("=>")]
    FatArrow,
    #[token("|")]
    Pipe,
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
    #[token(";")]
    Semicolon,
    #[token(":")]
    Colon,
    #[token(".")]
    Dot,
    #[token("..")]
    DotDot,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("*")]
    Star,
    #[token("/")]
    Slash,
    #[token("%")]
    Percent,
}

/// The rest of `"..."` or `'...'` after the opening quote: a backslash takes the
/// next character (not a line feed), and the quote ends it. Scanned by a loop:
/// a regex with a repeated group makes logos' generated code recurse per
/// repetition, which a long string turns into a stack overflow. An unclosed
/// string takes the rest of the input (`false`). The scan is [`quoted_end`],
/// proved (#2639); this is logos's side of it.
fn quoted(lex: &mut logos::Lexer<'_, Token>, quote: u8) -> bool {
    let (bump, closed) = quoted_end(lex.remainder(), quote);
    lex.bump(bump);
    closed
}

/// The rest of `@"..."` or `@'...'`: a doubled quote is one quote.
fn verbatim(lex: &mut logos::Lexer<'_, Token>, quote: u8) -> bool {
    let bytes = lex.remainder().as_bytes();
    let mut i = 0;
    while let Some(&byte) = bytes.get(i) {
        if byte == quote {
            if bytes.get(i + 1) == Some(&quote) {
                i += 2;
                continue;
            }
            lex.bump(i + 1);
            return true;
        }
        i += 1;
    }
    lex.bump(bytes.len());
    false
}

/// The rest of a multi-line string: up to the first three of the fence's
/// character in a row.
fn fenced(lex: &mut logos::Lexer<'_, Token>, fence: u8) -> bool {
    let bytes = lex.remainder().as_bytes();
    let mut run = 0;
    for (i, &byte) in bytes.iter().enumerate() {
        run = if byte == fence { run + 1 } else { 0 };
        if run == 3 {
            lex.bump(i + 1);
            return true;
        }
    }
    lex.bump(bytes.len());
    false
}

/// The type names that start a typed literal.
const TYPED_LITERAL_TYPES: [&str; 13] = [
    "bool", "date", "datetime", "decimal", "double", "guid", "int", "int32", "int64", "long",
    "real", "time", "timespan",
];

/// After a word: a typed literal when it is a type name and `(`, raw text
/// and `)` follow on the same line (the word and the literal become one
/// token), else a word. The scan is [`typed_scan`], proved (#2639); this is
/// logos's side of it: the word's end is where the scan starts, and a literal
/// is bumped over up to its `)`.
fn typed_literal(lex: &mut logos::Lexer<'_, Token>) -> bool {
    if !TYPED_LITERAL_TYPES.contains(&lex.slice()) || !lex.remainder().starts_with('(') {
        return false;
    }
    let at = lex.span().end;
    let (end, read) = typed_scan(lex.source(), at, &mut lex.extras);
    if read > 0 {
        crate::inspect::count_typed_literal_scan(read);
    }
    match end {
        Some(end) => {
            lex.bump(end - at);
            true
        }
        None => false,
    }
}

impl Default for TypedMiss {
    fn default() -> Self {
        Self::new()
    }
}

verus! {

// The scans that keep a broken string or typed literal from costing more than
// one pass are proved with Verus (#2639, `.agents/skills/verus/SKILL.md`),
// over the remainder's bytes: `quoted_end` is the reference scan `quoted_ref`,
// `typed_scan` is `typed_ref` for every memo `memo_ok` holds of, and leaves
// one. logos's callbacks above are the edge: they hand the scans the
// remainder, the word's end and the lexer's `extras`, and bump by what the
// scans return.

/// An index the scans return, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// Where the scan of `"..."` or `'...'` from `i`, after its opening quote,
/// ends, and whether the quote closed it: a backslash takes the byte after
/// it (not a line feed), the quote ends it, and a string that never closes,
/// or a backslash before a line feed or the end, takes the rest.
pub open spec fn quoted_ref(b: Seq<u8>, quote: u8, i: int) -> (int, bool)
    decreases b.len() - i,
{
    if i >= b.len() {
        (b.len() as int, false)
    } else if i >= 0 && b[i] == quote {
        (i + 1, true)
    } else if i >= 0 && b[i] == 0x5Cu8 {
        if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
            quoted_ref(b, quote, i + 2)
        } else {
            (b.len() as int, false)
        }
    } else {
        quoted_ref(b, quote, i + 1)
    }
}

/// The bytes `quoted` bumps over in `rest` (the text after the opening quote)
/// and whether the string closed: `quoted_ref` from 0. A closing quote is
/// ASCII, so the end, which is after it or at the end of `rest`, is a char
/// boundary (`Lexer::bump` refuses any other); one pass, a byte or an
/// escaped pair at a time.
fn quoted_end(rest: &str, quote: u8) -> (r: (usize, bool))
    requires
        quote < 0x80u8,
    ensures
        (r.0 as int, r.1) == quoted_ref(rest.spec_bytes(), quote, 0),
        r.0 <= rest.spec_bytes().len(),
        is_char_boundary(rest.spec_bytes(), r.0 as int),
{
    let bytes = rest.as_bytes();
    let len = bytes.len();
    proof {
        encode_utf8_valid_utf8(rest@);
        is_char_boundary_start_end_of_seq(rest.spec_bytes());
    }
    let mut i = 0;
    while i < len
        invariant
            quote < 0x80u8,
            len == bytes@.len(),
            bytes@ == rest.spec_bytes(),
            0 <= i <= len,
            quoted_ref(bytes@, quote, i as int) == quoted_ref(bytes@, quote, 0),
        decreases len - i,
    {
        let byte = bytes[i];
        if byte == quote {
            proof {
                encode_utf8_valid_utf8(rest@);
                assert(byte == bytes@[i as int]);
                assert(bytes@[i as int] < 0x80u8);
                lemma_ascii_char(bytes@, i as int);
            }
            return (i + 1, true);
        }
        if byte == b'\\' {
            if i + 1 < len && bytes[i + 1] != b'\n' {
                i += 2;
            } else {
                proof {
                    encode_utf8_valid_utf8(rest@);
                    is_char_boundary_start_end_of_seq(bytes@);
                }
                return (len, false);
            }
        } else {
            i += 1;
        }
    }
    proof {
        encode_utf8_valid_utf8(rest@);
        is_char_boundary_start_end_of_seq(bytes@);
    }
    (len, false)
}

/// Whether `c` ends the scan for a typed literal's `)`: the `)`, or the end
/// of the line.
pub open spec fn stops(c: u8) -> bool {
    c == 0x29u8 || c == 0x0Du8 || c == 0x0Au8
}

/// The first byte at or after `j` that stops the scan, or the end.
pub open spec fn stop_at(b: Seq<u8>, j: int) -> int
    decreases b.len() - j,
{
    if j >= b.len() {
        b.len() as int
    } else if j >= 0 && stops(b[j]) {
        j
    } else {
        stop_at(b, j + 1)
    }
}

/// The reference scan of a typed literal from the `(` at `at`, without a
/// memo: the index after the first `)` that comes before any line break,
/// `None` when a line break or the end comes first.
pub open spec fn typed_ref(b: Seq<u8>, at: int) -> Option<int> {
    let e = stop_at(b, at);
    if e < b.len() && b[e] == 0x29u8 {
        Some(e + 1)
    } else {
        None
    }
}

/// Where the scan for a typed literal's `)` last found the end of a line
/// first: a later `datetime(` before it cannot close either, so each line is
/// scanned once, however many unclosed literals it holds. The memo is the
/// interval `lo..miss`, whose every start the scan fails from (`misses`); the
/// ghosts count the bytes the scans read (`reads`), where the last scan's text
/// ended (`front`) and where the last word ended (`last`).
struct TypedMiss {
    lo: usize,
    miss: usize,
    reads: Ghost<int>,
    front: Ghost<int>,
    last: Ghost<int>,
}

/// No typed-literal scan from a start in `lo..hi` finds a `)`.
#[verifier::opaque]
spec fn misses(b: Seq<u8>, lo: int, hi: int) -> bool {
    forall|k: int| lo <= k < hi ==> #[trigger] typed_ref(b, k) is None
}

/// What the memo says of the source is true, and its counts are in step:
/// every scan from a start in `lo..miss` fails; the memo lies inside the
/// source; the bytes read are at most where the reading has got to, which is
/// inside the source; and that is either no further than the last word's end
/// or no further than one past `miss`, where the failed scan stopped.
spec fn memo_ok(m: TypedMiss, b: Seq<u8>) -> bool {
    &&& m.lo <= m.miss <= b.len()
    &&& misses(b, m.lo as int, m.miss as int)
    &&& m.lo <= m.last@ <= b.len()
    &&& 0 <= m.reads@ <= m.front@ <= b.len()
    &&& m.front@ <= m.last@ || m.front@ <= m.miss + 1
    // `miss` is where a failed scan stopped, at a line break or the end; with
    // no failed scan, the reading is no further than the last word.
    &&& m.lo < m.miss ==> m.miss == b.len() || stops(b[m.miss as int])
    &&& m.lo == m.miss ==> m.front@ <= m.last@
}

impl TypedMiss {
    /// The memo that says nothing: true of every source.
    fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>| #[trigger] memo_ok(r, b),
    {
        let r = TypedMiss { lo: 0, miss: 0, reads: Ghost(0), front: Ghost(0), last: Ghost(0) };
        proof {
            assert forall|b: Seq<u8>| #[trigger] memo_ok(r, b) by {
                reveal(misses);
            }
        }
        r
    }
}

/// Every scan from a start between `at` and the first stop fails to find a
/// `)` when the one from `at` does: they read the same bytes up to it.
proof fn lemma_stop_from(b: Seq<u8>, at: int, k: int)
    requires
        0 <= at <= k <= stop_at(b, at),
    ensures
        stop_at(b, k) == stop_at(b, at),
    decreases k - at,
{
    if at < k {
        lemma_stop_from(b, at + 1, k);
    }
}

/// `stop_at` is at or after its start and inside the source, at a stop
/// unless it is the end.
proof fn lemma_stop_at(b: Seq<u8>, j: int)
    requires
        0 <= j,
    ensures
        j <= stop_at(b, j) || j > b.len(),
        stop_at(b, j) <= b.len() || j > b.len(),
        stop_at(b, j) < b.len() ==> stops(b[stop_at(b, j)]),
        forall|k: int| j <= k < stop_at(b, j) ==> !stops(#[trigger] b[k]),
    decreases b.len() - j,
{
    if j < b.len() && !stops(b[j]) {
        lemma_stop_at(b, j + 1);
    }
}

/// The scan for a typed literal's `)` from the `(` at `at` of `s`: the index
/// after the `)` and the bytes read. It is `typed_ref` whatever the memo says
/// of the source, and the memo stays true: a scan that fails records the
/// line it stopped at, so a later start before it is not scanned again, each
/// byte being read once (the bytes read, `reads`, never pass `front`, which
/// stays inside the source). logos calls it at increasing word ends (`last`),
/// which the callback above cannot state: it is trusted
/// (docs/internal/proofs.md). The end is after a `)`, which is ASCII, so a
/// char boundary.
fn typed_scan(s: &str, at: usize, memo: &mut TypedMiss) -> (r: (Option<usize>, usize))
    requires
        memo_ok(*old(memo), s.spec_bytes()),
        at < s.spec_bytes().len(),
        s.spec_bytes()[at as int] == 0x28u8,
        old(memo).last@ <= at,
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt(r.0) == typed_ref(s.spec_bytes(), at as int),
        r.0 matches Some(e) ==> at < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).reads@ == old(memo).reads@ + r.1,
        final(memo).last@ == match r.0 {
            Some(e) => e as int,
            None => at as int,
        },
{
    let b = s.as_bytes();
    let len = b.len();
    if memo.lo <= at && at < memo.miss {
        proof {
            reveal(misses);
        }
        memo.last = Ghost(at as int);
        return (None, 0);
    }
    // Not skipped: `at` is past what the last scan read. Either that was no
    // further than the last word's end, or it stopped at `miss`, which is not
    // the `(` at `at`.
    proof {
        reveal(misses);
        assert(memo.front@ <= at as int) by {
            if !(memo.front@ <= memo.last@) {
                assert(memo.lo < memo.miss);
                assert(at >= memo.miss);
                assert(at != memo.miss);
            }
        }
    }
    let mut j = at;
    while j < len && b[j] != b')' && b[j] != b'\r' && b[j] != b'\n'
        invariant
            len == b@.len(),
            at <= j <= len,
            stop_at(b@, j as int) == stop_at(b@, at as int),
        decreases len - j,
    {
        j += 1;
    }
    proof {
        lemma_stop_at(b@, at as int);
        assert(stop_at(b@, at as int) == j);
    }
    // What the scan read: the text up to the stop, the stop included.
    let read = if j < len {
        j + 1 - at
    } else {
        len - at
    };
    if j < len && b[j] == b')' {
        proof {
            encode_utf8_valid_utf8(s@);
            lemma_ascii_char(b@, j as int);
        }
        memo.reads = Ghost(memo.reads@ + read);
        memo.front = Ghost((j + 1) as int);
        memo.last = Ghost((j + 1) as int);
        return (Some(j + 1), read);
    }
    // No `)` first: every start up to the stop fails the same way.
    proof {
        reveal(misses);
        lemma_stop_at(b@, at as int);
        assert forall|k: int| at <= k < j implies #[trigger] typed_ref(b@, k) is None by {
            lemma_stop_from(b@, at as int, k);
        }
    }
    memo.lo = at;
    memo.miss = j;
    memo.reads = Ghost(memo.reads@ + read);
    memo.front = Ghost(at + read as int);
    memo.last = Ghost(at as int);
    (None, read)
}

} // verus!

/// Whether `c` is white space as the `Whitespace` token reads it (`\s`).
fn is_white_space(c: char) -> bool {
    matches!(
        c,
        '\t' | '\n'
            | '\u{0B}'
            | '\u{0C}'
            | '\r'
            | ' '
            | '\u{85}'
            | '\u{A0}'
            | '\u{1680}'
            | '\u{2000}'
            ..='\u{200A}' | '\u{2028}' | '\u{2029}' | '\u{202F}' | '\u{205F}' | '\u{3000}'
    )
}

/// The rest of a run of white space after its first character, by a loop.
fn white_space_run(lex: &mut logos::Lexer<'_, Token>) {
    let rest = lex.remainder();
    let end = rest
        .char_indices()
        .find(|&(_, c)| !is_white_space(c))
        .map_or(rest.len(), |(at, _)| at);
    lex.bump(end);
}

/// The kind of a logos token and its text.
fn kind_of(token: Result<Token, ()>, text: &str) -> K {
    let Ok(token) = token else {
        return K::ERROR_TOKEN;
    };
    match token {
        Token::Whitespace => K::WHITESPACE,
        Token::Comment => K::COMMENT,
        Token::Word(true) => K::TYPED_LITERAL,
        Token::Word(false) | Token::HyphenWord => word_kind(text).unwrap_or(K::IDENT),
        Token::BangWord => word_kind(text).unwrap_or(K::ERROR_TOKEN),
        Token::HintName => K::HINT_NAME,
        Token::Number => K::NUMBER,
        Token::Timespan => K::TIMESPAN,
        Token::String(true) => K::STRING,
        Token::String(false) => K::ERROR_TOKEN,
        Token::CmpOp => K::CMP_OP,
        Token::InTilde => K::SET_OP,
        Token::Eq => K::EQ,
        Token::FatArrow => K::FAT_ARROW,
        Token::Pipe => K::PIPE,
        Token::LParen => K::L_PAREN,
        Token::RParen => K::R_PAREN,
        Token::LBracket => K::L_BRACKET,
        Token::RBracket => K::R_BRACKET,
        Token::LBrace => K::L_BRACE,
        Token::RBrace => K::R_BRACE,
        Token::Comma => K::COMMA,
        Token::Semicolon => K::SEMICOLON,
        Token::Colon => K::COLON,
        Token::Dot => K::DOT,
        Token::DotDot => K::DOT_DOT,
        Token::Plus => K::PLUS,
        Token::Minus => K::MINUS,
        Token::Star => K::STAR,
        Token::Slash => K::SLASH,
        Token::Percent => K::PERCENT,
    }
}

/// The kinds that end a primary expression: a `[` after one indexes it.
const ENDS_A_VALUE: [K; 6] = [
    K::IDENT,
    K::R_PAREN,
    K::R_BRACKET,
    K::STRING,
    K::QUOTED_IDENT,
    K::DOT,
];

/// The kinds a hyphen keyword may follow: an operator starts after a pipe,
/// after the `(` of a sub-pipeline, after the comma of `top-nested`, and
/// after the `with` of `facet` (only there: `| with a-b` is an unknown
/// operator `with` and a subtraction).
const BEFORE_AN_OPERATOR: [K; 3] = [K::PIPE, K::L_PAREN, K::COMMA];

/// The range of `['Display Name']` or `["c"]` when `lexemes` starts with its
/// three touching tokens: `[`, a quoted string with no line break in it (not
/// a verbatim or multi-line one), `]`.
fn quoted_name(source: &str, lexemes: &[Lexeme]) -> Option<TextRange> {
    let [open, string, close, ..] = lexemes else {
        return None;
    };
    let text = slice(source, string.range);
    let plain = K::from_raw(string.kind) == K::STRING
        && text.starts_with(['"', '\''])
        && !text.contains(['\r', '\n']);
    let touching =
        open.range.end() == string.range.start() && string.range.end() == close.range.start();
    (plain && touching && K::from_raw(close.kind) == K::R_BRACKET)
        .then(|| TextRange::new(open.range.start(), close.range.end()))
}

verus! {

// `fix_up` is proved with Verus (#2639, `.agents/skills/verus/SKILL.md`) over
// the lexemes' spans: when the lexemes it is given tile the source (as
// `opentide_parse::lex`'s do, `lex_tokens`), so do the ones it gives back.
// A quoted name is the three touching lexemes `[`, string, `]` as one, from
// the first's start to the third's end; a split word is cut at each ASCII
// `-` it holds, into the non-empty pieces between and the `-` each, so every
// cut is a char boundary. Which kinds the lexemes have and what the parser
// asked for (`index_at`) only choose between cuts that each tile: the proof
// holds whatever they answer.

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

/// Whether `l` is blank or a comment. Trusted to return; the tiling holds
/// whatever it answers.
#[verifier::external_body]
fn is_trivia(l: &Lexeme) -> bool {
    matches!(K::from_raw(l.kind), K::WHITESPACE | K::COMMENT)
}

/// `l`'s kind. Trusted to return.
#[verifier::external_body]
fn kind_of_lexeme(l: &Lexeme) -> rowan::SyntaxKind {
    l.kind
}

/// Whether `lexemes[i..]` is `['name']` where a quoted name is read: a `[`
/// that follows no value and that the parser did not read as an index, a
/// plain string and a `]`, touching. Trusted to return; the tiling holds
/// whatever it answers.
#[verifier::external_body]
fn opens_name(
    source: &str,
    lexemes: &[Lexeme],
    i: usize,
    previous: Option<rowan::SyntaxKind>,
    index_at: &[TextSize],
) -> bool {
    let Some(lexeme) = lexemes.get(i) else {
        return false;
    };
    K::from_raw(lexeme.kind) == K::L_BRACKET
        && !previous.is_some_and(|p| ENDS_A_VALUE.contains(&K::from_raw(p)))
        && index_at.binary_search(&lexeme.range.start()).is_err()
        && quoted_name(source, lexemes.get(i..).unwrap_or_default()).is_some()
}

/// Whether a `facet` came since the last pipe, after `l`. Trusted to return.
#[verifier::external_body]
fn facet_after(l: &Lexeme, in_facet: bool) -> bool {
    match K::from_raw(l.kind) {
        K::PIPE => false,
        K::FACET_KW => true,
        _ => in_facet,
    }
}

/// Whether the word `l` is split at its hyphens: a hyphen keyword that does
/// not start an operator here, or that the parser read as an expression.
/// Trusted to return; the tiling holds whatever it answers.
#[verifier::external_body]
fn splits(
    source: &str,
    l: &Lexeme,
    previous: Option<rowan::SyntaxKind>,
    in_facet: bool,
    index_at: &[TextSize],
) -> bool {
    let kind = K::from_raw(l.kind);
    let text = slice(source, l.range);
    if matches!(kind, K::GRANNY_ASC_KW | K::GRANNY_DESC_KW) || !(text.contains('-') && kind.is_word()) {
        return false;
    }
    let previous = previous.map(K::from_raw);
    let facet_with = previous == Some(K::WITH_KW) && in_facet;
    let in_expression = index_at.binary_search(&l.range.start()).is_ok();
    in_expression || !(facet_with || previous.is_some_and(|p| BEFORE_AN_OPERATOR.contains(&p)))
}

/// The kind of the piece `source[from..to]` of a split word: the keyword it
/// spells, or a name. Trusted to return.
#[verifier::external_body]
fn piece_kind(source: &str, from: usize, to: usize) -> rowan::SyntaxKind {
    word_kind(source.get(from..to).unwrap_or_default()).unwrap_or(K::IDENT).raw()
}

/// A kind the pass gives: a quoted name, a `.` or a `-`, a name. Trusted to
/// return.
#[verifier::external_body]
fn made_kind(made: Made) -> rowan::SyntaxKind {
    match made {
        Made::QuotedIdent => K::QUOTED_IDENT,
        Made::Dot => K::DOT,
        Made::Minus => K::MINUS,
        Made::Ident => K::IDENT,
    }
    .raw()
}

/// The kinds of [`made_kind`].
pub enum Made {
    /// `['Display Name']`.
    QuotedIdent,
    /// A `.` cut off a word.
    Dot,
    /// A `-` cut off a word.
    Minus,
    /// A name.
    Ident,
}

/// The spans of `ls`, in order.
pub open spec fn spans_of(ls: Seq<Lexeme>) -> Seq<(int, int)> {
    ls.map_values(|l: Lexeme| lexeme_span(l))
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

/// Pushes a new lexeme of `kind` over `pos..end` onto `out`, whose spans
/// tile `b[0..pos]`.
fn push_new(
    out: &mut Vec<Lexeme>,
    kind: rowan::SyntaxKind,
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
    push_lexeme(out, kind, pos, end);
    proof {
        assert(out@ =~= old(out)@.push(out@.last()));
        assert(spans_of(out@) =~= before + seq![(pos as int, end as int)]);
        lemma_tiles_between_one(b, pos as int, end as int);
        lemma_tiles_between_append(before, seq![(pos as int, end as int)], b, 0, pos as int, end as int);
    };
}

/// Cuts the word at `start..end` at its hyphens: the non-empty pieces
/// between them, each a keyword or a name, and each `-`. Gives the kind of
/// the last lexeme.
fn split_word(
    source: &str,
    b: &[u8],
    start: usize,
    end: usize,
    out: &mut Vec<Lexeme>,
) -> (last: rowan::SyntaxKind)
    requires
        b@ == source.spec_bytes(),
        vstd::utf8::valid_utf8(b@),
        start < end <= b@.len(),
        is_char_boundary(b@, end as int),
        tiles_between(spans_of(old(out)@), b@, 0, start as int),
    ensures
        tiles_between(spans_of(final(out)@), b@, 0, end as int),
{
    let mut last = made_kind(Made::Ident);
    let mut from = start;
    loop
        invariant
            b@ == source.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            start <= from <= end <= b@.len(),
            is_char_boundary(b@, end as int),
            tiles_between(spans_of(out@), b@, 0, from as int),
        decreases end - from,
    {
        let mut cut = from;
        while cut < end && b[cut] != b'-'
            invariant
                from <= cut <= end <= b@.len(),
            decreases end - cut,
        {
            cut += 1;
        }
        if cut < end {
            proof {
                lemma_ascii_char(b@, cut as int);
            };
        }
        if cut > from {
            let kind = piece_kind(source, from, cut);
            push_new(out, kind, from, cut, Ghost(b@));
            last = kind;
        }
        if cut >= end {
            return last;
        }
        let kind = made_kind(if b[cut] == b'.' { Made::Dot } else { Made::Minus });
        push_new(out, kind, cut, cut + 1, Ghost(b@));
        last = kind;
        from = cut + 1;
    }
}

/// [`fix_up`] over the lexemes' spans: when `lexemes` tile `source`, so do
/// the lexemes it returns.
fn fix_spans(source: &str, lexemes: &[Lexeme], index_at: &[TextSize]) -> (out: Vec<Lexeme>)
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(out@, source.spec_bytes()),
{
    let b = source.as_bytes();
    let ghost bs = source.spec_bytes();
    proof {
        encode_utf8_valid_utf8(source@);
        assert(spans_of(lexemes@) =~= lexemes@.map_values(|l: Lexeme| lexeme_span(l)));
    }
    let n = lexemes.len();
    let mut out: Vec<Lexeme> = Vec::with_capacity(n);
    let mut previous: Option<rowan::SyntaxKind> = None;
    // Since the last pipe, a `facet` came: its `with` may start an operator.
    let mut in_facet = false;
    let mut i: usize = 0;
    let ghost mut pos: int = 0;
    proof {
        assert(spans_of(out@) =~= Seq::<(int, int)>::empty());
    }
    while i < n
        invariant
            n == lexemes@.len(),
            b@ == bs,
            bs == source.spec_bytes(),
            vstd::utf8::valid_utf8(bs),
            i <= n,
            tiles_between(spans_of(lexemes@), bs, 0, bs.len() as int),
            tiles_between(spans_of(out@), bs, 0, pos),
            i < n ==> pos == lexeme_span(lexemes@[i as int]).0,
            i == n ==> pos == bs.len(),
        decreases n - i,
    {
        let l = copied(&lexemes[i]);
        let (start, end) = span(&l);
        let ghost sp = spans_of(lexemes@);
        proof {
            assert(sp[i as int] == lexeme_span(lexemes@[i as int]));
            lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, i as int);
        }
        let mut taken: usize = 1;
        if is_trivia(&l) {
            push(&mut out, l, Ghost(bs), Ghost(pos));
        } else if n - i > 2 && opens_name(source, lexemes, i, previous, index_at) {
            // `['Display Name']`: three tokens that touch, a name.
            let close_end = span(&lexemes[i + 2]).1;
            proof {
                assert(sp[i as int + 2] == lexeme_span(lexemes@[i as int + 2]));
                lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, i as int + 2);
                assert(sp[i as int + 1] == lexeme_span(lexemes@[i as int + 1]));
                assert(sp[i as int].1 == sp[i as int + 1].0);
                assert(sp[i as int + 1].1 == sp[i as int + 2].0);
                assert(sp[i as int + 1].0 < sp[i as int + 1].1);
            }
            push_new(&mut out, made_kind(Made::QuotedIdent), start, close_end, Ghost(bs));
            previous = Some(made_kind(Made::QuotedIdent));
            taken = 3;
        } else {
            in_facet = facet_after(&l, in_facet);
            if splits(source, &l, previous, in_facet, index_at) {
                previous = Some(split_word(source, b, start, end, &mut out));
            } else {
                push(&mut out, l, Ghost(bs), Ghost(pos));
                previous = Some(kind_of_lexeme(&l));
            }
        }
        proof {
            let last = (i + taken - 1) as int;
            assert(sp[last] == lexeme_span(lexemes@[last]));
            pos = sp[last].1;
            let next = (i + taken) as int;
            if next < n {
                assert(sp[next] == lexeme_span(lexemes@[next]));
                assert(sp[next - 1].1 == sp[next].0);
            } else {
                assert(sp.last() == sp[n - 1]);
            }
        }
        i += taken;
    }
    proof {
        assert(spans_of(out@) =~= out@.map_values(|l: Lexeme| lexeme_span(l)));
    }
    out
}

} // verus!

/// The driver's call and the post-pass, proved in a module of their own:
/// `fix_spans`' proof is sensitive to what else its module declares.
mod driver {
    use super::{Token, fix_spans, kind_of};
    #[cfg(verus_keep_ghost)]
    use opentide_parse::tiled;
    use opentide_parse::{Grammar, Input, Lexeme, lex};
    use rowan::TextSize;
    use vstd::prelude::*;
    #[cfg(verus_keep_ghost)]
    use vstd::string::StringSliceAdditionalSpecFns;

    verus! {

    // The logos token, opaque to the proofs: the driver only names it.
    #[cfg(verus_keep_ghost)]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub(super) struct ExToken(Token);

    /// The kind of a token, or of logos's error, and its text. Claims nothing:
    /// the kind does not move a lexeme's span.
    #[verifier::external_body]
    fn token_kind(token: Result<Token, ()>, text: &str) -> rowan::SyntaxKind {
        kind_of(token, text).raw()
    }

    /// Lexes `source`: every byte is in one lexeme (whitespace and comments
    /// are trivia, a character no token takes is an `ERROR_TOKEN`).
    pub(crate) fn lex_kql(source: &str) -> (r: Vec<Lexeme>)
        ensures
            tiled(r@, source.spec_bytes()),
    {
        lex_kql_indexing(source, &[])
    }

    /// [`lex_kql`], reading the brackets that open at `index_at` (sorted) as an index
    /// (`[`, a string, `]`), never as a quoted name: where the parser found a
    /// quoted name right after an expression, which the old grammar read as
    /// `step['x']`. A hyphen keyword that starts at one of `index_at` is split
    /// into names and a minus: where the parser found it starting an expression
    /// (`count(project-away)`), as the old grammar read it.
    pub(crate) fn lex_kql_indexing(source: &str, index_at: &[TextSize]) -> (r: Vec<Lexeme>)
        ensures
            tiled(r@, source.spec_bytes()),
    {
        let lexemes = lex::<Token>(source, token_kind);
        fix_up(source, lexemes, index_at)
    }

    /// The parser's input: `source`'s lexemes ([`lex_kql_indexing`]), which tile
    /// it.
    pub(crate) fn input<'s>(source: &'s str, index_at: &[TextSize], grammar: Grammar) -> Input<'s> {
        Input::new(source, lex_kql_indexing(source, index_at), grammar)
    }

    /// What the lexer cannot decide on one token, decided on its neighbours (the
    /// tree-sitter lexer knew which tokens its grammar could take here):
    ///
    /// - a hyphen keyword (`parse-where`) that does not start an operator is a
    ///   subtraction of names (`a - b`), so it is split; after a `(` or a `,`
    ///   it may start one, unless the parser said it starts an expression;
    /// - `['k']` after a value (`d['k']`, `d.['k']`) is an index, not a quoted
    ///   name: split into `[`, the string and `]`.
    pub(super) fn fix_up(source: &str, lexemes: Vec<Lexeme>, index_at: &[TextSize]) -> (r: Vec<Lexeme>)
        requires
            tiled(lexemes@, source.spec_bytes()),
        ensures
            tiled(r@, source.spec_bytes()),
    {
        fix_spans(source, &lexemes, index_at)
    }

    } // verus!
}

#[cfg(test)]
use driver::fix_up;
pub(crate) use driver::{input, lex_kql};
#[cfg(test)]
use opentide_parse::lex;

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::syntax::{OPERATOR_WORDS, TEXTS};

    /// The pass as it was before its proof (#2639).
    fn fix_up_as_before(source: &str, lexemes: Vec<Lexeme>, index_at: &[TextSize]) -> Vec<Lexeme> {
        let mut out: Vec<Lexeme> = Vec::with_capacity(lexemes.len());
        let mut previous = None;
        // Since the last pipe, a `facet` came: its `with` may start an operator.
        let mut in_facet = false;
        let mut i = 0;
        while let Some(lexeme) = lexemes.get(i) {
            i += 1;
            let kind = K::from_raw(lexeme.kind);
            if kind == K::WHITESPACE || kind == K::COMMENT {
                out.push(*lexeme);
                continue;
            }
            if kind == K::L_BRACKET
                && !previous.is_some_and(|p| ENDS_A_VALUE.contains(&p))
                && index_at.binary_search(&lexeme.range.start()).is_err()
                && let Some(range) = quoted_name(source, &lexemes[i - 1..])
            {
                // `['Display Name']`: three tokens that touch, a name.
                out.push(Lexeme {
                    kind: K::QUOTED_IDENT.raw(),
                    range,
                });
                previous = Some(K::QUOTED_IDENT);
                i += 2;
                continue;
            }
            match kind {
                K::PIPE => in_facet = false,
                K::FACET_KW => in_facet = true,
                _ => {}
            }
            let text = slice(source, lexeme.range);
            let split_at: Vec<usize> = match kind {
                K::GRANNY_ASC_KW | K::GRANNY_DESC_KW => Vec::new(),
                kind if text.contains('-') && kind.is_word() => {
                    let facet_with = previous == Some(K::WITH_KW) && in_facet;
                    // Where the parser wanted an expression (`count(project-away)`):
                    // names and a minus, whatever came before.
                    let in_expression = index_at.binary_search(&lexeme.range.start()).is_ok();
                    if !in_expression
                        && (facet_with || previous.is_some_and(|p| BEFORE_AN_OPERATOR.contains(&p)))
                    {
                        Vec::new()
                    } else {
                        text.match_indices('-').map(|(at, _)| at).collect()
                    }
                }
                _ => Vec::new(),
            };
            if split_at.is_empty() {
                out.push(*lexeme);
                previous = Some(kind);
                continue;
            }
            previous = Some(split_words_as_before(
                lexeme.range,
                text,
                &split_at,
                &mut out,
            ));
        }
        out
    }

    /// Cuts the word at `range` at the separators `at` (byte offsets of a `-` or
    /// a `.` in `text`): each piece is a word (a keyword or a name), each
    /// separator a `-` or a `.`. Returns the kind of the last lexeme.
    #[expect(
        clippy::string_slice,
        reason = "`at` holds the offsets of ASCII `-` and `.` in `text`: each piece starts after one, or at 0, and ends at one or at the end"
    )]
    fn split_words_as_before(
        range: TextRange,
        text: &str,
        at: &[usize],
        out: &mut Vec<Lexeme>,
    ) -> K {
        let base = range.start();
        let to = |n: usize| base + TextSize::try_from(n).unwrap_or_default();
        let mut from = 0;
        let mut last = K::IDENT;
        for &cut in at.iter().chain(std::iter::once(&text.len())) {
            if cut > from {
                last = word_kind(&text[from..cut]).unwrap_or(K::IDENT);
                out.push(Lexeme {
                    kind: last.raw(),
                    range: TextRange::new(to(from), to(cut)),
                });
            }
            if cut < text.len() {
                last = if text.as_bytes()[cut] == b'.' {
                    K::DOT
                } else {
                    K::MINUS
                };
                out.push(Lexeme {
                    kind: last.raw(),
                    range: TextRange::new(to(cut), to(cut + 1)),
                });
            }
            from = cut + 1;
        }
        last
    }

    #[test]
    fn the_proved_fix_up_is_the_one_before_it() {
        let alphabet = [
            "parse-where",
            "project-away",
            "a-b",
            "-",
            "facet",
            "with",
            "[",
            "'x'",
            "\"y\"",
            "]",
            "|",
            "(",
            ",",
            ".",
            "d",
            " ",
            "x-",
            "é",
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
            let lexemes = lex::<Token>(source, |token, text| kind_of(token, text).raw());
            let every: Vec<TextSize> = lexemes.iter().map(|l| l.range.start()).collect();
            for index_at in [&[][..], &every[..]] {
                assert_eq!(
                    fix_up(source, lexemes.clone(), index_at),
                    fix_up_as_before(source, lexemes.clone(), index_at),
                    "{source:?} {index_at:?}"
                );
            }
        }
    }

    fn kinds(source: &str) -> Vec<(K, &str)> {
        lex_kql(source)
            .into_iter()
            .filter(|l| !matches!(K::from_raw(l.kind), K::WHITESPACE))
            .map(|l| (K::from_raw(l.kind), slice(source, l.range)))
            .collect()
    }

    #[test]
    fn every_word_and_symbol_lexes_as_its_kind() {
        for (text, kind) in TEXTS {
            // Hyphen keywords are operators after a pipe.
            let source = format!("| {text}");
            assert_eq!(kinds(&source)[1], (*kind, *text), "{text}");
        }
        for (text, kind) in OPERATOR_WORDS {
            assert_eq!(kinds(text), vec![(*kind, *text)], "{text}");
        }
    }

    #[test]
    fn names_numbers_and_timespans() {
        assert_eq!(
            kinds("$left Foo_1 1 1.5e3 5m 1.5h 10min 3dx"),
            vec![
                (K::IDENT, "$left"),
                (K::IDENT, "Foo_1"),
                (K::NUMBER, "1"),
                (K::NUMBER, "1.5e3"),
                (K::TIMESPAN, "5m"),
                (K::TIMESPAN, "1.5h"),
                (K::TIMESPAN, "10min"),
                (K::TIMESPAN, "3d"),
                (K::IDENT, "x"),
            ]
        );
        assert_eq!(
            kinds("0x1F 0X1f 0xFFFFFFFFFFFFFFFF 0x 0xg"),
            vec![
                (K::NUMBER, "0x1F"),
                (K::NUMBER, "0X1f"),
                (K::NUMBER, "0xFFFFFFFFFFFFFFFF"),
                (K::NUMBER, "0x"),
                (K::NUMBER, "0x"),
                (K::IDENT, "g"),
            ]
        );
        assert_eq!(
            kinds("1..3 2.x"),
            vec![
                (K::NUMBER, "1"),
                (K::DOT_DOT, ".."),
                (K::NUMBER, "3"),
                (K::NUMBER, "2"),
                (K::DOT, "."),
                (K::IDENT, "x"),
            ]
        );
    }

    #[test]
    fn strings_in_every_form() {
        for text in [
            r#""a\"b""#,
            r#"'a\'b'"#,
            r#"@"a""b""#,
            r#"@'a''b'"#,
            "```a\n\"b\" `c` ``d```",
            "~~~a\n~b~~c~~~",
        ] {
            assert_eq!(kinds(text), vec![(K::STRING, text)], "{text}");
            // Obfuscated: `h` or `H` before any of them is the same string.
            for prefix in ["h", "H"] {
                let obfuscated = format!("{prefix}{text}");
                assert_eq!(
                    kinds(&obfuscated),
                    vec![(K::STRING, obfuscated.as_str())],
                    "{obfuscated}"
                );
            }
        }
        // Only right before the quote: `h "a"` is a name and a string, and a
        // longer word before a quote stays a word.
        assert_eq!(
            kinds(r#"h "a" ah"b""#),
            vec![
                (K::IDENT, "h"),
                (K::STRING, r#""a""#),
                (K::IDENT, "ah"),
                (K::STRING, r#""b""#),
            ]
        );
        assert_eq!(kinds("h'a"), vec![(K::ERROR_TOKEN, "h'a")]);
        // The fence ends at its first three characters.
        assert_eq!(
            kinds("```a````"),
            vec![(K::STRING, "```a```"), (K::ERROR_TOKEN, "`")]
        );
        // Unclosed: the rest of the input is one error token.
        assert_eq!(
            kinds("x \"a\nb"),
            vec![(K::IDENT, "x"), (K::ERROR_TOKEN, "\"a\nb")]
        );
        assert_eq!(kinds("```a`` b"), vec![(K::ERROR_TOKEN, "```a`` b")]);
        assert_eq!(kinds("@'a''"), vec![(K::ERROR_TOKEN, "@'a''")]);
    }

    #[test]
    fn only_slash_slash_starts_a_comment() {
        assert_eq!(kinds("a // b */\nc")[1], (K::COMMENT, "// b */"));
        let got: Vec<K> = kinds("a /* b */ c").iter().map(|t| t.0).collect();
        assert_eq!(
            got,
            [
                K::IDENT,
                K::SLASH,
                K::STAR,
                K::IDENT,
                K::STAR,
                K::SLASH,
                K::IDENT
            ]
        );
    }

    #[test]
    fn typed_literals_and_the_names_they_fall_back_to() {
        assert_eq!(kinds("datetime(2024-01-01 10:00)")[0].0, K::TYPED_LITERAL);
        assert_eq!(kinds("long(null)")[0].0, K::TYPED_LITERAL);
        // No `)` on the line: a name and a parenthesis.
        assert_eq!(
            kinds("int(1\n)"),
            vec![
                (K::IDENT, "int"),
                (K::L_PAREN, "("),
                (K::NUMBER, "1"),
                (K::R_PAREN, ")")
            ]
        );
        assert_eq!(kinds("time_x(1)")[0], (K::IDENT, "time_x"));
    }

    #[test]
    fn operators_made_of_words_and_bangs() {
        let got: Vec<K> = kinds("a !has b !in~ (c) !~ d !x in~")
            .iter()
            .map(|t| t.0)
            .collect();
        assert_eq!(
            got,
            [
                K::IDENT,
                K::CMP_OP,
                K::IDENT,
                K::SET_OP,
                K::L_PAREN,
                K::IDENT,
                K::R_PAREN,
                K::CMP_OP,
                K::IDENT,
                K::ERROR_TOKEN,
                K::SET_OP
            ]
        );
        assert_eq!(kinds("a==b<>c<=d=~e=>f")[1].0, K::CMP_OP);
    }

    #[test]
    fn a_hyphen_keyword_is_an_operator_only_where_one_starts() {
        assert_eq!(
            kinds("T | project-away a")[2],
            (K::PROJECT_AWAY_KW, "project-away")
        );
        assert_eq!(
            kinds("T | take 1 | parse-kv x")[5],
            (K::PARSE_KV_KW, "parse-kv")
        );
        let got: Vec<K> = kinds("x = parse-where").iter().map(|t| t.0).collect();
        assert_eq!(got, [K::IDENT, K::EQ, K::PARSE_KW, K::MINUS, K::WHERE_KW]);
        assert_eq!(kinds("a graph-shortest-paths").len(), 6);
        assert_eq!(kinds("a granny-asc")[1], (K::GRANNY_ASC_KW, "granny-asc"));
    }

    #[test]
    fn a_hint_is_one_token_wherever_it_stands() {
        // As tree-sitter lexed it: `hint.x` is a hint name, so a member `x` of
        // a column `hint` is a syntax error there (and here).
        assert_eq!(
            kinds("summarize hint.strategy = shuffle")[1],
            (K::HINT_NAME, "hint.strategy")
        );
        assert_eq!(kinds("hint.x == 1")[0], (K::HINT_NAME, "hint.x"));
        assert_eq!(kinds("hint .x")[0], (K::IDENT, "hint"));
    }

    #[test]
    fn a_bracketed_string_is_a_name_or_an_index() {
        assert_eq!(kinds("project ['a b']")[1], (K::QUOTED_IDENT, "['a b']"));
        assert_eq!(kinds("x, [\"a\"]")[2], (K::QUOTED_IDENT, "[\"a\"]"));
        let got: Vec<K> = kinds("d['k']").iter().map(|t| t.0).collect();
        assert_eq!(got, [K::IDENT, K::L_BRACKET, K::STRING, K::R_BRACKET]);
        let got: Vec<K> = kinds("d.[\"a.b\"]").iter().map(|t| t.0).collect();
        assert_eq!(
            got,
            [K::IDENT, K::DOT, K::L_BRACKET, K::STRING, K::R_BRACKET]
        );
        assert_eq!(kinds("a['x']['y']").len(), 7);
    }

    /// The lexemes feed the toolkit and come back as a lossless tree of this
    /// language's kinds.
    #[test]
    fn the_lexemes_build_a_lossless_tree() {
        use crate::syntax::{SyntaxNode, SyntaxToken};
        use opentide_parse::{Grammar, Input, Parser, build};
        let source = "T | where a == 1 // c\n| take 5";
        let grammar = Grammar {
            eof: K::EOF.raw(),
            error: K::ERROR.raw(),
            trivia: opentide_parse::token_set![K::WHITESPACE.raw(), K::COMMENT.raw()],
            max_depth: 64,
        };
        let input = Input::new(source, lex_kql(source), grammar);
        let mut p = Parser::new(&input);
        let root = p.start();
        while !p.at_eof() {
            p.bump();
        }
        root.complete(&mut p, K::SOURCE_FILE.raw());
        let tree = SyntaxNode::new_root(build(&input, p.finish()).green);
        assert_eq!(tree.kind(), K::SOURCE_FILE);
        assert_eq!(tree.to_string(), source);
        let comment = tree
            .descendants_with_tokens()
            .filter_map(|e| e.into_token())
            .find(|t: &SyntaxToken| t.kind() == K::COMMENT);
        assert_eq!(
            comment.map(|t| t.text().to_owned()),
            Some("// c".to_owned())
        );
    }

    /// Found by review (#1314): a run of multi-byte white space (`\u{3000}`,
    /// `\u{A0}`) aborted on a 1 MB stack: the repeated class recursed once
    /// per character in logos' generated code. A run is one token whatever
    /// its length or mix, and `\s` is still the set it was.
    #[test]
    fn a_long_run_of_white_space_is_one_token_on_a_small_stack() {
        for unit in ["\u{3000}", "\u{A0}", " \u{2028}\t", "\u{205F}\r\n"] {
            let source = unit.repeat(1_000_000);
            let lexemes = std::thread::Builder::new()
                .stack_size(1 << 20)
                .spawn(move || lex_kql(&source).len())
                .expect("spawn")
                .join()
                .expect("the lexer overflowed or panicked");
            assert_eq!(lexemes, 1, "{unit:?}");
        }
        for c in (0..=0x3000).filter_map(char::from_u32) {
            // `\s` is Unicode's White_Space, which is what `is_whitespace` reads.
            let white = c.is_whitespace();
            let source = format!("a{c}b");
            let kinds: Vec<K> = lex_kql(&source)
                .iter()
                .map(|l| K::from_raw(l.kind))
                .collect();
            assert_eq!(kinds.get(1) == Some(&K::WHITESPACE), white, "{c:?}");
        }
    }

    #[test]
    fn unicode_white_space_is_trivia_and_other_characters_are_errors() {
        let got: Vec<K> = lex_kql("a\u{A0}\u{3000}b é")
            .iter()
            .map(|l| K::from_raw(l.kind))
            .collect();
        assert_eq!(
            got,
            [
                K::IDENT,
                K::WHITESPACE,
                K::IDENT,
                K::WHITESPACE,
                K::ERROR_TOKEN
            ]
        );
    }
}
