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
#[cfg(verus_keep_ghost)]
use opentide_parse::_VERUS_VERIFIED_quoted_body;
use opentide_parse::{ByteSet, Escape, Lexeme, QuoteRule, lexeme_copy, push_lexeme, quoted_body};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_quoted, lexeme_span, quoted_ref as kernel_quoted_ref, tiled};
#[cfg(verus_keep_ghost)]
use opentide_spec::Work;
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    chain_paid, lead_width, lemma_ascii_char, lemma_chain_bound, lemma_char_end,
    lemma_tiles_between_append, lemma_tiles_between_bounds, lemma_tiles_between_one, no_work, paid,
    tiles_between,
};
use rowan::TextSize;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    is_char_boundary_start_end_of_seq, is_continuation_byte,
};

/// What logos reads, before a word is looked up.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Memo)]
enum Token {
    /// What Kusto's lexer reads as white space (measured with the reference
    /// parser, 12.4.1, over every character of the Basic Multilingual Plane, #3054): not Unicode's
    /// `White_Space`. U+000B, U+0085, U+2028 and U+2029 are errors there, and
    /// U+180E, U+200B and U+FEFF (a byte-order mark) are white space. One
    /// character by the regex, the rest of the run by [`white_space_run`]: a
    /// repeated class with multi-byte members is a repeated group of byte
    /// sequences, which logos' generated code recurses on once per character.
    #[regex(
        r"[\t\n\x0C\r \u{A0}\u{1680}\u{180E}\u{2000}-\u{200B}\u{202F}\u{205F}\u{3000}\u{FEFF}]",
        white_space_run
    )]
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
    /// A name that starts with a digit (`5xxErrors`, `3p`, `1d2h`), as Kusto
    /// reads one wherever a name goes (#5200). A text that is a number or a
    /// timespan to its end (`1e5`, `0x1F`, `5m`) is that, so this one gives
    /// way at equal length; `5dayz`, `5M` and a bare `0x` are names.
    #[regex(r"[0-9]+[A-Za-z_][A-Za-z0-9_]*", priority = 1)]
    DigitWord,
    /// `!has`, `!in~`, ...: a `!` and a word.
    #[regex(r"![a-z_0-9]+~?")]
    BangWord,
    #[regex(r"hint\.[A-Za-z_][A-Za-z0-9_]*")]
    HintName,
    /// A decimal, or a hexadecimal integer (`0x1F`, `0X1f`: an `int` or a
    /// `long`, as Kusto reads it). Kusto also takes a real with no digit after
    /// its dot (`1.`, `1.e3`, #3464). A number that runs
    /// into a range's `..` (`1..3`) is read with it, and [`fix_up`] cuts the
    /// `..` off: logos cannot look past the dot.
    #[regex(r"[0-9]+(\.[0-9]*)?([eE][+-]?[0-9]+)?")]
    #[regex(r"[0-9]+\.\.")]
    #[regex(r"0[xX][0-9A-Fa-f]+")]
    Number,
    #[regex(
        r"[0-9]+(\.[0-9]+)?(days?|d|hours?|hrs?|h|minutes?|min|m|seconds?|sec|s|milliseconds?|millisec|millis?|ms|microseconds?|microsec|micros?|nanoseconds?|nanosec|nanos?|ticks?)"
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
/// proved (#2639, #2711); this is logos's side of it.
fn quoted(lex: &mut logos::Lexer<'_, Token>, quote: u8) -> bool {
    let at = lex.span().end;
    let (end, closed) = quoted_end(lex.source(), at, quote, &mut lex.extras);
    lex.bump(end - at);
    closed
}

/// The rest of `@"..."` or `@'...'`: a doubled quote is one quote. The scan
/// is [`verbatim_end`], proved (#2711).
fn verbatim(lex: &mut logos::Lexer<'_, Token>, quote: u8) -> bool {
    let at = lex.span().end;
    let (end, closed) = verbatim_end(lex.source(), at, quote, &mut lex.extras);
    lex.bump(end - at);
    closed
}

/// The rest of a multi-line string: up to the first three of the fence's
/// character in a row. The scan is [`fenced_end`], proved (#2711).
fn fenced(lex: &mut logos::Lexer<'_, Token>, fence: u8) -> bool {
    let at = lex.span().end;
    let (end, closed) = fenced_end(lex.source(), at, fence, &mut lex.extras);
    lex.bump(end - at);
    closed
}

/// Whether `text` is one timespan (`5m`, `1.5h`), whole.
pub(crate) fn is_timespan(text: &str) -> bool {
    let mut lexer = Token::lexer(text);
    matches!(lexer.next(), Some(Ok(Token::Timespan))) && lexer.span().end == text.len()
}

/// The type names that start a typed literal.
const TYPED_LITERAL_TYPES: [&str; 13] = [
    "bool", "date", "datetime", "decimal", "double", "guid", "int", "int32", "int64", "long",
    "real", "time", "timespan",
];

/// After a word: a typed literal when it is a type name and `(`, raw text
/// and `)` follow on the same line (the word and the literal become one
/// token), else a word. The scan is [`typed_scan`], proved (#2639, #2711);
/// this is logos's side of it: the word's end is where the scan starts, and a
/// literal is bumped over up to its `)`.
fn typed_literal(lex: &mut logos::Lexer<'_, Token>) -> bool {
    if !TYPED_LITERAL_TYPES.contains(&lex.slice()) || !lex.remainder().starts_with('(') {
        return false;
    }
    let at = lex.span().end;
    match typed_scan(lex.source(), at, &mut lex.extras) {
        Some(end) => {
            lex.bump(end - at);
            true
        }
        None => false,
    }
}

/// The rest of a run of white space after its first character. The scan is
/// [`white_space_end`], proved (#2711).
fn white_space_run(lex: &mut logos::Lexer<'_, Token>) {
    let at = lex.span().end;
    let end = white_space_end(lex.source(), at, &mut lex.extras);
    lex.bump(end - at);
}

impl Default for Memo {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
thread_local! {
    /// The bytes the callbacks' scans read on this thread (a work count, not a
    /// wall clock): what the ghost `Memo::work` counts.
    static SCAN_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The bytes the post-pass read on this thread: what `fix_spans`' ghost
    /// count counts.
    static FIX_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The bytes the typed literal's scan read on this thread (a part of
    /// `SCAN_READS`).
    static TYPED_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

// Every scan a logos callback makes past its match is proved with Verus
// (#2639, #2711, `.agents/skills/verus/SKILL.md`), over the source's bytes:
// `quoted_end` is the reference scan `quoted_ref`, `typed_scan` is `typed_ref`
// for every memo `memo_ok` holds of, and leaves one; `verbatim_end`,
// `fenced_end` and `white_space_end` end inside the source on a char
// boundary. Each adds what it reads to the ghost `Work` in the lexer's
// `extras` (`Memo::work`) and is paid for by its token (`opentide_spec::paid`
// with `work_k`): it reads at most `work_k` bytes for each byte of the token,
// and the typed literal's scan, which a failed literal does not pay for,
// only bytes past its memo's front, which never moves back and stays inside
// the source (one front: `work_f`). `lex_reads_linear` adds it up: a whole
// source of `n` bytes costs the scans at most `work_c() * n` reads. What
// logos's own matching reads (its DFA over a token and a lookahead of at most
// 16 bytes, the longest a near hyphen keyword such as `graph-mark-component`
// reads past the word it falls back to) is not counted here: it is charged to
// each token, trusted (docs/internal/proofs.md). logos's callbacks above are
// the edge: they hand the scans the source, the match's end (every match is
// at least one byte, so the token starts at or before `at - 1`, which the
// scans' `paid` counts from) and the lexer's `extras`, and bump by what the
// scans return.

/// Counts `n` bytes read by a callback's scan, in a test build: the same
/// count as the ghost `Work`'s `reads`, bumped where it is.
#[verus_verify(external_body)]
fn count_scan_reads(n: usize) {
    #[cfg(test)]
    SCAN_READS.with(|reads| reads.set(reads.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

/// Counts `n` bytes read by the typed literal's scan, in a test build: a
/// callback's scan (`count_scan_reads`), also counted on its own.
#[verus_verify(external_body)]
fn count_typed_reads(n: usize) {
    #[cfg(test)]
    TYPED_READS.with(|reads| reads.set(reads.get() + n));
    count_scan_reads(n);
}

/// Counts `n` bytes read by the post-pass (`fix_spans`), in a test build: the
/// same count as its ghost one, bumped where it is.
#[verus_verify(external_body)]
fn count_fix_reads(n: usize) {
    #[cfg(test)]
    FIX_READS.with(|reads| reads.set(reads.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

/// `kql_white_space_at`, read: at most the three bytes from `i`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus specifies no `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == kql_white_space_at(b@, i as int))]
fn is_white_space_at(b: &[u8], i: usize) -> bool {
    let len = b.len();
    if i >= len {
        return false;
    }
    let c = b[i];
    if c == 0x09 || c == 0x0A || c == 0x0C || c == 0x0D || c == 0x20 {
        return true;
    }
    if c == 0xC2 {
        return i + 1 < len && b[i + 1] == 0xA0;
    }
    if len - i <= 2 {
        return false;
    }
    let (second, third) = (b[i + 1], b[i + 2]);
    match c {
        0xE1 => (second == 0x9A && third == 0x80) || (second == 0xA0 && third == 0x8E),
        0xE2 => {
            (second == 0x80 && ((0x80 <= third && third <= 0x8B) || third == 0xAF))
                || (second == 0x81 && third == 0x9F)
        }
        0xE3 => second == 0x80 && third == 0x80,
        0xEF => second == 0xBB && third == 0xBF,
        _ => false,
    }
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
        Token::DigitWord => K::IDENT,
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

/// The lexemes of the bracketed name `lexemes` starts with: `[`, one string
/// and `]`, with any blanks and comments between them. None when they are no
/// such thing.
fn bracketed_name(lexemes: &[Lexeme]) -> Option<usize> {
    let after = |from: usize| {
        let blank = lexemes.get(from..)?.iter().take_while(|l| is_trivia(l));
        Some(from + blank.count())
    };
    let is = |at: usize, kind: K| lexemes.get(at).is_some_and(|l| K::from_raw(l.kind) == kind);
    let string = after(1)?;
    let close = after(string + 1)?;
    (is(0, K::L_BRACKET) && is(string, K::STRING) && is(close, K::R_BRACKET)).then_some(close + 1)
}

/// The span of `l`. Trusted: rowan's `TextRange` is outside the proof.
#[verus_verify(external_body)]
#[verus_spec(r => ensures (r.0 as int, r.1 as int) == lexeme_span(*l))]
fn span(l: &Lexeme) -> (usize, usize) {
    (usize::from(l.range.start()), usize::from(l.range.end()))
}

/// Whether `l` is blank or a comment. Trusted to return; the tiling holds
/// whatever it answers.
#[verus_verify(external_body)]
fn is_trivia(l: &Lexeme) -> bool {
    matches!(K::from_raw(l.kind), K::WHITESPACE | K::COMMENT)
}

/// Whether `l` is a number. Trusted to return; the tiling holds whatever it
/// answers.
#[verus_verify(external_body)]
fn is_number(l: &Lexeme) -> bool {
    K::from_raw(l.kind) == K::NUMBER
}

/// `l`'s kind. Trusted to return.
#[verus_verify(external_body)]
fn kind_of_lexeme(l: &Lexeme) -> rowan::SyntaxKind {
    l.kind
}

/// How many lexemes from `i` are one bracketed name (`['name']`,
/// `[ @'name' ]`): `[`, a string and `]`, with the blanks and comments
/// between them; `0` for none. It is a name unless it follows a value (an
/// index, `d['k']`) or is in a `dynamic(...)` (a list): there only where the
/// parser asked for the other reading (`index_at`), and then not elsewhere. A
/// plain string with a line break in it is none: Kusto closes it there. It
/// reads the string only when it is the next lexeme. Trusted to return; the
/// tiling holds whatever it answers.
#[verus_verify(external_body)]
#[inline]
fn opens_name(
    source: &str,
    lexemes: &[Lexeme],
    i: usize,
    previous: Option<rowan::SyntaxKind>,
    in_dynamic: usize,
    index_at: &[TextSize],
) -> usize {
    let lexemes = lexemes.get(i..).unwrap_or_default();
    // The bracket first: nearly every lexeme is none.
    let Some(open) = lexemes.first().filter(|l| l.kind == K::L_BRACKET.raw()) else {
        return 0;
    };
    let Some(taken) = bracketed_name(lexemes) else {
        return 0;
    };
    let broken = taken == 3
        && lexemes.get(1).is_some_and(|string| {
            let text = slice(source, string.range);
            text.starts_with(['"', '\'']) && text.contains(['\r', '\n'])
        });
    let after_value = previous.is_some_and(|p| ENDS_A_VALUE.contains(&K::from_raw(p)));
    let asked = index_at.binary_search(&open.range.start()).is_ok();
    if broken || (after_value || in_dynamic > 0) != asked {
        0
    } else {
        taken
    }
}

/// How many parentheses of a `dynamic(...)` are open after `l`, which comes
/// after `previous`: a pipe is in none. Trusted to return.
#[verus_verify(external_body)]
#[inline]
fn dynamic_after(l: &Lexeme, previous: Option<rowan::SyntaxKind>, open: usize) -> usize {
    if open == 0 {
        // Nearly every lexeme: one comparison.
        return usize::from(l.kind == K::L_PAREN.raw() && previous == Some(K::DYNAMIC_KW.raw()));
    }
    match K::from_raw(l.kind) {
        K::PIPE | K::SEMICOLON => 0,
        K::L_PAREN => open.saturating_add(1),
        K::R_PAREN => open - 1,
        _ => open,
    }
}

/// Whether a `facet` came since the last pipe, after `l`. Trusted to return.
#[verus_verify(external_body)]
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
#[verus_verify(external_body)]
fn splits(
    source: &str,
    l: &Lexeme,
    previous: Option<rowan::SyntaxKind>,
    in_facet: bool,
    index_at: &[TextSize],
) -> bool {
    let kind = K::from_raw(l.kind);
    let text = slice(source, l.range);
    if matches!(kind, K::GRANNY_ASC_KW | K::GRANNY_DESC_KW)
        || !(text.contains('-') && kind.is_word())
    {
        return false;
    }
    let previous = previous.map(K::from_raw);
    let facet_with = previous == Some(K::WITH_KW) && in_facet;
    let in_expression = index_at.binary_search(&l.range.start()).is_ok();
    in_expression || !(facet_with || previous.is_some_and(|p| BEFORE_AN_OPERATOR.contains(&p)))
}

/// The kind of the piece `source[from..to]` of a split word: the keyword it
/// spells, or a name. Trusted to return.
#[verus_verify(external_body)]
fn piece_kind(source: &str, from: usize, to: usize) -> rowan::SyntaxKind {
    word_kind(source.get(from..to).unwrap_or_default())
        .unwrap_or(K::IDENT)
        .raw()
}

/// A kind the pass gives: a quoted name, a `.` or a `-`, a name. Trusted to
/// return.
#[verus_verify(external_body)]
fn made_kind(made: Made) -> rowan::SyntaxKind {
    match made {
        Made::QuotedIdent => K::QUOTED_IDENT,
        Made::Dot => K::DOT,
        Made::Minus => K::MINUS,
        Made::Ident => K::IDENT,
        Made::Number => K::NUMBER,
        Made::DotDot => K::DOT_DOT,
    }
    .raw()
}

/// The kinds of [`made_kind`].
#[verus_verify]
pub enum Made {
    /// `['Display Name']`.
    QuotedIdent,
    /// A `.` cut off a word.
    Dot,
    /// A `-` cut off a word.
    Minus,
    /// A name.
    Ident,
    /// A number cut off a range's `..`.
    Number,
    /// The `..` cut off a number.
    DotDot,
}

/// Where `quoted` ends the token of `s` whose opening quote ends at `at`
/// (after at least one byte of the token), and whether the string closed: `quoted_ref` from `at`.
/// A closing quote is ASCII, so the end, which is after it or at the end of
/// `s`, is a char boundary (`Lexer::bump` refuses any other); one pass, a byte
/// or an escaped pair at a time, reading no byte past the end it returns.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(r =>
    requires
        quote < 0x80u8,
        quote != 0x5Cu8,
        0 < at <= s.spec_bytes().len(),
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        (r.0 as int, r.1) == quoted_ref(s.spec_bytes(), quote, at as int),
        at <= r.0 <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.0 as int),
        memo_ok(*final(memo), s.spec_bytes()),
        typed_kept(*old(memo), *final(memo)),
        paid(work_k(), old(memo).work(), final(memo).work(), at - 1, r.0 as int),
)]
fn quoted_end(s: &str, at: usize, quote: u8, memo: &mut Memo) -> (usize, bool) {
    let bytes = s.as_bytes();
    let len = bytes.len();
    // KQL's string for the toolkit's quote scanner (#2915): a backslash takes
    // any byte but a line feed, and no byte stops it; unclosed, it takes the
    // rest.
    let rule = QuoteRule {
        delim: quote,
        escape: Escape::Backslash,
        stops: ByteSet::none(),
        unescaped: ByteSet::none().with(b'\n'),
    };
    proof! {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
        assert(!rule.stops@.contains(quote));
        lemma_quoted(bytes@, rule, at as int);
        lemma_kql_kernel(bytes@, quote, rule, at as int);
    }
    proof_decl! { let ghost w0 = memo.work(); }
    proof_decl! { let tracked mut read = Ghost(0int); }
    // shortcut: the kernel counts its reads in ghost code only (`read`, bound
    // by `quoted_body`'s ensures), so the test count adds the bytes the call
    // spans, from its result: it catches a caller that scans a byte again,
    // not a kernel that reads past its answer, which the proof rules out.
    // Upgrade when the kernel gains a run-time read count.
    proof_with! { Tracked(&mut read) }
    let call_1 = quoted_body(bytes, at, rule);
    let r = match call_1 {
        Ok(end) => {
            proof! {
                lemma_ascii_char(bytes@, end as int - 1);
            }
            count_scan_reads(end - at);
            (end, true)
        }
        Err(_) => {
            count_scan_reads(len - at);
            (len, false)
        }
    };
    proof! {
        lemma_paid_by_token(w0, Work { reads: w0.reads + read@, front: w0.front }, at - 1, at as int, r.0 as int);
    }
    proof! { memo.work = Ghost(Work { reads: w0.reads + read@, front: w0.front }); }
    proof! {
        lemma_reads_more(*old(memo), *memo, s.spec_bytes());
    }
    r
}

/// Where `verbatim` ends the token of `s` whose `@"` or `@'` ends at `at`,
/// and whether the string closed: at the first
/// quote not doubled, after it, or the end. The end is after an ASCII quote
/// or the end, so a char boundary; one pass, reading at most one byte past
/// the end it returns, the one after the closing quote.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(r =>
    requires
        quote < 0x80u8,
        0 < at <= s.spec_bytes().len(),
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        (r.0 as int, r.1) == verbatim_ref(s.spec_bytes(), quote, at as int),
        at <= r.0 <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.0 as int),
        memo_ok(*final(memo), s.spec_bytes()),
        typed_kept(*old(memo), *final(memo)),
        paid(work_k(), old(memo).work(), final(memo).work(), at - 1, r.0 as int),
)]
fn verbatim_end(s: &str, at: usize, quote: u8, memo: &mut Memo) -> (usize, bool) {
    let bytes = s.as_bytes();
    let len = bytes.len();
    proof! {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    proof_decl! { let ghost w0 = memo.work(); }
    proof_decl! { let ghost mut read: int = 0; }
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            quote < 0x80u8,
            len == bytes@.len(),
            bytes@ == s.spec_bytes(),
            vstd::utf8::valid_utf8(bytes@),
            at <= i <= len,
            0 <= read <= i - at,
            verbatim_ref(bytes@, quote, i as int) == verbatim_ref(bytes@, quote, at as int),
            is_char_boundary(bytes@, len as int),
            *memo == *old(memo),
            memo_ok(*old(memo), s.spec_bytes()),
            w0 == old(memo).work(),
        decreases len - i,
    ))]
    while i < len {
        let byte = bytes[i];
        count_scan_reads(1);
        proof! {
            read = read + 1;
        }
        if byte == quote {
            if i + 1 < len {
                count_scan_reads(1);
                proof! {
                    read = read + 1;
                }
                if bytes[i + 1] == quote {
                    i += 2;
                    continue;
                }
            }
            proof! {
                lemma_ascii_char(bytes@, i as int);
                lemma_paid_by_token(w0, Work { reads: w0.reads + read, front: w0.front }, at - 1, at as int, i + 1);
            }
            proof! { memo.work = Ghost(Work { reads: w0.reads + read, front: w0.front }); }
            proof! {
                lemma_reads_more(*old(memo), *memo, s.spec_bytes());
            }
            return (i + 1, true);
        }
        i += 1;
    }
    proof! {
        lemma_paid_by_token(w0, Work { reads: w0.reads + read, front: w0.front }, at - 1, at as int, len as int);
    }
    proof! { memo.work = Ghost(Work { reads: w0.reads + read, front: w0.front }); }
    proof! {
        lemma_reads_more(*old(memo), *memo, s.spec_bytes());
    }
    (len, false)
}

/// Where `fenced` ends the token of `s` whose opening fence ends at `at`,
/// and whether the string closed: after the first
/// three `fence` in a row, or the end. The end is after an ASCII fence
/// character or the end, so a char boundary; one pass, reading no byte past
/// the end it returns.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(r =>
    requires
        fence < 0x80u8,
        0 < at <= s.spec_bytes().len(),
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        (r.0 as int, r.1) == fenced_ref(s.spec_bytes(), fence, at as int, 0),
        at <= r.0 <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.0 as int),
        memo_ok(*final(memo), s.spec_bytes()),
        typed_kept(*old(memo), *final(memo)),
        paid(work_k(), old(memo).work(), final(memo).work(), at - 1, r.0 as int),
)]
fn fenced_end(s: &str, at: usize, fence: u8, memo: &mut Memo) -> (usize, bool) {
    let bytes = s.as_bytes();
    let len = bytes.len();
    proof! {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    proof_decl! { let ghost w0 = memo.work(); }
    proof_decl! { let ghost mut read: int = 0; }
    let mut run: usize = 0;
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fence < 0x80u8,
            len == bytes@.len(),
            bytes@ == s.spec_bytes(),
            vstd::utf8::valid_utf8(bytes@),
            at <= i <= len,
            run <= 2,
            0 <= read <= i - at,
            fenced_ref(bytes@, fence, i as int, run as int) == fenced_ref(bytes@, fence, at as int, 0),
            is_char_boundary(bytes@, len as int),
            *memo == *old(memo),
            memo_ok(*old(memo), s.spec_bytes()),
            w0 == old(memo).work(),
        decreases len - i,
    ))]
    while i < len {
        let byte = bytes[i];
        count_scan_reads(1);
        proof! {
            read = read + 1;
        }
        run = if byte == fence { run + 1 } else { 0 };
        if run == 3 {
            proof! {
                lemma_ascii_char(bytes@, i as int);
                lemma_paid_by_token(w0, Work { reads: w0.reads + read, front: w0.front }, at - 1, at as int, i + 1);
            }
            proof! { memo.work = Ghost(Work { reads: w0.reads + read, front: w0.front }); }
            proof! {
                lemma_reads_more(*old(memo), *memo, s.spec_bytes());
            }
            return (i + 1, true);
        }
        i += 1;
    }
    proof! {
        lemma_paid_by_token(w0, Work { reads: w0.reads + read, front: w0.front }, at - 1, at as int, len as int);
    }
    proof! { memo.work = Ghost(Work { reads: w0.reads + read, front: w0.front }); }
    proof! {
        lemma_reads_more(*old(memo), *memo, s.spec_bytes());
    }
    (len, false)
}

/// Where `white_space_run` ends the run of white space of `s` whose first
/// character ends at `at`: at the first character
/// from `at` that is not white space (Kusto's, read from its UTF-8
/// bytes, `kql_white_space_at`, which a test holds to a list of characters for
/// every `char`), or the end. Each white-space
/// character starts with a lead byte, so the end is `at` or a char boundary;
/// each probe reads at most three bytes, for a character of one or more.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the memo")
)]
#[verus_spec(r =>
    requires
        0 < at <= s.spec_bytes().len(),
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        r == white_space_ref(s.spec_bytes(), at as int),
        at <= r <= s.spec_bytes().len(),
        r == at || is_char_boundary(s.spec_bytes(), r as int),
        r < s.spec_bytes().len() ==> !kql_white_space_at(s.spec_bytes(), r as int),
        memo_ok(*final(memo), s.spec_bytes()),
        typed_kept(*old(memo), *final(memo)),
        paid(work_k(), old(memo).work(), final(memo).work(), at - 1, r as int),
)]
fn white_space_end(s: &str, at: usize, memo: &mut Memo) -> usize {
    let b = s.as_bytes();
    proof! {
        encode_utf8_valid_utf8(s@);
    }
    proof_decl! { let ghost w0 = memo.work(); }
    proof_decl! { let ghost mut read: int = 0; }
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == s.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            at <= i <= b@.len(),
            i == at || is_char_boundary(b@, i as int),
            0 <= read <= 3 * (i - at),
            white_space_ref(b@, i as int) == white_space_ref(b@, at as int),
            *memo == *old(memo),
            memo_ok(*old(memo), s.spec_bytes()),
            w0 == old(memo).work(),
        decreases b@.len() - i,
    ))]
    loop {
        let white = is_white_space_at(b, i);
        count_scan_reads(3);
        proof! {
            read = read + 3;
        }
        if !white {
            proof! {
                lemma_paid_by_token(w0, Work { reads: w0.reads + read, front: w0.front }, at - 1, at as int, i as int);
            }
            proof! { memo.work = Ghost(Work { reads: w0.reads + read, front: w0.front }); }
            proof! {
                lemma_reads_more(*old(memo), *memo, s.spec_bytes());
            }
            return i;
        }
        let c = b[i];
        proof! {
            // A white-space character starts with a lead byte, never a
            // continuation byte: a char boundary, and its character ends
            // `lead_width` later.
            assert(!is_continuation_byte(c));
            is_char_boundary_iff_not_is_continuation_byte(b@, i as int);
            lemma_char_end(b@, i as int);
        }
        let width: usize = if c < 0x80 {
            1
        } else if c < 0xE0 {
            2
        } else {
            3
        };
        proof! {
            assert(width == lead_width(c));
        }
        i += width;
    }
}

/// What the scans remember, logos's `extras`: where the scan for a typed
/// literal's `)` last found the end of a line first (a later `datetime(`
/// before it cannot close either, so each line is scanned once, however many
/// unclosed literals it holds), and, as ghosts, the work of every scan and
/// where the last word ended. The memo is the interval `lo..miss`, whose every
/// start the scan fails from (`misses`); the work's `reads` count the bytes
/// every scan read, and its `front` where the typed literal's scans have
/// read to.
#[verus_verify]
struct Memo {
    lo: usize,
    miss: usize,
    #[cfg(verus_keep_ghost_body)]
    work: Ghost<Work>,
    #[cfg(verus_keep_ghost_body)]
    last: Ghost<int>,
}

#[verus_verify]
impl Memo {
    /// The memo that says nothing: true of every source, and no work done.
    #[verus_spec(r => ensures forall|b: Seq<u8>| #[trigger] memo_ok(r, b), r.work() == no_work())]
    fn new() -> Self {
        proof_with! { work: Ghost(no_work()), last: Ghost(0) }
        let r = Memo { lo: 0, miss: 0 };
        proof! {
            assert forall|b: Seq<u8>| #[trigger] memo_ok(r, b) by {
                reveal(misses);
            }
        }
        r
    }
}

/// The scan for a typed literal's `)` from the `(` at `at` of `s`: the index
/// after the `)`. It is `typed_ref` whatever the memo says of the source, and
/// the memo stays true: a scan that fails records the line it stopped at, so
/// a later start before it is not scanned again. It is paid for without its
/// token: every scan that reads starts at or after the front, which it moves
/// to where it stopped, so each byte is read once (`paid` with nothing for the
/// token). logos calls it at increasing word ends (`last`), which the callback
/// above cannot state: it is trusted (docs/internal/proofs.md). The end is
/// after a `)`, which is ASCII, so a char boundary.
#[verus_spec(r =>
    requires
        memo_ok(*old(memo), s.spec_bytes()),
        at < s.spec_bytes().len(),
        s.spec_bytes()[at as int] == 0x28u8,
        old(memo).last@ <= at,
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt(r) == typed_ref(s.spec_bytes(), at as int),
        r matches Some(e) ==> at < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).last@ == match r {
            Some(e) => e as int,
            None => at as int,
        },
        paid(0, old(memo).work(), final(memo).work(), at as int, final(memo).last@),
)]
fn typed_scan(s: &str, at: usize, memo: &mut Memo) -> Option<usize> {
    let b = s.as_bytes();
    let len = b.len();
    if memo.lo <= at && at < memo.miss {
        proof! {
            reveal(misses);
        }
        proof! { memo.last = Ghost(at as int); }
        return None;
    }
    // Not skipped: `at` is past what the last scan read. Either that was no
    // further than the last word's end, or it stopped at `miss`, which is not
    // the `(` at `at`.
    proof! {
        reveal(misses);
        assert(memo.work@.front <= at as int) by {
            if !(memo.work@.front <= memo.last@) {
                assert(memo.lo < memo.miss);
                assert(at >= memo.miss);
                assert(at != memo.miss);
            }
        }
    }
    proof_decl! { let ghost w0 = memo.work(); }
    let mut j = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            at <= j <= len,
            stop_at(b@, j as int) == stop_at(b@, at as int),
        decreases len - j,
    ))]
    while j < len && b[j] != b')' && b[j] != b'\r' && b[j] != b'\n' {
        j += 1;
    }
    proof! {
        lemma_stop_at(b@, at as int);
        assert(stop_at(b@, at as int) == j);
    }
    // What the scan read: the text up to the stop, the stop included; the
    // front moves to where it stopped.
    proof_decl! {
        let ghost read: int = if j < len {
            j + 1 - at
        } else {
            len - at
        };
    }
    count_typed_reads(if j < len { j + 1 - at } else { len - at });
    if j < len && b[j] == b')' {
        proof! {
            encode_utf8_valid_utf8(s@);
            lemma_ascii_char(b@, j as int);
        }
        proof! { memo.work = Ghost(Work { reads: w0.reads + read, front: (j + 1) as int }); }
        proof! { memo.last = Ghost((j + 1) as int); }
        return Some(j + 1);
    }
    // No `)` first: every start up to the stop fails the same way.
    proof! {
        reveal(misses);
        lemma_stop_at(b@, at as int);
        assert forall|k: int| at <= k < j implies #[trigger] typed_ref(b@, k) is None by {
            lemma_stop_from(b@, at as int, k);
        }
    }
    memo.lo = at;
    memo.miss = j;
    proof! { memo.work = Ghost(Work { reads: w0.reads + read, front: at + read }); }
    proof! { memo.last = Ghost(at as int); }
    None
}

/// Pushes `l` onto `out`, whose spans tile `b[0..pos]`, when `l` spans
/// `pos..end`.
#[verus_spec(
    with
        Ghost(b): Ghost<Seq<u8>>,
        Ghost(pos): Ghost<int>
    requires
        tiles_between(spans_of(old(out)@), b, 0, pos),
        lexeme_span(l).0 == pos,
        lexeme_span(l).0 < lexeme_span(l).1,
        is_char_boundary(b, lexeme_span(l).1),
    ensures
        tiles_between(spans_of(final(out)@), b, 0, lexeme_span(l).1),
)]
fn push_tiled(out: &mut Vec<Lexeme>, l: Lexeme) {
    proof_decl! { let ghost before = spans_of(out@); }
    out.push(l);
    proof! {
        assert(spans_of(out@) =~= before + seq![lexeme_span(l)]);
        lemma_tiles_between_one(b, lexeme_span(l).0, lexeme_span(l).1);
        lemma_tiles_between_append(before, seq![lexeme_span(l)], b, 0, pos, lexeme_span(l).1);
    };
}

/// Pushes a new lexeme of `kind` over `pos..end` onto `out`, whose spans
/// tile `b[0..pos]`.
#[verus_spec(
    with
        Ghost(b): Ghost<Seq<u8>>
    requires
        tiles_between(spans_of(old(out)@), b, 0, pos as int),
        pos < end,
        is_char_boundary(b, end as int),
    ensures
        tiles_between(spans_of(final(out)@), b, 0, end as int),
)]
fn push_new(out: &mut Vec<Lexeme>, kind: rowan::SyntaxKind, pos: usize, end: usize) {
    proof_decl! { let ghost before = spans_of(out@); }
    push_lexeme(out, kind, pos, end);
    proof! {
        assert(out@ =~= old(out)@.push(out@.last()));
        assert(spans_of(out@) =~= before + seq![(pos as int, end as int)]);
        lemma_tiles_between_one(b, pos as int, end as int);
        lemma_tiles_between_append(before, seq![(pos as int, end as int)], b, 0, pos as int, end as int);
    };
}

/// Cuts the word at `start..end` at its hyphens: the non-empty pieces
/// between them, each a keyword or a name, and each `-`. Gives the kind of
/// the last lexeme.
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        b@ == source.spec_bytes(),
        vstd::utf8::valid_utf8(b@),
        start < end <= b@.len(),
        is_char_boundary(b@, end as int),
        tiles_between(spans_of(old(out)@), b@, 0, start as int),
    ensures
        tiles_between(spans_of(final(out)@), b@, 0, end as int),
        0 <= r_ghost@ <= split_k() * (end - start),
)]
fn split_word(
    source: &str,
    b: &[u8],
    start: usize,
    end: usize,
    out: &mut Vec<Lexeme>,
) -> rowan::SyntaxKind {
    let mut last = made_kind(Made::Ident);
    let mut from = start;
    // The bytes read: each byte of the word once looking for a `-`, the `-`
    // once more, and each piece once more for its kind (`piece_kind`).
    proof_decl! { let ghost mut read: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == source.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            start <= from <= end <= b@.len(),
            is_char_boundary(b@, end as int),
        invariant_except_break
            tiles_between(spans_of(out@), b@, 0, from as int),
            0 <= read <= 2 * (from - start),
        ensures
            tiles_between(spans_of(out@), b@, 0, end as int),
            0 <= read <= split_k() * (end - start),
        decreases end - from,
    ))]
    loop {
        let mut cut = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= cut <= end <= b@.len(),
            decreases end - cut,
        ))]
        while cut < end && b[cut] != b'-' {
            cut += 1;
        }
        count_fix_reads(cut - from);
        if cut < end {
            count_fix_reads(1);
        }
        proof! {
            read = read + (cut - from) + if cut < end { 1int } else { 0 };
        }
        if cut < end {
            proof! {
                lemma_ascii_char(b@, cut as int);
            };
        }
        if cut > from {
            let kind = piece_kind(source, from, cut);
            count_fix_reads(cut - from);
            proof! {
                read = read + (cut - from);
            }
            proof_with! { Ghost(b@) }
            push_new(out, kind, from, cut);
            last = kind;
        }
        if cut >= end {
            proof! {
                assert(2 * (end - start) <= split_k() * (end - start)) by (nonlinear_arith)
                    requires
                        split_k() == 2,
                ;
            }
            break;
        }
        let kind = made_kind(if b[cut] == b'.' {
            Made::Dot
        } else {
            Made::Minus
        });
        count_fix_reads(1);
        proof! {
            read = read + 1;
        }
        proof_with! { Ghost(b@) }
        push_new(out, kind, cut, cut + 1);
        last = kind;
        from = cut + 1;
    }
    proof_with! { |= Ghost(read) }
    last
}

/// [`fix_up`] over the lexemes' spans: when `lexemes` tile `source`, so do
/// the lexemes it returns. It reads at most `fix_k` bytes of the source for
/// each byte of it (the ghost count it returns): each lexeme is read by the
/// question asked of the lexeme before it (`opens_name` reads the string
/// after a `[`), by `splits`, and by `split_word`.
#[expect(
    clippy::too_many_lines,
    reason = "most of its lines are the proof's ghost steps"
)]
// Its own prover and 4x the default budget: the read count's nonlinear
// invariant (`4 * pos` plus the lexeme ahead) is re-proved on each of the
// three paths (trivia, quoted name, word) over the tiling's sequence facts,
// which ran out of the default 10 in the shared prover.
#[verus_verify(spinoff_prover, rlimit(40))]
#[verus_spec(r =>
    with
        -> r_ghost: Ghost<int>
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
        0 <= r_ghost@ <= fix_k() * source.spec_bytes().len(),
)]
fn fix_spans(source: &str, lexemes: &[Lexeme], index_at: &[TextSize]) -> Vec<Lexeme> {
    let b = source.as_bytes();
    proof_decl! { let ghost bs = source.spec_bytes(); }
    proof! {
        encode_utf8_valid_utf8(source@);
        assert(spans_of(lexemes@) =~= lexemes@.map_values(|l: Lexeme| lexeme_span(l)));
    }
    let n = lexemes.len();
    let mut out: Vec<Lexeme> = Vec::with_capacity(n);
    let mut previous: Option<rowan::SyntaxKind> = None;
    // Since the last pipe, a `facet` came: its `with` may start an operator.
    let mut in_facet = false;
    // The open parentheses of a `dynamic(...)`: a bracket in one is a list.
    let mut in_dynamic: usize = 0;
    let mut i: usize = 0;
    proof_decl! { let ghost mut pos: int = 0; }
    // The bytes read: at most `fix_k` a byte up to `pos`, and the lexeme at
    // `pos`, which the question asked of the one before may have read.
    proof_decl! { let ghost mut read: int = 0; }
    proof! {
        assert(spans_of(out@) =~= Seq::<(int, int)>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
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
            0 <= read,
            i < n ==> read <= 4 * pos + (lexeme_span(lexemes@[i as int]).1 - pos),
            i == n ==> read <= 4 * pos,
        decreases n - i,
    ))]
    while i < n {
        let l = lexeme_copy(&lexemes[i]);
        let (start, end) = span(&l);
        proof_decl! { let ghost sp = spans_of(lexemes@); }
        proof! {
            assert(sp[i as int] == lexeme_span(lexemes@[i as int]));
            lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, i as int);
        }
        // The reads owed before this lexeme: at most 4 a byte before it, and
        // it.
        proof_decl! { let ghost read0 = read; }
        proof_decl! { let ghost owed0 = 4 * pos + (sp[i as int].1 - pos); }
        proof! { assert(read0 <= owed0); }
        let mut taken: usize = 1;
        if is_trivia(&l) {
            proof_with! { Ghost(bs), Ghost(pos) }
            push_tiled(&mut out, l);
        } else {
            let name = if n - i > 2 {
                proof! {
                    // `opens_name` reads the lexeme after this one.
                    assert(sp[i as int + 1] == lexeme_span(lexemes@[i as int + 1]));
                    lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, i as int + 1);
                    read = read + (sp[i as int + 1].1 - sp[i as int + 1].0);
                }
                let (ahead_start, ahead_end) = span(&lexemes[i + 1]);
                count_fix_reads(ahead_end - ahead_start);
                opens_name(source, lexemes, i, previous, in_dynamic, index_at)
            } else {
                0
            };
            if 3 <= name && name <= n - i {
                // `['Display Name']`: a bracket, a string and a bracket, with
                // the blanks between them, a name.
                let close_end = span(&lexemes[i + name - 1]).1;
                proof! {
                    let close = i + name - 1;
                    assert(sp[close] == lexeme_span(lexemes@[close]));
                    lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, close);
                    assert(sp[i as int + 1] == lexeme_span(lexemes@[i as int + 1]));
                    assert(sp[i as int].1 == sp[i as int + 1].0);
                    assert(sp[i as int + 1].0 < sp[i as int + 1].1);
                    lemma_spans_ascend(sp, bs, 0, bs.len() as int, i as int + 1, close);
                }
                proof_with! { Ghost(bs) }
                push_new(&mut out, made_kind(Made::QuotedIdent), start, close_end);
                previous = Some(made_kind(Made::QuotedIdent));
                taken = name;
            } else {
                in_facet = facet_after(&l, in_facet);
                in_dynamic = dynamic_after(&l, previous, in_dynamic);
                let split = splits(source, &l, previous, in_facet, index_at);
                count_fix_reads(end - start);
                proof! {
                    // `splits` reads this lexeme.
                    read = read + (end - start);
                }
                if split {
                    proof_with! { => Ghost(more) }
                    let last = split_word(source, b, start, end, &mut out);
                    proof! {
                        assert(more <= 2 * (end - start)) by (nonlinear_arith)
                            requires
                                more <= split_k() * (end - start),
                                split_k() == 2,
                        ;
                        read = read + more;
                    }
                    previous = Some(last);
                } else if is_number(&l)
                    && end - start >= 3
                    && b[end - 1] == b'.'
                    && b[end - 2] == b'.'
                {
                    // `1..3`: the number the lexer read with the range's `..`
                    // (#3464), cut in two. Its last two bytes read again.
                    count_fix_reads(2);
                    proof! {
                        read = read + 2;
                        lemma_ascii_char(bs, end - 2);
                    }
                    proof_with! { Ghost(bs) }
                    push_new(&mut out, made_kind(Made::Number), start, end - 2);
                    proof_with! { Ghost(bs) }
                    push_new(&mut out, made_kind(Made::DotDot), end - 2, end);
                    previous = Some(made_kind(Made::DotDot));
                } else {
                    proof_with! { Ghost(bs), Ghost(pos) }
                    push_tiled(&mut out, l);
                    previous = Some(kind_of_lexeme(&l));
                }
            }
        }
        proof! {
            let last = (i + taken - 1) as int;
            assert(sp[last] == lexeme_span(lexemes@[last]));
            pos = sp[last].1;
            let next = (i + taken) as int;
            if next < n {
                assert(sp[next] == lexeme_span(lexemes@[next]));
                assert(sp[next - 1].1 == sp[next].0);
                lemma_tiles_between_bounds(sp, bs, 0, bs.len() as int, next);
            } else {
                assert(sp.last() == sp[n - 1]);
            }
            if taken >= 3 {
                assert(sp[i as int].1 == sp[i as int + 1].0);
            }
            // What this lexeme read is paid for by its bytes, at 4 a byte,
            // and the next lexeme's, which the question asked here read.
            let ahead = if next < n {
                sp[next].1 - sp[next].0
            } else {
                0
            };
            assert(read <= 4 * pos + ahead);
        }
        i += taken;
    }
    proof! {
        assert(spans_of(out@) =~= out@.map_values(|l: Lexeme| lexeme_span(l)));
        assert(4 * pos <= fix_k() * pos) by (nonlinear_arith)
            requires
                fix_k() == 4,
                0 <= pos,
        ;
    }
    proof_with! { |= Ghost(read) }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The bytes each scan reads for each byte of its token, at most: a white-space
/// probe reads up to 3 bytes for a character of at least 1.
pub open spec fn work_k() -> int {
    3
}

/// The lexer's memos whose front pays for what their scans read again: the
/// typed literal's (`Memo`'s `lo..miss`).
pub open spec fn work_f() -> int {
    1
}

/// The bytes the scans read over a whole source, for each byte of it, at most:
/// `work_k() + work_f()` (`opentide_spec::lemma_chain_bound`).
pub open spec fn work_c() -> int {
    4
}

/// The work bound over a whole source: logos runs the callbacks one token at a
/// time, each from where the last token ended (trusted, docs/internal/proofs.md),
/// each scan is paid for (the `ensures` of the scans below), and the tokens
/// tile the source of `n` bytes; then the scans read at most `work_c() * n`
/// bytes in all, however hostile the text.
///
/// The driver model this takes as its premise (`chain_paid` over the tokens'
/// ends), trusted:
///
/// - No callback fails: each returns its token (an unclosed string is the
///   token `String(false)`, a typed literal that does not close is
///   `Word(false)`), never logos's error, so every scan is paid by the token
///   it bumps over, or, for the typed literal's, by the memo's front. logos's
///   error comes only from its DFA, before any callback, when no regex
///   matches: `lex_tokens` cuts it to one character (`end = start + 1` for an
///   ASCII byte, at most 4 bytes) and resumes after it with the same
///   `extras`, so the bytes the DFA read past that character are read again,
///   at most the longest prefix with no accepting state: 3 bytes (two
///   backticks or tildes and the byte that is not the third).
/// - Every regex's lookahead is bounded: the DFA reads its token and at most
///   16 bytes past it, the longest being a near hyphen keyword
///   (`graph-mark-component` and the byte that is not `s`, 16 bytes past the
///   word `graph` it falls back to); a timespan at most 10 past the match it
///   falls back to (`5m`, from `5millisecon` and a byte that is not `d`), a
///   number 3 (`1.5e+`). Those reads are charged to each token, not counted
///   in `Work`.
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

/// A scan from the end `at` of a match of at least one byte (from `at - 1`
/// or earlier) that reads at most `work_k` bytes for each byte of the token
/// past `at`, and `work_k` more, leaving the front where it was, is paid for:
/// the token's bytes before `at` pay for the more.
proof fn lemma_paid_by_token(before: Work, after: Work, from: int, at: int, end: int)
    requires
        from < at <= end,
        after.front == before.front,
        before.reads <= after.reads <= before.reads + 3 * (end - at) + 3,
    ensures
        paid(work_k(), before, after, from, end),
{
    assert(3 * (end - at) + 3 <= work_k() * (end - from)) by (nonlinear_arith)
        requires
            work_k() == 3,
            from < at <= end,
    ;
}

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

/// Where the scan of `@"..."` or `@'...'` from `i`, after its opening quote,
/// ends, and whether the quote closed it: a quote written twice stands for
/// itself, the first that is not ends it, and a string that never closes
/// takes the rest.
pub open spec fn verbatim_ref(b: Seq<u8>, quote: u8, i: int) -> (int, bool)
    decreases b.len() - i,
{
    if i >= b.len() {
        (b.len() as int, false)
    } else if i >= 0 && b[i] == quote {
        if i + 1 < b.len() && b[i + 1] == quote {
            verbatim_ref(b, quote, i + 2)
        } else {
            (i + 1, true)
        }
    } else {
        verbatim_ref(b, quote, i + 1)
    }
}

/// Where the scan of a fenced string from `i` ends, `run` fence characters
/// standing right before `i`, and whether a fence closed it: after the first
/// three in a row, or the end.
pub open spec fn fenced_ref(b: Seq<u8>, fence: u8, i: int, run: int) -> (int, bool)
    decreases b.len() - i,
{
    if i >= b.len() {
        (b.len() as int, false)
    } else if i >= 0 && b[i] == fence {
        if run == 2 {
            (i + 1, true)
        } else {
            fenced_ref(b, fence, i + 1, run + 1)
        }
    } else {
        fenced_ref(b, fence, i + 1, 0)
    }
}

/// Where the run of white space from `i` ends: at the first character that is
/// none (`kql_white_space_at`), every one before it skipped whole.
pub open spec fn white_space_ref(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if kql_white_space_at(b, i) {
        white_space_ref(b, i + lead_width(b[i]))
    } else {
        i
    }
}

/// The kernel's scan under KQL's rule for `quote` is `quoted_ref`: it closes
/// after the same quote, and a string it leaves unclosed takes the rest.
proof fn lemma_kql_kernel(b: Seq<u8>, quote: u8, rule: QuoteRule, i: int)
    requires
        0 <= i,
        quote != 0x5Cu8,
        rule.delim == quote,
        rule.escape is Backslash,
        rule.stops@ == ISet::<u8>::empty(),
        rule.unescaped@ == ISet::<u8>::empty().insert(0x0Au8),
    ensures
        kernel_quoted_ref(b, rule, i) matches Ok(e) ==> quoted_ref(b, quote, i) == (e, true),
        kernel_quoted_ref(b, rule, i) is Err ==> quoted_ref(b, quote, i) == (b.len() as int, false),
    decreases b.len() - i,
{
    if i < b.len() {
        assert(!rule.stops@.contains(b[i]));
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
                assert(!rule.unescaped@.contains(b[i + 1]));
                lemma_kql_kernel(b, quote, rule, i + 2);
            } else if i + 1 < b.len() {
                assert(rule.unescaped@.contains(b[i + 1]));
            }
        } else if b[i] != quote {
            lemma_kql_kernel(b, quote, rule, i + 1);
        }
    }
}

/// Whether a white-space character starts at `i` of `b`, as Kusto's lexer
/// reads it (#3054), as UTF-8 bytes: U+0009, U+000A, U+000C, U+000D, U+0020,
/// U+00A0, U+1680, U+180E, U+2000 to U+200B, U+202F, U+205F, U+3000 and
/// U+FEFF. Unicode's `White_Space` (`opentide_spec::white_space_at`) has
/// U+000B, U+0085, U+2028 and U+2029 too, which Kusto's lexer rejects, and
/// lacks U+180E, U+200B and U+FEFF, which it accepts. A test holds the byte
/// reader to a list of characters over every `char`.
pub open spec fn kql_white_space_at(b: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < b.len()
    &&& {
        let c = b[i];
        ||| c == 0x09u8 || c == 0x0Au8 || c == 0x0Cu8 || c == 0x0Du8 || c == 0x20u8
        ||| c == 0xC2u8 && i + 1 < b.len() && b[i + 1] == 0xA0u8
        ||| c == 0xE1u8 && i + 2 < b.len() && ((b[i + 1] == 0x9Au8 && b[i + 2] == 0x80u8) || (b[i
            + 1] == 0xA0u8 && b[i + 2] == 0x8Eu8))
        ||| c == 0xE2u8 && i + 2 < b.len() && b[i + 1] == 0x80u8 && (0x80u8 <= b[i + 2] <= 0x8Bu8
            || b[i + 2] == 0xAFu8)
        ||| c == 0xE2u8 && i + 2 < b.len() && b[i + 1] == 0x81u8 && b[i + 2] == 0x9Fu8
        ||| c == 0xE3u8 && i + 2 < b.len() && b[i + 1] == 0x80u8 && b[i + 2] == 0x80u8
        ||| c == 0xEFu8 && i + 2 < b.len() && b[i + 1] == 0xBBu8 && b[i + 2] == 0xBFu8
    }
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

impl Memo {
    /// The work of the scans so far.
    spec fn work(self) -> Work {
        self.work@
    }
}

/// A scan other than the typed literal's leaves its memo and front as they
/// were.
spec fn typed_kept(before: Memo, after: Memo) -> bool {
    &&& after.lo == before.lo
    &&& after.miss == before.miss
    &&& after.last@ == before.last@
    &&& after.work@.front == before.work@.front
}

/// A scan that only adds to the reads keeps the memo true.
proof fn lemma_reads_more(before: Memo, after: Memo, b: Seq<u8>)
    requires
        memo_ok(before, b),
        typed_kept(before, after),
        before.work@.reads <= after.work@.reads,
    ensures
        memo_ok(after, b),
{
    reveal(misses);
}

/// No typed-literal scan from a start in `lo..hi` finds a `)`.
#[verifier::opaque]
spec fn misses(b: Seq<u8>, lo: int, hi: int) -> bool {
    forall|k: int| lo <= k < hi ==> #[trigger] typed_ref(b, k) is None
}

/// What the memo says of the source is true, and its counts are in step:
/// every scan from a start in `lo..miss` fails; the memo lies inside the
/// source; the bytes read are not negative; the typed literal's front is
/// inside the source, and either no further than the last word's end or no
/// further than one past `miss`, where the failed scan stopped.
spec fn memo_ok(m: Memo, b: Seq<u8>) -> bool {
    &&& m.lo <= m.miss <= b.len()
    &&& misses(b, m.lo as int, m.miss as int)
    &&& m.lo <= m.last@ <= b.len()
    &&& 0 <= m.work@.reads
    &&& 0 <= m.work@.front <= b.len()
    &&& m.work@.front <= m.last@ || m.work@.front <= m.miss
        + 1
    // `miss` is where a failed scan stopped, at a line break or the end; with
    // no failed scan, the reading is no further than the last word.
    &&& m.lo < m.miss ==> m.miss == b.len() || stops(b[m.miss as int])
    &&& m.lo == m.miss ==> m.work@.front <= m.last@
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

// `fix_up` is proved with Verus (#2639, `.agents/skills/verus/SKILL.md`) over
// the lexemes' spans: when the lexemes it is given tile the source (as
// `opentide_parse::lex`'s do, `lex_tokens`), so do the ones it gives back.
// A quoted name is the lexemes from `[` to `]` as one, from the first's start
// to the last's end; a split word is cut at each ASCII
// `-` it holds, into the non-empty pieces between and the `-` each, so every
// cut is a char boundary. Which kinds the lexemes have and what the parser
// asked for (`index_at`) only choose between cuts that each tile: the proof
// holds whatever they answer.
// The pass reads the source linearly too (#2711): `fix_spans` returns, as a
// ghost, the bytes it read, at most `fix_k` a byte of the source. The
// questions outside the proof below read what their comments say: `opens_name`
// the string after a `[`, `splits` the word, `piece_kind` the piece; the
// others a lexeme's kind or a flag, no byte of the source.
/// A lexeme of a tiling ends no later than a later one does.
proof fn lemma_spans_ascend(spans: Seq<(int, int)>, b: Seq<u8>, from: int, to: int, i: int, j: int)
    requires
        tiles_between(spans, b, from, to),
        0 <= i <= j < spans.len(),
    ensures
        spans[i].1 <= spans[j].1,
    decreases j - i,
{
    if i < j {
        lemma_spans_ascend(spans, b, from, to, i, j - 1);
        assert(spans[j - 1].1 == spans[j].0);
        assert(spans[j].0 < spans[j].1);
    }
}

/// The bytes `split_word` reads for each byte of the word, at most: each
/// once looking for a `-` (the `-` once more), and each piece once more for
/// its kind.
pub open spec fn split_k() -> int {
    2
}

/// The bytes `fix_spans` reads for each byte of the source, at most: a lexeme
/// once by the question asked of the one before it, once by `splits`, and
/// `split_k` times by `split_word`.
pub open spec fn fix_k() -> int {
    4
}

/// The spans of `ls`, in order.
pub open spec fn spans_of(ls: Seq<Lexeme>) -> Seq<(int, int)> {
    ls.map_values(|l: Lexeme| lexeme_span(l))
}

} // verus!

/// The driver's call and the post-pass, proved in a module of their own:
/// `fix_spans`' proof is sensitive to what else its module declares.
mod driver;

#[cfg(test)]
use driver::fix_up;
pub(crate) use driver::{input, lex_kql};
#[cfg(test)]
use opentide_parse::lex;

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::syntax::{OPERATOR_WORDS, TEXTS};
    use rowan::TextRange;

    /// The pass as it was before its proof (#2639).
    fn fix_up_as_before(source: &str, lexemes: Vec<Lexeme>, index_at: &[TextSize]) -> Vec<Lexeme> {
        let mut out: Vec<Lexeme> = Vec::with_capacity(lexemes.len());
        let mut previous = None;
        // Since the last pipe, a `facet` came: its `with` may start an operator.
        let mut in_facet = false;
        let mut in_dynamic = 0usize;
        let mut i = 0;
        while let Some(lexeme) = lexemes.get(i) {
            i += 1;
            let kind = K::from_raw(lexeme.kind);
            if kind == K::WHITESPACE || kind == K::COMMENT {
                out.push(*lexeme);
                continue;
            }
            if kind == K::L_BRACKET
                && let Some(taken) = bracketed_name(&lexemes[i - 1..])
                && !(taken == 3
                    && slice(source, lexemes[i].range).starts_with(['"', '\''])
                    && slice(source, lexemes[i].range).contains(['\r', '\n']))
                && (in_dynamic > 0 || previous.is_some_and(|p| ENDS_A_VALUE.contains(&p)))
                    == index_at.binary_search(&lexeme.range.start()).is_ok()
            {
                // `['Display Name']`: a name.
                let close = lexemes[i + taken - 2].range.end();
                out.push(Lexeme {
                    kind: K::QUOTED_IDENT.raw(),
                    range: TextRange::new(lexeme.range.start(), close),
                });
                previous = Some(K::QUOTED_IDENT);
                i += taken - 1;
                continue;
            }
            match kind {
                K::PIPE => in_facet = false,
                K::FACET_KW => in_facet = true,
                _ => {}
            }
            match kind {
                K::PIPE | K::SEMICOLON => in_dynamic = 0,
                K::L_PAREN if in_dynamic > 0 || previous == Some(K::DYNAMIC_KW) => in_dynamic += 1,
                K::R_PAREN => in_dynamic = in_dynamic.saturating_sub(1),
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
            // `1..3`: the number and the range's `..` read with it (#3464).
            if kind == K::NUMBER && text.len() >= 3 && text.ends_with("..") {
                let cut = lexeme.range.end() - TextSize::from(2);
                out.push(Lexeme {
                    kind: K::NUMBER.raw(),
                    range: TextRange::new(lexeme.range.start(), cut),
                });
                out.push(Lexeme {
                    kind: K::DOT_DOT.raw(),
                    range: TextRange::new(cut, lexeme.range.end()),
                });
                previous = Some(K::DOT_DOT);
                continue;
            }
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
            "1",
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

    /// Every text of up to `max` items of `alphabet`.
    fn texts(alphabet: &[&str], max: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..max {
            let mut next = Vec::new();
            for p in &frontier {
                for a in alphabet {
                    next.push(format!("{p}{a}"));
                }
            }
            all.extend(next.iter().cloned());
            frontier = next;
        }
        all
    }

    /// `verbatim`'s scan as it was before its proof (#2711), over the rest
    /// of the source after `@"`: the bytes to bump, and whether it closed.
    fn verbatim_as_before(rest: &str, quote: u8) -> (usize, bool) {
        let bytes = rest.as_bytes();
        let mut i = 0;
        while let Some(&byte) = bytes.get(i) {
            if byte == quote {
                if bytes.get(i + 1) == Some(&quote) {
                    i += 2;
                    continue;
                }
                return (i + 1, true);
            }
            i += 1;
        }
        (bytes.len(), false)
    }

    /// `fenced`'s scan as it was before its proof (#2711).
    fn fenced_as_before(rest: &str, fence: u8) -> (usize, bool) {
        let bytes = rest.as_bytes();
        let mut run = 0;
        for (i, &byte) in bytes.iter().enumerate() {
            run = if byte == fence { run + 1 } else { 0 };
            if run == 3 {
                return (i + 1, true);
            }
        }
        (bytes.len(), false)
    }

    /// What Kusto's lexer reads as white space (#3054), by `char`: the
    /// measured set `kql_white_space_at` and the lexer's regex both follow.
    fn is_kusto_white_space(c: char) -> bool {
        matches!(
            c,
            '\t' | '\n' | '\u{0C}' | '\r' | ' ' | '\u{A0}' | '\u{1680}' | '\u{180E}' | '\u{2000}'
                ..='\u{200B}' | '\u{202F}' | '\u{205F}' | '\u{3000}' | '\u{FEFF}'
        )
    }

    /// `white_space_run`'s scan by `char`: the bytes to bump.
    fn white_space_by_char(rest: &str) -> usize {
        rest.char_indices()
            .find(|&(_, c)| !is_kusto_white_space(c))
            .map_or(rest.len(), |(at, _)| at)
    }

    /// The char boundaries of `source` after its first character: where a
    /// callback's scan may start (after a match of at least one byte).
    fn starts(source: &str) -> impl Iterator<Item = usize> + '_ {
        (1..=source.len()).filter(|&at| source.is_char_boundary(at))
    }

    #[test]
    fn the_proved_string_scans_are_the_ones_before_them() {
        let alphabet = ["\"", "'", "`", "~", "\\", "a", "\n", "é"];
        let mut cases = 0;
        for source in texts(&alphabet, 7) {
            for at in starts(&source) {
                let rest = source.get(at..).unwrap_or_default();
                for quote in *b"\"'" {
                    let (end, closed) = verbatim_end(&source, at, quote, &mut Memo::new());
                    assert_eq!(
                        (end - at, closed),
                        verbatim_as_before(rest, quote),
                        "verbatim {source:?} {at}"
                    );
                }
                for fence in *b"`~" {
                    let (end, closed) = fenced_end(&source, at, fence, &mut Memo::new());
                    assert_eq!(
                        (end - at, closed),
                        fenced_as_before(rest, fence),
                        "fenced {source:?} {at}"
                    );
                }
                cases += 1;
            }
        }
        assert!(cases > 500_000, "{cases}");
    }

    #[test]
    fn the_proved_white_space_scan_is_the_one_by_char() {
        // Every white space by its lead byte, and the characters that share a
        // lead byte or a second byte with one but are not white space.
        let alphabet = [
            " ", "\t", "\r", "x", "\u{B}", "\u{85}", "\u{A0}", "\u{A1}", "\u{1680}", "\u{1681}",
            "\u{2000}", "\u{200A}", "\u{200B}", "\u{200C}", "\u{2028}", "\u{2029}", "\u{202F}",
            "\u{205F}", "\u{2060}", "\u{3000}", "\u{3001}", "\u{180E}", "\u{180F}", "\u{FEFF}",
            "\u{FEFE}",
        ];
        let mut cases = 0;
        for source in texts(&alphabet, 4) {
            for at in starts(&source) {
                let end = white_space_end(&source, at, &mut Memo::new());
                assert_eq!(
                    end - at,
                    white_space_by_char(source.get(at..).unwrap_or_default()),
                    "{source:?} {at}"
                );
                cases += 1;
            }
        }
        assert!(cases > 300_000, "{cases}");
    }

    /// The reads of the callbacks' scans and of the post-pass in one
    /// `lex_kql` of `source` (the runtime twins of the ghost counts).
    fn reads_of(source: &str) -> (usize, usize) {
        SCAN_READS.with(|r| r.set(0));
        FIX_READS.with(|r| r.set(0));
        let lexemes = lex_kql(source);
        assert_eq!(
            lexemes.last().map(|l| usize::from(l.range.end())),
            (!source.is_empty()).then_some(source.len())
        );
        (
            SCAN_READS.with(std::cell::Cell::get),
            FIX_READS.with(std::cell::Cell::get),
        )
    }

    #[test]
    fn hostile_repeats_read_at_most_the_proved_bytes_a_byte() {
        // The proved constants: `work_c()` for the scans (`lex_reads_linear`),
        // `fix_k()` for the post-pass (`fix_spans`).
        const WORK_C: usize = 4;
        const FIX_K: usize = 4;
        let n = 2_000;
        let cases: Vec<(&str, String)> = vec![
            ("quoted openers", "\"a\\\"".repeat(n)),
            ("verbatim openers", "@'a'' ".repeat(n)),
            ("verbatim doubled", format!("@\"{}", "\"\"a".repeat(n))),
            ("fence openers", "```a`` ".repeat(n)),
            ("escaped line ends", "'a\\\n".repeat(n)),
            ("white space then not", "\u{3000}\u{2000}x".repeat(n)),
            ("near white space", "\u{2000}\u{2010}".repeat(n)),
            ("one white space each", " x".repeat(n)),
            ("bracketed strings", "[\"a b\" ".repeat(n)),
            ("bracketed names", "['a']".repeat(n)),
            ("split words", "x = a-b-project-away ".repeat(n)),
            ("near hyphen keywords", "graph-mark-component ".repeat(n)),
            ("typed literals", "int(1) long(".repeat(n)),
            ("unclosed typed literals", "datetime(".repeat(n)),
            ("unclosed on one line", format!("{}\n)", "int( ".repeat(n))),
        ];
        for (name, source) in cases {
            let (scans, fix) = reads_of(&source);
            assert!(
                scans <= WORK_C * source.len(),
                "{name}: the scans read {scans} for {}",
                source.len()
            );
            assert!(
                fix <= FIX_K * source.len(),
                "{name}: the post-pass read {fix} for {}",
                source.len()
            );
        }
        // The counts count: a source of one unclosed string reads each byte.
        let (scans, _) = reads_of(&format!("\"{}", "a".repeat(n)));
        assert_eq!(scans, n);
    }

    /// The bytes the typed literal's scan read in one `lex_kql` of `source`.
    fn typed_reads_of(source: &str) -> usize {
        TYPED_READS.with(|r| r.set(0));
        let lexemes = lex_kql(source);
        assert_eq!(
            lexemes.last().map(|l| usize::from(l.range.end())),
            (!source.is_empty()).then_some(source.len())
        );
        TYPED_READS.with(std::cell::Cell::get)
    }

    /// #1694, counted (it was timed, and failed on a busy runner): the
    /// scan read its line at every `datetime(`. The bytes it reads stay within
    /// the input's length, and four times the input reads four times the
    /// bytes; scanning per `datetime(` read 16 times.
    #[test]
    fn unclosed_typed_literals_are_linear() {
        let n = 5_000;
        let small = typed_reads_of(&"datetime(a ".repeat(n));
        let large = typed_reads_of(&"datetime(a ".repeat(4 * n));
        assert!(small > 0, "the scan ran");
        assert!(
            large <= "datetime(a ".len() * 4 * n,
            "{large} bytes read for {} of input: a scan per literal",
            "datetime(a ".len() * 4 * n
        );
        assert!(
            large < small * 8,
            "{small} bytes read for {n} literals, {large} for {}: not linear",
            4 * n
        );
        // Each line is scanned once, from its first `datetime(` to its end: 14
        // bytes a line (`(a datetime(b` and the newline). Scanning again at the
        // second `datetime(` reads 17.
        assert_eq!(typed_reads_of(&"datetime(a datetime(b\n".repeat(n)), 14 * n);
    }

    /// #2639: a character no token takes (`#`) once restarted logos with
    /// fresh `extras`, dropping the memo at every such character.
    #[test]
    fn an_error_token_keeps_the_typed_literal_memo() {
        let source = "datetime(a #".repeat(20_000);
        let read = typed_reads_of(&source);
        assert!(
            read <= source.len(),
            "{read} bytes read for {} of input: a scan per literal",
            source.len()
        );
    }

    #[test]
    fn the_typed_scan_reads_a_line_once_however_many_literals_open_on_it() {
        // With the memo, `n` unclosed `int(` on one line read the line once,
        // plus the stop; without it, each would read the rest of the line.
        let n = 2_000;
        let source = "int(".repeat(n);
        let (scans, _) = reads_of(&source);
        assert!(scans <= source.len() + 1, "{scans} for {}", source.len());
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
            kinds("$left Foo_1 1 1.5e3 5m 1.5h 10min 3dx 1.5hx"),
            vec![
                (K::IDENT, "$left"),
                (K::IDENT, "Foo_1"),
                (K::NUMBER, "1"),
                (K::NUMBER, "1.5e3"),
                (K::TIMESPAN, "5m"),
                (K::TIMESPAN, "1.5h"),
                (K::TIMESPAN, "10min"),
                (K::IDENT, "3dx"),
                (K::TIMESPAN, "1.5h"),
                (K::IDENT, "x"),
            ]
        );
        // A real with no digit after its dot, as Kusto reads one; a range's
        // `..` stays one, after a number too (#3464).
        assert_eq!(
            kinds("1. 1.e3 2.E-1 1..3 (1 .. 3) 1.5. .5 1.h"),
            vec![
                (K::NUMBER, "1."),
                (K::NUMBER, "1.e3"),
                (K::NUMBER, "2.E-1"),
                (K::NUMBER, "1"),
                (K::DOT_DOT, ".."),
                (K::NUMBER, "3"),
                (K::L_PAREN, "("),
                (K::NUMBER, "1"),
                (K::DOT_DOT, ".."),
                (K::NUMBER, "3"),
                (K::R_PAREN, ")"),
                (K::NUMBER, "1.5"),
                (K::DOT, "."),
                (K::DOT, "."),
                (K::NUMBER, "5"),
                (K::NUMBER, "1."),
                (K::IDENT, "h"),
            ]
        );
        assert_eq!(
            kinds("0x1F 0X1f 0xFFFFFFFFFFFFFFFF 0x 0xg"),
            vec![
                (K::NUMBER, "0x1F"),
                (K::NUMBER, "0X1f"),
                (K::NUMBER, "0xFFFFFFFFFFFFFFFF"),
                (K::IDENT, "0x"),
                (K::IDENT, "0xg"),
            ]
        );
    }

    #[test]
    fn a_name_may_start_with_a_digit() {
        // What Kusto reads as a name although it starts with a digit, and the
        // literals beside them (12.4.1, #5200).
        let names = "5xxErrors 3p 1e 1ex 0xF_ 5dayz 5hoursx 5mins 5secs 5D 5M 5MS \
             5w 5_ 5_5 1_000 00a 5in 5and 1d2h 1e5x";
        for name in names.split_whitespace() {
            assert_eq!(kinds(name), [(K::IDENT, name)]);
        }
        for number in ["1e5", "1E5", "0x1", "0X1F", "007"] {
            assert_eq!(kinds(number), [(K::NUMBER, number)]);
        }
        let units = "d day days h hr hrs hour hours m min minute minutes s sec \
             second seconds ms milli millis millisec millisecond \
             milliseconds micro micros microsec microsecond microseconds \
             nano nanos nanosec nanosecond nanoseconds tick ticks";
        for unit in units.split_whitespace() {
            let span = format!("5{unit}");
            assert_eq!(kinds(&span), [(K::TIMESPAN, span.as_str())]);
        }
        assert_eq!(
            kinds("1..3 2.x"),
            vec![
                (K::NUMBER, "1"),
                (K::DOT_DOT, ".."),
                (K::NUMBER, "3"),
                // Kusto reads `2.x` as the real `2.` and then the name `x` (#3464,
                // checked with the KQL oracle in scripts/engine/oracles).
                (K::NUMBER, "2."),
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
        // With any string and any blanks (#4938), but no line break in a plain one.
        for name in ["[@'a b']", "[h'a b']", "[ 'a b' ]", "[ // c\n'a b'\n]"] {
            assert_eq!(
                kinds(&format!("project {name}"))[1],
                (K::QUOTED_IDENT, name)
            );
            assert_eq!(kinds(&format!("d{name}"))[1].0, K::L_BRACKET);
        }
        // In a `dynamic(...)`, a list.
        let list = |source: &str| kinds(source).iter().all(|t| t.0 != K::QUOTED_IDENT);
        assert!(list("dynamic(['a'])"));
        assert!(list("dynamic([['a'], {'b': [ 'c' ]}])"));
        assert!(!list("dynamic(1), ['a']"));
        assert!(!list("f(['a'])"));
        assert!(!list("dynamic([1 | project ['a']"));
    }

    /// A number the lexer read with a range's `..` is cut in two; any other
    /// token that ends in `..` stays whole.
    #[test]
    fn only_a_number_gives_up_a_trailing_range() {
        assert_eq!(
            kinds("1..3"),
            [(K::NUMBER, "1"), (K::DOT_DOT, ".."), (K::NUMBER, "3")]
        );
        // An unclosed string that ends in `..`.
        assert_eq!(kinds("\".."), [(K::ERROR_TOKEN, "\"..")]);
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
    /// its length or mix.
    #[test]
    fn a_long_run_of_white_space_is_one_token_on_a_small_stack() {
        for unit in [
            "\u{3000}",
            "\u{A0}",
            " \u{FEFF}\t",
            "\u{205F}\r\n",
            "\u{200B}\u{180E}",
        ] {
            let source = unit.repeat(1_000_000);
            let lexemes = std::thread::Builder::new()
                .stack_size(1 << 20)
                .spawn(move || lex_kql(&source).len())
                .expect("spawn")
                .join()
                .expect("the lexer overflowed or panicked");
            assert_eq!(lexemes, 1, "{unit:?}");
        }
    }

    /// The lexeme kinds of `source`.
    fn kinds_of(source: &str) -> Vec<K> {
        lex_kql(source)
            .iter()
            .map(|l| K::from_raw(l.kind))
            .collect()
    }

    /// #3054: the white space is Kusto's, measured over the Basic
    /// Multilingual Plane, not Unicode's `White_Space` (tree-sitter's `\s`,
    /// which the lexer used to read). Every `char`, between two words.
    #[test]
    fn white_space_is_the_set_kusto_reads() {
        for c in (0..=0xFFFF).filter_map(char::from_u32) {
            let white = is_kusto_white_space(c);
            assert_eq!(
                kinds_of(&format!("a{c}b")).get(1) == Some(&K::WHITESPACE),
                white,
                "{c:?}"
            );
            // The byte reader (the proof's) agrees, with the character last
            // in the text, and not when its last byte is missing.
            let mut buf = [0; 4];
            let bytes = c.encode_utf8(&mut buf).as_bytes();
            assert_eq!(is_white_space_at(bytes, 0), white, "{c:?}");
            assert!(
                !is_white_space_at(&bytes[..bytes.len() - 1], 0) || bytes.len() == 1,
                "{c:?} cut short"
            );
            // A run that ends in it (the scan's last read, no byte after).
            let run = format!(" {c}");
            assert_eq!(
                white_space_end(&run, 1, &mut Memo::new()),
                if white { run.len() } else { 1 },
                "{c:?} at the end of a run"
            );
        }
    }

    /// #3054: each of these is white space to Kusto's lexer and was not
    /// here, or the reverse, one case a character.
    #[test]
    fn the_characters_kusto_and_unicode_disagree_on() {
        // Kusto's lexer reads them as white space.
        for (name, c) in [
            ("MONGOLIAN VOWEL SEPARATOR", '\u{180E}'),
            ("ZERO WIDTH SPACE", '\u{200B}'),
            ("BYTE ORDER MARK", '\u{FEFF}'),
        ] {
            assert_eq!(
                kinds_of(&format!("T{c}|{c}take")),
                [K::IDENT, K::WHITESPACE, K::PIPE, K::WHITESPACE, K::TAKE_KW],
                "{name}"
            );
        }
        // It does not: a vertical tab (the fuzzer's `mmag\u{B}`), the next
        // line, and the line and paragraph separators.
        for (name, c) in [
            ("VERTICAL TABULATION", '\u{B}'),
            ("NEXT LINE", '\u{85}'),
            ("LINE SEPARATOR", '\u{2028}'),
            ("PARAGRAPH SEPARATOR", '\u{2029}'),
        ] {
            assert_eq!(
                kinds_of(&format!("mmag{c}")),
                [K::IDENT, K::ERROR_TOKEN],
                "{name}"
            );
            // Inside a run of white space it ends the run.
            assert_eq!(
                kinds_of(&format!(" {c} ")),
                [K::WHITESPACE, K::ERROR_TOKEN, K::WHITESPACE],
                "{name} in a run"
            );
        }
    }

    #[test]
    fn unicode_white_space_is_trivia_and_other_characters_are_errors() {
        assert_eq!(
            kinds_of("a\u{A0}\u{3000}b é"),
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
