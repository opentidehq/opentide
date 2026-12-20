//! The lexer: a logos token type over the whole text, with no modes.
//!
//! Whitespace and comments are tokens (trivia), never skipped, so the tree is lossless. A name
//! is one run of letters, digits and `. - _ :` with a backslash escaping the character after it
//! (specs/languages/s1ql-1.0.md, "Lexical structure"); the run decides the kind: a keyword in any
//! case, a word operator with its `:matchcase` or `:anycase` modifier, a legacy 1.0 operator, a
//! plain name. Names, numbers, comments and strings are scanned by callbacks, never by a repeated
//! regex group: a logos regex that repeats a group recurses once per repetition, and every token
//! class must hold a million characters on a 1 MB stack (`tests/parser_depth.rs`).
//!
//! A quoted string `'…'` or `"…"` (and the quote of `$"…"`) is scanned by the toolkit's kernel,
//! `opentide_parse::quote_end` under [`SINGLE`] or [`DOUBLE`], through a [`Skip`] memo in the
//! lexer's `extras`: a scan that finds no closing quote reads to where it stopped once, and a
//! later scan from a quote it passed fails without reading (#2910). A quote that closes nowhere is
//! one error token; lexing resumes after it. The triple-quoted and the raw string, which have no
//! escape, keep a memo of their own: a search for a closing delimiter that fails from one start
//! fails from every later start.

use crate::syntax::SyntaxKind as K;
use logos::Logos;
use opentide_parse::rowan;
#[cfg(verus_keep_ghost)]
use opentide_parse::tiled;
use opentide_parse::{ByteSet, Escape, Grammar, Input, Lexeme, QuoteRule, Skip, quote_end};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The rule of `'…'`: a backslash takes the character after it; a line break does not end the
/// string.
pub(crate) const SINGLE: QuoteRule = QuoteRule {
    delim: b'\'',
    escape: Escape::Backslash,
    stops: ByteSet::none(),
    unescaped: ByteSet::none(),
};

/// The rule of `"…"` (and of `$"…"`).
pub(crate) const DOUBLE: QuoteRule = QuoteRule {
    delim: b'"',
    escape: Escape::Backslash,
    stops: ByteSet::none(),
    unescaped: ByteSet::none(),
};

/// What the lexer's scans remember of the text (logos's `extras`, fresh for each text).
#[derive(Clone, Copy)]
pub(crate) struct Memo {
    /// The memo of the `'` scans.
    single: Skip,
    /// The memo of the `"` scans, `$"` included.
    double: Skip,
    /// Where a search for a closing `"""` failed: from this start, and every later one, there is
    /// none.
    triple_none: Option<usize>,
    /// Where a search for the closing quote of a raw string failed, for `'` and for `"`.
    raw_none: [Option<usize>; 2],
}

impl Default for Memo {
    fn default() -> Self {
        Self {
            single: Skip::new(),
            double: Skip::new(),
            triple_none: None,
            raw_none: [None; 2],
        }
    }
}

/// The pieces of a query.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Memo)]
enum Piece {
    /// Space, tab, carriage return, line feed (ASCII bytes only, so the repetition is a byte
    /// loop).
    #[regex(r"[ \t\r\n]+")]
    Whitespace,
    /// `//` to the end of the line, the line break excluded.
    #[token("//", comment)]
    Comment,
    /// A name's first character; [`ident`] scans the rest. A repeated class of multi-byte
    /// characters recursed once per character in logos and overflowed a 1 MB stack.
    #[regex(r"[\p{L}_.:]", ident)]
    #[token("\\", escaped_ident)]
    Ident(K),
    /// A digit; [`number`] scans the rest of the run.
    #[regex(r"[0-9]", number)]
    Number(K),
    #[token("'", single)]
    Single,
    #[token("\"", double)]
    Double,
    #[token("\"\"\"", triple)]
    Triple,
    #[regex(r"[rR]'", raw_single)]
    RawSingle,
    #[regex(r#"[rR]""#, raw_double)]
    RawDouble,
    #[token("$\"", regex_shorthand)]
    Regex,
    /// `#` and a letter; [`shortcut`] scans the rest.
    #[regex(r"#[A-Za-z]", shortcut)]
    Shortcut,
    #[token("`", backtick)]
    Backtick,
    #[regex(r"==?", equals)]
    Equals(K),
    #[token("!=")]
    BangEq,
    #[token("!")]
    Bang,
    #[token("<")]
    Lt,
    #[token("<=")]
    LtEq,
    #[token(">")]
    Gt,
    #[token(">=")]
    GtEq,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("->")]
    Arrow,
    #[token("*")]
    Star,
    #[token("/")]
    Slash,
    #[token("%")]
    Percent,
    #[token("&&")]
    AmpAmp,
    #[token("||")]
    PipePipe,
    #[token("|")]
    Pipe,
    #[token("?")]
    Question,
    #[token(",")]
    Comma,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBrack,
    #[token("]")]
    RBrack,
}

type Lexer<'s> = logos::Lexer<'s, Piece>;

/// Whether `c` continues a name: a letter or digit, `.`, `-`, `_` or `:` (a backslash and the
/// character it escapes are [`ident_end`]'s).
fn name_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '.' | '-' | '_' | ':')
}

/// Where the run of name characters that starts at `from` ends: a backslash takes the character
/// after it; one at the end of the text takes nothing, and the run stops before it.
fn ident_end(text: &str, from: usize) -> usize {
    let rest = text.get(from..).unwrap_or("");
    let mut chars = rest.char_indices();
    while let Some((i, c)) = chars.next() {
        if name_char(c) {
            continue;
        }
        if c == '\\' {
            if chars.next().is_some() {
                continue;
            }
            return from + i;
        }
        return from + i;
    }
    text.len()
}

/// The legacy word operators that are one name each, in their only spelling.
const LEGACY_WORDS: [&str; 4] = ["ContainsCIS", "StartsWithCIS", "EndsWithCIS", "RegExp"];

/// The kind of a keyword (in any case), if `word` is one.
fn keyword(word: &str) -> Option<K> {
    Some(match word.to_ascii_lowercase().as_str() {
        "and" => K::AND_KW,
        "or" => K::OR_KW,
        "not" => K::NOT_KW,
        "in" => K::IN_KW,
        "contains" => K::CONTAINS_KW,
        "matches" => K::MATCHES_KW,
        "starts_with" => K::STARTS_WITH_KW,
        "ends_with" => K::ENDS_WITH_KW,
        "true" => K::TRUE_KW,
        "false" => K::FALSE_KW,
        "null" => K::NULL_KW,
        _ => return None,
    })
}

/// The kind of a run of name characters (no backslash in it): a keyword, a word operator with a
/// modifier it takes or one it does not, a legacy operator, a lone `:`, or a name.
fn classify(run: &str) -> K {
    if LEGACY_WORDS.contains(&run) {
        return K::LEGACY_OPERATOR;
    }
    if run == ":" {
        return K::COLON;
    }
    if let Some(kind) = keyword(run) {
        return kind;
    }
    let Some((word, modifier)) = run.split_once(':') else {
        return K::IDENT;
    };
    let Some(kind) = keyword(word).filter(|k| k.is_word_operator()) else {
        return K::IDENT;
    };
    let modifier = modifier.to_ascii_lowercase();
    match (kind, modifier.as_str()) {
        (K::CONTAINS_KW, "matchcase" | "anycase")
        | (K::MATCHES_KW | K::STARTS_WITH_KW | K::ENDS_WITH_KW, "matchcase")
        | (K::IN_KW, "anycase") => kind,
        (_, "matchcase" | "anycase") => K::BAD_MODIFIER,
        _ => K::IDENT,
    }
}

/// The rest of a name after its first character, and the kind of the whole run. The word `In`
/// followed by `Contains` or `AnyCase` is one legacy operator token, whitespace between included.
fn ident(lex: &mut Lexer<'_>) -> K {
    let start = lex.span().start;
    let from = lex.span().end;
    let end = ident_end(lex.source(), from);
    lex.bump(end - from);
    let text = lex.source();
    let run = text.get(start..end).unwrap_or("");
    if run == "In" {
        if let Some(stop) = legacy_in(text, end) {
            lex.bump(stop - end);
            return K::LEGACY_OPERATOR;
        }
        return K::IN_KW;
    }
    if run.contains('\\') {
        return K::IDENT;
    }
    classify(run)
}

/// Where `In` + whitespace + `Contains` or `AnyCase` ends, when `In` ends at `end`.
fn legacy_in(text: &str, end: usize) -> Option<usize> {
    let rest = text.get(end..)?;
    let word = rest.trim_start_matches([' ', '\t', '\r', '\n']);
    if word.len() == rest.len() {
        return None;
    }
    let at = text.len() - word.len();
    let stop = ["Contains", "AnyCase"]
        .iter()
        .find_map(|w| word.starts_with(w).then(|| at + w.len()))?;
    (ident_end(text, stop) == stop).then_some(stop)
}

/// A name that starts with a backslash: the escape takes the character after it. A backslash at
/// the end of the text is an error.
fn escaped_ident(lex: &mut Lexer<'_>) -> Option<K> {
    let from = lex.span().end;
    let escaped = lex.source().get(from..)?.chars().next()?;
    lex.bump(escaped.len_utf8());
    // The run now holds a backslash, so it is a name, never a keyword.
    Some(ident(lex))
}

/// The rest of a run that starts with a digit: letters, digits, `_` and `.`. The run is a
/// number, or `BAD_NUMBER` (`7zip`, `1.2.3`).
fn number(lex: &mut Lexer<'_>) -> K {
    let from = lex.span().end;
    let rest = lex.source().get(from..).unwrap_or("");
    let len = rest
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
        .unwrap_or(rest.len());
    lex.bump(len);
    let run = lex.source().get(lex.span()).unwrap_or("");
    if is_number(run) {
        K::NUMBER
    } else {
        K::BAD_NUMBER
    }
}

/// Whether `text` is a number: digits with `_` separators and an optional fraction of the same
/// (`1_000_000`, `1.5`).
pub(crate) fn is_number(text: &str) -> bool {
    let digits = |s: &str| {
        s.starts_with(|c: char| c.is_ascii_digit())
            && s.chars().all(|c| c.is_ascii_digit() || c == '_')
    };
    match text.split_once('.') {
        None => digits(text),
        Some((whole, fraction)) => digits(whole) && digits(fraction),
    }
}

/// The rest of a shortcut after `#` and its first letter: word characters.
fn shortcut(lex: &mut Lexer<'_>) {
    let from = lex.span().end;
    let rest = lex.source().get(from..).unwrap_or("");
    let len = rest
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(rest.len());
    lex.bump(len);
}

/// `//` to the end of the line.
fn comment(lex: &mut Lexer<'_>) {
    let from = lex.span().end;
    let rest = lex.source().get(from..).unwrap_or("");
    lex.bump(rest.find('\n').unwrap_or(rest.len()));
}

/// The scan of the quoted string whose opening quote is at `at`, by `rule` through `memo`; the
/// token is bumped to its end. `false` when it closes nowhere.
fn quoted(lex: &mut Lexer<'_>, at: usize, rule: QuoteRule, double: bool) -> bool {
    let text = lex.source();
    let end = {
        let memo = &mut lex.extras;
        let skip = if double {
            &mut memo.double
        } else {
            &mut memo.single
        };
        quote_end(text, at, rule, skip)
    };
    match end {
        Some(end) => {
            lex.bump(end - lex.span().end);
            true
        }
        None => false,
    }
}

fn single(lex: &mut Lexer<'_>) -> bool {
    let at = lex.span().start;
    quoted(lex, at, SINGLE, false)
}

fn double(lex: &mut Lexer<'_>) -> bool {
    let at = lex.span().start;
    quoted(lex, at, DOUBLE, true)
}

/// `$"…"`: its quote is at the second byte.
fn regex_shorthand(lex: &mut Lexer<'_>) -> bool {
    let at = lex.span().start + 1;
    quoted(lex, at, DOUBLE, true)
}

/// `"""…"""`: no escape; the first `"""` after the opener closes it. A search that finds none
/// finds none from any later start, so it runs once.
fn triple(lex: &mut Lexer<'_>) -> bool {
    let start = lex.span().start;
    let from = lex.span().end;
    if lex.extras.triple_none.is_some_and(|none| start >= none) {
        return false;
    }
    match lex
        .source()
        .get(from..)
        .and_then(|rest| rest.find("\"\"\""))
    {
        Some(i) => {
            lex.bump(i + 3);
            true
        }
        None => {
            lex.extras.triple_none = Some(start);
            false
        }
    }
}

/// `r'…'` and `r"…"`: no escape; the next quote of its kind closes it.
fn raw(lex: &mut Lexer<'_>, quote: char, slot: usize) -> bool {
    let start = lex.span().start;
    let from = lex.span().end;
    if lex.extras.raw_none[slot].is_some_and(|none| start >= none) {
        return false;
    }
    match lex.source().get(from..).and_then(|rest| rest.find(quote)) {
        Some(i) => {
            lex.bump(i + 1);
            true
        }
        None => {
            lex.extras.raw_none[slot] = Some(start);
            false
        }
    }
}

fn raw_single(lex: &mut Lexer<'_>) -> bool {
    raw(lex, '\'', 0)
}

fn raw_double(lex: &mut Lexer<'_>) -> bool {
    raw(lex, '"', 1)
}

/// A backtick and the name it quotes, up to the next backtick on the line. One that closes
/// nowhere on its line is the backtick alone.
fn backtick(lex: &mut Lexer<'_>) {
    let from = lex.span().end;
    let rest = lex.source().get(from..).unwrap_or("");
    let line = rest.find('\n').unwrap_or(rest.len());
    if let Some(i) = rest.get(..line).and_then(|l| l.find('`')) {
        lex.bump(i + 1);
    }
}

/// `=` and `==`, and `:anycase` touching them (`=:anycase`): one token of the second kind.
fn equals(lex: &mut Lexer<'_>) -> K {
    let double = lex.span().len() == 2;
    let from = lex.span().end;
    let rest = lex.source().get(from..).unwrap_or("");
    let modifier = ":anycase";
    if rest
        .get(..modifier.len())
        .is_some_and(|m| m.eq_ignore_ascii_case(modifier))
        && rest
            .get(modifier.len()..)
            .is_none_or(|after| !after.starts_with(|c: char| name_char(c) || c == '\\'))
    {
        lex.bump(modifier.len());
        return K::EQ_ANYCASE;
    }
    if double { K::EQ_EQ } else { K::EQ }
}

/// The kind of a piece, or of logos's error. Trusted: it claims nothing, a kind never moves a
/// lexeme's span (`docs/internal/proofs.md`, the trusted base).
#[verus_verify(external_body)]
fn piece_kind(piece: Result<Piece, ()>) -> rowan::SyntaxKind {
    match piece {
        Ok(Piece::Whitespace) => K::WHITESPACE,
        Ok(Piece::Comment) => K::COMMENT,
        Ok(Piece::Ident(kind) | Piece::Number(kind) | Piece::Equals(kind)) => kind,
        Ok(Piece::Single | Piece::Double) => K::STRING,
        Ok(Piece::Triple) => K::TRIPLE_STRING,
        Ok(Piece::RawSingle | Piece::RawDouble) => K::RAW_STRING,
        Ok(Piece::Regex) => K::REGEX_STRING,
        Ok(Piece::Shortcut) => K::SHORTCUT,
        Ok(Piece::Backtick) => K::BACKTICK_NAME,
        Ok(Piece::BangEq) => K::BANG_EQ,
        Ok(Piece::Bang) => K::BANG,
        Ok(Piece::Lt) => K::LT,
        Ok(Piece::LtEq) => K::LT_EQ,
        Ok(Piece::Gt) => K::GT,
        Ok(Piece::GtEq) => K::GT_EQ,
        Ok(Piece::Plus) => K::PLUS,
        Ok(Piece::Minus) => K::MINUS,
        Ok(Piece::Arrow) => K::ARROW,
        Ok(Piece::Star) => K::STAR,
        Ok(Piece::Slash) => K::SLASH,
        Ok(Piece::Percent) => K::PERCENT,
        Ok(Piece::AmpAmp) => K::AMP_AMP,
        Ok(Piece::PipePipe) => K::PIPE_PIPE,
        Ok(Piece::Pipe) => K::PIPE,
        Ok(Piece::Question) => K::QUESTION,
        Ok(Piece::Comma) => K::COMMA,
        Ok(Piece::LParen) => K::L_PAREN,
        Ok(Piece::RParen) => K::R_PAREN,
        Ok(Piece::LBrack) => K::L_BRACK,
        Ok(Piece::RBrack) => K::R_BRACK,
        Err(()) => K::ERROR_TOKEN,
    }
    .raw()
}

/// The kind of a byte order mark at the start: whitespace. Trusted like [`piece_kind`].
#[verus_verify(external_body)]
fn blank() -> rowan::SyntaxKind {
    K::WHITESPACE.raw()
}

/// Lexes `source` into lexemes that tile it (`tiled`). A byte-order mark at the start is
/// whitespace, as an editor shows the text; anywhere else it is no name character, so an error
/// token.
#[verus_spec(r =>
    ensures
        tiled(r@, source.spec_bytes()),
)]
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    opentide_parse::lex_bom::<Piece>(source, blank(), |piece, _text| piece_kind(piece))
}

/// The parser's input: `source`'s lexemes, which tile it, so `Input::new`'s precondition is
/// proved here and not only checked in debug builds.
#[verus_verify]
pub(crate) fn input(source: &str, grammar: Grammar) -> Input<'_> {
    Input::new(source, lex(source), grammar)
}

#[cfg(verus_keep_ghost)]
verus! {

// The logos piece, opaque to the proofs: the driver only names it.
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExPiece(Piece);

} // verus!
