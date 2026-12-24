//! The EQL lexer as it was before its scans were proved to read linearly (#2711): numbers,
//! `?` strings, names, indexes and comments as plain loops. The tests check the proved scans
//! against it, lexeme for lexeme.
//!
//! Verus: out of scope (rule 2): test code, whose fault is a failing test.

use crate::syntax::SyntaxKind as K;
use logos::{Lexer, Logos};
use opentide_parse::Lexeme;

/// The simulation of a nested comment may do this many steps for each byte of the source.
const FUEL_PER_BYTE: usize = 6;

/// What the lexer remembers between tokens, so that a source of unterminated openers is not
/// read once per opener: where a scan already failed, every later start of the same kind
/// fails too (the scan from there walks the same characters).
#[derive(Clone, Copy)]
struct Memo {
    /// No `*/` follows a `/*` from here on.
    no_block_end: bool,
    /// What is left of the simulation's budget, once it is first needed (`None` before).
    fuel: Option<usize>,
    /// What the scans of `"` strings remember: no closing `"` follows a `"` from `lo` to `hi`.
    double: Skip,
    /// What the scans of `"""` strings remember: none from `lo` to `hi` closes on its line.
    triple: Triple,
    /// What the scans of `'` strings remember.
    single: Skip,
}

impl Memo {
    /// A memo that says nothing.
    fn new() -> Self {
        Memo {
            no_block_end: false,
            fuel: None,
            double: Skip::new(),
            triple: Triple::new(),
            single: Skip::new(),
        }
    }
}

impl Default for Memo {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Memo)]
enum Token {
    #[regex(r"[ \t\n\x0b\x0c\r]+")]
    Whitespace,
    #[regex(r"[A-Za-z_@][A-Za-z0-9_]*")]
    Word,
    #[regex(r"[A-Za-z][A-Za-z0-9_]*~")]
    TildeWord,
    #[token("|")]
    Pipe,
    #[token("=")]
    Eq,
    #[token("==")]
    EqEq,
    #[token("!=")]
    NotEq,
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
    #[token("*")]
    Star,
    #[token("%")]
    Percent,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("]")]
    RBrack,
    #[token("![")]
    BangLBrack,
    #[token(",")]
    Comma,
    #[token(":")]
    Colon,
    /// A token a scanner cut: a number, a string, a name, an index, a comment.
    #[regex(r"[0-9]", number)]
    #[token(".", dot)]
    #[token("\"", double_quote)]
    #[token("'", single_quote)]
    #[token("?", question)]
    #[token("`", quoted_name)]
    #[token("[", bracket)]
    #[token("/", slash)]
    Scanned(K),
    /// Any other character: one error token.
    #[regex(r"(?s).", priority = 1)]
    Other,
}

impl Token {
    fn kind(self) -> K {
        match self {
            Self::Whitespace => K::WHITESPACE,
            Self::Word => K::WORD,
            Self::TildeWord => K::TILDE_WORD,
            Self::Pipe => K::PIPE,
            Self::Eq => K::EQ,
            Self::EqEq => K::EQ_EQ,
            Self::NotEq => K::NOT_EQ,
            Self::Lt => K::LT,
            Self::LtEq => K::LT_EQ,
            Self::Gt => K::GT,
            Self::GtEq => K::GT_EQ,
            Self::Plus => K::PLUS,
            Self::Minus => K::MINUS,
            Self::Star => K::STAR,
            Self::Percent => K::PERCENT,
            Self::LParen => K::L_PAREN,
            Self::RParen => K::R_PAREN,
            Self::RBrack => K::R_BRACK,
            Self::BangLBrack => K::BANG_L_BRACK,
            Self::Comma => K::COMMA,
            Self::Colon => K::COLON,
            Self::Scanned(kind) => kind,
            Self::Other => K::ERROR_TOKEN,
        }
    }
}

// ---- Characters ----------------------------------------------------------------------------

/// The whitespace of the grammar: `\t` to `\r`, and the space.
fn is_space(b: u8) -> bool {
    matches!(b, b'\t'..=b'\r' | b' ')
}

fn skip(bytes: &[u8], mut i: usize, keep: impl Fn(u8) -> bool) -> usize {
    while bytes.get(i).is_some_and(|&b| keep(b)) {
        i += 1;
    }
    i
}

/// The offset of the next `\r` or `\n` at or after `i`, or the length of `bytes`.
fn line_end(bytes: &[u8], i: usize) -> usize {
    skip(bytes, i, |b| b != b'\r' && b != b'\n')
}

/// Extends the token to `end` (an absolute offset into the lexer's source).
fn extend(lex: &mut Lexer<'_, Token>, end: usize) {
    let have = lex.span().end;
    lex.bump(end.saturating_sub(have));
}

// ---- Numbers -------------------------------------------------------------------------------

/// The end of the exponent `[eE][+-]?[0-9]+` at `i`, or `i` when there is none.
fn exponent(bytes: &[u8], i: usize) -> usize {
    if !matches!(bytes.get(i), Some(b'e' | b'E')) {
        return i;
    }
    let sign = i + 1 + usize::from(matches!(bytes.get(i + 1), Some(b'+' | b'-')));
    let end = skip(bytes, sign, |b| b.is_ascii_digit());
    if end > sign { end } else { i }
}

/// `[0-9]+`, `[0-9]+\.[0-9]*(exp)?` and `[0-9]+exp`: a digit starts it.
fn number(lex: &mut Lexer<'_, Token>) -> K {
    let bytes = lex.source().as_bytes();
    let mut end = skip(bytes, lex.span().end, |b| b.is_ascii_digit());
    if bytes.get(end) == Some(&b'.') {
        end = exponent(bytes, skip(bytes, end + 1, |b| b.is_ascii_digit()));
    } else {
        end = exponent(bytes, end);
    }
    extend(lex, end);
    K::NUMBER_TOKEN
}

/// `.` is a delimiter, and `\.[0-9]+(exp)?` a number.
fn dot(lex: &mut Lexer<'_, Token>) -> K {
    let bytes = lex.source().as_bytes();
    let digits = skip(bytes, lex.span().end, |b| b.is_ascii_digit());
    if digits == lex.span().end {
        return K::DOT;
    }
    extend(lex, exponent(bytes, digits));
    K::NUMBER_TOKEN
}

// ---- Strings and names ---------------------------------------------------------------------

/// `"""` to the first `"""` on the line, and up to two more `"`; else `"` ... `"`. The scan is
/// [`double_end`], proved (#2639); this is logos's side of it.
fn double_quote(lex: &mut Lexer<'_, Token>) -> K {
    let (source, start) = (lex.source(), lex.span().start);
    let memo = &mut lex.extras;
    match double_end(source, start, &mut memo.double, &mut memo.triple) {
        Some(end) => {
            extend(lex, end);
            K::STRING_TOKEN
        }
        None => K::ERROR_TOKEN,
    }
}

/// `'` ... `'`. The scan is [`quote_end`], proved (#2639).
fn single_quote(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    match quote_end(lex.source(), start, b'\'', &mut lex.extras.single) {
        Some(end) => {
            extend(lex, end);
            K::STRING_TOKEN
        }
        None => K::ERROR_TOKEN,
    }
}

/// A quoted scan from `from`: the index after the closing quote, or where it
/// stopped when it found none.
fn quoted_body(b: &[u8], from: usize, quote: u8) -> Result<usize, usize> {
    let len = b.len();
    let mut i = from;
    while i < len {
        let c = b[i];
        if c == b'\\' {
            if i + 1 < len && b[i + 1] != b'\n' {
                i += 2;
            } else {
                return Err(i);
            }
        } else if c == b'\r' || c == b'\n' {
            return Err(i);
        } else if c == quote {
            return Ok(i + 1);
        } else {
            i += 1;
        }
    }
    Err(len)
}

/// A `"""` scan from `from`: the index after the last closing quote, or the end
/// of the line when it found none.
fn triple_body(b: &[u8], from: usize) -> Result<usize, usize> {
    let len = b.len();
    let mut i = from;
    while i < len {
        let c = b[i];
        if c == b'\r' || c == b'\n' {
            return Err(i);
        }
        if c == b'"' {
            // A run of five quotes is all that matters.
            let mut run = 0;
            while run < 5 && i + run < len && b[i + run] == b'"' {
                run += 1;
            }
            if run >= 3 {
                return Ok(i + run);
            }
            if i + run >= len || b[i + run] == b'\r' || b[i + run] == b'\n' {
                return Err(i + run);
            }
            i += run + 1;
        } else {
            i += 1;
        }
    }
    Err(len)
}

/// `?"` and `?'` open a raw string (a backslash is a character, `\"` too); a lone `?` is the
/// optional-field marker. The string ends at the first quote not after a backslash, else at
/// the last quote of the line (a `\"` may close it too).
fn question(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    let bytes = lex.source().as_bytes();
    let Some(&quote @ (b'"' | b'\'')) = bytes.get(start + 1) else {
        return K::QUESTION;
    };
    let mut last = None;
    let mut i = start + 2;
    while let Some(&b) = bytes.get(i) {
        if b == b'\r' || b == b'\n' {
            break;
        }
        if b == quote {
            last = Some(i + 1);
            if bytes[i - 1] != b'\\' {
                break;
            }
        }
        i += 1;
    }
    match last {
        Some(end) => {
            extend(lex, end);
            K::STRING_TOKEN
        }
        None => K::QUESTION,
    }
}

/// A name in backticks: a doubled backtick is one inside. Of a run of backticks, an odd run
/// ends the name at its end, and an even one is all content, unless nothing closes later, when
/// the name ends one backtick before the run's end.
fn quoted_name(lex: &mut Lexer<'_, Token>) -> K {
    let bytes = lex.source().as_bytes();
    let mut i = lex.span().end;
    let mut fallback = None;
    loop {
        match bytes.get(i) {
            None => break,
            Some(b'`') => {
                let end = skip(bytes, i, |b| b == b'`');
                if (end - i) % 2 == 1 {
                    extend(lex, end);
                    return K::QUOTED_IDENT_TOKEN;
                }
                fallback = Some(end - 1);
                i = end;
            }
            Some(_) => i += 1,
        }
    }
    match fallback {
        Some(end) => {
            extend(lex, end);
            K::QUOTED_IDENT_TOKEN
        }
        None => K::ERROR_TOKEN,
    }
}

// ---- Indexes and comments ------------------------------------------------------------------

/// `[` (`\s*[0-9]+`)+ `\s*]` is an index token; else the bracket opens an event.
fn bracket(lex: &mut Lexer<'_, Token>) -> K {
    let bytes = lex.source().as_bytes();
    let mut i = lex.span().end;
    let mut numbers = 0;
    loop {
        i = skip(bytes, i, is_space);
        let end = skip(bytes, i, |b| b.is_ascii_digit());
        if end == i {
            break;
        }
        numbers += 1;
        i = end;
    }
    if numbers > 0 && bytes.get(i) == Some(&b']') {
        extend(lex, i + 1);
        return K::INDEX_TOKEN;
    }
    K::L_BRACK
}

/// `//` to the end of the line, `/* ... */` as Elasticsearch ends it, or the division.
fn slash(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    let bytes = lex.source().as_bytes();
    match bytes.get(start + 1) {
        Some(b'/') => {
            extend(lex, line_end(bytes, start));
            K::LINE_COMMENT
        }
        Some(b'*') if !lex.extras.no_block_end => {
            let Some(first) = find_block_end(bytes, start + 2) else {
                lex.extras.no_block_end = true;
                return K::SLASH;
            };
            // Without an inner `/*` the first `*/` ends it. Otherwise where Elasticsearch ends
            // it; where it reads no comment at all, the first `*/` (the grammar's reading,
            // which the analysis reports).
            let end = if find_open(&bytes[start + 2..first - 1]) {
                let fuel = lex.extras.fuel.get_or_insert(comment_fuel(bytes.len()));
                es_comment_end(bytes, start, fuel).0.unwrap_or(first)
            } else {
                first
            };
            extend(lex, end);
            K::BLOCK_COMMENT
        }
        _ => K::SLASH,
    }
}

/// The fuel [`es_comment_end`] has for a whole source of `len` bytes.
pub(crate) fn comment_fuel(len: usize) -> usize {
    FUEL_PER_BYTE.saturating_mul(len).saturating_add(4_096)
}

/// Whether `bytes` has a `/*`.
fn find_open(bytes: &[u8]) -> bool {
    bytes.windows(2).any(|w| w == b"/*")
}

/// The end of the first `*/` at or after `from`.
fn find_block_end(bytes: &[u8], from: usize) -> Option<usize> {
    let len = bytes.len();
    let mut i = from;
    while i < len && len - i >= 2 {
        if bytes[i] == b'*' && bytes[i + 1] == b'/' {
            return Some(i + 2);
        }
        i += 1;
    }
    None
}

/// A path's phase: plain text, or half of a two-character delimiter seen.
const NORMAL: u8 = 0;

/// A `*` seen: a `/` next closes the innermost level.
const STAR: u8 = 1;

/// A `/` seen: a `*` next opens a nested level.
const SLASH: u8 = 2;

/// More open paths than this and the comment is left to the grammar.
const MAX_STATES: usize = 96;

/// Adds a state unless an earlier (higher-priority) path already holds it.
fn push(state: (u32, u8), next: &mut Vec<(u32, u8)>) {
    let mut i = 0;
    while i < next.len() {
        if next[i].0 == state.0 && next[i].1 == state.1 {
            return;
        }
        i += 1;
    }
    next.push(state);
}

// ---- The lexer -----------------------------------------------------------------------------

/// The kind of a token, or of logos's error.
fn token_kind(token: Result<Token, ()>) -> rowan::SyntaxKind {
    match token {
        Ok(token) => token.kind().raw(),
        Err(()) => K::ERROR_TOKEN.raw(),
    }
}

/// Lexes `source`: every byte is in exactly one lexeme.
pub fn lex(source: &str) -> Vec<Lexeme> {
    opentide_parse::lex::<Token>(source, |token, _text| token_kind(token))
}

/// What the memo of the `"""` scans says of the source: from each `"""` in
/// `lo..hi` the scan finds no close, `hi` being the end of the line a failed
/// scan read.
#[derive(Clone, Copy)]
struct Triple {
    lo: usize,
    hi: usize,
}

impl Triple {
    /// The memo that says nothing.
    fn new() -> Self {
        Triple { lo: 0, hi: 0 }
    }
}

/// What the memo of one quote's scans says of the source: from each start in
/// `lo..hi` the scan fails, where a failed scan stopped (`hi`).
#[derive(Clone, Copy)]
struct Skip {
    lo: usize,
    hi: usize,
}

impl Skip {
    /// The memo that says nothing: true of every source.
    fn new() -> Self {
        Skip { lo: 0, hi: 0 }
    }
}

/// The scan of the `quote` string at `start` of `s` (`quote` is `"` or
/// `'`): the index after its closing quote, or none. A scan that fails records
/// where, so a later start before it is not scanned again.
fn quote_end(s: &str, start: usize, quote: u8, memo: &mut Skip) -> Option<usize> {
    let b = s.as_bytes();
    let len = b.len();
    if start >= len {
        // Not reached (`start` is a quote of `s`): a scan past the end finds none.
        return None;
    }
    if memo.lo <= start && start < memo.hi {
        return None;
    }
    match quoted_body(b, start + 1, quote) {
        Ok(end) => Some(end),
        Err(failed) => {
            memo.lo = start;
            memo.hi = failed;
            None
        }
    }
}

/// The scan of a `"` token at `start` of `s`: the `"""` string first, then
/// `quote_end`. A `"""` scan that finds no close records the line it read, so
/// a later `"""` on it is not scanned again.
fn double_end(s: &str, start: usize, memo: &mut Skip, triple: &mut Triple) -> Option<usize> {
    let b = s.as_bytes();
    let len = b.len();
    if len - start > 2
        && b[start + 1] == b'"'
        && b[start + 2] == b'"'
        && !(triple.lo <= start && start < triple.hi)
    {
        match triple_body(b, start + 3) {
            Ok(end) => return Some(end),
            Err(line) => {
                triple.lo = start;
                triple.hi = line;
            }
        }
    }
    quote_end(s, start, b'"', memo)
}

/// Where Elasticsearch's lexer ends the block comment that opens at `start`.
///
/// The rule is `'/*' (BRACKETED_COMMENT | .)*? '*/'`: an inner `/*` may open a nested comment or
/// be plain text, and an inner `*/` closes the innermost level. ANTLR explores the
/// alternatives in order (close, nest, any character), drops lower-priority paths once one
/// path finishes the token, and keeps the longest finish. This simulates that, one character
/// at a time, over `(depth, phase)` states. `None` means no comment is lexed. A comment with
/// too many open paths, or one that runs the `fuel` of the whole source out (the work is a
/// state per character: a source of many openers would otherwise rescan the rest of itself for
/// each), is left to the grammar (the first `*/`).
///
/// The second value says whether the end is Elasticsearch's: `false` when the fuel ran out, a
/// path's depth reached `u32::MAX` or the paths passed `MAX_STATES`, and the end is then the
/// first `*/`'s.
pub fn es_comment_end(bytes: &[u8], start: usize, fuel: &mut usize) -> (Option<usize>, bool) {
    let mut states: Vec<(u32, u8)> = vec![(1, NORMAL)];
    let mut best: Option<usize> = None;
    let len = bytes.len();
    let mut pos = start + 2;
    while !states.is_empty() && pos < len {
        let c = bytes[pos];
        let Some(left) = fuel.checked_sub(states.len()) else {
            *fuel = 0;
            return (find_block_end(bytes, start + 2), false);
        };
        *fuel = left;
        let mut next: Vec<(u32, u8)> = Vec::with_capacity(states.len() + 2);
        let mut closed = false;
        let mut k = 0;
        while !closed && k < states.len() {
            let (depth, phase) = states[k];
            if phase == NORMAL {
                if c == b'*' {
                    push((depth, STAR), &mut next);
                }
                if c == b'/' {
                    push((depth, SLASH), &mut next);
                }
                push((depth, NORMAL), &mut next);
                k += 1;
            } else if phase == STAR && c == b'/' {
                if depth == 1 {
                    best = Some(pos + 1);
                    closed = true;
                } else {
                    push((depth - 1, NORMAL), &mut next);
                    k += 1;
                }
            } else {
                if phase == SLASH && c == b'*' {
                    if depth == u32::MAX {
                        // Deeper than a path can count: the grammar's reading.
                        return (find_block_end(bytes, start + 2), false);
                    }
                    push((depth + 1, NORMAL), &mut next);
                }
                k += 1;
            }
        }
        if next.len() > MAX_STATES {
            // Pathological input: the grammar's reading.
            return (find_block_end(bytes, start + 2), false);
        }
        states = next;
        pos += 1;
    }
    (best, true)
}
