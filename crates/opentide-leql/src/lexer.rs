//! The lexer, written by hand: LEQL reads a value by context. After an operator, and inside a
//! list, a value runs unquoted to white space or a bracket (`C:\\Windows`, `a=b`), while a key
//! ends at an operator character. Every byte is read a bounded number of times, and nothing
//! recurses, so a token of any length is safe on a 1 MB stack.
//!
//! Verus: out of scope (rule 4): a scanner over whole chars, held by the lexer corpus, the
//! million-character tests and the fuzz test

use crate::syntax::SyntaxKind as K;
use opentide_parse::{Lexeme, push_lexeme};

/// The words that take a value after them when they follow a key.
pub(crate) const FAMILIES: [&str; 12] = [
    "in",
    "iin",
    "contains",
    "icontains",
    "starts-with",
    "istarts-with",
    "contains-any",
    "icontains-any",
    "contains-all",
    "icontains-all",
    "starts-with-any",
    "istarts-with-any",
];

/// The `calculate` functions that take `:key`.
pub(crate) const KEY_FUNCTIONS: [&str; 10] = [
    "sum",
    "average",
    "unique",
    "min",
    "max",
    "percentile",
    "pctl",
    "sd",
    "standarddeviation",
    "count",
];

fn is_space(c: char) -> bool {
    c.is_ascii_whitespace() || c == '\u{feff}'
}

/// Whether nothing of a word can follow at `rest`: what makes a `/` a presence test.
fn delimits(rest: &str) -> bool {
    rest.chars()
        .next()
        .is_none_or(|c| is_space(c) || matches!(c, ')' | ']' | ','))
}

/// The byte length of the unquoted value at the start of `s`. A backslash takes the character
/// after it.
fn value_len(s: &str) -> usize {
    let mut chars = s.char_indices();
    while let Some((i, c)) = chars.next() {
        if c == '\\' {
            chars.next();
        } else if is_space(c) || matches!(c, '(' | ')' | '[' | ']' | ',') {
            return i;
        }
    }
    s.len()
}

/// The byte length of the word at the start of `s` (a key, a keyword or a name).
fn word_len(s: &str) -> usize {
    let mut chars = s.char_indices();
    while let Some((i, c)) = chars.next() {
        let ends = match c {
            '\\' => {
                chars.next();
                false
            }
            '=' | '<' | '>' | '"' => true,
            '!' => s
                .get(i + 1..)
                .is_some_and(|r| r.starts_with(['=', '<', '>'])),
            ':' => s
                .get(..i)
                .is_some_and(|w| KEY_FUNCTIONS.iter().any(|f| w.eq_ignore_ascii_case(f))),
            '/' => s.get(i + 1..).is_some_and(delimits),
            _ => is_space(c) || matches!(c, '(' | ')' | '[' | ']' | ','),
        };
        if ends && i > 0 {
            return i;
        }
    }
    s.len()
}

/// A quoted string at the start of `s` (`'`, `"` or either three times): its length and
/// whether it closes. There is no escape inside: a value that holds one quote is written in
/// another.
fn string_len(s: &str) -> (usize, bool) {
    let quote: &str = if s.starts_with("'''") {
        "'''"
    } else if s.starts_with("\"\"\"") {
        "\"\"\""
    } else if s.starts_with('"') {
        "\""
    } else {
        "'"
    };
    match s.get(quote.len()..).and_then(|body| body.find(quote)) {
        Some(at) => (quote.len() * 2 + at, true),
        None => (s.len(), false),
    }
}

/// A `/…/flags` at the start of `s`: its length and whether it closes.
fn regex_len(s: &str) -> (usize, bool) {
    let mut chars = s.char_indices().skip(1);
    while let Some((i, c)) = chars.next() {
        if c == '\\' {
            chars.next();
        } else if c == '/' {
            let flags = s
                .get(i + 1..)
                .map_or(0, |r| r.bytes().take_while(u8::is_ascii_alphabetic).count());
            return (i + 1 + flags, true);
        }
    }
    (s.len(), false)
}

/// The symbol at the start of `s`, if one stands there.
fn symbol(s: &str) -> Option<(K, usize)> {
    const SYMBOLS: [(&str, K); 19] = [
        ("!==", K::NEQ_EQ),
        ("!<=", K::NOT_LT_EQ),
        ("!>=", K::NOT_GT_EQ),
        ("!=", K::NEQ),
        ("!<", K::NOT_LT),
        ("!>", K::NOT_GT),
        ("==", K::EQ_EQ),
        ("<=", K::LT_EQ),
        (">=", K::GT_EQ),
        ("!", K::BANG),
        ("=", K::EQ),
        ("<", K::LT),
        (">", K::GT),
        ("(", K::L_PAREN),
        (")", K::R_PAREN),
        ("[", K::L_BRACK),
        ("]", K::R_BRACK),
        (",", K::COMMA),
        (":", K::COLON),
    ];
    SYMBOLS
        .iter()
        .find(|(text, _)| s.starts_with(text))
        .map(|&(text, kind)| (kind, text.len()))
}

/// What the lexer remembers of the tokens before.
#[derive(Default)]
struct State {
    /// The next token is a value.
    value: bool,
    /// How many `[` are open: a `,` inside is followed by a value.
    lists: usize,
    /// The last token was a key, a string, `)` or `NOT`: a family word after it is an
    /// operator.
    keyed: bool,
    /// The last token was a word or a string, with nothing after it: a `/` there is a
    /// presence test.
    glued: bool,
}

/// Lexes `source` into lexemes that tile it.
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    let mut out = Vec::new();
    let mut state = State::default();
    let mut at = 0;
    while let Some(rest) = source.get(at..).filter(|r| !r.is_empty()) {
        let (kind, len) = token(rest, &mut state);
        // `len` is at least one character of `rest`, and at most all of it.
        let end = at + len.clamp(1, rest.len());
        push_lexeme(&mut out, kind.raw(), at, end);
        at = end;
    }
    out
}

/// The token at the start of `s`, which is not empty.
fn token(s: &str, state: &mut State) -> (K, usize) {
    let space = s.len() - s.trim_start_matches(is_space).len();
    if space > 0 {
        state.glued = false;
        return (K::WHITESPACE, space);
    }
    let value = std::mem::take(&mut state.value);
    let keyed = std::mem::take(&mut state.keyed);
    let glued = std::mem::take(&mut state.glued);
    if s.starts_with(['"', '\'']) {
        let (len, closed) = string_len(s);
        state.keyed = true;
        state.glued = closed;
        return (
            if closed {
                K::STRING
            } else {
                K::UNCLOSED_STRING
            },
            len,
        );
    }
    if s.starts_with('/') {
        if glued && s.get(1..).is_some_and(delimits) {
            return (K::SLASH, 1);
        }
        let (len, closed) = regex_len(s);
        return (
            if closed {
                K::REGEX_TOKEN
            } else {
                K::UNCLOSED_REGEX
            },
            len,
        );
    }
    if s.starts_with("${") {
        return match s.find('}') {
            Some(close) => (K::VARIABLE_TOKEN, close + 1),
            None => (K::UNCLOSED_VARIABLE, s.len()),
        };
    }
    // A value may not start with an operator character: `key ==` has no value yet.
    let unquoted = value && !s.starts_with(['=', '!', '<', '>', '(', ')', '[', ']', ',']);
    if unquoted {
        state.keyed = true;
        return (K::WORD, value_len(s));
    }
    if let Some((kind, len)) = symbol(s) {
        match kind {
            K::EQ
            | K::EQ_EQ
            | K::NEQ
            | K::NEQ_EQ
            | K::LT
            | K::LT_EQ
            | K::GT
            | K::GT_EQ
            | K::NOT_LT
            | K::NOT_LT_EQ
            | K::NOT_GT
            | K::NOT_GT_EQ => state.value = true,
            K::L_BRACK => {
                state.lists += 1;
                state.value = true;
            }
            K::R_BRACK => state.lists = state.lists.saturating_sub(1),
            K::COMMA => state.value = state.lists > 0,
            K::R_PAREN => state.keyed = true,
            _ => {}
        }
        return (kind, len);
    }
    let len = word_len(s);
    let word = s.get(..len).unwrap_or(s);
    if keyed && FAMILIES.iter().any(|f| word.eq_ignore_ascii_case(f)) {
        state.value = true;
    } else {
        state.keyed = true;
        state.glued = true;
    }
    (K::WORD, len)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(source: &str) -> Vec<(K, &str)> {
        lex(source)
            .into_iter()
            .map(|l| {
                (
                    K::from_raw(l.kind),
                    source
                        .get(std::ops::Range::<usize>::from(l.range))
                        .unwrap_or(""),
                )
            })
            .filter(|(k, _)| *k != K::WHITESPACE)
            .collect()
    }

    #[test]
    fn values_and_keys_are_cut_by_context() {
        assert_eq!(
            kinds(r"a=b=c key/ /x/i count:n p IN [a:b, /y/]"),
            [
                (K::WORD, "a"),
                (K::EQ, "="),
                (K::WORD, "b=c"),
                (K::WORD, "key"),
                (K::SLASH, "/"),
                (K::REGEX_TOKEN, "/x/i"),
                (K::WORD, "count"),
                (K::COLON, ":"),
                (K::WORD, "n"),
                (K::WORD, "p"),
                (K::WORD, "IN"),
                (K::L_BRACK, "["),
                (K::WORD, "a:b"),
                (K::COMMA, ","),
                (K::REGEX_TOKEN, "/y/"),
                (K::R_BRACK, "]"),
            ]
        );
    }
}
