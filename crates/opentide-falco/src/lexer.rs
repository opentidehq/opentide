//! Falco's lexer, on logos. It is context free: libsinsp and tree-sitter lex a
//! condition by what the grammar expects next (`<5` is an operator and a value
//! after a field, one word in a value), so the lexer cuts the source into
//! small pieces and the parser glues the ones that make a bare string or a
//! field argument.

use crate::syntax::SyntaxKind;
use SyntaxKind as K;
use logos::Logos;
use opentide_parse::Lexeme;
use std::cell::Cell;

/// The transformers libsinsp lexes together with their `(`.
const TRANSFORMERS: [&str; 9] = [
    "tolower", "toupper", "b64", "basename", "len", "join", "concat", "getopt", "val",
];

/// The lexer. Whitespace is the grammar's `extras`: the blanks libsinsp
/// reads, plus the form feed.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Token {
    #[regex(r"[ \t\r\n\x0c\x08]+")]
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
    #[regex("[^ \t\r\n\x0c\x08\"'()\\[\\],=A-Za-z0-9]")]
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

thread_local! {
    /// Per delimiter (`"`, `'`), the bytes left after the opening quote of the
    /// last scan that found no closing quote. Lengths to the end, because
    /// opentide-parse restarts logos on the rest of the text after an error:
    /// the offset of a fresh lexer is not the source's.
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

/// The rest of a quoted string after its opening `delimiter`: a delimiter
/// closes it unless a backslash comes right before it (libsinsp's `prev`,
/// which starts as a backslash, so `""` is a string and `"\"` is not).
/// Scanned by a loop for the reason of [`word`]. Unclosed, the quote alone is
/// an error.
///
/// Whether a delimiter closes depends on the byte before it alone, and a
/// scan starts right after a delimiter, which is no backslash: a scan from a
/// delimiter inside a failed scan's range sees the same bytes with the same
/// `prev`, and fails too. So a failure is remembered, and `"\"\"\"…`
/// without a closing quote, an error at each quote, is read once rather than
/// once per quote.
fn quoted(lex: &mut logos::Lexer<'_, Token>, delimiter: u8) -> bool {
    let rest = lex.remainder().as_bytes();
    let slot = usize::from(delimiter == b'\'');
    if rest.len() <= UNCLOSED.with(Cell::get)[slot] {
        return false;
    }
    let mut prev = delimiter;
    for (i, &b) in rest.iter().enumerate() {
        if b == delimiter && prev != b'\\' {
            SCANNED.with(|n| n.set(n.get() + i + 1));
            lex.bump(i + 1);
            return true;
        }
        prev = b;
    }
    SCANNED.with(|n| n.set(n.get() + rest.len()));
    UNCLOSED.with(|u| {
        let mut all = u.get();
        all[slot] = rest.len();
        u.set(all);
    });
    false
}

/// Lexes `source`.
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    UNCLOSED.with(|u| u.set([0; 2]));
    split_glued_transformers(opentide_parse::lex::<Token>(source, |token, text| {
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
    }))
}

/// A transformer's name that touches a character of a bare string (`{val(`,
/// `5len(`) is the end of that string and a `(`: the grammar's bare string
/// stops at `(`, and a transformer's name starts a token.
fn split_glued_transformers(lexemes: Vec<Lexeme>) -> Vec<Lexeme> {
    let glues = |kind: rowan::SyntaxKind| {
        [K::Other, K::Number, K::LBracket, K::RBracket]
            .map(K::raw)
            .contains(&kind)
    };
    let mut out: Vec<Lexeme> = Vec::with_capacity(lexemes.len());
    for l in lexemes {
        let touching = out
            .last()
            .is_some_and(|prev| prev.range.end() == l.range.start() && glues(prev.kind));
        if l.kind == K::TransformerName.raw() && touching {
            let paren = l.range.end() - rowan::TextSize::from(1);
            out.push(Lexeme {
                kind: K::Identifier.raw(),
                range: rowan::TextRange::new(l.range.start(), paren),
            });
            out.push(Lexeme {
                kind: K::LParen.raw(),
                range: rowan::TextRange::new(paren, l.range.end()),
            });
        } else {
            out.push(l);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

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
