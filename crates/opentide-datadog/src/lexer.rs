//! The lexer: a logos token type over the whole text, with no modes.
//!
//! The search syntax glues a term out of whatever touches (`web-*`, `waiting\ un*`,
//! `system:serviceaccount:x` in a value), so the lexer cuts small pieces and the parser glues
//! the ones that touch. A word is a run of the characters a term may hold: not whitespace, not
//! ``( ) [ ] { } " : \ ! ~ ^ < > * ? ,``, and not starting with `- + =` (VRL's `TERM_START_CHAR`
//! and `TERM_CHAR`, with `*`, `?`, `:` and `,` cut out as tokens of their own).
//!
//! Phrases and escapes are scanned by callbacks, never by a repeated regex group: a logos regex
//! that repeats a group recurses once per repetition, and every token class must hold a
//! million characters on a 1 MB stack (`tests/parser_depth.rs`).

use crate::scan::{escape_end, phrase_end, word_end};
use crate::syntax::SyntaxKind as K;
use logos::Logos;
use opentide_parse::rowan;
use opentide_parse::{Grammar, Input, Lexeme};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The pieces of a query.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Piece {
    /// VRL's `WHITESPACE`: space, tab, carriage return, line feed (ASCII bytes only, so the
    /// repetition is a byte loop).
    #[regex(r"[ \t\r\n]+")]
    Whitespace,
    /// A word's first character; [`word`] scans the rest. A repeated class of multi-byte
    /// characters recursed once per character in logos and overflowed a 1 MB stack.
    #[regex(r#"[^ \t\r\n()\[\]{}":\\!~^<>*?,=+\-]"#, word)]
    Word,
    #[token("\\", escape)]
    Escape,
    /// `true` when the closing quote was found.
    #[token("\"", phrase)]
    Phrase(bool),
    #[token("*")]
    Star,
    #[token("?")]
    Question,
    #[token(":")]
    Colon,
    #[token(",")]
    Comma,
    #[token("-")]
    Minus,
    #[token("+")]
    Plus,
    #[token("=")]
    Eq,
    #[token("!")]
    Bang,
    #[token("~")]
    Tilde,
    #[token("^")]
    Caret,
    #[token("<")]
    Lt,
    #[token("<=")]
    LtEq,
    #[token(">")]
    Gt,
    #[token(">=")]
    GtEq,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBrack,
    #[token("]")]
    RBrack,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
}

/// The rest of a word after its first character: every character up to whitespace or a
/// character a term cannot hold unescaped. The scan is `scan::word_end`, proved to read at
/// most the bytes it takes and one more.
fn word(lex: &mut logos::Lexer<'_, Piece>) {
    let m = lex.span().end;
    let (end, _) = word_end(lex.source(), m);
    lex.bump(end - m);
}

/// A backslash takes the one character after it, whatever it is (a space, a line break, a
/// quote). A backslash at the end of the text takes nothing: an error.
fn escape(lex: &mut logos::Lexer<'_, Piece>) -> bool {
    let m = lex.span().end;
    match escape_end(lex.source(), m).0 {
        Some(end) => {
            lex.bump(end - m);
            true
        }
        None => false,
    }
}

/// The rest of a phrase after its opening quote: a backslash escapes the character after it.
/// With no closing quote the phrase runs to the end of the text, so an unclosed quote is read
/// once, never rescanned from each later quote. The scan is `scan::phrase_end`, proved.
fn phrase(lex: &mut logos::Lexer<'_, Piece>) -> bool {
    let m = lex.span().end;
    let (closed, end, _) = phrase_end(lex.source(), m);
    lex.bump(end - m);
    closed
}

/// The kind of a piece, or of logos's error. Claims nothing: the kind does
/// not move a lexeme's span.
#[verus_verify(external_body)]
fn piece_kind(piece: Result<Piece, ()>) -> rowan::SyntaxKind {
    match piece {
        Ok(Piece::Whitespace) => K::WHITESPACE,
        Ok(Piece::Word) => K::WORD,
        Ok(Piece::Escape) => K::ESCAPE,
        Ok(Piece::Phrase(true)) => K::PHRASE_TOKEN,
        Ok(Piece::Phrase(false)) => K::UNCLOSED_PHRASE,
        Ok(Piece::Star) => K::STAR,
        Ok(Piece::Question) => K::QUESTION,
        Ok(Piece::Colon) => K::COLON,
        Ok(Piece::Comma) => K::COMMA,
        Ok(Piece::Minus) => K::MINUS,
        Ok(Piece::Plus) => K::PLUS,
        Ok(Piece::Eq) => K::EQ,
        Ok(Piece::Bang) => K::BANG,
        Ok(Piece::Tilde) => K::TILDE,
        Ok(Piece::Caret) => K::CARET,
        Ok(Piece::Lt) => K::LT,
        Ok(Piece::LtEq) => K::LT_EQ,
        Ok(Piece::Gt) => K::GT,
        Ok(Piece::GtEq) => K::GT_EQ,
        Ok(Piece::LParen) => K::L_PAREN,
        Ok(Piece::RParen) => K::R_PAREN,
        Ok(Piece::LBrack) => K::L_BRACK,
        Ok(Piece::RBrack) => K::R_BRACK,
        Ok(Piece::LBrace) => K::L_BRACE,
        Ok(Piece::RBrace) => K::R_BRACE,
        Err(()) => K::ERROR_TOKEN,
    }
    .raw()
}

/// The kind of a byte order mark at the start: whitespace.
#[verus_verify(external_body)]
fn blank() -> rowan::SyntaxKind {
    K::WHITESPACE.raw()
}

/// Lexes `source` into lexemes that tile it (`tiled`). A byte-order mark at the start is
/// whitespace, as an editor shows the text; anywhere else it is a term's character.
#[verus_spec(r => ensures opentide_parse::tiled(r@, source.spec_bytes()))]
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    opentide_parse::lex_bom::<Piece>(source, blank(), |piece, _text| piece_kind(piece))
}

/// The parser's input: `source`'s lexemes, which tile it.
#[verus_verify]
pub(crate) fn input(source: &str, grammar: Grammar) -> Input<'_> {
    Input::new(source, lex(source), grammar)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The logos piece, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExPiece(Piece);

} // verus!

/// Whether `text` is a number as VRL reads one (`-?\d+(\.\d+)?(E-?\d+(\.\d+)?)?`), optionally
/// followed by a duration unit (`100ms`, `5m`, `2days`). The sign is the lexer's `-` token, so
/// a word never starts with one; an exponent's sign is inside the word (`1E-5`).
pub(crate) fn is_number(text: &str) -> bool {
    /// The duration units of the search syntax, longest first where one is a prefix of another.
    const UNITS: [&str; 12] = [
        "days", "day", "min", "ms", "ns", "us", "µs", "s", "m", "h", "d", "w",
    ];
    fn digits(s: &[u8], mut i: usize) -> Option<usize> {
        let start = i;
        while s.get(i).is_some_and(u8::is_ascii_digit) {
            i += 1;
        }
        (i > start).then_some(i)
    }
    /// `\d+(\.\d+)?` from `i`: where it ends.
    fn decimal(s: &[u8], i: usize) -> Option<usize> {
        let i = digits(s, i)?;
        if s.get(i) == Some(&b'.') {
            return digits(s, i + 1);
        }
        Some(i)
    }
    let s = text.as_bytes();
    let Some(mut i) = decimal(s, 0) else {
        return false;
    };
    if s.get(i) == Some(&b'E') {
        let sign = usize::from(s.get(i + 1) == Some(&b'-'));
        if let Some(end) = decimal(s, i + 1 + sign) {
            i = end;
        }
    }
    let rest = text.get(i..).unwrap_or("");
    rest.is_empty() || UNITS.contains(&rest)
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
        let mut out = Vec::new();
        let shift = rowan::TextSize::from(u32::try_from(bom).unwrap_or(0));
        if bom > 0 {
            out.push(Lexeme {
                kind: K::WHITESPACE.raw(),
                range: rowan::TextRange::up_to(shift),
            });
        }
        let rest = source.get(bom..).unwrap_or("");
        out.extend(pieces_as_before(rest).into_iter().map(|l| Lexeme {
            kind: l.kind,
            range: l.range + shift,
        }));
        out
    }

    fn pieces_as_before(source: &str) -> Vec<Lexeme> {
        opentide_parse::lex::<Piece>(source, |piece, _| {
            match piece {
                Ok(Piece::Whitespace) => K::WHITESPACE,
                Ok(Piece::Word) => K::WORD,
                Ok(Piece::Escape) => K::ESCAPE,
                Ok(Piece::Phrase(true)) => K::PHRASE_TOKEN,
                Ok(Piece::Phrase(false)) => K::UNCLOSED_PHRASE,
                Ok(Piece::Star) => K::STAR,
                Ok(Piece::Question) => K::QUESTION,
                Ok(Piece::Colon) => K::COLON,
                Ok(Piece::Comma) => K::COMMA,
                Ok(Piece::Minus) => K::MINUS,
                Ok(Piece::Plus) => K::PLUS,
                Ok(Piece::Eq) => K::EQ,
                Ok(Piece::Bang) => K::BANG,
                Ok(Piece::Tilde) => K::TILDE,
                Ok(Piece::Caret) => K::CARET,
                Ok(Piece::Lt) => K::LT,
                Ok(Piece::LtEq) => K::LT_EQ,
                Ok(Piece::Gt) => K::GT,
                Ok(Piece::GtEq) => K::GT_EQ,
                Ok(Piece::LParen) => K::L_PAREN,
                Ok(Piece::RParen) => K::R_PAREN,
                Ok(Piece::LBrack) => K::L_BRACK,
                Ok(Piece::RBrack) => K::R_BRACK,
                Ok(Piece::LBrace) => K::L_BRACE,
                Ok(Piece::RBrace) => K::R_BRACE,
                Err(()) => K::ERROR_TOKEN,
            }
            .raw()
        })
    }

    #[test]
    fn a_byte_order_mark_lexes_as_before() {
        let texts = [
            "",
            "\u{feff}",
            "\u{feff}\u{feff}",
            "\u{feff}a",
            "\u{feff} a:b",
            "\u{feff}\"x y\" z",
            "\u{feff}\"open",
            "\u{feff}\\",
            "\u{feff}é @😀:[é TO 😀] #é😀 *:é😀",
            "x\u{feff}:b",
            "\u{feff}\u{1}\u{2}a",
            "\u{feff}-a +b =c",
            "\u{feff}web-* waiting\\ un*",
            "\u{feff}?a",
            "\u{feff}~a",
            "\u{feff}^2",
            "\u{feff},a",
            "\u{feff}<1",
            "\u{feff}<=1",
            "\u{feff}>1",
            "\u{feff}>=1",
            "\u{feff}!a",
            "\u{feff}(a)",
            "\u{feff})",
            "\u{feff}{a}",
            "\u{feff}}",
            "\u{feff}[a TO b]",
            "\u{feff}:a",
            "\u{feff}*",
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

    fn kinds(source: &str) -> Vec<(K, &str)> {
        lex(source)
            .into_iter()
            .map(|l| {
                let range = std::ops::Range::<usize>::from(l.range);
                (K::from_raw(l.kind), source.get(range).unwrap())
            })
            .collect()
    }

    #[test]
    fn a_term_holds_inner_signs_and_slashes() {
        assert_eq!(kinds("web-api+x=1/a.b"), vec![(K::WORD, "web-api+x=1/a.b")]);
        assert_eq!(kinds("-a"), vec![(K::MINUS, "-"), (K::WORD, "a")]);
    }

    #[test]
    fn wildcards_escapes_and_colons_are_pieces() {
        assert_eq!(
            kinds(r"waiting\ un*"),
            vec![
                (K::WORD, "waiting"),
                (K::ESCAPE, r"\ "),
                (K::WORD, "un"),
                (K::STAR, "*")
            ]
        );
        assert_eq!(
            kinds("a:b:c"),
            vec![
                (K::WORD, "a"),
                (K::COLON, ":"),
                (K::WORD, "b"),
                (K::COLON, ":"),
                (K::WORD, "c")
            ]
        );
    }

    #[test]
    fn an_escape_takes_exactly_the_character_after_its_backslash_wherever_it_stands() {
        // At the start of the text and after a longer prefix, with a one-byte and a
        // multi-byte character: the bump is the escape's length, not a quotient of offsets.
        assert_eq!(kinds(r"\:"), vec![(K::ESCAPE, r"\:")]);
        assert_eq!(kinds("xx\\é"), vec![(K::WORD, "xx"), (K::ESCAPE, "\\é")]);
    }

    #[test]
    fn phrases_escape_quotes_and_run_to_the_end_unclosed() {
        assert_eq!(kinds(r#""a \" b""#), vec![(K::PHRASE_TOKEN, r#""a \" b""#)]);
        assert_eq!(kinds(r#""a b"#), vec![(K::UNCLOSED_PHRASE, r#""a b"#)]);
        assert_eq!(kinds("\"é\\é\""), vec![(K::PHRASE_TOKEN, "\"é\\é\"")]);
    }

    #[test]
    fn a_trailing_backslash_is_an_error() {
        assert_eq!(kinds("a\\"), vec![(K::WORD, "a"), (K::ERROR_TOKEN, "\\")]);
    }

    #[test]
    fn comparison_operators_take_the_longest_match() {
        assert_eq!(kinds(">=1"), vec![(K::GT_EQ, ">="), (K::WORD, "1")]);
    }

    #[test]
    fn numbers_take_exponents_and_duration_units() {
        for yes in [
            "1", "1.5", "1E5", "1E-5", "100ms", "2days", "3µs", "5m", "1.5E-2.5",
        ] {
            assert!(is_number(yes), "{yes}");
        }
        for no in ["", "a1", "1.", "1x", "1E", ".5", "1e5", "10.0.0.0/8"] {
            assert!(!is_number(no), "{no}");
        }
    }

    /// Every string of up to `max` of these characters.
    fn small_strings(alphabet: &[&str], max: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..max {
            layer = layer
                .iter()
                .flat_map(|s| alphabet.iter().map(move |a| format!("{s}{a}")))
                .collect();
            all.extend(layer.iter().cloned());
        }
        all
    }

    #[test]
    fn the_byte_scans_take_what_the_character_scans_took() {
        let alphabet = ["a", "\\", "\"", " ", ":", "*", "é", "\u{3000}", "("];
        for text in small_strings(&alphabet, 6) {
            for m in (0..=text.len()).filter(|m| text.is_char_boundary(*m)) {
                let rest = text.get(m..).unwrap_or_default();
                // A word: up to the first character a term cannot hold.
                let stop = rest
                    .find(|c: char| " \t\r\n()[]{}\":\\!~^<>*?,".contains(c))
                    .unwrap_or(rest.len());
                assert_eq!(word_end(&text, m).0, m + stop, "{text:?} word from {m}");
                // The character after a backslash.
                let escaped = rest.chars().next().map(|c| m + c.len_utf8());
                assert_eq!(escape_end(&text, m).0, escaped, "{text:?} escape from {m}");
                // A phrase: to the closing quote, a backslash taking a character.
                let mut chars = rest.char_indices();
                let mut phrase = (false, text.len());
                while let Some((i, c)) = chars.next() {
                    if c == '"' {
                        phrase = (true, m + i + 1);
                        break;
                    }
                    if c == '\\' {
                        chars.next();
                    }
                }
                let (closed, end, _) = phrase_end(&text, m);
                assert_eq!((closed, end), phrase, "{text:?} phrase from {m}");
            }
        }
    }

    #[test]
    fn a_byte_order_mark_is_one_blank_token() {
        assert_eq!(
            kinds("\u{feff}a"),
            vec![(K::WHITESPACE, "\u{feff}"), (K::WORD, "a")]
        );
        assert_eq!(kinds("a\u{feff}"), vec![(K::WORD, "a\u{feff}")]);
    }

    #[test]
    fn hostile_queries_lex_in_linear_time() {
        let n = 300_000;
        for source in [
            "\"".repeat(n),
            format!("\"{}", "\\\"".repeat(n)),
            "\\:".repeat(n),
            format!("{}\\", "x".repeat(n)),
            "a\\ ".repeat(n),
            "\u{feff}".repeat(n),
        ] {
            let lexemes = lex(&source);
            let last = lexemes.last().map(|l| usize::from(l.range.end()));
            assert_eq!(last, Some(source.len()));
        }
    }
}
