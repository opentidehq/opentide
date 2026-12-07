//! Kibana KQL's lexer: logos, with the words and quoted strings scanned by
//! a loop.

use crate::scan::{quote_end, word_end};
use crate::syntax::SyntaxKind;
use SyntaxKind as K;
use logos::Logos;
use opentide_parse::rowan;
use opentide_parse::{Grammar, Input, Lexeme, set_kind};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_tiled_rekinded, lexeme_span, tiled};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The lexer: the grammar's `word` is a run of characters other than
/// whitespace and `\():<>"{}`, or Kibana's escapes; whitespace includes NBSP.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Memo)]
enum Token {
    #[regex(r"[ \t\r\n\u{00A0}]+")]
    Whitespace,
    #[token("\"", quoted)]
    QuotedString,
    #[regex(
        r#"[^ \t\r\n\u{00A0}\\():<>"{}]|\\[\\():<>"*{}trn]|\\u[0-9a-fA-F]{4}|\\[aA][nN][dD]|\\[oO][rR]|\\[nN][oO][tT]"#,
        word
    )]
    Word,
    #[token(":")]
    Colon,
    #[token("<")]
    Lt,
    #[token("<=")]
    Lte,
    #[token(">")]
    Gt,
    #[token(">=")]
    Gte,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
}

/// What the quote scan remembers of the text it read (`scan::memo_ok`): as
/// counts of bytes left to the end, where a failed scan started and where it
/// stopped. A scan from a quote inside that range fails without reading, so an
/// unclosed quote is read once, never from each later one (#2711).
#[derive(Clone, Copy, Debug, Default)]
struct Memo {
    from: usize,
    stop: usize,
    /// The bytes the quote scans read, in all (the tests hold them to the proved bound).
    reads: usize,
}

/// The length of the word unit at the start of `rest` (one character, or
/// one of Kibana's escapes), or 0 when none starts there. The characters'
/// reading of what `scan::word_end` reads in bytes: the tests hold the two equal.
#[cfg(test)]
fn word_unit(rest: &str) -> usize {
    let mut chars = rest.chars();
    let Some(c) = chars.next() else { return 0 };
    if !matches!(
        c,
        ' ' | '\t' | '\r' | '\n' | '\u{a0}' | '\\' | '(' | ')' | ':' | '<' | '>' | '"' | '{' | '}'
    ) {
        return c.len_utf8();
    }
    if c != '\\' {
        return 0;
    }
    let after = chars.as_str();
    let Some(e) = after.chars().next() else {
        return 0;
    };
    if matches!(
        e,
        '\\' | '(' | ')' | ':' | '<' | '>' | '"' | '*' | '{' | '}' | 't' | 'r' | 'n'
    ) {
        return 1 + e.len_utf8();
    }
    let bytes = after.as_bytes();
    if e == 'u'
        && bytes
            .get(1..5)
            .is_some_and(|h| h.iter().all(u8::is_ascii_hexdigit))
    {
        return 6;
    }
    for word in ["and", "or", "not"] {
        if after
            .get(..word.len())
            .is_some_and(|w| w.eq_ignore_ascii_case(word))
        {
            return 1 + word.len();
        }
    }
    0
}

/// A word is a run of units. Scanned by a loop: a repeated regex group
/// makes logos recurse once per unit and overflows the stack on a long run
/// of escapes (`\:` x 3000). The scan is `scan::word_end`, proved to read at
/// most two bytes for each one it takes, and six more where it stops.
fn word(lex: &mut logos::Lexer<'_, Token>) {
    // The first unit is already matched; take the longest run after it.
    let m = lex.span().end;
    let (end, _) = word_end(lex.source(), m);
    lex.bump(end - m);
}

/// The rest of a quoted string after its `"`: any character but `"` and
/// `\\`, or `\\` and one character but a newline, then `"`. Unclosed, the
/// `"` alone is an error. Scanned by a loop for the reason of [`word`]: the
/// proved `scan::quote_end`, which reads an unclosed string's body once.
fn quoted(lex: &mut logos::Lexer<'_, Token>) -> bool {
    let m = lex.span().end;
    let scanned = quote_end(lex.source(), m, lex.extras.from, lex.extras.stop);
    debug_assert!(scanned.read <= lex.source().len());
    lex.extras.reads += scanned.read;
    lex.extras.from = scanned.from;
    lex.extras.stop = scanned.stop;
    match scanned.end {
        Some(end) => {
            lex.bump(end - m);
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

/// The kind of a token, or of logos's error, and its text. Claims nothing:
/// the kind does not move a lexeme's span.
#[verifier::external_body]
fn token_kind(token: Result<Token, ()>, text: &str) -> rowan::SyntaxKind {
    match token {
        Ok(Token::Whitespace) => K::Whitespace,
        Ok(Token::QuotedString) => K::QuotedString,
        Ok(Token::Word) => {
            if text.eq_ignore_ascii_case("or") {
                K::OrKw
            } else if text.eq_ignore_ascii_case("and") {
                K::AndKw
            } else if text.eq_ignore_ascii_case("not") {
                K::NotKw
            } else {
                K::Word
            }
        }
        Ok(Token::Colon) => K::Colon,
        Ok(Token::Lt) => K::Lt,
        Ok(Token::Lte) => K::Lte,
        Ok(Token::Gt) => K::Gt,
        Ok(Token::Gte) => K::Gte,
        Ok(Token::LParen) => K::LParen,
        Ok(Token::RParen) => K::RParen,
        Ok(Token::LBrace) => K::LBrace,
        Ok(Token::RBrace) => K::RBrace,
        Err(()) => K::ErrorToken,
    }
    .raw()
}

/// [`K::Word`] for a keyword candidate that ends the query or sits directly
/// before `)` or `}`: Kibana reads it as value text. Claims nothing: the kind
/// does not move a lexeme's span.
#[verifier::external_body]
fn masked(source: &str, l: &Lexeme) -> Option<rowan::SyntaxKind> {
    let keyword = [K::OrKw, K::AndKw, K::NotKw].map(K::raw).contains(&l.kind);
    let next = source.as_bytes().get(usize::from(l.range.end())).copied();
    (keyword && matches!(next, None | Some(b')' | b'}'))).then(|| K::Word.raw())
}

/// Lexes `source`. A word spelled `or`, `and` or `not` (any case) becomes
/// a keyword candidate, which the parser reads as a word where Kibana's
/// grammar has no keyword. With `mask`, one that ends the query or sits
/// directly before `)` or `}` stays a word: Kibana reads it as value text.
/// The lexemes tile `source` (`tiled`): the mask changes kinds alone.
pub(crate) fn lex(source: &str, mask: bool) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
{
    let mut lexemes = opentide_parse::lex::<Token>(source, token_kind);
    if mask {
        let ghost lexed = lexemes@;
        let n = lexemes.len();
        let mut i = 0;
        while i < n
            invariant
                n == lexed.len(),
                lexemes@.len() == n,
                i <= n,
                forall|k: int|
                    0 <= k < n ==> lexeme_span(#[trigger] lexemes@[k]) == lexeme_span(lexed[k]),
            decreases n - i,
        {
            if let Some(kind) = masked(source, &lexemes[i]) {
                set_kind(&mut lexemes, i, kind);
            }
            i += 1;
        }
        proof {
            lemma_tiled_rekinded(lexed, lexemes@, source.spec_bytes());
        };
    }
    lexemes
}

/// The parser's input: `source`'s lexemes ([`lex`]), which tile it.
pub(crate) fn input(source: &str, mask: bool, grammar: Grammar) -> Input<'_> {
    Input::new(source, lex(source, mask), grammar)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(source: &str) -> Vec<(SyntaxKind, &str)> {
        lex(source, true)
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
    fn words_escapes_and_errors() {
        assert_eq!(
            kinds(r#"a\:b <= "x\"y" ab\u12 or"#),
            vec![
                (K::Word, r"a\:b"),
                (K::Whitespace, " "),
                (K::Lte, "<="),
                (K::Whitespace, " "),
                (K::QuotedString, r#""x\"y""#),
                (K::Whitespace, " "),
                (K::Word, "ab"),
                (K::ErrorToken, r"\"),
                (K::Word, "u12"),
                (K::Whitespace, " "),
                (K::Word, "or"),
            ]
        );
        assert_eq!(kinds(r"\not"), vec![(K::Word, r"\not")]);
        assert_eq!(kinds("a or b")[2].0, K::OrKw);
        assert_eq!(kinds("\"abc")[0].0, K::ErrorToken);
    }

    #[test]
    fn a_keyword_before_a_closer_or_the_end_is_masked_only_when_asked() {
        let masked = |s: &str, mask: bool| SyntaxKind::from_raw(lex(s, mask)[4].kind);
        assert_eq!(masked("f:a or", true), K::Word);
        assert_eq!(masked("f:a or", false), K::OrKw);
        assert_eq!(masked("f:a or)", true), K::Word);
        assert_eq!(masked("f:a or ", true), K::OrKw);
    }

    /// The end of the run of word units from `m`, by characters.
    fn word_end_by_chars(text: &str, m: usize) -> usize {
        let mut end = m;
        loop {
            let n = word_unit(text.get(end..).unwrap_or_default());
            if n == 0 {
                return end;
            }
            end += n;
        }
    }

    /// Every string of up to five of these characters, with each of its char
    /// boundaries as a start.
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
    fn the_byte_scan_of_a_word_takes_what_the_character_scan_took() {
        let alphabet = [
            "a", "\\", "u", "1", "n", "o", "t", "N", "d", ":", "é", "\u{a0}", " ", "\"", "*", "(",
        ];
        for text in small_strings(&alphabet, 5) {
            for m in (0..=text.len()).filter(|m| text.is_char_boundary(*m)) {
                let (end, _) = crate::scan::word_end(&text, m);
                assert_eq!(end, word_end_by_chars(&text, m), "{text:?} from {m}");
            }
        }
    }

    /// The scan of a quoted string's body from `m` with no memo.
    fn quote_end_plain(text: &str, m: usize) -> Option<usize> {
        let mut chars = text.get(m..).unwrap_or_default().char_indices();
        while let Some((i, c)) = chars.next() {
            match c {
                '"' => return Some(m + i + 1),
                '\\' => match chars.next() {
                    Some((_, '\n')) | None => return None,
                    Some(_) => {}
                },
                _ => {}
            }
        }
        None
    }

    #[test]
    fn the_memo_answers_as_the_scan_without_it_does() {
        let alphabet = ["\"", "\\", "\n", "a", "é"];
        for text in small_strings(&alphabet, 7) {
            // A lexer that scans from each quote in turn, with one memo.
            let (mut from, mut stop) = (0, 0);
            for m in (1..=text.len()).filter(|m| text.as_bytes()[m - 1] == b'"') {
                let scanned = crate::scan::quote_end(&text, m, from, stop);
                (from, stop) = (scanned.from, scanned.stop);
                assert_eq!(scanned.end, quote_end_plain(&text, m), "{text:?} from {m}");
            }
        }
    }

    /// The quote scans' reads over a whole lex of `source`: at most one per byte.
    fn assert_bounded_quote_reads(source: &str) {
        let mut lexer = Token::lexer(source);
        while lexer.next().is_some() {}
        assert!(
            lexer.extras.reads <= source.len(),
            "{} reads of {source:?}",
            lexer.extras.reads
        );
    }

    #[test]
    fn the_quote_scans_count_the_bytes_they_read() {
        let mut lexer = Token::lexer("\"abc\"");
        while lexer.next().is_some() {}
        assert!(
            lexer.extras.reads > 0,
            "a quoted string is read, not skipped"
        );
        // The reads add up over the quotes of one text.
        let mut twice = Token::lexer("\"abc\" \"abc\"");
        while twice.next().is_some() {}
        assert!(twice.extras.reads > lexer.extras.reads);
    }

    #[test]
    fn the_quote_scans_read_each_byte_once_in_all() {
        let alphabet = ["\"", "\\", "\n", "a", "é", " ", "\\\""];
        for text in small_strings(&alphabet, 7) {
            assert_bounded_quote_reads(&text);
        }
    }

    #[test]
    fn hostile_queries_lex_in_linear_time() {
        let n = 300_000;
        for source in [
            "\"".repeat(n),
            format!("\"{}", "\\\"".repeat(n)),
            format!("\"{}", "\\\n\"".repeat(n)),
            "\\:".repeat(n),
            "a\\u12 ".repeat(n),
            format!("{}\"", "x".repeat(n)),
            "\\and".repeat(n),
        ] {
            assert_bounded_quote_reads(&source);
            let lexemes = lex(&source, true);
            let last = lexemes.last().map(|l| usize::from(l.range.end()));
            assert_eq!(last, Some(source.len()));
        }
    }
}
