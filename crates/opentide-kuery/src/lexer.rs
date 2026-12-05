//! Kibana KQL's lexer: logos, with the words and quoted strings scanned by
//! a loop.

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

/// The length of the word unit at the start of `rest` (one character, or
/// one of Kibana's escapes), or 0 when none starts there.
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
/// of escapes (`\:` x 3000).
fn word(lex: &mut logos::Lexer<'_, Token>) {
    // The first unit is already matched; take the longest run after it.
    let mut taken = 0;
    loop {
        // `taken` adds up whole units: characters, or escapes of them.
        let n = word_unit(crate::cut(lex.remainder(), taken, lex.remainder().len()));
        if n == 0 {
            break;
        }
        taken += n;
    }
    lex.bump(taken);
}

/// The rest of a quoted string after its `"`: any character but `"` and
/// `\\`, or `\\` and one character but a newline, then `"`. Unclosed, the
/// `"` alone is an error. Scanned by a loop for the reason of [`word`].
fn quoted(lex: &mut logos::Lexer<'_, Token>) -> bool {
    let mut chars = lex.remainder().char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '"' => {
                lex.bump(i + 1);
                return true;
            }
            '\\' => match chars.next() {
                Some((_, '\n')) | None => return false,
                Some(_) => {}
            },
            _ => {}
        }
    }
    false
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
}
