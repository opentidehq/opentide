//! Kibana KQL's lexer: logos, with the words and quoted strings scanned by
//! a loop.

use crate::scan::{Memo, quote_scan, word_scan};
use crate::syntax::SyntaxKind;
use SyntaxKind as K;
use logos::Logos;
use opentide_parse::rowan;
use opentide_parse::{Grammar, Input, Lexeme, lexeme_bounds, set_kind};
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
/// of escapes (`\:` x 3000). The scan is `scan::word_scan`, proved to read at
/// most two bytes for each one it takes, and six more where it stops.
fn word(lex: &mut logos::Lexer<'_, Token>) {
    // The first unit is already matched; take the longest run after it.
    let m = lex.span().end;
    let end = word_scan(lex.source(), m, &mut lex.extras);
    lex.bump(end - m);
}

/// The rest of a quoted string after its `"`: any character but `"` and
/// `\\`, or `\\` and one character but a newline, then `"`. Unclosed, the
/// `"` alone is an error. Scanned by a loop for the reason of [`word`]: the
/// toolkit's quote scanner under Kibana's rule (`scan::quote_scan`), which
/// reads an unclosed string's body once.
fn quoted(lex: &mut logos::Lexer<'_, Token>) -> bool {
    let start = lex.span().start;
    match quote_scan(lex.source(), start, &mut lex.extras) {
        Some(end) => {
            lex.bump(end - lex.span().end);
            true
        }
        None => false,
    }
}

/// The kind of a token, or of logos's error, and its text. Claims nothing:
/// the kind does not move a lexeme's span.
#[verus_verify(external_body)]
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
/// before `)`, `}`, `:`, `<` or `>`: Kibana's keywords take white space after
/// them, so it reads `not:a` as a search of a field named `not` (#4789).
/// Claims nothing: the kind does not move a lexeme's span.
#[verus_verify(external_body)]
fn masked(source: &str, l: &Lexeme) -> Option<rowan::SyntaxKind> {
    let keyword = [K::OrKw, K::AndKw, K::NotKw].map(K::raw).contains(&l.kind);
    let next = source.as_bytes().get(usize::from(l.range.end())).copied();
    (keyword && matches!(next, None | Some(b')' | b'}' | b':' | b'<' | b'>')))
        .then(|| K::Word.raw())
}

/// Lexes `source`. A word spelled `or`, `and` or `not` (any case) becomes
/// a keyword candidate, which the parser reads as a word where Kibana's
/// grammar has no keyword. With `mask`, one that ends the query or sits
/// directly before a closer, `:` or a range operator stays a word, as in
/// Kibana ([`masked`]).
/// The lexemes tile `source` (`tiled`): the mask changes kinds alone.
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub(crate) fn lex(source: &str, mask: bool) -> Vec<Lexeme> {
    let mut lexemes = opentide_parse::lex::<Token>(source, token_kind);
    if mask {
        proof_decl! { let ghost lexed = lexemes@; }
        let n = lexemes.len();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == lexed.len(),
                lexemes@.len() == n,
                i <= n,
                forall|k: int|
                    0 <= k < n ==> lexeme_span(#[trigger] lexemes@[k]) == lexeme_span(lexed[k]),
            decreases n - i,
        ))]
        while i < n {
            if let Some(kind) = masked(source, &lexemes[i]) {
                set_kind(&mut lexemes, i, kind);
            }
            i += 1;
        }
        proof! {
            lemma_tiled_rekinded(lexed, lexemes@, source.spec_bytes());
        };
    }
    lexemes
}

/// The parser's input: `source`'s lexemes ([`lex`]), which tile it.
#[verus_verify]
pub(crate) fn input(source: &str, mask: bool, grammar: Grammar) -> Input<'_> {
    Input::new(source, lex(source, mask), grammar)
}

/// Where the first quote the lexer left unclosed starts, among `lexemes` of
/// `source`: `Some(i)` exactly when lexeme `k` is one (`unclosed_at`), starts
/// at `i`, and no lexeme before it is one. It reads the lexer's lexemes, where
/// the check re-scanned the text, so it cannot disagree with the lexer (#2910).
#[verus_spec(r =>
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        r is None ==> forall|k: int| !#[trigger] unclosed_at(lexemes@, source.spec_bytes(), k),
        r matches Some(i) ==> exists|k: int|
            #[trigger] unclosed_at(lexemes@, source.spec_bytes(), k) && lexeme_span(lexemes@[k]).0
                == i && forall|j: int| 0 <= j < k ==> !unclosed_at(lexemes@, source.spec_bytes(), j),
)]
pub(crate) fn first_unclosed(source: &str, lexemes: &[Lexeme]) -> Option<usize> {
    let b = source.as_bytes();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == source.spec_bytes(),
            tiled(lexemes@, b@),
            0 <= k <= lexemes@.len(),
            forall|j: int| 0 <= j < k ==> !#[trigger] unclosed_at(lexemes@, b@, j),
        decreases lexemes@.len() - k,
    ))]
    while k < lexemes.len() {
        let (start, end) = lexeme_bounds(&lexemes[k]);
        if start < b.len() && end == start + 1 && b[start] == b'"' {
            proof! {
                assert(unclosed_at(lexemes@, b@, k as int));
            }
            return Some(start);
        }
        k += 1;
    }
    None
}

/// Where the first quote the lexer leaves unclosed in `source` starts
/// ([`first_unclosed`] over [`lex`]'s lexemes).
#[verus_verify]
pub(crate) fn unclosed_quote(source: &str) -> Option<usize> {
    let lexemes = lex(source, false);
    first_unclosed(source, &lexemes)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The logos token, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExToken(Token);

/// Lexeme `k` of `lexemes` is a quote the lexer left unclosed: a `"` alone.
/// The lexer's `"` token is the quote scan's (`scan::quote_scan`): a string
/// it closes is `"…"`, two bytes at least, and one it does not close is logos's
/// error over the `"` alone (trusted, docs/internal/proofs.md).
pub open spec fn unclosed_at(lexemes: Seq<Lexeme>, b: Seq<u8>, k: int) -> bool {
    let (start, end) = lexeme_span(lexemes[k]);
    &&& 0 <= k < lexemes.len()
    &&& 0 <= start < b.len()
    &&& end == start + 1
    &&& b[start] == 0x22u8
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
                let end = crate::scan::word_end(&text, m);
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
                // A `\` takes any byte, a line feed too (#3204).
                '\\' => {
                    chars.next()?;
                }
                _ => {}
            }
        }
        None
    }

    #[test]
    fn the_memo_answers_as_the_scan_without_it_does() {
        let alphabet = ["\"", "\\", "\n", "a", "é"];
        for text in small_strings(&alphabet, 7) {
            // A lexer that scans from each quote it reaches, with one memo,
            // going on after each string it closes.
            let mut memo = Memo::default();
            let mut last = 0;
            for start in (0..text.len()).filter(|i| text.as_bytes()[*i] == b'"') {
                if start < last {
                    continue;
                }
                let end = quote_scan(&text, start, &mut memo);
                assert_eq!(
                    end,
                    quote_end_plain(&text, start + 1),
                    "{text:?} from {start}"
                );
                last = end.unwrap_or(start + 1);
            }
        }
    }

    /// The scan the check ran before it read the lexer's lexemes: the offset
    /// of an opening `"` with no closing quote.
    fn unclosed_quote_as_before(source: &str) -> Option<usize> {
        let bytes = source.as_bytes();
        let mut open: Option<usize> = None;
        let mut i = 0;
        while i < bytes.len() {
            match bytes[i] {
                b'\\' => i += 1,
                b'"' => open = if open.is_some() { None } else { Some(i) },
                _ => {}
            }
            i += 1;
        }
        open
    }

    #[test]
    fn the_unclosed_quote_is_the_one_the_old_scan_found() {
        let alphabet = ["\"", "\\", "\n", "a", "é", " ", ":", "\\\""];
        for text in small_strings(&alphabet, 6) {
            assert_eq!(
                unclosed_quote(&text),
                unclosed_quote_as_before(&text),
                "{text:?}"
            );
        }
        assert_eq!(unclosed_quote("a:\"x\\\ny\""), None);
        assert_eq!(unclosed_quote("a:\"x\" b:\"y"), Some(8));
        assert_eq!(unclosed_quote("a:\"x\\\"\""), None);
    }

    /// The quote scans' reads over a whole lex of `source`: at most one per byte.
    fn assert_bounded_quote_reads(source: &str) {
        let mut lexer = Token::lexer(source);
        while lexer.next().is_some() {}
        assert!(
            lexer.extras.quote.spans() <= source.len(),
            "{} reads of {source:?}",
            lexer.extras.quote.spans()
        );
    }

    #[test]
    fn the_quote_scans_count_the_bytes_they_read() {
        let mut lexer = Token::lexer("\"abc\"");
        while lexer.next().is_some() {}
        assert!(
            lexer.extras.quote.spans() > 0,
            "a quoted string is read, not skipped"
        );
        // The reads add up over the quotes of one text.
        let mut twice = Token::lexer("\"abc\" \"abc\"");
        while twice.next().is_some() {}
        assert!(twice.extras.quote.spans() > lexer.extras.quote.spans());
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
