//! The Lucene classic query syntax's lexer.
//!
//! The lexer is hand-driven (the toolkit's `Lexeme`s, not a logos token):
//! a range's bounds are lexed by their own rules (`RANGE_GOOP` runs to a
//! space, `]` or `}`; `TO` is a keyword only between them), which no
//! context-free token set can say.
//!
//! The scans are `scan`'s, proved (#2711): each reads a bounded number of bytes
//! per byte it takes, and the lexer reads each byte of a hostile query a bounded
//! number of times. The loop is `opentide_parse::lex_tokens`, proved: the
//! lexemes tile the source. The lexer is its token stream.

use crate::carbon_black;
use crate::scan::{boost_end, phrase_end, range_end, regexp_end, sp_end, term_end, ws_end};
use crate::syntax::SyntaxKind;
use SyntaxKind as K;
use opentide_parse::Lexeme;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Lucene's whitespace: NBSP is a term character, U+3000 is whitespace.
pub(crate) fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n' | '\u{3000}')
}

/// What the lexer is reading.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Normal,
    /// After `[` or `{`: the lower bound.
    Lower,
    /// After the lower bound: `TO`.
    To,
    /// After `TO`: the upper bound.
    Upper,
}

/// Where the lexer is in a clause whose value may be a network
/// ([`carbon_black::network_end`]): each part right after the one before it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Network {
    No,
    /// After the name of a field that holds IPv4 addresses.
    Field,
    /// After that field's `:`.
    Value,
}

struct Lexer<'s> {
    source: &'s str,
    /// Whether an IPv4 network is one term ([`Dialect::bare_networks`](crate::Dialect)).
    networks: bool,
    network: Network,
    pos: usize,
    /// The token the last step made: its kind and where it ends.
    pending: Option<(K, usize)>,
    mode: Mode,
    /// What the phrase scan remembers of the text it read (`scan::memo_ok`): as
    /// counts of bytes left to the end, where a failed scan started and where
    /// it stopped. A scan from a quote inside that range fails without reading,
    /// so an unclosed quote is read once, never from each later one.
    from: usize,
    stop: usize,
    /// The bytes the phrase and regular expression scans read, in all (the tests hold them
    /// to the proved bounds).
    phrase_reads: usize,
    regexp_reads: usize,
}

impl<'s> Lexer<'s> {
    /// The text from `pos`, which moves by whole characters.
    fn rest(&self) -> &'s str {
        crate::cut(self.source, self.pos, self.source.len())
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn push(&mut self, kind: K, end: usize) {
        if self.networks {
            let text = || crate::cut(self.source, self.pos, end);
            self.network = match (self.network, kind) {
                (Network::No, K::Term) if carbon_black::holds_ipv4(text()) => Network::Field,
                (Network::Field, K::Colon) => Network::Value,
                _ => Network::No,
            };
        }
        self.pending = Some((kind, end));
        self.pos = end;
    }

    /// The end of the whitespace run at the position.
    fn ws_end(&self) -> usize {
        ws_end(self.source, self.pos)
    }

    /// The end of a term-like run starting here, and whether it holds an
    /// unescaped `*` or `?`. `None` when no character starts one.
    fn run(&self) -> Option<(usize, bool)> {
        let (end, wild) = term_end(self.source, self.pos, true, false);
        (end > self.pos).then_some((end, wild))
    }

    fn term(&mut self) {
        let Some((end, wild)) = self.run() else {
            // A lone `\` at the end.
            let end = self.pos + self.peek().map_or(1, char::len_utf8);
            self.push(K::ErrorToken, end);
            return;
        };
        let text = crate::cut(self.source, self.pos, end);
        let kind = match text {
            "*" => K::Star,
            _ if wild => K::WildcardTerm,
            "AND" => K::AndKw,
            "OR" => K::OrKw,
            "NOT" => K::NotKw,
            "&&" => K::AmpAmp,
            "||" => K::PipePipe,
            _ => K::Term,
        };
        if kind == K::Term
            && self.network == Network::Value
            && let Some(end) = carbon_black::network_end(self.source, self.pos, end)
        {
            return self.push(kind, end);
        }
        self.push(kind, end);
    }

    /// `"..."` with `\x` escapes.
    fn phrase(&mut self) -> Option<usize> {
        let scanned = phrase_end(self.source, self.pos + 1, self.from, self.stop);
        debug_assert!(scanned.read <= self.source.len());
        self.phrase_reads += scanned.read;
        self.from = scanned.from;
        self.stop = scanned.stop;
        scanned.end
    }

    /// `/.../`, where `\/` does not close it; the longest match.
    fn regexp(&mut self) -> Option<usize> {
        let scanned = regexp_end(self.source, self.pos + 1);
        debug_assert!(scanned.read <= self.source.len());
        debug_assert!(!scanned.closed || scanned.end.is_some());
        self.regexp_reads += scanned.read;
        scanned.end
    }

    /// `^` and its number.
    fn boost(&mut self) -> Option<usize> {
        boost_end(self.source, self.pos)
    }

    /// `~` and the term characters after it.
    fn fuzzy(&mut self) -> usize {
        // Past the `~`.
        term_end(self.source, self.pos + 1, false, true).0
    }

    /// One bound of a range: a phrase, or a run to a space, `]` or `}`.
    fn bound(&mut self) {
        let c = self.peek().unwrap_or(' ');
        if matches!(c, ']' | '}') || self.peek().is_none() {
            self.mode = Mode::Normal;
            return;
        }
        if c == '"' {
            if let Some(end) = self.phrase() {
                self.push(K::Phrase, end);
                self.mode = if self.mode == Mode::Lower {
                    Mode::To
                } else {
                    Mode::Normal
                };
            } else {
                self.push(K::ErrorToken, self.pos + 1);
                self.mode = Mode::Normal;
            }
            return;
        }
        self.push(K::RangeTerm, range_end(self.source, self.pos));
        self.mode = if self.mode == Mode::Lower {
            Mode::To
        } else {
            Mode::Normal
        };
    }

    fn next(&mut self) {
        let Some(c) = self.peek() else { return };
        // Where a bound begins only a space is skipped: a tab or a newline
        // there starts the bound (`RANGE_GOOP` takes anything but a space,
        // `]` and `}`).
        if matches!(self.mode, Mode::Lower | Mode::Upper) && c == ' ' {
            return self.push(K::Whitespace, sp_end(self.source, self.pos));
        }
        if is_ws(c) && !matches!(self.mode, Mode::Lower | Mode::Upper) {
            self.push(K::Whitespace, self.ws_end());
            return;
        }
        match self.mode {
            Mode::Lower | Mode::Upper => return self.bound(),
            Mode::To => {
                self.mode = Mode::Normal;
                if let Some((end, false)) = self.run()
                    && crate::cut(self.source, self.pos, end) == "TO"
                {
                    self.mode = Mode::Upper;
                    return self.push(K::ToKw, end);
                }
            }
            Mode::Normal => {}
        }
        self.normal(c);
    }

    fn normal(&mut self, c: char) {
        let one = self.pos + c.len_utf8();
        match c {
            '+' | '-' | '!' => {
                let next = crate::cut(self.source, one, self.source.len())
                    .chars()
                    .next();
                if let Some(w) = next.filter(|w| is_ws(*w)) {
                    return self.push(K::BareOperator, one + w.len_utf8());
                }
                let kind = match c {
                    '+' => K::Plus,
                    '-' => K::Minus,
                    _ => K::Bang,
                };
                self.push(kind, one);
            }
            ':' => self.push(K::Colon, one),
            '(' => self.push(K::LParen, one),
            ')' => self.push(K::RParen, one),
            ']' => self.push(K::RBracket, one),
            '}' => self.push(K::RBrace, one),
            '[' | '{' => {
                self.push(if c == '[' { K::LBracket } else { K::LBrace }, one);
                self.mode = Mode::Lower;
            }
            '"' => match self.phrase() {
                Some(end) => self.push(K::Phrase, end),
                None => self.push(K::ErrorToken, one),
            },
            '/' => match self.regexp() {
                Some(end) => self.push(K::Regexp, end),
                None => self.push(K::ErrorToken, one),
            },
            '^' => match self.boost() {
                Some(end) => self.push(K::Boost, end),
                None => self.push(K::ErrorToken, one),
            },
            '~' => {
                let end = self.fuzzy();
                self.push(K::Fuzzy, end);
            }
            _ => self.term(),
        }
    }
}

/// The lexer of `source`, at its start. Trusted, with `Lexer`'s `TokenStream`
/// (docs/internal/proofs.md): its text is the source and it starts at 0.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        opentide_parse::stream_text(r) == source.spec_bytes(),
        opentide_parse::stream_at(r) == 0,
)]
fn lexer(source: &str, networks: bool) -> Lexer<'_> {
    Lexer {
        source,
        networks,
        network: Network::No,
        pos: 0,
        pending: None,
        mode: Mode::Normal,
        from: 0,
        stop: 0,
        phrase_reads: 0,
        regexp_reads: 0,
    }
}

/// Lexes `source`; the lexemes tile it (`tiled`, #2944): the loop is
/// `opentide_parse::lex_tokens`, proved (#2711), with this lexer as its token
/// stream. With `networks`, Carbon Black's IPv4 network is one term.
#[verus_spec(r => ensures opentide_parse::tiled(r@, source.spec_bytes()))]
pub(crate) fn lex(source: &str, networks: bool) -> Vec<Lexeme> {
    let mut lexer = lexer(source, networks);
    opentide_parse::lex_tokens(source, &mut lexer)
}

/// The lexer as `lex_tokens` reads it (`TokenStream`). Trusted, as the toolkit's
/// logos adapter is (docs/internal/proofs.md): a token that does not end after
/// where it started, inside the text, on a char boundary, is not one, so what
/// the promise says holds by this check, whatever the steps do; it is an error
/// token, which `lex_tokens` makes one character and resumes after.
#[verus_verify]
impl opentide_parse::TokenStream for Lexer<'_> {
    #[verus_verify(external_body)]
    fn next_token(&mut self) -> Option<(bool, usize)> {
        if self.pos >= self.source.len() {
            return None;
        }
        let before = self.pos;
        self.pending = None;
        self.next();
        if self.pos == before {
            // A bound that is not one (`[]`): the closer lexes in normal mode.
            self.next();
        }
        let end = self.pos;
        if end > before && end <= self.source.len() && self.source.is_char_boundary(end) {
            Some((false, end))
        } else {
            self.pos = before;
            self.pending = None;
            Some((true, before))
        }
    }

    #[verus_verify(external_body)]
    fn resume(&mut self, at: usize) {
        self.pos = at;
        self.mode = Mode::Normal;
        self.network = Network::No;
    }

    #[verus_verify(external_body)]
    fn kind(&mut self, _start: usize, _end: usize) -> rowan::SyntaxKind {
        self.pending
            .take()
            .map_or(K::ErrorToken, |(kind, _)| kind)
            .raw()
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The lexer, opaque to the proofs: its steps are read through `TokenStream`.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExLexer<'s>(Lexer<'s>);

} // verus!

#[cfg(test)]
#[path = "lexer_as_before.rs"]
mod as_before;

#[cfg(test)]
mod tests {
    use super::as_before::lex_as_before;
    use super::*;

    fn lex(source: &str) -> Vec<Lexeme> {
        super::lex(source, false)
    }

    fn kinds(source: &str) -> Vec<(SyntaxKind, &str)> {
        lex(source)
            .iter()
            .map(|l| {
                (
                    SyntaxKind::from_raw(l.kind),
                    source.get(std::ops::Range::<usize>::from(l.range)).unwrap(),
                )
            })
            .filter(|(k, _)| *k != K::Whitespace)
            .collect()
    }

    #[test]
    fn terms_wildcards_and_operators() {
        assert_eq!(
            kinds(r"a\:b foo* * ? a&&b && AND ANDROID a-b -a - x"),
            vec![
                (K::Term, r"a\:b"),
                (K::WildcardTerm, "foo*"),
                (K::Star, "*"),
                (K::WildcardTerm, "?"),
                (K::Term, "a&&b"),
                (K::AmpAmp, "&&"),
                (K::AndKw, "AND"),
                (K::Term, "ANDROID"),
                (K::Term, "a-b"),
                (K::Minus, "-"),
                (K::Term, "a"),
                (K::BareOperator, "- "),
                (K::Term, "x"),
            ]
        );
    }

    #[test]
    fn ranges_lex_their_bounds_by_their_own_rules() {
        assert_eq!(
            kinds("a:[1\tTO 2] b:{\"x y\" TO z}^2 TO c:[\t1 TO\n]"),
            vec![
                (K::Term, "a"),
                (K::Colon, ":"),
                (K::LBracket, "["),
                // A tab glues `TO` to the bound: no `TO` follows.
                (K::RangeTerm, "1\tTO"),
                (K::Term, "2"),
                (K::RBracket, "]"),
                (K::Term, "b"),
                (K::Colon, ":"),
                (K::LBrace, "{"),
                (K::Phrase, "\"x y\""),
                (K::ToKw, "TO"),
                (K::RangeTerm, "z"),
                (K::RBrace, "}"),
                (K::Boost, "^2"),
                (K::Term, "TO"),
                (K::Term, "c"),
                (K::Colon, ":"),
                (K::LBracket, "["),
                (K::RangeTerm, "\t1"),
                (K::ToKw, "TO"),
                (K::RangeTerm, "\n"),
                (K::RBracket, "]"),
            ]
        );
        assert_eq!(kinds("[TO TO TO]")[1].0, K::RangeTerm);
        assert_eq!(kinds("[1 TO2]")[2].0, K::Term);
    }

    #[test]
    fn suffixes_regexps_and_errors() {
        assert_eq!(
            kinds(r"a~2 b^1.5 /x\/y/ /a/ ^ \ "),
            vec![
                (K::Term, "a"),
                (K::Fuzzy, "~2"),
                (K::Term, "b"),
                (K::Boost, "^1.5"),
                (K::Regexp, r"/x\/y/"),
                (K::Regexp, "/a/"),
                (K::ErrorToken, "^"),
                (K::Term, r"\ "),
            ]
        );
        assert_eq!(kinds("\"abc")[0].0, K::ErrorToken);
        assert_eq!(kinds("a\\")[1].0, K::ErrorToken);
        assert_eq!(kinds("/ab")[0].0, K::ErrorToken);
    }

    #[test]
    fn the_keywords_table_is_what_the_lexer_cuts() {
        // Each token of `opentide_highlight::keywords(Lucene)` lexes as one
        // token of a kind the highlighter colours with that capture.
        let table = opentide_highlight::keywords(opentide_core::LanguageId::Lucene)
            .expect("Lucene has a KEYWORDS table");
        for (token, capture) in table {
            let (source, kind) = match *token {
                "TO" => ("[a TO b]", K::ToKw),
                ":" => ("a:b", K::Colon),
                "(" => ("(a)", K::LParen),
                ")" => ("(a)", K::RParen),
                "[" => ("[a TO b]", K::LBracket),
                "]" => ("[a TO b]", K::RBracket),
                "{" => ("{a TO b}", K::LBrace),
                "}" => ("{a TO b}", K::RBrace),
                other => panic!("no sample for `{other}`"),
            };
            assert!(
                kinds(source).contains(&(kind, *token)),
                "`{token}` in {source}"
            );
            let expected = match kind {
                K::ToKw => "keyword",
                K::Colon => "operator",
                _ => "punctuation.bracket",
            };
            assert_eq!(capture.name(), expected, "`{token}`");
        }
    }

    #[test]
    fn the_lexemes_tile_any_input() {
        for source in [
            "",
            "\\",
            "a\\",
            "[",
            "[ ",
            "a:[1 TO",
            "{\"",
            "/",
            "~\\",
            "^",
            "é*é?",
            "\u{a0}\u{3000}a",
        ] {
            let end = lex(source).last().map_or(0, |l| usize::from(l.range.end()));
            assert_eq!(end, source.len(), "{source:?}");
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

    /// The phrase and regular expression scans' reads over a lex of `source`.
    fn scan_reads(source: &str) -> (usize, usize) {
        // Through the trusted constructor `lex` calls, so its start values are the ones counted.
        let mut stream = lexer(source, false);
        opentide_parse::lex_tokens(source, &mut stream);
        (stream.phrase_reads, stream.regexp_reads)
    }

    fn assert_bounded_reads(source: &str) {
        let (phrase, regexp) = scan_reads(source);
        assert!(
            phrase <= source.len(),
            "phrase reads {phrase} of {}",
            source.len()
        );
        assert!(
            regexp <= 2 * source.len(),
            "regexp reads {regexp} of {}",
            source.len()
        );
    }

    #[test]
    fn the_proved_scans_lex_as_the_character_lexer_did() {
        let alphabet = [
            "a", "T", "O", "\\", "\"", "/", "[", "]", "{", "}", " ", "\t", "^", "~", "1", ".", "*",
            "?", "+", "-", "!", ":", "&", "é", "\u{3000}", "\u{a0}",
        ];
        for text in small_strings(&alphabet[..12], 6)
            .into_iter()
            .chain(small_strings(&alphabet[10..], 5))
        {
            assert_eq!(lex(&text), lex_as_before(&text), "{text:?}");
            assert_bounded_reads(&text);
        }
    }

    #[test]
    fn the_proved_scans_lex_the_mixed_alphabet_as_the_character_lexer_did() {
        let alphabet = [
            "a", "TO", "\\", "\"", "/", "[", "]", "^", "~", "1", ".", "*", "é", "\u{3000}", " ",
            "-",
        ];
        for text in small_strings(&alphabet, 5) {
            assert_eq!(lex(&text), lex_as_before(&text), "{text:?}");
            assert_bounded_reads(&text);
        }
    }

    #[test]
    fn the_scans_count_the_bytes_they_read() {
        let (phrase, regexp) = scan_reads("\"abc\"");
        assert!(phrase > 0, "a phrase is read, not skipped");
        assert_eq!(regexp, 0);
        let (phrase, regexp) = scan_reads("/abc/");
        assert_eq!(phrase, 0);
        assert!(regexp > 0, "a regular expression is read, not skipped");
        // They add up over the phrases of one text.
        let (twice, _) = scan_reads("\"abc\" \"abc\"");
        assert!(twice > scan_reads("\"abc\"").0);
        let (_, twice) = scan_reads("/abc/ /abc/");
        assert!(twice > scan_reads("/abc/").1);
    }

    #[test]
    fn resuming_after_an_error_starts_a_normal_token_at_the_given_byte() {
        let mut lexer = Lexer {
            source: "[a é",
            networks: false,
            network: Network::No,
            pos: 0,
            pending: None,
            mode: Mode::Upper,
            from: 0,
            stop: 0,
            phrase_reads: 0,
            regexp_reads: 0,
        };
        opentide_parse::TokenStream::resume(&mut lexer, 3);
        assert_eq!(lexer.pos, 3);
        assert!(lexer.mode == Mode::Normal);
    }

    #[test]
    fn hostile_queries_lex_in_linear_time() {
        let n = 300_000;
        for source in [
            "\"".repeat(n),
            format!("\"{}", "\\\"".repeat(n)),
            format!("\"{}", "\\\\\"".repeat(n)),
            "/\\/".repeat(n),
            format!("/{}", "\\/".repeat(n)),
            "/a".repeat(n),
            "\\\\".repeat(n),
            "a~".repeat(n),
            "^1.".repeat(n),
            "[a ".repeat(n),
            "[\"a".repeat(n),
            "\u{3000}".repeat(n),
            "a ".repeat(n),
            "-a".repeat(n),
            format!("{}\"", "x".repeat(n)),
        ] {
            assert_bounded_reads(&source);
            let lexemes = lex(&source);
            let last = lexemes.last().map(|l| usize::from(l.range.end()));
            assert_eq!(last, Some(source.len()));
        }
    }
}
