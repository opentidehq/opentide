//! Words, as Elasticsearch's standard analyzer cuts a text field and a query of it.
//!
//! Verus: out of scope (rule 3): a format, with the tests below and the measured
//! cases

use crate::form::{Op, Predicate, Term};
use crate::index::{pure, test};
use crate::words::{Case, Dialect, Span, Truth, WordPart};

/// What a character is to the analyzer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Is {
    Letter,
    Digit,
    /// `_`, which joins and is no word alone.
    Under,
    /// Part of a word between two letters, or two digits: which of them.
    Joins(bool, bool),
    /// Never in a word.
    Apart,
}

/// `None` for a character that is not followed: whether it is a word of its own,
/// or how its case folds.
fn is(c: char) -> Option<Is> {
    Some(match c {
        '_' => Is::Under,
        '.' | '\'' => Is::Joins(true, true),
        ':' => Is::Joins(true, false),
        ',' | ';' => Is::Joins(false, true),
        c if c.is_ascii_digit() => Is::Digit,
        c if c.is_ascii_alphabetic() => Is::Letter,
        c if c.is_ascii() => Is::Apart,
        // Dashes, and the quotes that join nothing.
        '\u{a0}' | '\u{2010}'..='\u{2015}' | '“' | '”' => Is::Apart,
        c if folds_apart(c) => return None,
        // Latin and Cyrillic.
        c if c < '\u{530}' && c.is_alphabetic() => Is::Letter,
        _ => return None,
    })
}

/// Whether a letter is another's in some case that the index keeps apart: it lowers
/// a text letter by letter, which makes `ς` and `σ`, or `µ` and `μ`, two.
pub fn folds_apart(c: char) -> bool {
    matches!(c, 'İ' | 'ı' | 'ſ' | 'µ' | 'ẞ' | '\u{212a}' | '\u{212b}')
        || matches!(c, '\u{370}'..='\u{3ff}' | '\u{1f00}'..='\u{1fff}')
}

/// The words of a text. `None` where it has a character that is not followed.
fn cut(text: &str) -> Option<Vec<&str>> {
    let of: Option<Vec<(usize, Is)>> = text
        .char_indices()
        .map(|(n, c)| Some((n, is(c)?)))
        .collect();
    let of = of?;
    let within = |n: usize| match of.get(n).map(|(_, is)| *is) {
        Some(Is::Letter | Is::Digit | Is::Under) => true,
        Some(Is::Joins(letters, digits)) => {
            let beside = |n: usize| of.get(n).map(|(_, is)| *is);
            let around = (n.checked_sub(1).and_then(beside), beside(n + 1));
            letters && around == (Some(Is::Letter), Some(Is::Letter))
                || digits && around == (Some(Is::Digit), Some(Is::Digit))
        }
        _ => false,
    };
    let mut words = Vec::new();
    let mut from = None;
    for (n, (at, _)) in of.iter().enumerate() {
        if within(n) {
            from.get_or_insert(*at);
        } else if let Some(from) = from.take() {
            words.extend(text.get(from..*at));
        }
    }
    words.extend(from.and_then(|from| text.get(from..)));
    // `_` joins words and is none.
    words.retain(|word| word.bytes().any(|b| b != b'_'));
    Some(words)
}

/// Whether a text surely has no word.
pub fn none(text: &str) -> bool {
    cut(text).is_some_and(|words| words.is_empty())
}

/// Whether a text may have no word: no character of it is surely in one.
pub fn doubtful(text: &str) -> bool {
    !text
        .chars()
        .any(|c| c.is_alphabetic() || c.is_ascii_digit())
}

/// Whether a text is one word, or nothing, by itself.
pub fn plain(text: &str) -> bool {
    text.is_empty() || cut(text).is_some_and(|words| words == [text])
}

fn op(part: WordPart) -> Op {
    Op::Word(Case::Simple.into(), "uax29".into(), part)
}

/// Whether a value has one of the words of a text, or its words in a row.
pub fn found(of: &Term, text: &str, row: bool) -> Predicate {
    let Some(words) = cut(text) else {
        let name = if row { "match_phrase" } else { "match" };
        let of = pure(name, vec![of.again(), Term::text(text)]);
        return Predicate::settle(Predicate::truth(of));
    };
    if words.is_empty() {
        return Predicate::literal(Truth::False);
    }
    if row {
        // As it is cut, for a text between two words would part them.
        return test(
            of.again(),
            op(WordPart::Phrase),
            vec![Term::text(&words.join(" "))],
        );
    }
    let words = words.into_iter().map(Term::text).collect();
    test(of.again(), op(WordPart::Whole), words)
}

/// Whether a value has a word.
pub fn any(of: &Term) -> Predicate {
    matches(of, r"[^\W_²³¹¼½¾]")
}

fn matches(of: &Term, pattern: &str) -> Predicate {
    let op = Op::Regex(Case::Simple.into(), Dialect::Pcre, "", Span::Part);
    test(of.again(), op, vec![Term::text(pattern)])
}

/// Whether a value has a word like a pattern, given as the texts between its
/// wildcards. `None` where it has a character that is not followed.
pub fn like(of: &Term, pieces: &[String]) -> Option<Predicate> {
    let kinds: Option<Vec<Is>> = pieces.iter().flat_map(|p| p.chars()).map(is).collect();
    if kinds?.contains(&Is::Apart) {
        return Some(Predicate::literal(Truth::False));
    }
    let mut parts = pieces.iter().map(String::as_str);
    let (first, last) = (parts.next()?, parts.next_back()?);
    let mut middle = parts.filter(|piece| !piece.is_empty());
    let (what, op) = match (first, middle.next(), last) {
        ("", None, "") => return Some(any(of)),
        (first, None, "") => (first, op(WordPart::Prefix)),
        ("", None, last) => (last, op(WordPart::Suffix)),
        ("", Some(piece), "") if middle.next().is_none() => {
            (piece, Op::Contains(Case::Simple.into()))
        }
        _ => return Some(matches(of, &word(pieces))),
    };
    if cut(what).is_some_and(|words| words == [what]) {
        return Some(test(of.again(), op, vec![Term::text(what)]));
    }
    Some(matches(of, &word(pieces)))
}

/// A regular expression of a word like a pattern, for where a part of the pattern
/// is no word by itself: `.exe` is in the word `a.exe` and not in `1.exe`.
fn word(pieces: &[String]) -> String {
    const JOINT: &str = r"(?<=[^\W\d_])[.:'’·](?=[^\W\d_])|(?<=\d)[.,;'’](?=\d)";
    // It begins where no word goes on, and has a letter or digit.
    let mut out = format!(
        r"(?<!\w)(?!(?<=[^\W\d_][.:'’·])(?=[^\W\d_])|(?<=\d[.,;'’])(?=\d))(?=(?:\w|{JOINT})*[^\W_])"
    );
    for (n, piece) in pieces.iter().enumerate() {
        if n > 0 {
            out.push_str(&format!(r"(?:\w|{JOINT})*"));
        }
        for c in piece.chars() {
            match is(c) {
                Some(Is::Joins(letters, digits)) => {
                    let mut ways = Vec::new();
                    if letters {
                        ways.push(format!(r"(?<=[^\W\d_])\{c}(?=[^\W\d_])"));
                    }
                    if digits {
                        ways.push(format!(r"(?<=\d)\{c}(?=\d)"));
                    }
                    out.push_str(&format!("(?:{})", ways.join("|")));
                }
                _ => out.push(c),
            }
        }
    }
    out.push_str(&format!(r"(?!\w|{JOINT})"));
    out
}

#[cfg(test)]
mod tests {
    use super::cut;

    /// As `_analyze` of Elasticsearch 9.5.6 cuts them.
    #[test]
    fn a_text_is_cut_as_the_index_cuts_it() {
        for (text, words) in [
            ("The quick Brown-fox", vec!["The", "quick", "Brown", "fox"]),
            ("foo_bar foo.bar a'b", vec!["foo_bar", "foo.bar", "a'b"]),
            (
                "10.0.0.1 1,5 a.1 1.a",
                vec!["10.0.0.1", "1,5", "a", "1", "1", "a"],
            ),
            (r"C:\Windows a:b", vec!["C", "Windows", "a:b"]),
            ("_ __ a_ .a. '", vec!["a_", "a"]),
            ("", vec![]),
        ] {
            assert_eq!(cut(text), Some(words), "{text}");
        }
        assert_eq!(cut("été – x"), Some(vec!["été", "x"]));
        assert_eq!(cut("日本"), None);
    }
}
