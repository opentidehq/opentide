//! Words, as Elasticsearch's standard analyzer cuts a text field and a query of it.
//!
//! Verus: out of scope (rule 3): a format, with the tests below and the measured
//! cases

use crate::form::{Op, Predicate, Term};
use crate::index::{pure, test};
use crate::words::{Case, Truth, WordPart};

/// The words of a text. `None` where it has a character that is not ASCII: which
/// of those are words of their own is not followed.
fn cut(text: &str) -> Option<Vec<&str>> {
    if !text.is_ascii() {
        return None;
    }
    let bytes = text.as_bytes();
    let within = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let joins = |at: usize| {
        let before = at.checked_sub(1).and_then(|n| bytes.get(n));
        let (Some(before), Some(by), Some(after)) = (before, bytes.get(at), bytes.get(at + 1))
        else {
            return false;
        };
        before.is_ascii_alphabetic() && after.is_ascii_alphabetic() && b".':".contains(by)
            || before.is_ascii_digit() && after.is_ascii_digit() && b".',;".contains(by)
    };
    let mut words = Vec::new();
    let mut from = None;
    for (at, b) in bytes.iter().enumerate() {
        if within(*b) || joins(at) {
            from.get_or_insert(at);
        } else if let Some(from) = from.take() {
            words.extend(text.get(from..at));
        }
    }
    words.extend(from.and_then(|from| text.get(from..)));
    // `_` joins words and is none.
    words.retain(|word| word.bytes().any(|b| b != b'_'));
    Some(words)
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

/// Whether a value has a word. A box: symbols that are words are not followed.
pub fn any(of: &Term) -> Predicate {
    let of = pure(":", vec![of.again(), Term::text("**")]);
    Predicate::settle(Predicate::truth(of))
}

/// Whether a value has a word like a pattern, given as the texts between its
/// wildcards. `None` where no test says it.
pub fn like(of: &Term, pieces: &[String]) -> Option<Predicate> {
    let never = |b: u8| b.is_ascii() && !b.is_ascii_alphanumeric() && !b"_.':,;".contains(&b);
    if pieces.iter().any(|p| p.bytes().any(never)) {
        return Some(Predicate::literal(Truth::False));
    }
    let one = |piece: &str| {
        let plain = piece
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_');
        plain && piece.bytes().any(|b| b != b'_') || cut(piece).is_some_and(|c| c == [piece])
    };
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
        _ => return None,
    };
    one(what).then(|| test(of.again(), op, vec![Term::text(what)]))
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
        assert_eq!(cut("é"), None);
    }
}
