//! Words, as Elasticsearch's standard analyzer cuts a text of a query. Measured
//! (`_analyze`, 9.5.6): what it does with each character here is the vendor's, and that
//! the code cuts by it is proved.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use super::is_letter;
#[cfg(verus_keep_ghost)]
use super::letter;
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::folds_apart;

/// What a character is to the analyzer.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Is {
    /// A letter.
    Letter,
    /// A digit.
    Digit,
    /// `_`, which joins and is no word alone.
    Under,
    /// Part of a word between two letters, or two digits: which of them.
    Joins(bool, bool),
    /// Never in a word.
    Apart,
}

verus! {

/// What a character is to the analyzer; none for one that is not followed: whether it is a
/// word of its own, or how its case folds.
pub closed spec fn kind_of(c: char) -> Option<Is> {
    if c == '_' {
        Some(Is::Under)
    } else if c == '.' || c == '\'' {
        Some(Is::Joins(true, true))
    } else if c == ':' {
        Some(Is::Joins(true, false))
    } else if c == ',' || c == ';' {
        Some(Is::Joins(false, true))
    } else if '0' <= c <= '9' {
        Some(Is::Digit)
    } else if 'a' <= c <= 'z' || 'A' <= c <= 'Z' {
        Some(Is::Letter)
    } else if c <= '\u{7f}' {
        Some(Is::Apart)
    } else if c == '\u{a0}' || '\u{2010}' <= c <= '\u{2015}' || c == '“' || c == '”' {
        // Dashes, and the quotes that join nothing.
        Some(Is::Apart)
    } else if folds_apart(c) {
        None
    } else if c < '\u{530}' && letter(c) {
        // Latin and Cyrillic.
        Some(Is::Letter)
    } else {
        None
    }
}

/// Whether the character at a place of a text is this.
pub open spec fn is_at(text: Text, i: int, is: Is) -> bool {
    0 <= i < text.len() && kind_of(text[i]) == Some(is)
}

/// Whether the character at a place of a text is in a word: a letter, a digit or `_`, or one
/// that joins the two beside it.
pub closed spec fn in_word(text: Text, i: int) -> bool {
    match kind_of(text[i]) {
        Some(Is::Letter) | Some(Is::Digit) | Some(Is::Under) => true,
        Some(Is::Joins(letters, digits)) => {
            ||| letters && is_at(text, i - 1, Is::Letter) && is_at(text, i + 1, Is::Letter)
            ||| digits && is_at(text, i - 1, Is::Digit) && is_at(text, i + 1, Is::Digit)
        },
        _ => false,
    }
}

/// Where the word ends that a place is in.
pub closed spec fn word_end(text: Text, i: int) -> int
    decreases text.len() - i,
{
    if 0 <= i < text.len() && in_word(text, i) {
        word_end(text, i + 1)
    } else {
        i
    }
}

/// A word ends in its text, and not before where it is looked for.
pub proof fn lemma_word_end(text: Text, i: int)
    requires
        0 <= i <= text.len(),
    ensures
        i <= word_end(text, i) <= text.len(),
    decreases text.len() - i,
{
    if i < text.len() && in_word(text, i) {
        lemma_word_end(text, i + 1);
    }
}

#[via_fn]
proof fn words_from_ends(text: Text, i: int) {
    if 0 <= i < text.len() {
        lemma_word_end(text, i);
    }
}

/// The words of a text from a place on. "`_` joins words and is none."
pub closed spec fn words_from(text: Text, i: int) -> Seq<Text>
    decreases text.len() - i,
    via words_from_ends
{
    let end = word_end(text, i);
    if i < 0 || i >= text.len() {
        Seq::empty()
    } else if end <= i {
        words_from(text, i + 1)
    } else {
        let word = text.subrange(i, end);
        if exists|k: int| 0 <= k < word.len() && #[trigger] word[k] != '_' {
            seq![word] + words_from(text, end)
        } else {
            words_from(text, end)
        }
    }
}

/// The words the analyzer cuts a text of the query into; none where it has a character that
/// is not followed.
pub closed spec fn words_of(text: Text) -> Option<Seq<Text>> {
    if forall|i: int| 0 <= i < text.len() ==> kind_of(#[trigger] text[i]) is Some {
        Some(words_from(text, 0))
    } else {
        None
    }
}

/// Whether a text may have no word, by its characters: none of them is surely in one.
pub closed spec fn unsure(text: Text) -> bool {
    forall|i: int| 0 <= i < text.len() ==> !letter(#[trigger] text[i]) && !('0' <= text[i] <= '9')
}

/// Whether a character of a text is one that no word has.
pub open spec fn has_apart(text: Text) -> bool {
    exists|k: int| #[trigger] is_at(text, k, Is::Apart)
}

/// Whether a character of a pattern is one that no word has; none where one is not followed.
pub closed spec fn never_in_a_word(pieces: Seq<Text>) -> Option<bool> {
    if forall|i: int, k: int|
        0 <= i < pieces.len() && 0 <= k < pieces[i].len() ==> kind_of(#[trigger] pieces[i][k]) is Some {
        Some(exists|i: int| 0 <= i < pieces.len() && has_apart(#[trigger] pieces[i]))
    } else {
        None
    }
}

/// The characters that join two letters or two digits, between those they join, as a regular
/// expression has them.
pub open spec fn joint() -> Text {
    r"(?<=[^\W\d_])[.:'’·](?=[^\W\d_])|(?<=\d)[.,;'’](?=\d)"@
}

/// A character of a pattern of a word: one that joins does so only between two letters, or
/// two digits.
pub open spec fn character(c: char) -> Text {
    let letters = r"(?<=[^\W\d_])\"@ + seq![c] + r"(?=[^\W\d_])"@;
    let digits = r"(?<=\d)\"@ + seq![c] + r"(?=\d)"@;
    match kind_of(c) {
        Some(Is::Joins(true, true)) => "(?:"@ + letters + "|"@ + digits + ")"@,
        Some(Is::Joins(true, false)) => "(?:"@ + letters + ")"@,
        Some(Is::Joins(false, true)) => "(?:"@ + digits + ")"@,
        Some(Is::Joins(false, false)) => "(?:)"@,
        _ => seq![c],
    }
}

/// The characters of a text, each so.
pub open spec fn characters(text: Text) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        characters(text.drop_last()) + character(text.last())
    }
}

/// The texts of a pattern with anything that may be in a word between them.
pub open spec fn with_gaps(pieces: Seq<Text>) -> Text
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::empty()
    } else {
        with_gaps(pieces.drop_last()) + (if pieces.len() > 1 {
            r"(?:\w|"@ + joint() + ")*"@
        } else {
            Seq::empty()
        }) + characters(pieces.last())
    }
}

/// A regular expression of a word like a pattern: it begins where no word goes on, has a
/// letter or a digit, then the pattern, and ends where the word does.
pub closed spec fn word_expression(pieces: Seq<Text>) -> Text {
    r"(?<!\w)(?!(?<=[^\W\d_][.:'’·])(?=[^\W\d_])|(?<=\d[.,;'’])(?=\d))(?=(?:\w|"@ + joint()
        + r")*[^\W_])"@ + with_gaps(pieces) + r"(?!\w|"@ + joint() + ")"@
}

} // verus!

/// What a character is to the analyzer; none for one that is not followed.
#[verus_spec(r =>
    ensures
        r == kind_of(c),
)]
pub(crate) fn is(c: char) -> Option<Is> {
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
        c if crate::kuery::words::folds_apart(c) => return None,
        // Latin and Cyrillic.
        c if c < '\u{530}' && is_letter(c) => Is::Letter,
        _ => return None,
    })
}
