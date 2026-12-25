//! What a module takes from Unicode (specs/mir.md, "Unicode"): letter case,
//! letters, digits, white space and the boundaries of words.
//!
//! The tables are named here and not defined: they are the files of version
//! 17.0.0 of the Unicode Character Database, which `opentide-unicode` holds.

use vstd::prelude::*;

use crate::value::Text;

verus! {

/// A property that a character has or has not.
#[derive(Clone, Copy)]
pub enum Property {
    /// "A general category that starts with `L`."
    Letter,
    /// "The category `Nd`."
    Digit,
    /// `White_Space`.
    Space,
    /// `Cased`.
    Cased,
    /// `Case_Ignorable`.
    CaseIgnorable,
    /// `Extended_Pictographic`.
    Pictographic,
    /// `Alphabetic`.
    Alphabetic,
}

/// What maps a character to its other letter case.
#[derive(Clone, Copy)]
pub enum Mapping {
    /// `CaseFolding.txt`: status C and S, or for several characters F.
    Fold,
    /// `UnicodeData.txt`, or for several characters `SpecialCasing.txt`: lower
    /// case.
    Lower,
    /// Upper case.
    Upper,
}

/// `Word_Break`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WordBreak {
    /// `CR`.
    Cr,
    /// `LF`.
    Lf,
    /// `Newline`.
    Newline,
    /// `Extend`.
    Extend,
    /// `ZWJ`.
    Zwj,
    /// `Regional_Indicator`.
    RegionalIndicator,
    /// `Format`.
    Format,
    /// `Katakana`.
    Katakana,
    /// `Hebrew_Letter`.
    HebrewLetter,
    /// `ALetter`.
    ALetter,
    /// `Single_Quote`.
    SingleQuote,
    /// `Double_Quote`.
    DoubleQuote,
    /// `MidNumLet`.
    MidNumLet,
    /// `MidLetter`.
    MidLetter,
    /// `MidNum`.
    MidNum,
    /// `Numeric`.
    Numeric,
    /// `ExtendNumLet`.
    ExtendNumLet,
    /// `WSegSpace`.
    WSegSpace,
    /// Any other.
    Other,
}

/// Whether a character has a property.
pub uninterp spec fn has(p: Property, c: char) -> bool;

/// A character's `General_Category`, by the two letters of its short form.
pub uninterp spec fn category(c: char) -> (char, char);

/// The one character a character is mapped to, where that is another.
pub uninterp spec fn simple(m: Mapping, c: char) -> Option<char>;

/// The text it is mapped to whatever the language, where that is not the one
/// character of [`simple`].
pub uninterp spec fn special(m: Mapping, c: char) -> Option<Text>;

/// A character's `Word_Break`.
pub uninterp spec fn word_break(c: char) -> WordBreak;

/// "Each character by its simple mapping."
pub open spec fn one_to_one(m: Mapping, c: char) -> char {
    match simple(m, c) {
        Some(to) => to,
        None => c,
    }
}

/// The full mapping, which may be of several characters.
pub open spec fn one_to_many(m: Mapping, c: char) -> Text {
    match special(m, c) {
        Some(to) => to,
        None => seq![one_to_one(m, c)],
    }
}

/// Unicode's simple case folding of a character: "its mapping of status C or
/// S".
#[verifier::opaque_outside_module]
pub open spec fn simple_fold(c: char) -> char {
    one_to_one(Mapping::Fold, c)
}

/// Its full one: "that of status C or F".
#[verifier::opaque_outside_module]
pub open spec fn full_fold(c: char) -> Text {
    one_to_many(Mapping::Fold, c)
}

/// "C is preceded by a sequence consisting of a cased letter and then zero or
/// more case-ignorable characters": this character is that letter.
pub open spec fn cased_before(s: Text, i: int, j: int) -> bool {
    0 <= j < i && has(Property::Cased, s[j]) && forall|k: int|
        j < k < i ==> has(Property::CaseIgnorable, #[trigger] s[k])
}

/// "A sequence consisting of zero or more case-ignorable characters and then a
/// cased letter" follows: this character is that letter.
pub open spec fn cased_after(s: Text, i: int, j: int) -> bool {
    i < j < s.len() && has(Property::Cased, s[j]) && forall|k: int|
        i < k < j ==> has(Property::CaseIgnorable, #[trigger] s[k])
}

/// The standard's condition `Final_Sigma` on the character at a place.
pub open spec fn final_sigma(s: Text, i: int) -> bool {
    (exists|j: int| #[trigger] cased_before(s, i, j)) && !(exists|j: int| #[trigger]
        cased_after(s, i, j))
}

/// The lower case of the character at a place: ς for the Σ that ends a word.
pub open spec fn lowered(s: Text, i: int) -> Text {
    if s[i] == 'Σ' && final_sigma(s, i) {
        seq!['ς']
    } else {
        one_to_many(Mapping::Lower, s[i])
    }
}

/// Unicode's lower case of a text; `full` when one character may become
/// several.
#[verifier::opaque_outside_module]
pub open spec fn unicode_lower(s: Text, full: bool) -> Text {
    if full {
        Seq::new(s.len(), |i: int| lowered(s, i)).flatten()
    } else {
        s.map_values(|c: char| one_to_one(Mapping::Lower, c))
    }
}

/// Unicode's upper case of a text.
#[verifier::opaque_outside_module]
pub open spec fn unicode_upper(s: Text, full: bool) -> Text {
    if full {
        s.map_values(|c: char| one_to_many(Mapping::Upper, c)).flatten()
    } else {
        s.map_values(|c: char| one_to_one(Mapping::Upper, c))
    }
}

/// Whether Unicode calls a character a letter.
#[verifier::opaque_outside_module]
pub open spec fn unicode_letter(c: char) -> bool {
    has(Property::Letter, c)
}

/// Or a digit.
#[verifier::opaque_outside_module]
pub open spec fn unicode_digit(c: char) -> bool {
    has(Property::Digit, c)
}

/// Or white space.
#[verifier::opaque_outside_module]
pub open spec fn unicode_space(c: char) -> bool {
    has(Property::Space, c)
}

} // verus!
