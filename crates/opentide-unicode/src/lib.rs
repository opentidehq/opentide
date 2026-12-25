//! The tables of the Unicode Character Database, version 17.0.0, taken as
//! given by the proofs of the detection MIR.
//!
//! `opentide-semantics` names what a table says of a character and does not
//! define it. Each function here gives one table and states, unproved, that it
//! is in order and says just that. Looking a character up is not here:
//! `opentide-mir` does it, and proves it. Nothing else belongs in this crate
//! (specs/mir.md, "What is trusted").

use vstd::prelude::*;

use opentide_semantics::unicode::{Mapping, Property, WordBreak};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{category, has, simple, special, word_break};

mod tables;

verus! {

/// Whether the spans of characters are in order and apart.
pub open spec fn apart(of: Seq<(char, char)>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 <= of[i].1
    &&& forall|i: int, j: int| 0 <= i < j < of.len() ==> (#[trigger] of[i]).1 < (#[trigger] of[j]).0
}

/// The characters with a property, as spans of the first and the last.
#[verifier::external_body]
pub fn spans(p: Property) -> (r: &'static [(char, char)])
    ensures
        apart(r@),
        forall|c: char| #[trigger]
            has(p, c) <==> exists|i: int| 0 <= i < r@.len() && (#[trigger] r@[i]).0 <= c <= r@[i].1,
{
    match p {
        Property::Letter => tables::LETTER,
        Property::Digit => tables::DIGIT,
        Property::Space => tables::SPACE,
        Property::Cased => tables::CASED,
        Property::CaseIgnorable => tables::CASE_IGNORABLE,
        Property::Pictographic => tables::PICTOGRAPHIC,
        Property::Alphabetic => tables::ALPHABETIC,
    }
}

/// The characters with a mapping to one character, and it.
#[verifier::external_body]
pub fn singles(m: Mapping) -> (r: &'static [(char, char)])
    ensures
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0 < (#[trigger] r@[j]).0,
        forall|i: int| 0 <= i < r@.len() ==> simple(m, (#[trigger] r@[i]).0) == Some(r@[i].1),
        forall|c: char| #[trigger]
            simple(m, c) is Some ==> exists|i: int| 0 <= i < r@.len() && (#[trigger] r@[i]).0 == c,
{
    match m {
        Mapping::Fold => tables::FOLD,
        Mapping::Lower => tables::LOWER,
        Mapping::Upper => tables::UPPER,
    }
}

/// What characters are folded to, one at a time, and each such character:
/// `CaseFolding.txt` turned round.
#[verifier::external_body]
pub fn unfolded() -> (r: &'static [(char, char)])
    ensures
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0 <= (#[trigger] r@[j]).0,
        forall|i: int|
            0 <= i < r@.len() ==> simple(Mapping::Fold, (#[trigger] r@[i]).1) == Some(r@[i].0),
        forall|c: char| #[trigger]
            simple(Mapping::Fold, c) is Some ==> exists|i: int|
                0 <= i < r@.len() && (#[trigger] r@[i]).1 == c,
{
    tables::UNFOLD
}

/// The characters with a `General_Category` that is not `Cn`, as spans.
#[verifier::external_body]
pub fn categories() -> (r: &'static [(char, char, (char, char))])
    ensures
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).0 <= r@[i].1,
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).1 < (#[trigger] r@[j]).0,
        forall|i: int, c: char|
            0 <= i < r@.len() && (#[trigger] r@[i]).0 <= c <= r@[i].1 ==> #[trigger] category(c)
                == r@[i].2,
        forall|c: char| #[trigger]
            category(c) == ('C', 'n') || exists|i: int|
                0 <= i < r@.len() && (#[trigger] r@[i]).0 <= c <= r@[i].1,
{
    tables::CATEGORY
}

/// The characters with another mapping whatever the language, and the text.
#[verifier::external_body]
pub fn several(m: Mapping) -> (r: &'static [(char, &'static str)])
    ensures
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0 < (#[trigger] r@[j]).0,
        forall|i: int| 0 <= i < r@.len() ==> special(m, (#[trigger] r@[i]).0) == Some(r@[i].1@),
        forall|c: char| #[trigger]
            special(m, c) is Some ==> exists|i: int| 0 <= i < r@.len() && (#[trigger] r@[i]).0 == c,
{
    match m {
        Mapping::Fold => tables::FOLD_FULL,
        Mapping::Lower => tables::LOWER_FULL,
        Mapping::Upper => tables::UPPER_FULL,
    }
}

/// The characters with a `Word_Break` that is not `Other`, as spans.
#[verifier::external_body]
pub fn breaks() -> (r: &'static [(char, char, WordBreak)])
    ensures
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).0 <= r@[i].1,
        forall|i: int, j: int|
            0 <= i < j < r@.len() ==> (#[trigger] r@[i]).1 < (#[trigger] r@[j]).0,
        forall|i: int, c: char|
            0 <= i < r@.len() && (#[trigger] r@[i]).0 <= c <= r@[i].1 ==> #[trigger] word_break(c)
                == r@[i].2,
        forall|c: char| #[trigger]
            word_break(c) is Other || exists|i: int|
                0 <= i < r@.len() && (#[trigger] r@[i]).0 <= c <= r@[i].1,
{
    tables::WORD_BREAK
}

} // verus!
