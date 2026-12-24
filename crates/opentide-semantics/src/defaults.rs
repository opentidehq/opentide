//! The defaults that are words: what each sets.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use crate::canonical::str;
#[cfg(verus_keep_ghost)]
use crate::form::{option, word_of};
#[cfg(verus_keep_ghost)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::module::Choice;
#[cfg(verus_keep_ghost)]
use crate::words::*;

/// The words of an option, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

verus! {

/// `time` for a `Clock`.
pub proof fn lemma_clock()
    ensures
        option::<Clock>(str("time"@)) == Some(Choice::Set(Clock::Time)),
{
    letters!["time" "arrived"];
    lemma_word(Clock::Time, str("time"@));
}

/// `whole` for a `ListKey`.
pub proof fn lemma_list_key()
    ensures
        option::<ListKey>(str("whole"@)) == Some(Choice::Set(ListKey::Whole)),
{
    letters!["whole" "missing" "each"];
    lemma_word(ListKey::Whole, str("whole"@));
}

/// `one` for a `Maps`.
pub proof fn lemma_maps()
    ensures
        option::<Maps>(str("one"@)) == Some(Choice::Set(Maps::One)),
{
    letters!["one" "entries"];
    lemma_word(Maps::One, str("one"@));
}

/// `keep` for a `DropKeep`.
pub proof fn lemma_drop_keep()
    ensures
        option::<DropKeep>(str("keep"@)) == Some(Choice::Set(DropKeep::Keep)),
{
    letters!["drop" "keep"];
    lemma_word(DropKeep::Keep, str("keep"@));
}

/// `pick` for a `KeepTies`.
pub proof fn lemma_keep_ties()
    ensures
        option::<KeepTies>(str("pick"@)) == Some(Choice::Set(KeepTies::Pick)),
{
    letters!["pick" "all"];
    lemma_word(KeepTies::Pick, str("pick"@));
}

/// `cut` for a `PastKeep`.
pub proof fn lemma_past_keep()
    ensures
        option::<PastKeep>(str("cut"@)) == Some(Choice::Set(PastKeep::Cut)),
{
    letters!["cut" "fail" "off"];
    lemma_word(PastKeep::Cut, str("cut"@));
}

/// `left` for a `Clash`.
pub proof fn lemma_clash()
    ensures
        option::<Clash>(str("left"@)) == Some(Choice::Set(Clash::Left)),
{
    letters!["left" "right"];
    lemma_word(Clash::Left, str("left"@));
}

/// `missing` for a `NoMatch`.
pub proof fn lemma_no_match()
    ensures
        option::<NoMatch>(str("missing"@)) == Some(Choice::Set(NoMatch::Missing)),
{
    letters!["missing" "empty"];
    lemma_word(NoMatch::Missing, str("missing"@));
}

/// `missing` for a `OnFail`.
pub proof fn lemma_on_fail()
    ensures
        option::<OnFail>(str("missing"@)) == Some(Choice::Set(OnFail::Missing)),
{
    letters!["missing" "error"];
    lemma_word(OnFail::Missing, str("missing"@));
}

/// `cut` for a `Fraction`.
pub proof fn lemma_fraction()
    ensures
        option::<Fraction>(str("cut"@)) == Some(Choice::Set(Fraction::Cut)),
{
    letters!["cut" "floor" "round" "missing"];
    lemma_word(Fraction::Cut, str("cut"@));
}

/// `missing` for a `OfOne`.
pub proof fn lemma_of_one()
    ensures
        option::<OfOne>(str("missing"@)) == Some(Choice::Set(OfOne::Missing)),
{
    letters!["missing"];
    lemma_word(OfOne::Missing, str("missing"@));
}

/// `any` for a `Quantor`.
pub proof fn lemma_quantor()
    ensures
        option::<Quantor>(str("any"@)) == Some(Choice::Set(Quantor::Any)),
{
    letters!["any" "all"];
    lemma_word(Quantor::Any, str("any"@));
}

/// `any` for a `Elements`.
pub proof fn lemma_elements()
    ensures
        option::<Elements>(str("any"@)) == Some(Choice::Set(Elements::Any)),
{
    letters!["any" "all" "single" "whole"];
    lemma_word(Elements::Any, str("any"@));
}

/// `exact` for a `Case`.
pub proof fn lemma_case()
    ensures
        option::<Case>(str("exact"@)) == Some(Choice::Set(Case::Exact)),
{
    letters!["exact" "ascii" "simple" "full"];
    lemma_word(Case::Exact, str("exact"@));
}

/// `*?` for a `Wildcards`.
pub proof fn lemma_wildcards()
    ensures
        option::<Wildcards>(str("*?"@)) == Some(Choice::Set(Wildcards::StarMark)),
{
    letters!["*?" "*" "%_"];
    lemma_word(Wildcards::StarMark, str("*?"@));
}

/// `[]` for a `Edges`.
pub proof fn lemma_edges_closed()
    ensures
        option::<Edges>(str("[]"@)) == Some(Choice::Set(Edges::Closed)),
{
    letters!["[]" "[)" "(]" "()"];
    lemma_word(Edges::Closed, str("[]"@));
}

/// `[)` for a `Edges`.
pub proof fn lemma_edges_right_open()
    ensures
        option::<Edges>(str("[)"@)) == Some(Choice::Set(Edges::RightOpen)),
{
    letters!["[]" "[)" "(]" "()"];
    lemma_word(Edges::RightOpen, str("[)"@));
}

/// `outside` for a `Depends`.
pub proof fn lemma_depends()
    ensures
        word_of::<Depends>(str("outside"@)) == Some(Depends::Outside),
{
    letters!["args" "group" "table" "outside"];
    lemma_word(Depends::Outside, str("outside"@));
}

/// `never` for a `Repeats`.
pub proof fn lemma_repeats()
    ensures
        word_of::<Repeats>(str("never"@)) == Some(Repeats::Never),
{
    letters!["always" "run" "never"];
    lemma_word(Repeats::Never, str("never"@));
}

/// `any` for a `BoxRows`.
pub proof fn lemma_box_rows()
    ensures
        word_of::<BoxRows>(str("any"@)) == Some(BoxRows::Any),
{
    letters!["each" "some" "any"];
    lemma_word(BoxRows::Any, str("any"@));
}

/// The two truths.
pub proof fn lemma_bool(b: bool)
    ensures
        option::<bool>(Json::Bool(b)) == Some(Choice::Set(b)),
{
    lemma_word(b, Json::Bool(b));
}

} // verus!
