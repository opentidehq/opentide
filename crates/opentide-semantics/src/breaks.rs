//! Where the words of a text begin and end: the default rules of UAX #29,
//! WB1 to WB999, of Unicode 17.0.0 (specs/mir.md, "Unicode").

use vstd::prelude::*;

use crate::unicode::WordBreak;
#[cfg(verus_keep_ghost)]
use crate::unicode::{Property, has, unicode_digit, unicode_letter, word_break};
use crate::value::Text;

verus! {

/// The `Word_Break` of the character at a place, `Other` where there is none.
pub open spec fn kind(s: Text, i: int) -> WordBreak {
    if 0 <= i < s.len() {
        word_break(s[i])
    } else {
        WordBreak::Other
    }
}

/// `(Newline | CR | LF)`.
pub open spec fn ends_line(w: WordBreak) -> bool {
    w is Newline || w is Cr || w is Lf
}

/// `(Extend | Format | ZWJ)`.
pub open spec fn passed_over(w: WordBreak) -> bool {
    w is Extend || w is Format || w is Zwj
}

/// WB4, `X (Extend | Format | ZWJ)* → X`: the place of the X that the character
/// at a place belongs to. After the end of a line, or at the start, such a
/// character is an X of its own.
pub open spec fn base(s: Text, i: int) -> int
    decreases i,
{
    if 0 < i < s.len() && passed_over(kind(s, i)) && !ends_line(kind(s, i - 1)) {
        base(s, i - 1)
    } else {
        i
    }
}

/// The first X from a place on.
pub open spec fn next(s: Text, at: int) -> int
    decreases s.len() - at,
{
    if 0 <= at < s.len() && passed_over(kind(s, at)) {
        next(s, at + 1)
    } else {
        at
    }
}

/// How many regional indicators stand in a row up to the X at a place.
pub open spec fn indicators(s: Text, x: int) -> nat
    decreases x,
{
    if !(kind(s, x) is RegionalIndicator) {
        0
    } else if 0 <= base(s, x - 1) < x {
        1 + indicators(s, base(s, x - 1))
    } else {
        1
    }
}

/// `AHLetter`.
pub open spec fn is_letter(w: WordBreak) -> bool {
    w is ALetter || w is HebrewLetter
}

/// `(MidLetter | MidNumLetQ)`.
pub open spec fn mid_letter(w: WordBreak) -> bool {
    w is MidLetter || w is MidNumLet || w is SingleQuote
}

/// `(MidNum | MidNumLetQ)`.
pub open spec fn mid_number(w: WordBreak) -> bool {
    w is MidNum || w is MidNumLet || w is SingleQuote
}

/// WB5 to WB16 of `left × right`, where `before` stands before the one and
/// `after` behind the other, and `odd` says whether the regional indicators up
/// to `left` are an odd number.
pub open spec fn no_break(
    before: WordBreak,
    left: WordBreak,
    right: WordBreak,
    after: WordBreak,
    odd: bool,
) -> bool {
    // WB5.
    ||| is_letter(left) && is_letter(right)
    // WB6.
    ||| is_letter(left) && mid_letter(right) && is_letter(after)
    // WB7.
    ||| is_letter(before) && mid_letter(left) && is_letter(right)
    // WB7a.
    ||| left is HebrewLetter && right is SingleQuote
    // WB7b.
    ||| left is HebrewLetter && right is DoubleQuote
        && after is HebrewLetter
    // WB7c.
    ||| before is HebrewLetter && left is DoubleQuote
        && right is HebrewLetter
    // WB8.
    ||| left is Numeric && right is Numeric
    // WB9.
    ||| is_letter(left) && right is Numeric
    // WB10.
    ||| left is Numeric && is_letter(right)
    // WB11.
    ||| before is Numeric && mid_number(left) && right is Numeric
    // WB12.
    ||| left is Numeric && mid_number(right) && after is Numeric
    // WB13.
    ||| left is Katakana && right is Katakana
    // WB13a.
    ||| (is_letter(left) || left is Numeric || left is Katakana || left is ExtendNumLet)
        && right is ExtendNumLet
    // WB13b.
    ||| left is ExtendNumLet && (is_letter(right) || right is Numeric
        || right is Katakana)
    // WB15 and WB16.
    ||| left is RegionalIndicator && right is RegionalIndicator && odd
}

/// Whether there is no boundary before the character at a place, which is
/// neither the first nor behind the last.
pub open spec fn joined(s: Text, i: int) -> bool {
    let (a, b) = (kind(s, i - 1), kind(s, i));
    if a is Cr && b is Lf {
        // WB3.
        true
    } else if ends_line(a) || ends_line(b) {
        // WB3a and WB3b.
        false
    } else if a is Zwj && has(Property::Pictographic, s[i]) {
        // WB3c.
        true
    } else if a is WSegSpace && b is WSegSpace {
        // WB3d.
        true
    } else if passed_over(b) {
        // WB4.
        true
    } else {
        let left = base(s, i - 1);
        no_break(
            kind(s, base(s, left - 1)),
            kind(s, left),
            b,
            kind(s, next(s, i + 1)),
            indicators(s, left) % 2 == 1,
        )
    }
}

/// The first boundary from a place on. WB2: the end of the text is one.
pub open spec fn boundary(s: Text, at: int) -> int
    decreases s.len() - at,
{
    if 0 <= at < s.len() && joined(s, at) {
        boundary(s, at + 1)
    } else {
        at
    }
}

/// Whether a letter or a digit stands between two places.
pub open spec fn has_letter_or_digit(s: Text, start: int, end: int) -> bool {
    exists|i: int| start <= i < end && (unicode_letter(#[trigger] s[i]) || unicode_digit(s[i]))
}

/// "The pieces that hold a letter or a digit are the words", from a boundary
/// on.
pub open spec fn words_from(s: Text, at: int) -> Seq<(nat, nat)>
    decreases s.len() - at,
{
    if 0 <= at < s.len() {
        let end = boundary(s, at + 1);
        if at < end <= s.len() {
            (if has_letter_or_digit(s, at, end) {
                seq![(at as nat, end as nat)]
            } else {
                Seq::empty()
            }) + words_from(s, end)
        } else {
            Seq::empty()
        }
    } else {
        Seq::empty()
    }
}

/// The words between Unicode's boundaries.
#[verifier::opaque_outside_module]
pub open spec fn uax29(s: Text) -> Seq<(nat, nat)> {
    words_from(s, 0)
}

} // verus!
