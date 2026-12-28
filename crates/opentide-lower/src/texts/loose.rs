//! What Elasticsearch reads in a text beside a number or a date more loosely than a module does.

use opentide_mir::spelled::{characters, digits, part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::leading;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use super::number::int;
#[cfg(verus_keep_ghost)]
use super::number::int_in;

/// How the index reads a text beside a date that no format of ours reads.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Loose {
    /// As these milliseconds.
    Millis(i64),
    /// As a time only the index knows.
    Index,
    /// As none: it finds nothing.
    Never,
}

verus! {

/// Whether a text begins with another.
pub open spec fn begins(text: Text, with: Text) -> bool {
    text.len() >= with.len() && text.take(with.len() as int) == with
}

/// Whether a text has `||` from a place on, which date math follows.
pub open spec fn has_bars(text: Text) -> bool {
    exists|i: int| 0 <= i && i + 1 < text.len() && #[trigger] text[i] == '|' && text[i + 1] == '|'
}

/// Whether a text is "from `now`" or has date math in it.
pub closed spec fn has_maths(text: Text) -> bool {
    begins(text, "now"@) || has_bars(text)
}

/// The number without the suffix that Java reads after one: `5d`, `5f`. In a hexadecimal
/// number they are digits.
pub closed spec fn unsuffixed(text: Text) -> Text {
    if text.len() > 0 && (text.last() == 'd' || text.last() == 'D' || text.last() == 'f'
        || text.last() == 'F') && !begins(text.drop_last(), "0x"@) {
        text.drop_last()
    } else {
        text
    }
}

/// A text without the `-` it begins with, however many.
pub open spec fn without_minus(text: Text) -> Text
    decreases text.len(),
{
    if text.len() > 0 && text[0] == '-' {
        without_minus(text.skip(1))
    } else {
        text
    }
}

/// How the index reads a text beside a date that is none as `date_in` has them: a number is
/// milliseconds, but one of four digits a year. What begins with a year and goes on, has
/// date math or is digits with points is for the index; anything else is no date.
pub closed spec fn loose_in(text: Text) -> Loose {
    let bare = without_minus(text);
    if bare.len() < text.len() && bare.len() == 4 {
        // "A year before the first."
        Loose::Index
    } else if bare.len() > 0 && leading(bare) == bare.len() {
        match int_in(text) {
            Some(n) => Loose::Millis(n as i64),
            None => Loose::Index,
        }
    } else if leading(bare) >= 4 || has_maths(text) || (forall|i: int|
        0 <= i < bare.len() ==> '0' <= #[trigger] bare[i] <= '9' || bare[i] == '.') {
        Loose::Index
    } else {
        Loose::Never
    }
}

} // verus!

/// Whether a text begins with another.
#[verus_spec(r =>
    ensures
        r == begins(text@, with@),
)]
pub(crate) fn begins_with(text: &str, with: &str) -> bool {
    let (s, of) = (characters(text), characters(with));
    if s.len() < of.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len() <= s@.len(),
            s@ == text@,
            of@ == with@,
            forall|k: int| 0 <= k < i ==> s@[k] == #[trigger] of@[k],
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if s[i] != of[i] {
            proof! { assert(text@.take(with@.len() as int)[i as int] == s@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(s@.take(of@.len() as int) =~= of@); }
    true
}

/// Whether a text is from `now`, or has date math in it.
#[verus_spec(r =>
    ensures
        r == has_maths(text@),
)]
pub(crate) fn in_maths(text: &str) -> bool {
    if begins_with(text, "now") {
        return true;
    }
    let s = characters(text);
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            s@ == text@,
            forall|k: int| 0 <= k && k + 1 < i && k + 1 < s@.len() ==> !(#[trigger] s@[k] == '|' && s@[k + 1] == '|'),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        if s[i - 1] == '|' && s[i] == '|' {
            proof! {
                let k = i - 1;
                assert(text@[k] == '|' && text@[k + 1] == '|');
            }
            return true;
        }
        i += 1;
    }
    false
}

/// A number without the suffix that Java reads after one.
#[verus_spec(r =>
    ensures
        r@ == unsuffixed(text@),
)]
pub(crate) fn plain_number(text: &str) -> String {
    let s = characters(text);
    if s.is_empty() || !matches!(s[s.len() - 1], 'd' | 'D' | 'f' | 'F') {
        return text.to_owned();
    }
    let plain = part(s.as_slice(), 0, s.len() - 1);
    proof! { assert(plain@ =~= text@.drop_last()); }
    if begins_with(&plain, "0x") {
        text.to_owned()
    } else {
        plain
    }
}

/// Where a text goes on after the `-` it begins with.
#[verus_spec(r =>
    ensures
        r <= s@.len(),
        without_minus(s@) == s@.skip(r as int),
)]
fn after_minus(s: &[char]) -> usize {
    let mut i = 0;
    proof! { assert(s@.skip(0) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            without_minus(s@) == without_minus(s@.skip(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() && s[i] == '-' {
        proof! { assert(s@.skip(i as int).skip(1) =~= s@.skip(i + 1)); }
        i += 1;
    }
    i
}

/// Whether a text is digits and points from a place on.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        r == forall|i: int| 0 <= i < s@.skip(from as int).len() ==> '0' <= #[trigger] s@.skip(from as int)[i] <= '9' || s@.skip(from as int)[i] == '.',
)]
fn parted(s: &[char], from: usize) -> bool {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s@.len(),
            forall|k: int| 0 <= k < i - from ==> '0' <= #[trigger] s@.skip(from as int)[k] <= '9' || s@.skip(from as int)[k] == '.',
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        proof! { assert(s@.skip(from as int)[i - from] == s@[i as int]); }
        if !(s[i].is_ascii_digit() || s[i] == '.') {
            return false;
        }
        i += 1;
    }
    true
}

/// How the index reads a text beside a date that no format of ours reads.
#[verus_spec(r =>
    ensures
        r == loose_in(text@),
)]
pub(crate) fn loose(text: &str) -> Loose {
    let s = characters(text);
    let at = after_minus(s.as_slice());
    let (many, year) = (s.len() - at, digits(s.as_slice(), at) - at);
    if at > 0 && many == 4 {
        Loose::Index
    } else if many > 0 && year == many {
        match int(text) {
            Some(n) => Loose::Millis(n),
            None => Loose::Index,
        }
    } else if year >= 4 || in_maths(text) || parted(s.as_slice(), at) {
        Loose::Index
    } else {
        Loose::Never
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_text_begins_with_another() {
        for (text, with) in [("_id", "_"), ("gl2_x", "gl2_"), ("a", "a"), ("a", "")] {
            assert!(begins_with(text, with), "{text}");
        }
        for (text, with) in [
            ("source_ip", "_"),
            ("a_gl2_b", "gl2_"),
            ("gl2", "gl2_"),
            ("", "_"),
        ] {
            assert!(!begins_with(text, with), "{text}");
        }
    }

    #[test]
    fn a_number_loses_the_suffix_of_java() {
        for (text, number) in [
            ("5d", "5"),
            ("5D", "5"),
            ("1.5f", "1.5"),
            ("5F", "5"),
            ("5", "5"),
            ("5e", "5e"),
            ("0x1f", "0x1f"),
            ("0xd", "0xd"),
            // Only a small `x`.
            ("0Xd", "0X"),
            ("5L", "5L"),
            ("d", ""),
            ("", ""),
        ] {
            assert_eq!(plain_number(text), number, "{text}");
        }
    }

    #[test]
    fn date_math_is_from_now_or_after_bars() {
        for of in ["now", "now-1d", "2024||/d", "||", "a||", "nowhere"] {
            assert!(in_maths(of), "{of}");
        }
        for not in ["", "no", "a|b|", "2024-03-06", "|", "a now"] {
            assert!(!in_maths(not), "{not}");
        }
    }

    #[test]
    fn the_index_reads_more_dates_than_a_module() {
        for (text, millis) in [
            ("12345", 12_345),
            ("-12345", -12_345),
            ("5", 5),
            ("2024", 2024),
            ("-5", -5),
        ] {
            assert_eq!(loose(text), Loose::Millis(millis), "{text}");
        }
        for index in [
            "",
            "-2024",
            "-abcd",
            "--5",
            "---12345",
            "99999999999999999999",
            "2024-W10",
            "20240306T10",
            "2024a",
            "now/d",
            "a||b",
            "1.5",
            "-1.5",
            "10.0.0.1",
        ] {
            assert_eq!(loose(index), Loose::Index, "{index}");
        }
        for never in ["abc", "202a", "-abc", "-202a5", "yesterday", "1:2", "1+2"] {
            assert_eq!(loose(never), Loose::Never, "{never}");
        }
    }
}
