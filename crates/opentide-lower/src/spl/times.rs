//! What the code of [`super::time`] reads of a time modifier, and that it is what
//! [`terms::moment`](super::meaning::terms::moment) gives.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::{is_ascii_digit, to_ascii_lowercase};

#[cfg(verus_keep_ghost)]
use super::meaning::terms::{self, nanos};
#[cfg(verus_keep_ghost)]
use super::time::Unit;

verus! {

// ---- Units and amounts
/// The unit of the meaning that a unit of the code is.
pub(super) open spec fn step_of(by: Unit) -> terms::Unit {
    match by {
        Unit::Seconds(each) => terms::Unit::Fixed(each * nanos()),
        Unit::Days(days) => terms::Unit::Days(days as int),
        Unit::Month => terms::Unit::Months(1),
        Unit::Year => terms::Unit::Months(12),
    }
}

/// The lengths that the code's units have.
pub(super) open spec fn a_unit(by: Unit) -> bool {
    match by {
        Unit::Seconds(each) => each == 1 || each == 60 || each == 3600,
        Unit::Days(days) => days == 1 || days == 7,
        _ => true,
    }
}

/// A text with its capitals `A` to `Z` small.
pub(super) open spec fn small(s: Text) -> Text {
    s.map_values(|c: char| to_ascii_lowercase(c))
}

/// How many an amount says: the digits at its start, one where there is none.
pub(super) open spec fn counted(s: Text) -> int {
    if leading(s) == 0 {
        1
    } else {
        digits_value(s.take(leading(s) as int)) as int
    }
}

/// Digits up to a place where they end are the digits at the start.
pub(super) proof fn lemma_leading_is(s: Text, many: int)
    requires
        0 <= many <= s.len(),
        forall|i: int| 0 <= i < many ==> is_ascii_digit(#[trigger] s[i]),
        many < s.len() ==> !is_ascii_digit(s[many]),
    ensures
        leading(s) == many,
    decreases s.len(),
{
    if many > 0 {
        assert(is_ascii_digit(s[0]));
        let rest = s.skip(1);
        assert forall|i: int| 0 <= i < many - 1 implies is_ascii_digit(#[trigger] rest[i]) by {
            assert(rest[i] == s[i + 1]);
        }
        lemma_leading_is(rest, many - 1);
    }
}

/// The digits at the start of a text are digits, and no digit follows them.
pub(super) proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> is_ascii_digit(#[trigger] s[i]),
        leading(s) < s.len() ==> !is_ascii_digit(s[leading(s) as int]),
    decreases s.len(),
{
    if s.len() > 0 && is_ascii_digit(s[0]) {
        let rest = s.skip(1);
        lemma_leading(rest);
        assert forall|i: int| 0 <= i < leading(s) implies is_ascii_digit(#[trigger] s[i]) by {
            if i > 0 {
                assert(rest[i - 1] == s[i]);
            }
        }
    }
}

/// More digits write no smaller number.
pub(super) proof fn lemma_more_digits(s: Text, few: int, many: int)
    requires
        0 <= few <= many <= s.len(),
    ensures
        digits_value(s.take(few)) <= digits_value(s.take(many)),
    decreases many - few,
{
    if few < many {
        lemma_more_digits(s, few, many - 1);
        assert(s.take(many).drop_last() =~= s.take(many - 1));
    }
}

/// One digit more.
pub(super) proof fn lemma_one_digit(s: Text, at: int)
    requires
        0 <= at < s.len(),
        is_ascii_digit(s[at]),
    ensures
        digits_value(s.take(at + 1)) == 10 * digits_value(s.take(at)) + (s[at] as int - 48),
{
    assert(s.take(at + 1).drop_last() =~= s.take(at));
}

/// Where the digits up to a place write more than 64 bits hold, so do all of them.
pub(super) proof fn lemma_past(s: Text, at: int)
    requires
        0 <= at < s.len(),
        forall|i: int| 0 <= i <= at ==> is_ascii_digit(#[trigger] s[i]),
    ensures
        leading(s) > at,
        digits_value(s.take(at + 1)) <= digits_value(s.take(leading(s) as int)),
{
    lemma_leading(s);
    if leading(s) <= at {
        assert(is_ascii_digit(s[leading(s) as int]));
    }
    lemma_more_digits(s, at + 1, leading(s) as int);
}

} // verus!
