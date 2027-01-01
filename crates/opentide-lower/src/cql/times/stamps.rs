//! Whether a query reads what `parseTimestamp()` writes beside its value (see
//! [`super::super::meaning::times::reads_stamps`]).
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::ascii_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{reads_stamps, stamp_read_at, stands_at};

/// Whether a word stands in some letters from a place.
#[verus_spec(r =>
    requires
        i <= of@.len(),
    ensures
        r == stands_at(of@, i as int, word@),
)]
fn stands(of: &[char], i: usize, word: &str) -> bool {
    let wanted = characters(word);
    if wanted.len() > of.len() - i {
        return false;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= wanted@.len(),
            wanted@ == word@,
            of@.len() <= usize::MAX,
            i + wanted@.len() <= of@.len(),
            forall|k: int| 0 <= k < j ==> of@[i + k] == #[trigger] word@[k],
        decreases wanted@.len() - j
    ))]
    while j < wanted.len() {
        if of[i + j] != wanted[j] {
            proof! { assert(of@.subrange(i as int, i + word@.len())[j as int] != word@[j as int]); }
            return false;
        }
        j += 1;
    }
    proof! { assert(of@.subrange(i as int, i + word@.len()) =~= word@); }
    true
}

/// The letters, those from A to Z made small.
#[verus_spec(r => ensures r@ == of@.map_values(|c: char| ascii_lower(c)))]
#[expect(clippy::cast_possible_truncation, reason = "a letter from A to Z")]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "Verus has no specification of `is_ascii_uppercase`"
)]
fn made_small(of: &[char]) -> Vec<char> {
    let mut made: Vec<char> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            made@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] made@[k] == ascii_lower(of@[k]),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        let c = of[i];
        made.push(if matches!(c, 'A'..='Z') {
            (c as u32 + 32) as u8 as char
        } else {
            c
        });
        i += 1;
    }
    proof! { assert(made@ =~= of@.map_values(|c: char| ascii_lower(c))); }
    made
}

/// Whether a query names `@timezone` or `@error`, or has a function of a part of a
/// time, as the meaning has it.
#[verus_spec(r => ensures r == reads_stamps(query@))]
pub(super) fn holds_stamps(query: &str) -> bool {
    let of = characters(query);
    let small = made_small(&of);
    let many = of.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many,
            many == of@.len(),
            of@ == query@,
            small@ == query@.map_values(|c: char| ascii_lower(c)),
            forall|k: int| 0 <= k < i ==> !#[trigger] stamp_read_at(query@, k),
        decreases many - i
    ))]
    while i < many {
        if stands(&of, i, "@timezone")
            || stands(&of, i, "@error")
            || stands(&small, i, "time:") && !(many - i >= 5 && stands(&small, i + 5, "dayofmonth"))
        {
            proof! { assert(stamp_read_at(query@, i as int)); }
            return true;
        }
        i += 1;
    }
    proof! {
        letters();
        assert forall|k: int| !#[trigger] stamp_read_at(query@, k) by {
            if k >= many {
                assert(!stamp_read_at(query@, k));
            }
        }
    }
    false
}

verus! {

/// None of the words is empty, so none stands after the last letter.
proof fn letters()
    ensures
        "@timezone"@.len() > 0,
        "@error"@.len() > 0,
        "time:"@.len() > 0,
{
    reveal_strlit("@timezone");
    reveal_strlit("@error");
    reveal_strlit("time:");
}

} // verus!
