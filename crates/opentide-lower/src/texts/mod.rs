//! What a text of a query is read as: a number, a time, a move of the time of the
//! run, an address or a network, a version.
//!
//! Each is a definition, in the words of `opentide-semantics` where the module has
//! the same thing, and a function that is proved to follow it. What Elasticsearch
//! reads was measured (9.5.6, `_validate/query?explain`), and what it reads that no
//! definition here has is no reading: the lowering then asks the index.

pub mod address;
#[cfg(verus_keep_ghost)]
pub mod groups;
pub mod loose;
pub mod number;
pub mod time;
pub mod words;

#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::category;
use vstd::prelude::*;

verus! {

/// Whether Unicode calls a character a letter: its category is one of `L`. A mark that
/// `char::is_alphabetic` takes too, `U+0345`, is none, and to the analyzer none either.
pub open spec fn letter(c: char) -> bool {
    category(c).0 == 'L'
}

} // verus!

/// Whether a character is a letter.
#[verus_spec(r =>
    ensures
        r == letter(c),
)]
pub(crate) fn is_letter(c: char) -> bool {
    opentide_mir::category(c).0 == 'L'
}

/// The text behind the `(?i)` a pattern starts with, where it does.
#[verus_spec(r =>
    ensures
        r is Some == "(?i)"@.is_prefix_of(pattern@),
        r matches Some(rest) ==> rest@ == pattern@.skip(4),
)]
pub(crate) fn behind_flag(pattern: &str) -> Option<&str> {
    proof! { reveal_strlit("(?i)"); }
    let len = pattern.unicode_len();
    let flagged = len >= 4
        && pattern.get_char(0) == '('
        && pattern.get_char(1) == '?'
        && pattern.get_char(2) == 'i'
        && pattern.get_char(3) == ')';
    if flagged {
        proof! { assert("(?i)"@ =~= pattern@.subrange(0, 4)); }
        Some(pattern.substring_char(4, len))
    } else {
        proof! {
            if "(?i)"@.is_prefix_of(pattern@) {
                let start = pattern@.subrange(0, 4);
                assert(start[0] == '(' && start[1] == '?' && start[2] == 'i' && start[3] == ')');
            }
        }
        None
    }
}
