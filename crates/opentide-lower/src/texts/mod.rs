//! What a text of a query is read as: a number, a time, a move of the time of the
//! run, an address or a network, a version.
//!
//! Each is a definition, in the words of `opentide-semantics` where the module has
//! the same thing, and a function that is proved to follow it. What Elasticsearch
//! reads was measured (9.5.6, `_validate/query?explain`), and what it reads that no
//! definition here has is no reading: the lowering then asks the index.

pub mod address;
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
