//! What a text of a query is read as: a number, a time, a move of the time of the
//! run, an address or a network, a version.
//!
//! Each is a definition, in the words of `opentide-semantics` where the module has
//! the same thing, and a function that is proved to follow it. What Elasticsearch
//! reads was measured (9.5.6, `_validate/query?explain`), and what it reads that no
//! definition here has is no reading: the lowering then asks the index.

pub mod address;
pub mod number;
pub mod time;
pub mod words;

use vstd::prelude::*;

verus! {

/// Whether Unicode calls a character a letter, as the standard library has it.
pub uninterp spec fn letter(c: char) -> bool;

} // verus!

/// Whether a character is a letter.
// unproved(library): what Unicode calls a letter is the standard library's table
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == letter(c),
)]
pub(crate) fn is_letter(c: char) -> bool {
    c.is_alphabetic()
}
