//! The proofs of the full-text matches.

#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

verus! {

/// The name of the box of a match no node says.
pub(super) open spec fn match_name(phrase: bool) -> Text {
    if phrase {
        "MATCH_PHRASE"@
    } else {
        "MATCH"@
    }
}

/// What the engine answers of such a match, as a truth value.
pub(super) open spec fn match_box(e: Env, phrase: bool, a: Value, b: Value) -> Truth {
    meaning::as_truth(answer(e, match_name(phrase), seq![a, b]))
}

/// A part of a second is written by one more character or by those before it.
pub(super) proof fn lemma_fraction_push(s: Text, c: char)
    ensures
        meaning::has_fraction(s.push(c)) == (meaning::has_fraction(s) || c == '.' || c == ','),
{
    let longer = s.push(c);
    assert forall|x: char| #[trigger] longer.contains(x) <==> s.contains(x) || x == c by {
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(longer[i] == x);
        }
        if x == c {
            assert(longer[s.len() as int] == x);
        }
    }
}

} // verus!
