//! `mode` and `ignoreCase` of `match()` for an exact lookup: `mode` is not written or is
//! "string", and `ignoreCase` is either value (functions-match).

use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::super::written::{given, switched, text_written};

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::spelled;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::switch;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// `mode` is not written, or is "string".
#[verifier::opaque]
pub open spec fn string_mode(args: Seq<(Text, Arg)>) -> bool {
    argument(args, "mode"@) matches Some(a) ==> spelled(a) == Some("string"@)
}

} // verus!

#[verus_spec(r =>
    ensures
        r matches Some(ignore) ==> string_mode(args_of(*call)) && switch(
            args_of(*call),
            "ignoreCase"@,
            false,
        ) == Some(ignore),
)]
pub(super) fn string_mode_written(call: &Call) -> Option<bool> {
    proof! { reveal(string_mode); }
    let ignore = switched(call, "ignoreCase", false)?;
    let Some(mode) = given(call, "mode") else {
        return Some(ignore);
    };
    let mode = text_written(mode)?;
    proof! { reveal_strlit("string"); }
    if mode.as_str() == "string" {
        Some(ignore)
    } else {
        None
    }
}
