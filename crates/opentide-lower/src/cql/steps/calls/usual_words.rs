//! `mode` and `ignoreCase` of `match()` written with what they are without them: "string"
//! and false (functions-match). The steps for an exact lookup take such a call too.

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

/// Whether values are compared as they are without either parameter.
#[verifier::opaque]
pub open spec fn usual_words(args: Seq<(Text, Arg)>) -> bool {
    &&& argument(args, "mode"@) matches Some(a) ==> spelled(a) == Some("string"@)
    &&& switch(args, "ignoreCase"@, false) == Some(false)
}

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

#[verus_spec(r =>
    ensures
        r ==> usual_words(args_of(*call)),
)]
pub(super) fn usual_words_written(call: &Call) -> bool {
    proof! { reveal(usual_words); }
    let Some(false) = switched(call, "ignoreCase", false) else {
        return false;
    };
    let Some(mode) = given(call, "mode") else {
        return true;
    };
    let Some(mode) = text_written(mode) else {
        return false;
    };
    proof! { reveal_strlit("string"); }
    mode.as_str() == "string"
}
