//! `mode` and `ignoreCase` of `match()`: `mode` is not written, "string" or "cidr", and
//! `ignoreCase` is either value (functions-match).

use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::super::written::{given, switched, text_written};

#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::mode_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::Mode;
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

/// `mode` is written as this mode: "string" may be left out, and no step lowers "glob"
/// through here.
#[verifier::opaque]
pub open spec fn mode_said(args: Seq<(Text, Arg)>, mode: Mode) -> bool {
    match mode {
        Mode::Exact => string_mode(args),
        Mode::Cidr => argument(args, "mode"@) matches Some(a) && spelled(a) == Some("cidr"@),
        Mode::Glob => false,
    }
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

/// Whether `mode` is "cidr", and `ignoreCase`; `None` for "glob" and what is not read.
#[verus_spec(r =>
    ensures
        r matches Some((cidr, ignore)) ==> mode_said(args_of(*call), mode_of(cidr)) && switch(
            args_of(*call),
            "ignoreCase"@,
            false,
        ) == Some(ignore),
)]
pub(super) fn mode_written(call: &Call) -> Option<(bool, bool)> {
    proof! {
        reveal(mode_said);
        reveal(string_mode);
    }
    let ignore = switched(call, "ignoreCase", false)?;
    let Some(mode) = given(call, "mode") else {
        return Some((false, ignore));
    };
    let mode = text_written(mode)?;
    proof! {
        reveal_strlit("string");
        reveal_strlit("cidr");
    }
    if mode.as_str() == "string" {
        Some((false, ignore))
    } else if mode.as_str() == "cidr" {
        Some((true, ignore))
    } else {
        None
    }
}
