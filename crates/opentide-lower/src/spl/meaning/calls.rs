//! What the functions of `eval` and `where` mean, by the values of their arguments.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::On;
#[cfg(verus_keep_ghost)]
use super::values::Made;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

/// What a call of a function gives; none where it is Splunk's own answer (a box).
/// No function is written yet (#5244).
pub(in crate::spl) open spec fn given(
    on: On,
    name: Text,
    args: Seq<Made>,
    written: Seq<plain::Expr>,
) -> Option<Made> {
    None
}

} // verus!
