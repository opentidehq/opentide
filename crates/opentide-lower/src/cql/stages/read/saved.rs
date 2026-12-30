//! A call of a saved search as a stage.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::Layout;

verus! {

/// `$name(…)`, where the call starts at `at`.
pub uninterp spec fn saved_means(
    query: Text,
    before: Layout,
    at: ByteSpan,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool;

} // verus!
