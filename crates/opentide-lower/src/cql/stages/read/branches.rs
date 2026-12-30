//! `case { }` and `match { }` as stages.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Matched, Pipeline};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::Layout;

verus! {

/// `case { … ; … }`.
pub uninterp spec fn case_means(
    query: Text,
    before: Layout,
    branches: Seq<Pipeline>,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool;

/// `field match { … => … ; … }`.
pub uninterp spec fn match_means(
    query: Text,
    before: Layout,
    field: Arg,
    branches: Seq<Matched>,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool;

} // verus!
