//! What the terms of a `search` mean: for which events a condition holds, and which
//! window its times set.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::On;
use vstd::prelude::*;

verus! {

/// Whether a condition of `search` holds. Not written yet (#5244): nothing is known
/// of it.
pub uninterp spec fn holds(on: On, of: plain::Asked) -> bool;

} // verus!
