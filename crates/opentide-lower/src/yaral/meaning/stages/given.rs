//! What a condition and a value of a query mean, as the stages use them. They are defined beside
//! the meaning of conditions; here they are only named.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Part;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::Asked;

verus! {

/// Whether a condition holds where it is asked.
pub uninterp spec fn holds(q: Asked, part: Part, depth: nat) -> bool;

/// The value of an expression where it is asked.
pub uninterp spec fn value(q: Asked, part: Part, depth: nat) -> Value;

} // verus!
