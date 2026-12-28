//! What the expressions of `eval` and `where` mean.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::table::Column;
#[cfg(verus_keep_ghost)]
use super::{Layout, On};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

verus! {

/// What an expression gives. A time is a time, as in [`field`](super::field). Not
/// written yet (#5244): nothing is known of it.
pub uninterp spec fn value(on: On, of: plain::Expr) -> Value;

/// Whether an expression holds as a condition. Not written yet (#5244).
pub uninterp spec fn truth(on: On, of: plain::Expr) -> bool;

/// What is known of the value of an expression from the search alone. Not written
/// yet (#5244).
pub uninterp spec fn known(cols: Layout, of: plain::Expr) -> Column;

} // verus!
