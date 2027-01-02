//! `mv-apply` of a pipeline that makes its rows anew (#5243): one that groups, counts, or takes
//! the first rows, over the elements of each row's lists.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::value::Text;
use vstd::prelude::*;

mod alone;
pub(in crate::kql) mod base;
pub(in crate::kql) mod covered;
pub(in crate::kql) mod full;
pub(in crate::kql) mod listed;
mod parted;
pub(in crate::kql) mod plan;
pub(in crate::kql) mod read;
mod returned;
mod run;
pub(in crate::kql) mod shaped;
mod stands;
mod tight;
pub(in crate::kql) mod walked;

verus! {

/// The parameter that a column's value is passed in as.
pub(in crate::kql) open spec fn param_of(name: Text) -> Text {
    "row::"@ + name
}

/// The column that holds what is passed in of a column.
pub(in crate::kql) open spec fn hides(name: Text) -> Text {
    "param::"@ + param_of(name)
}

} // verus!
