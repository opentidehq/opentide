//! That a `join` puts the rows of its queries together on their keys.
//!
//! [`joined_by`] is what the plan of the first queries gives: the rows after the last of them,
//! by the steps of the meaning. Each [`super::Making::pair`] is one step more.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::Join;
use opentide_semantics::value::Record;
use vstd::prelude::*;

use super::meaning::combine::{gives_row, step_at};
use super::meaning::{Flow, Hunted, pipeline};

verus! {

// ---- The rows after the first queries
/// Whether these are the tables of the first `n` queries of a `join`, and the rows after each.
pub open spec fn first_steps(
    s: Hunted,
    of: Join,
    n: int,
    subs: Seq<Flow>,
    steps: Seq<Seq<Record>>,
) -> bool {
    &&& 0 < n == subs.len() == steps.len()
    &&& forall|i: int| 0 <= i < n ==> pipeline(s, of.queries@[i].hunt, false, #[trigger] subs[i])
    &&& steps[0].len() == subs[0].rows.len()
    &&& forall|r: int|
        0 <= r < steps[0].len() ==> gives_row(s, of.queries@[0], subs[0], r, #[trigger] steps[0][r])
    &&& forall|i: int| 1 <= i < n ==> #[trigger] step_at(s, of, subs, steps, i)
}

/// The columns of the rows of a table.
pub open spec fn records(f: Flow) -> Seq<Record> {
    Seq::new(f.rows.len(), |k: int| f.rows[k].cols)
}

/// What the first `n` queries of a `join` may give, joined.
pub open spec fn joined_by(of: Join, n: int) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow|
        exists|subs: Seq<Flow>, steps: Seq<Seq<Record>>| #[trigger]
            first_steps(s, of, n, subs, steps) && steps[n - 1] == records(f)
}

} // verus!
