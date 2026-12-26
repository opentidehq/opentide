//! The chain of stages: what stays of a flow from one stage to the next.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, has_all, lemma_named_table, lemma_table_less, table_of};

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A plan that has been given a name is the same flow by that name.
pub proof fn lemma_named_flow(
    j: formal::Json,
    r: formal::Json,
    name: Text,
    of: Names,
    more: Names,
    s: Shape,
    may: May,
)
    requires
        flows(j, of, s, may),
        refers(r, name),
        has_all(more, of),
        more.plans.len() == of.plans.len() + 1,
        more.plans.last() == (name, j),
    ensures
        flows(r, more, s, may),
{
    let sat = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert(table_of(j, of, sat)) by {
        reveal(table_of);
    }
    lemma_named_table(j, r, name, of, more, sat);
    assert(flows(r, more, s, may)) by {
        reveal(table_of);
    }
}

} // verus!
