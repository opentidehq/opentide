//! The rows of the right side of a `join()` of any number of fields: those that
//! [`joins_all`](super::joins_all) says, from the three nodes over the subquery.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::joins_all::{Joining, joinable, kept_rows, right_plan, sets_right};
#[cfg(verus_keep_ghost)]
use super::{May, Shape, flows, sits};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

verus! {

/// The rows of the right side, from the nodes over the subquery: the subquery's table,
/// the places of its rows that are read, those of the rows that are kept, and the rows.
#[verifier::external_body]
pub(in crate::cql) proof fn lemma_right_rows(
    w: World,
    j_sub: formal::Json,
    names: Names,
    t: Shape,
    sub_may: May,
    a: Joining,
    of: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
) -> (r: (Table, Seq<int>, Seq<int>, Table))
    requires
        flows(j_sub, names, t, sub_may),
        has_plans(w, names),
        joinable(a),
        right_plan(p, j_sub, a, of),
        sets_right(names, t, a, of),
    ensures
        sits(ground(w), t, sub_may, r.0),
        table(w, p, at) == Ok::<Table, Stop>(r.3),
        kept_rows(ground(w), t, a, r.0, r.1, r.2, r.3),
{
    arbitrary()
}

} // verus!
