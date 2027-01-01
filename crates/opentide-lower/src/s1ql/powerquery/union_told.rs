//! What the queries of a `join` and a `union` give, and that a `union` has the rows of each.
//!
//! [`given_by`] is what a plan gives that has the columns of a query under their new names:
//! the rows of a table that the query may give, each at its place. `join_told` starts from it
//! too.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Branch, Start};
use opentide_semantics::value::{Text, holds};
use vstd::prelude::*;

use super::flows::{Hunting, Knows, Ordering, carried, flows, is_plain, orders};
use super::meaning::combine::{given_names, gives_row};
use super::meaning::{Flow, Hunted, pipeline};
use super::rows_told::texts_of;
use crate::form::{Order, Plan, Value as _};
use crate::told::plans::Names;

verus! {

// ---- The table of one query
/// Whether each name is one that a command may give a column.
pub open spec fn all_plain(names: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < names.len() ==> is_plain(#[trigger] names[i])
}

/// Whether the rows of a table are what a query gives of the rows of its table, each at its
/// place. A column that the query gives is there in each, also where it has no value: its name
/// is then never read as a part of another column.
pub open spec fn gives_rows(s: Hunted, of: Branch, sub: Flow, f: Flow) -> bool {
    &&& f.rows.len() == sub.rows.len()
    &&& forall|r: int|
        0 <= r < f.rows.len() ==> gives_row(s, of, sub, r, (#[trigger] f.rows[r]).cols)
    &&& forall|r: int, j: int|
        0 <= r < f.rows.len() && 0 <= j < of.columns@.len() ==> holds(
            (#[trigger] f.rows[r]).cols,
            #[trigger] given_names(of)[j],
        )
}

/// Whether the rows of a table stand by what those of another do.
pub open spec fn stands_as(sub: Flow, f: Flow) -> bool {
    &&& f.ways == sub.ways
    &&& f.rows.len() == sub.rows.len()
    &&& forall|r: int| 0 <= r < f.rows.len() ==> (#[trigger] f.rows[r]).rank == sub.rows[r].rank
}

/// What a query of a `join` or a `union` may give, in the order of its table where that is
/// asked for.
pub open spec fn given_by(of: Branch, ordered: bool) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow|
        exists|sub: Flow| #[trigger]
            pipeline(s, of.hunt, false, sub) && gives_rows(s, of, sub, f) && (ordered ==> stands_as(
                sub,
                f,
            ))
}

/// What is known of the table of a query that carries its order.
pub open spec fn with_carried(of: Knows) -> Knows {
    Knows { keys: Ordering::By(carried(of.keys)), ..of }
}

/// Whether a plan gives the rows of a query, and an order reads the one that they are in, for
/// a `join`, where that is asked for: not by one that takes every match. `names` are the query's columns,
/// where those of the order are beside them.
pub open spec fn is_ranked(
    plan: Plan,
    order: Order,
    names: Option<Vec<String>>,
    plans: Names,
    hunting: Hunting,
    of: Branch,
    ordered: bool,
) -> bool {
    &&& names matches Some(names) ==> texts_of(names@) == given_names(of)
    &&& exists|known: Knows| #[trigger]
        flows(plan.formal(), plans, hunting, known, given_by(of, ordered)) && (ordered ==> orders(
            order,
            plans,
            hunting,
            known,
        ))
}

} // verus!
