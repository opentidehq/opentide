//! A row of a flow is one that development's contracts speak of: where a flow has a row and
//! the run is one the plans are told in, [`Place::sees`] holds of it (`cql::seen`).
//!
//! `flow::sound` says less of a row than `seen::sound`: it lets a column that is no array hold
//! a list, and it has no word on a name that begins with `$`. Those two, and nothing else,
//! are the hypotheses of [`lemma_fit_sees`]. A stage that proves them of the rows it makes
//! restates `sound` so that they follow (#5245, S0 step 2).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, own, value_at};
use vstd::prelude::*;

use crate::told::plans::{Names, ground, has_plans};

use super::super::meaning::{Layout, column_of};
use super::super::seen::{Place, no_dollar_written, one_string};
use super::{Shape, asked, fit, sound, vendors};

verus! {

/// What `seen` asks of a row beyond what a flow knows: a column that is no array holds one
/// string, and so does the id.
pub open spec fn one_strings(cols: Layout, row: Record) -> bool {
    &&& forall|name: opentide_semantics::value::Text|
        !own(name) && !cols.lists.contains(name) ==> one_string(#[trigger] value_at(row, name))
    &&& !cols.changed ==> one_string(value_at(row, "$id"@))
}

/// A row of a flow, where the plans are told, is seen at a place of the module that has
/// the row.
pub proof fn lemma_fit_sees(w: World, names: Names, s: Shape, row: Record, here: Scope)
    requires
        has_plans(w, names),
        forall|g: crate::told::plans::Ground| #[trigger] (names.given)(g) ==> vendors(g),
        fit(ground(w), s, row),
        one_strings(s.cols, row),
        no_dollar_written(s.cols),
        here.row == row,
    ensures
        (Place { query: s.query, cols: s.cols }).sees(
            asked(ground(w), s.query, s.cols, row),
            w,
            here,
        ),
{
    let g = ground(w);
    assert(vendors(g));
    assert(sound(g, s.query, s.cols, row));
}

} // verus!
