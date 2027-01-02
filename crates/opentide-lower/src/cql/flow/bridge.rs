//! A row of a flow is one that development's contracts speak of: where a flow has a row and
//! the run is one the plans are told in, [`Place::sees`] holds of it (`cql::seen`).
//!
//! `flow::sound` says of a row what `seen::sound` does: a column that is no array holds one
//! string, and a column of an array its elements.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use crate::form::{Predicate, Term};
use crate::told::plans::{Ground, Names, ground, has_plans};
use crate::told::{true_when, worth};

use super::super::asks::true_there;
use super::super::meaning::{Asked, Layout};

use super::super::seen::Place;
use super::{Says, Shape, asked, fit, sound, vendors, worth_there};

verus! {

/// A row of a flow, where the plans are told, is seen at a place of the module that has
/// the row.
pub proof fn lemma_fit_sees(w: World, names: Names, s: Shape, row: Record, here: Scope)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
        fit(ground(w), s, row),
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

/// What is worth something at every place that sees what is asked of it is worth it at every
/// row of a flow with these columns.
pub proof fn lemma_worth_there(names: Names, query: Text, cols: Layout, t: Term, says: Says)
    requires
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            (Place { query, cols }).sees(q, w, s) ==> worth(w, t, s, says(q)),
    ensures
        worth_there(names, query, cols, t, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        t,
        here,
        says(asked(ground(w), query, cols, here.row)),
    ) by {
        let s = Shape {
            query,
            cols,
            by: |g: Ground, a: Record, b: Record| true,
            also: |g: Ground, r: Record| true,
        };
        assert(fit(ground(w), s, here.row));
        lemma_fit_sees(w, names, s, here.row, here);
    }
}

/// The same of a term that is worth it where the run has what the plans ask, as a box is.
pub proof fn lemma_worth_planned(names: Names, query: Text, cols: Layout, t: Term, says: Says)
    requires
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            (Place { query, cols }).sees(q, w, s) && has_plans(w, names) ==> worth(
                w,
                t,
                s,
                says(q),
            ),
    ensures
        worth_there(names, query, cols, t, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        t,
        here,
        says(asked(ground(w), query, cols, here.row)),
    ) by {
        let s = Shape {
            query,
            cols,
            by: |g: Ground, a: Record, b: Record| true,
            also: |g: Ground, r: Record| true,
        };
        assert(fit(ground(w), s, here.row));
        lemma_fit_sees(w, names, s, here.row, here);
    }
}

/// The same of a condition.
pub proof fn lemma_true_there(
    names: Names,
    query: Text,
    cols: Layout,
    test: Predicate,
    says: spec_fn(Asked) -> bool,
)
    requires
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            (Place { query, cols }).sees(q, w, s) ==> true_when(w, test, s, says(q)),
    ensures
        true_there(names, query, cols, test, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies true_when(
        w,
        test,
        here,
        says(asked(ground(w), query, cols, here.row)),
    ) by {
        let s = Shape {
            query,
            cols,
            by: |g: Ground, a: Record, b: Record| true,
            also: |g: Ground, r: Record| true,
        };
        assert(fit(ground(w), s, here.row));
        lemma_fit_sees(w, names, s, here.row, here);
    }
}

} // verus!
