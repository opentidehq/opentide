//! What a stage asks of a row: a field, a value, a condition.
//!
//! The functions behind these are proved with CQL's conditions and values. Until that
//! proof is here, each stands for what it will say.
//!
//! Verus: pending #5245
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Expr, Filter};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Given, Kind};
use vstd::prelude::*;

use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::true_when;

use super::expr::Ty;
use super::filter::Cond;
#[cfg(verus_keep_ghost)]
use super::flow::bridge::{lemma_true_there, lemma_worth_there};
#[cfg(verus_keep_ghost)]
use super::flow::{asked, holds_field, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Layout, arg_value, field, holds, is_number, value};
use super::{Columns, Lowerer};

verus! {

/// Whether a condition holds of the rows that fit the columns when `says` does.
pub open spec fn true_there(
    names: Names,
    query: Seq<char>,
    cols: Layout,
    test: crate::form::Predicate,
    says: spec_fn(Asked) -> bool,
) -> bool {
    forall|w: opentide_semantics::meaning::World, here: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row)
            ==> #[trigger] true_when(w, test, here, says(asked(ground(w), query, cols, here.row)))
}

/// Whether an argument is a list written `[…]`, which no field holds.
pub open spec fn is_list(arg: Arg) -> bool {
    arg.is matches Given::Expr(x) && x.is is Array
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The column that holds a field, and whether it is a number.
    #[verus_spec(r =>
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r.0, |q: Asked| field(q, name@)),
            forall|q: Asked| q.cols == cols.layout() && r.1 ==> #[trigger] is_number(q, name@),
    )]
    pub(super) fn field(&self, name: &str, cols: &Columns, at: ByteSpan) -> (Term, bool) {
        let r = self.read(name, cols, at);
        proof! {
            lemma_plans_vendors(*self);
            lemma_worth_there(self.plans(), self.query@, cols.layout(), r.0, |q: Asked| field(q, name@));
        }
        r
    }

    /// The value of an expression, and whether it is a number.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            worth_there(old(self).plans(), old(self).query@, cols.layout(), r.0, |q: Asked| value(q, *of, old(self).depth as nat)),
            holds_field(old(self).plans(), old(self).query@, cols.layout(), |q: Asked| value(q, *of, old(self).depth as nat), r.1),
    )]
    pub(super) fn valued(&mut self, of: &Expr, cols: &Columns) -> (Term, bool) {
        let (term, ty) = self.value(of, cols);
        (term, ty == Ty::Num)
    }

    /// The value of an argument, and whether it is a number.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            worth_there(old(self).plans(), old(self).query@, cols.layout(), r.0, |q: Asked| arg_value(q, *of, old(self).depth as nat)),
            !is_list(*of) ==> holds_field(old(self).plans(), old(self).query@, cols.layout(), |q: Asked| arg_value(q, *of, old(self).depth as nat), r.1),
    )]
    pub(super) fn argued(&mut self, of: &Arg, cols: &Columns) -> (Term, bool) {
        let (term, ty) = self.arg_value(of, cols);
        (term, ty == Ty::Num)
    }

    /// A condition. What its named groups add to a row stands beside it, and nothing is
    /// said of that here.
    #[verus_spec(r =>
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            true_there(old(self).plans(), old(self).query@, cols.layout(), r.test, |q: Asked| holds(q, *of, old(self).depth as nat)),
    )]
    pub(super) fn tested(&mut self, of: &Filter, cols: &Columns) -> Cond {
        proof_decl! { let ghost was = *self; }
        let r = self.condition(of, cols);
        proof! {
            lemma_plans_vendors(was);
            lemma_true_there(was.plans(), was.query@, cols.layout(), r.test, |q: Asked| holds(q, *of, was.depth as nat));
        }
        r
    }
}
