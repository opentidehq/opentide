//! What a stage asks of a row: a field, a value, a condition.
//!
//! What is proved: a field, an expression and an argument are worth what `meaning` says of
//! them at every row of a flow with these columns, and each is what a field may hold.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Expr};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{RunId, Scope, Site};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::true_when;

use super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::expr::has_value;
#[cfg(verus_keep_ghost)]
use super::flow::bridge::{lemma_fit_sees, lemma_worth_there};
#[cfg(verus_keep_ghost)]
use super::flow::columns::settled;
#[cfg(verus_keep_ghost)]
use super::flow::{Says, Shape, asked, fit, holds_field, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Layout, arg_value, expr_arg, field, is_number, value};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::read::calls::value_of_call;
use super::{Columns, DEPTH, Lowerer};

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

/// What has a value wherever it is seen has it at every row of a flow with these columns,
/// and it is what a field may hold.
proof fn lemma_valued_there(l: Lowerer<'_>, cols: Columns, term: Term, ty: Ty, says: Says)
    requires
        has_value(l.place(cols), term, ty, says),
    ensures
        worth_there(l.plans(), l.query@, cols.layout(), term, says),
        holds_field(l.plans(), l.query@, cols.layout(), says, ty is Num),
{
    lemma_plans_vendors(l);
    let place = l.place(cols);
    let (names, query, cols) = (l.plans(), l.query@, cols.layout());
    lemma_worth_there(names, query, cols, term, says);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies ({
        let v = says(asked(ground(w), query, cols, row));
        settled(v) && one_string(v) && (ty is Num ==> numeral(v) || v is Missing)
    }) by {
        let here = Scope { row, ..Scope::empty(Site { run: RunId::Nth(0), way: Seq::empty() }) };
        let s = Shape {
            query,
            cols,
            by: |g: Ground, a: Record, b: Record| true,
            also: |g: Ground, r: Record| true,
        };
        assert(fit(ground(w), s, row));
        lemma_fit_sees(w, names, s, row, here);
        assert(place.sees(asked(ground(w), query, cols, row), w, here));
    }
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
        proof_decl! { let ghost depth = self.depth as nat; }
        let (term, ty) = self.value(of, cols);
        proof! {

            lemma_valued_there(*self, *cols, term, ty, |q: Asked| value(q, *of, depth));

        }
        (term, matches!(ty, Ty::Num))
    }

    /// The value of a function, and whether it is a number. `None` where the call is not
    /// lowered.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(v) ==> worth_there(old(self).plans(), old(self).query@, cols.layout(), v.0, value_of_call(*call, old(self).depth as nat))
                && holds_field(old(self).plans(), old(self).query@, cols.layout(), value_of_call(*call, old(self).depth as nat), v.1),
    )]
    pub(super) fn call_valued(&mut self, call: &Call, cols: &Columns) -> Option<(Term, bool)> {
        proof_decl! { let ghost depth = self.depth as nat; }
        if self.depth >= DEPTH {
            return None;
        }
        let (term, ty) = self.function_worth(call, cols)?;
        proof! { lemma_valued_there(*self, *cols, term, ty, value_of_call(*call, depth)); }
        Some((term, matches!(ty, Ty::Num)))
    }

    /// The value of an argument, a bare word being its text, and whether it is a number.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            !is_list(*of) ==> worth_there(old(self).plans(), old(self).query@, cols.layout(), r.0, |q: Asked| arg_value(q, *of, old(self).depth as nat)),
            !is_list(*of) ==> holds_field(old(self).plans(), old(self).query@, cols.layout(), |q: Asked| arg_value(q, *of, old(self).depth as nat), r.1),
    )]
    pub(super) fn argued(&mut self, of: &Arg, cols: &Columns) -> (Term, bool) {
        proof_decl! { let ghost depth = self.depth as nat; }
        let (term, ty) = self.arg_text(of, cols);
        proof! {
            if !is_list(*of) {
            lemma_valued_there(*self, *cols, term, ty, |q: Asked| arg_value(q, *of, depth));
            }
        }
        (term, matches!(ty, Ty::Num))
    }

    /// The value of an argument that is an expression, a bare word being a field.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            !is_list(*of) ==> worth_there(old(self).plans(), old(self).query@, cols.layout(), r.0, |q: Asked| expr_arg(q, *of, old(self).depth as nat)),
            !is_list(*of) ==> holds_field(old(self).plans(), old(self).query@, cols.layout(), |q: Asked| expr_arg(q, *of, old(self).depth as nat), r.1),
    )]
    pub(super) fn evaluated(&mut self, of: &Arg, cols: &Columns) -> (Term, bool) {
        proof_decl! { let ghost depth = self.depth as nat; }
        let (term, ty) = self.arg_value(of, cols);
        proof! {
            if !is_list(*of) {
            lemma_valued_there(*self, *cols, term, ty, |q: Asked| expr_arg(q, *of, depth));
            }
        }
        (term, matches!(ty, Ty::Num))
    }
}
