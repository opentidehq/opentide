//! `IN`: of values, of tuples and of a query. The first two are proved; the third waits for
//! the whole query.
//!
//! Verus: pending #5242

use opentide_esql::reading::{Expr, Pipeline, Says};

#[cfg(verus_keep_ghost)]
use super::among_proof::{
    among_stands, casing_reads_proved, in_box, in_handled, lemma_proved_among,
    lemma_truth_in_asked, lemma_truth_in_asked_not, lemma_truth_in_text, lemma_truth_listed_plain,
    lemma_truth_tupled, not_asked_text, operands_proved, reads_proved_in,
};
use super::compared::equal;
#[cfg(verus_keep_ghost)]
use super::compared_proof::lemma_box_asks;
use super::condition::{as_condition, negated_if};
use super::expr::{Lower, Stands, pure, pure_of, terms};
#[cfg(verus_keep_ghost)]
use super::fits::{all_proved, keeps, proved, truth_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_term, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

/// The text of the condition `NOT (…)` over a part, which the engine is asked where
/// an `IN` stands right under a `NOT`.
#[verus_spec(r =>
    ensures
        r@ == not_asked_text(of@),
)]
fn not_text(of: &str) -> String {
    let mut name = "NOT (".to_owned();
    name.push_str(of);
    name.push(')');
    proof! {
        reveal_strlit("NOT (");
        assert(name@ =~= "NOT ("@ + of@.push(')'));
    }
    name
}

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// `IN`, with its values, a query or tuples.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            // What the engine is asked says what `meaning` does, whatever stands in
            // the `IN`; else what stands in it, and what a casing reads, is proved.
            in_handled(*expr, stands) && in_box(*expr)
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
            reads_proved_in(*expr, stands) && among_stands(*expr, Stands { under_not, ..stands })
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    pub(super) fn one_of(&mut self, expr: &Expr, under_not: bool, stands: Stands) -> Predicate {
        match &expr.says {
            Says::InTuples(left, negated) => {
                self.tupled(expr, left.as_slice(), *negated, under_not, stands)
            }
            Says::InQuery(left, negated, sub) => self.in_queried(left, *negated, sub, stands),
            Says::In(..) => self.listed(expr, under_not, stands),
            _ => {
                let of = self.value(expr, stands);
                as_condition(of)
            }
        }
    }

    /// `IN` of tuples: Elasticsearch 9.5.6 refuses it, so what is asked is
    /// never answered. The engine is asked of the values before it.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            expr.says matches Says::InTuples(ops, n) && ops@ == left@ && n == negated,
        ensures
            keeps(*old(self), *final(self)),
            all_proved(left@) ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    fn tupled(
        &mut self,
        expr: &Expr,
        left: &[Expr],
        negated: bool,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        // Only the contract tells whether the `IN` stands under a `NOT`.
        let _ = under_not;
        proof_decl! { let ghost before = *self; }
        let values = self.values(left, stands);
        proof_decl! { let ghost vals = values@; }
        let args = terms(values);
        proof_decl! { let ghost written = args@; }
        let asked = pure("IN", args);
        proof_decl! { let ghost call_of = asked; }
        let boxed = Term::boxed(asked);
        proof_decl! { let ghost boxed_of = boxed; }
        let place = self.s.place(expr.at);
        let term = boxed.at(place, self.s.via());
        proof_decl! { let ghost placed = term; }
        let of = Predicate::truth(term);
        proof_decl! { let ghost made = of; }
        let r = negated_if(negated, of);
        proof! {
            reveal_strlit("IN");
            if all_proved(left@) {
                assert forall|x: means::Term| #[trigger] says_term(boxed_of.formal(), x) implies asks(
                    x,
                    "IN"@,
                    written,
                ) by {
                    lemma_box_asks(call_of, x, written);
                }
                assert forall|p: means::Predicate| #[trigger] crate::made::says(made.formal(), p) implies (p matches means::Predicate::Truth(x)
                    && says_term(boxed_of.formal(), x)) by {
                    if let means::Predicate::Truth(x) = p {
                        lemma_dressed_term(placed.formal(), boxed_of.formal(), x);
                    }
                }
                lemma_truth_tupled(
                    before, vals, written, boxed_of, made, r, *expr, left@, negated, under_not,
                    stands,
                );
            }
        }
        r
    }

    /// `x IN (FROM …)`: whether the value is in the one column that the query gives.
    // unproved(pending #5242): the values of that column are what the query gives, for which
    // `in_subquery` (`stats.rs`) writes a plan of its own. The proof needs that plan's
    // contract (`Lower::subquery`, as `whole` has it of a query) and ties it to
    // `meaning::one_column`, which is uninterpreted. Until then `fits::waits` leaves every
    // `InQuery` out of the theorem.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn in_queried(
        &mut self,
        left: &Expr,
        negated: bool,
        sub: &Pipeline,
        stands: Stands,
    ) -> Predicate {
        let left = self.value(left, stands);
        let of = self.in_subquery(left, sub);
        negated_if(negated, of)
    }

    /// `IN` of values. A casing beside one text, or beside what names no
    /// column, is not computed: the engine takes `IN` of one value for `==` and
    /// compares the casing as it does. Else each value is compared as `==`
    /// compares.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            in_handled(*expr, stands) && in_box(*expr)
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
            expr.says is In && reads_proved_in(*expr, stands)
                && among_stands(*expr, Stands { under_not, ..stands })
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    fn listed(&mut self, expr: &Expr, under_not: bool, stands: Stands) -> Predicate {
        let Says::In(left, negated, parts) = &expr.says else {
            let of = self.value(expr, stands);
            return as_condition(of);
        };
        proof_decl! { let ghost before = *self; }
        if let Some(r) = self.in_casing(expr, left, *negated, parts.as_slice(), under_not, stands) {
            return r;
        }
        self.compared_with_each(expr, left, *negated, parts.as_slice(), under_not, stands)
    }

    /// An `IN` that is no `==` of a casing: its values, each compared with the
    /// one on its left.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            expr.says matches Says::In(xx, n, vv) && *xx == *left && vv@ == parts@ && n == negated,
            !in_handled(*expr, stands),
        ensures
            keeps(*old(self), *final(self)),
            reads_proved_in(*expr, stands) && among_stands(*expr, Stands { under_not, ..stands })
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    fn compared_with_each(
        &mut self,
        expr: &Expr,
        left: &Expr,
        negated: bool,
        parts: &[Expr],
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        let _ = (expr, under_not);
        proof_decl! { let ghost before = *self; }
        let first = self.value(left, stands);
        proof_decl! { let ghost given = first; let ghost mid = *self; }
        let values = self.values(parts, stands);
        proof_decl! { let ghost vals = values@; }
        let of = equal(first, values);
        proof_decl! { let ghost made = of; }
        let r = negated_if(negated, of);
        proof! {
            if reads_proved_in(*expr, stands)
                && among_stands(*expr, Stands { under_not, ..stands })
            {
                lemma_truth_listed_plain(
                    before, mid, given, vals, made, r, *expr, *left, parts@, negated, under_not,
                    stands,
                );
            }
        }
        r
    }

    /// `IN` of one value that is a casing, or has one beside it: `TO_LOWER(s)
    /// IN ("k")` and `"k" IN (TO_LOWER(s))` are `==` of them, as `recased` has
    /// it. Beside a text the casing is not computed: the engine compares `s`
    /// with it, ignoring the case of ASCII, and where the text is in the other
    /// case it answers without a comparison. Beside what is no text and names no
    /// column the engine is asked the `IN` as the query writes it. `None` where
    /// the `IN` is not one of these.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(200))]
    #[verus_spec(r =>
        requires
            expr.says matches Says::In(xx, n, vv) && *xx == *left && vv@ == parts@ && n == negated,
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(_) ==> in_handled(*expr, stands),
            r is None ==> !in_handled(*expr, stands),
            // What the engine is asked says what `meaning` does, whatever stands in
            // the `IN`; the casing is read where what it reads is proved.
            r matches Some(p) ==> (in_box(*expr)
                ==> truth_of(*old(self), p, *expr, Stands { under_not, ..stands })),
            r matches Some(p) ==> (casing_reads_proved(*expr)
                ==> truth_of(*old(self), p, *expr, Stands { under_not, ..stands })),
    )]
    fn in_casing(
        &mut self,
        expr: &Expr,
        left: &Expr,
        negated: bool,
        parts: &[Expr],
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        if parts.len() != 1 || stands.several {
            return None;
        }
        let right = &parts[0];
        let (read, lower, says) = match (self.cased(left), self.cased(right)) {
            (Some((read, lower)), other) if other.is_none() || !right.has_name => {
                (read, lower, right)
            }
            (other, Some((read, lower))) if other.is_none() || !left.has_name => {
                (read, lower, left)
            }
            _ => return None,
        };
        proof_decl! { let ghost before = *self; }
        match self.string(says) {
            Some(text) => {
                let r = self.equal_in_case(read, lower, &text, negated, under_not, stands);
                proof! {
                    if casing_reads_proved(*expr) {
                        // What is read under the casing is proved.
                        assert(proved(*read));
                        assert(parts@ =~= seq![*right]);
                        lemma_truth_in_text(
                            before, r, *expr, *left, *right, *read, lower, negated, text@,
                            under_not, stands,
                        );
                    }
                }
                Some(r)
            }
            None if !matches!(says.says, Says::Null) && !says.has_name => {
                if under_not {
                    // Right under a `NOT` the engine rewrites the test (`NOT
                    // TO_LOWER(s) == "K"` asks whether `s` has a value), which is
                    // not the `not` of what it answers to the `IN`: it is asked
                    // the `NOT` too.
                    let name = not_text(&self.of(expr.at));
                    let row = vec![Argument::Row];
                    proof! { assert(row@ =~= seq![Argument::Row]); }
                    let asked = pure_of(&name, row);
                    proof_decl! { let ghost call_of = asked; }
                    let boxed = Term::boxed(asked);
                    proof_decl! { let ghost boxed_of = boxed; }
                    let term = boxed.at(self.s.place(expr.at), self.s.via());
                    proof_decl! { let ghost placed = term; }
                    let inner = Predicate::truth(term);
                    proof_decl! { let ghost made = inner; }
                    let of = Predicate::not(inner);
                    proof! {
                        assert forall|p: means::Predicate| #[trigger] crate::made::says(made.formal(), p) implies (p matches means::Predicate::Truth(x)
                            && says_term(boxed_of.formal(), x)) by {
                            if let means::Predicate::Truth(x) = p {
                                lemma_dressed_term(placed.formal(), boxed_of.formal(), x);
                            }
                        }
                        lemma_truth_in_asked_not(before, made, of, boxed_of, call_of, *expr, stands);
                    }
                    return Some(of);
                }
                let asked = self.opaque(expr);
                proof_decl! { let ghost boxed = asked.term; }
                let term = asked.term.at(self.s.place(expr.at), self.s.via());
                proof_decl! { let ghost placed = term; }
                let of = Predicate::truth(term);
                proof! {
                    assert forall|p: means::Predicate| #[trigger] crate::made::says(of.formal(), p) implies (p matches means::Predicate::Truth(x)
                        && says_term(boxed.formal(), x)) by {
                        if let means::Predicate::Truth(x) = p {
                            lemma_dressed_term(placed.formal(), boxed.formal(), x);
                        }
                    }
                    lemma_truth_in_asked(before, of, boxed, *expr, under_not, stands);
                }
                Some(of)
            }
            None => None,
        }
    }
}
