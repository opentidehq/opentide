//! Comparisons and patterns of what `TO_LOWER` and `TO_UPPER` give, which the
//! engine reads without computing the call, and `LIKE` and `RLIKE`.
//!
//! Verus: pending #5242

use opentide_esql::reading::{Compare, Expr, Like, Says};

#[cfg(verus_keep_ghost)]
use super::cased_proof::{
    agrees_cased, argument, ascii_text, cased_said, casing_of, casing_side, in_case_of,
    lemma_ascii_push, lemma_cased_test, lemma_reads_under, lemma_reads_under_step,
    lemma_recased_asked, lemma_recased_asked_not, lemma_recased_dressed, lemma_recased_text,
    lemma_two_box, reads_proved, reads_under,
};
use super::compared::test;
#[cfg(verus_keep_ghost)]
use super::compared_proof::{lemma_box_asks, single_test, terms_of, tests_these};
#[cfg(verus_keep_ghost)]
use super::compared_said::{
    lemma_none_beside, lemma_none_guard, lemma_none_taken, reads_no_casing,
};
use super::condition::negated_if;
#[cfg(verus_keep_ghost)]
use super::condition_proof::{
    lemma_stays_dressed, lemma_stays_literal, lemma_stays_not, lemma_stays_present,
    lemma_stays_truth_of,
};
use super::expr::{Lower, Stands, constant, pure};
#[cfg(verus_keep_ghost)]
use super::fits::{compare_of, covered, fits, keeps, proved, steady, truth_of, written_only};
#[cfg(verus_keep_ghost)]
use super::fits::{said_of, steady_under};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::value::{Ty, Val};
use crate::eql::value::{Folded, folded};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_term, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::as_known;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{asks, there, value_in};
use crate::words::{Case, Dialect, Span, Truth, Wildcards};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

/// Why what `TO_LOWER` or `TO_UPPER` reads is left out.
#[verus_verify]
const IN_THE_OTHER_CASE: &str = "no text in one letter case is equal to one in the other";

#[verus_verify]
impl Lower<'_> {
    /// What a call of `TO_LOWER` or `TO_UPPER` reads under every such call, and
    /// whether the outer one is the first: the engine compares that
    /// (`unwrapCase`).
    #[verus_spec(r =>
        ensures
            match r {
                Some((read, lower)) => meaning::is_casing(*of) && casing_of(*of, lower) && reads_under(*of, *read)
                    && !meaning::is_casing(*read),
                None => !meaning::is_casing(*of),
            },
    )]
    #[expect(clippy::while_let_loop, reason = "the proof takes what ends the loop")]
    pub(super) fn cased<'e>(&self, of: &'e Expr) -> Option<(&'e Expr, bool)> {
        let (mut read, lower) = self.casing(of)?;
        proof! { lemma_reads_under(*of); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant_except_break
                reads_under(*of, *read),
            ensures
                reads_under(*of, *read) && !meaning::is_casing(*read),
            decreases *read,
        ))]
        loop {
            let Some((inner, _)) = self.casing(read) else {
                break;
            };
            proof! { lemma_reads_under_step(*of, *read); }
            read = inner;
        }
        Some((read, lower))
    }

    /// The argument of a call of `TO_LOWER` or `TO_UPPER`, and whether it is the
    /// first.
    #[expect(clippy::unused_self, reason = "one of the conditions")]
    #[verus_spec(r =>
        ensures
            match r {
                Some((x, lower)) => meaning::is_casing(*of) && casing_of(*of, lower)
                    && *x == argument(*of),
                None => !meaning::is_casing(*of),
            },
    )]
    fn casing<'e>(&self, of: &'e Expr) -> Option<(&'e Expr, bool)> {
        proof! { reveal_strlit("to_lower"); reveal_strlit("to_upper"); assert("to_lower"@[3] != "to_upper"@[3]); }
        let Says::Call(call) = &of.says else {
            return None;
        };
        if call.args.len() != 1 || matches!(call.args[0].says, Says::Star | Says::Options) {
            return None;
        }
        let name = call.name.as_str();
        if name == "to_lower" {
            Some((&call.args[0], true))
        } else if name == "to_upper" {
            Some((&call.args[0], false))
        } else {
            None
        }
    }

    /// The call of `TO_LOWER` or `TO_UPPER` that a part of an `OR` tests for
    /// equality, and the texts: `==`, `IN`, and patterns that are each one same
    /// text, which the engine writes as `==` before any other rule
    /// (`ReplaceRegexMatch.java`).
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(super) fn tested<'e>(&self, part: &'e Expr) -> Option<(&'e Expr, Vec<String>)> {
        match &part.says {
            Says::Compare(Compare::Eq, left, right) => {
                if self.cased(left).is_some()
                    && let Some(text) = self.string(right)
                {
                    return Some((left, vec![text]));
                }
                if self.cased(right).is_some()
                    && let Some(text) = self.string(left)
                {
                    return Some((right, vec![text]));
                }
                None
            }
            Says::In(of, false, values) => {
                self.cased(of)?;
                Some((of, self.strings(values)?))
            }
            Says::Like(like) if !like.is_not => {
                self.cased(&like.of)?;
                let text = one_plain(&self.strings(&like.patterns)?, like.is_regex)?;
                Some((&like.of, vec![text]))
            }
            _ => None,
        }
    }

    /// `TO_LOWER(x) == "a"`, which the engine does not compute: it compares
    /// `x` and ignores the letter case of ASCII, and where the text is in the
    /// other case it answers without a comparison: `==` is false, and `!=`, which
    /// it makes of a `NOT` before that, asks whether `x` has a value.
    #[verus_verify(spinoff_prover, rlimit(60))]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(p) ==> (compare_of(*expr, operator, *left, *right) && reads_proved(casing_side(*left, *right))
                ==> truth_of(*old(self), p, *expr, Stands { under_not, ..stands })),
            // Where nothing is made of it, the engine reads no casing in the comparison,
            // bar the one that an `OR` of equalities computes.
            r is None ==> reads_no_casing(operator, *left, *right, stands.several, under_not),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn recased(
        &mut self,
        expr: &Expr,
        operator: Compare,
        left: &Expr,
        right: &Expr,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        // An `OR` of equalities is one `IN`, whose casing the engine computes
        // (`stands.several`); under a `NOT` it is read as where it stands alone.
        if (stands.several && !under_not && matches!(operator, Compare::Eq))
            || !matches!(operator, Compare::Eq | Compare::Ne)
        {
            proof! { lemma_none_guard(operator, *left, *right, stands.several, under_not); }
            return None;
        }
        // A side that names no column is what the other is compared with, also
        // where it is a casing itself: `TO_LOWER(s) == TO_LOWER("K")`.
        let cased_left = self.cased(left);
        let cased_right = self.cased(right);
        let take_right = cased_left.is_some() && (cased_right.is_none() || !right.has_name);
        let take_left =
            !take_right && cased_right.is_some() && (cased_left.is_none() || !left.has_name);
        let (read, lower, says) = match (cased_left, cased_right) {
            (Some((read, lower)), _) if take_right => (read, lower, right),
            (_, Some((read, lower))) if take_left => (read, lower, left),
            _ => {
                proof! { lemma_none_taken(operator, *left, *right, stands.several, under_not); }
                return None;
            }
        };
        proof_decl! {
            let ghost before = *self;
            let ghost whole = Stands { under_not, ..stands };
            let ghost casing = casing_side(*left, *right);
        }
        if let Some(text) = self.string(says) {
            return Some(self.equal_text(
                expr, operator, left, right, read, lower, says, &text, under_not, stands,
            ));
        }
        // The engine compares with that too, and not with the computed
        // casing, so it is asked the comparison as the query writes it.
        // The box is at the comparison, so it holds every part of it.
        if !matches!(says.says, Says::Null) && !says.has_name {
            return Some(
                self.asked_comparison(expr, operator, left, right, says, under_not, stands),
            );
        }
        proof! {
            if take_right {
                lemma_none_beside(operator, *left, *right, *left, *right, stands.several, under_not);
            } else {
                lemma_none_beside(operator, *right, *left, *left, *right, stands.several, under_not);
            }
        }
        None
    }

    /// A casing compared with a text, which the engine compares with `read`
    /// and not with the computed casing (`equal_in_case`).
    #[expect(
        clippy::too_many_arguments,
        reason = "the contract names the parts of the comparison"
    )]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            operator is Eq || operator is Ne,
            (casing_side(*left, *right) == *left && *says == *right)
                || (casing_side(*left, *right) == *right && *says == *left),
            !stands.several || under_not || !(operator is Eq),
            !meaning::is_casing(*says) || !says.has_name,
            meaning::is_casing(casing_side(*left, *right)),
            casing_of(casing_side(*left, *right), lower),
            reads_under(casing_side(*left, *right), *read),
            !meaning::is_casing(*read),
            meaning::text_literal(*says) == Some(text@),
        ensures
            keeps(*old(self), *final(self)),
            compare_of(*expr, operator, *left, *right) && reads_proved(casing_side(*left, *right))
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names them")
    )]
    fn equal_text(
        &mut self,
        expr: &Expr,
        operator: Compare,
        left: &Expr,
        right: &Expr,
        read: &Expr,
        lower: bool,
        says: &Expr,
        text: &str,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost casing = casing_side(*left, *right);
        }
        let differ = matches!(operator, Compare::Ne);
        let of = self.equal_in_case(read, lower, text, differ, under_not, stands);
        proof! {
            if reads_proved(casing) {
                assert(proved(*read));
                lemma_recased_text(before, of, *expr, operator, *left, *right, casing, *says, *read, lower, differ, text@, under_not, stands);
            }
        }
        proof_decl! { let ghost made = of; }
        let r = of.at(self.s.place(expr.at), self.s.via());
        proof! {
            assert forall|w: World, at: Scope, t: Truth|
                #![trigger stays_truth(w, made, at, t)]
                stays_truth(w, made, at, t) implies stays_truth(w, r, at, t) by {
                lemma_stays_dressed(w, r, made, at, t);
            }
            if reads_proved(casing) {
                lemma_recased_dressed(before, r, made, *expr, operator, *left, *right, under_not, stands);
            }
        }
        r
    }

    /// The comparison of a casing with what is no text and names no column, as
    /// the query writes it, which the engine compares with and not with the
    /// computed casing: a box at the comparison, which holds every part of it.
    #[expect(
        clippy::too_many_arguments,
        reason = "the contract names the parts of the comparison"
    )]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            operator is Eq || operator is Ne,
            (casing_side(*left, *right) == *left && *says == *right)
                || (casing_side(*left, *right) == *right && *says == *left),
            meaning::is_casing(casing_side(*left, *right)),
            meaning::text_literal(*says) is None,
            !(says.says is Null),
            !says.has_name,
        ensures
            keeps(*old(self), *final(self)),
            compare_of(*expr, operator, *left, *right) && reads_proved(casing_side(*left, *right))
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names them")
    )]
    fn asked_comparison(
        &mut self,
        expr: &Expr,
        operator: Compare,
        left: &Expr,
        right: &Expr,
        says: &Expr,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost casing = casing_side(*left, *right);
        }
        let of = if under_not {
            // The engine reads the `NOT` before the comparison: it asks the box of
            // `NOT` and the comparison, which the `not` of this gives back.
            let asked = self.opaque_not(expr);
            proof_decl! { let ghost boxed = asked.term; }
            let term = asked.term.at(self.s.place(expr.at), self.s.via());
            proof_decl! { let ghost placed = term; }
            let there = Predicate::truth(term);
            proof_decl! { let ghost truth = there; }
            let of = Predicate::not(there);
            proof! {
                assert forall|p: means::Predicate| #[trigger] crate::made::says(truth.formal(), p) implies (p matches means::Predicate::Truth(x)
                    && says_term(boxed.formal(), x)) by {
                    if let means::Predicate::Truth(x) = p {
                        lemma_dressed_term(placed.formal(), boxed.formal(), x);
                    }
                }
                lemma_recased_asked_not(before, of, truth, boxed, *expr, operator, *left, *right, casing, *says, stands);
            }
            of
        } else {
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
                lemma_recased_asked(before, of, boxed, *expr, operator, *left, *right, casing, *says, under_not, stands);
            }
            of
        };
        proof_decl! { let ghost made = of; }
        let r = of.at(self.s.place(expr.at), self.s.via());
        proof! {
            assert forall|w: World, at: Scope, t: Truth|
                #![trigger stays_truth(w, made, at, t)]
                stays_truth(w, made, at, t) implies stays_truth(w, r, at, t) by {
                lemma_stays_dressed(w, r, made, at, t);
            }
            if reads_proved(casing) {
                lemma_recased_dressed(before, r, made, *expr, operator, *left, *right, under_not, stands);
            }
        }
        r
    }

    /// Whether what `read` gives, in the case the call puts it in, is a text.
    /// What `under_not` gives stands under a `not`.
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*read) ==> forall|q: Asked, w: World, at: Scope, casing: Expr|
                #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, *read), says@, differ, under_not))]
                fits(*old(self), q, w, at) && covered(q, stands.choosing, *read) && steady(q, stands, *read)
                    && !written_only(*read) && casing_of(casing, lower)
                    && agrees_cased(q, casing, meaning::value(q, *read), says@, lower)
                    ==> stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, *read), says@, differ, under_not)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn equal_in_case(
        &mut self,
        read: &Expr,
        lower: bool,
        says: &str,
        differ: bool,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost of_read = *read;
        }
        let place = read.outer;
        let read = self.value(read, stands);
        proof_decl! { let ghost given = read; }
        if !in_case(says, lower) {
            return match (differ, under_not) {
                (true, false) => {
                    let r = Predicate::present(read.term);
                    proof! {
                        if proved(of_read) {
                            assert forall|q: Asked, w: World, at: Scope, casing: Expr|
                                #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not))]
                                fits(before, q, w, at) && covered(q, stands.choosing, of_read) && steady(q, stands, of_read)
                                    && !written_only(of_read) && casing_of(casing, lower)
                                    && agrees_cased(q, casing, meaning::value(q, of_read), says@, lower)
                                    implies stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not)) by {
                                let x = meaning::value(q, of_read);
                                assert(stays_worth(w, given.term, at, x));
                                lemma_stays_present(w, r, given.term, at, x);
                            }
                        }
                    }
                    r
                }
                (false, true) => {
                    let there_is = Predicate::present(read.term);
                    proof_decl! { let ghost present = there_is; }
                    let r = Predicate::not(there_is);
                    proof! {
                        if proved(of_read) {
                            assert forall|q: Asked, w: World, at: Scope, casing: Expr|
                                #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not))]
                                fits(before, q, w, at) && covered(q, stands.choosing, of_read) && steady(q, stands, of_read)
                                    && !written_only(of_read) && casing_of(casing, lower)
                                    && agrees_cased(q, casing, meaning::value(q, of_read), says@, lower)
                                    implies stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not)) by {
                                let x = meaning::value(q, of_read);
                                assert(stays_worth(w, given.term, at, x));
                                lemma_stays_present(w, present, given.term, at, x);
                                lemma_stays_not(w, r, present, at, as_known(there(x)));
                            }
                        }
                    }
                    r
                }
                (differ, _) => {
                    self.s.leave_out(place, IN_THE_OTHER_CASE);
                    let r = Predicate::literal(if differ { Truth::True } else { Truth::False });
                    proof! {
                        if proved(of_read) {
                            assert forall|q: Asked, w: World, at: Scope, casing: Expr|
                                #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not))]
                                fits(before, q, w, at) && covered(q, stands.choosing, of_read) && steady(q, stands, of_read)
                                    && !written_only(of_read) && casing_of(casing, lower)
                                    && agrees_cased(q, casing, meaning::value(q, of_read), says@, lower)
                                    implies stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not)) by {
                                lemma_stays_literal(w, r, at, if differ { Truth::True } else { Truth::False });
                            }
                        }
                    }
                    r
                }
            };
        }
        if ascii_only(says) {
            let text = constant(Constant::Text(says.to_owned()), Ty::Text);
            proof_decl! { let ghost value = text; }
            let values = vec![text];
            proof! { assert(values@ =~= seq![value]); }
            let folds = Op::Eq(Some(Choice::of(Case::Ascii)));
            proof_decl! { let ghost op = folds; }
            let of = test(read, folds, values);
            proof_decl! { let ghost made = of; }
            // Only a test has a flag for `!=`.
            let r = if differ { of.negated() } else { of };
            proof! {
                assert(terms_of(seq![value]) =~= seq![value.term]);
                assert(single_test(given, seq![value]) == !given.one) by {
                    assert(seq![value][0] == value);
                }
                let single = !given.one;
                let first = choose|first: Predicate| #[trigger] tests_these(made, first, given.term, op, seq![value.term], single);
                assert(tests_these(made, first, given.term, op, seq![value.term], single));
                if proved(of_read) {
                    assert forall|q: Asked, w: World, at: Scope, casing: Expr|
                        #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not))]
                        fits(before, q, w, at) && covered(q, stands.choosing, of_read) && steady(q, stands, of_read)
                            && !written_only(of_read) && casing_of(casing, lower)
                            && agrees_cased(q, casing, meaning::value(q, of_read), says@, lower)
                            implies stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not)) by {
                        let x = meaning::value(q, of_read);
                        assert(stays_worth(w, given.term, at, x));
                        assert(stays_worth(w, value.term, at, Value::Str(says@)));
                        lemma_cased_test(w, q, r, given.term, value.term, !given.one, differ, first, made, op, at, x, says@);
                    }
                }
            }
            return r;
        }
        let text = Term::text(says);
        proof_decl! { let ghost word = text; }
        let args = vec![read.term, text];
        proof_decl! { let ghost written = args@; }
        let asked = pure("equal in any case", args);
        proof_decl! { let ghost call_of = asked; }
        let boxed = Term::boxed(asked);
        proof_decl! { let ghost asked_of = boxed; }
        let of = Predicate::truth(boxed);
        proof_decl! { let ghost made = of; }
        let r = if differ { Predicate::not(of) } else { of };
        proof! {
            reveal_strlit("equal in any case");
            assert forall|x: means::Term| #[trigger] says_term(asked_of.formal(), x) implies asks(x, "equal in any case"@, written) by {
                lemma_box_asks(call_of, x, written);
            }
            if proved(of_read) {
                assert forall|q: Asked, w: World, at: Scope, casing: Expr|
                    #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not))]
                    fits(before, q, w, at) && covered(q, stands.choosing, of_read) && steady(q, stands, of_read)
                        && !written_only(of_read) && casing_of(casing, lower)
                        && agrees_cased(q, casing, meaning::value(q, of_read), says@, lower)
                        implies stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, of_read), says@, differ, under_not)) by {
                    let x = meaning::value(q, of_read);
                    assert(stays_worth(w, given.term, at, x));
                    let b = meaning::boxed(q, "equal in any case"@, seq![x, Value::Str(says@)]);
                    lemma_two_box(w, asked_of, "equal in any case"@, written, given.term, word, at, x, says@);
                    lemma_stays_truth_of(w, made, asked_of, at, b);
                    if differ {
                        lemma_stays_not(w, r, made, at, meaning::as_truth(b));
                    }
                }
            }
        }
        r
    }

    /// `LIKE` and `RLIKE`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn like(
        &mut self,
        expr: &Expr,
        like: &Like,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        let patterns = self.strings(&like.patterns);
        if let Some(of) = self.like_cased(like, patterns.as_ref(), under_not, stands) {
            return of;
        }
        let of = self.value(&like.of, stands);
        let Some(patterns) = patterns else {
            return self.like_computed(expr, like, of, stands);
        };
        let every = every_text(&patterns, like.is_regex);
        if every.is_none() {
            let mut args = vec![of.term];
            let mut i = 0;
            while i < patterns.len() {
                args.push(Term::text(&patterns[i]));
                i += 1;
            }
            let of = Predicate::truth(Term::boxed(pure("RLIKE", args)));
            return negated_if(like.is_not, of);
        }
        if matches!(every, Some(true)) {
            return negated_if(like.is_not, Predicate::present(of.term));
        }
        let op = if like.is_regex {
            let case = Choice::of(Case::Exact);
            Op::Regex(case, Dialect::Lucene, "s", Span::Whole)
        } else {
            Op::Glob(Choice::of(Case::Exact), Wildcards::StarMark)
        };
        let of = test(of, op, texts(&patterns));
        if like.is_not { of.negated() } else { of }
    }

    /// The texts that some expressions are, where each is one.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn strings(&self, parts: &[Expr]) -> Option<Vec<String>> {
        let mut texts = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            texts.push(self.string(&parts[i])?);
            i += 1;
        }
        Some(texts)
    }

    /// A `LIKE` of patterns that the engine cannot read: a box.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn like_computed(&mut self, expr: &Expr, like: &Like, of: Val, stands: Stands) -> Predicate {
        let mut args = vec![of.term];
        let mut i = 0;
        while i < like.patterns.len() {
            args.push(self.value(&like.patterns[i], stands).term);
            i += 1;
        }
        let of = pure(if like.is_regex { "RLIKE" } else { "LIKE" }, args);
        let place = self.s.place(expr.at);
        let of = Predicate::truth(Term::boxed(of).at(place, self.s.via()));
        negated_if(like.is_not, of)
    }

    /// `LIKE` of a `TO_LOWER` or a `TO_UPPER` with patterns the query writes.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn like_cased(
        &mut self,
        like: &Like,
        patterns: Option<&Vec<String>>,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        let patterns = patterns?;
        // An `IN` of several texts computes the call.
        if stands.several && one_plain(patterns, like.is_regex).is_some() {
            return None;
        }
        let (read, lower) = self.cased(&like.of)?;
        self.like_in_case(read, lower, patterns, like, under_not, stands)
    }

    /// `LIKE` and `RLIKE` of a `TO_LOWER` or a `TO_UPPER`. `None` where the
    /// engine computes the call.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn like_in_case(
        &mut self,
        read: &Expr,
        lower: bool,
        patterns: &[String],
        like: &Like,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        let (negated, regex) = (like.is_not, like.is_regex);
        if all_in_other_case(patterns, lower) {
            // A pattern of plain characters is `==`.
            if patterns.len() == 1 && is_plain(&patterns[0], regex) {
                let only = &patterns[0];
                return Some(self.equal_in_case(read, lower, only, negated, under_not, stands));
            }
            // Nothing reads what the letters are changed of.
            self.s.leave_out(read.outer, IN_THE_OTHER_CASE);
            return Some(negated_if(negated, Predicate::literal(Truth::False)));
        }
        // The engine drops the patterns in the other case, and reads the rest
        // with no regard to case.
        let kept = in_the_case(patterns, lower);
        if !matches!(every_text(&kept, regex), Some(false)) {
            return None;
        }
        let read = self.value(read, stands);
        let said = if regex {
            regex_ignoring_case(&kept)
        } else {
            glob_ignoring_case(kept.clone(), patterns.len() == 1)
        };
        let of = if let Some((op, kept)) = said {
            test(read, op, texts(&kept))
        } else {
            let name = if regex { "RLIKE" } else { "LIKE" };
            let mut args = vec![Argument::Of(read.term)];
            let mut i = 0;
            while i < kept.len() {
                args.push(Argument::Of(Term::text(&kept[i])));
                i += 1;
            }
            let of = Boxed::new(name, Why::Unsupported, args);
            Predicate::truth(Term::boxed(of))
        };
        Some(if negated { of.negated() } else { of })
    }
}

/// The one text that each of some patterns is, where each is that same text of
/// itself.
// unproved(pending #5242)
fn one_plain(patterns: &[String], regex: bool) -> Option<String> {
    if patterns.is_empty() || !is_plain(&patterns[0], regex) {
        return None;
    }
    let mut i = 1;
    while i < patterns.len() {
        if patterns[i] != patterns[0] {
            return None;
        }
        i += 1;
    }
    Some(patterns[0].clone())
}

/// The patterns that are in the case that the call puts a text in.
// unproved(pending #5242)
fn in_the_case(patterns: &[String], lower: bool) -> Vec<String> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < patterns.len() {
        if in_case(&patterns[i], lower) {
            kept.push(patterns[i].clone());
        }
        i += 1;
    }
    kept
}

/// Whether every pattern is of ASCII alone.
// unproved(pending #5242)
fn all_ascii(patterns: &[String]) -> bool {
    let mut i = 0;
    while i < patterns.len() {
        if !patterns[i].is_ascii() {
            return false;
        }
        i += 1;
    }
    true
}

/// Each pattern as a constant.
// unproved(pending #5242)
fn texts(patterns: &[String]) -> Vec<Val> {
    let mut values = Vec::new();
    let mut i = 0;
    while i < patterns.len() {
        values.push(constant(Constant::Text(patterns[i].clone()), Ty::Text));
        i += 1;
    }
    values
}

/// How regular expressions are said so that they ignore the case of their
/// letters as the index does: not that of a range. `None` where nothing says it.
// unproved(pending #5242)
fn regex_ignoring_case(patterns: &[String]) -> Option<(Op, Vec<String>)> {
    let (case, texts) = match folded(patterns)? {
        Folded::Every(texts) => (Case::Simple, texts),
        Folded::Written(texts) => (Case::Exact, texts),
    };
    let op = Op::Regex(Choice::of(case), Dialect::Lucene, "s", Span::Whole);
    Some((op, texts))
}

/// The same of the patterns of `LIKE`, for ASCII alone. One pattern is a query of
/// the index's own, which folds ASCII. A list is an automaton, which folds as a
/// regular expression.
// unproved(pending #5242)
fn glob_ignoring_case(patterns: Vec<String>, alone: bool) -> Option<(Op, Vec<String>)> {
    if !all_ascii(&patterns) {
        return None;
    }
    let case = if alone { Case::Ascii } else { Case::Simple };
    Some((Op::Glob(Choice::of(case), Wildcards::StarMark), patterns))
}

/// Whether one of some patterns asks only for a value; `None` where nobody
/// reads that of a regular expression.
// unproved(pending #5242)
fn every_text(patterns: &[String], regex: bool) -> Option<bool> {
    let mut every = Some(false);
    let mut i = 0;
    while i < patterns.len() {
        let one = if regex {
            every_of_regex(&patterns[i])
        } else {
            Some(any_text(&patterns[i]))
        };
        every = match (every, one) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        };
        i += 1;
    }
    every
}

/// Whether a regular expression matches every text, where that is read.
fn every_of_regex(pattern: &str) -> Option<bool> {
    opentide_lucene::regexp::matches_everything(pattern)
}

/// Whether `LIKE` of this pattern asks only for a value.
// unproved(pending #5242)
fn any_text(pattern: &str) -> bool {
    let bytes = pattern.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'*' {
            return false;
        }
        i += 1;
    }
    !bytes.is_empty()
}

/// Whether no pattern is in the case that the call puts a text in.
// unproved(pending #5242)
fn all_in_other_case(patterns: &[String], lower: bool) -> bool {
    let mut i = 0;
    while i < patterns.len() {
        if in_case(&patterns[i], lower) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a pattern is a text of itself: no character of it has a meaning.
// unproved(pending #5242)
pub(super) fn is_plain(pattern: &str, regex: bool) -> bool {
    if regex {
        !pattern.contains([
            '.', '?', '+', '*', '|', '{', '}', '[', ']', '(', ')', '"', '\\', '#', '@', '&', '<',
            '>', '~',
        ])
    } else {
        !pattern.contains(['*', '?', '\\'])
    }
}

/// Whether every character of a text is one of ASCII.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == ascii_text(says@),
)]
fn ascii_only(says: &str) -> bool {
    let mut ascii = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == says@,
            ascii == ascii_text(says@.take(iter.index() as int)),
    ))]
    for c in says.chars() {
        if c > '\x7f' {
            ascii = false;
        }
        proof! {
            let n = iter.index() as int;
            assert(says@.take(n + 1) =~= says@.take(n).push(c));
            lemma_ascii_push(says@.take(n), c);
        }
    }
    proof! { assert(says@.take(says@.len() as int) =~= says@); }
    ascii
}

/// Whether a text is in lower case, or in upper case.
// unproved(library): std's change of the case of a text.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == in_case_of(says@, lower),
)]
fn in_case(says: &str, lower: bool) -> bool {
    if lower {
        says.to_lowercase() == says
    } else {
        says.to_uppercase() == says
    }
}

#[cfg(test)]
mod tests {
    use super::in_case;

    /// What `in_case` is taken to tell (`in_case_of`).
    #[test]
    fn a_text_is_in_the_case_that_leaves_it_as_it_is() {
        assert!(in_case("k-1", true) && !in_case("K", true));
        assert!(in_case("K-1", false) && !in_case("k", false));
        // The Kelvin sign is a capital, and no other text becomes it.
        assert!(!in_case("\u{212a}", true) && in_case("\u{212a}", false));
    }
}
