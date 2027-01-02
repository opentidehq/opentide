//! Comparisons and patterns of what `TO_LOWER` and `TO_UPPER` give, which the
//! engine reads without computing the call, and `LIKE` and `RLIKE`.
//!
//! Verus: proved in #5242

use opentide_esql::reading::{Compare, Expr, Like, Says};

#[cfg(verus_keep_ghost)]
use super::cased_proof::{
    agrees_cased, argument, ascii_text, cased_said, casing_of, casing_side, in_case_of,
    lemma_ascii_push, lemma_cased_test, lemma_reads_under, lemma_reads_under_step,
    lemma_recased_asked, lemma_recased_asked_not, lemma_recased_dressed, lemma_recased_text,
    lemma_two_box, reads_proved, reads_under, takes_casing,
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
use super::fits::{
    compare_of, covered, fits, gives_constant, keeps, proved, steady, truth_of, written_only,
};
#[cfg(verus_keep_ghost)]
use super::fits::{said_of, seen_tested, steady_under};
#[cfg(verus_keep_ghost)]
use super::like_proof::{
    asks_a_value, asks_all, asks_folded, cased_open, each_ascii, every_of, folds_with,
    in_the_case_of, kept_of, lemma_every_none, lemma_filter_push, lemma_kept_every,
    lemma_like_cased_one, lemma_like_present_all, lemma_like_proved, lemma_like_tested_all,
    lemma_lower_is, lemma_plain_push, lemma_read_as, lemma_stars_push, lemma_uncased_none,
    lemma_uncased_tested, like_ready, plain_like, plain_text, read_as, regex_all, special,
    stars_only, views,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::not_folded;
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
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

/// Why what `TO_LOWER` or `TO_UPPER` reads is left out.
#[verus_verify]
const IN_THE_OTHER_CASE: &str = "no text in one letter case is equal to one in the other";

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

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
        // Elasticsearch works out a casing of a constant before it rewrites a test of one.
        if !of.has_name {
            return None;
        }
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
    #[verus_spec(r =>
        ensures
            match r {
                Some((e, v)) => seen_tested(self.text@, *part) matches Some((x, texts)) && x == *e
                    && texts.len() == v@.len() && forall|k: int| 0 <= k < v@.len() ==> texts[k] == (#[trigger] v@[k])@,
                None => seen_tested(self.text@, *part) is None,
            },
    )]
    #[expect(
        clippy::question_mark,
        clippy::collapsible_if,
        reason = "Verus reads neither `?` nor a let chain"
    )]
    pub(super) fn tested<'e>(&self, part: &'e Expr) -> Option<(&'e Expr, Vec<String>)> {
        match &part.says {
            Says::Compare(Compare::Eq, left, right) => {
                if self.cased(left).is_some() {
                    if let Some(text) = self.string(right) {
                        return Some((left, vec![text]));
                    }
                }
                if self.cased(right).is_some() {
                    if let Some(text) = self.string(left) {
                        return Some((right, vec![text]));
                    }
                }
                None
            }
            Says::In(of, false, values) => {
                if self.cased(of).is_none() {
                    return None;
                }
                match self.strings(values) {
                    Some(texts) => Some((of, texts)),
                    None => None,
                }
            }
            Says::Like(like) => {
                if like.is_not || self.cased(&like.of).is_none() {
                    return None;
                }
                match self.one_plain_of(like) {
                    Some(text) => Some((&like.of, vec![text])),
                    None => None,
                }
            }
            _ => None,
        }
    }

    /// The one plain text that alone matches a `LIKE` or `RLIKE`.
    #[verus_spec(r =>
        ensures
            match r {
                Some(text) => plain_like(*like) && text@ == meaning::pattern_texts(*like)[0],
                None => !plain_like(*like),
            },
    )]
    pub(super) fn one_plain_of(&self, like: &Like) -> Option<String> {
        match self.strings(&like.patterns) {
            Some(texts) => {
                let one = one_plain(texts.as_slice(), like.is_regex);
                proof! {
                    let read = meaning::pattern_texts(*like);
                    assert forall|i: int| 0 <= i < texts@.len() implies (#[trigger] read[i]) == texts@[i]@ by {
                        assert(meaning::text_literal(like.patterns@[i]) == Some(texts@[i]@));
                    }
                    assert(read.len() == texts@.len());
                    if plain_like(*like) {
                        assert forall|i: int| 0 <= i < texts@.len() implies (#[trigger] texts@[i])@ == texts@[0]@ by {
                            assert(read[i] == read[0]);
                        }
                    }
                }
                one
            }
            None => None,
        }
    }

    /// `TO_LOWER(x) == "a"`, which the engine does not compute: it compares
    /// `x` and ignores the letter case of ASCII, and where the text is in the
    /// other case it answers without a comparison: `==` is false, and `!=`, which
    /// it makes of a `NOT` before that, asks whether `x` has a value.
    #[verus_verify(spinoff_prover, rlimit(100))]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(p) ==> (compare_of(*expr, operator, *left, *right) && reads_proved(casing_side(*left, *right))
                ==> truth_of(*old(self), p, *expr, Stands { under_not, ..stands })),
            // Where nothing is made of it, the engine reads no casing in the comparison,
            // bar the one that an `OR` of equalities computes.
            r is None ==> reads_no_casing(operator, *left, *right, stands.several, under_not),
            takes_casing(operator, *left, *right) && !(stands.several && !under_not) ==> r is Some,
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
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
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
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover, rlimit(100))]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            (expr.says == Says::Like(*like)) && like_ready(*expr)
                ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    #[expect(clippy::manual_let_else, reason = "Verus reads no `let … else`")]
    pub(super) fn like(
        &mut self,
        expr: &Expr,
        like: &Like,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost whole = Stands { under_not, ..stands };
            let ghost mine = expr.says == Says::Like(*like) && like_ready(*expr);
        }
        let patterns = self.strings(like.patterns.as_slice());
        proof! {
            if patterns is Some {
                let ps = patterns->Some_0;
                assert(views(ps@).len() == ps@.len());
                assert(read_as(*like, views(ps@)));
            }
        }
        let cased = self.like_cased(expr, like, patterns.as_ref(), under_not, stands);
        if let Some(of) = cased {
            return of;
        }
        proof_decl! {
            let ghost held = *self;
        }
        proof! {
            if mine {
                lemma_like_proved(*expr, *like);
                if patterns is Some {
                    assert(!meaning::is_casing(*like.of)
                        || (whole.several && !whole.under_not && plain_like(*like))
                        || asks_all(*like, views((patterns->Some_0)@)));
                }
            }
        }
        let of = self.value(&like.of, stands);
        proof_decl! { let ghost given = of; }
        let patterns = match patterns {
            Some(patterns) => patterns,
            None => {
                proof! {
                    if mine {
                        lemma_like_proved(*expr, *like);
                        assert(forall|i: int| 0 <= i < like.patterns@.len() ==> meaning::text_literal(#[trigger] like.patterns@[i]) is Some);
                        assert(false);
                    }
                }
                return self.like_computed(expr, like, of, stands);
            }
        };
        proof_decl! {
            let ghost pats = views(patterns@);
            let ghost regex = like.is_regex;
        }
        let every = every_text(patterns.as_slice(), like.is_regex);
        if every.is_none() {
            proof! {
                if mine {
                    lemma_like_proved(*expr, *like);
                    assert(every == every_of(pats, regex, pats.len() as nat));
                    lemma_every_none(pats, regex, pats.len() as nat);
                    let i = choose|i: int| 0 <= i < pats.len() && regex_all(#[trigger] pats[i]) is None;
                    assert(meaning::text_literal(like.patterns@[i]) == Some(pats[i]));
                    assert(regex_all(meaning::text_literal(like.patterns@[i])->0) is Some);
                    assert(false);
                }
            }
            return like_unread(of, like, patterns.as_slice());
        }
        if every == Some(true) {
            let there_is = Predicate::present(of.term);
            proof_decl! { let ghost present = there_is; }
            let r = negated_if(like.is_not, there_is);
            proof! {
                if mine {
                    lemma_like_proved(*expr, *like);
                    lemma_like_present_all(
                        before, held, *expr, *like, whole, stands, given, present, r, pats, every,
                    );
                }
            }
            return r;
        }
        let op = if like.is_regex {
            let case = Choice::of(Case::Exact);
            Op::Regex(case, Dialect::Lucene, "s", Span::Whole)
        } else {
            Op::Glob(Choice::of(Case::Exact), Wildcards::StarMark)
        };
        proof_decl! { let ghost asked_for = op; }
        let values = texts(patterns.as_slice());
        proof_decl! { let ghost vals = values@; }
        let tested = test(of, op, values);
        proof_decl! { let ghost made = tested; }
        let r = negated_if(like.is_not, tested);
        proof! {
            if mine {
                lemma_like_proved(*expr, *like);
                lemma_like_tested_all(
                    before, held, *expr, *like, whole, stands, given, made, r, asked_for, vals,
                    patterns@, every,
                );
            }
        }
        r
    }

    /// The texts that some expressions are, where each is one.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            (r is Some) == (forall|i: int|
                0 <= i < parts@.len() ==> meaning::text_literal(#[trigger] parts@[i]) is Some),
            r matches Some(texts) ==> texts@.len() == parts@.len() && forall|i: int|
                0 <= i < parts@.len() ==> meaning::text_literal(#[trigger] parts@[i])
                    == Some(texts@[i]@),
    )]
    #[expect(clippy::question_mark, reason = "Verus reads no `?`")]
    pub(super) fn strings(&self, parts: &[Expr]) -> Option<Vec<String>> {
        let mut texts: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                texts@.len() == i,
                forall|j: int| 0 <= j < i ==> meaning::text_literal(#[trigger] parts@[j]) == Some(texts@[j]@),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            match self.string(&parts[i]) {
                Some(text) => texts.push(text),
                None => return None,
            }
            i += 1;
        }
        Some(texts)
    }

    /// A `LIKE` of patterns that the engine cannot read: a box.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn like_computed(&mut self, expr: &Expr, like: &Like, of: Val, stands: Stands) -> Predicate {
        let mut args = vec![of.term];
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= like.patterns@.len(),
                keeps(*old(self), *self),
            decreases like.patterns@.len() - i,
        ))]
        while i < like.patterns.len() {
            let pattern = self.value(&like.patterns[i], stands);
            args.push(pattern.term);
            i += 1;
        }
        let of = pure(if like.is_regex { "RLIKE" } else { "LIKE" }, args);
        let place = self.s.place(expr.at);
        let of = Predicate::truth(Term::boxed(of).at(place, self.s.via()));
        negated_if(like.is_not, of)
    }

    /// `LIKE` of a `TO_LOWER` or a `TO_UPPER` with patterns the query writes. A
    /// pattern of plain characters, or several that are one text, is `==`
    /// (`ReplaceRegexMatch.java`), which ignores the case of ASCII, where a pattern
    /// with a meaning is an automaton, which folds as Unicode does.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover, rlimit(100))]
    #[verus_spec(r =>
        requires
            patterns matches Some(ps) ==> read_as(*like, views(ps@)),
            patterns is None ==> !meaning::patterns_read(*like),
        ensures
            keeps(*old(self), *final(self)),
            r is Some ==> meaning::is_casing(*like.of),
            (expr.says == Says::Like(*like) && like_ready(*expr)) ==> (r matches Some(p)
                ==> truth_of(*old(self), p, *expr, Stands { under_not, ..stands })),
            r is None && meaning::is_casing(*like.of) && plain_like(*like)
                ==> stands.several && !under_not,
            r is None && meaning::is_casing(*like.of) && !plain_like(*like)
                && (expr.says == Says::Like(*like) && like_ready(*expr))
                ==> (patterns matches Some(ps) ==> asks_all(*like, views(ps@))),
    )]
    #[expect(
        clippy::question_mark,
        clippy::manual_let_else,
        reason = "Verus reads neither `?` nor `let … else`"
    )]
    fn like_cased(
        &mut self,
        expr: &Expr,
        like: &Like,
        patterns: Option<&Vec<String>>,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        proof_decl! {
            let ghost before = *self;
            let ghost whole = Stands { under_not, ..stands };
            let ghost mine = expr.says == Says::Like(*like) && like_ready(*expr);
        }
        let _ = expr;
        let patterns = match patterns {
            Some(patterns) => patterns,
            None => return None,
        };
        let plain = one_plain(patterns.as_slice(), like.is_regex);
        proof! {
            lemma_read_as(*like, views(patterns@));
            assert(views(patterns@).len() == patterns@.len());
            assert forall|i: int| 0 <= i < patterns@.len() implies (#[trigger] patterns@[i])@
                == meaning::pattern_texts(*like)[i] by {
                assert(views(patterns@)[i] == patterns@[i]@);
            }
            assert(plain is Some == plain_like(*like)) by {
                if plain is Some {
                    assert forall|i: int| 0 <= i < like.patterns@.len() implies (#[trigger]
                        meaning::pattern_texts(*like)[i]) == meaning::pattern_texts(*like)[0] by {
                        assert(patterns@[i]@ == patterns@[0]@);
                    }
                }
            }
        }
        // An `IN` of several texts computes the call.
        if stands.several && !under_not && plain.is_some() {
            return None;
        }
        let (read, lower) = match self.cased(&like.of) {
            Some(cased) => cased,
            None => return None,
        };
        match plain {
            Some(only) => {
                let r =
                    self.equal_in_case(read, lower, only.as_str(), like.is_not, under_not, stands);
                proof! {
                    if mine {
                        lemma_like_proved(*expr, *like);
                        lemma_read_as(*like, views(patterns@));
                        assert(only@ == meaning::pattern_texts(*like)[0]);
                        assert(proved(*read));
                        lemma_like_cased_one(before, *expr, *like, whole, stands, *read, lower, r);
                    }
                }
                Some(r)
            }
            None => self.like_in_case(
                expr,
                read,
                lower,
                patterns.as_slice(),
                like,
                under_not,
                stands,
            ),
        }
    }

    /// `LIKE` and `RLIKE` of a `TO_LOWER` or a `TO_UPPER`. `None` where the
    /// engine computes the call.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover, rlimit(100))]
    #[verus_spec(r =>
        requires
            read_as(*like, views(patterns@)),
            !plain_like(*like),
            meaning::is_casing(*like.of),
            casing_of(*like.of, lower),
            reads_under(*like.of, *read),
            !meaning::is_casing(*read),
        ensures
            keeps(*old(self), *final(self)),
            (expr.says == Says::Like(*like) && like_ready(*expr)) ==> match r {
                Some(p) => truth_of(*old(self), p, *expr, Stands { under_not, ..stands }),
                None => asks_all(*like, views(patterns@)),
            },
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "the contract names the condition"
    )]
    fn like_in_case(
        &mut self,
        expr: &Expr,
        read: &Expr,
        lower: bool,
        patterns: &[String],
        like: &Like,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        proof_decl! {
            let ghost before = *self;
            let ghost whole = Stands { under_not, ..stands };
            let ghost mine = expr.says == Says::Like(*like) && like_ready(*expr);
            let ghost pats = views(patterns@);
            let ghost of_read = *read;
        }
        // What stands under a `NOT` is the `not` of what stands elsewhere.
        let _ = (expr, under_not);
        let (negated, regex) = (like.is_not, like.is_regex);
        proof! {
            assert(pats.len() == patterns@.len());
            assert forall|i: int| 0 <= i < pats.len() implies #[trigger] pats[i] == patterns@[i]@ by {}
        }
        if all_in_other_case(patterns, lower) {
            // Nothing reads what the letters are changed of.
            self.s.leave_out(read.outer, IN_THE_OTHER_CASE);
            let no = Predicate::literal(Truth::False);
            proof_decl! { let ghost nothing = no; }
            let r = negated_if(negated, no);
            proof! {
                assert forall|w: World, at: Scope| #[trigger]
                    stays_truth(w, r, at, meaning::negate_if(like.is_not, Truth::False)) by {
                    lemma_stays_literal(w, nothing, at, Truth::False);
                }
                if mine {
                    lemma_uncased_none(before, *expr, *like, whole, pats, lower, r);
                }
            }
            return Some(r);
        }
        proof! {
            let i = choose|i: int| 0 <= i < patterns@.len() && in_case_of((#[trigger] patterns@[i])@, lower);
            assert(in_case_of(pats[i], lower));
        }
        // The engine drops the patterns in the other case, and reads the rest
        // with no regard to case.
        let kept = in_the_case(patterns, lower);
        proof! {
            assert(views(kept@).len() == kept@.len());
            lemma_lower_is(*like.of, lower);
            lemma_read_as(*like, pats);
            assert(views(kept@) == kept_of(*like));
        }
        if !matches!(every_text(&kept, regex), Some(false)) {
            proof! {
                if mine {
                    lemma_kept_every(*like, pats, lower);
                }
            }
            return None;
        }
        let read = self.value(read, stands);
        proof_decl! { let ghost given = read; }
        // Only a condition that chooses rows is a query of the index.
        let queried = stands.choosing && patterns.len() == 1;
        let said = if regex {
            regex_ignoring_case(&kept)
        } else {
            glob_ignoring_case(&kept, queried)
        };
        let of = if let Some((op, values)) = said {
            proof_decl! {
                let ghost asked_for = op;
                let ghost vals = values@;
            }
            let tested = test(read, op, values);
            proof_decl! { let ghost made = tested; }
            // Only a test has a flag for its `not`.
            let r = if negated { tested.negated() } else { tested };
            proof! {
                if mine {
                    lemma_uncased_tested(
                        before, *expr, *like, whole, stands, pats, lower, of_read, given, kept@,
                        asked_for, vals, queried, made, r,
                    );
                }
            }
            r
        } else {
            let of = asked_like(read, regex, &kept);
            proof! {
                if mine {
                    if !regex {
                        let i = choose|i: int| 0 <= i < kept@.len()
                            && !ascii_text((#[trigger] kept@[i])@);
                        assert(views(kept@)[i] == kept@[i]@);
                        assert(!ascii_text(kept_of(*like)[i]));
                    }
                    assert(cased_open(*like));
                    assert(false);
                }
            }
            if negated { of.negated() } else { of }
        };
        Some(of)
    }
}

/// A `LIKE` or `RLIKE` whatever the letter case that no test says, asked of the engine.
// unproved(vendor): what the engine answers of patterns past ASCII, or of a range that holds
// one letter of a pair: the theorem leaves such a `LIKE` out (`like_proof::cased_open`)
#[verus_verify(external_body)]
fn asked_like(read: Val, regex: bool, kept: &[String]) -> Predicate {
    let name = if regex { "RLIKE" } else { "LIKE" };
    let mut args = vec![Argument::Of(read.term)];
    let mut i = 0;
    while i < kept.len() {
        args.push(Argument::Of(Term::text(&kept[i])));
        i += 1;
    }
    let of = Boxed::new(name, Why::Unsupported, args);
    Predicate::truth(Term::boxed(of))
}

/// `LIKE` of patterns that the automaton of the engine does not tell: a box of the
/// value and the patterns.
#[verus_verify]
fn like_unread(of: Val, like: &Like, patterns: &[String]) -> Predicate {
    let mut args = vec![of.term];
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        args.push(Term::text(&patterns[i]));
        i += 1;
    }
    let of = Predicate::truth(Term::boxed(pure("RLIKE", args)));
    negated_if(like.is_not, of)
}

/// The one text that each of some patterns is, where each is that same text of
/// itself.
#[verus_verify]
#[verus_spec(r =>
    ensures
        (r is Some) == (patterns@.len() > 0 && plain_text(patterns@[0]@, regex)
            && forall|i: int| 0 <= i < patterns@.len() ==> (#[trigger] patterns@[i])@ == patterns@[0]@),
        r matches Some(t) ==> t@ == patterns@[0]@,
)]
fn one_plain(patterns: &[String], regex: bool) -> Option<String> {
    if patterns.is_empty() || !is_plain(patterns[0].as_str(), regex) {
        return None;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= patterns@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] patterns@[j])@ == patterns@[0]@,
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        if patterns[i].as_str() != patterns[0].as_str() {
            return None;
        }
        i += 1;
    }
    Some(patterns[0].clone())
}

/// The patterns that are in the case that the call puts a text in.
#[verus_verify]
#[verus_spec(r =>
    ensures
        views(r@) == in_the_case_of(views(patterns@), lower),
)]
fn in_the_case(patterns: &[String], lower: bool) -> Vec<String> {
    let mut kept = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            views(kept@) == in_the_case_of(views(patterns@.take(i as int)), lower),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        proof_decl! { let ghost old_kept = kept@; }
        if in_case(patterns[i].as_str(), lower) {
            kept.push(patterns[i].clone());
        }
        proof! {
            let n = i as int;
            let before = views(patterns@.take(n));
            assert(patterns@.take(n + 1) =~= patterns@.take(n).push(patterns@[n]));
            assert(views(patterns@.take(n + 1)) =~= before.push(patterns@[n]@));
            lemma_filter_push(before, patterns@[n]@, |p: Text| in_case_of(p, lower));
            if in_case_of(patterns@[n]@, lower) {
                assert(views(kept@) =~= views(old_kept).push(patterns@[n]@));
            } else {
                assert(kept@ == old_kept);
            }
        }
        i += 1;
    }
    proof! { assert(patterns@.take(patterns@.len() as int) =~= patterns@); }
    kept
}

/// Whether every pattern is of ASCII alone.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == each_ascii(patterns@, patterns@.len() as int),
)]
fn all_ascii(patterns: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            each_ascii(patterns@, i as int),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        if !ascii_only(patterns[i].as_str()) {
            return false;
        }
        i += 1;
    }
    true
}

/// Each pattern as a constant.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@.len() == patterns@.len(),
        forall|i: int| 0 <= i < patterns@.len() ==> gives_constant(
            #[trigger] r@[i],
            Constant::Text(patterns@[i]),
            Ty::Text,
        ),
)]
fn texts(patterns: &[String]) -> Vec<Val> {
    let mut values = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            values@.len() == i,
            forall|j: int| 0 <= j < i ==> gives_constant(
                #[trigger] values@[j],
                Constant::Text(patterns@[j]),
                Ty::Text,
            ),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        values.push(constant(Constant::Text(patterns[i].clone()), Ty::Text));
        i += 1;
    }
    values
}

/// How regular expressions are said so that they ignore the case of their
/// letters as the index does: not that of a range. `None` where nothing says it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is None == not_folded(views(patterns@)),
        r matches Some((op, vals)) ==> forall|queried: bool| #[trigger] asks_folded(op, vals@, patterns@, true, queried),
)]
#[expect(clippy::question_mark, reason = "Verus reads no `?`")]
fn regex_ignoring_case(patterns: &[String]) -> Option<(Op, Vec<Val>)> {
    let Some(said) = folded(patterns) else {
        return None;
    };
    let (case, made) = match said {
        Folded::Every(texts) => (Case::Simple, texts),
        Folded::Written(texts) => (Case::Exact, texts),
    };
    let op = Op::Regex(Choice::of(case), Dialect::Lucene, "s", Span::Whole);
    let values = texts(&made);
    proof! { assert(folds_with(op, values@, made@, case)); }
    Some((op, values))
}

/// The same of the patterns of `LIKE`, for ASCII alone. One pattern that chooses rows is a
/// query of the index's own (`queried`), which folds ASCII. A list is an automaton, and so
/// is a pattern that the engine works out for a value: that folds as a regular expression.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is None == !each_ascii(patterns@, patterns@.len() as int),
        r matches Some((op, vals)) ==> asks_folded(op, vals@, patterns@, false, queried),
)]
fn glob_ignoring_case(patterns: &[String], queried: bool) -> Option<(Op, Vec<Val>)> {
    if !all_ascii(patterns) {
        return None;
    }
    let case = if queried { Case::Ascii } else { Case::Simple };
    let op = Op::Glob(Choice::of(case), Wildcards::StarMark);
    let values = texts(patterns);
    proof! { assert(folds_with(op, values@, patterns@, case)); }
    Some((op, values))
}

/// Whether one of some patterns asks only for a value; `None` where nobody
/// reads that of a regular expression.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == every_of(views(patterns@), regex, patterns@.len()),
)]
fn every_text(patterns: &[String], regex: bool) -> Option<bool> {
    let mut every = Some(false);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            every == every_of(views(patterns@), regex, i as nat),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        let one = if regex {
            every_of_regex(patterns[i].as_str())
        } else {
            Some(any_text(patterns[i].as_str()))
        };
        every = if every == Some(true) || one == Some(true) {
            Some(true)
        } else if every == Some(false) && one == Some(false) {
            Some(false)
        } else {
            None
        };
        i += 1;
    }
    every
}

/// Whether a regular expression matches every text, where that is read.
// unproved(library): `opentide_lucene` builds the automaton and walks it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == regex_all(pattern@),
)]
fn every_of_regex(pattern: &str) -> Option<bool> {
    opentide_lucene::regexp::matches_everything(pattern)
}

/// Whether `LIKE` of this pattern asks only for a value.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == stars_only(pattern@),
)]
fn any_text(pattern: &str) -> bool {
    let mut stars = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == pattern@,
            stars == (forall|i: int| 0 <= i < iter.index() ==> (#[trigger] pattern@[i]) == '*'),
    ))]
    for c in pattern.chars() {
        if c != '*' {
            stars = false;
        }
        proof! {
            let n = iter.index() as int;
            assert(pattern@.take(n + 1) =~= pattern@.take(n).push(c));
            lemma_stars_push(pattern@.take(n), c);
            assert forall|i: int| 0 <= i < n implies pattern@.take(n)[i] == #[trigger] pattern@[i] by {}
        }
    }
    stars && !pattern.is_empty()
}

/// Whether no pattern is in the case that the call puts a text in.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < patterns@.len() ==> !in_case_of((#[trigger] patterns@[i])@, lower),
)]
fn all_in_other_case(patterns: &[String], lower: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            forall|j: int| 0 <= j < i ==> !in_case_of((#[trigger] patterns@[j])@, lower),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        if in_case(patterns[i].as_str(), lower) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a pattern is a text of itself: no character of it has a meaning.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == plain_text(pattern@, regex),
)]
pub(super) fn is_plain(pattern: &str, regex: bool) -> bool {
    let mut plain = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == pattern@,
            plain == plain_text(pattern@.take(iter.index() as int), regex),
    ))]
    for c in pattern.chars() {
        if is_special(c, regex) {
            plain = false;
        }
        proof! {
            let n = iter.index() as int;
            assert(pattern@.take(n + 1) =~= pattern@.take(n).push(c));
            lemma_plain_push(pattern@.take(n), c, regex);
        }
    }
    proof! { assert(pattern@.take(pattern@.len() as int) =~= pattern@); }
    plain
}

/// Whether a character of a pattern has a meaning.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == special(c, regex),
)]
fn is_special(c: char, regex: bool) -> bool {
    if regex {
        c == '.'
            || c == '?'
            || c == '+'
            || c == '*'
            || c == '|'
            || c == '{'
            || c == '}'
            || c == '['
            || c == ']'
            || c == '('
            || c == ')'
            || c == '"'
            || c == '\\'
            || c == '#'
            || c == '@'
            || c == '&'
            || c == '<'
            || c == '>'
            || c == '~'
    } else {
        c == '*' || c == '?' || c == '\\'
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
    use super::{any_text, every_of_regex, in_case, is_plain, one_plain};

    /// What `in_case` is taken to tell (`in_case_of`).
    #[test]
    fn a_text_is_in_the_case_that_leaves_it_as_it_is() {
        assert!(in_case("k-1", true) && !in_case("K", true));
        assert!(in_case("K-1", false) && !in_case("k", false));
        // The Kelvin sign is a capital, and no other text becomes it.
        assert!(!in_case("\u{212a}", true) && in_case("\u{212a}", false));
    }

    /// What `every_of_regex` is taken to tell (`regex_all`): the automaton of a
    /// pattern takes every text, or it does not.
    #[test]
    fn the_automaton_of_a_regular_expression_is_told_by_its_words() {
        for every in [".*", "(.*)", "a*|.*", ".*.*"] {
            assert_eq!(every_of_regex(every), Some(true), "{every}");
        }
        for some in ["a", "a.*", ".+", "[a-z]*", "ab|cd", "", "a?"] {
            assert_eq!(every_of_regex(some), Some(false), "{some}");
        }
    }

    /// What `LIKE` of a pattern asks only for a value (`stars_only`).
    #[test]
    fn a_pattern_of_stars_alone_asks_for_a_value() {
        assert!(any_text("*") && any_text("***"));
        assert!(!any_text("") && !any_text("*a") && !any_text("?") && !any_text("a*"));
    }

    /// Which patterns are the text they are written as (`plain_text`), and a list
    /// that is one such text (`one_plain`).
    #[test]
    fn a_plain_pattern_has_no_character_with_a_meaning() {
        assert!(is_plain("k-1 \u{212a}", false) && is_plain("k-1 \u{212a}", true));
        assert!(!is_plain("k*", false) && !is_plain("k?", false) && !is_plain("k\\*", false));
        assert!(is_plain("k.", false) && !is_plain("k.", true));
        for meaning in [".?+*|{}[]()\"#@&<>~"] {
            for c in meaning.chars() {
                assert!(!is_plain(&format!("a{c}b"), true), "{c}");
            }
        }
        let list = |texts: &[&str]| texts.iter().map(|t| (*t).to_owned()).collect::<Vec<_>>();
        assert_eq!(one_plain(&list(&["k", "k"]), false).as_deref(), Some("k"));
        assert_eq!(one_plain(&list(&["k"]), true).as_deref(), Some("k"));
        assert_eq!(one_plain(&list(&["k", "K"]), false), None);
        assert_eq!(one_plain(&list(&["k*", "k*"]), false), None);
        assert_eq!(one_plain(&list(&[]), false), None);
    }
}
