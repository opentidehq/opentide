//! A condition beside `true`, `false` and `null`.

#[cfg(verus_keep_ghost)]
use super::asked::followed;
#[cfg(verus_keep_ghost)]
use super::connected::{
    answers, every, lemma_every_of, lemma_negated, lemma_placed, lemma_settled,
};
use super::kinds::{has_comparison, has_connective};
#[cfg(verus_keep_ghost)]
use super::kinds::{is_comparison, is_connective};
use super::nulls::has_named_run;
#[cfg(verus_keep_ghost)]
use super::nulls::{lemma_some_picks, sign_of};
use super::shape::{any_text, is_condition, literal_of, reads_a_sure_field};
#[cfg(verus_keep_ghost)]
use super::shape::{is_sure, lemma_sure_mapped};
use super::{Cond, Lower, has_null, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    absent, alike, answer, anywhere, bare, computes_null, followed_truth, is_condition as is_truth,
    is_joined, is_order, is_required, is_written, mapped_in, names_on_the_way, of_condition,
    operands, plain_pattern, settled, sure_null, sure_operand, text_of_sign, texts_like,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    are_picks, computed, is_whole, literal_in, names_a_field, reads, stops, type_in,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, asked};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::Predicate;
use crate::index::{any_of, negated};
#[cfg(verus_keep_ghost)]
use crate::indexed::Written;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, says};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_one_of_tells, one_of, tells, there, true_when};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Expr, How, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

impl Lower<'_> {
    /// A condition compared with a literal: with `true` and `false`, and with
    /// `null` where it is sure what is `null`. All else is a box.
    #[verus_spec(r =>
        requires
            is_truth(*node),
            !is_order(sign_of(negate)),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && literal_in(other) == Some(literal.means())
                    ==> answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)),
        decreases node, 6nat,
    )]
    pub(super) fn against_truth(&mut self, node: &Expr, literal: &Literal, negate: bool) -> Cond {
        match literal {
            Literal::Bool(whether) => {
                if follows_truth(node) {
                    let r = self.against_bool(node, *whether, negate);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                            #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                            old(self).fits(q, w, at) && old(self).merged.is_of(whole) && literal_in(other) == Some(literal.means())
                                implies answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)) by {
                            lemma_bool_written(other, *whether);
                        }
                    }
                    return r;
                }
            }
            Literal::Null => {
                let sure = self.sure_null(node);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                        implies self.fits(q, w, at) && sure == sure_null(q, *node) by {}
                }
                if sure {
                    proof_decl! { let ghost before = *self; }
                    let r = self.against_null(node, negate);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                            #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                            old(self).fits(q, w, at) && old(self).merged.is_of(whole) && literal_in(other) == Some(literal.means())
                                implies answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)) by {
                            assert(before.fits(q, w, at));
                            lemma_null_written(other);
                        }
                    }
                    return r;
                }
            }
            _ => {}
        }
        proof_decl! { let ghost kept = *self; }
        let asking = self.asking;
        self.condition(node);
        self.asking = asking;
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies self.fits(q, w, at) by {
                assert(kept.fits(q, w, at));
            }
        }
        let holds = self.boxed_part(if negate { "!=" } else { "==" });
        let r = Cond::sure(holds);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && literal_in(other) == Some(literal.means())
                    implies answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)) by {
                assert(self.fits(q, w, at));
                lemma_boxed(q, whole, old(self).asking, *node, negate, other, literal.means());
            }
        }
        r
    }

    /// The same with `true` or `false`, where that is followed. Without an answer
    /// a condition is neither, but an `and` with a part that has none has none.
    #[verus_spec(r =>
        requires
            is_truth(*node),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && followed_truth(*node)
                    && other.says == Says::Bool(whether)
                    ==> answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)),
        decreases node, 5nat,
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(30))]
    fn against_bool(&mut self, node: &Expr, whether: bool, negate: bool) -> Cond {
        let asking = self.asking;
        let of = self.condition(node);
        self.asking = asking;
        proof_decl! { let ghost was = of; }
        // A node of its own, since the comparison has another place.
        let placed = self.placed(of.holds, node.at);
        proof_decl! { let ghost own = placed; }
        let holds = Predicate::settle(placed);
        proof_decl! { let ghost settled_as = holds; }
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies answers(
                    w,
                    Cond { holds: settled_as, has: was.has, safe: was.safe },
                    at,
                    answer(q, whole, *node),
                ) by {
                assert(answers(w, was, at, answer(q, whole, *node)));
                lemma_own_node(w, was, own, settled_as, at, answer(q, whole, *node));
            }
        }
        if matches!(node.says, Says::And(_)) {
            let given = Cond {
                holds,
                has: of.has,
                safe: of.safe,
            };
            proof_decl! { let ghost lowered = given; let ghost here = *self; }
            let r = self.and_bool(node, given, whether, negate);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                    #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole) && followed_truth(*node)
                        && other.says == Says::Bool(whether)
                        implies answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)) by {
                    assert(answers(w, lowered, at, answer(q, whole, *node)));
                    assert(here.fits(q, w, at));
                }
            }
            return r;
        }
        // Without an answer it is neither, so `== false` does not hold.
        let is = if whether {
            let kept = Cond {
                holds,
                has: of.has,
                safe: of.safe,
            };
            proof_decl! { let ghost given = kept; }
            let is = kept.selects();
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies true_when(
                        w,
                        is,
                        at,
                        answer(q, whole, *node) == Some(whether),
                    ) by {
                    assert(answers(w, given, at, answer(q, whole, *node)));
                }
            }
            is
        } else {
            let not = negated(holds);
            proof_decl! { let ghost turned = not; }
            let kept = Cond {
                holds: not,
                safe: of.has.is_none(),
                has: of.has,
            };
            proof_decl! { let ghost given = kept; }
            let is = kept.selects();
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies true_when(
                        w,
                        is,
                        at,
                        answer(q, whole, *node) == Some(whether),
                    ) by {
                    let a = answer(q, whole, *node);
                    let s = Cond { holds: settled_as, has: was.has, safe: was.safe };
                    assert(answers(w, s, at, a));
                    lemma_turned(w, s, turned, at, a);
                    assert(answers(w, given, at, turned_round(a)));
                }
            }
            is
        };
        proof_decl! { let ghost one = is; }
        let last = if negate { negated(is) } else { is };
        proof_decl! { let ghost end = last; }
        let r = Cond::sure(last);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && followed_truth(*node)
                    && other.says == Says::Bool(whether)
                    implies answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)) by {
                let is_it = answer(q, whole, *node) == Some(whether);
                assert(true_when(w, one, at, is_it));
                if negate {
                    lemma_negated(w, end, one, at, is_it);
                }
                lemma_bool_answer(q, whole, old(self).asking, *node, negate, whether, other);
            }
        }
        r
    }

    /// The same of an `and`, which has no answer where one of its parts has none.
    /// `of` is what was lowered of it.
    #[verus_spec(r =>
        requires
            node.says is And,
        ensures
            *final(self) == *old(self),
            forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && followed_truth(*node)
                    && other.says == Says::Bool(whether) && answers(w, of, at, answer(q, whole, *node))
                    ==> answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proof reads it")
    )]
    fn and_bool(&mut self, node: &Expr, of: Cond, whether: bool, negate: bool) -> Cond {
        proof_decl! { let ghost s = of; }
        let held = if whether == negate {
            negated(of.holds)
        } else {
            of.holds
        };
        proof_decl! { let ghost turned = held; }
        let r = Cond {
            holds: held,
            has: of.has,
            safe: false,
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && followed_truth(*node)
                    && other.says == Says::Bool(whether) && answers(w, s, at, answer(q, whole, *node))
                    implies answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)) by {
                let a = answer(q, whole, *node);
                lemma_and_followed(q, whole, *node);
                lemma_and_answers(w, s, turned, at, a, whether == negate);
                lemma_bool_answer(q, whole, old(self).asking, *node, negate, whether, other);
            }
        }
        r
    }

    /// `== null` and `!= null` of a condition where it is sure what is `null`: it
    /// has no answer, or an index has its fields and one of them has no value.
    #[verus_spec(r =>
        requires
            is_truth(*node),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && other.says is Null
                    && !is_order(sign_of(negate)) && sure_null(q, *node)
                    ==> answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)),
        decreases node, 5nat,
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    fn against_null(&mut self, node: &Expr, negate: bool) -> Cond {
        let asking = self.asking;
        let of = self.condition(node);
        self.asking = asking;
        proof_decl! { let ghost had = of; let ghost first = *self; }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies first.fits(q, w, at) by {}
        }
        let mapped = self.false_where_mapped(node).has;
        proof_decl! { let ghost index = mapped; let ghost second = *self; }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies second.fits(q, w, at) && match index {
                    Some(m) => true_when(w, m, at, mapped_in(q, *node)),
                    None => mapped_in(q, *node),
                } by {
                assert(first.fits(q, w, at));
            }
        }
        let lacks = self.lacks_a_side(node);
        proof_decl! { let ghost none = lacks; }
        let is = match mapped {
            Some(mapped) => {
                let is = Predicate::all(vec![mapped, lacks]);
                proof_decl! { let ghost both = is; }
                proof! {
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) && sure_null(q, *node)
                            implies true_when(w, both, at, mapped_in(q, *node) && computes_null(q, *node)) by {
                        assert(second.fits(q, w, at));
                        lemma_both(w, both, mapped, none, at, mapped_in(q, *node), computes_null(q, *node));
                    }
                }
                is
            }
            None => lacks,
        };
        proof_decl! { let ghost valueless = is; }
        let null = match of.has {
            Some(has) => {
                let unanswered = negated(has);
                proof_decl! { let ghost open = unanswered; }
                let null = any_of(vec![unanswered, is]);
                proof_decl! { let ghost either = null; }
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole) && sure_null(q, *node)
                            implies true_when(
                            w,
                            either,
                            at,
                            answer(q, whole, *node) is None || (mapped_in(q, *node) && computes_null(q, *node)),
                        ) by {
                        assert(second.fits(q, w, at));
                        assert(answers(w, had, at, answer(q, whole, *node)));
                        lemma_negated(w, open, has, at, answer(q, whole, *node) is Some);
                        lemma_either(w, either, open, valueless, at, answer(q, whole, *node) is None,
                            mapped_in(q, *node) && computes_null(q, *node));
                    }
                }
                null
            }
            None => {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole) && sure_null(q, *node)
                            implies true_when(
                            w,
                            valueless,
                            at,
                            answer(q, whole, *node) is None || (mapped_in(q, *node) && computes_null(q, *node)),
                        ) by {
                        assert(second.fits(q, w, at));
                        assert(answers(w, had, at, answer(q, whole, *node)));
                    }
                }
                is
            }
        };
        proof_decl! { let ghost nothing = null; }
        let last = if negate { negated(null) } else { null };
        proof_decl! { let ghost end = last; }
        let r = Cond::sure(last);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && other.says is Null
                    && !is_order(sign_of(negate)) && sure_null(q, *node)
                    implies answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)) by {
                let is_null = answer(q, whole, *node) is None || (mapped_in(q, *node) && computes_null(q, *node));
                assert(true_when(w, nothing, at, is_null));
                if negate {
                    lemma_negated(w, end, nothing, at, is_null);
                }
                assert(old(self).fits(q, w, at));
                lemma_null_answer(q, whole, old(self).asking, *node, negate, other);
            }
        }
        r
    }

    /// Whether its `== null` is followed: a comparison other than `!=`, a list
    /// without `not` and a function of texts, over sides whose kinds agree.
    #[verus_spec(r =>
        requires
            is_truth(*node),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> r == sure_null(q, *node),
    )]
    fn sure_null(&mut self, node: &Expr) -> bool {
        match &node.says {
            Says::Compare(left, sign, right) => {
                !matches!(sign, Sign::Ne)
                    && is_sure_side(left)
                    && is_sure_side(right)
                    && self.alike(left, right)
            }
            Says::Among {
                of,
                negated,
                how,
                values,
            } => {
                if *negated || values.is_empty() {
                    return false;
                }
                match how {
                    How::In | How::InFold => is_sure_side(of) && self.each_alike(of, values),
                    How::Is | How::Like | How::LikeFold => self.holds_text(of) && all_plain(values),
                    How::Regex | How::RegexFold => false,
                }
            }
            Says::Call { args, .. } => is_condition(node) && self.all_hold_text(args),
            _ => false,
        }
    }

    /// The type of what a side comes to.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> r == type_in(q, *of),
    )]
    fn type_of(&mut self, of: &Expr) -> Ty {
        self.start(false);
        proof_decl! { let ghost start = *self; }
        let ty = self.value(of).ty;
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies ty == type_in(q, *of) by {
                assert(start.fits(q, w, at));
            }
        }
        ty
    }

    /// Whether a script compares two sides without a `null` for their kinds.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> r == alike(q, *a, *b),
    )]
    fn alike(&mut self, a: &Expr, b: &Expr) -> bool {
        let s = self.type_of(a);
        proof_decl! { let ghost first = *self; }
        let t = self.type_of(b);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies s == type_in(q, *a) && t == type_in(q, *b) by {
                assert(first.fits(q, w, at));
            }
        }
        !matches!(s, Ty::Unknown)
            && !matches!(t, Ty::Unknown)
            && (same_kind(s, t)
                || matches!((s, t), (Ty::Ip, Ty::Text)) && is_written_there(b)
                || matches!((t, s), (Ty::Ip, Ty::Text)) && is_written_there(a))
    }

    /// Whether each value of a list is a literal of the kind of what is listed.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> r == (forall|i: int|
                    0 <= i < values@.len() ==> is_written(#[trigger] values@[i]) && alike(
                        q,
                        *of,
                        values@[i],
                    )),
    )]
    fn each_alike(&mut self, of: &Expr, values: &[Expr]) -> bool {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= values@.len(),
                followed(*old(self), *self),
                forall|q: Asked, w: World, at: Scope|
                    #[trigger] old(self).fits(q, w, at) ==> self.fits(q, w, at),
                forall|q: Asked, w: World, at: Scope, i: int|
                    #![trigger old(self).fits(q, w, at), values@[i]]
                    old(self).fits(q, w, at) && 0 <= i < n ==> is_written(values@[i]) && alike(q, *of, values@[i]),
            decreases values@.len() - n,
        ))]
        while n < values.len() {
            let value = &values[n];
            if !is_written_there(value) {
                proof! { assert(!is_written(values@[n as int])); }
                return false;
            }
            proof_decl! { let ghost kept = *self; }
            let alike = self.alike(of, value);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                    implies self.fits(q, w, at) && alike == meaning::conditions::alike(q, *of, values@[n as int]) by {
                    assert(kept.fits(q, w, at));
                }
            }
            if !alike {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                        implies !(forall|i: int|
                            0 <= i < values@.len() ==> is_written(#[trigger] values@[i])
                                && meaning::conditions::alike(q, *of, values@[i])) by {
                        assert(!meaning::conditions::alike(q, *of, values@[n as int]));
                    }
                }
                return false;
            }
            n += 1;
        }
        true
    }

    /// Whether a side is a text, or a field that may hold one.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> r == texts_like(q, *of),
    )]
    fn holds_text(&mut self, of: &Expr) -> bool {
        if !is_sure_side(of) {
            return false;
        }
        if is_written_there(of) {
            return matches!(literal_of(of), Some(Literal::Text(_)));
        }
        matches!(self.type_of(of), Ty::Text | Ty::Unknown | Ty::Ip)
    }

    /// The same of every argument.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> r == (forall|i: int|
                    0 <= i < args@.len() ==> texts_like(q, #[trigger] args@[i])),
    )]
    fn all_hold_text(&mut self, args: &[Expr]) -> bool {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= args@.len(),
                followed(*old(self), *self),
                forall|q: Asked, w: World, at: Scope|
                    #[trigger] old(self).fits(q, w, at) ==> self.fits(q, w, at),
                forall|q: Asked, w: World, at: Scope, i: int|
                    #![trigger old(self).fits(q, w, at), args@[i]]
                    old(self).fits(q, w, at) && 0 <= i < n ==> texts_like(q, args@[i]),
            decreases args@.len() - n,
        ))]
        while n < args.len() {
            proof_decl! { let ghost kept = *self; }
            let holds = self.holds_text(&args[n]);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                    implies self.fits(q, w, at) && holds == texts_like(q, args@[n as int]) by {
                    assert(kept.fits(q, w, at));
                }
            }
            if !holds {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                        implies !(forall|i: int|
                            0 <= i < args@.len() ==> texts_like(q, #[trigger] args@[i])) by {
                        assert(!texts_like(q, args@[n as int]));
                    }
                }
                return false;
            }
            n += 1;
        }
        true
    }

    /// Whether a side of it that reads a field has no value.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) && sure_null(q, *node)
                    ==> true_when(w, r, at, computes_null(q, *node)),
    )]
    fn lacks_a_side(&mut self, node: &Expr) -> Predicate {
        let parts = node.parts();
        let mut each = Vec::new();
        proof_decl! { let ghost mut from = Seq::<int>::empty(); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                followed(*old(self), *self),
                parts@.len() == parts_of(*node).len(),
                forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
                forall|q: Asked, w: World, at: Scope|
                    #[trigger] old(self).fits(q, w, at) ==> self.fits(q, w, at),
                from.len() == each@.len(),
                forall|k: int| 0 <= k < from.len() ==> 0 <= #[trigger] from[k] < n
                    && names_a_field(parts_of(*node)[from[k]]),
                forall|j: int| 0 <= j < n && names_a_field(#[trigger] parts_of(*node)[j])
                    && !names_on_the_way(parts_of(*node)[j]) ==> from.contains(j),
                forall|q: Asked, w: World, at: Scope, k: int|
                    #![trigger old(self).fits(q, w, at), each@[k]]
                    old(self).fits(q, w, at) && 0 <= k < each@.len()
                        ==> true_when(w, each@[k], at, absent(q, parts_of(*node)[from[k]])),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            let part = parts[n];
            // A side of a followed condition never has such a run.
            if reads_a_field(part) && !has_named_run(part) {
                proof_decl! { let ghost kept = *self; }
                let lacks = self.lacks(part, false).holds;
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                        implies self.fits(q, w, at) && true_when(w, lacks, at, absent(q, *part)) by {
                        assert(kept.fits(q, w, at));
                    }
                }
                proof_decl! {
                    let ghost before = from;
                    let ghost had = each@;
                    from = from.push(n as int);
                }
                each.push(lacks);
                proof! {
                    assert(from[from.len() - 1] == n);
                    assert forall|j: int| 0 <= j < n + 1 && names_a_field(#[trigger] parts_of(*node)[j])
                        && !names_on_the_way(parts_of(*node)[j]) implies from.contains(j) by {
                        if j < n {
                            let k = choose|k: int| 0 <= k < before.len() && before[k] == j;
                            assert(from[k] == j);
                        }
                    }
                }
            }
            n += 1;
        }
        proof_decl! { let ghost all = each@; }
        let r = any_of(each);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) && sure_null(q, *node)
                    implies true_when(w, r, at, computes_null(q, *node)) by {
                let hold = Seq::new(all.len(), |k: int| absent(q, parts_of(*node)[from[k]]));
                assert forall|k: int| 0 <= k < all.len() implies true_when(w, #[trigger] all[k], at, hold[k]) by {}
                lemma_computes(q, *node, from, hold);
                lemma_some_of(w, r, all, at, hold);
            }
        }
        r
    }
}

/// Whether a literal other than `null` is written there.
#[verus_spec(r => ensures r == is_written(*of))]
fn is_written_there(of: &Expr) -> bool {
    matches!(
        literal_of(of),
        Some(Literal::Text(_) | Literal::Int(_) | Literal::Real(..) | Literal::Bool(_))
    )
}

/// Whether a script says `null` of a side only where it has no value: a literal,
/// or what reads a field and neither compares nor joins.
#[verus_spec(r => ensures r == sure_operand(*of))]
fn is_sure_side(of: &Expr) -> bool {
    proof! {
        assert(is_comparison() =~= is_compared());
        assert(is_connective() =~= is_joined());
    }
    is_written_there(of)
        || reads_a_field(of)
            && !is_condition(of)
            && !has_named_run(of)
            && !has_null(of)
            && !has_comparison(of)
            && !has_connective(of)
}

/// Whether two types are one, or both of numbers.
#[verus_spec(r =>
    ensures
        r == (s == t || (is_whole(s) || s is Double) && (is_whole(t) || t is Double)),
)]
fn same_kind(s: Ty, t: Ty) -> bool {
    matches!(
        (s, t),
        (
            Ty::Int | Ty::Long | Ty::Double,
            Ty::Int | Ty::Long | Ty::Double
        ) | (Ty::Unknown, Ty::Unknown)
            | (Ty::Null, Ty::Null)
            | (Ty::Bool, Ty::Bool)
            | (Ty::Text, Ty::Text)
            | (Ty::Time, Ty::Time)
            | (Ty::Span, Ty::Span)
            | (Ty::Ip, Ty::Ip)
            | (Ty::Version, Ty::Version)
            | (Ty::Vector, Ty::Vector)
            | (Ty::Summary, Ty::Summary)
            | (Ty::Other, Ty::Other)
    )
}

/// Whether each pattern asks more than whether there is a value.
#[verus_spec(r =>
    ensures
        r == (forall|i: int| 0 <= i < values@.len() ==> plain_pattern(#[trigger] values@[i])),
)]
fn all_plain(values: &[Expr]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= values@.len(),
            forall|i: int| 0 <= i < n ==> plain_pattern(#[trigger] values@[i]),
        decreases values@.len() - n,
    ))]
    while n < values.len() {
        let plain = match literal_of(&values[n]) {
            Some(Literal::Text(pattern)) => !any_text(&pattern),
            _ => false,
        };
        if !plain {
            proof! { assert(!plain_pattern(values@[n as int])); }
            return false;
        }
        n += 1;
    }
    true
}

/// Whether `== true` and `== false` of it are followed.
#[verus_spec(r => ensures r == followed_truth(*node))]
fn follows_truth(node: &Expr) -> bool {
    let Says::And(parts) = &node.says else {
        return !has_and(node);
    };
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            node.says == Says::And(*parts),
            forall|i: int| 0 <= i < n ==> !(((#[trigger] parts@[i]).says is Compare
                || parts@[i].says is Call) && anywhere(parts@[i], is_required())),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        let part = &parts[n];
        let required = reads_a_sure_field(part);
        proof! { assert(is_sure() =~= is_required()); }
        if matches!(part.says, Says::Compare(..) | Says::Call { .. }) && required {
            return true;
        }
        n += 1;
    }
    false
}

/// Whether there is an `and` in it.
#[verus_spec(r =>
    ensures
        r == anywhere(*node, is_and()),
    decreases node,
)]
fn has_and(node: &Expr) -> bool {
    if matches!(node.says, Says::And(_)) {
        return true;
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            !(node.says is And),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], is_and()),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if has_and(parts[n]) {
            proof! { assert(anywhere(parts_of(*node)[n as int], is_and())); }
            return true;
        }
        n += 1;
    }
    false
}

verus! {

/// An `and`.
pub(super) open spec fn is_and() -> spec_fn(Expr) -> bool {
    |x: Expr| x.says is And
}

/// A comparison, as the meaning writes it.
pub(super) open spec fn is_compared() -> spec_fn(Expr) -> bool {
    |x: Expr| x.says is Compare
}

/// What a condition without an answer is compared as.
pub(super) open spec fn turned_round(a: Option<bool>) -> Option<bool> {
    match a {
        Some(b) => Some(!b),
        None => None,
    }
}

/// Only the words `true` and `false` are read as one.
proof fn lemma_bool_written(of: Expr, whether: bool)
    requires
        literal_in(of) == Some(Written::Bool(whether)),
    ensures
        of.says == Says::Bool(whether),
{
}

/// And only `null` as `null`.
proof fn lemma_null_written(of: Expr)
    requires
        literal_in(of) == Some(Written::Null),
    ensures
        of.says is Null,
{
}

/// The meaning is a box where the code asks one.
proof fn lemma_boxed(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    node: Expr,
    negate: bool,
    other: Expr,
    written: Written,
)
    requires
        literal_in(other) == Some(written),
        written is Bool ==> !followed_truth(node),
        written is Null ==> !sure_null(q, node),
    ensures
        of_condition(q, whole, at, node, sign_of(negate), other) == Some(
            asked(
                q,
                if negate {
                    "!="@
                } else {
                    "=="@
                },
                at,
            ),
        ),
{
    reveal_strlit("==");
    reveal_strlit("!=");
    assert(text_of_sign(sign_of(negate)) =~= if negate {
        "!="@
    } else {
        "=="@
    });
    assert(!is_truth(other));
    assert(other.says is Null <==> written is Null);
    assert(other.says is Bool <==> written is Bool);
}

/// The truth of a condition, asked again at the place of its comparison.
proof fn lemma_own_node(
    w: World,
    of: Cond,
    placed: Predicate,
    holds: Predicate,
    at: Scope,
    answer: Option<bool>,
)
    requires
        answers(w, of, at, answer),
        dressed(placed.formal(), of.holds.formal()),
        forall|p: means::Predicate| #[trigger]
            says(holds.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                placed.formal(),
                *q,
            )),
    ensures
        answers(w, Cond { holds, has: of.has, safe: of.safe }, at, answer),
{
    let held = Cond { holds: placed, has: of.has, safe: of.safe };
    lemma_placed(w, of, held, at, answer);
    let r = Cond { holds, has: of.has, safe: of.safe };
    match answer {
        Some(b) => {
            lemma_settled(w, holds, placed, at, b);
        },
        None => {
            if of.safe {
                lemma_settled(w, holds, placed, at, false);
            } else {
                let b = choose|b: bool| true_when(w, placed, at, b);
                lemma_settled(w, holds, placed, at, b);
                assert(true_when(w, r.holds, at, b));
                assert(exists|c: bool| true_when(w, r.holds, at, c));
            }
        },
    }
    assert(answers(w, r, at, answer));
}

/// Turned round, it answers the other way.
proof fn lemma_turned(w: World, of: Cond, not: Predicate, at: Scope, answer: Option<bool>)
    requires
        answers(w, of, at, answer),
        forall|p: means::Predicate| #[trigger]
            says(not.formal(), p) ==> (p matches means::Predicate::Not(s)
                && *s matches means::Predicate::Settle(q) && says(of.holds.formal(), *q)),
    ensures
        answers(
            w,
            Cond { holds: not, has: of.has, safe: of.has is None },
            at,
            turned_round(answer),
        ),
        !of.safe ==> answers(
            w,
            Cond { holds: not, has: of.has, safe: false },
            at,
            turned_round(answer),
        ),
{
    match answer {
        Some(b) => {
            lemma_negated(w, not, of.holds, at, b);
            assert(turned_round(answer) == Some(!b));
            assert(true_when(w, not, at, !b));
            assert(of.has matches Some(has) ==> true_when(w, has, at, true));
            assert(of.has is None ==> answer is Some);
            let turned = Cond { holds: not, has: of.has, safe: of.has is None };
            assert(turned.has == of.has);
            assert(match turned.has {
                None => turned_round(answer) is Some,
                Some(has) => true_when(w, has, at, turned_round(answer) is Some),
            });
            assert(true_when(w, turned.holds, at, !b));
            assert(answers(w, turned, at, turned_round(answer)));
        },
        None => {
            assert(of.has is Some);
            let b = if of.safe {
                false
            } else {
                choose|b: bool| true_when(w, of.holds, at, b)
            };
            assert(true_when(w, of.holds, at, b));
            lemma_negated(w, not, of.holds, at, b);
            assert(true_when(w, not, at, !b));
            let turned = Cond { holds: not, has: of.has, safe: false };
            assert(true_when(w, turned.holds, at, !b));
            assert(exists|c: bool| true_when(w, turned.holds, at, c));
            assert(match turned.has {
                None => turned_round(answer) is Some,
                Some(has) => true_when(w, has, at, turned_round(answer) is Some),
            });
            assert(turned_round(answer) is None);
            assert(answers(w, turned, at, turned_round(answer)));
        },
    }
}

/// What an `and` answers beside a truth: `held` is what it holds, turned round
/// where `turn` says so.
proof fn lemma_and_answers(
    w: World,
    of: Cond,
    held: Predicate,
    at: Scope,
    answer: Option<bool>,
    turn: bool,
)
    requires
        answers(w, of, at, answer),
        turn ==> forall|p: means::Predicate| #[trigger]
            says(held.formal(), p) ==> (p matches means::Predicate::Not(s)
                && *s matches means::Predicate::Settle(q) && says(of.holds.formal(), *q)),
        !turn ==> held == of.holds,
    ensures
        answers(
            w,
            Cond { holds: held, has: of.has, safe: false },
            at,
            match answer {
                Some(b) => Some(b != turn),
                None => None,
            },
        ),
{
    let r = Cond { holds: held, has: of.has, safe: false };
    match answer {
        Some(b) => {
            if turn {
                lemma_negated(w, held, of.holds, at, b);
            }
            assert(true_when(w, r.holds, at, b != turn));
            assert(answers(w, r, at, Some(b != turn)));
        },
        None => {
            let b = if of.safe {
                false
            } else {
                choose|b: bool| true_when(w, of.holds, at, b)
            };
            assert(true_when(w, of.holds, at, b));
            if turn {
                lemma_negated(w, held, of.holds, at, b);
            }
            assert(true_when(w, r.holds, at, b != turn));
            assert(exists|c: bool| true_when(w, r.holds, at, c));
            assert(answers(w, r, at, None));
        },
    }
}

/// An `and` that is followed has `false` where it is planned as nothing.
proof fn lemma_and_followed(q: Asked, whole: Expr, c: Expr)
    requires
        c.says is And,
        followed_truth(c),
    ensures
        settled(q, whole, c) ==> answer(q, whole, c) == Some(false),
{
    let parts = match c.says {
        Says::And(parts) => parts@,
        _ => Seq::empty(),
    };
    let i = choose|i: int|
        0 <= i < parts.len() && ((#[trigger] parts[i]).says is Compare || parts[i].says is Call)
            && anywhere(parts[i], is_required());
    lemma_required_mapped(q, parts[i]);
    assert(!settled(q, whole, parts[i]));
}

proof fn lemma_required_mapped(q: Asked, of: Expr)
    requires
        anywhere(of, is_required()),
    ensures
        mapped_in(q, of),
{
    assert(is_sure() =~= is_required());
    lemma_sure_mapped(q, of);
}

/// What the meaning says beside `true` and `false`.
proof fn lemma_bool_answer(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    node: Expr,
    negate: bool,
    whether: bool,
    other: Expr,
)
    requires
        other.says == Says::Bool(whether),
        followed_truth(node),
    ensures
        of_condition(q, whole, at, node, sign_of(negate), other) == match answer(q, whole, node) {
            Some(holds) => Some((holds == whether) == !negate),
            None => if settled(q, whole, node) || !(node.says is And) {
                Some(negate)
            } else {
                None
            },
        },
{
    assert(!is_truth(other));
}

/// What the meaning says beside `null`, where that is followed.
proof fn lemma_null_answer(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    node: Expr,
    negate: bool,
    other: Expr,
)
    requires
        other.says is Null,
        !is_order(sign_of(negate)),
        is_truth(node),
        sure_null(q, node),
    ensures
        of_condition(q, whole, at, node, sign_of(negate), other) == Some(
            (answer(q, whole, node) is None || (mapped_in(q, node) && computes_null(q, node)))
                == !negate,
        ),
{
    assert(!is_truth(other));
    assert(settled(q, whole, node) == !mapped_in(q, node)) by {
        if let Says::Among { how, values, .. } = node.says {
            if how is In {
                assert(is_written(values@[0]));
                assert(!(values@[0].says is Null));
            }
        }
    }
}

/// Both hold.
proof fn lemma_both(w: World, r: Predicate, a: Predicate, b: Predicate, at: Scope, x: bool, y: bool)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![a, b],
                ps,
            )),
        true_when(w, a, at, x),
        true_when(w, b, at, y),
    ensures
        true_when(w, r, at, x && y),
{
    let of = seq![a, b];
    let hold = seq![x, y];
    assert forall|i: int| 0 <= i < of.len() implies true_when(
        w,
        #[trigger] of[i],
        at,
        hold[i],
    ) by {}
    lemma_every_of(w, r, of, at, hold);
    assert(every(hold) == (x && y)) by {
        if every(hold) {
            assert(hold[0] && hold[1]);
        }
    }
}

/// One of some holds.
proof fn lemma_some_of(w: World, r: Predicate, of: Seq<Predicate>, at: Scope, hold: Seq<bool>)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, of),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        true_when(w, r, at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        exists|i: int| 0 <= i < hold.len() && hold[i],
    ) by {
        lemma_one_of_tells(w, p, of, at, hold);
    }
}

/// One of two holds.
proof fn lemma_either(
    w: World,
    r: Predicate,
    a: Predicate,
    b: Predicate,
    at: Scope,
    x: bool,
    y: bool,
)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, seq![a, b]),
        true_when(w, a, at, x),
        true_when(w, b, at, y),
    ensures
        true_when(w, r, at, x || y),
{
    let of = seq![a, b];
    let hold = seq![x, y];
    assert forall|i: int| 0 <= i < of.len() implies true_when(
        w,
        #[trigger] of[i],
        at,
        hold[i],
    ) by {}
    lemma_some_of(w, r, of, at, hold);
    assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (x || y)) by {
        if x {
            assert(hold[0]);
        }
        if y {
            assert(hold[1]);
        }
    }
}

/// A side of a condition whose `== null` is followed, where it names a field.
proof fn lemma_side_sure(q: Asked, node: Expr, n: int)
    requires
        sure_null(q, node),
        0 <= n < parts_of(node).len(),
        names_a_field(parts_of(node)[n]),
    ensures
        0 <= n < operands(node).len(),
        operands(node)[n] == parts_of(node)[n],
        !names_on_the_way(parts_of(node)[n]),
{
    lemma_parts_smaller(node);
    let part = parts_of(node)[n];
    match node.says {
        Says::Compare(left, _, right) => {
            assert(parts_of(node) =~= seq![*left, *right]);
            lemma_named_side(part);
        },
        Says::Among { of, how, values, .. } => {
            assert(parts_of(node) =~= seq![*of] + values@);
            if n > 0 {
                let value = values@[n - 1];
                assert(part == value);
                assert(literal_in(value) is Some) by {
                    if how is In || how is InFold {
                        assert(is_written(values@[n - 1]));
                    } else {
                        assert(plain_pattern(values@[n - 1]));
                    }
                }
                lemma_literal_nameless(value);
            } else {
                lemma_named_side(part);
            }
        },
        Says::Call { args, .. } => {
            assert(parts_of(node) =~= args@);
            assert(texts_like(q, args@[n]));
            lemma_named_side(part);
        },
        _ => {},
    }
}

proof fn lemma_named_side(of: Expr)
    requires
        names_a_field(of),
        sure_operand(of),
    ensures
        !names_on_the_way(of),
{
    if is_written(of) {
        lemma_literal_nameless(of);
    }
}

/// A literal names no field.
proof fn lemma_literal_nameless(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !names_a_field(of),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_parts_smaller(of);
        lemma_literal_nameless(*x);
    }
}

/// A literal that is not `null` has a value.
proof fn lemma_written_present(q: Asked, of: Expr)
    requires
        is_written(of),
    ensures
        !absent(q, of),
    decreases of,
{
    lemma_literal_nameless(of);
    let bared = bare(q, of);
    lemma_written_bare(q, of);
    assert(!(bared.says is Field));
    lemma_some_picks(q, reads(of));
    let picks = choose|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks);
    assert forall|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks) implies there(
        computed(q, of, picks),
    ) by {
        assert(!stops(q, of, picks, false));
    }
}

proof fn lemma_written_bare(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !(bare(q, of).says is Field),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_written_bare(q, *x);
    }
}

/// What lacks among the sides that name a field is what computes `null`.
proof fn lemma_computes(q: Asked, node: Expr, from: Seq<int>, hold: Seq<bool>)
    requires
        sure_null(q, node),
        hold.len() == from.len(),
        forall|k: int|
            0 <= k < from.len() ==> 0 <= #[trigger] from[k] < parts_of(node).len() && names_a_field(
                parts_of(node)[from[k]],
            ),
        forall|j: int|
            0 <= j < parts_of(node).len() && names_a_field(#[trigger] parts_of(node)[j])
                && !names_on_the_way(parts_of(node)[j]) ==> from.contains(j),
        forall|k: int|
            0 <= k < from.len() ==> #[trigger] hold[k] == absent(q, parts_of(node)[from[k]]),
    ensures
        (exists|i: int| 0 <= i < hold.len() && hold[i]) == computes_null(q, node),
{
    if exists|i: int| 0 <= i < hold.len() && hold[i] {
        let k = choose|i: int| 0 <= i < hold.len() && hold[i];
        lemma_side_sure(q, node, from[k]);
        assert(absent(q, operands(node)[from[k]]));
    }
    if computes_null(q, node) {
        let j = choose|i: int|
            0 <= i < operands(node).len() && absent(q, #[trigger] operands(node)[i]);
        lemma_operand_part(q, node, j);
        if !names_a_field(parts_of(node)[j]) {
            lemma_written_present(q, parts_of(node)[j]);
        }
        lemma_side_sure(q, node, j);
        assert(from.contains(j));
        let k = choose|k: int| 0 <= k < from.len() && from[k] == j;
        assert(hold[k]);
    }
}

/// Each side is a part of the condition, and sure.
proof fn lemma_operand_part(q: Asked, node: Expr, j: int)
    requires
        sure_null(q, node),
        0 <= j < operands(node).len(),
    ensures
        0 <= j < parts_of(node).len(),
        parts_of(node)[j] == operands(node)[j],
        sure_operand(operands(node)[j]),
{
    lemma_parts_smaller(node);
    match node.says {
        Says::Compare(left, _, right) => {
            assert(parts_of(node) =~= seq![*left, *right]);
        },
        Says::Among { of, values, how, .. } => {
            assert(parts_of(node) =~= seq![*of] + values@);
        },
        Says::Call { args, .. } => {
            assert(parts_of(node) =~= args@);
            assert(texts_like(q, args@[j]));
        },
        _ => {},
    }
}

} // verus!
