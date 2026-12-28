//! The order of a side beside `null`: `x < null` and its like.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is};
use super::kinds::{factor, is_zero};
#[cfg(verus_keep_ghost)]
use super::nulls::{
    field_name, lemma_nameless_unmapped, lemma_planned_as_null, lemma_planned_literal,
    lemma_present_there, lemma_sought_bare, sought,
};
#[cfg(verus_keep_ghost)]
use super::script::{all_optional, some_sure, views, went_on, with_field};
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, lemma_names, lemma_sure_mapped, lemma_unmapped, null_before};
use super::shape::{calculation, is_condition, is_remainder, reads_a_sure_field};
#[cfg(verus_keep_ghost)]
use super::truth_of;
use super::{Cond, Left, Lower, fields_in, is_field, literal_of, names_of, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    Nulled, absent, anywhere, bare, boxed_run, computed_beside, constant, double_typed, unordered,
    has_null as nulls_within, has_run, is_condition as is_truth, is_joined, is_order,
    is_remainder as remainder, is_run, is_zero_written, mapped_in, minus_zero_unknown,
    moves_dividend, moves_factor, named_beside_null, names_on_the_way, nulled, nulled_run,
    of_condition, of_values, plain_numbers, planned, planned_null, settled, text_of_sign,
    twice_box, unknown_under_string, unsure_order, unsure_sum, whole,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, are_picks, calc_of, computed, is_value, is_whole, literal_in, named_after,
    names_a_field, numeric, picked, places_from, reads, run_made, run_names, run_reads, run_type,
    run_types, some_argument_stops, some_names, some_operand_stops, stops, too_long, type_in,
    worked, worked_each,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, asked, kind, read_as};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, some_value};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_not_present_tells, lemma_one_of_tells, lemma_present_tells, one_of, tells, there,
    true_when, worth,
};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

impl Lower<'_> {
    /// `x < null` and its like ask of a field whether it has a value, for the
    /// index is asked for a range without an end. Elasticsearch takes the whole
    /// numbers of a sum to the other side first, and fails the query where it
    /// would take a factor there. What else is computed is not before or after
    /// `null`, and nor is a condition.
    #[verus_spec(r =>
        requires
            null_before(*null),
            !names_a_field(*null),
            is_truth(*of) ==> null.says is Null,
            is_truth(*of) ==> !(names_a_field(*of) && anywhere(*of, is_joined())),
            is_order(sign),
            followable(*old(self), *of, sign, *null),
            !unordered(*of, sign),
        ensures
            followed(*old(self), *final(self)),
            !is_truth(*of) ==> compares(*old(self), r, *of, sign, *null),
            is_truth(*of) ==> forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *of, sign, *null))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, of_condition(q, whole, old(self).asking, *of, sign, *null)),
    )]
    pub(super) fn before_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !reads_a_field(of) {
            self.unasked(of);
            let r = Cond::none();
            proof! {
                lemma_nameless_before(*old(self), r, *of, sign, *null);
            }
            return r;
        }
        if is_condition(of) {
            self.unasked(of);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                    implies self.fits(q, w, at) by {}
            }
            // Elasticsearch knows `in` of nothing but `null` when it plans.
            let r = if in_nothing_but_null(of) {
                Cond::none()
            } else {
                self.false_where_mapped(of)
            };
            proof! { lemma_condition_before(*old(self), r, *of, sign, *null); }
            return r;
        }
        let r = self.before_value(of, sign, null);
        r
    }

    /// The same of a side that is no condition and reads a field.
    #[verus_spec(r =>
        requires
            null_before(*null),
            !names_a_field(*null),
            names_a_field(*of),
            !is_truth(*of),
            is_order(sign),
            followable(*old(self), *of, sign, *null),
            !unordered(*of, sign),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *of, sign, *null),
    )]
    fn before_value(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        // Arithmetic takes numbers whose types are known.
        if self.unsure_sum(of) {
            let r = self.not_followed(of, null, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null))]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                        implies answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null)) by {
                    lemma_unsure_before(q, whole, old(self).asking, *of, sign, *null);
                }
            }
            return r;
        }
        let left = self.moved(of);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies left_nulled(q, left) == nulled(q, *of) && moved_from(q, *of, left) by {
                assert(self.fits(q, w, at));
                assert(sure_side(q, *of));
            }
        }
        let r = self.before_left(of, sign, null, left);
        r
    }

    /// The same, once the whole numbers have gone to the other side.
    #[verus_spec(r =>
        requires
            null_before(*null),
            !names_a_field(*null),
            names_a_field(*of),
            !is_truth(*of),
            is_order(sign),
            followable(*old(self), *of, sign, *null),
            forall|q: Asked, w: World, at: Scope|
                #[trigger] old(self).fits(q, w, at) ==> sure_side(q, *of) && left_nulled(q, left)
                    == nulled(q, *of) && moved_from(q, *of, left),
            !unordered(*of, sign),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *of, sign, *null),
    )]
    fn before_left(&mut self, of: &Expr, sign: Sign, null: &Expr, left: Left<'_>) -> Cond {
        let asks = match left {
            Left::One(one) => match self.asked_field(one, Ty::Text) {
                Some(field) if matches!(field.says, Says::Field { .. }) => Some(field),
                _ => None,
            },
            Left::Run(..) => None,
        };
        if let Some(field) = asks {
            if !is_field(of) {
                self.unasked(of);
            }
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                    implies self.fits(q, w, at) by {}
            }
            let has = self.there_before(field);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, has, at, of_values(q, whole, old(self).asking, *of, sign, *null))]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                        implies answers(w, has, at, of_values(q, whole, old(self).asking, *of, sign, *null)) by {
                    lemma_asks_answer(q, whole, old(self).asking, *of, sign, *null, left, *field);
                }
            }
            return has;
        }
        // Of `string(f)` it goes by the type of `f`.
        let open = match left {
            Left::One(one) => self.asked_field(one, Ty::Unknown).is_some(),
            Left::Run(..) => false,
        };
        if open || self.fails_with_null(left) {
            let r = self.not_followed(of, null, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null))]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                        implies answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null)) by {
                    assert(old(self).fits(q, w, at));
                    lemma_fails_before(q, whole, old(self).asking, *of, sign, *null);
                }
            }
            return r;
        }
        self.unasked(of);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies self.fits(q, w, at) by {}
        }
        let r = self.false_where_mapped(of);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    implies answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null)) by {
                lemma_order_answer(q, whole, old(self).asking, *of, sign, *null);
            }
        }
        r
    }

    /// Whether a field has a value, and no answer where it is optional and no
    /// index has it.
    #[verus_spec(r =>
        requires
            field.says is Field,
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    if mapped_in(q, *field) {
                        Some(there(meaning::value_of(q, field_name(*field))))
                    } else {
                        None
                    },
                ),
    )]
    fn there_before(&mut self, field: &Expr) -> Cond {
        self.start(false);
        proof_decl! { let ghost start = *self; }
        let value = self.value(field).term;
        proof_decl! {
            let ghost read = *self;
            let ghost term = value;
        }
        let has = Predicate::present(value);
        proof_decl! { let ghost present = has; }
        let r = self.answered(has, true);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(w, r, at, if mapped_in(q, *field) {
                    Some(there(meaning::value_of(q, field_name(*field))))
                } else {
                    None
                }) by {
                assert(start.fits(q, w, at) && read.fits(q, w, at));
                let name = field_name(*field);
                let v = meaning::value_of(q, name);
                assert(worth(w, term, at, v));
                lemma_present_there(w, present, term, at, v);
                lemma_read_one(*field, start, read);
                lemma_field_there(q, *field, read, r, present, w, at);
            }
        }
        r
    }

    /// False where an index has a field that it names, and no answer else.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    if mapped_in(q, *of) {
                        Some(false)
                    } else {
                        None
                    },
                ),
    )]
    pub(super) fn false_where_mapped(&mut self, of: &Expr) -> Cond {
        let never = Predicate::literal(Truth::False);
        proof! {
            assert(truth_of(false) == Truth::False);
            assert forall|w: World, at: Scope| #[trigger] true_when(w, never, at, false) by {
                lemma_is(w, never, at, false);
            }
        }
        if reads_a_sure_field(of) {
            let r = Cond::sure(never);
            proof! {
                assert forall|q: Asked| #[trigger] mapped_in(q, *of) by {
                    lemma_sure_mapped(q, *of);
                }
            }
            return r;
        }
        let fields = fields_in(of);
        let names = names_of(&fields);
        let mapped = self.mapped(&names);
        let r = Cond {
            holds: never,
            has: Some(mapped),
            safe: true,
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(w, r, at, if mapped_in(q, *of) { Some(false) } else { None }) by {
                lemma_unmapped(q, *of, fields@, names@);
                assert(true_when(w, mapped, at, any_mapped(q, names@)));
            }
        }
        r
    }

    /// Whether arithmetic over a field is in it whose numbers the query and the
    /// types do not give. A remainder is not solved, whatever its numbers are.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == unsure_sum(q, *of),
    )]
    fn unsure_sum(&self, of: &Expr) -> bool {
        reads_a_field(of)
            && has_arithmetic(of)
            && !(is_remainder(of) && of.parts().len() > 1)
            && !self.plain_numbers(of)
    }

    /// Whether it is numbers alone: those the query writes beside no field, and
    /// fields that are there and of a number type.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == plain_numbers(q, *node),
        decreases node,
    )]
    fn plain_numbers(&self, node: &Expr) -> bool {
        if !reads_a_field(node) {
            return matches!(literal_of(node), Some(Literal::Int(_) | Literal::Real(..)));
        }
        match &node.says {
            Says::Field { name, optional } => {
                return !*optional
                    && matches!(
                        self.ty(self.stands_for(name)),
                        Ty::Int | Ty::Long | Ty::Double
                    );
            }
            Says::Signed { of, .. } => return self.plain_numbers(of),
            Says::Math(_, rest) if rest.len() == 1 => {}
            Says::Call { name, args, .. } if calculation(name).is_some() && args.len() == 2 => {}
            _ => return false,
        }
        let parts = node.parts();
        proof! { lemma_parts_smaller(*node); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                parts@.len() == parts_of(*node).len(),
                forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
                forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
                forall|q: Asked, w: World, at: Scope, i: int|
                    #![trigger self.fits(q, w, at), parts_of(*node)[i]]
                    self.fits(q, w, at) && 0 <= i < n ==> plain_numbers(q, parts_of(*node)[i]),
                names_a_field(*node),
                (node.says matches Says::Math(_, ops) && ops@.len() == 1) || (node.says matches Says::Call { name, args, .. }
                    && calc_of(name@) is Some && args@.len() == 2),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
            if !self.plain_numbers(parts[n]) {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                        implies !plain_numbers(q, *node) by {
                        assert(!plain_numbers(q, parts_of(*node)[n as int]));
                    }
                }
                return false;
            }
            n += 1;
        }
        true
    }

    /// What is left of a side compared with `null` once Elasticsearch has taken
    /// the whole numbers it adds or takes away to the other side.
    #[verus_spec(r =>
        requires
            forall|q: Asked, w: World, at: Scope|
                #[trigger] self.fits(q, w, at) ==> sure_side(q, *node),
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> left_nulled(q, r) == nulled(q, *node) && moved_from(q, *node, r),
        decreases node,
    )]
    fn moved<'e>(&self, node: &'e Expr) -> Left<'e> {
        proof! { lemma_parts_smaller(*node); }
        match &node.says {
            Says::Signed { of, .. } if self.asked_field(node, Ty::Text).is_none() => {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                        implies sure_side(q, **of) && nulled(q, *node) == nulled(q, **of)
                            && mapped_in(q, *node) == mapped_in(q, **of) by {
                        lemma_under_sign(q, *node);
                    }
                }
                self.moved(of)
            }
            Says::Math(first, rest) if rest.len() == 1 => {
                let (calc, next) = &rest[0];
                let run = Left::Run(first, rest.as_slice());
                proof! { assert(parts_of(*node) =~= seq![**first, *next]); }
                if matches!(calc, Calc::Add | Calc::Subtract) && !self.double_typed(node) {
                    if !reads_a_field(next) {
                        proof! {
                            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                                implies sure_side(q, **first) && nulled(q, *node) == nulled(q, **first)
                                    && mapped_in(q, *node) == mapped_in(q, **first) by {
                                lemma_sum_goes(q, *node, **first, *next);
                            }
                        }
                        return self.moved(first);
                    }
                    if !reads_a_field(first) {
                        proof! {
                            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                                implies sure_side(q, *next) && nulled(q, *node) == nulled(q, *next)
                                    && mapped_in(q, *node) == mapped_in(q, *next) by {
                                lemma_sum_goes(q, *node, **first, *next);
                            }
                        }
                        return self.moved(next);
                    }
                }
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                        implies left_nulled(q, run) == nulled(q, *node) && moved_from(q, *node, run) by {
                        lemma_run_kept(q, *node, **first, *next, run);
                    }
                }
                run
            }
            Says::Math(first, rest) => {
                let run = Left::Run(first, rest.as_slice());
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                        implies left_nulled(q, run) == nulled(q, *node) && moved_from(q, *node, run) by {
                        lemma_long_kept(q, *node);
                    }
                }
                run
            }
            Says::Call { name, args, .. }
                if args.len() == 2
                    && (name.as_str() == "add" || name.as_str() == "subtract")
                    && !self.double_typed(node) =>
            {
                let (a, b) = (&args[0], &args[1]);
                proof! { assert(parts_of(*node) =~= seq![*a, *b]); }
                if !reads_a_field(b) {
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                            implies sure_side(q, *a) && nulled(q, *node) == nulled(q, *a)
                                && mapped_in(q, *node) == mapped_in(q, *a) by {
                            lemma_call_goes(q, *node, *a, *b);
                        }
                    }
                    return self.moved(a);
                }
                if !reads_a_field(a) {
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                            implies sure_side(q, *b) && nulled(q, *node) == nulled(q, *b)
                                && mapped_in(q, *node) == mapped_in(q, *b) by {
                            lemma_call_goes(q, *node, *a, *b);
                        }
                    }
                    return self.moved(b);
                }
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                        implies moved_from(q, *node, Left::One(node)) by {
                        lemma_call_kept(q, *node, *a, *b);
                    }
                }
                Left::One(node)
            }
            _ => {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at)
                        implies moved_from(q, *node, Left::One(node)) by {
                        lemma_kept(q, *node);
                    }
                }
                Left::One(node)
            }
        }
    }

    /// Whether Elasticsearch would take a factor of it to the other side.
    #[verus_spec(r =>
        requires
            forall|q: Asked, w: World, at: Scope|
                #[trigger] self.fits(q, w, at) ==> factors_plain(q, left),
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == left_fails(q, left),
    )]
    fn fails_with_null(&self, left: Left<'_>) -> bool {
        match left {
            Left::Run(first, rest) if rest.len() == 1 => {
                self.moves_factor(rest[0].0, first, &rest[0].1)
            }
            Left::Run(..) => false,
            Left::One(node) => match &node.says {
                Says::Call { name, args, .. } if args.len() == 2 => match factor(name) {
                    Some(calc) => self.moves_factor(calc, &args[0], &args[1]),
                    None => false,
                },
                _ => false,
            },
        }
    }

    /// Whether one operator has a factor that Elasticsearch takes over: a whole
    /// number that is not 0, and of `/` only where the quotient is no whole one.
    /// What a number is divided into it takes over also where that is 0.
    #[verus_spec(r =>
        requires
            forall|q: Asked, w: World, at: Scope|
                #[trigger] self.fits(q, w, at) && (calc is Multiply || calc is Divide)
                    ==> plain_pair(q, *first, *next),
        ensures
            !(calc is Multiply || calc is Divide) ==> !r,
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) && (calc is Multiply || calc is Divide)
                    ==> r == (solved_pair(q, calc, *first, *next) is Fails),
    )]
    fn moves_factor(&self, calc: Calc, first: &Expr, next: &Expr) -> bool {
        let rational = self.double_typed(first);
        let double = rational || self.double_typed(next);
        let r = if !reads_a_field(next) {
            let whole = !self.double_typed(next) && !is_zero(next);
            match calc {
                Calc::Multiply => whole,
                Calc::Divide => whole && double,
                _ => false,
            }
        } else if !reads_a_field(first) {
            match calc {
                Calc::Multiply => !rational && !is_zero(first),
                Calc::Divide => !rational && double,
                _ => false,
            }
        } else {
            false
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) && (calc is Multiply || calc is Divide)
                    implies r == (solved_pair(q, calc, *first, *next) is Fails) by {
                lemma_factor(q, calc, *first, *next);
            }
        }
        r
    }
}

/// Whether it is `in` of nothing but `null`, of what is no condition.
#[verus_spec(r => ensures r == nothing_but_null(*node))]
fn in_nothing_but_null(node: &Expr) -> bool {
    let Says::Among {
        of, how, values, ..
    } = &node.says
    else {
        return false;
    };
    if !matches!(how, How::In) || is_condition(of) {
        return false;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= values@.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] values@[i]).says is Null,
            nothing_but_null(*node) == (forall|i: int|
                0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null),
        decreases values@.len() - n,
    ))]
    while n < values.len() {
        if !matches!(values[n].says, Says::Null) {
            proof! { assert(!(values@[n as int].says is Null)); }
            return false;
        }
        n += 1;
    }
    true
}

/// Whether there is arithmetic in it.
#[verus_spec(r =>
    ensures
        r == has_run(*node),
    decreases node,
)]
fn has_arithmetic(node: &Expr) -> bool {
    match &node.says {
        Says::Math(..) => return true,
        Says::Call { name, .. } if calculation(name).is_some() => return true,
        _ => {}
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            !is_run(*node),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !has_run(#[trigger] parts_of(*node)[i]),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if has_arithmetic(parts[n]) {
            proof! { assert(has_run(parts_of(*node)[n as int])); }
            return true;
        }
        n += 1;
    }
    false
}

verus! {

// The order of a side beside `null` -----------------------------------------
/// Whether it is `in` of nothing but `null`, of what is no condition.
pub(super) open spec fn nothing_but_null(of: Expr) -> bool {
    of.says matches Says::Among { of: x, how, values, .. } && how is In && !is_truth(*x) && forall|
        i: int,
    |
        0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null
}

/// The operators of a run, the arguments of a call and its name, and what is
/// under a sign.
pub(super) open spec fn ops_of(of: Expr) -> Seq<(Calc, Expr)> {
    match of.says {
        Says::Math(_, ops) => ops@,
        _ => Seq::empty(),
    }
}

pub(super) open spec fn called_of(of: Expr) -> Text {
    match of.says {
        Says::Call { name, .. } => name@,
        _ => Seq::empty(),
    }
}

pub(super) open spec fn under_sign(of: Expr) -> Expr {
    match of.says {
        Says::Signed { of: x, .. } => *x,
        _ => of,
    }
}

pub(super) open spec fn is_optional(of: Expr) -> bool {
    of.says matches Says::Field { optional, .. } && optional
}

/// A side that names a field and whose arithmetic is followed.
pub(super) open spec fn sure_side(q: Asked, of: Expr) -> bool {
    names_a_field(of) && !unsure_sum(q, of)
}

/// The rule for one operator beside `null`.
pub(super) open spec fn solved_pair(q: Asked, calc: Calc, a: Expr, b: Expr) -> Nulled {
    let left = names_a_field(a);
    let right = names_a_field(b);
    let both_whole = whole(q, a) && whole(q, b);
    if left == right || calc is Modulo {
        Nulled::Stays
    } else if calc is Add || calc is Subtract {
        if !both_whole {
            Nulled::Stays
        } else if left {
            nulled(q, a)
        } else {
            nulled(q, b)
        }
    } else if calc is Divide && both_whole {
        Nulled::Stays
    } else if left {
        if moves_factor(q, b) {
            Nulled::Fails
        } else {
            Nulled::Stays
        }
    } else if moves_dividend(q, a, calc is Divide) {
        Nulled::Fails
    } else {
        Nulled::Stays
    }
}

/// What an order beside `null` is of what is left of a side.
pub(super) open spec fn left_nulled(q: Asked, left: Left) -> Nulled {
    match left {
        Left::One(of) => nulled(q, *of),
        Left::Run(first, rest) => if rest@.len() == 1 {
            solved_pair(q, rest@[0].0, *first, rest@[0].1)
        } else if rest@.len() == 0 {
            nulled(q, *first)
        } else {
            Nulled::Stays
        },
    }
}

/// Whether a call multiplies or divides and fails the query.
pub(super) open spec fn call_fails(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call { name, args, .. } && args@.len() == 2 && (calc_of(name@) matches Some(
    calc,
    ) && (calc is Multiply || calc is Divide) && solved_pair(q, calc, args@[0], args@[1]) is Fails)
}

/// Whether Elasticsearch would take a factor of what is left of a side.
pub(super) open spec fn left_fails(q: Asked, left: Left) -> bool {
    match left {
        Left::One(of) => call_fails(q, *of),
        Left::Run(first, rest) => rest@.len() == 1 && (rest@[0].0 is Multiply
            || rest@[0].0 is Divide) && solved_pair(q, rest@[0].0, *first, rest@[0].1) is Fails,
    }
}

/// Two operands of which one names a field, each of them numbers alone.
pub(super) open spec fn plain_pair(q: Asked, a: Expr, b: Expr) -> bool {
    &&& plain_numbers(q, a) && plain_numbers(q, b)
    &&& names_a_field(a) || names_a_field(b)
}

/// What is multiplied or divided in what is left of a side is numbers alone.
pub(super) open spec fn factors_plain(q: Asked, left: Left) -> bool {
    match left {
        Left::One(of) => of.says matches Says::Call { name, args, .. } ==> (args@.len() == 2 && (
        calc_of(name@) matches Some(calc) && (calc is Multiply || calc is Divide))) ==> plain_pair(
            q,
            args@[0],
            args@[1],
        ),
        Left::Run(first, rest) => rest@.len() == 1 && (rest@[0].0 is Multiply
            || rest@[0].0 is Divide) ==> plain_pair(q, *first, rest@[0].1),
    }
}

/// What an order beside `null` is of one side that is left.
pub(super) open spec fn concluded(q: Asked, of: Expr) -> bool {
    match sought(q, of, Ty::Text) {
        Some(field) if field.says is Field => nulled(q, of) == Nulled::Asks(field_name(field))
            && mapped_in(q, of) == mapped_in(q, field),
        _ => if sought(q, of, Ty::Unknown) is Some {
            nulled(q, of) is Fails
        } else {
            nulled(q, of) == if call_fails(q, of) {
                Nulled::Fails
            } else {
                Nulled::Stays
            }
        },
    }
}

/// What `moved` leaves of a side.
pub(super) open spec fn moved_from(q: Asked, of: Expr, left: Left) -> bool {
    &&& factors_plain(q, left)
    &&& match left {
        Left::One(one) => mapped_in(q, of) == mapped_in(q, *one) && concluded(q, *one),
        Left::Run(..) => left_nulled(q, left) == if left_fails(q, left) {
            Nulled::Fails
        } else {
            Nulled::Stays
        },
    }
}

/// Arithmetic names are not those of the other functions.
proof fn lemma_calc_names(name: Text)
    ensures
        calc_of(name) is Some ==> name != "string"@ && name != "length"@ && name != "indexOf"@
            && name != "concat"@ && name != "substring"@ && name != "between"@ && name != "number"@,
        name == "string"@ ==> calc_of(name) is None,
{
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    reveal_strlit("string");
    reveal_strlit("length");
    reveal_strlit("indexOf");
    reveal_strlit("concat");
    reveal_strlit("substring");
    reveal_strlit("between");
    reveal_strlit("number");
    if calc_of(name) is Some {
        assert(name == "add"@ || name == "subtract"@ || name == "multiply"@ || name == "divide"@
            || name == "modulo"@);
        assert(name.len() == 3 || name.len() == 6 || name.len() == 8);
        assert(name != "string"@) by {
            if name.len() == 6 {
                assert(name[0] != "string"@[0]);
            }
        }
        assert(name != "length"@) by {
            if name.len() == 6 {
                assert(name[0] != "length"@[0]);
            }
        }
        assert(name != "concat"@) by {
            if name.len() == 6 {
                assert(name[0] != "concat"@[0]);
            }
        }
        assert(name != "number"@) by {
            if name.len() == 6 {
                assert(name[0] != "number"@[0]);
            }
        }
    }
}

/// A number the query writes is a `double` where it is not whole.
proof fn lemma_written_number(q: Asked, of: Expr)
    requires
        literal_in(of) matches Some(w) && (w is Int || w is Real),
    ensures
        literal_in(of)->0 is Int ==> type_in(q, of) is Long && !double_typed(q, of),
        literal_in(of)->0 is Real ==> type_in(q, of) is Double && double_typed(q, of),
        !names_a_field(of),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_written_number(q, *x);
    }
}

/// Numbers alone are whole or `double`, and their type says which.
proof fn lemma_plain_typed(q: Asked, of: Expr)
    requires
        plain_numbers(q, of),
    ensures
        is_whole(type_in(q, of)) || type_in(q, of) is Double,
        double_typed(q, of) == (type_in(q, of) is Double),
        whole(q, of) == !double_typed(q, of),
    decreases of,
{
    lemma_parts_smaller(of);
    if !names_a_field(of) {
        lemma_written_number(q, of);
    } else {
        match of.says {
            Says::Field { .. } => {},
            Says::Signed { of: x, .. } => {
                lemma_plain_typed(q, *x);
            },
            Says::Math(first, rest) => {
                assert(parts_of(of) =~= seq![*first, rest@[0].1]);
                let next = rest@[0].1;
                assert(plain_numbers(q, parts_of(of)[0]) && plain_numbers(q, parts_of(of)[1]));
                lemma_plain_typed(q, *first);
                lemma_plain_typed(q, next);
                lemma_one_op_type(q, *first, rest@);
                if double_typed(q, of) {
                    let i = choose|i: int|
                        0 <= i < parts_of(of).len() && double_typed(q, #[trigger] parts_of(of)[i]);
                } else {
                    assert(!double_typed(q, parts_of(of)[0]) && !double_typed(q, parts_of(of)[1]));
                }
            },
            Says::Call { name, args, .. } => {
                assert(parts_of(of) =~= args@);
                assert(plain_numbers(q, parts_of(of)[0]) && plain_numbers(q, parts_of(of)[1]));
                lemma_calc_names(name@);
                lemma_plain_typed(q, args@[0]);
                lemma_plain_typed(q, args@[1]);
                if double_typed(q, of) {
                    let i = choose|i: int|
                        0 <= i < parts_of(of).len() && double_typed(q, #[trigger] parts_of(of)[i]);
                } else {
                    assert(!double_typed(q, parts_of(of)[0]) && !double_typed(q, parts_of(of)[1]));
                }
            },
            _ => {},
        }
    }
}

/// The type of one operator.
proof fn lemma_one_op_type(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>)
    requires
        rest.len() == 1,
    ensures
        run_type(type_in(q, first), run_types(q, rest)) == numeric(
            type_in(q, first),
            type_in(q, rest[0].1),
        ),
{
    assert(rest.drop_last() =~= Seq::<(Calc, Expr)>::empty());
    assert(run_types(q, rest.drop_last()) =~= Seq::<Ty>::empty());
    let types = run_types(q, rest);
    assert(types =~= seq![type_in(q, rest[0].1)]);
    assert(types.drop_last() =~= Seq::<Ty>::empty());
    assert(run_type(type_in(q, first), types.drop_last()) == type_in(q, first));
}

/// What a number without a field is, as a factor.
proof fn lemma_constant_factor(q: Asked, of: Expr, divides: bool)
    requires
        plain_numbers(q, of),
        !names_a_field(of),
    ensures
        moves_factor(q, of) == (!double_typed(q, of) && !(literal_in(of) matches Some(w)
            && is_zero_written(w))),
        moves_dividend(q, of, divides) == (!double_typed(q, of) && (divides || !(literal_in(of) matches Some(
        w,
        ) && is_zero_written(w)))),
{
    lemma_written_number(q, of);
}

/// Where a factor is taken over, as the code asks it.
proof fn lemma_factor(q: Asked, calc: Calc, a: Expr, b: Expr)
    requires
        calc is Multiply || calc is Divide,
        plain_pair(q, a, b),
    ensures
        solved_pair(q, calc, a, b) is Fails <==> if !names_a_field(b) {
            !double_typed(q, b) && !(literal_in(b) matches Some(w) && is_zero_written(w)) && (
            calc is Multiply || double_typed(q, a) || double_typed(q, b))
        } else if !names_a_field(a) {
            !double_typed(q, a) && if calc is Multiply {
                !(literal_in(a) matches Some(w) && is_zero_written(w))
            } else {
                double_typed(q, b)
            }
        } else {
            false
        },
{
    lemma_plain_typed(q, a);
    lemma_plain_typed(q, b);
    if !names_a_field(a) {
        lemma_constant_factor(q, a, calc is Divide);
    }
    if !names_a_field(b) {
        lemma_constant_factor(q, b, false);
    }
}

/// One operator of a run is the rule for one.
proof fn lemma_single_op(q: Asked, of: Expr, first: Expr, calc: Calc, next: Expr)
    requires
        of.says matches Says::Math(f, ops) && *f == first && ops@.len() == 1 && ops@[0] == (
        calc, next),
    ensures
        nulled(q, of) == solved_pair(q, calc, first, next),
{
    let ops = ops_of(of);
    assert(nulled(q, of) == nulled_run(q, of, 1));
    assert(nulled_run(q, of, 0) == nulled(q, first));
    assert((exists|i: int| 0 <= i < 0 && names_a_field((#[trigger] ops[i]).1)) == false);
    assert(forall|i: int| 0 <= i < 0 ==> whole(q, (#[trigger] ops[i]).1));
}

/// A call of two that is arithmetic is the rule for one operator.
proof fn lemma_call_pair(q: Asked, of: Expr, a: Expr, b: Expr)
    requires
        of.says matches Says::Call { name, args, .. } && args@ == seq![a, b] && (calc_of(name@) matches Some(
        calc,
        ) && !(calc is Modulo)),
    ensures
        nulled(q, of) == solved_pair(q, calc_of(called_of(of))->0, a, b),
{
    let name = called_of(of);
    lemma_calc_names(name);
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    assert("add"@ != "multiply"@ && "add"@ != "divide"@ && "subtract"@ != "multiply"@
        && "subtract"@ != "divide"@) by {
        assert("add"@.len() == 3 && "multiply"@.len() == 8 && "divide"@.len() == 6);
        assert("subtract"@[0] != "multiply"@[0]);
        assert("subtract"@.len() == 8);
    }
    assert("multiply"@ != "add"@ && "multiply"@ != "subtract"@ && "divide"@ != "add"@
        && "divide"@ != "subtract"@);
}

/// A sign over a side: what is under it is as sure.
proof fn lemma_under_sign(q: Asked, of: Expr)
    requires
        of.says is Signed,
        sure_side(q, of),
    ensures
        sure_side(q, under_sign(of)),
        nulled(q, of) == nulled(q, under_sign(of)),
        mapped_in(q, of) == mapped_in(q, under_sign(of)),
{
    let x = under_sign(of);
    lemma_parts_smaller(of);
    assert(parts_of(of) =~= seq![x]);
    lemma_anywhere_one(of, x, |e: Expr| is_run(e));
    lemma_mapped_one(q, of, x);
}

/// What holds somewhere in a node of one part holds in the part, but for the node.
proof fn lemma_anywhere_one(of: Expr, part: Expr, test: spec_fn(Expr) -> bool)
    requires
        parts_of(of) =~= seq![part],
    ensures
        anywhere(of, test) == (test(of) || anywhere(part, test)),
{
    assert(parts_of(of)[0] == part);
}

proof fn lemma_mapped_one(q: Asked, of: Expr, part: Expr)
    requires
        parts_of(of) =~= seq![part],
        !(of.says is Field),
        !(of.says is Unnamed),
    ensures
        mapped_in(q, of) == mapped_in(q, part),
{
    assert(parts_of(of)[0] == part);
}

/// A node of two parts, one of which names no field, reads what the other does.
proof fn lemma_mapped_two(q: Asked, of: Expr, a: Expr, b: Expr)
    requires
        parts_of(of) =~= seq![a, b],
        !(of.says is Field),
        !(of.says is Unnamed),
    ensures
        !names_a_field(b) ==> mapped_in(q, of) == mapped_in(q, a),
        !names_a_field(a) ==> mapped_in(q, of) == mapped_in(q, b),
{
    assert(parts_of(of)[0] == a && parts_of(of)[1] == b);
    if !names_a_field(a) {
        lemma_nameless_unmapped(q, a);
    }
    if !names_a_field(b) {
        lemma_nameless_unmapped(q, b);
    }
}

/// Whole numbers added to a side or taken from it go to the other side.
proof fn lemma_sum_goes(q: Asked, of: Expr, first: Expr, next: Expr)
    requires
        of.says matches Says::Math(f, ops) && *f == first && ops@.len() == 1 && ops@[0].1 == next
            && (ops@[0].0 is Add || ops@[0].0 is Subtract),
        sure_side(q, of),
        !double_typed(q, of),
    ensures
        !names_a_field(next) ==> sure_side(q, first) && nulled(q, of) == nulled(q, first)
            && mapped_in(q, of) == mapped_in(q, first),
        !names_a_field(first) && names_a_field(next) ==> sure_side(q, next) && nulled(q, of)
            == nulled(q, next) && mapped_in(q, of) == mapped_in(q, next),
{
    let calc = ops_of(of)[0].0;
    lemma_single_op(q, of, first, calc, next);
    lemma_parts_smaller(of);
    assert(parts_of(of) =~= seq![first, next]);
    lemma_names(of);
    assert(parts_of(of)[0] == first && parts_of(of)[1] == next);
    assert(anywhere(of, |e: Expr| is_run(e)));
    assert(plain_numbers(q, of));
    assert(plain_numbers(q, first) && plain_numbers(q, next));
    lemma_plain_typed(q, first);
    lemma_plain_typed(q, next);
    assert(!double_typed(q, parts_of(of)[0]) && !double_typed(q, parts_of(of)[1]));
    lemma_mapped_two(q, of, first, next);
}

/// One operator that stays: it fails the query or is false of what it computes.
proof fn lemma_run_kept(q: Asked, of: Expr, first: Expr, next: Expr, left: Left)
    requires
        of.says matches Says::Math(f, ops) && *f == first && ops@.len() == 1 && ops@[0].1 == next
            && ((ops@[0].0 is Add || ops@[0].0 is Subtract) ==> double_typed(q, of) || (
        names_a_field(first) && names_a_field(next))),
        left matches Left::Run(f, rest) && *f == first && rest@ == ops_of(of),
        sure_side(q, of),
    ensures
        left_nulled(q, left) == nulled(q, of),
        moved_from(q, of, left),
{
    let calc = ops_of(of)[0].0;
    lemma_single_op(q, of, first, calc, next);
    if !(calc is Modulo) {
        lemma_run_plain(q, of, first, next);
        if calc is Add || calc is Subtract {
            lemma_sum_stays(q, of, first, next);
        }
    }
}

/// A sure run of one operator that is no remainder is numbers alone.
proof fn lemma_run_plain(q: Asked, of: Expr, first: Expr, next: Expr)
    requires
        of.says matches Says::Math(f, ops) && *f == first && ops@.len() == 1 && ops@[0].1 == next
            && !(ops@[0].0 is Modulo),
        sure_side(q, of),
    ensures
        parts_of(of) =~= seq![first, next],
        plain_pair(q, first, next),
        whole(q, first) == !double_typed(q, first),
        whole(q, next) == !double_typed(q, next),
{
    lemma_parts_smaller(of);
    assert(parts_of(of) =~= seq![first, next]);
    assert(parts_of(of)[0] == first && parts_of(of)[1] == next);
    lemma_names(of);
    assert(is_run(of));
    assert(has_run(of));
    assert(!remainder(of)) by {
        assert(!(ops_of(of)[0].0 is Modulo));
    }
    assert(plain_numbers(q, of));
    assert(plain_numbers(q, parts_of(of)[0]) && plain_numbers(q, parts_of(of)[1]));
    lemma_plain_typed(q, first);
    lemma_plain_typed(q, next);
}

/// A sum of two fields, or of `double`s, stays.
proof fn lemma_sum_stays(q: Asked, of: Expr, first: Expr, next: Expr)
    requires
        of.says matches Says::Math(f, ops) && *f == first && ops@.len() == 1 && ops@[0].1 == next
            && (ops@[0].0 is Add || ops@[0].0 is Subtract),
        parts_of(of) =~= seq![first, next],
        double_typed(q, of) || (names_a_field(first) && names_a_field(next)),
        whole(q, first) == !double_typed(q, first),
        whole(q, next) == !double_typed(q, next),
    ensures
        solved_pair(q, ops_of(of)[0].0, first, next) is Stays,
{
    if !(names_a_field(first) && names_a_field(next)) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && double_typed(q, #[trigger] parts_of(of)[i]);
        assert(i == 0 || i == 1);
        assert(!(whole(q, first) && whole(q, next)));
    }
}

/// A run of more operators is a remainder, which is not solved.
proof fn lemma_long_kept(q: Asked, of: Expr)
    requires
        of.says matches Says::Math(_, ops) && ops@.len() != 1,
        sure_side(q, of),
    ensures
        nulled(q, of) is Stays,
        ops_of(of).len() > 1,
{
    let ops = ops_of(of);
    lemma_parts_smaller(of);
    assert(anywhere(of, |e: Expr| is_run(e)));
    assert(!plain_numbers(q, of));
    assert(remainder(of) && parts_of(of).len() > 1);
    assert(parts_of(of).len() == ops.len() + 1);
    assert(ops[ops.len() - 1].0 is Modulo);
    assert(nulled(q, of) == nulled_run(q, of, ops.len()));
}

/// `add` or `subtract` of whole numbers and a side.
proof fn lemma_call_goes(q: Asked, of: Expr, a: Expr, b: Expr)
    requires
        of.says matches Says::Call { name, args, .. } && args@ == seq![a, b] && (name@ == "add"@
            || name@ == "subtract"@),
        sure_side(q, of),
        !double_typed(q, of),
    ensures
        !names_a_field(b) ==> sure_side(q, a) && nulled(q, of) == nulled(q, a) && mapped_in(q, of)
            == mapped_in(q, a),
        !names_a_field(a) && names_a_field(b) ==> sure_side(q, b) && nulled(q, of) == nulled(q, b)
            && mapped_in(q, of) == mapped_in(q, b),
{
    lemma_call_plain(q, of, a, b);
    lemma_call_pair(q, of, a, b);
    assert(!double_typed(q, parts_of(of)[0]) && !double_typed(q, parts_of(of)[1]));
    lemma_mapped_two(q, of, a, b);
}

/// A sure call of `add`, `subtract`, `multiply` or `divide` is numbers alone.
proof fn lemma_call_plain(q: Asked, of: Expr, a: Expr, b: Expr)
    requires
        of.says matches Says::Call { name, args, .. } && args@ == seq![a, b] && (calc_of(name@) matches Some(
        calc,
        ) && !(calc is Modulo)),
        sure_side(q, of),
    ensures
        parts_of(of) =~= seq![a, b],
        names_a_field(a) || names_a_field(b),
        plain_pair(q, a, b),
        whole(q, a) == !double_typed(q, a),
        whole(q, b) == !double_typed(q, b),
{
    lemma_parts_smaller(of);
    assert(parts_of(of) =~= seq![a, b]);
    assert(parts_of(of)[0] == a && parts_of(of)[1] == b);
    lemma_names(of);
    let name = called_of(of);
    assert(is_run(of)) by {
        reveal_strlit("add");
    }
    assert(anywhere(of, |e: Expr| is_run(e)));
    assert(!remainder(of)) by {
        reveal_strlit("modulo");
        assert(name != "modulo"@);
    }
    assert(plain_numbers(q, of));
    assert(plain_numbers(q, a) && plain_numbers(q, b));
    lemma_plain_typed(q, a);
    lemma_plain_typed(q, b);
}

/// `add` or `subtract` that stays: it is false of what it computes.
proof fn lemma_call_kept(q: Asked, of: Expr, a: Expr, b: Expr)
    requires
        of.says matches Says::Call { name, args, .. } && args@ == seq![a, b] && (name@ == "add"@
            || name@ == "subtract"@),
        names_a_field(a),
        names_a_field(b),
        sure_side(q, of),
    ensures
        moved_from(q, of, Left::One(&of)),
{
    let name = called_of(of);
    lemma_call_pair(q, of, a, b);
    lemma_calc_names(name);
    assert(name != "string"@);
}

/// Where a chain of signs and `string()` comes to a field, its order asks it.
proof fn lemma_sought_nulled(q: Asked, of: Expr, texts: Ty)
    requires
        sought(q, of, texts) is Some,
    ensures
        ({
            let field = sought(q, of, texts)->0;
            &&& field.says is Field || field.says is Unnamed
            &&& mapped_in(q, of) == mapped_in(q, field)
            &&& field.says is Unnamed ==> nulled(q, of) is Fails && sought(q, of, Ty::Unknown) is Some
            &&& texts is Unknown && (field.says matches Says::Field { name, .. } && kind(
                read_as(q.renamed, name@),
                q.ecs,
            ) is Unknown) ==> unknown_under_string(q, of)
            &&& texts is Unknown && field.says is Field && of.says is Call ==> nulled(q, of) is Fails
            &&& texts is Text && field.says is Field ==> (bare(q, of) == field || !(of.says is Call))
        }),
    decreases of,
{
    lemma_parts_smaller(of);
    lemma_sought_bare(q, of);
    match of.says {
        Says::Signed { minus, of: x } => {
            assert(parts_of(of) =~= seq![*x]);
            lemma_mapped_one(q, of, *x);
            lemma_sought_nulled(q, *x, texts);
        },
        Says::Call { name, args, .. } => {
            assert(parts_of(of) =~= args@);
            assert(parts_of(of) =~= seq![args@[0]]);
            lemma_mapped_one(q, of, args@[0]);
            lemma_sought_nulled(q, args@[0], texts);
        },
        _ => {},
    }
}

/// What `moved` keeps as it is.
proof fn lemma_kept(q: Asked, of: Expr)
    requires
        sure_side(q, of),
        !(of.says is Math),
        of.says is Signed ==> sought(q, of, Ty::Text) is Some,
        of.says matches Says::Call { name, args, .. } ==> (args@.len() == 2 && (name@ == "add"@
            || name@ == "subtract"@)) ==> double_typed(q, of),
    ensures
        moved_from(q, of, Left::One(&of)),
{
    lemma_parts_smaller(of);
    lemma_call_factors(q, of);
    lemma_concluded(q, of);
}

/// What a call multiplies or divides is numbers alone.
proof fn lemma_call_factors(q: Asked, of: Expr)
    requires
        sure_side(q, of),
    ensures
        factors_plain(q, Left::One(&of)),
{
    if let Says::Call { name, args, .. } = of.says {
        if args@.len() == 2 && (calc_of(name@) matches Some(calc) && (calc is Multiply
            || calc is Divide)) {
            assert(args@ =~= seq![args@[0], args@[1]]);
            lemma_call_plain(q, of, args@[0], args@[1]);
        }
    }
}

proof fn lemma_concluded(q: Asked, of: Expr)
    requires
        sure_side(q, of),
        !(of.says is Math),
        of.says is Signed ==> sought(q, of, Ty::Text) is Some,
        of.says matches Says::Call { name, args, .. } ==> (args@.len() == 2 && (name@ == "add"@
            || name@ == "subtract"@)) ==> double_typed(q, of),
    ensures
        concluded(q, of),
{
    lemma_parts_smaller(of);
    if sought(q, of, Ty::Text) is Some {
        lemma_sought_nulled(q, of, Ty::Text);
    }
    if sought(q, of, Ty::Unknown) is Some {
        lemma_sought_nulled(q, of, Ty::Unknown);
    }
    match of.says {
        Says::Field { .. } => {},
        Says::Unnamed(_) => {},
        Says::Signed { of: x, .. } => {
            assert(parts_of(of) =~= seq![*x]);
            lemma_sought_nulled(q, *x, Ty::Text);
            if sought(q, of, Ty::Text)->0.says is Field {
                lemma_signed_asks(q, of);
            }
        },
        Says::Call { name, args, .. } => {
            if name@ == "string"@ && args@.len() == 1 {
                assert(args@ =~= seq![args@[0]]);
                lemma_string_concluded(q, of, args@[0]);
            } else {
                lemma_call_concluded(q, of);
            }
        },
        _ => {},
    }
}

/// A `+` before a field, or before `string()` of one.
proof fn lemma_signed_asks(q: Asked, of: Expr)
    requires
        of.says is Signed,
        sought(q, of, Ty::Text) matches Some(f) && f.says is Field,
    ensures
        nulled(q, of) == Nulled::Asks(field_name(sought(q, of, Ty::Text)->0)),
    decreases of,
{
    let x = under_sign(of);
    lemma_field_asks(q, x);
}

proof fn lemma_field_asks(q: Asked, of: Expr)
    requires
        sought(q, of, Ty::Text) matches Some(f) && f.says is Field,
    ensures
        nulled(q, of) == Nulled::Asks(field_name(sought(q, of, Ty::Text)->0)),
    decreases of,
{
    match of.says {
        Says::Signed { of: x, .. } => {
            lemma_field_asks(q, *x);
        },
        Says::Call { name, args, .. } => {
            let a = args@[0];
            let field = sought(q, of, Ty::Text)->0;
            lemma_sought_bare(q, a);
            lemma_sought_bare(q, of);
            assert(sought(q, a, Ty::Text) == Some(field));
            assert(bare(q, a) == field);
            lemma_under_known(q, a, field);
            assert(type_in(q, field) is Text);
        },
        _ => {},
    }
}

/// What comes to a field of a known type has no field of unknown type under it.
proof fn lemma_under_known(q: Asked, of: Expr, field: Expr)
    requires
        sought(q, of, Ty::Text) == Some(field),
        field.says matches Says::Field { name, .. } && !(kind(
            read_as(q.renamed, name@),
            q.ecs,
        ) is Unknown),
    ensures
        !unknown_under_string(q, of),
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: x } => {
            lemma_under_known(q, *x, field);
        },
        Says::Call { name, args, .. } => {
            lemma_under_known(q, args@[0], field);
        },
        _ => {},
    }
}

/// A field of unknown type under `string()` is found as one.
proof fn lemma_under_found(q: Asked, of: Expr)
    requires
        unknown_under_string(q, of),
    ensures
        sought(q, of, Ty::Unknown) matches Some(f) && f.says matches Says::Field { name, .. }
            && kind(read_as(q.renamed, name@), q.ecs) is Unknown,
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: x } => {
            lemma_under_found(q, *x);
        },
        Says::Call { name, args, .. } => {
            lemma_under_found(q, args@[0]);
        },
        _ => {},
    }
}

/// `string()` of one argument.
proof fn lemma_string_concluded(q: Asked, of: Expr, a: Expr)
    requires
        of.says matches Says::Call { name, args, .. } && name@ == "string"@ && args@ == seq![a],
    ensures
        concluded(q, of),
{
    lemma_parts_smaller(of);
    assert(parts_of(of) =~= seq![a]);
    let name = called_of(of);
    lemma_calc_names(name);
    assert(!call_fails(q, of));
    lemma_sought_bare(q, a);
    lemma_sought_bare(q, of);
    match sought(q, of, Ty::Text) {
        Some(field) if field.says is Field => {
            lemma_field_asks(q, of);
            lemma_sought_nulled(q, of, Ty::Text);
        },
        _ => {
            if sought(q, of, Ty::Unknown) is Some {
                lemma_sought_nulled(q, of, Ty::Unknown);
                lemma_sought_nulled(q, a, Ty::Unknown);
            } else {
                if unknown_under_string(q, a) {
                    lemma_under_found(q, a);
                }
                let under = bare(q, a);
                if under.says is Field && type_in(q, under) is Text {
                    assert(sought(q, a, Ty::Text) == Some(under));
                }
                assert(nulled(q, of) is Stays);
            }
        },
    }
}

/// Every other call.
proof fn lemma_call_concluded(q: Asked, of: Expr)
    requires
        sure_side(q, of),
        of.says matches Says::Call { name, args, .. } && !(name@ == "string"@ && args@.len() == 1)
            && ((args@.len() == 2 && (name@ == "add"@ || name@ == "subtract"@)) ==> double_typed(
            q,
            of,
        )),
    ensures
        concluded(q, of),
{
    let name = called_of(of);
    let args = match of.says { Says::Call { args, .. } => args@, _ => Seq::empty() };
    assert(sought(q, of, Ty::Text) is None);
    assert(sought(q, of, Ty::Unknown) is None);
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    assert("add"@ != "multiply"@ && "add"@ != "divide"@ && "subtract"@ != "multiply"@
        && "subtract"@ != "divide"@) by {
        assert("add"@.len() == 3 && "multiply"@.len() == 8 && "divide"@.len() == 6);
        assert("subtract"@[0] != "multiply"@[0]);
        assert("subtract"@.len() == 8);
    }
    if args.len() == 2 && calc_of(name) is Some {
        let (a, b) = (args[0], args[1]);
        assert(args =~= seq![a, b]);
        let calc = calc_of(name)->0;
        if !(calc is Modulo) {
            lemma_call_plain(q, of, a, b);
            lemma_call_pair(q, of, a, b);
            if calc is Add || calc is Subtract {
                assert(name == "add"@ || name == "subtract"@);
                let i = choose|i: int|
                    0 <= i < parts_of(of).len() && double_typed(q, #[trigger] parts_of(of)[i]);
                assert(nulled(q, of) is Stays);
            }
        } else {
            reveal_strlit("modulo");
            assert(name == "modulo"@);
            assert(name.len() == 6);
            assert(name != "divide"@) by {
                assert("divide"@[0] != "modulo"@[0]);
            }
            assert(nulled(q, of) is Stays);
        }
    } else {
        assert(!call_fails(q, of));
        if args.len() == 2 {
            assert(name != "add"@ && name != "subtract"@ && name != "multiply"@ && name
                != "divide"@);
        }
        assert(nulled(q, of) is Stays);
    }
}

/// What a lowering reads of one field.
proof fn lemma_read_one(field: Expr, start: Lower, read: Lower)
    requires
        field.says is Field,
        went_on(start, read, reads(field)),
        start.reads.optional@.len() == 0,
        !start.reads.sure,
    ensures
        read.reads.sure == !is_optional(field),
        views(read.reads.optional@) =~= if is_optional(field) {
            seq![field_name(field)]
        } else {
            Seq::<Text>::empty()
        },
{
    let name = field_name(field);
    let optional = is_optional(field);
    let one = reads(field);
    assert(one =~= seq![(name, optional)]);
    assert(one[0].1 == optional);
    assert(some_sure(one) == !optional);
    assert(one.drop_last() =~= Seq::<(Text, bool)>::empty());
    assert(views(start.reads.optional@) =~= Seq::<Text>::empty());
    assert(all_optional(Seq::<Text>::empty(), one.drop_last()) =~= Seq::<Text>::empty());
    assert(all_optional(Seq::<Text>::empty(), one) == with_field(Seq::<Text>::empty(), name, optional));
}

/// An order with `null` of a side that is no condition and whose arithmetic is
/// followed: what it asks of the field, where an index has one it reads.
proof fn lemma_order_answer(q: Asked, whole: Expr, at: ByteSpan, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        is_order(sign),
        names_a_field(of),
        !unsure_sum(q, of),
        !boxed_run(q, of, sign, null),
        !(nulled(q, of) is Fails),
        !unordered(of, sign),
    ensures
        of_values(q, whole, at, of, sign, null) == if !mapped_in(q, of) {
            None
        } else {
            match nulled(q, of) {
                Nulled::Asks(field) => Some(there(meaning::value_of(q, field))),
                _ => Some(false),
            }
        },
{
    lemma_order_unboxed(q, whole, of, sign, null);
    assert(planned(q, null) == Value::Missing) by {
        lemma_planned_as_null(null);
    }
    assert(!mapped_in(q, null)) by {
        lemma_nameless_unmapped(q, null);
    }
}

/// The condition that asks a field whether it has a value.
proof fn lemma_field_there(
    q: Asked,
    field: Expr,
    read: Lower,
    r: Cond,
    present: Predicate,
    w: World,
    at: Scope,
)
    requires
        field.says is Field,
        read.reads.sure == !is_optional(field),
        views(read.reads.optional@) =~= if is_optional(field) {
            seq![field_name(field)]
        } else {
            Seq::<Text>::empty()
        },
        r.safe,
        r.holds == present,
        true_when(w, present, at, there(meaning::value_of(q, field_name(field)))),
        r.has is Some <==> !read.reads.sure && read.reads.optional@.len() > 0,
        r.has matches Some(has) ==> true_when(w, has, at, any_mapped(q, read.reads.optional@)),
    ensures
        answers(
            w,
            r,
            at,
            if mapped_in(q, field) {
                Some(there(meaning::value_of(q, field_name(field))))
            } else {
                None
            },
        ),
{
    let name = field_name(field);
    assert(views(read.reads.optional@).len() == read.reads.optional@.len());
    assert(parts_of(field) =~= Seq::<Expr>::empty());
    assert(mapped_in(q, field) == (!is_optional(field) || meaning::is_mapped(q, name)));
    if is_optional(field) {
        assert(views(read.reads.optional@)[0] == read.reads.optional@[0]@);
        assert(any_mapped(q, read.reads.optional@) == meaning::is_mapped(q, name));
    }
}

/// An order with `null` of what the index is asked about.
proof fn lemma_asks_answer(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    of: Expr,
    sign: Sign,
    null: Expr,
    left: Left,
    field: Expr,
)
    requires
        null_before(null),
        !names_a_field(null),
        is_order(sign),
        names_a_field(of),
        !unsure_sum(q, of),
        !boxed_run(q, of, sign, null),
        left matches Left::One(one) && sought(q, *one, Ty::Text) == Some(field),
        field.says is Field,
        left_nulled(q, left) == nulled(q, of),
        moved_from(q, of, left),
        !unordered(of, sign),
    ensures
        of_values(q, whole, at, of, sign, null) == if mapped_in(q, field) {
            Some(there(meaning::value_of(q, field_name(field))))
        } else {
            None
        },
{
    assert(nulled(q, of) == Nulled::Asks(field_name(field)));
    assert(mapped_in(q, of) == mapped_in(q, field));
    lemma_order_answer(q, whole, at, of, sign, null);
}

/// Nothing but the arithmetic makes a box of an order with `null`.
proof fn lemma_order_unboxed(q: Asked, whole: Expr, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        is_order(sign),
        names_a_field(of),
    ensures
        !twice_box(q, whole, of, sign, null),
        !twice_box(q, whole, null, sign, of),
        !named_beside_null(of, sign, null),
        !computed_beside(q, of, null),
        !minus_zero_unknown(q, of, null),
{
    lemma_planned_as_null(null);
    lemma_planned_literal(null);
}

/// One that reads no field has no answer.
proof fn lemma_nameless_before(old: Lower, r: Cond, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        is_truth(of) ==> null.says is Null,
        is_order(sign),
        !names_a_field(of),
        followable(old, of, sign, null),
        forall|w: World, at: Scope| #[trigger] answers(w, r, at, None),
    ensures
        !is_truth(of) ==> compares(old, r, of, sign, null),
        is_truth(of) ==> forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger answers(w, r, at, of_condition(q, whole, old.asking, of, sign, null))]
            old.fits(q, w, at) && old.merged.is_of(whole) ==> answers(
                w,
                r,
                at,
                of_condition(q, whole, old.asking, of, sign, null),
            ),
{
    if is_truth(of) {
        assert forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger answers(w, r, at, of_condition(q, whole, old.asking, of, sign, null))]
            old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
            w,
            r,
            at,
            of_condition(q, whole, old.asking, of, sign, null),
        ) by {
            lemma_nameless_settled(q, whole, of);
            lemma_planned_as_null(null);
            assert(of_condition(q, whole, old.asking, of, sign, null) is None);
        }
    } else {
        assert forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger answers(w, r, at, of_values(q, whole, old.asking, of, sign, null))]
            old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
            w,
            r,
            at,
            of_values(q, whole, old.asking, of, sign, null),
        ) by {
            lemma_nameless_values(q, whole, old.asking, of, sign, null);
        }
    }
}

proof fn lemma_nameless_values(q: Asked, whole: Expr, at: ByteSpan, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        is_order(sign),
        !names_a_field(of),
        !boxed_run(q, of, sign, null),
    ensures
        of_values(q, whole, at, of, sign, null) is None,
{
    lemma_planned_as_null(null);
    lemma_planned_literal(null);
    assert(!computed_beside(q, of, null));
    assert(!minus_zero_unknown(q, of, null));
    assert(!unsure_order(q, of, sign, null));
    assert(planned(q, null) == Value::Missing);
    assert(!mapped_in(q, of)) by {
        lemma_nameless_unmapped(q, of);
    }
    assert(!mapped_in(q, null)) by {
        lemma_nameless_unmapped(q, null);
    }
}

/// What reads no field is known when it is planned.
proof fn lemma_nameless_settled(q: Asked, whole: Expr, c: Expr)
    requires
        !names_a_field(c),
    ensures
        settled(q, whole, c),
    decreases c,
{
    lemma_names(c);
    lemma_parts_smaller(c);
    lemma_nameless_unmapped(q, c);
    match c.says {
        Says::And(all) | Says::Or(all) => {
            assert(parts_of(c) =~= all@);
            assert forall|i: int| 0 <= i < all@.len() implies settled(q, whole, #[trigger] all@[i]) by {
                assert(parts_of(c)[i] == all@[i]);
                lemma_nameless_settled(q, whole, all@[i]);
            }
        },
        Says::Not(x) => {
            assert(parts_of(c) =~= seq![*x]);
            assert(parts_of(c)[0] == *x);
            lemma_nameless_settled(q, whole, *x);
        },
        _ => {},
    }
}

/// A condition that names a field and is not joined to another.
proof fn lemma_condition_before(old: Lower, r: Cond, of: Expr, sign: Sign, null: Expr)
    requires
        null.says is Null,
        is_order(sign),
        is_truth(of),
        names_a_field(of),
        !anywhere(of, is_joined()),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                if !nothing_but_null(of) && mapped_in(q, of) {
                    Some(false)
                } else {
                    None
                },
            ),
    ensures
        forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger answers(w, r, at, of_condition(q, whole, old.asking, of, sign, null))]
            old.fits(q, w, at) && old.merged.is_of(whole) ==> answers(
                w,
                r,
                at,
                of_condition(q, whole, old.asking, of, sign, null),
            ),
{
    assert(!(of.says is And || of.says is Or || of.says is Not));
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_condition(q, whole, old.asking, of, sign, null))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_condition(q, whole, old.asking, of, sign, null),
    ) by {
        assert(settled(q, whole, of) == (!mapped_in(q, of) || nothing_but_null(of)));
        assert(!is_truth(null));
    }
}

/// Arithmetic that is not followed is a box.
proof fn lemma_unsure_before(q: Asked, whole: Expr, at: ByteSpan, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        is_order(sign),
        !is_truth(of),
        unsure_sum(q, of),
        !unordered(of, sign),
    ensures
        of_values(q, whole, at, of, sign, null) == Some(asked(q, text_of_sign(sign), at)),
{
    lemma_planned_as_null(null);
}

/// And so is what Elasticsearch fails on.
proof fn lemma_fails_before(q: Asked, whole: Expr, at: ByteSpan, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        is_order(sign),
        !is_truth(of),
        names_a_field(of),
        nulled(q, of) is Fails,
        !unordered(of, sign),
    ensures
        of_values(q, whole, at, of, sign, null) == Some(asked(q, text_of_sign(sign), at)),
{
    lemma_planned_as_null(null);
}

} // verus!
