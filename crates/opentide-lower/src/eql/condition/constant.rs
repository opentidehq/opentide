//! A side beside a constant that the query computes, `length(process.name) > 2 + 3`:
//! Elasticsearch works the constant out before it asks anything, so the side stands beside
//! the literal it comes to, and is a box where that is not known here.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::beside::{
    is_box, lemma_asks_unsigned, lemma_index_side, lemma_value_beside, literal_answer, turned_of,
};
use super::beside::{is_high_text, turns};
#[cfg(verus_keep_ghost)]
use super::compared::{field_answer, is_minus_zero_written, lemma_literal_no_name};
use super::compared::{is_unsure, of_other_kinds};
#[cfg(verus_keep_ghost)]
use super::computed::{is_computed, lemma_constant_meets, lemma_missing_meets, script_answer};
#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is};
#[cfg(verus_keep_ghost)]
use super::doubles::is_followed;
#[cfg(verus_keep_ghost)]
use super::kinds::unsigned_of;
use super::kinds::{Kind, is_large, nearest, reads_minus_zero, unsigned};
use super::known::{constant_of, is_unknown_side};
#[cfg(verus_keep_ghost)]
use super::known::{is_constant, type_of_value};
use super::nulls::{has_named_run, reads_places_only};
use super::planned::known_order;
#[cfg(verus_keep_ghost)]
use super::script::lemma_text_names;
use super::shape::is_negated;
#[cfg(verus_keep_ghost)]
use super::shape::{lemma_no_field, lemma_null_written};
#[cfg(verus_keep_ghost)]
use super::truth_of;
use super::{Cond, Lower, is_minus_zero, literal_of, mirrored, reads_a_field, truth};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    anywhere, asked_beside, asks_under, bare, boxed_run, constant, constants, factor_taken_over,
    gone_over, high_text, is_condition as is_truth, is_order, is_text_of_minus_zero, mapped_in,
    may_round, meets, minus_zero_unknown, names_on_the_way, negated_side, number_kind,
    of_other_kinds as other_kinds, of_values, only_places, past_doubles, planned, planned_null,
    scaled_field, signed_field, twice_box, unknown_side, unordered, unsure_constant,
    unsure_text_order,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::constants::known_constant;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{literal_in, names_a_field, to_float, type_in, type_of_written};
use crate::eql::value::Literal;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, itself};
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// A comparison with what the query computes from literals.
    #[verus_spec(r =>
        requires
            !is_truth(*left),
            !names_a_field(*right),
            !planned_null(*right),
            literal_in(*right) is None,
            followable(*old(self), *left, sign, *right),
            !unordered(*left, sign),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> !anywhere(*left, scaled_field(q)) && !anywhere(
                    *right,
                    scaled_field(q),
                ),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *left, sign, *right),
    )]
    pub(super) fn beside_constant(&mut self, left: &Expr, right: &Expr, sign: Sign) -> Cond {
        // Elasticsearch may plan another constant than is computed here.
        let known = if is_unsure(right) {
            None
        } else {
            constant_of(right)
        };
        let r = match known {
            Some(literal) => self.beside_known(left, right, sign, literal),
            None => {
                let r = self.not_followed(left, right, sign);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) implies answers(
                            w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                        lemma_unknown_box(q, *left, sign, *right);
                    }
                }
                r
            }
        };
        proof! { lemma_constant_compares(*old(self), r, *left, sign, *right); }
        r
    }

    /// The same where the literal is known that the constant comes to.
    #[verus_spec(r =>
        requires
            is_constant(literal, *right),
            !names_a_field(*right),
            !planned_null(*right),
            literal_in(*right) is None,
            !anywhere(*right, unsure_constant()),
            !unordered(*left, sign),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    literal_answer(q, old(self).asking, *left, sign, *right),
                ),
    )]
    fn beside_known(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        if self.is_unsaid_beside(left, right, sign, &literal) {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_unsaid_box(q, *left, sign, *right, literal);
                }
            }
            return r;
        }
        if let Some((field, turned)) = self.index_side(left) {
            return self.index_beside(left, right, sign, literal, field, turned);
        }
        self.script_beside(left, right, sign, literal)
    }

    /// A side that a script computes, or that the query writes, beside a constant.
    #[verus_spec(r =>
        requires
            is_constant(literal, *right),
            !names_a_field(*right),
            !planned_null(*right),
            literal_in(*right) is None,
            !anywhere(*right, unsure_constant()),
            !unordered(*left, sign),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> is_said_beside(q, *left, *right, literal.means())
                    && signed_field(bare(q, *left)) is None,
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    literal_answer(q, old(self).asking, *left, sign, *right),
                ),
    )]
    fn script_beside(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        // Texts that a script computes are ordered by UTF-16 units, which the module cannot
        // do, beside a text with a character of U+E000 or above. And beside a number of 2^53
        // or more Elasticsearch may compare as doubles.
        if !matches!(sign, Sign::Eq | Sign::Ne) && is_high_text(&literal) || is_large(&literal) {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_large_box(q, *left, sign, *right, literal);
                }
            }
            return r;
        }
        if let Some(own) = literal_of(left) {
            return self.two_known(left, right, sign, &own, &literal);
        }
        self.computed_beside(left, right, sign, literal)
    }

    /// A side that a script computes beside a constant that it orders as the module does.
    #[verus_spec(r =>
        requires
            is_constant(literal, *right),
            !planned_null(*right),
            literal_in(*right) is None,
            literal_in(*left) is None,
            !anywhere(*right, unsure_constant()),
            is_order(sign) ==> !(literal.means() matches Written::Text(t) && high_text(t)),
            !past_doubles(itself(literal.means())),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> is_said_beside(q, *left, *right, literal.means())
                    && signed_field(bare(q, *left)) is None,
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    literal_answer(q, old(self).asking, *left, sign, *right),
                ),
    )]
    fn computed_beside(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        proof_decl! { let ghost (written, constant) = (literal.means(), literal); }
        // Elasticsearch reads what it has computed as a literal of the other side's type,
        // which a script does not.
        if self.is_of_another_kind(left, &literal) {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_kinds_box(q, *left, sign, *right, constant);
                }
            }
            return r;
        }
        proof_decl! { let ghost mid = *self; }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger mid.fits(q, w, at)]
                mid.fits(q, w, at) implies is_computed(*left, written) && is_followed(
                    sign, itself(written)) by {
                assert(old(self).fits(q, w, at));
                lemma_known_script(q, old(self).asking, *left, sign, *right, constant);
            }
        }
        let r = self.beside_computed(left, right, sign, literal);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(
                    w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                assert(mid.fits(q, w, at));
                lemma_known_script(q, old(self).asking, *left, sign, *right, constant);
            }
        }
        r
    }

    /// Whether a side is of another kind than the constant beside it.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> final(self).fits(q, w, at) && r == other_kinds(
                    type_in(q, *left),
                    type_of_written(literal.means()),
                ),
    )]
    fn is_of_another_kind(&mut self, left: &Expr, literal: &Literal) -> bool {
        self.start(true);
        proof_decl! { let ghost start = *self; }
        let of = self.number(left).val.ty;
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies self.fits(q, w, at) && of == type_in(q, *left) by {
                assert(start.fits(q, w, at));
            }
        }
        of_other_kinds(of, literal.ty())
    }

    /// Whether only Elasticsearch says what a side beside a constant is, whatever the sign
    /// between them.
    #[verus_spec(r =>
        requires
            is_constant(*literal, *right),
            literal_in(*right) is None,
            !planned_null(*right),
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == !is_said_beside(q, *left, *right, literal.means()),
    )]
    fn is_unsaid_beside(&self, left: &Expr, right: &Expr, sign: Sign, literal: &Literal) -> bool {
        proof! {
            lemma_signed(*left);
            assert forall|q: Asked| #[trigger] planned(q, *right) == itself(literal.means()) by {}
        }
        let computed = literal_of(left).is_none();
        // A minus goes over to a text, which Elasticsearch fails the search at.
        if computed && is_negated(left) && matches!(literal, Literal::Text(_) | Literal::Bool(_)) {
            return true;
        }
        let reads = reads_a_field(left);
        // What is a constant where no index has the optional places that it reads, and a long
        // run that a script goes through by name.
        if reads_places_only(left) || !reads && computed && has_named_run(left) {
            return true;
        }
        // The side is itself a constant that is not known.
        if is_unknown_side(left) {
            return true;
        }
        let field = unsigned(left);
        if matches!(field.says, Says::Field { .. }) {
            // The index reads it as a `float`, which rounds what is computed from whole
            // numbers too (`f == 4096 * 4096 + 1` finds 16777216).
            if matches!(self.kind(left), Kind::Float) {
                return true;
            }
            // The mapping of a field whose type nobody gave decides which zero -0.0 is there,
            // also after a sign has gone over to the number.
            if matches!(self.kind(field), Kind::Unknown) {
                // Where it is a `float` the index rounds the number.
                if is_rounded(literal) {
                    return true;
                }
                let over = if turns(left) {
                    literal.negative()
                } else {
                    None
                };
                let zero = match &over {
                    Some(over) => is_minus_zero(over),
                    None => is_minus_zero(literal) || reads_minus_zero(literal),
                };
                if zero {
                    return true;
                }
            }
        }
        // A minus goes over to 0.0, which then is another zero.
        if reads
            && matches!(literal, Literal::Real(..))
            && literal.is_zero()
            && is_negated(left)
            && !matches!(field.says, Says::Field { .. })
            && matches!(self.kind(left), Kind::Whole | Kind::Unknown)
        {
            return true;
        }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies asks_under(q, *left, *right) == factor_taken_over(
                    q, *field, *right) by {
                lemma_asks_unsigned(q, *left, *right);
            }
        }
        // What is solved for beside a number that the query computes is not said.
        reads && self.taken_over(field, sign, right, None).is_some()
    }

    /// A side that is asked of the index, beside a constant.
    #[verus_spec(r =>
        requires
            is_constant(literal, *right),
            !names_a_field(*right),
            !planned_null(*right),
            literal_in(*right) is None,
            !anywhere(*right, unsure_constant()),
            field.says is Field,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> is_said_beside(q, *left, *right, literal.means())
                    && signed_field(bare(q, *left)) == Some((*field, turned)) && type_in(q, *left)
                    == type_in(q, *field),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    literal_answer(q, old(self).asking, *left, sign, *right),
                ),
    )]
    fn index_beside(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        literal: Literal,
        field: &Expr,
        turned: bool,
    ) -> Cond {
        proof_decl! { let ghost (written, constant) = (literal.means(), literal); }
        if self.is_of_another_kind(field, &literal) {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_kinds_box(q, *left, sign, *right, constant);
                }
            }
            return r;
        }
        proof_decl! { let ghost mid = *self; }
        let by = if turned { mirrored(sign) } else { sign };
        let to = match literal.negative() {
            Some(other) if turned => other,
            _ => literal,
        };
        proof_decl! { let ghost over = to.means(); }
        proof! {
            assert(over == gone_over(turned, written));
            assert forall|q: Asked, w: World, at: Scope| #![trigger mid.fits(q, w, at)]
                mid.fits(q, w, at) implies !(number_kind(q, *field) is Unknown
                    && is_minus_zero_written(over)) by {
                assert(old(self).fits(q, w, at));
                lemma_no_unknown_zero(q, *left, *field, turned, *right, constant);
            }
        }
        let r = self.beside_index(field, right, by, to);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(
                    w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                assert(mid.fits(q, w, at));
                lemma_known_index(q, old(self).asking, *left, sign, *right, constant, *field, turned);
                assert(answers(w, r, at, field_answer(q, *field, by, over)));
            }
        }
        r
    }

    /// A literal beside a constant: both are known when the query is planned.
    #[verus_spec(r =>
        requires
            literal_in(*left) == Some(own.means()),
            is_constant(*literal, *right),
            !names_a_field(*right),
            !planned_null(*right),
            literal_in(*right) is None,
            !anywhere(*right, unsure_constant()),
            !unordered(*left, sign),
            is_order(sign) ==> !(literal.means() matches Written::Text(t) && high_text(t)),
            !past_doubles(itself(literal.means())),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> is_said_beside(q, *left, *right, literal.means()),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    literal_answer(q, old(self).asking, *left, sign, *right),
                ),
    )]
    fn two_known(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        own: &Literal,
        literal: &Literal,
    ) -> Cond {
        let Some(known) = known_order(own, sign, literal) else {
            // One of them is a text or `null`, and the other is not.
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_unlike_literals(q, *left, own.means(), literal.means());
                    lemma_kinds_box(q, *left, sign, *right, *literal);
                }
            }
            return r;
        };
        let is = Predicate::literal(truth(known));
        proof_decl! { let ghost last = is; }
        let r = Cond::sure(is);
        proof! {
            assert(truth_of(false) == Truth::False && truth_of(true) == Truth::True);
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(
                    w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                lemma_is(w, last, at, known);
                lemma_two_known(q, old(self).asking, *left, own.means(), sign, *right, *literal, known);
            }
        }
        r
    }
}

/// Whether a `float` may be another number than this one: a whole number of 2^24 or more, and
/// any other that is no `float`.
#[verus_spec(r =>
    ensures
        r == match itself(literal.means()) {
            Value::Int(n) => !(-0x100_0000 < n < 0x100_0000),
            Value::Real(bits) => to_float(bits) != bits,
            _ => false,
        },
)]
fn is_rounded(literal: &Literal) -> bool {
    match literal {
        Literal::Int(n) => !matches!(n, -0xff_ffff..=0xff_ffff),
        Literal::Real(x, _) => nearest(*x).to_bits() != x.to_bits(),
        _ => false,
    }
}

verus! {

/// Whether nothing makes a box of a side beside a constant that is known, but that they are of
/// other kinds, or texts in an order, or that it is a large number beside a script.
spec fn is_said_beside(q: Asked, left: Expr, right: Expr, literal: Written) -> bool {
    &&& !(literal_in(left) is None && negated_side(left) && (literal is Text || literal is Bool))
    &&& !only_places(left)
    &&& !unknown_side(q, left)
    &&& !(literal_in(left) is None && !names_a_field(left) && names_on_the_way(left))
    &&& !(signed_field(left) is Some && number_kind(q, left) is Float)
    &&& !minus_zero_unknown(q, left, right)
    &&& !may_round(q, left, itself(literal))
    &&& !asked_beside(q, left, right)
}

/// The field under the signs of a side.
proof fn lemma_signed(of: Expr)
    ensures
        signed_field(of) == if unsigned_of(of).says is Field {
            Some((unsigned_of(of), turned_of(of)))
        } else {
            None
        },
        signed_field(of) is Some ==> literal_in(of) is None && names_a_field(of),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_signed(*x);
    }
}

/// What answers so is the comparison.
#[verifier::spinoff_prover]
proof fn lemma_constant_compares(old: Lower, r: Cond, left: Expr, sign: Sign, right: Expr)
    requires
        !names_a_field(right),
        !planned_null(right),
        followable(old, left, sign, right),
        !unordered(left, sign),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> !anywhere(left, scaled_field(q)) && !anywhere(
                right,
                scaled_field(q),
            ),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                literal_answer(q, old.asking, left, sign, right),
            ),
    ensures
        compares(old, r, left, sign, right),
{
    hide(of_values);
    hide(literal_answer);
    hide(boxed_run);
    hide(twice_box);
    hide(answers);
    hide(unordered);
    hide(anywhere);
    hide(names_a_field);
    hide(planned_null);
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        assert(old.fits(q, w, at) && old.merged.is_of(whole));
        lemma_value_beside(q, whole, old.asking, left, sign, right);
    }
}

/// What is not known is a box.
proof fn lemma_unknown_box(q: Asked, left: Expr, sign: Sign, right: Expr)
    requires
        literal_in(right) is None,
        !planned_null(right),
        anywhere(right, unsure_constant()) || !known_constant(q, right),
    ensures
        is_box(q, left, sign, right),
{
    hide(known_constant);
    hide(anywhere);
    hide(planned_null);
    hide(names_on_the_way);
    hide(only_places);
}

/// What is said and not of another kind, nor in an order of texts, nor a large number beside a
/// script, is none, and all else is one.
#[verifier::spinoff_prover]
proof fn lemma_known_box(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Literal)
    requires
        is_constant(literal, right),
        literal_in(right) is None,
        !planned_null(right),
        !anywhere(right, unsure_constant()),
    ensures
        is_box(q, left, sign, right) == (!is_said_beside(q, left, right, literal.means())
            || unsure_text_order(q, left, sign, right) || other_kinds(
            type_in(q, left),
            type_of_written(literal.means()),
        ) || signed_field(bare(q, left)) is None && past_doubles(itself(literal.means()))),
{
    hide(known_constant);
    hide(anywhere);
    hide(planned_null);
    hide(names_on_the_way);
    hide(only_places);
    hide(minus_zero_unknown);
    hide(may_round);
    hide(unknown_side);
    hide(asked_beside);
    hide(negated_side);
    hide(signed_field);
    hide(number_kind);
    hide(names_a_field);
    hide(past_doubles);
    hide(type_in);
    hide(planned);
    hide(literal_in);
    assert(planned(q, right) == itself(literal.means()) && known_constant(q, right) && type_in(
        q,
        right,
    ) == type_of_value(itself(literal.means())));
}

proof fn lemma_unsaid_box(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Literal)
    requires
        is_constant(literal, right),
        literal_in(right) is None,
        !planned_null(right),
        !anywhere(right, unsure_constant()),
        !is_said_beside(q, left, right, literal.means()),
    ensures
        is_box(q, left, sign, right),
{
    hide(is_box);
    lemma_known_box(q, left, sign, right, literal);
}

proof fn lemma_kinds_box(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Literal)
    requires
        is_constant(literal, right),
        literal_in(right) is None,
        !planned_null(right),
        !anywhere(right, unsure_constant()),
        other_kinds(type_in(q, left), type_of_written(literal.means())),
    ensures
        is_box(q, left, sign, right),
{
    hide(is_box);
    lemma_known_box(q, left, sign, right, literal);
}

/// A text in an order that only Java has, and a number that a script compares otherwise.
proof fn lemma_large_box(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Literal)
    requires
        is_constant(literal, right),
        literal_in(right) is None,
        !names_a_field(right),
        !planned_null(right),
        !anywhere(right, unsure_constant()),
        signed_field(bare(q, left)) is None,
        is_order(sign) && (literal.means() matches Written::Text(t) && high_text(t))
            || past_doubles(itself(literal.means())),
    ensures
        is_box(q, left, sign, right),
{
    hide(is_box);
    lemma_known_box(q, left, sign, right, literal);
    reveal(unsure_text_order);
    assert(planned(q, right) == itself(literal.means()));
}

/// Of no text with such a character it is none, nor where the index is asked.
proof fn lemma_plain_order(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Literal)
    requires
        is_constant(literal, right),
        !is_order(sign) || !(literal.means() matches Written::Text(t) && high_text(t))
            || signed_field(bare(q, left)) is Some,
    ensures
        !unsure_text_order(q, left, sign, right),
{
    reveal(unsure_text_order);
    assert(planned(q, right) == itself(literal.means()));
}

/// Minus zero is beside no field whose type nobody gave.
proof fn lemma_no_unknown_zero(
    q: Asked,
    left: Expr,
    field: Expr,
    turned: bool,
    right: Expr,
    literal: Literal,
)
    requires
        is_constant(literal, right),
        literal_in(right) is None,
        is_said_beside(q, left, right, literal.means()),
        signed_field(bare(q, left)) == Some((field, turned)),
        !other_kinds(type_in(q, field), type_of_written(literal.means())),
    ensures
        !(number_kind(q, field) is Unknown && is_minus_zero_written(
            gone_over(turned, literal.means()),
        )),
{
    hide(is_text_of_minus_zero);
    hide(only_places);
    hide(names_on_the_way);
    hide(asked_beside);
    hide(planned);
    hide(number_kind);
    hide(known_constant);
    lemma_index_side(q, left, field, turned);
    assert(planned(q, right) == itself(literal.means()));
    if signed_field(left) is None {
        lemma_index_text(q, left, field, turned);
        assert(literal.means() is Text);
    }
}

/// Of a side that is no field with signs, only `string()` of a text is one for the index.
proof fn lemma_index_text(q: Asked, of: Expr, field: Expr, turned: bool)
    requires
        signed_field(bare(q, of)) == Some((field, turned)),
    ensures
        signed_field(of) is None ==> type_in(q, field) is Text,
        type_in(q, field) == type_in(q, of),
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: x } => {
            if minus {
                lemma_signed_type(q, *x);
            } else {
                lemma_index_text(q, *x, field, turned);
            }
        },
        Says::Call { args, .. } => {
            lemma_text_names();
            lemma_index_text(q, args@[0], field, turned);
        },
        _ => {},
    }
}

/// Signs keep the type of a field.
proof fn lemma_signed_type(q: Asked, of: Expr)
    requires
        signed_field(of) is Some,
    ensures
        type_in(q, of) == type_in(q, (signed_field(of)->0).0),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_signed_type(q, *x);
    }
}

/// What the index is asked is what the comparison says.
#[verifier::spinoff_prover]
proof fn lemma_known_index(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    literal: Literal,
    field: Expr,
    turned: bool,
)
    requires
        is_constant(literal, right),
        literal_in(right) is None,
        !planned_null(right),
        !anywhere(right, unsure_constant()),
        is_said_beside(q, left, right, literal.means()),
        signed_field(bare(q, left)) == Some((field, turned)),
        type_in(q, left) == type_in(q, field),
        !other_kinds(type_in(q, field), type_of_written(literal.means())),
    ensures
        literal_answer(q, at, left, sign, right) == field_answer(
            q,
            field,
            if turned {
                meaning::conditions::mirrored(sign)
            } else {
                sign
            },
            gone_over(turned, literal.means()),
        ),
{
    hide(is_box);
    hide(only_places);
    hide(meaning::conditions::of_index);
    hide(mapped_in);
    hide(constant);
    hide(planned);
    hide(type_in);
    hide(gone_over);
    hide(signed_field);
    hide(meets);
    hide(known_constant);
    lemma_index_side(q, left, field, turned);
    lemma_plain_order(q, left, sign, right, literal);
    lemma_known_box(q, left, sign, right, literal);
    assert(planned(q, right) == itself(literal.means()));
    if !mapped_in(q, left) {
        lemma_missing_side(q, left, sign, literal.means());
    }
}

/// Where no index has a field of a side it has no value.
proof fn lemma_missing_side(q: Asked, left: Expr, sign: Sign, literal: Written)
    requires
        !(literal is Null),
        names_a_field(left),
        literal_in(left) is None,
        !only_places(left),
        !mapped_in(q, left),
    ensures
        constant(q, left) is Missing,
        meaning::conditions::computed_constant(q, constant(q, left), sign, itself(literal))
            == if is_order(sign) {
            None
        } else {
            Some(sign is Ne)
        },
{
    lemma_constant_meets(q, left, literal, Sign::Eq);
    lemma_missing_meets(q, Sign::Eq, itself(literal));
}

/// What a script answers is what the comparison says.
#[verifier::spinoff_prover]
proof fn lemma_known_script(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    literal: Literal,
)
    requires
        is_constant(literal, right),
        literal_in(right) is None,
        literal_in(left) is None,
        !planned_null(right),
        !anywhere(right, unsure_constant()),
        is_said_beside(q, left, right, literal.means()),
        signed_field(bare(q, left)) is None,
        !other_kinds(type_in(q, left), type_of_written(literal.means())),
        is_order(sign) ==> !(literal.means() matches Written::Text(t) && high_text(t)),
        !past_doubles(itself(literal.means())),
    ensures
        is_computed(left, literal.means()),
        is_followed(sign, itself(literal.means())),
        script_answer(q, at, left, sign, literal.means()) == literal_answer(
            q,
            at,
            left,
            sign,
            right,
        ),
{
    hide(only_places);
    hide(names_on_the_way);
    hide(is_box);
    hide(minus_zero_unknown);
    hide(may_round);
    hide(unknown_side);
    hide(asked_beside);
    hide(mapped_in);
    hide(type_in);
    hide(planned);
    hide(constant);
    hide(meets);
    hide(meaning::conditions::some_computed);
    hide(bare);
    hide(signed_field);
    hide(past_doubles);
    hide(known_constant);
    lemma_plain_order(q, left, sign, right, literal);
    lemma_known_box(q, left, sign, right, literal);
    let v = itself(literal.means());
    assert(planned(q, right) == v);
    if v is Str && is_order(sign) {
        assert forall|i: int| 0 <= i < v->Str_0.len() implies (#[trigger] v->Str_0[i]) as int
            <= 0xDFFF by {
            let c = v->Str_0[i];
            assert(!((c as int) >= 0xE000));
        }
    }
}

/// Literals that are in no order and not of one kind.
proof fn lemma_unlike_literals(q: Asked, left: Expr, own: Written, literal: Written)
    requires
        literal_in(left) == Some(own),
        !crate::eql::value::of_a_kind(own, literal),
        literal is Int || literal is Real || literal is Text,
    ensures
        other_kinds(type_in(q, left), type_of_written(literal)),
{
    meaning::values::lemma_literal_node(q, left);
}

/// Two that are known are as the planner has them.
proof fn lemma_two_known(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    own: Written,
    sign: Sign,
    right: Expr,
    literal: Literal,
    known: bool,
)
    requires
        literal_in(left) == Some(own),
        is_constant(literal, right),
        literal_in(right) is None,
        !planned_null(right),
        !anywhere(right, unsure_constant()),
        !unordered(left, sign),
        is_said_beside(q, left, right, literal.means()),
        is_order(sign) ==> !(literal.means() matches Written::Text(t) && high_text(t)),
        !past_doubles(itself(literal.means())),
        constants(q, itself(own), sign, itself(literal.means())) == Some(known),
        crate::eql::value::of_a_kind(own, literal.means()),
    ensures
        literal_answer(q, at, left, sign, right) == Some(known),
{
    hide(is_box);
    hide(known_constant);
    hide(only_places);
    hide(names_on_the_way);
    hide(minus_zero_unknown);
    hide(may_round);
    hide(unknown_side);
    hide(asked_beside);
    hide(constants);
    hide(bare);
    hide(signed_field);
    hide(past_doubles);
    hide(meaning::conditions::beside_constant);
    lemma_plain_order(q, left, sign, right, literal);
    lemma_known_box(q, left, sign, right, literal);
    lemma_null_written(left);
    lemma_literal_no_name(left);
    lemma_no_field(q, left);
    meaning::values::lemma_literal_node(q, left);
    assert(planned(q, right) == itself(literal.means()));
}

} // verus!
