//! Which kind of comparison a side beside a constant is: a box, one the index is asked, one
//! with a factor taken over, or what a script computes.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::compared::{
    askable, field_answer, found, is_minus_zero_text, is_minus_zero_written, lemma_field_bare,
    lemma_literal_no_name, lemma_nothing,
};
#[cfg(verus_keep_ghost)]
use super::computed::{is_computed, lemma_constant_meets, lemma_missing_meets, script_answer};
#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is};
#[cfg(verus_keep_ghost)]
use super::doubles::is_followed;
use super::kinds::{Kind, Over, factor, is_large, reads_minus_zero, unsigned};
#[cfg(verus_keep_ghost)]
use super::kinds::{is_sound, lemma_negated, unsigned_of};
use super::known::is_unknown_side;
#[cfg(verus_keep_ghost)]
use super::nulls::{field_name, lemma_needed_named};
use super::nulls::{has_named_run, is_copied, reads_places_only};
#[cfg(verus_keep_ghost)]
use super::planned::lemma_scaled_none;
use super::shape::is_negated;
#[cfg(verus_keep_ghost)]
use super::shape::{lemma_names, lemma_no_field, lemma_null_written, lemma_planned_null};
#[cfg(verus_keep_ghost)]
use super::truth_of;
use super::{Cond, Lower, is_minus_zero, literal_of, mirrored, reads_a_field, truth};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::is_condition as is_truth;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    Step, anywhere, asked_beside, asks_under, bare, beside_constant, bits_of, both_constant,
    boxed_run, computed_beside, constant, copied_beside, double_typed, factor_taken_over,
    gone_over, high_constant, high_text, is_order, is_product, mapped_in, meets,
    minus_zero_unknown, moved, named_beside_null, names_on_the_way, negated_side, number_kind,
    of_other_kinds, of_values, only_places, past_doubles, past_whole, plain, planned, planned_null,
    scaled_beside, scaled_field, signed_field, solved, step_of, sure_field, text_of_sign,
    twice_box, unknown_side, unordered, unsaid, unsaid_beside, unsure_order, unsure_text_order,
    whole_in, whole_of, written_of,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    flipped, literal_in, names_a_field, needed, negated, signed, type_in, type_of_written,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, asked, value_of};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, itself};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when};
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Calc, Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::nearest as nearest_double;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one, two_to};
use vstd::prelude::*;

/// Whether a literal is a text with a character of U+E000 or above, where Java's order of
/// texts and the order of code points may differ.
#[verus_spec(r => ensures r == (literal.means() matches Written::Text(t) && high_text(t)))]
pub(super) fn is_high_text(literal: &Literal) -> bool {
    let Literal::Text(text) = literal else {
        return false;
    };
    let all = characters(text);
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            all@ == text@,
            literal.means() == Written::Text(text@),
            forall|i: int| 0 <= i < n ==> ((#[trigger] text@[i]) as int) < 0xE000,
        decreases all@.len() - n,
    ))]
    while n < all.len() {
        if all[n] as u32 >= 0xE000 {
            proof! {
                assert(all@[n as int] == text@[n as int]);
                assert(text@[n as int] as int >= 0xE000);
                assert(high_text(text@));
            }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether the signs before a side turn it: an odd number of minuses.
#[verus_spec(r => ensures r == turned_of(*node), decreases node)]
pub(super) fn turns(node: &Expr) -> bool {
    match &node.says {
        Says::Signed { minus, of } => *minus != turns(of),
        _ => false,
    }
}

/// Whether it is, under its signs, a product or quotient, or a run that ends in one.
#[verus_spec(r => ensures r == is_product(*node), decreases node)]
fn is_multiplied(node: &Expr) -> bool {
    match &node.says {
        Says::Signed { of, .. } => is_multiplied(of),
        Says::Math(_, rest) => {
            !rest.is_empty() && matches!(rest[rest.len() - 1].0, Calc::Multiply | Calc::Divide)
        }
        Says::Call { name, args, .. } => args.len() == 2 && factor(name).is_some(),
        _ => false,
    }
}

#[verus_verify]
impl Lower<'_> {
    /// A side beside what reads no field: a literal, or a constant that the query computes.
    #[verus_spec(r =>
        requires
            !is_truth(*left),
            !planned_null(*right),
            !names_a_field(*right),
            literal is Some <==> literal_in(*right) is Some,
            literal matches Some(l) ==> is_literal_of(l, *right) && of_one_kind(*left, sign, l.means()),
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
    pub(super) fn beside_value(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        literal: Option<Literal>,
    ) -> Cond {
        match literal {
            Some(literal) => self.beside_literal(left, right, sign, literal),
            None => self.beside_constant(left, right, sign),
        }
    }

    /// A side beside a literal: a box where only Elasticsearch says what it does, else the
    /// index is asked of a field, a factor goes over to a whole number, or a script computes
    /// each value.
    #[verus_spec(r =>
        requires
            is_literal_of(literal, *right),
            of_one_kind(*left, sign, literal.means()),
            followable(*old(self), *left, sign, *right),
            !unordered(*left, sign),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> !anywhere(*left, scaled_field(q)),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *left, sign, *right),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(super) fn beside_literal(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        literal: Literal,
    ) -> Cond {
        proof_decl! { let ghost written = literal.means(); }
        proof! { lemma_literal_no_name(*right); }
        if self.is_not_said(left, right, sign, &literal) {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_not_said(q, *left, sign, *right, written);
                }
                lemma_literal_compares(*old(self), r, *left, sign, *right, written);
            }
            return r;
        }
        if matches!(left.says, Says::Null) {
            let is = Predicate::literal(truth(matches!(sign, Sign::Ne)));
            proof_decl! { let ghost last = is; }
            let r = Cond::sure(is);
            proof! {
                assert(truth_of(false) == Truth::False && truth_of(true) == Truth::True);
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_is(w, last, at, sign is Ne);
                    lemma_null_beside(q, old(self).asking, *left, sign, *right, written);
                }
                lemma_literal_compares(*old(self), r, *left, sign, *right, written);
            }
            return r;
        }
        if let Some((field, turned)) = self.index_side(left) {
            let by = if turned { mirrored(sign) } else { sign };
            let to = match literal.negative() {
                Some(other) if turned => other,
                _ => literal,
            };
            proof_decl! { let ghost over = to.means(); }
            proof! {
                assert(over == gone_over(turned, written));
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies !(number_kind(q, *field) is Unknown
                        && is_minus_zero_written(over)) by {
                    lemma_kind_beside(q, *left, *field, turned, sign, *right, written);
                }
            }
            let r = self.beside_index(field, right, by, to);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_index_answer(q, old(self).asking, *left, sign, *right, written, *field, turned);
                    assert(answers(w, r, at, field_answer(q, *field, by, over)));
                }
                lemma_literal_compares(*old(self), r, *left, sign, *right, written);
            }
            return r;
        }
        // A script and the planner order texts by UTF-16 units, and the index by code
        // points: they differ where a character past U+FFFF stands against one of U+E000 and
        // above, which the module cannot order, so it is a box.
        if !matches!(sign, Sign::Eq | Sign::Ne) && is_high_text(&literal) {
            let r = self.not_followed(left, right, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_high_box(q, *left, sign, *right, written);
                }
                lemma_literal_compares(*old(self), r, *left, sign, *right, written);
            }
            return r;
        }
        if matches!(literal, Literal::Int(_)) && reads_a_field(left) && is_multiplied(left) {
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies is_solvable(q, *left, itself(written)) by {
                    lemma_whole_no_double(q, *right);
                    lemma_product_no_literal(*left);
                }
            }
            let r = self.solved_for(left, right, sign, literal);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(
                        w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                    lemma_solved_beside(q, old(self).asking, *left, sign, *right, written);
                }
                lemma_literal_compares(*old(self), r, *left, sign, *right, written);
            }
            return r;
        }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies is_computed(*left, written) && is_followed(
                    sign, itself(written)) by {
                lemma_script_ready(q, *left, sign, *right, written);
            }
        }
        let r = self.beside_computed(left, right, sign, literal);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(
                    w, r, at, literal_answer(q, old(self).asking, *left, sign, *right)) by {
                lemma_script_ready(q, *left, sign, *right, written);
                lemma_script_beside(q, old(self).asking, *left, sign, *right, written);
            }
            lemma_literal_compares(*old(self), r, *left, sign, *right, written);
        }
        r
    }

    /// Whether only Elasticsearch says what a side beside a literal is, whatever the sign
    /// between them.
    #[verus_spec(r =>
        requires
            is_literal_of(*literal, *right),
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == !is_said(q, *left, *right, literal.means()),
    )]
    fn is_not_said(&self, left: &Expr, right: &Expr, sign: Sign, literal: &Literal) -> bool {
        proof! {
            lemma_literal_no_name(*right);
            lemma_null_written(*right);
            lemma_signed_side(*left);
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
        // A constant that is not known here.
        if is_unknown_side(left) {
            return true;
        }
        let field = unsigned(left);
        if matches!(field.says, Says::Field { .. }) {
            // A field whose type nobody gave beside minus zero, which its mapping decides, also
            // after a sign has gone over to the number.
            if matches!(self.kind(field), Kind::Unknown) {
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
        } else if is_copied(left)
            && matches!(
                literal,
                Literal::Int(_) | Literal::Real(..) | Literal::Bool(_)
            )
        {
            // `string()` of a field that holds texts is the field, for Elasticsearch.
            return true;
        }
        // What a factor that goes over leaves unsaid, and a number of 2^53 or more beside what
        // a script computes, which Elasticsearch may compare as doubles. Nothing goes over
        // from a side that reads no field: Elasticsearch works it out before.
        if computed && matches!(literal, Literal::Int(_) | Literal::Real(..)) {
            let unsaid = if reads {
                self.is_unsaid(left, right, literal)
            } else {
                is_large(literal)
            };
            if unsaid {
                return true;
            }
        }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies asks_under(q, *left, *right) == factor_taken_over(
                    q, *field, *right) by {
                lemma_asks_unsigned(q, *left, *right);
            }
        }
        proof! {
            lemma_literal_planned_all(*right, literal.means());
        }
        // A minus goes over to 0.0, which then is another zero: `-length(s) == 0.0` finds no
        // empty text.
        if reads
            && matches!(literal, Literal::Real(..))
            && literal.is_zero()
            && is_negated(left)
            && !matches!(field.says, Says::Field { .. })
            && matches!(self.kind(left), Kind::Whole | Kind::Unknown)
        {
            return true;
        }
        // Nor is it said which side is solved for beside what is no whole number.
        reads
            && !matches!(literal, Literal::Int(_))
            && self.taken_over(field, sign, right, Some(literal)).is_some()
    }

    /// The field that the index is asked of for a side, and whether the signs before it turn
    /// it. `string()` of a field that holds texts is the field, for Elasticsearch.
    #[verus_spec(r =>
        ensures
            r matches Some((field, _)) ==> field.says is Field,
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> match r {
                    Some((field, turned)) => signed_field(bare(q, *left)) == Some((*field, turned))
                        && type_in(q, *left) == type_in(q, *field),
                    None => signed_field(bare(q, *left)) is None,
                },
        decreases left,
    )]
    pub(super) fn index_side<'e>(&self, left: &'e Expr) -> Option<(&'e Expr, bool)> {
        let field = unsigned(left);
        proof! {
            lemma_signed_side(*left);
            assert forall|q: Asked, w: World, at: Scope| #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies (signed_field(*left) is Some ==> signed_field(bare(q, *left))
                    == signed_field(*left) && type_in(q, *left) == type_in(q, *field)) by {
                if signed_field(*left) is Some {
                    lemma_signed_bare(q, *left);
                }
            }
        }
        if matches!(field.says, Says::Field { .. }) {
            return Some((field, turns(left)));
        }
        match &left.says {
            Says::Signed { minus: false, of } => self.index_side(of),
            Says::Call { name, args, .. } if name.as_str() == "string" && args.len() == 1 => {
                let (field, turned) = self.index_side(&args[0])?;
                let Says::Field { name, .. } = &field.says else {
                    return None;
                };
                if matches!(self.ty(self.stands_for(name)), Ty::Text) {
                    Some((field, turned))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// A field beside a literal that is not `null`, as the index has it.
    #[verus_spec(r =>
        requires
            left.says is Field,
            !names_a_field(*right),
            !(literal.means() is Null),
            is_sound(literal),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> !(number_kind(q, *left) is Unknown
                    && is_minus_zero_written(literal.means())),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    field_answer(q, *left, sign, literal.means()),
                ),
    )]
    pub(super) fn beside_index(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        literal: Literal,
    ) -> Cond {
        if !self.asks_index(left, sign, &literal) {
            return self.beside_field(left, right, sign, literal);
        }
        proof_decl! { let ghost written = literal.means(); }
        let r = self.of_field(left, right, sign, literal);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(w, r, at, field_answer(q, *left, sign, written)) by {
                lemma_askable_answer(q, *left, sign, written);
            }
        }
        r
    }

    /// A product beside a whole number: its signs and its factors go over to the number, from
    /// the outermost in, as Elasticsearch solves it, and what is left is asked of the index or
    /// computed.
    #[verus_spec(r =>
        requires
            !names_a_field(*right),
            literal_in(*right) matches Some(n) && n is Int,
            names_a_field(*left),
            literal is Int || literal is Real,
            is_sound(literal),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> is_carried(literal) && is_solvable(
                    q,
                    *left,
                    itself(literal.means()),
                ),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    solved_answer(q, old(self).asking, *left, sign, itself(literal.means())),
                ),
        decreases left,
    )]
    fn solved_for(&mut self, left: &Expr, right: &Expr, sign: Sign, literal: Literal) -> Cond {
        proof_decl! { let ghost (written, v) = (literal.means(), itself(literal.means())); }
        if let Says::Signed { minus, of } = &left.says {
            let (by, to) = if *minus {
                let Some(other) = literal.negative() else {
                    return self.not_followed(left, right, sign);
                };
                (mirrored(sign), other)
            } else {
                (sign, literal)
            };
            proof_decl! { let ghost over = to; }
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies is_carried(over) && is_solvable(
                        q, **of, itself(over.means())) && solved_answer(
                        q, old(self).asking, *left, sign, v) == solved_answer(
                        q, old(self).asking, **of, by, itself(over.means())) by {
                    if *minus {
                        lemma_negated(written, over.means());
                    }
                    lemma_solved_sign(q, old(self).asking, *left, sign, v);
                }
            }
            return self.solved_for(of, right, by, to);
        }
        let over = self.taken_over(left, sign, right, Some(&literal));
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies !double_typed(q, *right) by {
                lemma_whole_no_double(q, *right);
            }
        }
        match over {
            None => {}
            Some(Over::Compared(of, by, to))
                if matches!(to, Literal::Real(..)) && reads_a_field(of) =>
            {
                proof_decl! { let ghost over = to; }
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) implies is_carried(over) && is_solvable(
                            q, *of, itself(over.means())) && solved_answer(
                            q, old(self).asking, *left, sign, v) == solved_answer(
                            q, old(self).asking, *of, by, itself(over.means())) by {
                        lemma_solved_step(q, old(self).asking, *left, sign, v);
                    }
                }
                return self.solved_for(of, right, by, to);
            }
            Some(_) => {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) implies false by {
                        lemma_solved_step(q, old(self).asking, *left, sign, v);
                    }
                }
                return self.not_followed(left, right, sign);
            }
        }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies {
                    &&& left.says is Field ==> !(number_kind(q, *left) is Unknown)
                        && solved_answer(q, old(self).asking, *left, sign, v) == field_answer(
                        q, *left, sign, written)
                    &&& !(left.says is Field) ==> is_computed(*left, written) && is_followed(sign, v)
                        && solved_answer(q, old(self).asking, *left, sign, v) == script_answer(
                        q, old(self).asking, *left, sign, written)
                } by {
                lemma_solved_leaf(q, old(self).asking, *left, sign, written);
            }
        }
        if matches!(left.says, Says::Field { .. }) {
            self.beside_index(left, right, sign, literal)
        } else {
            self.beside_computed(left, right, sign, literal)
        }
    }
}

verus! {

/// Whether the signs before a side turn it.
pub(super) open(super) spec fn turned_of(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: x } => minus != turned_of(*x),
        _ => false,
    }
}

/// Whether a literal is what an expression writes, and is not `null`.
pub(super) open(super) spec fn is_literal_of(of: Literal, node: Expr) -> bool {
    &&& literal_in(node) == Some(of.means())
    &&& is_sound(of) && of != Literal::Int(i64::MIN)
    &&& !(of.means() is Null)
}

/// Two literals that are left here are of one kind, no numbers, and two texts are in no
/// order; or the left one is `null`.
pub(super) open(super) spec fn of_one_kind(left: Expr, sign: Sign, literal: Written) -> bool {
    literal_in(left) matches Some(own) ==> own is Null || own is Text && literal is Text
        && !is_order(sign) || own is Bool && literal is Bool
}

/// Whether a literal is the number it stands for, as it is written after a factor has gone
/// over to it.
spec fn is_carried(of: Literal) -> bool {
    &&& of is Int || of is Real
    &&& of != Literal::Int(i64::MIN)
    &&& of.means() == written_of(itself(of.means()))
}

/// Whether a product may be solved for what it reads.
spec fn is_solvable(q: Asked, of: Expr, v: Value) -> bool {
    &&& names_a_field(of) && !only_places(of)
    &&& is_product(of) || double_typed(q, of)
    &&& !unsaid(q, of, false, v)
}

/// What a comparison answers where no index has the field.
spec fn nothing_answer(sign: Sign) -> Option<bool> {
    if is_order(sign) {
        None
    } else {
        Some(sign is Ne)
    }
}

/// What a product beside a whole number answers.
spec fn solved_answer(q: Asked, at: ByteSpan, of: Expr, sign: Sign, v: Value) -> Option<bool> {
    if mapped_in(q, of) {
        Some(moved(q, at, of, sign, v))
    } else {
        nothing_answer(sign)
    }
}

/// Whether nothing makes a box of a side beside a literal, but that they are of other kinds,
/// or texts in an order.
spec fn is_said(q: Asked, left: Expr, right: Expr, literal: Written) -> bool {
    &&& !(literal_in(left) is None && negated_side(left) && (literal is Text || literal is Bool))
    &&& !unsaid_beside(q, left, right)
    &&& !copied_beside(left, right)
    &&& !only_places(left)
    &&& !unknown_side(q, left)
    &&& !(literal_in(left) is None && !names_a_field(left) && names_on_the_way(left))
    &&& !minus_zero_unknown(q, left, right)
    &&& !asked_beside(q, left, right)
}

/// Whether a constant is of another kind than the literal.
spec fn is_unlike(q: Asked, left: Expr, literal: Written) -> bool {
    literal_in(left) is None && !names_a_field(left) && of_other_kinds(
        type_in(q, left),
        type_of_written(literal),
    )
}

/// Whether it is a box.
pub(super) open(super) spec fn is_box(q: Asked, left: Expr, sign: Sign, right: Expr) -> bool {
    computed_beside(q, left, right) || minus_zero_unknown(q, left, right) || unsure_text_order(
        q,
        left,
        sign,
        right,
    ) || asked_beside(q, left, right)
}

/// What a side beside a literal answers.
pub(super) open(super) spec fn literal_answer(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
) -> Option<bool> {
    if is_box(q, left, sign, right) {
        Some(asked(q, text_of_sign(sign), at))
    } else if mapped_in(q, left) {
        Some(beside_constant(q, at, left, sign, right))
    } else {
        both_constant(q, left, sign, right)
    }
}

/// That is what the meaning says of the two values.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_value_beside(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
)
    requires
        !names_a_field(right),
        !planned_null(right),
        !anywhere(right, scaled_field(q)),
        !unordered(left, sign),
        !boxed_run(q, left, sign, right),
        !twice_box(q, whole, left, sign, right),
        !anywhere(left, scaled_field(q)),
    ensures
        of_values(q, whole, at, left, sign, right) == literal_answer(q, at, left, sign, right),
{
    hide(boxed_run);
    hide(computed_beside);
    hide(minus_zero_unknown);
    hide(asked_beside);
    hide(beside_constant);
    hide(both_constant);
    hide(unordered);
    hide(mapped_in);
    hide(anywhere);
    hide(literal_in);
    hide(names_a_field);
    hide(planned_null);
    hide(meaning::conditions::is_twice);
    hide(meaning::conditions::another_in_a_list);
    hide(names_on_the_way);
    reveal(scaled_beside);
    lemma_no_field(q, right);
}

/// What answers so is the comparison.
#[verifier::spinoff_prover]
proof fn lemma_literal_compares(
    old: Lower,
    r: Cond,
    left: Expr,
    sign: Sign,
    right: Expr,
    literal: Written,
)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        followable(old, left, sign, right),
        !unordered(left, sign),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> !anywhere(left, scaled_field(q)),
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
    hide(literal_in);
    hide(anywhere);
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, left, sign, right))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, left, sign, right),
    ) by {
        assert(old.fits(q, w, at) && old.merged.is_of(whole));
        lemma_literal_no_name(right);
        lemma_null_written(right);
        lemma_scaled_none(q, right);
        lemma_value_beside(q, whole, old.asking, left, sign, right);
    }
}

/// What the other side is worth.
proof fn lemma_literal_planned(q: Asked, right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
    ensures
        planned(q, right) == itself(literal),
        !planned_null(right),
        !names_a_field(right),
        !(itself(literal) is Missing),
{
    lemma_literal_no_name(right);
    lemma_null_written(right);
}

/// The same whatever is asked.
proof fn lemma_literal_planned_all(right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
    ensures
        forall|q: Asked| #[trigger] planned(q, right) == itself(literal),
{
    assert forall|q: Asked| #[trigger] planned(q, right) == itself(literal) by {
        lemma_literal_planned(q, right, literal);
    }
}

/// What is not said is a box.
#[verifier::spinoff_prover]
proof fn lemma_not_said(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        !is_said(q, left, right, literal),
    ensures
        is_box(q, left, sign, right),
{
    hide(only_places);
    hide(unknown_side);
    hide(unsaid_beside);
    hide(minus_zero_unknown);
    hide(asked_beside);
    hide(names_on_the_way);
    hide(negated_side);
    hide(anywhere);
    hide(literal_in);
    hide(names_a_field);
    hide(copied_beside);
    hide(planned_null);
    hide(signed_field);
    hide(number_kind);
    hide(planned);
    lemma_literal_planned(q, right, literal);
}

/// What is said is none, but of another kind or in an order.
#[verifier::spinoff_prover]
proof fn lemma_said(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        is_said(q, left, right, literal),
        !unsure_text_order(q, left, sign, right),
    ensures
        is_box(q, left, sign, right) == is_unlike(q, left, literal),
{
    hide(only_places);
    hide(unknown_side);
    hide(unsaid_beside);
    hide(minus_zero_unknown);
    hide(asked_beside);
    hide(names_on_the_way);
    hide(negated_side);
    hide(anywhere);
    hide(literal_in);
    hide(names_a_field);
    hide(copied_beside);
    hide(planned_null);
    hide(signed_field);
    hide(number_kind);
    hide(planned);
    hide(type_in);
    lemma_literal_planned(q, right, literal);
}

/// A text in an order that only Java has.
proof fn lemma_high_box(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        literal matches Written::Text(t) && high_text(t),
        is_order(sign),
        of_one_kind(left, sign, literal),
        !unordered(left, sign),
        signed_field(bare(q, left)) is None,
    ensures
        is_box(q, left, sign, right),
{
    reveal(unsure_text_order);
    lemma_literal_planned(q, right, literal);
    lemma_null_written(left);
    if literal_in(left) is Some {
        lemma_literal_no_name(left);
    }
}

/// Of no text with such a character it is none.
proof fn lemma_no_high(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        !is_order(sign) || !(literal matches Written::Text(t) && high_text(t)) || signed_field(
            bare(q, left),
        ) is Some,
    ensures
        !unsure_text_order(q, left, sign, right),
{
    reveal(unsure_text_order);
    lemma_literal_planned(q, right, literal);
}

/// `null` is not equal to a literal.
proof fn lemma_null_beside(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    literal: Written,
)
    requires
        left.says is Null,
        !unordered(left, sign),
        literal_in(right) == Some(literal),
        !(literal is Null),
        is_said(q, left, right, literal),
    ensures
        literal_answer(q, at, left, sign, right) == Some(sign is Ne),
{
    lemma_null_written(left);
    lemma_literal_no_name(left);
    assert(!is_order(sign));
    lemma_no_high(q, left, sign, right, literal);
    lemma_said(q, left, sign, right, literal);
    lemma_literal_planned(q, right, literal);
    lemma_no_field(q, left);
}

// Fields ---------------------------------------------------------------------
/// The field under the signs of a side.
proof fn lemma_signed_side(of: Expr)
    ensures
        signed_field(of) == if unsigned_of(of).says is Field {
            Some((unsigned_of(of), turned_of(of)))
        } else {
            None
        },
        signed_field(of) is Some ==> meaning::conditions::copies_a_field(of) && literal_in(
            of,
        ) is None,
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_signed_side(*x);
    }
}

/// Without its pluses it is under the same signs.
proof fn lemma_signed_bare(q: Asked, of: Expr)
    requires
        signed_field(of) is Some,
    ensures
        signed_field(bare(q, of)) == signed_field(of),
        type_in(q, of) == type_in(q, unsigned_of(of)),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_signed_bare(q, *x);
    }
}

/// A side that the index is asked of is no more than its field.
pub(super) proof fn lemma_index_side(q: Asked, of: Expr, field: Expr, turned: bool)
    requires
        signed_field(bare(q, of)) == Some((field, turned)),
    ensures
        field.says is Field,
        names_a_field(of),
        literal_in(of) is None,
        mapped_in(q, of) == mapped_in(q, field),
        !is_product(of),
        meaning::conditions::copies_a_field(of),
        signed_field(of) is Some ==> signed_field(of) == Some((field, turned)),
    decreases of,
{
    lemma_parts_smaller(of);
    lemma_names(of);
    match of.says {
        Says::Field { .. } => {},
        Says::Signed { minus, of: x } => {
            assert(parts_of(of) =~= seq![*x]);
            if minus {
                lemma_signed_side(of);
                lemma_signed_side(*x);
                let under = signed_field(*x)->0;
                lemma_signed_bare(q, *x);
                lemma_index_side(q, *x, under.0, under.1);
            } else {
                lemma_index_side(q, *x, field, turned);
            }
            assert(names_a_field(parts_of(of)[0]));
            lemma_one_part(q, of);
        },
        Says::Call { name, args, .. } => {
            assert(parts_of(of) =~= args@);
            lemma_index_side(q, args@[0], field, turned);
            assert(names_a_field(parts_of(of)[0]));
            lemma_one_part(q, of);
        },
        _ => {},
    }
}

/// What has one part reads a mapped field where that does.
proof fn lemma_one_part(q: Asked, of: Expr)
    requires
        of.says is Signed || of.says is Call,
        parts_of(of).len() == 1,
    ensures
        mapped_in(q, of) == mapped_in(q, parts_of(of)[0]),
{
    if mapped_in(q, parts_of(of)[0]) {
        assert(mapped_in(q, of));
    }
}

/// Minus zero is beside no field whose type nobody gave.
proof fn lemma_kind_beside(
    q: Asked,
    left: Expr,
    field: Expr,
    turned: bool,
    sign: Sign,
    right: Expr,
    literal: Written,
)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        is_said(q, left, right, literal),
        signed_field(bare(q, left)) == Some((field, turned)),
    ensures
        !(number_kind(q, field) is Unknown && is_minus_zero_written(gone_over(turned, literal))),
{
    lemma_index_side(q, left, field, turned);
}

/// What the index is asked is what the comparison says.
#[verifier::spinoff_prover]
proof fn lemma_index_answer(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    literal: Written,
    field: Expr,
    turned: bool,
)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        is_said(q, left, right, literal),
        signed_field(bare(q, left)) == Some((field, turned)),
    ensures
        literal_answer(q, at, left, sign, right) == field_answer(
            q,
            field,
            if turned {
                meaning::conditions::mirrored(sign)
            } else {
                sign
            },
            gone_over(turned, literal),
        ),
{
    hide(is_box);
    hide(unsaid_beside);
    hide(copied_beside);
    hide(minus_zero_unknown);
    hide(asked_beside);
    hide(only_places);
    hide(meaning::conditions::of_index);
    hide(moved);
    hide(mapped_in);
    hide(constant);
    hide(planned);
    hide(type_in);
    hide(gone_over);
    hide(signed_field);
    hide(meets);
    lemma_index_side(q, left, field, turned);
    lemma_no_high(q, left, sign, right, literal);
    lemma_said(q, left, sign, right, literal);
    lemma_literal_planned(q, right, literal);
    if !mapped_in(q, left) {
        lemma_unmapped_beside(q, left, sign, right, literal);
    }
}

/// Where no index has a field of a side it has no value.
proof fn lemma_unmapped_beside(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        names_a_field(left),
        literal_in(left) is None,
        !only_places(left),
        !mapped_in(q, left),
    ensures
        both_constant(q, left, sign, right) == nothing_answer(sign),
        constant(q, left) is Missing,
{
    lemma_literal_planned(q, right, literal);
    lemma_constant_meets(q, left, literal, Sign::Eq);
    lemma_missing_meets(q, Sign::Eq, itself(literal));
}

/// What the index finds of a field, where it is asked nothing that only it says.
proof fn lemma_askable_answer(q: Asked, of: Expr, sign: Sign, literal: Written)
    requires
        of.says is Field,
        askable(q, of, sign, literal),
        !(literal is Null),
        !is_minus_zero_written(literal),
    ensures
        field_answer(q, of, sign, literal) == Some(found(q, of, sign, literal)),
{
    if !mapped_in(q, of) {
        lemma_field_bare(q, of);
        reveal_with_fuel(type_in, 2);
        lemma_nothing(q, field_name(of), type_in(q, of), literal);
    }
}

// Factors --------------------------------------------------------------------
/// A factor goes over from under the signs.
pub(super) proof fn lemma_asks_unsigned(q: Asked, side: Expr, other: Expr)
    ensures
        asks_under(q, side, other) == factor_taken_over(q, unsigned_of(side), other),
    decreases side,
{
    if let Says::Signed { of, .. } = side.says {
        lemma_asks_unsigned(q, *of, other);
    }
}

/// A whole number is not written as a double.
proof fn lemma_whole_no_double(q: Asked, of: Expr)
    ensures
        literal_in(of) matches Some(w) && w is Int ==> !double_typed(q, of),
        literal_in(of) matches Some(w) && w is Real ==> double_typed(q, of),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_whole_no_double(q, *x);
    }
}

/// A product is no literal.
proof fn lemma_product_no_literal(of: Expr)
    ensures
        is_product(of) ==> literal_in(of) is None,
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_product_no_literal(*x);
    }
}

/// A product beside a whole number is solved.
#[verifier::spinoff_prover]
proof fn lemma_solved_beside(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    literal: Written,
)
    requires
        literal_in(right) == Some(literal),
        literal is Int,
        names_a_field(left),
        is_product(left),
        is_said(q, left, right, literal),
    ensures
        literal_answer(q, at, left, sign, right) == solved_answer(
            q,
            at,
            left,
            sign,
            itself(literal),
        ),
{
    hide(is_box);
    hide(unsaid_beside);
    hide(copied_beside);
    hide(minus_zero_unknown);
    hide(asked_beside);
    hide(only_places);
    hide(moved);
    hide(mapped_in);
    hide(constant);
    hide(planned);
    hide(type_in);
    lemma_product_no_literal(left);
    lemma_no_high(q, left, sign, right, literal);
    lemma_said(q, left, sign, right, literal);
    lemma_literal_planned(q, right, literal);
    if !mapped_in(q, left) {
        lemma_unmapped_beside(q, left, sign, right, literal);
    }
}

/// A part of a side that alone reads its fields: as much of it is mapped, and needed.
proof fn lemma_reading_part(q: Asked, of: Expr, i: int)
    requires
        0 <= i < parts_of(of).len(),
        of.says is Signed || of.says is Math || of.says is Call,
        forall|j: int|
            0 <= j < parts_of(of).len() && j != i ==> !names_a_field(#[trigger] parts_of(of)[j]),
    ensures
        mapped_in(q, of) == mapped_in(q, parts_of(of)[i]),
        names_a_field(of) == names_a_field(parts_of(of)[i]),
        !only_places(of) && names_a_field(of) ==> !only_places(parts_of(of)[i]),
{
    let part = parts_of(of)[i];
    lemma_names(of);
    assert forall|j: int| 0 <= j < parts_of(of).len() && j != i implies !mapped_in(
        q,
        #[trigger] parts_of(of)[j],
    ) && !anywhere(parts_of(of)[j], sure_field()) by {
        lemma_no_field(q, parts_of(of)[j]);
        if anywhere(parts_of(of)[j], sure_field()) {
            super::shape::lemma_anywhere_names(parts_of(of)[j], sure_field());
        }
    }
    if mapped_in(q, part) {
        assert(mapped_in(q, of));
    }
    if names_a_field(of) && !only_places(of) && only_places(part) {
        if anywhere(of, sure_field()) {
            assert(anywhere(part, sure_field()));
        } else {
            let name = choose|name: Seq<char>| #[trigger] needed(of).contains(name);
            super::nulls::lemma_needed_part(of, name);
            let j = choose|j: int|
                0 <= j < parts_of(of).len() && #[trigger] needed(parts_of(of)[j]).contains(name);
            if j != i {
                lemma_needed_named(parts_of(of)[j], name);
                super::nulls::lemma_named_names(parts_of(of)[j], name);
            }
        }
    }
}

/// A sign goes over to the number.
proof fn lemma_solved_sign(q: Asked, at: ByteSpan, of: Expr, sign: Sign, v: Value)
    requires
        of.says is Signed,
        is_solvable(q, of, v),
    ensures
        of.says matches Says::Signed { minus, of: x } && {
            let to = if minus {
                negated(v)
            } else {
                v
            };
            let by = if minus {
                meaning::conditions::mirrored(sign)
            } else {
                sign
            };
            is_solvable(q, *x, to) && solved_answer(q, at, of, sign, v) == solved_answer(
                q,
                at,
                *x,
                by,
                to,
            )
        },
{
    hide(only_places);
    hide(mapped_in);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_reading_part(q, of, 0);
        assert(parts_of(of)[0] == *x);
    }
}

/// A factor goes over to the number, and what is left is a `double`.
#[verifier::spinoff_prover]
proof fn lemma_solved_step(q: Asked, at: ByteSpan, of: Expr, sign: Sign, v: Value)
    requires
        !(of.says is Signed),
        is_solvable(q, of, v),
    ensures
        !(step_of(q, of, false, whole_of(v)) is Asked),
        step_of(q, of, false, whole_of(v)) matches Step::Moves(x, k, divides) ==> {
            let to = solved(divides, v, k);
            &&& to is Real
            &&& is_solvable(q, x, to)
            &&& solved_answer(q, at, of, sign, v) == solved_answer(
                q,
                at,
                x,
                meaning::conditions::turned_by(sign, k),
                to,
            )
        },
{
    hide(only_places);
    hide(mapped_in);
    hide(solved);
    hide(number_kind);
    if step_of(q, of, false, whole_of(v)) matches Step::Moves(x, k, divides) {
        let (first, next) = match of.says {
            Says::Math(first, rest) => (*first, rest@[0].1),
            Says::Call { args, .. } => (args@[0], args@[1]),
            _ => (of, of),
        };
        assert(parts_of(of) =~= seq![first, next]);
        assert(parts_of(of)[0] == first && parts_of(of)[1] == next);
        lemma_names(of);
        if !names_a_field(next) {
            lemma_reading_part(q, of, 0);
        } else {
            lemma_reading_part(q, of, 1);
        }
    }
}

/// What is left of a product where nothing goes over is asked as it is.
#[verifier::spinoff_prover]
proof fn lemma_solved_leaf(q: Asked, at: ByteSpan, of: Expr, sign: Sign, literal: Written)
    requires
        !(of.says is Signed),
        is_solvable(q, of, itself(literal)),
        step_of(q, of, false, whole_of(itself(literal))) is Stays,
        literal == written_of(itself(literal)),
        literal is Int || literal is Real,
        literal matches Written::Int(n) ==> -0x8000_0000_0000_0000 <= n < 0x8000_0000_0000_0000,
    ensures
        of.says is Field ==> !(number_kind(q, of) is Unknown) && solved_answer(
            q,
            at,
            of,
            sign,
            itself(literal),
        ) == field_answer(q, of, sign, literal),
        !(of.says is Field) ==> is_computed(of, literal) && is_followed(sign, itself(literal))
            && solved_answer(q, at, of, sign, itself(literal)) == script_answer(
            q,
            at,
            of,
            sign,
            literal,
        ),
{
    hide(only_places);
    hide(mapped_in);
    hide(meaning::conditions::some_computed);
    hide(meaning::conditions::of_index);
    hide(meets);
    hide(constant);
    lemma_product_no_literal(of);
    lemma_whole_no_double(q, of);
    if of.says is Field {
        lemma_field_bare(q, of);
        reveal_with_fuel(number_kind, 2);
    } else {
        if let Says::Call { name, .. } = of.says {
            if name@ == "string"@ {
                lemma_no_string(of);
            }
        }
        assert(literal_in(of) is None) by {
            if literal_in(of) is Some {
                lemma_literal_no_name(of);
            }
        }
        assert(bare(q, of) == of);
        assert(signed_field(of) is None);
        if !mapped_in(q, of) {
            lemma_constant_meets(q, of, literal, Sign::Eq);
            lemma_missing_meets(q, Sign::Eq, itself(literal));
            lemma_missing_meets(q, sign, itself(literal));
        }
    }
}

/// `string()` is no arithmetic.
proof fn lemma_no_string(of: Expr)
    requires
        match of.says {
            Says::Call { name, .. } => name@ == "string"@,
            _ => false,
        },
    ensures
        !is_product(of),
        match of.says {
            Says::Call { name, .. } => meaning::values::calc_of(name@) is None,
            _ => true,
        },
{
    reveal_strlit("string");
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    assert("string"@[0] == 's' && "divide"@[0] == 'd' && "modulo"@[0] == 'm');
    assert("string"@.len() == 6 && "add"@.len() == 3 && "subtract"@.len() == 8 && "multiply"@.len()
        == 8);
}

// Scripts --------------------------------------------------------------------
/// The other sign of a double is as far from 0.
proof fn lemma_flipped_past(bits: u64)
    ensures
        past_whole(flipped(bits)) == past_whole(bits),
{
}

/// A number with the other sign is as large.
proof fn lemma_negated_past(v: Value)
    requires
        v is Int || v is Real,
        v matches Value::Int(n) ==> -0x8000_0000_0000_0000 < n < 0x8000_0000_0000_0000,
    ensures
        past_doubles(negated(v)) == past_doubles(v),
        negated(v) is Int == v is Int,
        negated(v) is Real == v is Real,
        negated(v) matches Value::Int(n) ==> -0x8000_0000_0000_0000 < n < 0x8000_0000_0000_0000,
{
    match v {
        Value::Real(bits) => lemma_flipped_past(bits),
        Value::Int(n) => {
            assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
            assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
        },
        _ => {},
    }
}

/// Where nothing goes over, what a side is beside is a number below 2^53.
proof fn lemma_unsaid_past(q: Asked, of: Expr, double: bool, v: Value)
    requires
        !unsaid(q, of, double, v),
        double || !is_product(of),
        signed_field(of) is None,
        v is Int || v is Real,
        v matches Value::Int(n) ==> -0x8000_0000_0000_0000 < n < 0x8000_0000_0000_0000,
    ensures
        !past_doubles(v),
    decreases of,
{
    hide(past_doubles);
    hide(number_kind);
    if let Says::Signed { minus, of: x } = of.says {
        lemma_negated_past(v);
        lemma_unsaid_past(
            q,
            *x,
            double,
            if minus {
                negated(v)
            } else {
                v
            },
        );
    } else {
        assert(step_of(q, of, double, whole_of(v)) is Stays);
    }
}

/// What is left for a script is what one computes, beside what it compares exactly.
#[verifier::spinoff_prover]
proof fn lemma_script_ready(q: Asked, left: Expr, sign: Sign, right: Expr, literal: Written)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        literal matches Written::Int(n) ==> -0x8000_0000_0000_0000 < n < 0x8000_0000_0000_0000,
        of_one_kind(left, sign, literal),
        !(left.says is Null),
        is_said(q, left, right, literal),
        signed_field(bare(q, left)) is None,
        !is_order(sign) || !(literal matches Written::Text(t) && high_text(t)),
        !(literal is Int && names_a_field(left) && is_product(left)),
    ensures
        is_computed(left, literal),
        is_followed(sign, itself(literal)),
{
    hide(only_places);
    hide(names_on_the_way);
    hide(unsaid);
    hide(minus_zero_unknown);
    hide(asked_beside);
    hide(copied_beside);
    lemma_null_written(left);
    let v = itself(literal);
    if literal is Int || literal is Real {
        assert(literal_in(left) is None);
        if names_a_field(left) {
            if signed_field(left) is Some {
                lemma_signed_bare(q, left);
            }
            lemma_whole_no_double(q, right);
            lemma_unsaid_past(q, left, double_typed(q, right), v);
        }
    } else if literal is Text && is_order(sign) {
        assert forall|i: int| 0 <= i < v->Str_0.len() implies (#[trigger] v->Str_0[i]) as int
            <= 0xDFFF by {
            let c = v->Str_0[i];
            assert(!((c as int) >= 0xE000));
        }
    }
}

/// What a script answers is what the comparison says.
#[verifier::spinoff_prover]
proof fn lemma_script_beside(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
    literal: Written,
)
    requires
        literal_in(right) == Some(literal),
        !(literal is Null),
        of_one_kind(left, sign, literal),
        !(left.says is Null),
        is_computed(left, literal),
        is_said(q, left, right, literal),
        signed_field(bare(q, left)) is None,
        !is_order(sign) || !(literal matches Written::Text(t) && high_text(t)),
        !(literal is Int && names_a_field(left) && is_product(left)),
    ensures
        script_answer(q, at, left, sign, literal) == literal_answer(q, at, left, sign, right),
{
    hide(only_places);
    hide(names_on_the_way);
    hide(is_box);
    hide(unsaid_beside);
    hide(minus_zero_unknown);
    hide(asked_beside);
    hide(copied_beside);
    hide(mapped_in);
    hide(type_in);
    hide(planned);
    hide(constant);
    hide(meets);
    hide(meaning::conditions::some_computed);
    hide(bare);
    hide(signed_field);
    lemma_null_written(left);
    lemma_no_high(q, left, sign, right, literal);
    lemma_said(q, left, sign, right, literal);
    lemma_literal_planned(q, right, literal);
    if !names_a_field(left) {
        lemma_no_field(q, left);
    }
    if !is_unlike(q, left, literal) && !mapped_in(q, left) && literal_in(left) is Some {
        lemma_two_literals(q, left, sign, literal);
    }
}

/// Two texts, or two truth values, are as a script has them.
proof fn lemma_two_literals(q: Asked, left: Expr, sign: Sign, literal: Written)
    requires
        of_one_kind(left, sign, literal),
        literal_in(left) matches Some(own) && !(own is Null),
        !(left.says is Null),
    ensures
        meaning::conditions::constants(q, constant(q, left), sign, itself(literal))
            == meaning::conditions::computed_constant(q, constant(q, left), sign, itself(literal)),
{
    let (a, v) = (constant(q, left), itself(literal));
    assert(a == itself(literal_in(left)->0));
    assert(one(a) == a);
    assert(listed(one(a)) =~= seq![a]);
    assert(listed(one(a))[0] == a);
    assert(meets(q, a, sign, v) == meaning::conditions::one_stands(q, a, sign, v)) by {
        if meaning::conditions::one_stands(q, a, sign, v) {
            assert(meaning::conditions::one_stands(q, one(listed(one(a))[0]), sign, v));
        }
    }
    assert(meets(q, a, Sign::Eq, v) == meaning::conditions::one_stands(q, a, Sign::Eq, v)) by {
        if meaning::conditions::one_stands(q, a, Sign::Eq, v) {
            assert(meaning::conditions::one_stands(q, one(listed(one(a))[0]), Sign::Eq, v));
        }
    }
}

} // verus!
